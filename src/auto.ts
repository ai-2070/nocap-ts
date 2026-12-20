// The search behind `auto`: it splits on whatever evaluation is waiting for,
// until every case closes by itself.
//
// It is not trusted. The kernel never hears of `auto`: it is given a hole, or
// the whole tree of cases found here, and checks that tree like any other proof.
// There is one way to go on from each goal, so a case that cannot be closed
// ends the search.

import { decideArith } from "./kernel/arith.ts";
import { checkLawProof } from "./kernel/check.ts";
import { FUEL, conjuncts, normalizer, type Normalizer } from "./kernel/norm.ts";
import { rootBlocker, rulesOf, runProof, splitsOf, typeEnv, type Ctx, type Proof, type ProofEnv, type ProofFailure } from "./kernel/proof.ts";
import { LIST, dataOf, isValue, type LawDecl, type Program, type Span, type Term, type Type } from "./kernel/term.ts";
import { hasFn, synth } from "./kernel/types.ts";

/** What `arith` can decide. */
const COMPARES: ReadonlySet<string> = new Set(["lt", "le", "flt", "fle", "feq", "fsafe"]);

/** How many splits one `auto` makes, and how many of them inside each other. */
const MAX_SPLITS = 2_000;
const MAX_INSIDE = 32;
/** Evaluation steps for one `auto`: half of what the kernel gives the whole proof, which then goes over the result once more. */
const MAX_STEPS = FUEL / 2;

/**
 * What evaluation is waiting for, from the condition that stops it to what that
 * condition itself waits for. The last one is what `rootBlocker` gives.
 */
const blockers = (n: Normalizer, goal: Term): readonly Term[] => {
  const root = rootBlocker(n, goal);
  if (!root) return [];
  const calls: Term[] = [goal];
  const out: Term[] = [];
  // The folded calls on the way down, each with the condition that keeps it folded.
  for (let steps = 0; calls.length && steps < 200; steps++) {
    const t = calls.shift()!;
    const b = t.k === "app" ? n.blockerOf(t) : null;
    if (b) {
      out.push(b);
      calls.length = 0;
      calls.push(b);
      continue;
    }
    if (t.k === "app" || t.k === "prim") calls.push(...t.args);
    else if (t.k === "if") {
      if (!isValue(t.cond)) out.push(t.cond);
      calls.push(t.cond);
    } else if (t.k === "match") calls.push(t.scrut);
    else if (t.k === "ctor") calls.push(...t.fields.map(([, f]) => f));
  }
  return [...out, root];
};

/** Can a value of this type hold another one of it, so that taking it apart need not end? */
const isRecursive = (prog: Program, t: Type): boolean => {
  if (t.k !== "data") return false;
  if (t.name === LIST) return true;
  const seen = new Set<string>();
  const fieldsOf = (name: string): readonly Type[] => (name === LIST ? [] : (dataOf(prog, name)?.ctors ?? []).flatMap((c) => c.fields.map((f) => f.type)));
  const stack: Type[] = [...fieldsOf(t.name)];
  while (stack.length) {
    const next = stack.pop()!;
    if (next.k !== "data") continue;
    if (next.name === t.name) return true;
    stack.push(...next.args);
    if (seen.has(next.name)) continue;
    seen.add(next.name);
    stack.push(...fieldsOf(next.name));
  }
  return false;
};

export type Found = { readonly proof: Proof } | { readonly proof: null; /** The first goal that did not close. */ readonly stuck: ProofFailure | null };

/** Looks for a proof of the goal in `ctx`. `at` is where the proof is said to stand. */
export const solve = (input: { readonly prog: Program; readonly laws: ReadonlyMap<string, LawDecl>; readonly law: LawDecl }, ctx: Ctx, at?: Span, limits: { readonly steps: number; readonly inside: number } = { steps: MAX_STEPS, inside: MAX_INSIDE }): Found => {
  const place = at ? { at } : {};
  const budget = { fuel: limits.steps };
  let splits = 0;
  /** What came out of taking apart a list, or another value that holds more of its own type. */
  const parts = new Set<string>();
  let stuck: ProofFailure | null = null;
  /** What the kernel says is left to prove once `proof` is in place, or null when it rejects it. */
  const left = (inside: Ctx, proof: Proof): readonly ProofFailure[] | null => {
    const E: ProofEnv = { prog: input.prog, laws: input.laws, self: input.law.name, budget, holes: [], selfUses: [], deps: new Set() };
    return runProof(E, inside, proof) === null ? E.holes : null;
  };
  const close = (goal: ProofFailure, inside: number): Proof | null => {
    const g = goal.residual!;
    const here = goal.ctx!;
    if (g.k === "bool" && g.v) return { k: "refl", ...place };
    const E: ProofEnv = { prog: input.prog, laws: input.laws, self: input.law.name, budget, holes: [], selfUses: [], deps: new Set() };
    const { rules, absurd, facts } = rulesOf(E, here);
    if (absurd) return { k: "absurd", ...place };
    if (decideArith(facts, g)) return { k: "arith", ...place };
    const recursive = (t: Term): boolean => isRecursive(input.prog, synth(typeEnv(E, here), t));
    const splitting = (t: Term) => {
      const type = synth(typeEnv(E, here), t);
      return hasFn(type) && t.k !== "var" ? null : splitsOf(E, type);
    };
    const split = (): Proof | null => {
      if (inside >= limits.inside || splits++ >= MAX_SPLITS) return null;
      const n = normalizer(input.prog, rules, budget, here.vars);
      const inGoal = [...blockers(n, g)].reverse();
      // With nothing left to split in the goal, a fact that is a call may say more once it is opened.
      const waiting = inGoal.length ? inGoal : facts.flatMap(conjuncts).flatMap((t) => {
        const call = t.k === "prim" && t.op === "not" ? t.args[0]! : t;
        const root = call.k === "app" ? rootBlocker(n, call) : null;
        return root && !recursive(root) ? [root] : [];
      }).slice(0, 1);
      // What is left of a list has been taken apart once already: then the condition about it is
      // split as a whole, which is enough when it only chooses between two texts, say.
      const again = waiting.length > 0 && waiting[0]!.k === "var" && parts.has(waiting[0]!.name) && isRecursive(input.prog, here.vars.get(waiting[0]!.name) ?? { k: "never" });
      const blocker = (again ? waiting.slice(1).find((t) => t.k !== "var" && splitting(t) !== null) : undefined) ?? waiting[0];
      // A test that a function makes, such as whether a name is in a set of 70, is two cases as a whole
      // and one case per element inside. Then the whole is tried first: the outermost such test.
      const whole = blockers(n, g).find((t) => t !== blocker && t.k === "app" && t.fn.k === "ref" && synth(typeEnv(E, here), t).k === "bool");
      if (whole && blocker) {
        const before = stuck;
        const found = splitOn(whole);
        if (found) return found;
        stuck = before;
      }
      return blocker ? splitOn(blocker) : null;
    };
    const splitOn = (blocker: Term): Proof | null => {
      const cases = splitting(blocker);
      if (!cases) return null;
      // A comparison that the facts decide already has only one case. Said as a fact, evaluation uses it.
      if (blocker.k === "prim" && COMPARES.has(blocker.op))
        for (const claim of [blocker, { k: "prim", op: "not", args: [blocker] } as Term]) {
          if (!decideArith(facts, claim)) continue;
          let hyp = "_a";
          while (here.vars.has(hyp) || here.hyps.some((h) => h.name === hyp)) hyp += "'";
          const step = (then: Proof): Proof => ({ k: "have", claim, by: { k: "arith", ...place }, hyp, then, ...place });
          const [rest, ...others] = left(here, step({ k: "hole", ...place })) ?? [];
          if (!rest || others.length) break;
          const then = close(rest, inside + 1);
          return then && step(then);
        }
      const tree = (bodies: readonly Proof[]): Proof => ({ k: "cases", scrut: blocker, arms: cases.map((c, i) => ({ tag: c.label, binders: [], body: bodies[i]! })), ...place });
      const goals = left(here, tree(cases.map(() => ({ k: "hole", ...place }))));
      if (goals === null) return null;
      if (recursive(blocker)) for (const next of goals) for (const name of next.ctx!.vars.keys()) if (!here.vars.has(name)) parts.add(name);
      const bodies: Proof[] = [];
      for (const next of goals) {
        const body = close(next, inside + 1);
        if (body === null) return null;
        bodies.push(body);
      }
      return tree(bodies);
    };
    const proof = split();
    if (proof === null) stuck ??= goal;
    return proof;
  };
  try {
    const goals = left(ctx, { k: "hole", ...place });
    const proof = goals && close(goals[0]!, 0);
    return proof ? { proof } : { proof: null, stuck };
  } catch {
    // Out of steps, or a blocker that has no type here.
    return { proof: null, stuck };
  }
};

const sameSpan = (a: Span | undefined, b: Span | undefined): boolean => !!a && !!b && a.file === b.file && a.start === b.start && a.end === b.end;

const replaced = (p: Proof, at: Span, by: Proof): Proof => {
  switch (p.k) {
    case "hole":
      return sameSpan(p.at, at) ? by : p;
    case "rewrite":
      return { ...p, then: replaced(p.then, at, by) };
    case "have":
      return { ...p, by: replaced(p.by, at, by), then: replaced(p.then, at, by) };
    case "cases":
      return { ...p, arms: p.arms.map((arm) => ({ ...arm, body: replaced(arm.body, at, by) })) };
    default:
      return p;
  }
};

/** `P0801` in place of an open goal: the hole that an `auto` leaves when the search fails. */
export const unfinished = (hole: ProofFailure, stuck: ProofFailure | null): ProofFailure => ({
  ...hole,
  code: "P0801",
  title: "`auto` could not prove the goal",
  label: stuck ? "splitting into cases ends at a goal that does not close" : "the search ran out of steps",
  notes: stuck ? stuck.notes : hole.notes,
  help: stuck
    ? [stuck.residual?.k === "bool" ? "the law is false in this case, or a fact that rules the case out is missing" : "`auto` only splits cases and evaluates: what is left needs a lemma, induction or a fact stated with `have`"]
    : ["split on something first, and use `auto` in the cases"],
});

/**
 * Puts the proofs that the search finds in place of the holes that stand for
 * an `auto`. Those it does not find one for stay holes, so the law stays open;
 * `stuck` says where the search for each ended.
 */
export const expand = (
  input: { readonly prog: Program; readonly laws: ReadonlyMap<string, LawDecl>; readonly law: LawDecl; readonly names: readonly string[] },
  written: Proof,
  autos: readonly Span[],
): { readonly proof: Proof; readonly stuck: ReadonlyMap<Span, ProofFailure | null> } => {
  const stuck = new Map<Span, ProofFailure | null>();
  let proof = written;
  if (autos.length === 0) return { proof, stuck };
  for (const hole of checkLawProof(input.prog, input.laws, input.law, input.names, written, undefined).holes) {
    const at = autos.find((span) => sameSpan(span, hole.at));
    if (!at || !hole.ctx) continue;
    const found = solve(input, hole.ctx, at);
    if (found.proof) proof = replaced(proof, at, found.proof);
    else stuck.set(at, found.stuck);
  }
  return { proof, stuck };
};
