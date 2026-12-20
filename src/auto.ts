// The search behind `auto`: it splits on whatever evaluation is waiting for,
// until every case closes by itself.
//
// It is not trusted. The kernel never hears of `auto`: it is given a hole, or
// the whole tree of cases found here, and checks that tree like any other proof.
// There is one way to go on from each goal, so a case that cannot be closed
// ends the search.

import { decideArith } from "./kernel/arith.ts";
import { checkLawProof } from "./kernel/check.ts";
import { FUEL, normalizer } from "./kernel/norm.ts";
import { rootBlocker, rulesOf, runProof, splitsOf, typeEnv, type Ctx, type Proof, type ProofEnv, type ProofFailure } from "./kernel/proof.ts";
import type { LawDecl, Program, Span, Term } from "./kernel/term.ts";
import { synth } from "./kernel/types.ts";

/** How many splits one `auto` makes, and how many of them inside each other. */
const MAX_SPLITS = 2_000;
const MAX_INSIDE = 32;
/** Evaluation steps for one `auto`: half of what the kernel gives the whole proof, which then goes over the result once more. */
const MAX_STEPS = FUEL / 2;

export type Found = { readonly proof: Proof } | { readonly proof: null; /** The first goal that did not close. */ readonly stuck: ProofFailure | null };

/** Looks for a proof of the goal in `ctx`. `at` is where the proof is said to stand. */
export const solve = (input: { readonly prog: Program; readonly laws: ReadonlyMap<string, LawDecl>; readonly law: LawDecl }, ctx: Ctx, at?: Span, limits: { readonly steps: number; readonly inside: number } = { steps: MAX_STEPS, inside: MAX_INSIDE }): Found => {
  const place = at ? { at } : {};
  const budget = { fuel: limits.steps };
  let splits = 0;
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
    const split = (): Proof | null => {
      if (inside >= limits.inside || splits++ >= MAX_SPLITS) return null;
      const blocker: Term | null = rootBlocker(normalizer(input.prog, rules, budget, here.vars), g);
      const cases = blocker && splitsOf(E, synth(typeEnv(E, here), blocker));
      if (!cases) return null;
      const tree = (bodies: readonly Proof[]): Proof => ({ k: "cases", scrut: blocker, arms: cases.map((c, i) => ({ tag: c.label, binders: [], body: bodies[i]! })), ...place });
      const goals = left(here, tree(cases.map(() => ({ k: "hole", ...place }))));
      if (goals === null) return null;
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
