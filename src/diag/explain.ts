// The explainer: turns a proof failure into concrete next steps.
//
// It is not trusted. It searches for a step, and prints one only after the
// kernel has accepted the whole proof with that step in place. A suggestion
// marked "verified" is therefore safe to apply as written.

import { checkLawProof } from "../kernel/check.ts";
import { normalizer, rootBlocker } from "../kernel/norm.ts";
import { armKey, rulesOf, runProof, splitsOf, typeEnv, type Ctx, type FactRef, type Proof, type ProofArm, type ProofEnv, type ProofFailure, type ProofResult } from "../kernel/proof.ts";
import { show } from "../kernel/show.ts";
import { MAP, SET, isOpaque, isTupleName, type LawDecl, type Program, type Span, type Term, type Type } from "../kernel/term.ts";
import { assignable, synth } from "../kernel/types.ts";
import { solve } from "../auto.ts";

export type ExplainInput = {
  readonly prog: Program;
  readonly laws: ReadonlyMap<string, LawDecl>;
  readonly law: LawDecl;
  readonly names: readonly string[];
  readonly proof: Proof;
  /** How the proof file refers to a law, such as `laws.addZero`. Null when it cannot use it: it has no name for it, the law relies on this one, or it is not proved itself. */
  readonly lawName: (key: string) => string | null;
};

/** Evaluation steps one trial may use, and how many trials one failure gets. */
const TRIAL_FUEL = 200_000;
const MAX_TRIALS = 400;
/** What looking for an `auto` may use. One that is written down gets more: recursion can go on giving cases that only induction would end. */
const AUTO_LIMITS = { steps: 1_000_000, inside: 20 };
const MAX_INSTANCES = 48;
/** How many other failing steps a suggestion is checked around. */
const MAX_OTHERS = 20;

const isIdent = (name: string): boolean => /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name);
const sameSpan = (a: Span | undefined, b: Span | undefined): boolean => !!a && !!b && a.file === b.file && a.start === b.start && a.end === b.end;

/** Can this term be written in a proof file as printed? */
const printable = (t: Term): boolean => {
  switch (t.k) {
    case "var":
      // A method is written as one, and so is the order of strings. A declared function may have no name in the proof file.
      return isIdent(t.name) || t.name.startsWith(".") || t.name === "<";
    case "ref":
    case "int":
    case "bool":
    case "str":
    case "num":
      return true;
    case "ctor":
      return t.fields.every(([, f]) => printable(f));
    case "app":
      return printable(t.fn) && t.args.every(printable);
    case "prim":
      return t.args.every(printable);
    case "if":
      return t.else.k === "bool" && t.else.v && printable(t.cond) && printable(t.then);
    default:
      return false;
  }
};

const replaceNode = (p: Proof, match: (p: Proof) => boolean, make: (p: Proof) => Proof): Proof => {
  if (match(p)) return make(p);
  switch (p.k) {
    case "rewrite":
      return { ...p, then: replaceNode(p.then, match, make) };
    case "have":
      return { ...p, by: replaceNode(p.by, match, make), then: replaceNode(p.then, match, make) };
    case "cases":
      return { ...p, arms: p.arms.map((arm) => ({ ...arm, body: replaceNode(arm.body, match, make) })) };
    default:
      return p;
  }
};

const childrenOf = (p: Proof): readonly Proof[] => (p.k === "rewrite" ? [p.then] : p.k === "have" ? [p.by, p.then] : p.k === "cases" ? p.arms.map((arm) => arm.body) : []);

/** The innermost step whose source holds `at`. */
const stepAt = (p: Proof, at: Span): Proof | null => {
  for (const child of childrenOf(p)) {
    const found = stepAt(child, at);
    if (found) return found;
  }
  return p.at && p.at.file === at.file && p.at.start <= at.start && at.end <= p.at.end ? p : null;
};

const uses = (p: Proof, law: string): boolean => (p.k === "rewrite" && p.fact.k === "law" && p.fact.name === law) || childrenOf(p).some((child) => uses(child, law));

type Step = { readonly fact: FactRef; readonly back: boolean; readonly text: string };
type Closer = { readonly proof: Proof; readonly text: string };

const CLOSERS: readonly Closer[] = [
  { proof: { k: "refl" }, text: "refl" },
  { proof: { k: "arith" }, text: "arith" },
  { proof: { k: "absurd" }, text: "absurd" },
];

const product = <T>(lists: readonly (readonly T[])[], cap: number): T[][] => {
  let out: T[][] = [[]];
  for (const list of lists) {
    const next: T[][] = [];
    for (const prefix of out) for (const item of list) if (next.length < cap) next.push([...prefix, item]);
    out = next;
  }
  return out;
};

export const explain = (input: ExplainInput, f: ProofFailure): ProofFailure => {
  const ctx = f.ctx;
  if (!ctx || !f.at) return f;
  const { prog, laws, law } = input;
  let trials = 0;

  const env = (): ProofEnv => ({ prog, laws, self: law.name, budget: { fuel: TRIAL_FUEL }, holes: [], selfUses: [], deps: new Set() });

  /** Does `proof` check in the failing step's own context? */
  const local = (proof: Proof, allowHoles = false): boolean => {
    if (trials++ >= MAX_TRIALS) return false;
    const E = env();
    try {
      return runProof(E, ctx, proof) === null && (allowHoles || E.holes.length === 0);
    } catch {
      return false;
    }
  };

  /**
   * Does the whole proof check once this step is replaced? Steps that fail for
   * reasons of their own are taken for holes. The check stops at the first
   * error, and only a proof without errors is checked for one parameter that
   * every inductive use shrinks, so such a step cannot just be skipped.
   */
  const confirmed = (kind: Proof["k"], replacement: Proof): boolean => {
    const at = f.at;
    let whole = replaceNode(
      input.proof,
      (p) => (p.k === kind && sameSpan(p.at, at)) || (kind === "rewrite" && p.k === "rewrite" && sameSpan(p.fact.at ?? p.at, at)),
      () => replacement,
    );
    for (let others = 0; others <= MAX_OTHERS; others++) {
      let result: ProofResult;
      try {
        result = checkLawProof(prog, laws, law, input.names, whole, undefined);
      } catch {
        return false;
      }
      const error = result.errors[0];
      if (!error) return true;
      if (error.code === "P0401" || !error.at || sameSpan(error.at, at)) return false;
      const failing = stepAt(whole, error.at);
      // An inductive use further in would no longer be seen.
      if (!failing || failing.k === "hole" || childrenOf(failing).some((child) => uses(child, law.name))) return false;
      whole = replaceNode(whole, (p) => p === failing, () => ({ k: "hole", ...(failing.at ? { at: failing.at } : {}) }));
    }
    return false;
  };

  const help = (lines: readonly string[], step?: string): ProofFailure => ({ ...f, help: [...f.help, ...lines], ...(step !== undefined ? { step } : {}) });
  const named = (type: Type): Term[] => [...ctx.vars].filter(([name, t]) => isIdent(name) && assignable(prog, t, type)).map(([name]) => ({ k: "var", name }) as Term);

  // ---- a rewrite that goes the wrong way --------------------------------

  if (f.code === "P0312") {
    let found: Proof | null = null;
    replaceNode(
      input.proof,
      (p) => p.k === "rewrite" && sameSpan(p.fact.at ?? p.at, f.at),
      (p) => (found = p),
    );
    const node = found as (Proof & { k: "rewrite" }) | null;
    if (node && confirmed("rewrite", { ...node, back: !node.back }))
      return help([`verified: the fact applies in the other direction; use \`${node.back ? "rewrite" : "rewriteBack"}\` here`]);
    return f;
  }

  const kind: Proof["k"] | null = f.code === "P0001" || f.code === "P0801" ? "hole" : f.code === "P0201" || f.code === "P0203" ? "refl" : f.code === "P0701" ? "arith" : null;
  if (kind === null) return f;
  const verb = f.code === "P0001" ? "fill this hole with" : "replace this step with";

  // ---- one closing step --------------------------------------------------

  for (const closer of CLOSERS) {
    if (closer.proof.k === kind) continue;
    if (local(closer.proof) && confirmed(kind, closer.proof)) return help([`verified: ${verb} \`${closer.text}\``], closer.text);
  }

  // ---- facts in scope, then a closing step ---------------------------------

  const facts: { fact: FactRef; text: string }[] = [];
  for (const h of ctx.hyps) if (isIdent(h.name) && !h.name.startsWith("_")) facts.push({ fact: { k: "hyp", name: h.name }, text: h.name });
  const ordered = [law, ...[...laws.values()].filter((l) => l.name !== law.name)];
  for (const other of ordered) {
    const name = input.lawName(other.name);
    if (name === null) continue;
    const self = other.name === law.name;
    // A law about an opaque function is used at that function. One that this law knows nothing of holds for any.
    if (other.params.some((p) => isOpaque(p.name) && !ctx.vars.has(p.name))) continue;
    const varsOf = (type: Type, name?: string): Term[] => (name !== undefined && isOpaque(name) ? [{ k: "var", name }] : named(type));
    const choices = other.params.map((p, i) => (self && ctx.smaller[i]?.size ? varsOf(p.type).filter((t) => t.k === "var" && ctx.smaller[i]!.has(t.name)) : varsOf(p.type, p.name)));
    const lists = self
      ? // An inductive use must shrink one parameter: try each parameter that has smaller variables.
        other.params.flatMap((_, i) => (ctx.smaller[i]?.size ? [other.params.map((p, j) => (j === i ? choices[i]! : varsOf(p.type, p.name)))] : []))
      : [choices];
    for (const list of lists)
      for (const args of product(list, MAX_INSTANCES))
        facts.push({ fact: { k: "law", name: other.name, args }, text: `${name}(${args.filter((_, i) => !isOpaque(other.params[i]!.name)).map((a) => show(a, true)).join(", ")})` });
  }

  const steps: Step[] = facts.flatMap(({ fact, text }) => [
    { fact, back: false, text: `rewrite(${text}, ` },
    { fact, back: true, text: `rewriteBack(${text}, ` },
  ]);
  const applies = steps.filter((s) => local({ k: "rewrite", fact: s.fact, back: s.back, then: { k: "hole" } }, true));

  for (const s of applies)
    for (const closer of CLOSERS.slice(0, 2)) {
      const proof: Proof = { k: "rewrite", fact: s.fact, back: s.back, then: closer.proof };
      if (local(proof) && confirmed(kind, proof)) return help([`verified: ${verb} \`${s.text}${closer.text})\``], `${s.text}${closer.text})`);
    }

  if (applies.length <= 16)
    for (const a of applies)
      for (const b of steps) {
        const proof: Proof = { k: "rewrite", fact: a.fact, back: a.back, then: { k: "rewrite", fact: b.fact, back: b.back, then: { k: "refl" } } };
        if (local(proof) && confirmed(kind, proof)) return help([`verified: ${verb} \`${a.text}${b.text}refl))\``], `${a.text}${b.text}refl))`);
      }

  // ---- a case split on what evaluation is waiting for ------------------------

  /** `auto`, where it finds a proof. It would not help in place of one that failed. */
  const automatic = (): ProofFailure | null => {
    if (f.code === "P0801") return null;
    const found = solve(input, ctx, f.at, AUTO_LIMITS);
    return found.proof && confirmed(kind, found.proof) ? help([`verified: ${verb} \`auto\``], "auto") : null;
  };

  try {
    const E = env();
    const n = normalizer(prog, rulesOf(E, ctx).rules, E.budget, ctx.vars);
    const blocker = rootBlocker(n, f.residual ?? n.norm(ctx.goal));
    if (blocker && printable(blocker)) {
      const type = synth(typeEnv(E, ctx), blocker);
      // The fields of a set, a map or a tuple have names no proof can write.
      const splits = type.k === "data" && (type.name === SET || type.name === MAP || type.name === "?Iterable" || isTupleName(type.name)) ? null : splitsOf(E, type);
      if (splits) {
        const isVar = blocker.k === "var";
        const taken = new Set([...ctx.vars.keys(), ...ctx.hyps.map((h) => h.name)]);
        const fresh = (base: string): string => {
          let name = base;
          for (let i = 2; taken.has(name); i++) name = `${base}${i}`;
          taken.add(name);
          return name;
        };
        const hyp = isVar ? undefined : fresh("h");
        const arms: ProofArm[] = splits.map((s) => ({
          tag: s.label,
          binders: s.fields.map((field) => [field.name, fresh(field.name)] as const),
          ...(hyp !== undefined ? { hyp } : {}),
          body: { k: "hole" } as Proof,
        }));
        const withBodies = (bodies: readonly Proof[]): Proof => ({ k: "cases", scrut: blocker, arms: arms.map((arm, i) => ({ ...arm, body: bodies[i]! })) });
        const holes: Proof[] = arms.map(() => ({ k: "hole" }));
        if (local(withBodies(holes), true)) {
          const bodies = [...holes];
          const texts = arms.map(() => "hole()");
          arms.forEach((_, i) => {
            for (const closer of CLOSERS) {
              const trial = bodies.map((b, j) => (j === i ? closer.proof : b));
              if (local(withBodies(trial), true)) {
                bodies[i] = closer.proof;
                texts[i] = closer.text;
                break;
              }
            }
          });
          if (confirmed(kind, withBodies(bodies))) {
            const armText = arms.map((arm, i) => {
              const fields = arm.binders.length ? `{ ${arm.binders.map(([field, name]) => (field === name ? field : `${field}: ${name}`)).join(", ")} }` : hyp !== undefined && splits[i]!.fields.length === 0 && type.k !== "bool" ? "{}" : "";
              const params = [fields, hyp ?? ""].filter(Boolean).join(", ");
              return `${armKey(arm.tag)}: (${params}) => ${texts[i]}`;
            });
            const done = texts.every((t) => t !== "hole()");
            // One split that closes everything says more than `auto` does. Beyond that, the cases are only noise.
            const all = done ? null : automatic();
            if (all) return all;
            const split = `cases(${show(blocker, true)}, { ${armText.join(", ")} })`;
            return help([`${done ? "verified" : "verified: evaluation is waiting on `" + show(blocker) + "`"}: ${verb} \`${split}\``], split);
          }
        }
      }
    }
  } catch {
    // The explainer never fails a check: without a suggestion, the failure stands as it is.
  }
  // What evaluation waits for cannot always be written in a proof file. `auto` does not have to write it.
  return automatic() ?? f;
};

/** Adds verified suggestions to every failure of a proof result. */
export const explainResult = (input: ExplainInput, result: ProofResult): ProofResult => ({
  ...result,
  errors: result.errors.map((f) => explain(input, f)),
  holes: result.holes.map((f) => explain(input, f)),
});
