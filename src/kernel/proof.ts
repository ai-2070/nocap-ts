// The proof checker. A goal is a boolean term that must evaluate to `true`
// for every value of the variables in scope. Proofs are data: they are
// checked, never run.

import { decideArith } from "./arith.ts";
import { KernelFail, failure, type Failure, type Note } from "./fail.ts";
import { conjuncts, gaveUp, normalizer, rootBlocker, rulesFromFact, type Budget, type Rules } from "./norm.ts";
import { show, showType, shortName } from "./show.ts";
import { decreasing, type SelfCall } from "./terminate.ts";
import {
  CONS,
  FALSE,
  LIST,
  NIL,
  TRUE,
  dataOf,
  isOpaque,
  isValue,
  plainTag,
  prim,
  replaceAll,
  subst,
  tBool,
  termKey,
  v,
  type LawDecl,
  type Program,
  type Span,
  type Term,
  type Type,
} from "./term.ts";
import { check as checkType, ctorFields, hasFn, synth, type TypeEnv } from "./types.ts";

export type FactRef =
  | { readonly k: "hyp"; readonly name: string; readonly at?: Span }
  | { readonly k: "law"; readonly name: string; readonly args: readonly Term[]; readonly at?: Span };

export type ProofArm = {
  readonly tag: string;
  /** Field name paired with the variable name the proof chose for it. */
  readonly binders: readonly (readonly [string, string])[];
  readonly hyp?: string;
  /** A plain name given where the fields pattern goes: always an error, reported with the right pattern. */
  readonly whole?: string;
  readonly body: Proof;
  readonly at?: Span;
};

export type Proof =
  | { readonly k: "refl"; readonly at?: Span }
  | { readonly k: "hole"; readonly at?: Span }
  | { readonly k: "absurd"; readonly at?: Span }
  | { readonly k: "arith"; readonly at?: Span }
  | { readonly k: "rewrite"; readonly fact: FactRef; readonly back: boolean; readonly then: Proof; readonly at?: Span }
  | { readonly k: "cases"; readonly scrut: Term; readonly arms: readonly ProofArm[]; readonly at?: Span }
  | { readonly k: "have"; readonly claim: Term; readonly by: Proof; readonly hyp: string; readonly then: Proof; readonly at?: Span };

export type Hyp = { readonly name: string; readonly term: Term };

export type Ctx = {
  readonly vars: ReadonlyMap<string, Type>;
  readonly hyps: readonly Hyp[];
  readonly goal: Term;
  /** Per law parameter: the variables that still stand for it. */
  readonly same: readonly ReadonlySet<string>[];
  /** Per law parameter: the variables that are structurally smaller than it. */
  readonly smaller: readonly ReadonlySet<string>[];
};

export type ProofEnv = {
  readonly prog: Program;
  readonly laws: ReadonlyMap<string, LawDecl>;
  readonly self: string;
  readonly budget: Budget;
  /** Open goals found so far. */
  readonly holes: ProofFailure[];
  readonly selfUses: SelfCall[];
  readonly deps: Set<string>;
};

/** A failure that also carries the proof state, for the explainer. */
export type ProofFailure = Failure & { readonly ctx?: Ctx; readonly residual?: Term };

const proofFail = (
  code: string,
  at: Span | undefined,
  title: string,
  ctx: Ctx | undefined,
  rest: { label?: string; notes?: readonly Note[]; help?: readonly string[]; residual?: Term } = {},
): KernelFail => {
  const f: ProofFailure = { ...failure(code, at, title, rest), ...(ctx ? { ctx } : {}), ...(rest.residual ? { residual: rest.residual } : {}) };
  return new KernelFail(f);
};

export const typeEnv = (E: Pick<ProofEnv, "prog">, ctx: Ctx): TypeEnv => ({ prog: E.prog, vars: ctx.vars, tvars: new Set(), compares: false });

// ---- hypotheses as rewrite rules ------------------------------------------

export type RuleSet = {
  readonly rules: Rules;
  /** True when the hypotheses contradict each other. */
  readonly absurd: boolean;
  /** Each hypothesis as it reads given all the others. */
  readonly facts: readonly Term[];
};

/** How many times the hypotheses are re-read in the light of each other. */
const SWEEPS = 3;

/**
 * Turns the hypotheses into rewrite rules. Each hypothesis is evaluated under
 * the rules of all the others, one at a time, so that a later fact can
 * simplify an earlier one. Every rule comes from a true fact evaluated under
 * rules that come from true facts, so every rule is true.
 */
export const rulesOf = (E: ProofEnv, ctx: Ctx): RuleSet => {
  const facts: Term[] = ctx.hyps.map((h) => h.term);
  const keys: string[] = facts.map(() => "");
  const rulesWithout = (skip: number): Map<string, Term> => {
    const rules = new Map<string, Term>();
    facts.forEach((t, j) => {
      if (j !== skip && keys[j] !== "") for (const [key, to] of rulesFromFact(t)) rules.set(key, to);
    });
    return rules;
  };
  for (let sweep = 0; sweep < SWEEPS; sweep++) {
    let changed = false;
    ctx.hyps.forEach((hyp, i) => {
      const t = normalizer(E.prog, rulesWithout(i), E.budget, ctx.vars).norm(hyp.term);
      const key = termKey(t);
      if (key !== keys[i]) {
        facts[i] = t;
        keys[i] = key;
        changed = true;
      }
    });
    if (!changed) break;
  }
  return { rules: rulesWithout(-1), absurd: facts.some((t) => t.k === "bool" && !t.v), facts };
};

// ---- notes ----------------------------------------------------------------

export const scopeNotes = (ctx: Ctx, facts?: readonly Term[]): Note[] => {
  const notes: Note[] = [];
  const vars = [...ctx.vars].filter(([n]) => !isOpaque(n));
  if (vars.length) notes.push({ label: "in scope", text: vars.map(([n, t]) => `${n}: ${showType(t)}`).join(", ") });
  ctx.hyps.forEach((h, i) => notes.push({ label: "fact", text: `${h.name}: ${show(facts?.[i] ?? h.term)}` }));
  return notes;
};

const differences = (residual: Term): Note[] =>
  conjuncts(residual).map((c) =>
    c.k === "prim" && c.op === "eq"
      ? { label: "differ", text: `${show(c.args[0]!)}  vs  ${show(c.args[1]!)}` }
      : { label: "undecided", text: show(c) },
  );

// ---- the rules ------------------------------------------------------------

const resolveFact = (E: ProofEnv, ctx: Ctx, ref: FactRef): { fact: Term; rules: Rules; text: string } => {
  if (ref.k === "hyp") {
    const index = ctx.hyps.findIndex((h) => h.name === ref.name);
    if (index < 0)
      throw proofFail("P0301", ref.at, `unknown fact \`${ref.name}\``, ctx, {
        label: "not a hypothesis in scope",
        notes: scopeNotes(ctx),
        help: ["facts come from the `h` parameter of a `cases` arm or a `have`, or from calling a law such as `laws.name(args)`"],
      });
    const { rules, facts } = rulesOf(E, ctx);
    return { fact: facts[index]!, rules, text: ref.name };
  }
  const law = E.laws.get(ref.name);
  if (!law) throw proofFail("P0302", ref.at, `unknown law \`${shortName(ref.name)}\``, ctx, { label: "no such law" });
  if (law.params.length !== ref.args.length)
    throw proofFail("P0303", ref.at, `law \`${shortName(ref.name)}\` takes ${law.params.length} argument(s), found ${ref.args.length}`, ctx, {
      notes: [{ label: "law", text: `${shortName(law.name)}(${law.params.map((p) => `${p.name}: ${showType(p.type)}`).join(", ")})` }],
    });
  const tenv = typeEnv(E, ctx);
  ref.args.forEach((a, i) => checkType(tenv, a, law.params[i]!.type));
  const { rules, facts } = rulesOf(E, ctx);
  const n = normalizer(E.prog, rules, E.budget, ctx.vars);
  const env = new Map<string, Term>();
  law.params.forEach((p, i) => env.set(p.name, n.norm(ref.args[i]!)));
  if (ref.name === E.self) {
    const candidates: number[] = [];
    ref.args.forEach((a, i) => {
      if (a.k === "var" && ctx.smaller[i]?.has(a.name)) candidates.push(i);
      // Induction on an integer: the argument must be shown non-negative and below the proof's own variable.
      if (law.params[i]!.type.k !== "int") return;
      const self = [...(ctx.same[i] ?? [])].find((name) => ctx.vars.has(name));
      if (self === undefined) return;
      const goal = n.norm({ k: "if", cond: prim("le", { k: "int", v: 0n }, a), then: prim("lt", a, v(self)), else: FALSE });
      if (decideArith(facts, goal) && !candidates.includes(i)) candidates.push(i);
    });
    E.selfUses.push({ at: ref.at, args: ref.args, candidates });
  } else E.deps.add(ref.name);
  return { fact: n.norm(law.body, env), rules, text: `${shortName(ref.name)}(${ref.args.map((a) => show(a)).join(", ")})` };
};

const freshField = (ctx: Ctx, taken: ReadonlySet<string>, base: string): string => {
  if (!ctx.vars.has(base) && !taken.has(base)) return base;
  for (let i = 1; ; i++) {
    const name = `${base}'${i}`;
    if (!ctx.vars.has(name) && !taken.has(name)) return name;
  }
};

const forget = (set: ReadonlySet<string>, names: readonly string[]): ReadonlySet<string> => {
  if (!names.some((n) => set.has(n))) return set;
  const out = new Set(set);
  names.forEach((n) => out.delete(n));
  return out;
};

export type Split = { readonly tag: string; readonly label: string; readonly fields: readonly { name: string; type: Type }[] };

export const splitsOf = (E: Pick<ProofEnv, "prog">, type: Type): readonly Split[] | null => {
  if (type.k === "bool")
    return [
      { tag: "true", label: "true", fields: [] },
      { tag: "false", label: "false", fields: [] },
    ];
  if (type.k !== "data") return null;
  const decl = dataOf(E.prog, type.name);
  if (!decl) return null;
  return decl.ctors.map((c) => ({
    tag: c.tag,
    label: type.name === LIST ? (c.tag === NIL ? "nil" : "cons") : c.tag === "" ? "record" : c.tag,
    fields: ctorFields(decl, c, type.args),
  }));
};

/** How a case is written as the key of an arm: quoted unless it is a plain name. */
export const armKey = (label: string): string => (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(plainTag(label)) ? plainTag(label) : JSON.stringify(plainTag(label)));

const skeleton = (splits: readonly Split[], withHyp: boolean): string =>
  `{ ${splits
    .map((s) => {
      const fields = s.fields.length ? `{ ${s.fields.map((f) => f.name).join(", ")} }` : "";
      const params = [fields, withHyp ? "h" : ""].filter(Boolean).join(", ");
      return `${armKey(s.label)}: (${params}) => hole()`;
    })
    .join(", ")} }`;

export const checkProof = (E: ProofEnv, ctx: Ctx, p: Proof): void => {
  switch (p.k) {
    case "hole": {
      const { rules, facts } = rulesOf(E, ctx);
      const g = normalizer(E.prog, rules, E.budget, ctx.vars).norm(ctx.goal);
      E.holes.push({
        ...failure("P0001", p.at, "open goal", {
          label: "this hole is not proved yet",
          notes: [{ label: "goal", text: show(g) }, ...scopeNotes(ctx, facts)],
        }),
        ctx,
        residual: g,
      });
      return;
    }

    case "refl": {
      const { rules, absurd, facts } = rulesOf(E, ctx);
      const n = normalizer(E.prog, rules, E.budget, ctx.vars);
      const g = n.norm(ctx.goal);
      if (g.k === "bool" && g.v) return;
      const notes: Note[] = [{ label: "goal", text: show(ctx.goal) }];
      if (g.k === "bool")
        throw proofFail("P0202", p.at, "the goal evaluates to `false` here", ctx, {
          label: "nothing can prove this case",
          notes: [...notes, ...scopeNotes(ctx, facts)],
          help: absurd
            ? ["the hypotheses contradict each other: close this case with `absurd`"]
            : ["the law is false for these values, or an earlier `rewrite` went the wrong way; recheck the statement and the definitions"],
          residual: g,
        });
      if (ctx.goal.k === "prim" && (ctx.goal.op === "eq" || ctx.goal.op === "eqPrim")) {
        notes.push({ label: "left", text: show(n.norm(ctx.goal.args[0]!)) }, { label: "right", text: show(n.norm(ctx.goal.args[1]!)) });
        throw proofFail("P0201", p.at, "`refl` needs both sides to be identical after evaluation", ctx, {
          label: "sides differ",
          notes: [...notes, ...differences(g), ...scopeNotes(ctx, facts)],
          residual: g,
        });
      }
      throw proofFail("P0203", p.at, "`refl` needs the goal to evaluate to `true`", ctx, {
        label: "evaluation stops before reaching `true`",
        notes: [...notes, { label: "evaluates to", text: show(g) }, ...scopeNotes(ctx, facts)],
        residual: g,
      });
    }

    case "absurd": {
      const { absurd, facts } = rulesOf(E, ctx);
      if (absurd) return;
      throw proofFail("P0601", p.at, "`absurd` needs hypotheses that contradict each other", ctx, {
        label: "no fact in scope evaluates to `false`",
        notes: scopeNotes(ctx, facts),
      });
    }

    case "arith": {
      const { rules, facts } = rulesOf(E, ctx);
      const n = normalizer(E.prog, rules, E.budget, ctx.vars);
      const g = n.norm(ctx.goal);
      if (g.k === "bool" && g.v) return;
      if (decideArith(facts, g)) return;
      throw proofFail("P0701", p.at, "`arith` could not prove the goal", ctx, {
        label: "not a consequence of linear integer arithmetic over the facts in scope",
        notes: [{ label: "goal", text: show(g) }, ...scopeNotes(ctx, facts)],
        help: ["`arith` reads `+`, `-`, `<`, `<=`, `===` and multiplication by a literal, in the goal and in the facts in scope", "a comparison hidden inside a call is not visible to it: state it with `have(a <= b, arith, (h) => ...)`"],
        residual: g,
      });
    }

    case "rewrite": {
      const { fact, rules, text } = resolveFact(E, ctx, p.fact);
      const at = p.fact.at ?? p.at;
      if (fact.k === "bool" && fact.v)
        throw proofFail("P0311", at, "this fact is already `true` by evaluation", ctx, {
          label: "rewriting with it changes nothing",
          notes: [{ label: "fact", text }],
          help: ["remove this `rewrite`"],
        });
      if (fact.k === "bool")
        throw proofFail("P0313", at, "this fact evaluates to `false`", ctx, {
          label: p.fact.k === "law" ? "the law does not hold for these arguments" : "this hypothesis cannot hold",
          notes: [{ label: "fact", text }],
          help: p.fact.k === "hyp" ? ["close this case with `absurd`"] : [],
        });
      const n = normalizer(E.prog, rules, E.budget, ctx.vars);
      let goal = n.norm(ctx.goal);
      const before = goal;
      if (goal.k === "bool" && goal.v)
        throw proofFail("P0314", p.at, "the goal already evaluates to `true` here", ctx, {
          label: "no rewrite is needed",
          help: ["replace this step with `refl`"],
        });
      let count = 0;
      for (const c of conjuncts(fact)) {
        let from: Term;
        let to: Term;
        if (c.k === "prim" && c.op === "eq") [from, to] = p.back ? [c.args[1]!, c.args[0]!] : [c.args[0]!, c.args[1]!];
        else if (c.k === "prim" && c.op === "not") [from, to] = [c.args[0]!, FALSE];
        else if (c.k === "if" && c.else.k === "bool" && c.else.v) {
          // An implication can be used whole, where the goal contains it as it stands.
          const whole = replaceAll(goal, c, TRUE);
          if (whole.count > 0) {
            goal = whole.term;
            count += whole.count;
            continue;
          }
          throw proofFail("P0320", at, "this fact has a premise that is not established", ctx, {
            label: "the premise must be known before the fact can be used",
            notes: [
              { label: "fact", text: show(c) },
              { label: "premise", text: show(c.cond) },
            ],
            help: [`prove the premise first: \`have(${show(c.cond, true)}, hole(), (h) => ...)\`, then use the fact inside`],
          });
        } else [from, to] = [c, TRUE];
        const r = replaceAll(goal, from, to);
        goal = r.term;
        count += r.count;
      }
      if (count === 0)
        throw proofFail("P0312", at, "this rewrite does not change the goal", ctx, {
          label: p.back ? "the right side of the fact does not occur in the goal" : "the left side of the fact does not occur in the goal",
          notes: [
            { label: "fact", text: show(fact) },
            { label: "goal", text: show(before) },
          ],
          residual: before,
        });
      checkProof(E, { ...ctx, goal }, p.then);
      return;
    }

    case "have": {
      checkType(typeEnv(E, ctx), p.claim, tBool);
      if (ctx.hyps.some((h) => h.name === p.hyp) || ctx.vars.has(p.hyp))
        throw proofFail("P0507", p.at, `the name \`${p.hyp}\` is already in scope`, ctx, { label: "choose another name for this fact" });
      checkProof(E, { ...ctx, goal: p.claim }, p.by);
      checkProof(E, { ...ctx, hyps: [...ctx.hyps, { name: p.hyp, term: p.claim }] }, p.then);
      return;
    }

    case "cases": {
      const type = synth(typeEnv(E, ctx), p.scrut);
      const splits = splitsOf(E, type);
      const at = p.scrut.at ?? p.at;
      if (!splits)
        throw proofFail("P0501", at, `cannot split on a value of type \`${showType(type)}\``, ctx, {
          label: "only booleans, tagged unions and arrays have cases",
          help: type.k === "int" ? ["split on a comparison instead, such as `cases(x <= 0n, { true: (h) => ..., false: (h) => ... })`"] : [],
        });
      const { rules } = rulesOf(E, ctx);
      const s = normalizer(E.prog, rules, E.budget, ctx.vars).norm(p.scrut);
      const isVar = s.k === "var" && ctx.vars.has(s.name);
      if (isValue(s))
        throw proofFail("P0504", at, `this already evaluates to \`${show(s)}\``, ctx, {
          label: "no case split is needed",
          help: ["remove the `cases` and keep only the body of the matching arm"],
        });
      if (!isVar && hasFn(type))
        throw proofFail("P0510", at, `cannot split on a computed value of type \`${showType(type)}\``, ctx, {
          label: "each case would state an equation between values that hold functions",
          help: ["state a law about a variable of this type, split that, and use the law here"],
        });
      for (const arm of p.arms)
        if (!splits.some((x) => x.label === arm.tag))
          throw proofFail("P0503", arm.at ?? p.at, `\`${plainTag(arm.tag)}\` is not a case of \`${showType(type)}\``, ctx, {
            label: `the cases are ${splits.map((x) => `\`${plainTag(x.label)}\``).join(", ")}`,
            help: ["remove this arm"],
          });
      for (const split of splits) {
        if (p.arms.filter((a) => a.tag === split.label).length !== 1)
          throw proofFail("P0502", p.at, p.arms.some((a) => a.tag === split.label) ? `the case \`${plainTag(split.label)}\` appears twice` : `the case \`${plainTag(split.label)}\` is missing`, ctx, {
            label: `a value of type \`${showType(type)}\` has ${splits.length} case(s)`,
            help: [`cover every case: \`cases(${show(p.scrut, true)}, ${skeleton(splits, !isVar)})\``],
          });
      }
      for (const arm of p.arms) {
        const split = splits.find((x) => x.label === arm.tag)!;
        if (arm.whole !== undefined)
          throw proofFail("P0509", arm.at ?? p.at, `\`${arm.whole}\` stands where the fields of the case \`${plainTag(arm.tag)}\` go`, ctx, {
            label: "the first parameter of an arm is a pattern over the case's fields",
            help: [
              split.fields.length
                ? `name the fields: \`${armKey(arm.tag)}: ({ ${split.fields.map((f) => (split.fields.length === 1 ? `${f.name}: ${arm.whole}` : f.name)).join(", ")} }) => ...\``
                : `this case has no fields: write \`${armKey(arm.tag)}: () => ...\`${isVar ? "" : `, or \`${armKey(arm.tag)}: ({}, ${arm.whole}) => ...\` to name the hypothesis`}`,
            ],
          });
        for (const [field] of arm.binders)
          if (!split.fields.some((f) => f.name === field))
            throw proofFail("P0508", arm.at ?? p.at, `the case \`${plainTag(arm.tag)}\` has no field \`${field}\``, ctx, {
              label: split.fields.length ? `its fields are ${split.fields.map((f) => `\`${f.name}\``).join(", ")}` : "it has no fields",
            });
        const taken = new Set<string>();
        const vars = new Map(ctx.vars);
        if (isVar) vars.delete((s as { name: string }).name);
        const names = split.fields.map((f) => {
          const chosen = arm.binders.find(([field]) => field === f.name)?.[1];
          if (chosen !== undefined && (ctx.vars.has(chosen) || taken.has(chosen) || ctx.hyps.some((h) => h.name === chosen)))
            throw proofFail("P0506", arm.at ?? p.at, `the name \`${chosen}\` is already in scope`, ctx, {
              label: "choose a fresh name",
              help: [`rename it in the pattern: \`{ ${f.name}: ${chosen}2 }\``],
            });
          const name = chosen ?? freshField(ctx, taken, f.name);
          taken.add(name);
          vars.set(name, f.type);
          return name;
        });
        const value: Term =
          type.k === "bool" ? (split.tag === "true" ? TRUE : FALSE) : { k: "ctor", tag: split.tag, fields: split.fields.map((f, i) => [f.name, v(names[i]!)] as const) };

        if (isVar) {
          if (arm.hyp !== undefined)
            throw proofFail("P0505", arm.at ?? p.at, "splitting a variable introduces no hypothesis", ctx, {
              label: `\`${(s as { name: string }).name}\` is replaced by the case itself, so there is nothing for \`${arm.hyp}\` to name`,
              help: [`remove the \`${arm.hyp}\` parameter from this arm`],
            });
          const name = (s as { name: string }).name;
          const map = new Map([[name, value]]);
          // The fields of a value that stands for, or is smaller than, a law parameter are smaller than it.
          // The split variable leaves scope, so its name must stop counting: a later binder may reuse it.
          const grow = ctx.same.map((set, i) => set.has(name) || ctx.smaller[i]!.has(name));
          checkProof(
            E,
            {
              vars,
              hyps: ctx.hyps.map((h) => ({ name: h.name, term: subst(h.term, map) })),
              goal: subst(ctx.goal, map),
              same: ctx.same.map((set) => forget(set, [name, ...names])),
              smaller: ctx.smaller.map((set, i) => (grow[i] ? new Set([...forget(set, [name]), ...names]) : forget(set, [name, ...names]))),
            },
            arm.body,
          );
          continue;
        }

        const hypName = arm.hyp ?? freshField(ctx, new Set([...taken, ...ctx.hyps.map((h) => h.name)]), "_h");
        if (ctx.hyps.some((h) => h.name === hypName) || vars.has(hypName))
          throw proofFail("P0507", arm.at ?? p.at, `the name \`${hypName}\` is already in scope`, ctx, { label: "choose another name for this fact" });
        const term: Term = type.k === "bool" ? (split.tag === "true" ? s : prim("not", s)) : prim("eq", s, value);
        // Variables introduced here are parts of the scrutinee, not of any law parameter.
        checkProof(
          E,
          { ...ctx, vars, hyps: [...ctx.hyps, { name: hypName, term }], same: ctx.same.map((set) => forget(set, names)), smaller: ctx.smaller.map((set) => forget(set, names)) },
          arm.body,
        );
      }
      return;
    }
  }
};

// ---- entry point ----------------------------------------------------------

export type ProofResult = {
  readonly errors: readonly ProofFailure[];
  readonly holes: readonly ProofFailure[];
  /** Other laws this proof relies on. */
  readonly deps: readonly string[];
};

/** The context a proof of `law` starts in, with the proof's own parameter names. */
export const initialCtx = (law: LawDecl, names: readonly string[]): Ctx => {
  const map = new Map(law.params.map((p, i) => [p.name, v(names[i]!)] as const));
  return {
    vars: new Map(law.params.map((p, i) => [names[i]!, p.type] as const)),
    hyps: [],
    goal: subst(law.body, map),
    same: names.map((n) => new Set([n])),
    smaller: names.map(() => new Set<string>()),
  };
};

export const runProof = (E: ProofEnv, ctx: Ctx, proof: Proof): ProofFailure | null => {
  try {
    checkProof(E, ctx, proof);
    return null;
  } catch (e) {
    if (e instanceof KernelFail) return e.failure;
    if (gaveUp(e))
      return failure("P0900", proof.at, "evaluation ran out of fuel", {
        label: "this proof needs more steps, deeper nesting or larger values than the kernel allows",
        help: ["split the law into smaller lemmas"],
      });
    throw e;
  }
};

export { rootBlocker };
