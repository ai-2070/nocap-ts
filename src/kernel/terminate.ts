// Termination. Functions that call each other form a group, and each gets one
// parameter. Every call inside the group must pass, in the callee's parameter,
// something smaller than the caller's: a part of it, or an integer that the
// conditions on the way show to be non-negative and below it. Proofs use the
// same idea for their inductive uses of a law.

import { bail } from "./fail.ts";
import { show, shortName } from "./show.ts";
import { decideArith } from "./arith.ts";
import { FALSE, freeVars, prim, refsOf, subst, type Def, type Program, type Span, type Term } from "./term.ts";

type Sets = readonly ReadonlySet<string>[];

const without = (sets: Sets, names: readonly string[]): Set<string>[] =>
  sets.map((s) => {
    const out = new Set(s);
    names.forEach((n) => out.delete(n));
    return out;
  });

export type SelfCall = { readonly at?: Span; readonly args: readonly Term[]; readonly candidates: readonly number[] };

/** Parameter positions on which every recursive call decreases. */
export const decreasing = (calls: readonly SelfCall[], arity: number): readonly number[] =>
  Array.from({ length: arity }, (_, i) => i).filter((i) => calls.every((c) => c.candidates.includes(i)));

/**
 * The variable a term is a field of, if it is one: reading a field of a
 * one-case type is a match with a single arm that returns one of its binders.
 * A field of a field counts as a field of the outermost value.
 */
const fieldRoot = (t: Term): string | null => {
  if (t.k !== "match" || t.arms.length !== 1) return null;
  const arm = t.arms[0]!;
  if (arm.body.k !== "var" || !arm.binders.some(([, name]) => name === (arm.body as { name: string }).name)) return null;
  return t.scrut.k === "var" ? t.scrut.name : fieldRoot(t.scrut);
};

/** A call from one member of a recursive group to another. `pairs` holds "i,j" when the call shrinks: the callee's parameter j receives something smaller than the caller's parameter i. */
type GroupCall = { readonly from: string; readonly to: string; readonly at?: Span; readonly args: readonly Term[]; readonly pairs: ReadonlySet<string> };

/** The definitions that call each other in a circle with `name`, itself included. Empty when it is not recursive. */
export const groupOf = (prog: Program, name: string): readonly string[] => {
  const members = [...prog.defs.keys()].filter((other) => other !== name && reaches(prog, name, other) && reaches(prog, other, name));
  return members.length || reaches(prog, name, name) ? [name, ...members].sort() : [];
};

const MAX_ASSIGNMENTS = 100_000;

/**
 * Termination of a recursive group. Each function gets one parameter; every
 * call inside the group must pass, in the callee's parameter, something
 * smaller than the caller's. Then that one value shrinks along every chain of
 * calls, so no chain is infinite.
 */
export const checkTermination = (prog: Program, def: Def): void => {
  const group = groupOf(prog, def.name);
  if (group.length === 0) return;
  const members = group.map((name) => prog.defs.get(name)!);
  const constant = members.find((m) => m.params === null);
  if (constant)
    bail("T0304", constant.at ?? def.at, group.length === 1 ? `constant \`${shortName(constant.name)}\` is defined in terms of itself` : `constant \`${shortName(constant.name)}\` and ${group.filter((n) => n !== constant.name).map((n) => `\`${shortName(n)}\``).join(", ")} are defined in terms of each other`, {
      label: "a constant has no argument that could get smaller",
    });
  const inGroup = new Set(group);
  const names = group.map((n) => `\`${shortName(n)}\``);
  const calls: GroupCall[] = [];

  for (const member of members) {
    const params = member.params!;

    /** What is known on the way to a call: the conditions of the branches taken, and what local names stand for. */
    type Path = { readonly facts: readonly Term[]; readonly lets: ReadonlyMap<string, Term> };
    /** A name that is bound again no longer means what the facts say about it. */
    const shadow = (path: Path, names: readonly string[]): Path => {
      if (names.length === 0) return path;
      const gone = new Set(names);
      const mentions = (t: Term): boolean => [...freeVars(t)].some((n) => gone.has(n));
      const lets = new Map<string, Term>();
      for (const [name, value] of path.lets) if (!gone.has(name) && !mentions(value)) lets.set(name, value);
      return { facts: path.facts.filter((f) => !mentions(f)), lets };
    };

    const walk = (t: Term, same: Sets, smaller: Sets, path: Path): void => {
      switch (t.k) {
        case "ref":
          if (inGroup.has(t.name))
            bail("T0303", t.at ?? member.at, `\`${shortName(t.name)}\` is passed as a value inside ${group.length === 1 ? "its own body" : `the body of \`${shortName(member.name)}\`, which it calls back`}`, {
              label: "a recursive function may only be called directly",
            });
          return;
        case "var":
        case "int":
        case "bool":
        case "str":
        case "num":
          return;
        case "app":
          if (t.fn.k === "ref" && inGroup.has(t.fn.name)) {
            const callee = prog.defs.get(t.fn.name)!;
            const pairs = new Set<string>();
            if (callee.params!.length === t.args.length)
              t.args.forEach((a, j) => {
                if (a.k === "var") smaller.forEach((set, i) => set.has(a.name) && pairs.add(`${i},${j}`));
                // A field of a value that stands for a parameter, or is smaller than it, is smaller than the parameter.
                const root = fieldRoot(a);
                if (root !== null) smaller.forEach((set, i) => (set.has(root) || same[i]!.has(root)) && pairs.add(`${i},${j}`));
                // An integer is smaller when the conditions on the way here show it is non-negative and below the parameter.
                if (callee.params![j]!.type.k !== "int") return;
                const value = subst(a, path.lets);
                const facts = path.facts.map((f) => subst(f, path.lets));
                params.forEach((p, i) => {
                  if (p.type.k !== "int" || !same[i]!.has(p.name)) return;
                  const goal: Term = { k: "if", cond: prim("le", { k: "int", v: 0n }, value), then: prim("lt", value, { k: "var", name: p.name }), else: FALSE };
                  if (decideArith(facts, goal)) pairs.add(`${i},${j}`);
                });
              });
            calls.push({ from: member.name, to: t.fn.name, at: t.at, args: t.args, pairs });
          } else walk(t.fn, same, smaller, path);
          t.args.forEach((a) => walk(a, same, smaller, path));
          return;
        case "ctor":
          t.fields.forEach(([, f]) => walk(f, same, smaller, path));
          return;
        case "prim":
          t.args.forEach((a) => walk(a, same, smaller, path));
          return;
        case "if":
          walk(t.cond, same, smaller, path);
          walk(t.then, same, smaller, { ...path, facts: [...path.facts, t.cond] });
          walk(t.else, same, smaller, { ...path, facts: [...path.facts, prim("not", t.cond)] });
          return;
        case "lam": {
          const bound = t.params.map((p) => p.name);
          walk(t.body, without(same, bound), without(smaller, bound), shadow(path, bound));
          return;
        }
        case "let": {
          walk(t.value, same, smaller, path);
          const s = without(same, [t.name]);
          const m = without(smaller, [t.name]);
          if (t.value.k === "var") {
            const from = t.value.name;
            same.forEach((set, i) => set.has(from) && s[i]!.add(t.name));
            smaller.forEach((set, i) => set.has(from) && m[i]!.add(t.name));
          }
          const root = fieldRoot(t.value);
          if (root !== null) for (let i = 0; i < params.length; i++) if (same[i]!.has(root) || smaller[i]!.has(root)) m[i]!.add(t.name);
          const inner = shadow(path, [t.name]);
          const value = subst(t.value, path.lets);
          // A value that mentions the name it is bound to means an older variable of that name: it is not recorded.
          walk(t.body, s, m, freeVars(value).has(t.name) ? inner : { facts: inner.facts, lets: new Map([...inner.lets, [t.name, value]]) });
          return;
        }
        case "match": {
          walk(t.scrut, same, smaller, path);
          for (const arm of t.arms) {
            const bound = arm.binders.map(([, n]) => n);
            const s = without(same, bound);
            const m = without(smaller, bound);
            if (t.scrut.k === "var") {
              const from = t.scrut.name;
              for (let i = 0; i < params.length; i++) if (same[i]!.has(from) || smaller[i]!.has(from)) bound.forEach((n) => m[i]!.add(n));
            }
            walk(arm.body, s, m, shadow(path, bound));
          }
          return;
        }
      }
    };
    walk(
      member.body,
      params.map((p) => new Set([p.name])),
      params.map(() => new Set<string>()),
      { facts: [], lets: new Map() },
    );
  }

  // Choose one parameter per function so that every call shrinks.
  const choice = new Map<string, number>();
  let tried = 0;
  const fits = (): boolean =>
    calls.every((c) => {
      const i = choice.get(c.from);
      const j = choice.get(c.to);
      return i === undefined || j === undefined || c.pairs.has(`${i},${j}`);
    });
  const assign = (index: number): boolean => {
    if (index === members.length) return true;
    const member = members[index]!;
    for (let i = 0; i < member.params!.length; i++) {
      if (tried++ > MAX_ASSIGNMENTS) return false;
      choice.set(member.name, i);
      if (fits() && assign(index + 1)) return true;
    }
    choice.delete(member.name);
    return false;
  };
  if (assign(0)) return;

  const bad = calls.find((c) => c.pairs.size === 0) ?? calls[0]!;
  const alone = group.length === 1;
  bail("T0301", bad.at ?? def.at, alone ? `cannot show that \`${shortName(def.name)}\` terminates` : `cannot show that ${names.join(" and ")} terminate`, {
    label: bad.pairs.size === 0 ? "this recursive call is not on a smaller argument" : "no one parameter gets smaller on every call",
    notes: [{ label: "call", text: `${shortName(bad.to)}(${bad.args.map((a) => show(a)).join(", ")})` }],
    help: alone
      ? [
          "recurse on a field taken out of a parameter by `x.tag === ...`, `switch (x.tag)` or `xs.length === 0`",
          "or recurse on a bigint that the surrounding conditions show is non-negative and smaller: `n <= 0n ? base : f(n - 1n)`",
          "every recursive call must shrink the same parameter",
        ]
      : [
          "each function in the group needs one parameter, and every call inside the group must pass a field taken out of the caller's parameter into the callee's",
          "for a bigint, the surrounding conditions must show the value passed is non-negative and smaller",
          "a call that passes the parameter on unchanged does not count, even if the callee then shrinks it",
        ],
  });
};

const reaches = (prog: Program, from: string, to: string): boolean => {
  const seen = new Set<string>();
  const stack = [from];
  while (stack.length) {
    const name = stack.pop()!;
    const def = prog.defs.get(name);
    if (!def) continue;
    for (const next of refsOf(def.body)) {
      if (next === to) return true;
      if (!seen.has(next)) {
        seen.add(next);
        stack.push(next);
      }
    }
  }
  return false;
};
