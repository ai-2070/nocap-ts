// Termination. A recursive definition must call itself on a value that is
// structurally smaller in one fixed parameter, and may not take part in mutual
// recursion. Proofs use the same rule for their inductive uses of a law.

import { bail } from "./fail.ts";
import { show, shortName } from "./show.ts";
import { refsOf, type Def, type Program, type Span, type Term } from "./term.ts";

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

export const checkTermination = (prog: Program, def: Def): void => {
  if (def.params === null) {
    if (reaches(prog, def.name, def.name)) bail("T0304", def.at, `constant \`${shortName(def.name)}\` is defined in terms of itself`);
    return;
  }
  for (const other of refsOf(def.body)) {
    if (other !== def.name && reaches(prog, other, def.name))
      bail("T0302", def.at, `\`${shortName(def.name)}\` and \`${shortName(other)}\` call each other`, {
        label: "mutual recursion is not supported",
        help: ["merge them into one function with an extra parameter that selects which to run"],
      });
  }
  if (!refsOf(def.body).has(def.name)) return;

  const self = def.name;
  const arity = def.params.length;
  const calls: SelfCall[] = [];

  const walk = (t: Term, same: Sets, smaller: Sets): void => {
    switch (t.k) {
      case "ref":
        if (t.name === self)
          bail("T0303", t.at ?? def.at, `\`${shortName(self)}\` is passed as a value inside its own body`, {
            label: "a recursive function may only call itself directly",
          });
        return;
      case "var":
      case "int":
      case "bool":
      case "str":
        return;
      case "app":
        if (t.fn.k === "ref" && t.fn.name === self) {
          const candidates: number[] = [];
          t.args.forEach((a, i) => {
            if (a.k === "var" && smaller[i]?.has(a.name)) candidates.push(i);
          });
          calls.push({ at: t.at, args: t.args, candidates });
        } else walk(t.fn, same, smaller);
        t.args.forEach((a) => walk(a, same, smaller));
        return;
      case "ctor":
        t.fields.forEach(([, f]) => walk(f, same, smaller));
        return;
      case "prim":
        t.args.forEach((a) => walk(a, same, smaller));
        return;
      case "if":
        walk(t.cond, same, smaller);
        walk(t.then, same, smaller);
        walk(t.else, same, smaller);
        return;
      case "lam": {
        const names = t.params.map((p) => p.name);
        walk(t.body, without(same, names), without(smaller, names));
        return;
      }
      case "let": {
        walk(t.value, same, smaller);
        const s = without(same, [t.name]);
        const m = without(smaller, [t.name]);
        if (t.value.k === "var") {
          const from = t.value.name;
          same.forEach((set, i) => set.has(from) && s[i]!.add(t.name));
          smaller.forEach((set, i) => set.has(from) && m[i]!.add(t.name));
        }
        walk(t.body, s, m);
        return;
      }
      case "match": {
        walk(t.scrut, same, smaller);
        for (const arm of t.arms) {
          const names = arm.binders.map(([, n]) => n);
          const s = without(same, names);
          const m = without(smaller, names);
          if (t.scrut.k === "var") {
            const from = t.scrut.name;
            for (let i = 0; i < arity; i++) if (same[i]!.has(from) || smaller[i]!.has(from)) names.forEach((n) => m[i]!.add(n));
          }
          walk(arm.body, s, m);
        }
        return;
      }
    }
  };

  walk(
    def.body,
    def.params.map((p) => new Set([p.name])),
    def.params.map(() => new Set<string>()),
  );

  if (decreasing(calls, arity).length > 0) return;
  const bad = calls.find((c) => c.candidates.length === 0) ?? calls[0]!;
  bail("T0301", bad.at ?? def.at, `cannot show that \`${shortName(self)}\` terminates`, {
    label: "this recursive call is not on a structurally smaller argument",
    notes: [{ label: "call", text: `${shortName(self)}(${bad.args.map((a) => show(a)).join(", ")})` }],
    help: [
      "recurse on a field taken out of a parameter by `x.tag === ...`, `switch (x.tag)` or `xs.length === 0`",
      "every recursive call must shrink the same parameter",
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
