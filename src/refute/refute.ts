// Counterexample search. Laws are executable, so a law that is false can be
// shown false: enumerate small values of its parameters, smallest first, and
// evaluate the statement. The order is fixed and nothing is random, so the
// same law always yields the same counterexample.

import { gaveUp, normalizer } from "../kernel/norm.ts";
import { CONS, LIST, NIL, dataOf, termKey, type LawDecl, type Program, type Term, type Type } from "../kernel/term.ts";
import { ctorFields } from "../kernel/types.ts";

/** Evaluation steps for one instance, and for the whole search of one law. */
const INSTANCE_FUEL = 50_000;
const SEARCH_FUEL = 1_500_000;
const MAX_INSTANCES = 3_000;
const MAX_DEPTH = 4;
const PER_TYPE = 40;
/** A law's own parameters get more room than the values nested inside them. */
const PER_PARAMETER = 400;
const LIST_ELEMENTS = 3;

const INTS: readonly bigint[] = [0n, 1n, 2n, -1n, 3n, -2n];
const STRINGS: readonly string[] = ["", "a", "b", "ab"];
/** Small values first, then the ones where floats stop behaving like numbers. */
const NUMBERS: readonly number[] = [0, 1, -1, 0.5, 0.1, 0.2, 0.3, -0, NaN, Infinity];

const product = <T>(lists: readonly (readonly T[])[], cap: number): T[][] => {
  let out: T[][] = [[]];
  for (const list of lists) {
    const next: T[][] = [];
    for (const prefix of out) for (const item of list) if (next.length < cap) next.push([...prefix, item]);
    out = next;
  }
  return out;
};

/** Closed values of a type, smallest first, built from at most `depth` nested constructors. */
export const valuesOf = (prog: Program, type: Type, depth: number, cap: number = PER_TYPE): readonly Term[] => {
  switch (type.k) {
    case "int":
      return INTS.slice(0, Math.min(cap, depth + 2)).map((v) => ({ k: "int", v }) as Term);
    case "bool":
      return [
        { k: "bool", v: true },
        { k: "bool", v: false },
      ];
    case "str":
      return STRINGS.slice(0, Math.min(cap, depth + 1)).map((v) => ({ k: "str", v }) as Term);
    case "num":
      return NUMBERS.slice(0, Math.min(cap, depth <= 0 ? 4 : NUMBERS.length)).map((v) => ({ k: "num", v }) as Term);
    case "never":
    case "tvar":
      return [];
    case "fn": {
      // Constant functions are enough to refute many laws about higher-order code.
      const results = valuesOf(prog, type.result, depth, 2);
      return results.map((body) => ({ k: "lam", params: type.params.map((p, i) => ({ name: `a${i}`, type: p })), body }) as Term);
    }
    case "data": {
      const decl = dataOf(prog, type.name);
      if (!decl) return [];
      if (type.name === LIST) {
        // Sequences over a few element values, shortest first. A run of events is such a sequence.
        const elems = valuesOf(prog, type.args[0] ?? { k: "never" }, depth - 1, cap).slice(0, LIST_ELEMENTS);
        const out: Term[] = [{ k: "ctor", tag: NIL, fields: [] }];
        let layer: Term[] = [out[0]!];
        for (let length = 1; length <= depth && out.length < cap && elems.length > 0; length++) {
          const next: Term[] = [];
          // Build by prepending, so that lists of one length come in lexicographic order.
          for (const head of elems) for (const tail of layer) next.push({ k: "ctor", tag: CONS, fields: [["head", head], ["tail", tail]] });
          out.push(...next);
          layer = next;
        }
        return out.slice(0, cap);
      }
      // One list per case, then taken in turn, so that no case crowds out the others.
      const perCase: Term[][] = decl.ctors.map((ctor) => {
        const fields = ctorFields(decl, ctor, type.args);
        if (fields.length === 0) return [{ k: "ctor", tag: ctor.tag, fields: [] } as Term];
        if (depth <= 0) return [];
        const choices = fields.map((f) => valuesOf(prog, f.type, depth - 1, cap));
        return product(choices, cap).map((combo) => ({ k: "ctor", tag: ctor.tag, fields: fields.map((f, i) => [f.name, combo[i]!] as const) }) as Term);
      });
      const out: Term[] = [];
      for (let i = 0; out.length < cap && perCase.some((list) => i < list.length); i++) for (const list of perCase) if (i < list.length && out.length < cap) out.push(list[i]!);
      return out;
    }
  }
};

export type Counterexample = { readonly values: readonly (readonly [string, Term])[] };

/** Searches for arguments that make the law's statement evaluate to `false`. */
export const refute = (prog: Program, law: LawDecl): Counterexample | null => {
  let spent = 0;
  let tried = 0;
  const seen = new Set<string>();
  for (let depth = 0; depth <= MAX_DEPTH; depth++) {
    const choices = law.params.map((p) => valuesOf(prog, p.type, depth, PER_PARAMETER));
    if (choices.some((c) => c.length === 0)) continue;
    for (const combo of product(choices, MAX_INSTANCES)) {
      if (tried >= MAX_INSTANCES || spent >= SEARCH_FUEL) return null;
      const budget = { fuel: INSTANCE_FUEL };
      const n = normalizer(prog, new Map(), budget);
      const env = new Map<string, Term>();
      try {
        const args = combo.map((value) => n.norm(value));
        // `JSON.stringify` would take `-0` for `0`, and `NaN` for `Infinity`.
        const id = args.map((a) => termKey(a)).join("|");
        if (seen.has(id)) continue;
        seen.add(id);
        tried++;
        law.params.forEach((p, i) => env.set(p.name, args[i]!));
        const result = n.norm(law.body, env);
        if (result.k === "bool" && !result.v) return { values: law.params.map((p, i) => [p.name, args[i]!] as const) };
      } catch (e) {
        if (!gaveUp(e)) throw e;
      } finally {
        spent += INSTANCE_FUEL - Math.max(0, budget.fuel);
      }
    }
  }
  return null;
};
