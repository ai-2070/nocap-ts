// Counterexample search. Laws are executable, so a law that is false can be
// shown false: enumerate values of its parameters and evaluate the statement.
// Small values come first, smallest first. A bug often hangs on one value that
// the code names, such as "admin" or a limit of 1000n, so a second pass uses the
// literals in the law and in the definitions it mentions. The order is fixed
// and nothing is random, so the same law always yields the same counterexample.

import { gaveUp, normalizer } from "../kernel/norm.ts";
import { sha256Hex } from "../claim/sha256.ts";
import { CONS, LIST, NIL, childrenOf, dataOf, numText, termKey, type LawDecl, type Program, type Term, type Type } from "../kernel/term.ts";
import { ctorFields } from "../kernel/types.ts";

/** Evaluation steps for one instance, and for the whole search of one law. */
const INSTANCE_FUEL = 50_000;
const SEARCH_FUEL = 1_500_000;
/** The pass with literals gets less: it goes through its combinations fairly, so what it finds it finds early. */
const LITERAL_FUEL = 400_000;
const MAX_INSTANCES = 3_000;
const MAX_DEPTH = 4;
const PER_TYPE = 40;
/** A law's own parameters get more room than the values nested inside them. */
const PER_PARAMETER = 400;
const LIST_ELEMENTS = 3;
/** With literals, sequences are built from more values and stay shorter. */
const LIST_ELEMENTS_WITH_LITERALS = 6;
/** Literals of one type that are tried: those of the law first, then those of what it mentions. */
const MAX_LITERALS = 60;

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

/** Like `product`, but in order of how far into the lists it goes, so that a cap leaves out no list entirely. */
const fairProduct = <T>(lists: readonly (readonly T[])[], cap: number): T[][] => {
  const out: T[][] = [];
  const furthest = lists.reduce((sum, list) => sum + list.length - 1, 0);
  const room = lists.map((_, i) => lists.slice(i + 1).reduce((sum, list) => sum + list.length - 1, 0));
  const pick = (i: number, left: number, prefix: readonly T[]): void => {
    if (i === lists.length) {
      out.push([...prefix]);
      return;
    }
    // Only indices that the lists still to come can add up to `left` with.
    for (let at = Math.max(0, left - room[i]!); at <= Math.min(left, lists[i]!.length - 1) && out.length < cap; at++) pick(i + 1, left - at, [...prefix, lists[i]![at]!]);
  };
  if (lists.some((list) => list.length === 0)) return out;
  for (let total = 0; total <= furthest && out.length < cap; total++) pick(0, total, []);
  return out;
};

/** Values that a law and the definitions it mentions name, in the order they are met. */
export type Literals = { readonly ints: readonly bigint[]; readonly strings: readonly string[]; readonly numbers: readonly number[] };

/** For a number also its neighbours: the bug may be on either side of a limit. */
export const literalsOf = (prog: Program, law: LawDecl): Literals => {
  const ints = new Set<bigint>();
  const strings = new Set<string>();
  const numbers = new Map<string, number>();
  const seen = new Set<string>();
  const bodies: Term[] = [law.body];
  for (const body of bodies) {
    const stack = [body];
    while (stack.length) {
      const t = stack.pop()!;
      if (t.k === "int") for (const v of [t.v, t.v - 1n, t.v + 1n]) ints.add(v);
      else if (t.k === "str") strings.add(t.v);
      else if (t.k === "num") for (const v of [t.v, t.v - 1, t.v + 1]) numbers.set(termKey({ k: "num", v }), v);
      else if (t.k === "ref" && !seen.has(t.name)) {
        seen.add(t.name);
        const def = prog.defs.get(t.name);
        if (def) bodies.push(def.body);
      }
      stack.push(...[...childrenOf(t)].reverse());
    }
  }
  const some = <T>(found: Iterable<T>, known: readonly T[]): T[] => [...found].filter((v) => !known.some((k) => Object.is(k, v))).slice(0, MAX_LITERALS);
  return { ints: some(ints, INTS), strings: some(strings, STRINGS), numbers: some(numbers.values(), NUMBERS) };
};

/**
 * What a search depends on: two laws with the same key are searched in the same
 * way, with the same outcome. `rules` stands for the code that evaluates and
 * searches, `statement` is the hash of the law with everything it mentions.
 * That hash does not see the order in which the fields of an object are
 * written, which is the order in which their literals are tried.
 */
export const searchKey = (rules: readonly string[], statement: string, prog: Program, law: LawDecl): string => {
  const { ints, strings, numbers } = literalsOf(prog, law);
  return sha256Hex(["nocap-ts-search-v1", ...rules, statement, ints.join(","), JSON.stringify(strings), numbers.map(numText).join(",")].join("\n"));
};

/** One of each in turn, a literal first: the first pass has tried the small values by themselves. */
const mixed = <T>(literals: readonly T[], small: readonly T[]): T[] => Array.from({ length: Math.max(literals.length, small.length) }, (_, i) => [...literals.slice(i, i + 1), ...small.slice(i, i + 1)]).flat();

/**
 * Closed values of a type, built from at most `depth` nested constructors:
 * smallest first, or, when there are literals to use, those and small ones in turn.
 */
export const valuesOf = (prog: Program, type: Type, depth: number, cap: number = PER_TYPE, literals?: Literals): readonly Term[] => {
  const combine = literals ? fairProduct : product;
  switch (type.k) {
    case "int":
      if (literals) return mixed(literals.ints, INTS).slice(0, cap).map((v) => ({ k: "int", v }) as Term);
      return INTS.slice(0, Math.min(cap, depth + 2)).map((v) => ({ k: "int", v }) as Term);
    case "bool":
      return [
        { k: "bool", v: true },
        { k: "bool", v: false },
      ];
    case "str":
      if (literals) return mixed(literals.strings, STRINGS).slice(0, cap).map((v) => ({ k: "str", v }) as Term);
      return STRINGS.slice(0, Math.min(cap, depth + 1)).map((v) => ({ k: "str", v }) as Term);
    case "num":
      if (literals) return mixed(literals.numbers, NUMBERS).slice(0, cap).map((v) => ({ k: "num", v }) as Term);
      return NUMBERS.slice(0, Math.min(cap, depth <= 0 ? 4 : NUMBERS.length)).map((v) => ({ k: "num", v }) as Term);
    case "never":
    case "tvar":
      return [];
    case "fn": {
      // Constant functions are enough to refute many laws about higher-order code.
      const results = valuesOf(prog, type.result, depth, literals ? 4 : 2, literals);
      return results.map((body) => ({ k: "lam", params: type.params.map((p, i) => ({ name: `a${i}`, type: p })), body }) as Term);
    }
    case "data": {
      const decl = dataOf(prog, type.name);
      if (!decl) return [];
      if (type.name === LIST) {
        // Sequences over a few element values, shortest first. A run of events is such a sequence.
        const elems = valuesOf(prog, type.args[0] ?? { k: "never" }, depth - 1, cap, literals).slice(0, literals ? LIST_ELEMENTS_WITH_LITERALS : LIST_ELEMENTS);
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
        const choices = fields.map((f) => valuesOf(prog, f.type, depth - 1, cap, literals));
        return combine(choices, cap).map((combo) => ({ k: "ctor", tag: ctor.tag, fields: fields.map((f, i) => [f.name, combo[i]!] as const) }) as Term);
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
  const seen = new Set<string>();
  const small = search(prog, law, seen);
  if (small) return small;
  const literals = literalsOf(prog, law);
  return literals.ints.length + literals.strings.length + literals.numbers.length > 0 ? search(prog, law, seen, literals) : null;
};

/** One pass, with steps and instances of its own. `seen` holds what has been tried. */
const search = (prog: Program, law: LawDecl, seen: Set<string>, literals?: Literals): Counterexample | null => {
  const fuel = literals ? LITERAL_FUEL : SEARCH_FUEL;
  let spent = 0;
  let tried = 0;
  for (let depth = 0; depth <= MAX_DEPTH; depth++) {
    const choices = law.params.map((p) => valuesOf(prog, p.type, depth, PER_PARAMETER, literals));
    if (choices.some((c) => c.length === 0)) continue;
    for (const combo of (literals ? fairProduct : product)(choices, MAX_INSTANCES)) {
      if (tried >= MAX_INSTANCES || spent >= fuel) return null;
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
