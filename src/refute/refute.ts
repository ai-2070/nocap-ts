// Counterexample search. Laws are executable, so a law that is false can be
// shown false: enumerate values of its parameters and evaluate the statement.
// Small values come first, smallest first. A bug often hangs on one value that
// the code names, such as "admin" or a limit of 1000n, so a second pass uses the
// literals in the law and in the definitions it mentions. A law over large records
// has too many combinations for either, so a third pass starts from unknown
// values and fills in only what evaluation asks for. The order is fixed
// and nothing is random, so the same law always yields the same counterexample.

import { gaveUp, normalizer, rootBlocker } from "../kernel/norm.ts";
import { sha256Hex } from "../claim/sha256.ts";
import { CONS, LIST, NIL, childrenOf, dataOf, freeVars, numText, subst, termKey, type LawDecl, type Program, type Term, type Type } from "../kernel/term.ts";
import { ctorFields } from "../kernel/types.ts";

/** Evaluation steps for one instance, and for the whole search of one law. */
const INSTANCE_FUEL = 50_000;
const SEARCH_FUEL = 1_500_000;
/** The pass with literals gets less: it goes through its combinations fairly, so what it finds it finds early. */
const LITERAL_FUEL = 400_000;
/** What the pass that fills in values on demand may spend, and how much it tries for one unknown. */
const DEMAND_FUEL = 200_000;
const MAX_DEMANDS = 2_000;
const PER_UNKNOWN = 12;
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
  const named = literals.ints.length + literals.strings.length + literals.numbers.length > 0 ? search(prog, law, seen, literals) : null;
  return named ?? onDemand(prog, law, literals);
};

/**
 * Evaluates the statement on unknown values. When evaluation waits for one,
 * tries the cases of its type, or a few values, with the cheapest choices
 * first. Fields that decide nothing are never looked at, which is what makes
 * laws over records with many of them searchable.
 */
const onDemand = (prog: Program, law: LawDecl, literals: Literals): Counterexample | null => {
  type State = { readonly args: readonly Term[]; readonly unknown: ReadonlyMap<string, { readonly type: Type; readonly depth: number }> };
  let count = 0;
  const fresh = (): string => `?${++count}`;
  const start = law.params.map((p) => ({ name: fresh(), type: p.type }));
  // Waiting states by cost: the sum of how far down its list each choice was.
  const waiting: State[][] = [[{ args: start.map((p) => ({ k: "var", name: p.name }) as Term), unknown: new Map(start.map((p) => [p.name, { type: p.type, depth: 0 }])) }]];
  let spent = 0;
  let demands = 0;

  /** The values to try for an unknown, with the unknowns that they bring. */
  const choices = (type: Type, depth: number): readonly { readonly value: Term; readonly parts: readonly (readonly [string, Type])[] }[] => {
    const decl = type.k === "data" ? dataOf(prog, type.name) : undefined;
    if (type.k !== "data") return valuesOf(prog, type, MAX_DEPTH, PER_UNKNOWN, literals).map((value) => ({ value, parts: [] }));
    if (!decl) return [];
    return decl.ctors.flatMap((ctor) => {
      const fields = ctorFields(decl, ctor, type.args).map((f) => ({ field: f.name, name: fresh(), type: f.type }));
      if (fields.length > 0 && depth > 2 * MAX_DEPTH) return [];
      return [{ value: { k: "ctor", tag: ctor.tag, fields: fields.map((f) => [f.field, { k: "var", name: f.name }] as const) } as Term, parts: fields.map((f) => [f.name, f.type] as const) }];
    });
  };

  /** The arguments with the smallest value for everything that is still unknown, if the statement is false for them. */
  const settled = (state: State): Counterexample | null => {
    const map = new Map<string, Term>();
    for (const [name, { type }] of state.unknown) {
      let value: Term | undefined;
      for (let depth = 0; depth <= MAX_DEPTH && value === undefined; depth++) value = valuesOf(prog, type, depth, 1)[0];
      if (value === undefined) return null;
      map.set(name, value);
    }
    const budget = { fuel: INSTANCE_FUEL };
    const n = normalizer(prog, new Map(), budget);
    const args = state.args.map((a) => n.norm(subst(a, map)));
    const result = n.norm(law.body, new Map(law.params.map((p, i) => [p.name, args[i]!] as const)));
    return result.k === "bool" && !result.v ? { values: law.params.map((p, i) => [p.name, args[i]!] as const) } : null;
  };

  for (let cost = 0; cost < waiting.length; cost++)
    // The list grows while it is read: a first choice costs nothing.
    for (let i = 0; i < (waiting[cost]?.length ?? 0); i++) {
      if (demands++ >= MAX_DEMANDS || spent >= DEMAND_FUEL) return null;
      const state = waiting[cost]![i]!;
      const budget = { fuel: INSTANCE_FUEL };
      try {
        const n = normalizer(prog, new Map(), budget, state.unknown);
        const result = n.norm(law.body, new Map(law.params.map((p, j) => [p.name, state.args[j]!] as const)));
        if (result.k === "bool") {
          if (result.v) continue;
          const found = settled(state);
          if (found) return found;
          continue;
        }
        const of = (t: Term | null): string | undefined => (t ? [...freeVars(t)].find((name) => state.unknown.has(name)) : undefined);
        const name = of(rootBlocker(n, result)) ?? of(result);
        if (name === undefined) continue;
        const { type, depth } = state.unknown.get(name)!;
        choices(type, depth).forEach(({ value, parts }, k) => {
          const unknown = new Map(state.unknown);
          unknown.delete(name);
          for (const [part, partType] of parts) unknown.set(part, { type: partType, depth: depth + 1 });
          (waiting[cost + k] ??= []).push({ args: state.args.map((a) => subst(a, new Map([[name, value]]))), unknown });
        });
      } catch (e) {
        if (!gaveUp(e)) throw e;
      } finally {
        spent += INSTANCE_FUEL - Math.max(0, budget.fuel);
      }
    }
  return null;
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
