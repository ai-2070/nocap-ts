// Runs laws as ordinary code, on many values. For what a proof cannot reach: a
// law is a function, so it can be called whatever the functions it mentions are
// written with.
//
// That is a test and never more. Nothing here is seen by `check`, and nothing
// from here is called proved. Loading the code is up to the caller, so this file
// stays pure; what runs is the project's own code, which may not be.
//
// The values are the same on every run: small ones, then those that the code
// names, then ones made up from both with a fixed seed.

import { show } from "./kernel/show.ts";
import { ctorFields } from "./kernel/types.ts";
import { CONS, ITERABLE, LIST, MAP, NIL, SET, caseOf, dataOf, isLiteralTag, isTupleName, isOpaque, isSome, termKey, type Param, type Program, type Span, type Term, type Type } from "./kernel/term.ts";
import { canonical } from "./refute/canonical.ts";
import { fairProduct, literalsOf, valuesOf, type Literals } from "./refute/refute.ts";
import { elaborate, resolveImport, type Resolutions } from "./syntax/elaborate.ts";
import { flatten, lex, type Tok } from "./syntax/lexer.ts";
import { importsOf, parseModule } from "./syntax/parser.ts";
import { Reject } from "./syntax/ast.ts";

/** How often a law is run, and how many of those are with small values and with values the code names. */
const RUNS = 2_000;
const SMALL = 400;
const NAMED = 400;
/** How often a failing law is run again to find smaller values for which it fails. */
const SHRINKS = 2_000;
const MAX_DEPTH = 4;

/** A law to be run. Without `params`, `reason` says why no values can be made for it. */
export type Runnable = {
  readonly law: string;
  readonly file: string;
  readonly axiom: boolean;
  readonly params: readonly Param[] | null;
  readonly reason?: string;
  readonly literals: Literals;
};

export type TestStatus = "tested" | "failed" | "untested";

export type TestResult = {
  readonly law: string;
  readonly file: string;
  /** An axiom is a statement that nobody proves, which makes it worth running. */
  readonly axiom: boolean;
  /** `tested`: it returned `true` each time. That is no proof. */
  readonly status: TestStatus;
  readonly runs: number;
  /** Runs in which the code ran out of stack. Like a proof, a law says nothing about those: they are left out of `runs`. */
  readonly deep?: number;
  /** Set when there are so few inputs that every one of them was run. Still no proof: the code ran, and that is all. */
  readonly every?: true;
  /** Only when it failed: the arguments, and what came of them. */
  readonly counterexample?: Readonly<Record<string, string>>;
  readonly outcome?: string;
  /** Only when it was not run. */
  readonly reason?: string;
};

export type TestReport = {
  /** Not the name that a report of `check` has, so that neither is taken for the other. */
  readonly tool: "nocap-ts test";
  /** True only when there is at least one law, all of them were run and none failed. Never that one is proved. */
  readonly ok: boolean;
  readonly summary: Readonly<Record<TestStatus, number>>;
  readonly results: readonly TestResult[];
};

/** The literals in source text. */
const literalsIn = (file: string, text: string): Literals => {
  const ints: bigint[] = [];
  const strings: string[] = [];
  const numbers: number[] = [];
  try {
    for (const t of flatten(lex(file, text))) {
      if (t.kind === "str") strings.push(t.value);
      else if (t.kind === "bigint") ints.push(BigInt(t.value));
      else if (t.kind === "num") numbers.push(Number(t.value.replaceAll("_", "")));
    }
  } catch (e) {
    if (!(e instanceof Reject)) throw e;
  }
  return { ints: ints.flatMap((v) => [v, v - 1n, v + 1n]), strings, numbers: numbers.flatMap((v) => [v, v - 1, v + 1]) };
};

const MAX_LITERALS = 80;
const joined = (all: readonly Literals[]): Literals => ({
  ints: [...new Set(all.flatMap((l) => l.ints))].slice(0, MAX_LITERALS),
  strings: [...new Set(all.flatMap((l) => l.strings))].slice(0, MAX_LITERALS),
  numbers: [...new Set(all.flatMap((l) => l.numbers))].slice(0, MAX_LITERALS),
});

/** The part of a law after its `=>`, if it is written as one call with a function in it. */
const bodyIn = (file: string, text: string, law: Span): { readonly start: number; readonly end: number } | null => {
  let toks: readonly Tok[];
  try {
    toks = lex(file, text).filter((t) => t.start >= law.start && t.end <= law.end);
  } catch (e) {
    if (!(e instanceof Reject)) throw e;
    return null;
  }
  let depth = 0;
  let start: number | null = null;
  for (const t of toks) {
    if (t.kind !== "punct") continue;
    if (["(", "[", "{"].includes(t.text)) depth++;
    else if ([")", "]", "}"].includes(t.text) && --depth === 0) return start === null ? null : { start, end: t.start };
    else if (t.text === "=>" && depth === 1) start ??= t.end;
  }
  return null;
};

/** The laws and axioms of the given files, and the types to make values from. */
export const runnables = (files: ReadonlyMap<string, string>, resolutions: Resolutions = new Map()): { readonly prog: Program; readonly laws: readonly Runnable[] } => {
  const read = (texts: ReadonlyMap<string, string>) => elaborate([...texts].map(([file, text]) => parseModule(file, text)), resolutions);
  const written = read(files);
  // What cannot be read is often in the body, and only the parameters matter here. So those laws are read again without one.
  const bare = new Map(files);
  for (const l of [...written.badLaws].filter((l) => !l.params).sort((a, b) => b.whole.start - a.whole.start)) {
    const text = bare.get(l.file)!;
    const body = bodyIn(l.file, text, l.whole);
    if (body) bare.set(l.file, `${text.slice(0, body.start)} true${text.slice(body.end)}`);
  }
  const again = [...bare].some(([file, text]) => files.get(file) !== text) ? read(bare) : null;
  const E = again ?? written;
  const unread = new Map(written.badLaws.map((l) => [l.name, l] as const));
  const named = new Map<string, Literals>();
  const of = (file: string): Literals => {
    const known = named.get(file) ?? literalsIn(file, files.get(file) ?? "");
    named.set(file, known);
    return known;
  };
  /** What the files that a file imports name. The law is mostly about those. */
  const near = (file: string): readonly Literals[] =>
    importsOf(file, files.get(file) ?? "").flatMap((spec) => {
      const to = resolveImport(new Set(files.keys()), file, spec, resolutions);
      return to.k === "file" ? [of(to.file)] : [];
    });
  const spanned = (file: string, at: Span): Literals => literalsIn(file, (files.get(file) ?? "").slice(at.start, at.end));
  const good = E.laws.map((l): Runnable & { readonly at: number } => ({
    law: l.short,
    file: l.file,
    axiom: l.axiom,
    params: l.decl.params.filter((p) => !isOpaque(p.name)),
    literals: joined([literalsOf(E.prog, l.decl), ...[unread.get(l.decl.name)].flatMap((was) => (was ? [spanned(l.file, was.whole)] : [])), ...near(l.file)]),
    at: l.decl.at?.start ?? 0,
  }));
  const bad = E.badLaws.map((l): Runnable & { readonly at: number } => ({
    law: l.short,
    file: l.file,
    axiom: l.axiom,
    params: l.params ?? null,
    ...(l.params ? {} : { reason: l.diag.title }),
    literals: joined([spanned(l.file, (unread.get(l.name) ?? l).whole), ...near(l.file)]),
    at: l.at.start,
  }));
  const order = [...files.keys()];
  const laws = [...good, ...bad].sort((a, b) => order.indexOf(a.file) - order.indexOf(b.file) || a.at - b.at);
  return { prog: E.prog, laws: laws.map(({ at: _, ...l }) => l) };
};

/** The JavaScript value that a closed term stands for. Made anew for each run, since code may change it. */
export const toJs = (t: Term): unknown => {
  switch (t.k) {
    case "int":
    case "bool":
    case "str":
    case "num":
      return t.v;
    case "lam":
      return () => toJs(t.body);
    case "ctor": {
      if (isLiteralTag(t.tag)) return JSON.parse(t.tag);
      if (t.tag === "?null") return null;
      if (t.tag === "?undefined") return undefined;
      if (isSome(t.tag)) return toJs(t.fields[0]![1]);
      if (isTupleName(t.tag)) return t.fields.map(([, f]) => toJs(f));
      if (t.tag === ITERABLE) return itemsOf(t.fields[0]![1]).map(toJs);
      if (t.tag === SET) return new Set(itemsOf(t.fields[0]![1]).map(toJs));
      if (t.tag === MAP) {
        const values = itemsOf(t.fields[1]![1]);
        return new Map(itemsOf(t.fields[0]![1]).map((k, i) => [toJs(k), toJs(values[i]!)]));
      }
      if (t.tag === NIL || t.tag === CONS) {
        const out: unknown[] = [];
        for (let rest: Term = t; rest.k === "ctor" && rest.tag === CONS; rest = field(rest, "tail")) out.push(toJs(field(rest, "head")));
        return out;
      }
      const { field: name, value } = caseOf(t.tag);
      const fields = t.fields.map(([n, f]) => [n, toJs(f)] as const).filter(([, v]) => v !== undefined);
      return { ...(t.tag === "" ? {} : { [name]: value }), ...Object.fromEntries(fields) };
    }
    default:
      throw new Error("not a closed value");
  }
};
const field = (t: Term & { k: "ctor" }, name: string): Term => t.fields.find(([n]) => n === name)![1];
const listOf = (items: readonly Term[]): Term => items.reduceRight<Term>((tail, head) => ({ k: "ctor", tag: CONS, fields: [["head", head], ["tail", tail]] }), { k: "ctor", tag: NIL, fields: [] });
const itemsOf = (t: Term): Term[] => {
  const out: Term[] = [];
  for (let rest = t; rest.k === "ctor" && rest.tag === CONS; rest = field(rest, "tail")) out.push(field(rest, "head"));
  return out;
};

/** The first values of a type, with as little nesting as it needs. */
const smallest = (prog: Program, type: Type): readonly Term[] => {
  for (let depth = 0; depth <= MAX_DEPTH + 2; depth++) {
    const found = valuesOf(prog, type, depth, 12);
    if (found.length) return found;
  }
  return [];
};

/** Makes values up. The same seed gives the same ones. */
const maker = (prog: Program, literals: Literals) => {
  let seed = 20_200_613;
  const below = (n: number): number => {
    seed = (Math.imul(seed, 1_103_515_245) + 12_345) >>> 0;
    return Math.floor((seed / 2 ** 32) * n);
  };
  const pick = <T>(xs: readonly T[]): T => xs[below(xs.length)]!;
  const text = (): string => {
    const words = literals.strings.length ? literals.strings : ["a"];
    switch (below(6)) {
      case 0:
        return "";
      case 1:
        return ` ${pick(words)} `;
      case 2:
        return pick(words).toUpperCase();
      case 3:
        return pick(words) + pick([" ", "-", "\n", ""]) + pick(words);
      case 4:
        return Array.from({ length: 1 + below(6) }, () => pick([..."abzAZ019 _-./\u00e9"])).join("");
      default:
        return pick(words);
    }
  };
  // Mostly small: code that counts down by recursion runs out of stack on large ones.
  const count = (): number => pick([below(4), below(20), below(1_000), -below(10), -below(1_000), below(8) ? below(100) : below(2 ** 31)]);
  const make = (type: Type, depth: number): Term => {
    switch (type.k) {
      case "int":
        return { k: "int", v: literals.ints.length && below(2) ? pick(literals.ints) : BigInt(count()) };
      case "num":
        return { k: "num", v: literals.numbers.length && below(2) ? pick(literals.numbers) : below(8) === 0 ? pick([NaN, -0, Infinity, -Infinity, 2 ** 53, Number.MAX_SAFE_INTEGER]) : count() / pick([1, 1, 1, 2, 10]) };
      case "str":
        return { k: "str", v: text() };
      case "bool":
        return { k: "bool", v: below(2) === 0 };
      case "fn":
        return { k: "lam", params: type.params.map((t, i) => ({ name: `a${i}`, type: t })), body: make(type.result, depth - 1) };
      case "data": {
        if (depth <= 0) return pick(smallest(prog, type));
        if (type.name === LIST) return listOf(Array.from({ length: below(6) }, () => make(type.args[0]!, depth - 1)));
        const decl = dataOf(prog, type.name)!;
        const ctor = pick(decl.ctors);
        return { k: "ctor", tag: ctor.tag, fields: ctorFields(decl, ctor, type.args).map((f) => [f.name, make(f.type, depth - 1)] as const) };
      }
      default:
        throw new Error("no value has this type");
    }
  };
  return make;
};

/** Values a little smaller than this one, the smallest first. */
const smaller = (prog: Program, type: Type, t: Term): readonly Term[] => {
  if (t.k === "str" && t.v !== "") return ["", t.v.slice(0, t.v.length >> 1), t.v.slice(1), t.v.slice(0, -1)].filter((v) => v !== t.v).map((v) => ({ k: "str", v }));
  if (t.k === "num") return [0, 1, Math.trunc(t.v / 2), t.v - Math.sign(t.v)].filter((v) => Number.isFinite(v) && Math.abs(v) < Math.abs(Number.isNaN(t.v) ? Infinity : t.v)).map((v) => ({ k: "num", v: v + 0 }));
  if (t.k === "int") return [0n, 1n, t.v / 2n, t.v - (t.v > 0n ? 1n : -1n)].filter((v) => (v < 0n ? -v : v) < (t.v < 0n ? -t.v : t.v)).map((v) => ({ k: "int", v }));
  if (t.k !== "ctor" || type.k !== "data") return [];
  if (type.name === LIST) {
    const items = itemsOf(t);
    const without = items.map((_, i) => listOf(items.filter((_x, j) => j !== i)));
    return [...without, ...items.flatMap((x, i) => smaller(prog, type.args[0]!, x).map((y) => listOf(items.map((z, j) => (j === i ? y : z)))))];
  }
  const decl = dataOf(prog, type.name)!;
  const at = decl.ctors.findIndex((c) => c.tag === t.tag);
  // A missing value comes first in its type.
  const simpler = decl.ctors.slice(0, at).filter((c) => c.fields.length === 0).map((c): Term => ({ k: "ctor", tag: c.tag, fields: [] }));
  const fields = ctorFields(decl, decl.ctors[at]!, type.args);
  return [...simpler, ...t.fields.flatMap(([name, v], i) => smaller(prog, fields.find((f) => f.name === name)!.type, v).map((w): Term => ({ ...t, fields: t.fields.map((f, j) => (j === i ? ([name, w] as const) : f)) })))];
};

const outOfStack = (e: unknown): boolean => e instanceof RangeError && /call stack|too much recursion/i.test(e.message);

const messageOf = (e: unknown): string => {
  try {
    return (e instanceof Error ? `${e.name}: ${e.message}` : String(e)).split("\n")[0]!.slice(0, 300);
  } catch {
    return "something that has no text";
  }
};

/** What is said of a law that did not return: the last values it was given. */
export const stuck = (l: Runnable, runs: number, args: Readonly<Record<string, string>>, seconds: number): TestResult => ({ law: l.law, file: l.file, axiom: l.axiom, status: "failed", runs, counterexample: args, outcome: `did not return within ${seconds} s` });

/**
 * Runs one law. `holds` is its statement, as the project's own code has it.
 * `trying` hears of each run before it starts: a run may never end.
 */
/**
 * Every value of a type, when there are no more than `limit`: booleans, strings
 * of a union, `T | null` and objects of such. Null for any other type.
 */
export const everyValue = (prog: Program, type: Type, limit: number): readonly Term[] | null => {
  const go = (t: Type, depth: number): readonly Term[] | null => {
    if (depth > 8) return null;
    if (t.k === "bool") return [{ k: "bool", v: false }, { k: "bool", v: true }];
    if (t.k !== "data" || t.name === LIST || t.name === SET || t.name === MAP) return null;
    const decl = dataOf(prog, t.name);
    if (!decl) return null;
    const out: Term[] = [];
    for (const ctor of decl.ctors) {
      let rows: (readonly (readonly [string, Term])[])[] = [[]];
      for (const f of ctorFields(decl, ctor, t.args)) {
        const values = go(f.type, depth + 1);
        if (values === null || rows.length * values.length > limit) return null;
        rows = rows.flatMap((row) => values.map((v) => [...row, [f.name, v] as const]));
      }
      for (const fields of rows) out.push({ k: "ctor", tag: ctor.tag, fields });
      if (out.length > limit) return null;
    }
    return out;
  };
  return go(type, 0);
};

/** Every combination of every value of each parameter, when there are no more than `limit` in all. */
const everyInput = (prog: Program, params: readonly Param[], limit: number): readonly (readonly Term[])[] | null => {
  let rows: (readonly Term[])[] = [[]];
  for (const p of params) {
    const values = everyValue(prog, p.type, limit);
    if (values === null || rows.length * values.length > limit) return null;
    rows = rows.flatMap((row) => values.map((v) => [...row, v]));
  }
  return rows;
};

export const tryLaw = (prog: Program, l: Runnable, holds: (...args: unknown[]) => unknown, trying: (runs: number, args: Readonly<Record<string, string>>) => void = () => {}): TestResult => {
  const about = { law: l.law, file: l.file, axiom: l.axiom };
  const { params } = l;
  if (!params) return { ...about, status: "untested", runs: 0, reason: l.reason ?? "its parameters cannot be read" };
  const empty = params.find((p) => smallest(prog, p.type).length === 0);
  if (empty) return { ...about, status: "untested", runs: 0, reason: `no value can be made for \`${empty.name}\`` };
  let deep = 0;
  /** The values as JavaScript has them, or null for one it could not have. */
  const real = (args: readonly Term[]): readonly Term[] | null => {
    const out = args.map(canonical);
    return out.some((a) => a === null) ? null : (out as Term[]);
  };
  /** Null when it returned `true`, "deep" when it ran out of stack. */
  const problem = (args: readonly Term[]): string | null => {
    trying(runs, Object.fromEntries(params.map((p, i) => [p.name, show(args[i]!)])));
    try {
      const result = holds(...args.map(toJs));
      if (result === true) return null;
      return typeof (result as { then?: unknown } | null | undefined)?.then === "function" ? "returned a promise: a law gives its answer at once" : `returned ${result === false ? "false" : `something other than true or false`}`;
    } catch (e) {
      return outOfStack(e) ? "deep" : `threw ${messageOf(e)}`;
    }
  };
  const seen = new Set<string>();
  let runs = 0;
  const failing = (args: readonly Term[]): string | null => {
    const key = args.map((a) => termKey(a)).join("|");
    if (seen.has(key)) return null;
    seen.add(key);
    runs++;
    const why = problem(args);
    if (why !== "deep") return why;
    runs--;
    deep++;
    return null;
  };
  const failed = (first: readonly Term[], why: string): TestResult => {
    let args = first;
    let outcome = why;
    // Only values with the same outcome count, so that one bug is not taken for another.
    for (let left = SHRINKS; left > 0; ) {
      let found = false;
      search: for (const [i, p] of params.entries())
        for (const v of smaller(prog, p.type, args[i]!)) {
          if (left-- <= 0) break search;
          const next = real(args.map((a, j) => (i === j ? v : a)));
          if (!next || problem(next) !== outcome) continue;
          args = next;
          found = true;
          break search;
        }
      if (!found) break;
    }
    return { ...about, status: "failed", runs, ...(deep ? { deep } : {}), counterexample: Object.fromEntries(params.map((p, i) => [p.name, show(args[i]!)])), outcome };
  };
  // Few enough inputs: all of them, and nothing else.
  const all = everyInput(prog, params, RUNS);
  if (all) {
    for (const args of all) {
      const why = failing(args);
      if (why) return failed(args, why);
    }
    if (runs === 0) return { ...about, status: "untested", runs, deep, reason: "the code ran out of stack for every value" };
    return { ...about, status: "tested", runs, ...(deep ? { deep } : params.length ? { every: true } : {}) };
  }
  const passes: readonly (readonly [number, Literals | undefined])[] = [[SMALL, undefined], [SMALL + NAMED, l.literals]];
  for (const [until, literals] of passes)
    for (let depth = 0; depth <= MAX_DEPTH && runs < until; depth++) {
      const choices = params.map((p) => valuesOf(prog, p.type, depth, 100, literals));
      for (const made of fairProduct(choices, until)) {
        if (runs >= until) break;
        const args = real(made);
        if (!args) continue;
        const why = failing(args);
        if (why) return failed(args, why);
      }
    }
  const make = maker(prog, l.literals);
  // Few values may be all there are, so the tries are counted too.
  for (let tries = 0; tries < RUNS && runs < RUNS; tries++) {
    const args = real(params.map((p) => make(p.type, MAX_DEPTH)));
    if (!args) continue;
    const why = failing(args);
    if (why) return failed(args, why);
  }
  if (runs === 0) return { ...about, status: "untested", runs, deep, reason: "the code ran out of stack for every value" };
  return { ...about, status: "tested", runs, ...(deep ? { deep } : {}) };
};

export const testReport = (results: readonly TestResult[]): TestReport => {
  const count = (s: TestStatus): number => results.filter((r) => r.status === s).length;
  return { tool: "nocap-ts test", ok: results.length > 0 && results.every((r) => r.status === "tested"), summary: { tested: count("tested"), failed: count("failed"), untested: count("untested") }, results };
};

export const renderTests = (report: TestReport): string => {
  if (report.results.length === 0) return "not ok: no laws found";
  const [wide, wider] = [Math.max(...report.results.map((r) => r.status.length)), Math.max(...report.results.map((r) => r.law.length))];
  const out = report.results.map((r) => `${r.status.padEnd(wide)}  ${r.law.padEnd(wider)}  ${r.file}  ${r.status === "untested" ? r.reason : `${r.runs} run${r.runs === 1 ? "" : "s"}${r.every ? `, every input there is` : ""}`}${r.deep ? `, ${r.deep} more out of stack` : ""}${r.axiom ? " (an axiom)" : ""}`);
  for (const r of report.results)
    if (r.status === "failed") out.push("", `\`${r.law}\` ${r.outcome} for`, ...Object.entries(r.counterexample ?? {}).map(([name, value]) => `  ${name} = ${value}`));
  const { tested, failed, untested } = report.summary;
  const counts = [[tested, "tested"], [failed, "failed"], [untested, "untested"]].filter(([n]) => n !== 0).map(([n, s]) => `${n} ${s}`).join(", ");
  out.push("", `${report.ok ? "ok" : "not ok"}: ${counts}. These are tests: they can find a law false, and prove none`);
  return out.join("\n");
};
