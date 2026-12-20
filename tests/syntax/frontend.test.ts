import { expect, test } from "bun:test";
import { checkProgram } from "../../src/kernel/check.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import type { Term } from "../../src/kernel/term.ts";
import { fromDisk, fromText } from "./load.ts";

const names = (m: ReadonlyMap<string, unknown>) => [...m.keys()].map((k) => k.slice(k.lastIndexOf(":") + 1)).sort();

test("the examples and the prelude are in the subset and pass the kernel", () => {
  const e = fromDisk("examples/nat/nat.ts", "examples/sort/sort.ts", "prelude/list.ts");
  expect([...e.rejected]).toEqual([]);
  expect([...checkProgram(e.prog)].map(([k, f]) => `${k}: ${f.code} ${f.title}`)).toEqual([]);
  expect(names(e.prog.defs)).toEqual(["add", "all", "append", "count", "filter", "foldr", "insert", "isEven", "isSorted", "length", "map", "mul", "reverse", "sort", "succ", "sum", "zero"]);
});

test("elaborated code evaluates like the source", () => {
  const e = fromDisk("examples/sort/sort.ts", "prelude/list.ts");
  const n = normalizer(e.prog, new Map(), { fuel: 100_000 });
  const list = (...xs: bigint[]): Term => xs.reduceRight<Term>((tail, x) => ({ k: "ctor", tag: "::", fields: [["head", { k: "int", v: x }], ["tail", tail]] }), { k: "ctor", tag: "[]", fields: [] });
  const call = (name: string, ...args: Term[]): Term => ({ k: "app", fn: { k: "ref", name }, args });
  expect(show(n.norm(call("examples/sort/sort.ts:sort", list(3n, 1n, 2n))))).toBe("[1n, 2n, 3n]");
  expect(show(n.norm(call("examples/sort/sort.ts:isSorted", list(1n, 3n, 2n))))).toBe("false");
  expect(show(n.norm(call("prelude/list.ts:reverse", list(1n, 2n, 3n))))).toBe("[3n, 2n, 1n]");
  expect(show(n.norm(call("prelude/list.ts:length", list(1n, 2n, 3n))))).toBe("3n");
});

const gate = (body: string): string => {
  const e = fromText({ "m.ts": `export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };\n${body}` });
  const d = e.rejected.get("m.ts:f");
  if (d) return d.code;
  const f = checkProgram(e.prog).get("m.ts:f");
  return f ? f.code : "ok";
};

test("the gate names what is outside the subset", () => {
  const cases: [string, string][] = [
    ["export const f = (x: bigint): bigint => x + 1n;", "ok"],
    ["export const f = (x: number): number => x + 1;", "ok"],
    ["export const f = (x: bigint): bigint => { let y = x; y += 1n; return y; };", "S0101"],
    ["export const f = (xs: readonly bigint[]): readonly bigint[] => { const out: bigint[] = []; out.push(1n); return out; };", "S0104"],
    ["export const f = (x: bigint): bigint => { for (;;) {} };", "S0103"],
    ["export const f = (x: bigint): bigint => { throw new Error('no'); };", "S0106"],
    ["export const f = (x: bigint): bigint => { console.log(x); return x; };", "S0104"],
    ["export const f = (x: bigint): bigint => Date.now() > 0 ? x : x;", "S0111"],
    ["export const f = (x: bigint): bigint => x / 2n;", "S0112"],
    ["export const f = (x: any): bigint => 1n;", "S0108"],
    ["export const f = (x: bigint): bigint => (x as bigint);", "S0108"],
    ["export const f = (x) => x;", "S0115"],
    ["export const f = (x: bigint) => x;", "S0115"],
    ["export const f = (n: Nat): Nat => n.pred;", "S0116"],
    ["export const f = (xs: readonly bigint[]): bigint => xs[0];", "S0116"],
    ["export const f = (xs: readonly bigint[]): bigint => xs[1];", "S0116"],
    ["export const f = (xs: readonly bigint[], ys: readonly bigint[]): readonly bigint[] => [...xs, ...ys];", "S0117"],
    ["export const f = (x: bigint): string => `${x}`;", "S0113"],
    ["export const f = (x: bigint): boolean => x == 1n;", "S0114"],
    ["export const f = (n: Nat): boolean => n === n;", "T0141"],
    ["export const f = (a: string, b: string): string => a + b;", "T0100"],
    ["export const f = (n: Nat): Nat => f(n);", "T0301"],
    ["export const f = (n: Nat): bigint => { switch (n.tag) { case \"zero\": return 0n; } };", "S0123"],
    ["export async function f(x: bigint): Promise<bigint> { return x; }", "S0107"],
    ["export class f {}", "S0105"],
    ["export const f = (x: bigint): bigint => (Number(x) > 0 ? x : x);", "S0131"],
    ["export const f = (x: bigint): bigint => Math.abs(1n);", "T0100"],
    ["export const f = (x: bigint): bigint => missing(x);", "S0201"],
  ];
  expect(cases.map(([src]) => gate(src))).toEqual(cases.map(([, code]) => code));
});

test("a declaration outside the subset does not disturb its neighbours", () => {
  const e = fromText({
    "m.ts": [
      "import { readFileSync } from 'node:fs';",
      "let counter = 0",
      "export const good = (x: bigint): bigint => x + 1n",
      "export function bump(): void { counter++; console.log(`n=${counter}`, /re[/]x/.test('a')); }",
      "class Thing { n = 1; get x() { return this.n } }",
      "export const alsoGood = (x: bigint): bigint => good(good(x));",
    ].join("\n"),
  });
  expect(names(e.prog.defs)).toEqual(["alsoGood", "good"]);
  expect(names(e.rejected)).toEqual(["Thing", "bump", "counter"]);
});

test("code outside the subset only takes away the names it may declare or change", () => {
  const e = fromText({
    "m.ts": [
      "const a = Math.random(), { b, c: [d] } = load(), e = 1;",
      "let total = 0, limit = Infinity;",
      "function tick() { total += Math.floor(total); other = 1; }",
      "toString();",
      "export function f(x: number): number { return Math.floor(x); }",
      "export const g = (x: number): number => Math.min(x, Infinity);",
      "export const h = (a: bigint, b: bigint): boolean => a < b ? b > (a) : b > a;",
    ].join("\n"),
  });
  expect(names(e.prog.defs)).toEqual(["f", "g", "h"]);
  expect(names(e.rejected)).toEqual(["a", "b", "c", "d", "e", "limit", "tick", "total"]);
});

test("a constant may read what has run before it", () => {
  const e = fromText({
    "a.ts": 'import { b, g } from "./b.ts";\nexport const c: bigint = f(b) + g(1n);\nexport function f(x: bigint): bigint { return x; }\nexport const later = (): bigint => last;\nexport const last: bigint = 1n;',
    "b.ts": 'import type { T } from "./a.ts";\nexport const b: bigint = 1n;\nexport const g = (x: bigint): bigint => x;',
    // Functions may call across a circle of imports, as long as no constant needs them while the modules load.
    "x.ts": 'import { y } from "./y.ts";\nexport const x = (n: bigint): bigint => y(n);',
    "y.ts": 'import { one } from "./z.ts";\nimport { x } from "./x.ts";\nexport const two: bigint = one + one;\nexport const y = (n: bigint): bigint => n + two;',
    "z.ts": "export const one: bigint = 1n;",
  });
  expect([...e.rejected]).toEqual([]);
});

test("a definition that is rejected is not in the program", () => {
  const e = fromText({
    "m.ts": `export function f(x: bigint): bigint { return x; }
f = (x: bigint): bigint => x + 1n;
export const c: bigint = d;
export const d: bigint = 1n;
export const pt: readonly bigint[] = [1n];
(pt as any)[0] = 2n;
`,
  });
  expect(names(e.rejected)).toEqual(["c", "f", "pt"]);
  expect(names(e.prog.defs)).toEqual(["d"]);
});

test("the labels of one body may include `default`, and a case may be a block", () => {
  const sources = [
    'switch (n.tag) { default: case "zero": return 1n; }',
    'switch (n.tag) { case "zero": default: return 1n; }',
    'switch (n.tag) { default: return 1n; case "zero": return 0n; }',
    'switch (n.tag) { case "zero": { const a: bigint = 1n; return a; } case "succ": { const a: bigint = 2n; return a; } }',
    'switch (n.tag) { case "zero": return 0n; default: } return 1n;',
  ];
  expect(sources.map((body) => gate(`export const f = (n: Nat): bigint => { ${body} };`))).toEqual(sources.map(() => "ok"));
});
