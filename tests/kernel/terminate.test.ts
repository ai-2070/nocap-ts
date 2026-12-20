import { expect, test } from "bun:test";
import { checkProgram } from "../../src/kernel/check.ts";
import { groupOf } from "../../src/kernel/terminate.ts";
import { prim, tInt, type Def, type Term } from "../../src/kernel/term.ts";
import { hasher } from "../../src/claim/claim.ts";
import { fromText } from "../syntax/load.ts";

const NAT = `export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };\n`;
const failures = (body: string): Record<string, string> => {
  const e = fromText({ "m.ts": NAT + body });
  expect([...e.rejected]).toEqual([]);
  return Object.fromEntries([...checkProgram(e.prog)].map(([k, f]) => [k.slice(5), `${f.code}: ${f.title}`]));
};

const EVEN_ODD = `export const isEven = (n: Nat): boolean => (n.tag === "zero" ? true : isOdd(n.pred));
export const isOdd = (n: Nat): boolean => (n.tag === "zero" ? false : isEven(n.pred));
`;

test("functions that call each other on smaller values are accepted", () => {
  expect(failures(EVEN_ODD)).toEqual({});
  const e = fromText({ "m.ts": NAT + EVEN_ODD });
  expect(groupOf(e.prog, "m.ts:isEven")).toEqual(["m.ts:isEven", "m.ts:isOdd"]);
});

test("a group is accepted when each function shrinks its own chosen parameter", () => {
  // f shrinks its second parameter into g's first; g shrinks its first into f's second.
  expect(
    failures(`export const f = (keep: bigint, n: Nat): bigint => (n.tag === "zero" ? keep : g(n.pred, keep + 1n));
export const g = (n: Nat, keep: bigint): bigint => (n.tag === "zero" ? keep : f(keep, n.pred));
`),
  ).toEqual({});
});

test("a call that passes the argument on unchanged is rejected, in both members", () => {
  const out = failures(`export const ping = (n: Nat): boolean => pong(n);
export const pong = (n: Nat): boolean => (n.tag === "zero" ? true : ping(n.pred));
`);
  expect(out).toEqual({ ping: "T0301: cannot show that `ping` and `pong` terminate", pong: "T0301: cannot show that `ping` and `pong` terminate" });
});

test("shrinking different things on different calls is rejected", () => {
  const out = failures(`export const left = (a: Nat, b: Nat): boolean => (a.tag === "zero" ? true : right({ tag: "succ", pred: b }, a.pred));
export const right = (a: Nat, b: Nat): boolean => (b.tag === "zero" ? true : left({ tag: "succ", pred: a }, b.pred));
`);
  expect(Object.keys(out)).toEqual(["left", "right"]);
});

test("a recursive function passed as a value, and a constant in a circle, are rejected", () => {
  expect(failures(`export const apply = (f: (n: Nat) => boolean, n: Nat): boolean => f(n);
export const a = (n: Nat): boolean => (n.tag === "zero" ? true : apply(b, n.pred));
export const b = (n: Nat): boolean => (n.tag === "zero" ? false : a(n.pred));
`).a).toStartWith("T0303");
  expect(failures(`export const k: bigint = h(0n);\nexport const h = (n: bigint): bigint => k + n;\n`).k).toStartWith("T0304");
});

test("groups that only differ after many calls have different hashes", () => {
  // Each call reads one element. The two versions first answer differently for [false, false, true, false].
  const group = (next: string): string => `export const f0 = (w: readonly boolean[]): boolean => w.length === 0 ? true : w[0] ? f0(w.slice(1)) : f2(w.slice(1));
export const f1 = (w: readonly boolean[]): boolean => w.length === 0 ? false : w[0] ? ${next}(w.slice(1)) : f0(w.slice(1));
export const f2 = (w: readonly boolean[]): boolean => w.length === 0 ? false : w[0] ? f0(w.slice(1)) : f1(w.slice(1));
`;
  const hash = (next: string): string => hasher(fromText({ "m.ts": group(next) }).prog).defHash("m.ts:f0");
  expect(hash("f1")).not.toBe(hash("f2"));
  expect(hash("f1")).toBe(hash("f1"));
});

test("a long chain of functions is hashed and checked quickly", () => {
  const e = fromText({ "m.ts": Array.from({ length: 1500 }, (_, i) => `export const f${i} = (x: bigint): bigint => ${i ? `f${i - 1}(x)` : "x"};`).join("\n") });
  expect(hasher(e.prog).defHash("m.ts:f1499")).toMatch(/^[0-9a-f]{64}$/);
  expect([...checkProgram(e.prog)]).toEqual([]);
}, 20_000);

test("the hash of a recursive group does not depend on which member is reached first", () => {
  const e = fromText({ "m.ts": NAT + EVEN_ODD });
  const first = hasher(e.prog);
  const evenFirst = [first.defHash("m.ts:isEven"), first.defHash("m.ts:isOdd")];
  const second = hasher(e.prog);
  const oddFirst = [second.defHash("m.ts:isOdd"), second.defHash("m.ts:isEven")].reverse();
  expect(evenFirst).toEqual(oddFirst);
  expect(evenFirst[0]).not.toBe(evenFirst[1]);
  // Renaming the functions does not change the hashes.
  const renamed = hasher(fromText({ "m.ts": NAT + EVEN_ODD.replaceAll("isEven", "ev").replaceAll("isOdd", "od") }).prog);
  expect([renamed.defHash("m.ts:ev"), renamed.defHash("m.ts:od")]).toEqual(evenFirst);
});

test("types that mention each other hash the same whichever is reached first, and under renaming", () => {
  const types = `export type Tree = { readonly tag: "node"; readonly value: bigint; readonly kids: Forest };
export type Forest = { readonly tag: "none" } | { readonly tag: "more"; readonly first: Tree; readonly rest: Forest };
`;
  const prog = fromText({ "m.ts": types }).prog;
  const a = hasher(prog);
  const treeFirst = [a.dataHash("m.ts:Tree"), a.dataHash("m.ts:Forest")];
  const b = hasher(prog);
  const forestFirst = [b.dataHash("m.ts:Forest"), b.dataHash("m.ts:Tree")].reverse();
  expect(treeFirst).toEqual(forestFirst);
  expect(treeFirst[0]).not.toBe(treeFirst[1]);
  const renamed = hasher(fromText({ "m.ts": types.replaceAll("Tree", "T").replaceAll("Forest", "F") }).prog);
  expect([renamed.dataHash("m.ts:T"), renamed.dataHash("m.ts:F")]).toEqual(treeFirst);
});

test("reading a field of a one-case value counts as getting smaller", () => {
  expect(
    failures(`export type Rose = { readonly tag: "rose"; readonly kids: Roses };
export type Roses = { readonly tag: "end" } | { readonly tag: "and"; readonly first: Rose; readonly rest: Roses };
export const count = (r: Rose): bigint => 1n + countAll(r.kids);
export const countAll = (rs: Roses): bigint => (rs.tag === "end" ? 0n : count(rs.first) + countAll(rs.rest));
export const depthFirst = (r: Rose): bigint => { const kids: Roses = r.kids; return countAll(kids); };
`),
  ).toEqual({});
  // The value itself is not smaller than itself.
  expect(failures(`export type Box = { readonly tag: "box"; readonly inner: bigint };\nexport const spin = (b: Box): bigint => spin(b);\n`).spin).toStartWith("T0301");
});

const ints = (body: string): Record<string, string> => {
  const e = fromText({ "m.ts": body });
  expect([...e.rejected]).toEqual([]);
  return Object.fromEntries([...checkProgram(e.prog)].map(([k, f]) => [k.slice(5), f.code]));
};

test("recursion on a bigint needs a guard that shows the argument is non-negative and smaller", () => {
  const cases: [string, Record<string, string>][] = [
    ["export const f = (n: bigint): bigint => (n <= 0n ? 0n : f(n - 1n));", {}],
    ["export const f = (n: bigint): bigint => (0n < n ? f(n - 1n) : 0n);", {}],
    ["export const f = (n: bigint): bigint => (n > 10n ? f(n - 3n) : 0n);", {}],
    ["export const f = (n: bigint, acc: bigint): bigint => (n < 1n ? acc : f(n - 1n, acc + n));", {}],
    ["export const f = (n: bigint): bigint => { if (n <= 0n) return 0n; const m: bigint = n - 1n; return f(m); };", {}],
    ["export const f = (n: bigint, d: bigint): bigint => (n <= 0n || d <= 0n || n < d ? 0n : f(n - d, d));", {}],
    // Smaller, but possibly negative: the rule asks for a non-negative argument.
    ["export const f = (n: bigint, d: bigint): bigint => (n <= 0n || d <= 0n ? 0n : f(n - d, d));", { f: "T0301" }],
    ["export const f = (n: bigint): bigint => (n === 0n ? 0n : f(n - 1n));", { f: "T0301" }],
    ["export const f = (n: bigint): bigint => (n <= 0n ? 0n : f(n + 1n));", { f: "T0301" }],
    ["export const f = (n: bigint): bigint => (n <= 0n ? 0n : f(n));", { f: "T0301" }],
    ["export const f = (n: bigint): bigint => f(n - 1n);", { f: "T0301" }],
    ["export const f = (n: bigint): bigint => (n <= 0n ? f(n - 1n) : 0n);", { f: "T0301" }],
    ["export const f = (n: bigint, d: bigint): bigint => (n <= 0n ? 0n : f(n - d, d));", { f: "T0301" }],
    // The guard is about another name once n is bound again.
    ["export const g = (h: (k: bigint) => bigint): bigint => h(1n);\nexport const f = (n: bigint): bigint => (n <= 0n ? 0n : g((n: bigint): bigint => f(n - 1n)));", { f: "T0301" }],
    ["export const a = (n: bigint): bigint => (0n < n ? b(n - 1n) : 0n);\nexport const b = (n: bigint): bigint => (n < 1n ? 1n : a(n - 1n));", {}],
    ["export const a = (n: bigint): bigint => (0n < n ? b(n) : 0n);\nexport const b = (n: bigint): bigint => (n < 1n ? 1n : a(n - 1n));", { a: "T0301", b: "T0301" }],
  ];
  expect(cases.map(([src]) => ints(src))).toEqual(cases.map(([, out]) => out));
});

test("what a local name stands for is forgotten when a name in it is bound again", () => {
  // The front end rejects a `const` that reuses a name, so this is about core terms.
  const v = (name: string): Term => ({ k: "var", name });
  const one: Term = { k: "int", v: 1n };
  const minus = (a: Term, b: Term): Term => prim("sub", a, b);
  const bind = (name: string, value: Term, body: Term): Term => ({ k: "let", name, type: tInt, value, body });
  const codes = (body: Term): string[] => {
    const params = ["n", "m"].map((name) => ({ name, type: tInt }));
    const f: Def = { name: "f", tparams: [], params, result: tInt, body };
    return [...checkProgram({ datas: new Map(), defs: new Map([["f", f]]) }).values()].map((x) => x.code);
  };
  const call = (a: Term, b: Term): Term => ({ k: "app", fn: { k: "ref", name: "f" }, args: [a, b] });
  const when = (cond: Term, then: Term): Term => ({ k: "if", cond, then, else: one });
  // a = m - 1, called when 1 <= m: fine.
  expect(codes(bind("a", minus(v("m"), one), when(prim("le", one, v("m")), call(v("n"), v("a")))))).toEqual([]);
  // a = n - 1 for the old n. The test is about the new one, so f(9, 1) would call itself with 8.
  expect(codes(bind("a", minus(v("n"), one), bind("n", v("m"), when(prim("le", one, v("n")), call(v("a"), v("a"))))))).toEqual(["T0301"]);
  // A value that mentions the name it is bound to says nothing about that name.
  expect(codes(bind("n", minus(v("n"), v("n")), when(prim("le", one, v("m")), call(v("m"), v("n")))))).toEqual(["T0301"]);
});
