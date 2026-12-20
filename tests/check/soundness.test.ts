// Attacks that an earlier version accepted. Each `target` is false when run
// (or its code does not run at all), so no version may ever prove it. The
// sources are inline because several are not valid TypeScript.
import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { check } from "../../src/check.ts";
import { admit, checkLawProof, checkProgram } from "../../src/kernel/check.ts";
import { subst, tBool, tInt, tList, termKey, type DataDecl, type Def, type Program, type Term, type Type } from "../../src/kernel/term.ts";

const HEAD = `import { absurd, eq, have, implies, law, prove, refl, rewrite, cases } from "./nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
`;

/** Bun runs the first `f`. A lexer that lets `opener` open a comment sees only the second. */
const hidden = (opener: string, end: string): string => `
${opener}
export const f = (x: bigint): bigint => x + 1n;
${end} */ ; export const f = (x: bigint): bigint => x;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`;

// The search for counterexamples is not what rejects these: had the kernel accepted one, the run would say K0900.
const attacks: Record<string, string> = {
  "a renamed binder captures a generated name": `
export const all = (p: (x: bigint) => boolean, xs: readonly bigint[]): boolean => xs.length === 0 ? true : p(xs[0]) && all(p, xs.slice(1));
export const allTrue = law((zs: readonly bigint[]): boolean => all((z: bigint) => true, zs));
export const allTrueP = prove(allTrue, (zs) => cases(zs, { nil: () => refl, cons: ({ head, tail }) => rewrite(allTrue(tail), refl) }));
export const target = law((head: bigint, xs: readonly bigint[], zs: readonly bigint[]): boolean => xs.length === 0 ? true : implies(head === 1000003n, all((head: bigint) => head === xs[0], zs)));
export const p = prove(target, (head, xs, zs) => cases(xs, { nil: () => refl, cons: () => rewrite(allTrue(zs), refl) }));`,

  "a proof uses an ill-typed definition": `
export type Unit = { readonly tag: "zero" };
export const cast = (n: Nat): Unit => n;
export const target = law((n: Nat, k: bigint): boolean => implies(k === 1000003n, n.tag === "zero"));
export const p = prove(target, (n, k) => cases(cast(n), { zero: () => refl }));`,

  "a data type holds a function that takes the type": `
export type D = { readonly tag: "d"; readonly f: (d: D, b: Nat) => boolean } | { readonly tag: "e" };
export type F = (d: D, b: Nat) => boolean;
export const isZero = (n: Nat): boolean => n.tag === "zero";
export const pick = (d: D): F => d.tag === "d" ? d.f : (d: D, b: Nat): boolean => true;
export const callIt = (d: D, b: Nat): boolean => b.tag === "zero" ? true : pick(d)(d, b);
export const self = (d: D, b: Nat): boolean => b.tag === "zero" ? true : !callIt(d, b);
export const unf = law((d: D, b: Nat): boolean => implies(!isZero(b), self(d, b) === !callIt(d, b)));
export const unfP = prove(unf, (d, b) => cases(b, { zero: () => refl, succ: ({ pred }) => refl }));
export const beta = law((g: (d: D, b: Nat) => boolean, b: Nat): boolean => implies(!isZero(b), callIt({ tag: "d", f: g }, b) === g({ tag: "d", f: g }, b)));
export const betaP = prove(beta, (g, b) => cases(b, { zero: () => refl, succ: ({ pred }) => refl }));
export const target = law((b: Nat, k: bigint): boolean => implies(k === 1000003n, isZero(b)));
export const p = prove(target, (b, k) => cases(isZero(b), { true: (h) => refl, false: (h) =>
  have(self({ tag: "d", f: self }, b) === !callIt({ tag: "d", f: self }, b), rewrite(unf({ tag: "d", f: self }, b), refl), (h1) =>
  have(callIt({ tag: "d", f: self }, b) === self({ tag: "d", f: self }, b), rewrite(beta(self, b), refl), (h2) =>
  cases(self({ tag: "d", f: self }, b), { true: (h3) => absurd, false: (h3) => absurd }))) }));`,

  "functions are compared through a generic": `
export const same = <T,>(a: T, b: T): boolean => eq(a, b);
export const target = law((y: bigint): boolean => same((x: bigint): bigint => x, (x: bigint): bigint => x));
export const p = prove(target, (y) => refl);`,

  "functions are compared through a generic that calls a generic": `
export const same = <T,>(a: T, b: T): boolean => eq(a, b);
export const same2 = <T,>(a: T, b: T): boolean => same(a, b);
export const target = law((y: bigint): boolean => same2([(x: bigint): bigint => x], [(x: bigint): bigint => x]));
export const p = prove(target, (y) => refl);`,

  "two parameters share a name, so recursion need not end": `
export const f = (x: Nat, x: Nat): boolean => x.tag === "zero" ? true : !f(x.pred, { tag: "succ", pred: x });
export const target = law((x: Nat): boolean => eq(f(x, x), f(x, x)));
export const p = prove(target, (x) => refl);`,

  "a field name looks like a path": `
export type S = { readonly b: bigint };
export type R = { readonly tag: "r"; readonly a: S; readonly "a.b": bigint } | { readonly tag: "q" };
export const get = (x: R): bigint => x.tag === "r" ? x.a.b : 0n;
export const target = law((s: S, n: bigint): boolean => get({ tag: "r", a: s, "a.b": n }) === n);
export const p = prove(target, (s, n) => refl);`,

  "a const is read after its block ends": `
export const f = (y: bigint, c: boolean): bigint => { if (c) { return 0n; } else { const y: bigint = 5n; } return y; };
export const target = law((y: bigint): boolean => f(y, false) === 5n);
export const p = prove(target, (y) => refl);`,

  "a const is read in its own initializer": `
export const f = (x: bigint, c: boolean): bigint => { if (c) { const x: bigint = x + 1n; return x; } return x; };
export const target = law((x: bigint): boolean => f(x, true) === x + 1n);
export const p = prove(target, (x) => refl);`,

  "a comment ends at U+2028": `
export const f = (x: bigint): bigint => x // note\u2028 + 1n
;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,

  "a comment ends at a carriage return": `
export const f = (x: bigint): bigint => x // note\r + 1n
;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,

  "`return` ends at a line break": `
export const f = (x: bigint): bigint => { return
 x; };
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,

  "`__proto__` is not a field": `
export type R = { readonly tag: "r"; readonly __proto__: bigint };
export const g = (r: R): bigint => r.__proto__;
export const target = law((x: bigint): boolean => g({ tag: "r", __proto__: x }) === x);
export const p = prove(target, (x) => refl);`,

  "an array has no field `head`": `
export const f = (xs: readonly bigint[]): bigint => xs.length === 0 ? 0n : xs.head;
export const target = law((x: bigint): boolean => f([x]) === x);
export const p = prove(target, (x) => refl);`,

  "a template literal hides a comment": hidden('export const note = `${"}`/*"}`;', "//"),
  "a regular expression after `if (...)` opens a comment": hidden('if (false) /a\\/*b/.test("");', "//"),
  "a division is read as a regular expression": `
export const f = (x: bigint): bigint => x + 1n;
const of: number = 4;
const y = of / 1 /*
;export const f = (x: bigint): bigint => x;
*/ ;/x/;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "a string goes on after a backslash and CRLF": `
export const f = (x: bigint): bigint => x + 1n;
export const s: string = "a\\\r\nb"; /*
;export const f = (x: bigint): bigint => x;
// */
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "a string goes on after a backslash and U+2028": `
export const s: string = "a\\\u2028b";
export const target = law((y: bigint): boolean => s === "a\\u2028b");
export const p = prove(target, (y) => refl);`,

  "a constant has the name of a global with effects": `
export type P = { readonly a: bigint; readonly b: bigint };
export const document: P = { a: 1n, b: 2n };
export const target = law((x: bigint): boolean => eq(document.a, document.b));
export const p = prove(target, (x) => refl);`,
  "a method of `Infinity` is dropped": `
export const z: number = Infinity.constructor();
export const target = law((x: bigint): boolean => z === Infinity);
export const p = prove(target, (x) => refl);`,
  "`Math` is declared next to another name": `
const unused = 0, Math = { floor: (x: number): number => x + 1 };
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "`Math` is declared by a pattern": `
const { Math } = { Math: { floor: (x: number): number => x + 1 } };
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "`Math` is declared by a `var` in a block": `
{ var Math: any = { floor: (x: number): number => x + 1 }; }
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "`Infinity` is declared by a pattern": `
export const f = (x: bigint): number => Infinity;
const { Infinity } = { Infinity: 7 };
export const target = law((x: bigint): boolean => f(x) === 1 / 0);
export const p = prove(target, (x) => refl);`,
  "`Math.floor` is replaced": `
Math.floor = (x: number): number => x + 1;
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "`Math.floor` is replaced inside a template literal": `
const note = \`\${(Math.floor = (x: number): number => x + 1)}\`;
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "`Math` is changed under another type": `
(Math as any).floor = (x: number): number => x + 1;
export const target = law((x: bigint): boolean => Math.floor(1.5) === 1);
export const p = prove(target, (x) => refl);`,
  "a constant is changed under another type": `
export type P = { readonly x: bigint };
export const pt: P = { x: 1n };
export const getx = (p: P): bigint => p.x;
(pt as any).x = 2n;
export const target = law((x: bigint): boolean => getx(pt) === 1n);
export const p = prove(target, (x) => refl);`,
  "a function is assigned to under another type": `
export function f(x: bigint): bigint { return x; }
(f as any) = (x: bigint): bigint => x + 1n;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "a function is assigned to": `
export function f(x: bigint): bigint { return x; }
f = (x: bigint): bigint => x + 1n;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "a constant array grows": `
export const isEmpty = (ys: readonly bigint[]): boolean => ys.length === 0;
export const xs: bigint[] = [];
xs.push(2n);
export const target = law((x: bigint): boolean => isEmpty(xs));
export const p = prove(target, (x) => refl);`,
  "a field of a constant is assigned to": `
export type Cell = { x: bigint };
export const r: Cell = { x: 1n };
r.x = 2n;
export const get = (c: Cell): bigint => c.x;
export const target = law((x: bigint): boolean => get(r) === 1n);
export const p = prove(target, (x) => refl);`,
  "a name is declared twice": `
export const f = (x: bigint): bigint => x + 1n;
export const f = (x: bigint): bigint => x;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "a law is declared twice": `
export const target = law((x: bigint): boolean => x === x + 1n);
export const target = law((x: bigint): boolean => x === x);
export const p = prove(target, (x) => refl);`,
  "two parameters of an inner function share a name": `
export const target = law((x: bigint): boolean => ((m: bigint, m: bigint): bigint => m)(x, x + 1n) === x + 1n);
export const p = prove(target, (x) => refl);`,
  "`this` is counted as a parameter": `
export function f(this: bigint, x: bigint): bigint { return x; }
export const target = law((x: bigint): boolean => f(1n, 2n) === 2n);
export const p = prove(target, (x) => refl);`,
  "a record without a tag has the empty tag": `
export type P = { readonly x: bigint };
export const f = (p: P): boolean => p.tag === "";
export const target = law((p: P): boolean => f(p));
export const p = prove(target, (p) => refl);`,
  "an empty tag is no tag": `
export type P = { readonly x: bigint };
export const same = (a: P, b: P): boolean => eq(a, b);
export const target = law((x: bigint): boolean => same({ tag: "", x }, { x }));
export const p = prove(target, (x) => refl);`,
  "two comparisons are a call with type arguments": `
export const both = (a: boolean, b: boolean): boolean => a && b;
export const f = (a: bigint, b: bigint, c: bigint, d: bigint): boolean => both(a < b, c > (d));
export const target = law((x: bigint): boolean => f(1n, 2n, 4n, 3n));
export const p = prove(target, (x) => refl);`,

  "an object is taken for a string of a union": `
export type Role = "admin" | "member";
export const isAdmin = (r: Role): boolean => r === "admin";
export const target = law((k: bigint): boolean => isAdmin({ tag: "admin" }));
export const p = prove(target, (k) => refl);`,
  "an object whose tag looks like `null`": `
export type Odd = { readonly tag: "?null" } | { readonly tag: "x" };
export const none = (x: bigint | null): boolean => x === null;
export const target = law((k: bigint): boolean => none({ tag: "?null" }));
export const p = prove(target, (k) => refl);`,
  "a string of a union has a field `tag`": `
export type Role = "admin" | "member";
export const f = (r: Role): boolean => r.tag === "admin";
export const target = law((k: bigint): boolean => f("admin"));
export const p = prove(target, (k) => refl);`,
  "`null` inside a type parameter is told from `null` around it": `
export const isNone = <T,>(x: T | null): boolean => x === null;
export const f = (x: bigint | null): boolean => isNone(x);
export const target = law((k: bigint): boolean => !f(null));
export const p = prove(target, (k) => refl);`,
  "the field \`value\` of something that may be missing": `
export type Box = { readonly value: bigint };
export const f = (x: Box | null): bigint => x.value;
export const target = law((k: bigint): boolean => f({ value: k }) === k);
export const p = prove(target, (k) => refl);`,
  "numbers that may be missing are compared as the same value": `
export const same = (x: number | null, y: number | null): boolean => x === y;
export const target = law((x: number | null): boolean => same(x, x));
export const p = prove(target, (x) => cases(x, { null: () => refl, some: ({ value }) => refl }));`,
  "objects that may be missing are compared by identity": `
export type Box = { readonly value: bigint };
export const same = (x: Box | null, y: Box | null): boolean => x === y;
export const target = law((k: bigint): boolean => same({ value: k }, { value: k }));
export const p = prove(target, (k) => refl);`,
  "a narrowed name is used where another hides it": `
export const ap = (g: (x: bigint | null) => boolean): boolean => g(null);
export const f = (x: bigint | null): boolean => x === null ? false : ap((x: bigint | null): boolean => x !== null);
export const target = law((k: bigint): boolean => f(k));
export const p = prove(target, (k) => refl);`,
  "a case of the union is left out of the proof": `
export type Role = "admin" | "member" | "viewer";
export const f = (r: Role): boolean => r !== "viewer";
export const target = law((r: Role): boolean => f(r));
export const p = prove(target, (r) => cases(r, { admin: () => refl, member: () => refl }));`,
  "`??` is mixed with `||`": `
export const f = (x: boolean | null): boolean => x ?? false || true;
export const target = law((x: boolean | null): boolean => f(x));
export const p = prove(target, (x) => cases(x, { null: () => refl, some: ({ value }) => cases(value, { true: () => refl, false: () => refl }) }));`,

  "a type parameter is read as the alias of the same name": `
export type T = { readonly tag: "a" } | { readonly tag: "b" };
export type Opt<T> = T | { readonly tag: "none" };
export type X = { readonly tag: "x"; readonly n: bigint };
export const tagOf = (o: Opt<X>): string => o.tag;
export const target = law((o: Opt<X>): boolean => tagOf(o) !== "x");
export const p = prove(target, (o) => cases(o, { a: () => refl, b: () => refl, none: () => refl }));`,

  "`implies` guards a recursive call": `
export const f = (n: bigint): boolean => implies(0n < n, f(n - 1n));
export const target = law((n: bigint): boolean => f(n));
export const p = prove(target, (n) => cases(0n < n, { true: (h) => rewrite(target(n - 1n), refl), false: (h) => refl }));`,
  "`implies` inside `implies` guards a recursive call": `
export const f = (n: bigint): boolean => implies(0n < n, implies(n < 100n, f(n - 1n)));
export const target = law((n: bigint): boolean => f(n));
export const p = prove(target, (n) => cases(0n < n, { true: (h) => cases(n < 100n, { true: (h2) => rewrite(target(n - 1n), refl), false: (h2) => refl }), false: (h) => refl }));`,

  "an empty `default` falls into the case after it": `
export const f = (x: Nat): bigint => { switch (x.tag) { default: case "zero": return 1n; } return 2n; };
export const target = law((x: Nat, k: bigint): boolean => implies(k === 1000003n && x.tag === "succ", f(x) === 2n));
export const p = prove(target, (x, k) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));`,
  "a `default` that ends early falls into the case after it": `
export const f = (x: Nat, b: boolean): bigint => { switch (x.tag) { default: if (b) { return 0n; } case "zero": return 1n; } return 2n; };
export const target = law((x: Nat, k: bigint): boolean => implies(k === 1000003n && x.tag === "succ", f(x, false) === 2n));
export const p = prove(target, (x, k) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));`,
  "a const is read after the block of its case": `
export const f = (x: Nat): number => { switch (x.tag) { case "zero": { const Infinity: number = 1; } return Infinity; case "succ": return 0; } };
export const target = law((x: Nat, k: bigint): boolean => implies(k === 1000003n && x.tag === "zero", f(x) === 1));
export const p = prove(target, (x, k) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));`,
  "a const hides a global above it": `
export const f = (x: bigint): number => { const a: number = Infinity; const Infinity: number = 1; return a; };
export const target = law((x: bigint): boolean => f(x) === 1 / 0);
export const p = prove(target, (x) => refl);`,
  "two cases declare the same const": `
export const f = (x: Nat): bigint => { switch (x.tag) { case "zero": const a: bigint = 1n; return a; case "succ": const a: bigint = 2n; return a; } };
export const target = law((x: Nat): boolean => 0n < f(x));
export const p = prove(target, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));`,
};

const api = readFileSync("lib/nocap-ts.ts", "utf8");

for (const [name, source] of Object.entries(attacks))
  test(name, () => {
    const r = check(new Map([["m.ts", HEAD + source], ["nocap-ts.ts", api]]));
    const target = r.verdicts.find((x) => x.law === "target");
    expect(target).toBeDefined();
    expect(target!.status).not.toBe("proved");
    expect(r.ok).toBe(false);
    // Rejected by the kernel or the front end, not rescued by the counterexample search.
    expect(r.diagnostics.some((d) => d.code === "K0900")).toBe(false);
  });

// Runtimes read these differently, or refuse them, so the whole file is refused.
const refused: Record<string, string> = {
  "an HTML-style comment": `
export const f = (x: bigint): bigint => x + 1n;
--> ; export const f = (x: bigint): bigint => x;
export const target = law((x: bigint): boolean => f(x) === x);
export const p = prove(target, (x) => refl);`,
  "an octal literal": `
export const n: number = 010;
export const target = law((y: bigint): boolean => n === 10);
export const p = prove(target, (y) => refl);`,
  "an octal escape": `
export const s: string = "\\101";
export const target = law((y: bigint): boolean => s === "101");
export const p = prove(target, (y) => refl);`,
  "an escape that is not closed": `
export const s: string = "\\u{41";
export const target = law((y: bigint): boolean => true);
export const p = prove(target, (y) => refl);`,
};

for (const [name, source] of Object.entries(refused))
  test(`a file with ${name} is not read`, () => {
    const r = check(new Map([["m.ts", HEAD + source], ["nocap-ts.ts", api]]));
    expect(r.verdicts).toEqual([]);
    expect(r.diagnostics.map((d) => d.code)).toContain("S0002");
    expect(r.ok).toBe(false);
  });

// Each of these modules throws when it is loaded.
const early: Record<string, Record<string, string>> = {
  "declared further down": { "c.ts": "export const c: bigint = d + 1n;\nexport const d: bigint = 1n;" },
  "declared further down and read by a function": { "c.ts": "export const f = (): bigint => d;\nexport const c: bigint = f() + 1n;\nexport const d: bigint = 1n;" },
  "an arrow function further down": { "c.ts": "export const c: bigint = f(1n);\nexport const f = (x: bigint): bigint => x + 1n;" },
  "in a module that imports this one": {
    "c.ts": 'import { d } from "./d.ts";\nexport const e: bigint = 1n;\nexport const c: bigint = d + 1n;',
    "d.ts": 'import { e } from "./c.ts";\nexport const d: bigint = e;',
  },
};
for (const [name, files] of Object.entries(early))
  test(`a constant reads one ${name}`, () => {
    const src = `${HEAD}import { c } from "./c.ts";\nexport const target = law((x: bigint): boolean => c === 2n);\nexport const p = prove(target, (x) => refl);`;
    const r = check(new Map([["m.ts", src], ["nocap-ts.ts", api], ...Object.entries(files)]));
    expect(r.verdicts.map((x) => x.status)).toEqual(["unsupported"]);
    expect(r.verdicts[0]!.diagnostics.map((d) => d.code)).toContain("S0137");
  });

test("a type-only import names no value", () => {
  const src = `${HEAD}import type { Infinity } from "./o.ts";
export const target = law((x: bigint): boolean => Infinity === 1);
export const p = prove(target, (x) => refl);`;
  const r = check(new Map([["m.ts", src], ["o.ts", "export const Infinity: number = 1;"], ["nocap-ts.ts", api]]));
  expect(r.verdicts.map((x) => x.status)).toEqual(["refuted"]);
});

test("a line for the shell does not open a comment", () => {
  const r = check(new Map([["m.ts", `#! /*\n${HEAD}${hidden("", "//").replace("*/ ;", `*/ ; ${HEAD.slice(0, HEAD.indexOf("\n"))}`)}`], ["nocap-ts.ts", api]]));
  expect(r.verdicts.map((x) => x.status)).not.toContain("proved");
  expect(r.ok).toBe(false);
});

const v = (name: string): Term => ({ k: "var", name });

test("substitution does not capture a name it has just chosen", () => {
  // (y) => (y'3) => y + x, with x := y + (y'1 + y'2): the outer y must not be renamed to the inner y'3.
  const lam = (name: string, body: Term): Term => ({ k: "lam", params: [{ name, type: tInt }], body });
  const add = (a: Term, b: Term): Term => ({ k: "prim", op: "add", args: [a, b] });
  const to = add(v("y"), add(v("y'1"), v("y'2")));
  const out = subst(lam("y", lam("y'3", add(v("y"), v("x")))), new Map([["x", to]]));
  expect(termKey(out)).toBe(termKey(lam("a", lam("b", add(v("a"), to)))));
});

// The front end never produces these, so the kernel has to reject them by itself.
const program = (datas: DataDecl[], defs: Def[]): Program => ({ datas: new Map(datas.map((d) => [d.name, d])), defs: new Map(defs.map((d) => [d.name, d])) });
const box: DataDecl = { name: "Box", tparams: [], ctors: [{ tag: "box", fields: [{ name: "a", type: tInt }] }] };
const boxType: Type = { k: "data", name: "Box", args: [] };
const one: Term = { k: "int", v: 1n };

test("a value cannot give a field twice", () => {
  const body: Term = { k: "ctor", tag: "box", fields: [["a", one], ["a", one]] };
  expect(checkProgram(program([box], [{ name: "c", tparams: [], params: null, result: boxType, body }])).get("c")!.code).toBe("T0165");
});

test("a constant cannot be generic", () => {
  expect(checkProgram(program([], [{ name: "c", tparams: ["T"], params: null, result: tInt, body: one }])).get("c")!.code).toBe("T0163");
});

test("a case without a tag cannot hide behind a case named `record`", () => {
  const two: DataDecl = { name: "U", tparams: [], ctors: [{ tag: "", fields: [] }, { tag: "record", fields: [] }] };
  expect(checkProgram(program([two], [])).get("U")!.code).toBe("T0164");
});

test("what mentions a rejected declaration is rejected with it", () => {
  const bad: DataDecl = { name: "Bad", tparams: [], ctors: [{ tag: "bad", fields: [{ name: "f", type: { k: "fn", params: [tInt], result: tInt } }] }] };
  const uses: Def = { name: "uses", tparams: [], params: [{ name: "b", type: { k: "data", name: "Bad", args: [] } }], result: tInt, body: one };
  const calls: Def = { name: "calls", tparams: [], params: [{ name: "b", type: tInt }], result: tInt, body: { k: "app", fn: { k: "ref", name: "fine" }, args: [v("b")] } };
  const fine: Def = { name: "fine", tparams: [], params: [{ name: "b", type: tInt }], result: tInt, body: v("b") };
  const r = admit(program([bad], [uses, calls, fine]));
  expect([...r.prog.defs.keys()].sort()).toEqual(["calls", "fine"]);
  expect([...r.broken.keys()].sort()).toEqual(["Bad", "uses"]);
});

test("a computed value that holds functions cannot be split", () => {
  const fns = tList({ k: "fn", params: [tInt], result: tInt });
  const id: Def = { name: "id", tparams: [], params: [{ name: "xs", type: fns }, { name: "b", type: tBool }], result: fns, body: { k: "if", cond: v("b"), then: v("xs"), else: v("xs") } };
  const opaque: Def = { name: "pick", tparams: [], params: [{ name: "xs", type: fns }, { name: "ys", type: fns }, { name: "b", type: tBool }], result: fns, body: { k: "if", cond: v("b"), then: v("xs"), else: v("ys") } };
  const law = { name: "l", params: [{ name: "xs", type: fns }, { name: "ys", type: fns }, { name: "b", type: tBool }], body: { k: "bool", v: true } as Term };
  const scrut: Term = { k: "app", fn: { k: "ref", name: "pick" }, args: [v("xs"), v("ys"), v("b")] };
  const arms = ["nil", "cons"].map((tag) => ({ tag, binders: [], body: { k: "refl" } as const }));
  const r = checkLawProof(program([], [id, opaque]), new Map([["l", law]]), law, ["xs", "ys", "b"], { k: "cases", scrut, arms }, undefined);
  expect(r.errors.map((e) => e.code)).toEqual(["P0510"]);
});
