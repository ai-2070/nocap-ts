import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { LAWS, disk, project, proofs } from "../check/files.ts";

test("a false law is refuted with the smallest counterexample", () => {
  const laws = LAWS.replace("eq(add(x, zero), x)", "eq(add(x, zero), zero)");
  const r = check(project({ "laws.ts": laws, "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => hole() }));") }));
  const x = r.verdicts[0]!;
  expect(x.status).toBe("refuted");
  expect(x.counterexample).toEqual({ x: "succ(zero)" });
  expect(x.diagnostics.map((d) => d.rendered)).toEqual([
    [
      "error[R0001]: law `addZero` is false",
      " --> laws.ts:3:14",
      "  |",
      "3 | export const addZero = law((x: Nat): boolean => eq(add(x, zero), zero));",
      "  |              ^^^^^^^ the statement evaluates to `false` for the values below",
      "  |",
      "  = statement: (x: Nat) => add(x, zero) === zero",
      "  = x:         succ(zero)",
      "  = help: no proof exists: fix the definitions the law mentions, or correct the law",
    ].join("\n"),
  ]);
  expect(r.ok).toBe(false);
});

test("a bug in the code under a true-looking law is found", () => {
  const sort = `export const insert = (x: bigint, xs: readonly bigint[]): readonly bigint[] => {
  if (xs.length === 0) return [x];
  return x <= xs[0] ? [x, ...xs] : [xs[0], ...insert(x, xs.slice(1))];
};
// Bug: drops the head instead of inserting it.
export const sort = (xs: readonly bigint[]): readonly bigint[] => xs.length === 0 ? [] : sort(xs.slice(1));
export const size = (xs: readonly bigint[]): bigint => xs.length === 0 ? 0n : 1n + size(xs.slice(1));
`;
  const laws = `import { law } from "./nocap-ts.ts";\nimport { size, sort } from "./sort.ts";\nexport const sortKeepsSize = law((xs: readonly bigint[]): boolean => size(sort(xs)) === size(xs));\n`;
  const r = check(project({ "sort.ts": sort, "laws.ts": laws, "proofs.ts": proofs("") }));
  expect(r.verdicts[0]!.status).toBe("refuted");
  expect(r.verdicts[0]!.counterexample).toEqual({ xs: "[0n]" });
});

test("true laws are not refuted, proved or not", () => {
  const r = check(disk("examples/nat/laws.ts", "examples/nat/nat.ts", "lib/nocap-ts.ts"));
  expect(r.verdicts.map((x) => x.status)).toEqual(["open", "open", "open", "open", "open", "open"]);
  expect(r.diagnostics).toEqual([]);
});

test("the search tries NaN, -0 and Infinity as values of their own", () => {
  const laws = `import { axiom, eq, implies, law } from "./nocap-ts.ts";
export const notInfinite = law((x: number): boolean => x !== Infinity);
export const oneZero = law((x: number): boolean => implies(x === 0, eq(x, 0)));
export const reflexive = law((x: number): boolean => x === x);
export const finite = axiom((x: number): boolean => x !== Infinity);
`;
  const r = check(project({ "laws.ts": laws, "proofs.ts": "" }));
  expect(r.verdicts.map((x) => x.counterexample)).toEqual([{ x: "Infinity" }, { x: "-0" }, { x: "NaN" }]);
  expect(r.diagnostics.map((d) => d.code)).toEqual(["A0002"]);
});

const CODE = `import { eq, implies, law } from "./nocap-ts.ts";
export type User = { readonly name: string; readonly role: string; readonly age: bigint };
export type Req = { readonly tag: "get"; readonly url: string } | { readonly tag: "post"; readonly url: string; readonly body: string };
export const isAdmin = (u: User): boolean => u.role === "admin";
export const canDelete = (u: User, owner: string): boolean => isAdmin(u) || u.name === owner;
export const safe = (r: Req): boolean => r.tag === "get" ? true : r.url !== "/admin" && r.body !== "drop";
export const all = (rs: readonly Req[]): boolean => rs.length === 0 ? true : safe(rs[0]) && all(rs.slice(1));
export const fee = (x: bigint): bigint => x < 1000n ? 5n : 0n;
export const price = (x: number): number => 99.5 < x ? 0 : 1;
`;
const search = (statement: string) => check(project({ "laws.ts": `${CODE}export const t = law(${statement});\n`, "proofs.ts": "" })).verdicts[0]!;

test("a law that is false only for a value the code names is refuted", () => {
  const found: [string, Record<string, string>][] = [
    ['(s: string): boolean => s !== "admin"', { s: '"admin"' }],
    ["(u: User): boolean => implies(isAdmin(u), 18n <= u.age)", { u: '{ age: 0n, name: "admin", role: "admin" }' }],
    ["(u: User, owner: string): boolean => implies(canDelete(u, owner), u.name === owner)", { u: '{ age: 0n, name: "admin", role: "admin" }', owner: '""' }],
    ["(rs: readonly Req[]): boolean => all(rs)", { rs: '[post{body: "/admin", url: "/admin"}]' }],
    ["(x: bigint): boolean => x !== 1000003n", { x: "1000003n" }],
    // On either side of a limit.
    ["(x: bigint): boolean => fee(x) === 5n", { x: "1000n" }],
    ["(x: bigint): boolean => implies(500n < x, 1000n <= x)", { x: "501n" }],
    ["(x: number): boolean => implies(x === x, price(x) === 1 || x === Infinity)", { x: "100.5" }],
    ['(a: string, b: string, c: string, d: string): boolean => !(a === "w" && b === "x" && c === "y" && d === "z")', { a: '"w"', b: '"x"', c: '"y"', d: '"z"' }],
  ];
  for (const [statement, counterexample] of found) expect([statement, search(statement).counterexample]).toEqual([statement, counterexample]);
});

test("small values are still tried first, and a true law is not refuted", () => {
  expect(search('(s: string): boolean => s !== "admin" && s !== "a"').counterexample).toEqual({ s: '"a"' });
  expect(search('(u: User): boolean => isAdmin(u) === (u.role === "admin")').status).toBe("open");
});
