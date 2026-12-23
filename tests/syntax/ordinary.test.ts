// TypeScript as it is usually written: what is read, what is not, and the ways
// in which reading it too freely would let a false law through.
import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { checkProgram } from "../../src/kernel/check.ts";
import { cooked } from "../../src/syntax/lexer.ts";
import { fromText } from "./load.ts";

const HEAD = `import { eq } from "nocap-ts";
export const ROLES = ["admin", "member"] as const;
export type Role = (typeof ROLES)[number];
export const LABELS: Readonly<Record<Role, string>> = { admin: "Admin", member: "Member" };
export interface Base { id: string; role: Role }
export interface User extends Base { nick?: string; boss: Base | null }
export type Shape = { kind: "box"; size: number; label: string } | { kind: "dot"; label: string };
export type Result = { ok: true; value: string } | { ok: false; error: string };
`;
const read = (source: string): string => {
  const e = fromText({ "m.ts": `${HEAD}${source.startsWith("(") || source.startsWith("<") ? `export const f = ${source};` : source}` });
  const bad = e.rejected.get("m.ts:f") ?? checkProgram(e.prog).get("m.ts:f");
  return bad ? `${bad.code}: ${bad.title}` : "ok";
};

test("ordinary TypeScript is read", () => {
  const fine = [
    "(xs: string[]): string[] => xs.map((x, i) => x)",
    "(u: User): string => u.boss?.id ?? u.nick ?? u.id",
    "(u: User | null): boolean => u?.boss?.role === \"admin\"",
    "(u: User): string => u.nick || u.id",
    "(u: User): string => (u.nick ? u.nick : \"none\")",
    "(u: User): string => { if (!u.boss) return \"\"; return u.boss.id; }",
    "(u: User): string => { const { id, nick = \"x\", boss: above } = u; return above ? id : nick; }",
    "({ id, role }: User): string => `${id}:${role}`",
    "(s: Shape): string => s.label",
    "(s: Shape): number => { switch (s.kind) { case \"box\": return s.size; case \"dot\": return 0; } }",
    "(r: Result): string => (r.ok ? r.value : r.error)",
    "(r: Result): string => { if (!r.ok) return r.error; return r.value; }",
    "(id: string): Result => (id ? { ok: true, value: id } : { ok: false, error: \"empty\" })",
    "(s: Shape): Shape & { n: number } => ({ ...s, n: 1 })",
    "(u: User): User => ({ ...u, id: \"x\", boss: null })",
    "(r: Role): string => LABELS[r]",
    "(x: string): x is Role => (ROLES as readonly string[]).includes(x)",
    "(x: string, sep = \"-\"): string => x + sep",
    "(x: string, n?: number): boolean => n === undefined || x === \"\"",
    "(x: string | null | undefined): boolean => x == null",
    "(xs: string[]) => xs.filter((x) => x !== \"\").map((x) => ({ id: x, role: \"admin\" as const })).length",
    "(xs: User[]): string => xs.map(({ id }) => id).join(\", \")",
    "(xs: number[]): number => xs.reduce((sum, x) => sum + x, 0)",
    "(xs: string[], i: number): string => xs[i] ?? \"\"",
    "(xs: User[]): User | undefined => xs.find((u) => u.role === \"admin\")",
    "(xs: string[], ys: string[]): string[] => [...xs, \"a\", ...ys.slice(1)]",
    "(u: Pick<User, \"id\">, v: Partial<Base>, w: Omit<User, \"boss\" | \"nick\">): string => u.id + (v.id ?? w.id)",
    "(p: { a: string; b: { c: number } }): number => p.b.c",
    "<T extends { id: string }>(x: T): T => x",
    "(k: keyof Base, u: Base[\"role\"]): boolean => k === \"id\" && u === \"admin\"",
    "(x: string): string => { const y = x satisfies string; return y; }",
    "(xs: readonly string[]): string => (xs.length > 0 ? xs[0]! : \"\")",
    "export const LIMIT = 3;\nexport const f = (n: number) => n > LIMIT;",
    "export const ITEMS = [{ key: \"a\", n: 1 }, { key: \"b\", n: 2 }] as const;\nexport type Key = (typeof ITEMS)[number][\"key\"];\nexport const f = (k: Key): boolean => ITEMS.some((i) => i.key === k);",
    "export function f(x: string, y?: string): string { return y ?? x; }",
    "(n: number, b: bigint): string => `${n} of ${b}`",
    "(s: string): string => s.trim().toLowerCase().replace(/[^a-z]+/gu, \" \").slice(0, 10)",
    "const DAY = /^\\d{4}$/;\nexport const f = (s: string): boolean => DAY.test(s) && s <= \"2026\";",
    "(s: string): string[] => s.split(\",\").map((x) => x.trim()).filter((x) => x.length > 0)",
    "(s: string): number => Number(s) + parseInt(s, 10) + s.length",
    "(n: number): string => (Number.isInteger(n) ? String(n) : n.toFixed(2))",
    "(r: Role): boolean => r.startsWith(\"a\") || r > \"b\"",
  ];
  expect(fine.map((f) => [f, read(f)])).toEqual(fine.map((f) => [f, "ok"]));
});

test("what would mean something else than it says is refused", () => {
  const bad: [string, string][] = [
    // `&&` gives its left side, which is no boolean here.
    ["(x: string | null, b: boolean): boolean => x && b", "S0120: the left side of `&&` is not a boolean, and the result is used as a value"],
    // With a boolean on the left JavaScript adds numbers here.
    ["(p: { b: boolean }): string => (p.b ?? \"x\") + 1", "T0100: mismatched types"],
    // An optional field that is there, and `undefined`, replaces the value before it.
    ["(u: User): User => ({ nick: \"a\", ...u })", "S0118: `nick` may be missing in what is spread here, and has a value already"],
    ["(u: User): string => u.nick!", "S0108: the non-null assertion `!` is outside the verifiable subset"],
    ["(xs: readonly string[]): string => xs[0]!", "S0108: the non-null assertion `!` is outside the verifiable subset"],
    // `map` passes the index as well, and `g` would use it.
    ["export const g = (x: string, i = 0): string => x;\nexport const f = (xs: string[]): string[] => xs.map(g);", "S0110: the function given to `map` takes 2 parameters"],
    ["(xs: string[]): string[] => xs.map((x, i, all) => x)", "S0115: the parameter `i` needs a type annotation"],
    // Objects are compared by identity, and `NaN` is in an array that holds it.
    ["(xs: Base[], x: Base): boolean => xs.includes(x)", "S0110: `includes` is only read on arrays of strings, bigints and booleans"],
    ["(xs: number[], x: number): boolean => xs.includes(x)", "S0110: `includes` is only read on arrays of strings, bigints and booleans"],
    // With `g` the answer depends on where the last call ended.
    ["const RE = /a/g;\nexport const f = (s: string): boolean => RE.test(s);", "S0113: this use of a regular expression is outside the verifiable subset"],
    ["(s: string): string[] => s.split(/(a)/)", "S0110: this use of `split` is outside the verifiable subset"],
    ["(s: string): string => s.replace(\"a\", (x) => x)", "S0110: `replace` with a function is outside the verifiable subset"],
    ["(n: number): string => n.toFixed(101)", "S0110: this use of `toFixed` is outside the verifiable subset"],
    ["(s: string): string => s.repeat(-1)", "S0110: the method `repeat` is outside the verifiable subset"],
    ["(s: string): number => s.localeCompare(\"a\")", "S0110: the method `localeCompare` is outside the verifiable subset"],
    ["(b: Base): string => `${b}`", "S0113: this value inside a string is outside the verifiable subset"],
    // Through these other code could change the constant.
    ["export const LIST = [\"a\"];\nexport const f = (): string => LIST[0] ?? \"\";", "S0202: "],
    ["export const one = (): { n: number } => ({ n: 1 });\nexport const f = [one()] as const;", "S0115: the constant `f` needs a type annotation"],
    ["export const g = (b: boolean): { n: number } | null => b ? { n: 1 } : null;\nexport const f = g(true);", "S0136: the constant `f` has a type that can be changed"],
    ["(): string[] => ROLES as string[]", "S0108: `as` is outside the verifiable subset"],
    // With more fields it would be another value: `eq` sees them all.
    ["(u: User): Base => u", "T0100: mismatched types"],
    ["(u: Record<string, string>): boolean => true", "S0125: a `Record` is only read when its keys are string literals"],
    ["(x: { kind: \"a\"; n: 1 } | { kind: \"a\" }): boolean => true", "S0001: expected `)`, found `:`"],
    ["(x: { kind: \"a\" } | { kind: \"a\"; n: string }): boolean => true", "S0125: every case of a union needs a `tag` field"],
  ];
  expect(bad.filter(([, why]) => why !== "S0202: ").map(([f]) => [f, read(f)])).toEqual(bad.filter(([, why]) => why !== "S0202: "));
  // It is the constant that is refused here, and the function waits for it.
  const e = fromText({ "m.ts": `export const LIST = ["a"];\nexport const f = (): string => LIST[0] ?? "";` });
  expect(e.rejected.get("m.ts:LIST")!.code).toBe("S0136");
});

/** The verdict on a law that is false when run. The proof is what would go through if the code were misread. */
const verdict = (source: string): string => check(new Map([["m.ts", `import { auto, eq, law, prove, refl } from "nocap-ts";\n${source}`]])).verdicts.find((v) => v.law === "target")!.status;

test("a value is not taken for one whose cases are told apart by another field", () => {
  // JavaScript reads `undefined` from `.kind` here.
  expect(verdict(`type U = { kind: "a" } | { kind: "b" };
const make = (): U => { const x = { tag: "a" }; return x; };
const isA = (u: U): boolean => u.kind === "a";
export const target = law((b: boolean): boolean => isA(make()));
export const p = prove(target, (b) => auto);`)).toBe("unsupported");
  // Two unions with the same cases but another field are two types.
  expect(verdict(`type U = { kind: "a" } | { kind: "b" };
type V = { type: "a" } | { type: "b" };
const f = (v: V): U => v;
export const target = law((v: V): boolean => f(v).kind === "a" || f(v).kind === "b");
export const p = prove(target, (v) => auto);`)).toBe("unsupported");
  // A string is not a boolean.
  expect(verdict(`type U = { ok: true } | { ok: false };
const make = (): U => { const x = { ok: "true" }; return x; };
export const target = law((b: boolean): boolean => make().ok === true);
export const p = prove(target, (b) => auto);`)).toBe("unsupported");
});

test("what JavaScript evaluates and drops is not skipped", () => {
  const loops = "const loop = (n: bigint): bigint => loop(n);\n";
  // The first `a` is replaced, but the call runs first and never ends.
  expect(verdict(`${loops}type R = { a: bigint };
const f = (n: bigint, r: R): R => ({ a: loop(n), ...r });
export const target = law((n: bigint, r: R): boolean => eq(f(n, r), r));
export const p = prove(target, (n, r) => auto);`)).toBe("unsupported");
  // An array always counts as true, but making it does not end.
  expect(verdict(`${loops}const f = (n: bigint): boolean => { if ([loop(n)]) return true; return false; };
export const target = law((n: bigint): boolean => f(n));
export const p = prove(target, (n) => auto);`)).toBe("unsupported");
  expect(verdict(`${loops}const f = (n: bigint): boolean => { const {} = { a: loop(n) }; return true; };
export const target = law((n: bigint): boolean => f(n));
export const p = prove(target, (n) => auto);`)).toBe("unsupported");
});

test("the array methods have the definitions that laws can be about", () => {
  expect(verdict(`const keep = (x: string): boolean => x !== "";
export const target = law((xs: readonly string[]): boolean => xs.filter(keep).every(keep));
export const p = prove(target, (xs) => cases(xs, { nil: () => refl, cons: ({ head, tail }) => cases(head === "", { true: () => rewrite(target(tail), refl), false: () => rewrite(target(tail), refl) }) }));`.replace("", "import { cases, rewrite } from \"nocap-ts\";\n"))).toBe("proved");
});

test("the text of a template literal is what JavaScript makes of it", () => {
  const parts = ["a\\nb", "\\u0041\\x42\\u{1F600}", "a\\\nb", "\r\n x \r y", "\\`\\$\\{", "\\\\n", "tab\\tq\\\"'", "\\q"];
  for (const part of parts) expect([part, cooked(part)]).toEqual([part, new Function(`return \`${part}\`;`)() as string]);
  for (const part of ["\\1", "\\u00", "\\xg0", "\\u{110000}"]) expect([part, cooked(part)]).toEqual([part, null]);
});

test("the prelude type-checks where an index may be `undefined`", async () => {
  const { mkdir, rm } = await import("node:fs/promises");
  const { resolve } = await import("node:path");
  const folder = resolve(`dist/strict-${process.pid}`);
  await mkdir(folder, { recursive: true });
  try {
    await Bun.write(`${folder}/tsconfig.json`, JSON.stringify({ compilerOptions: { target: "esnext", module: "preserve", moduleResolution: "bundler", strict: true, noUncheckedIndexedAccess: true, exactOptionalPropertyTypes: true, noEmit: true, allowImportingTsExtensions: true, types: [] }, files: ["prelude/list.ts", "prelude/effects.ts", "lib/nocap-ts.ts", "effects/http.ts", "effects/log.ts"].map((f) => resolve(f)) }));
    const p = Bun.spawn(["bun", "check"], { cwd: folder, stdout: "pipe", stderr: "pipe" });
    const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
    expect([await p.exited, out + err]).toEqual([0, expect.stringContaining("No type errors")]);
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
}, 20_000);
