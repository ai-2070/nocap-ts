import { afterAll, expect, test } from "bun:test";
import { mkdir, rm } from "node:fs/promises";
import { resolve } from "node:path";
import { check } from "../../src/check.ts";
import { problemsIn } from "../../src/diag/problems.ts";
import { doctor } from "../../src/doctor.ts";

const reasons = (source: string): string[] =>
  check(new Map([["m.ts", `import { law } from "nocap-ts";\n${source}\nexport const t = law((s: string): boolean => f(s) === s);\n`]]))
    .verdicts[0]!.diagnostics.filter((d) => d.code !== "L0201")
    .map((d) => `${d.line}: ${d.title}`);

test("everything that keeps a function out is reported at once", () => {
  expect(
    reasons(`export function f(xs: string, sep?: string): string {
  let out = "";
  for (const x of xs) out += \`\${x}\`;
  if (out == sep!) throw new Error("no");
  return xs?.trim() as any;
}`),
  ).toEqual([
    "2: optional parameters are outside the verifiable subset",
    "3: `let` is outside the verifiable subset",
    "4: `for` loops are outside the verifiable subset",
    "4: assignment is outside the verifiable subset",
    "4: template literals are outside the verifiable subset",
    "5: `==` is outside the verifiable subset",
    "5: the non-null assertion `!` is outside the verifiable subset",
    "5: `throw` is outside the verifiable subset",
    "5: `new` is outside the verifiable subset",
    "6: optional chaining is outside the verifiable subset",
  ]);
});

test("an arrow function with a parameter that is not accepted says which, not `expected )`", () => {
  expect(reasons("export const f = (x: string, sep?: string): string => x;")).toEqual(["2: optional parameters are outside the verifiable subset"]);
  expect(reasons('export const f = (x: string, sep: string = ","): string => x;')).toEqual(["2: default values are outside the verifiable subset"]);
  // A condition in parentheses between `?` and `:` is no parameter.
  expect(reasons('export const f = (x: string): string => x === "a" ? (x === "b" ? "c" : "d") : x;')).toEqual(["3: law `t` is false"]);
});

test("the search for problems uses the words of the reader, and is quiet about good code", () => {
  const bodies = [
    "let y = x; return y;", "var y = x; return y;", "for (;;) {}", "while (true) {}", "throw x;", "try { return x; } finally {}", "return await x;", "return new F(x);", "return this;",
    "return typeof x;", "return x as string;", "return x!;", "return x?.y;", "return `${x}`;", "return /x/;", "x = y; return x;", "return x == x ? x : x;", "return { ...x };", "return x++;", "return ((y: string): string => y)(...x);",
  ];
  for (const body of bodies) {
    const source = `export const f = (x: string): string => { ${body} };`;
    const [first] = reasons(source);
    expect(first).toBeDefined();
    const found = problemsIn(source, { file: "m.ts", start: 0, end: source.length }).map((d) => `2: ${d.title}`);
    expect([body, body.includes("(...x)") || found.includes(first!)]).toEqual([body, true]);
  }
  for (const good of [
    "export const f = (n: bigint, g: (x: bigint) => bigint): bigint => n <= 0n ? g(n) : !(n === 1n) ? f(n - 1n, g) : 2n;",
    "export const f = <T,>(xs: readonly T[], keep: (x: T) => boolean): readonly T[] => {\n  if (xs.length === 0) return [];\n  const rest: readonly T[] = f(xs.slice(1), keep);\n  return keep(xs[0]) ? [xs[0], ...rest] : rest;\n};",
    "export function f(x: T): bigint { switch (x.tag) { case \"a\": return 1n; default: return 2n; } }",
    "export type T = { readonly tag: \"a\" } | { readonly tag: \"b\"; readonly new: bigint };",
  ])
    expect(problemsIn(good, { file: "m.ts", start: 0, end: good.length }).map((d) => d.title)).toEqual([]);
});

const CODE = `import { helper } from "./other.ts";
export type User = { readonly name: string; readonly age: bigint };
export interface Post { title: string }
export const LIMIT: bigint = 18n;
export const adult = (u: User): boolean => LIMIT <= u.age;
export const roll = (): number => Math.random();
export const twice = (): number => roll() + roll();
export const loop = (n: bigint): bigint => loop(n);
export async function save(u) { await fetch(u.name); }
export const uses = (): bigint => helper();
`;

test("doctor lists what laws can be about, and what keeps the rest out", () => {
  const r = doctor(new Map([["a.ts", CODE], ["other.ts", "export const helper = (): bigint => 1n;\n"]]), ["a.ts"]);
  expect(r.findings.filter((f) => f.provable).map((f) => `${f.kind} ${f.name}`)).toEqual(["constant LIMIT", "function adult", "function uses", "type User"]);
  expect(Object.fromEntries(r.findings.filter((f) => !f.provable).map((f) => [f.name, f.waitsFor.length ? f.waitsFor : f.problems.map((p) => p.code)]))).toEqual({
    Post: ["S0125"],
    roll: ["S0111"],
    twice: ["roll"],
    loop: ["T0301"],
    save: ["S0107", "S0115", "S0115", "S0107", "S0111"],
  });
  expect(r.summary).toEqual({ functions: 6, provable: 2, waiting: 1, oneProblem: 2 });
});

const folder = resolve(`dist/doctor-${process.pid}`);
afterAll(async () => {
  await rm(folder, { recursive: true, force: true });
});

test("nocap-ts doctor reads a folder", async () => {
  await mkdir(resolve(folder, "src"), { recursive: true });
  await Bun.write(resolve(folder, "src/a.ts"), CODE);
  await Bun.write(resolve(folder, "src/other.ts"), "export const helper = (): bigint => 1n;\n");
  await Bun.write(resolve(folder, "src/a.test.ts"), "export const no = (): bigint => 1n;\n");
  const p = Bun.spawn(["bun", resolve("src/main.ts"), "doctor", "src", "--text"], { cwd: folder, stdout: "pipe" });
  const out = await new Response(p.stdout).text();
  expect(await p.exited).toBe(0);
  expect(out.split("\n").slice(0, 3)).toEqual(["src/a.ts", "  ready    LIMIT, adult, uses", "  blocked  twice: uses `roll`"]);
  expect(out.trimEnd().split("\n").at(-1)).toBe("3 of 7 functions ready for laws; 2 more need one change; 1 only waits for others");
});
