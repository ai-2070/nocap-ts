// `nocap-ts test`: laws run as ordinary code. It must find what is false, say
// what it did not run, and never be taken for a proof.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { Glob } from "bun";
import { mkdir, rm } from "node:fs/promises";
import { dirname, resolve } from "node:path";
import type { TestReport } from "../../src/tested.ts";

const cli = resolve("src/main.ts");
const root = resolve(`dist/tested-${process.pid}`);
const run = async (args: string[], cwd = root) => {
  const p = Bun.spawn(["bun", cli, ...args], { cwd, stdout: "pipe", stderr: "pipe" });
  const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
  return { out, err, code };
};
const write = async (files: Record<string, string>): Promise<void> => {
  for (const [path, text] of Object.entries(files)) {
    await mkdir(dirname(resolve(root, path)), { recursive: true });
    await Bun.write(resolve(root, path), text);
  }
};
const LAW = `import { law } from "${resolve("lib/nocap-ts.ts")}";\n`;
const tested = async (dir: string, files: Record<string, string>): Promise<{ report: TestReport; code: number; err: string }> => {
  await write(Object.fromEntries(Object.entries(files).map(([path, text]) => [`${dir}/${path}`, text])));
  const { out, err, code } = await run(["test", dir, "--json"]);
  return { report: JSON.parse(out) as TestReport, code, err };
};

beforeAll(async () => {
  await mkdir(root, { recursive: true });
});
afterAll(async () => {
  await rm(root, { recursive: true, force: true });
});

// Written the way no proof can reach: loops, mutation, a class, a regular expression.
const CART = `
export class Cart {
  private total = 0;
  add(price: number): void { this.total += price; }
  get sum(): number { return this.total; }
}
export const largest = (xs: readonly number[]): number => {
  let best = -Infinity;
  for (let i = 0; i <= xs.length - 1; i++) if (xs[i]! > best) best = xs[i]!;
  return best;
};
export const capped = (prices: readonly number[], limit: number): number => {
  const cart = new Cart();
  for (const p of prices) if (cart.sum + p <= limit) cart.add(p);
  return cart.sum;
};
`;
const CART_LAWS = `${LAW}import { capped, largest } from "./cart.ts";
export const inside = law((prices: readonly number[], limit: number): boolean => !(limit >= 0) || capped(prices, limit) <= limit);
export const atLeast = law((xs: readonly number[]): boolean => xs.every((x) => !(x > largest(xs))));
`;

test("laws about code that cannot be proved about are run", async () => {
  const good = await tested("good", { "cart.ts": CART, "laws.ts": CART_LAWS });
  expect(good.report.results.map((r) => [r.law, r.status, r.runs > 500])).toEqual([["inside", "tested", true], ["atLeast", "tested", true]]);
  expect([good.report.ok, good.code]).toEqual([true, 0]);
  // The verifier proves nothing about them, before and after.
  const checked = JSON.parse((await run(["check", "good"])).out) as { verdicts: { status: string }[] };
  expect(checked.verdicts.map((v) => v.status)).toEqual(["unsupported", "unsupported"]);
});

test("what is false is found, with small values", async () => {
  const bad = await tested("bad", { "cart.ts": CART.replace("cart.sum + p <= limit", "cart.sum <= limit").replace("let i = 0", "let i = 1"), "laws.ts": CART_LAWS });
  expect([bad.report.ok, bad.code]).toEqual([false, 1]);
  expect(bad.report.results.map((r) => [r.law, r.status, r.counterexample, r.outcome])).toEqual([
    ["inside", "failed", { prices: "[1]", limit: "0" }, "returned false"],
    ["atLeast", "failed", { xs: "[0]" }, "returned false"],
  ]);
});

test("a value that only the code names is tried, and throwing counts as false", async () => {
  const r = await tested("named", {
    "role.ts": `export type Who = { role: string; level: number; note?: string };
export const may = (who: Who): boolean => { let ok = false; if (who.role === "break-glass" && who.level > 41) throw new Error("no note"); if (who.role === "admin") ok = who.level < 0; return ok; };`,
    "laws.ts": `${LAW}import { may, type Who } from "./role.ts";
export const never = law((who: Who): boolean => may(who) === false);`,
  });
  expect(r.report.results[0]).toMatchObject({ status: "failed", outcome: "threw Error: no note" });
  expect(r.report.results[0]!.counterexample!["who"]).toContain('role: "break-glass"');
  expect(r.report.results[0]!.counterexample!["who"]).toContain("level: 42");
});

test("what was not run is said, and is not ok", async () => {
  const r = await tested("not-run", {
    "a.laws.ts": `${LAW}
export const dated = law((d: Date): boolean => d.getTime() === d.getTime());
const hidden = law((n: number): boolean => n === n);
export const late = law((n: number): boolean => (Promise.resolve(n > 0) as unknown as boolean));
export const told = law((n: bigint): boolean => { console.log("from the law"); return n === n; });`,
    "b.laws.ts": `${LAW}throw new Error("no database");
export const lost = law((n: number): boolean => eval("n === n"));`,
  });
  const by = Object.fromEntries(r.report.results.map((x) => [x.law, x]));
  expect(by["dated"]!.status).toBe("untested");
  expect(by["hidden"]).toMatchObject({ status: "untested", reason: "it is not exported" });
  expect(by["late"]).toMatchObject({ status: "failed", outcome: "returned a promise: a law gives its answer at once" });
  expect(by["lost"]).toMatchObject({ status: "untested", reason: "not-run/b.laws.ts cannot be loaded: no database" });
  // What the code prints is not part of the report.
  expect(by["told"]!.status).toBe("tested");
  expect(r.err).toContain("from the law");
  expect([r.report.ok, r.code]).toEqual([false, 1]);
});

test("with few inputs, every one is run, and the report says so", async () => {
  const roles = await tested("few", {
    "laws.ts": `${LAW}type Role = "owner" | "admin" | "member" | "viewer";
type Mode = { strict: boolean; region: "eu" | "us" | "other"; level: Role | null };
const RANK: Record<Role, number> = { owner: 3, admin: 2, member: 1, viewer: 0 };
const lesser = (a: Role, b: Role): Role => {
  let out = a;
  for (const r of [a, b]) if (RANK[r] < RANK[out]) out = r;
  return out;
};
export const neverAbove = law((person: Role, asked: Role): boolean => RANK[lesser(person, asked)] <= RANK[person]);
export const modes = law((m: Mode, on: boolean): boolean => !m.strict || m.region !== "eu" || m.level !== "viewer" || !on);
export const many = law((a: Mode, b: Mode, c: Mode): boolean => a.strict || !a.strict || b === c);
`,
  });
  expect(roles.report.results.map((r) => [r.law, r.status, r.runs, r.every ?? false])).toEqual([
    ["neverAbove", "tested", 16, true],
    ["modes", "failed", expect.any(Number), false],
    // 27,000 inputs are too many: then they are chosen as for any other type.
    ["many", "tested", 2000, false],
  ]);
  expect(roles.report.results[1]!.counterexample).toEqual({ m: '{ strict: true, region: "eu", level: "viewer" }', on: "true" });
});

test("an axiom is run too: nothing else looks at what it says about real code", async () => {
  const r = await tested("axiom", {
    "laws.ts": `import { axiom } from "${resolve("lib/nocap-ts.ts")}";
export const size = (s: string): number => { let n = 0; for (const _ of s) n++; return n; };
export const sizes = axiom((s: string): boolean => size(s) <= 8);`,
  });
  expect(r.report.results[0]).toMatchObject({ law: "sizes", axiom: true, status: "failed" });
});

test("a report of a test is not taken for a report of a check", async () => {
  await write({ "taken/laws.ts": `${LAW}export const same = law((n: bigint): boolean => n === n);` });
  const { out } = await run(["test", "taken"]);
  expect(JSON.parse(out).ok).toBe(true);
  expect(out).not.toContain("proved");
  await write({ "taken/report.json": out });
  const against = await run(["check", "taken", "--against", "taken/report.json"]);
  expect(against.code).toBe(1);
  expect(against.out).toContain("K0003");
  // It has none of the options that are about proofs.
  for (const flag of ["--fix", "--deny-axioms", "--against", "--watch"]) expect((await run(["test", "taken", flag])).code).toBe(2);
});

test("a law that does not return is stopped, and the others are still run", async () => {
  const r = await tested("loops", {
    "laws.ts": `${LAW}export const down = (n: number): number => (n <= 0 ? 0 : down(n - 1));
export const ends = law((n: number): boolean => down(n) === 0);
export const after = law((n: bigint): boolean => n === n);`,
  });
  // \`Infinity - 1\` is \`Infinity\`. Bun calls in tail position without taking stack, so this never ends.
  expect(r.report.results.map((x) => [x.law, x.status])).toEqual([["ends", "failed"], ["after", "tested"]]);
  expect(r.report.results[0]!.outcome).toMatch(/^did not return within 5 s$|^returned false$/);
}, 30_000);

test("running out of stack is set aside, as a proof does", async () => {
  const r = await tested("deep", {
    "laws.ts": `${LAW}export const count = (n: bigint): bigint => (n <= 0n ? 0n : 1n + count(n - 1n));
export const counts = law((n: bigint): boolean => count(n) >= 0n);`,
  });
  expect(r.report.results[0]).toMatchObject({ status: "tested" });
});

test("the same values are tried every time", async () => {
  await write({ "again/cart.ts": CART, "again/laws.ts": CART_LAWS });
  expect(await run(["test", "again"])).toEqual(await run(["test", "again"]));
});

// The kernel and the front end say these hold for every value. Here Bun gets a say.
test("no law that is proved fails when it is run", async () => {
  const paths = ["tests/{valid,invalid}/*.ts", "examples/*/{laws,proofs}.ts"].flatMap((glob) => [...new Glob(glob).scanSync(".")]).sort();
  let runs = 0;
  let laws = 0;
  for (const path of paths) {
    const proved = new Set((JSON.parse((await run(["check", path], ".")).out) as { verdicts: { law: string; status: string }[] }).verdicts.filter((v) => v.status === "proved").map((v) => v.law));
    if (proved.size === 0) continue;
    const report = JSON.parse((await run(["test", path, "--json"], ".")).out) as TestReport;
    for (const r of report.results.filter((x) => proved.has(x.law))) {
      expect([path, r.law, r.status, r.counterexample, r.outcome]).toEqual([path, r.law, "tested", undefined, undefined]);
      laws++;
      runs += r.runs;
    }
  }
  expect(laws).toBeGreaterThan(80);
  expect(runs).toBeGreaterThan(20_000);
}, 120_000);
