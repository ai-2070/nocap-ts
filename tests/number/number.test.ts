import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { checkProgram } from "../../src/kernel/check.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import { termKey } from "../../src/kernel/term.ts";
import { eq } from "../../lib/nocap-ts.ts";
import { parseExpression } from "../../src/syntax/parser.ts";
import { readFileSync } from "node:fs";
import { disk } from "../check/files.ts";
import { fromText } from "../syntax/load.ts";

const gate = (body: string): string => {
  const e = fromText({ "m.ts": body });
  const d = e.rejected.get("m.ts:f");
  if (d) return d.code;
  const f = checkProgram(e.prog).get("m.ts:f");
  return f ? f.code : "ok";
};

test("the number example is proved", () => {
  const r = check(disk("examples/number/laws.ts", "examples/number/proofs.ts", "examples/number/shapes.ts", "lib/nocap-ts.ts"));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual(["clampIdempotent: proved", "signIsSmall: proved", "floorSideIsNotPositive: proved", "concrete: proved"]);
  expect(r.ok).toBe(true);
});

test("what is and is not in the subset for number", () => {
  const cases: [string, string][] = [
    ["export const f = (x: number): number => x + 1;", "ok"],
    ["export const f = (x: number, y: number): boolean => x / y < x % y || x * y >= -x;", "ok"],
    ["export const f = (x: number): number => Math.min(Math.floor(x), Math.sqrt(Math.abs(x))) + Math.PI;", "ok"],
    ["export const f = (x: number): number => (x === x ? 0x10 + 1e3 + 1_000 : NaN - Infinity);", "ok"],
    ["export const f = (x: number): number => Math.sin(x);", "S0131"],
    ["export const f = (x: number): number => Math.pow(x, 2);", "S0131"],
    ["export const f = (x: number): number => x ** 2;", "S0112"],
    ["export const f = (x: number): number => Math.random() + x;", "S0111"],
    ["export const f = (x: number): number => Math.max(x, 1, 2);", "S0131"],
    ["export const f = (x: number, n: bigint): number => x + n;", "T0100"],
    ["export const f = (n: bigint): bigint => n / 2n;", "S0112"],
    ["export const f = (xs: readonly number[]): number => (xs.length === 0 ? 0 : xs[0] + f(xs.slice(1)));", "ok"],
    ["export const f = (xs: readonly number[]): number => xs.length;", "S0109"],
    // The operator's kind is read from the types in sight. When none is, it is an error, never a guess that passes.
    ["export const id = <T,>(x: T): T => x;\nexport const f = (x: number): number => id(x) + 1;", "ok"],
    ["export const id = <T,>(x: T): T => x;\nexport const f = (x: number, y: number): number => id(x) + id(y);", "T0143"],
    ["export const id = <T,>(x: T): T => x;\nexport const f = (x: number, y: number): number => { const a: number = id(x); return a + id(y); };", "ok"],
  ];
  expect(cases.map(([src]) => gate(src))).toEqual(cases.map(([, code]) => code));
});

const world = fromText({ "m.ts": "export const one: number = 1;" }).world;
const n = normalizer({ datas: new Map(), defs: new Map() }, new Map(), { fuel: 100_000 });
const value = (src: string, vars: string[] = []): string =>
  show(n.norm(world.expr("m.ts", parseExpression("m.ts", src), new Map(vars.map((v) => [v, { type: { k: "num" } as const }])))));

test("concrete numbers are computed exactly as JavaScript computes them", () => {
  const exprs = [
    "0.1 + 0.2",
    "1 / 0",
    "-1 / 0",
    "0 / 0",
    "5 % 3",
    "-5 % 3",
    "Math.round(2.5)",
    "Math.round(-2.5)",
    "Math.round(-0.2)",
    "Math.floor(-0.5)",
    "Math.trunc(-0.5)",
    "Math.sign(-3)",
    "Math.min(0, -0)",
    "Math.max(NaN, 1)",
    "Math.sqrt(2)",
    "1e21 + 1",
    "0.1 * 3",
    "NaN === NaN",
    "0 === -0",
    "1 < NaN",
  ];
  // The expected values come from running the same text in Bun.
  const expected = exprs.map((src) => {
    const v = new Function(`return (${src});`)() as number | boolean;
    return Object.is(v, -0) ? "-0" : String(v);
  });
  expect(exprs.map((src) => value(src))).toEqual(expected);
});

test("nothing is simplified on symbolic numbers", () => {
  expect(value("x + 0", ["x"])).toBe("x + 0");
  expect(value("x * 1", ["x"])).toBe("x * 1");
  expect(value("x - x", ["x"])).toBe("x - x");
  expect(value("x === x", ["x"])).toBe("x === x");
  expect(value("x < x + 1", ["x"])).toBe("x < x + 1");
  expect(value("x + y === y + x", ["x", "y"])).toBe("x + y === y + x");
});

test("eq is the same value; === on numbers is the IEEE comparison", () => {
  expect(eq(NaN, NaN)).toBe(true);
  expect(eq(0, -0)).toBe(false);
  expect(eq({ x: NaN }, { x: NaN })).toBe(true);
  expect(eq([0], [-0])).toBe(false);
  expect(eq(1n, 1n)).toBe(true);
  // The kernel agrees, and its keys tell -0 and NaN apart.
  expect(termKey({ k: "num", v: 0 })).not.toBe(termKey({ k: "num", v: -0 }));
  expect(termKey({ k: "num", v: NaN })).toBe(termKey({ k: "num", v: NaN }));
  const same = (a: number, b: number): string => show(n.norm({ k: "prim", op: "eq", args: [{ k: "num", v: a }, { k: "num", v: b }] }));
  expect([same(NaN, NaN), same(0, -0), same(1, 1), same(1, 2)]).toEqual(["true", "false", "true", "false"]);
});

test("false laws about numbers are refuted with the value that breaks them", () => {
  const run = (law: string) => {
    const r = check(new Map([["l.ts", `import { eq, law } from "./nocap-ts.ts";\nexport const target = law(${law});\n`], ["nocap-ts.ts", readFileSync("lib/nocap-ts.ts", "utf8")]]));
    return [r.verdicts[0]!.status, r.verdicts[0]!.counterexample];
  };
  expect(run("(x: number): boolean => x === x")).toEqual(["refuted", { x: "NaN" }]);
  expect(run("(a: number, b: number, c: number): boolean => a + b + c === a + (b + c)")[0]).toBe("refuted");
  // With NaN ruled out, addition is still not associative: the counterexample is a real one.
  const [status, found] = run("(a: number, b: number, c: number): boolean => a !== a || b !== b || c !== c || a + b + c === a + (b + c)") as [string, Record<string, string>];
  expect(status).toBe("refuted");
  const [a, b, c] = [Number(found.a), Number(found.b), Number(found.c)];
  expect([a, b, c].some(Number.isNaN)).toBe(false);
  expect(a + b + c === a + (b + c)).toBe(false);
  expect(run("(x: number): boolean => x + 1 > x")).toEqual(["refuted", { x: "NaN" }]);
  expect(run("(x: number): boolean => eq(x * 0, 0)")).toEqual(["refuted", { x: "-1" }]);
  expect(run("(x: number): boolean => eq(x, x)")).toEqual(["open", undefined]);
});

test("a statement tells `eq` on numbers from `===`", () => {
  const laws = 'import { eq, law } from "./nocap-ts.ts";\nexport const target = law((x: number, y: number, b: bigint): boolean => (x === y) === eq(x, y) && eq(x + 1, 0) && eq(b, 1n));\n';
  const r = check(new Map([["l.ts", laws], ["nocap-ts.ts", readFileSync("lib/nocap-ts.ts", "utf8")]]));
  expect(r.verdicts[0]!.statement).toBe("(x: number, y: number, b: bigint) => x === y === eq(x, y) && (eq(x + 1, 0) && b === 1n)");
});
