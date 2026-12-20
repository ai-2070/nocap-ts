import { expect, test } from "bun:test";
import { decideArith } from "../../src/kernel/arith.ts";
import { parseExpression } from "../../src/syntax/parser.ts";
import { elaborate } from "../../src/syntax/elaborate.ts";
import { parseModule } from "../../src/syntax/parser.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import type { Term } from "../../src/kernel/term.ts";

// Terms are written as source text over the bigint variables a, b, c and a function f.
const world = elaborate([parseModule("m.ts", "export const f = (n: bigint): bigint => n;")]).world;
const scope = new Map(["a", "b", "c"].map((n) => [n, {}] as const));
const n = normalizer({ datas: new Map(), defs: new Map() }, new Map(), { fuel: 100_000 });
const t = (src: string): Term => n.norm(world.expr("m.ts", parseExpression("m.ts", src), scope));
const proves = (facts: string[], goal: string): boolean => decideArith(facts.map(t), t(goal));

test("order, strictness and equality", () => {
  expect(proves(["a <= b", "b <= c"], "a <= c")).toBe(true);
  expect(proves(["a < b", "b < c"], "a + 2n <= c")).toBe(true);
  expect(proves(["!(a <= b)"], "b <= a")).toBe(true);
  expect(proves(["!(a <= b)"], "b < a")).toBe(true);
  expect(proves(["a <= b", "b <= a"], "a === b")).toBe(true);
  expect(proves(["a === b + 1n"], "b < a")).toBe(true);
  expect(proves([], "a + b === b + a")).toBe(true);
  expect(proves([], "1n + (a + b) === 1n + a + b")).toBe(true);
  expect(proves([], "2n * (a + b) === a + a + b + b")).toBe(true);
  expect(proves(["a < b"], "!(b <= a)")).toBe(true);
  expect(proves(["a < b"], "!(a === b)")).toBe(true);
});

test("integers, not rationals: 2a = 1 has no solution", () => {
  expect(proves(["1n <= 2n * a", "2n * a <= 1n"], "false")).toBe(true);
  expect(proves(["a < b", "b < a + 1n"], "false")).toBe(true);
});

test("opaque terms are atoms", () => {
  expect(proves(["f(a) <= b", "b <= c"], "f(a) <= c")).toBe(true);
  expect(proves(["a * b <= c"], "a * b <= c + 1n")).toBe(true);
  expect(proves([], "a * b === b * a")).toBe(false);
});

test("what does not follow is not proved", () => {
  expect(proves([], "a <= b")).toBe(false);
  expect(proves(["a <= b"], "a < b")).toBe(false);
  expect(proves(["a <= b"], "b <= a")).toBe(false);
  expect(proves(["a <= b"], "a === b")).toBe(false);
  expect(proves([], "false")).toBe(false);
  expect(proves(["a <= b"], "f(a) <= f(b)")).toBe(false);
});

test("goals with structure", () => {
  expect(proves(["a <= b"], "a <= b + 1n && a - 1n <= b")).toBe(true);
  expect(proves([], "a <= b && b <= a")).toBe(false);
});

// Numbers n, m and k, read as JavaScript's.
const numbers = new Map(["n", "m", "k"].map((x) => [x, { type: { k: "num" } as const }] as const));
const u = (src: string): Term => n.norm(world.expr("m.ts", parseExpression("m.ts", src), numbers));
const numProves = (facts: string[], goal: string): boolean => decideArith(facts.map(u), u(goal));
const safe = (...names: string[]): string[] => names.map((x) => `Number.isSafeInteger(${x})`);

test("numbers are read once they are known to be whole", () => {
  expect(numProves([...safe("n", "m"), "n < m"], "n + 1 <= m")).toBe(true);
  expect(numProves([...safe("n", "m"), "n < m"], "Number.isSafeInteger(n + 1)")).toBe(true);
  expect(numProves([...safe("n", "m", "k"), "n <= m", "m < k"], "n < k")).toBe(true);
  expect(numProves([...safe("n", "m"), "!(n < m)"], "m <= n")).toBe(true);
  expect(numProves([...safe("n", "m"), "n <= m", "m <= n"], "n === m")).toBe(true);
  expect(numProves(safe("n"), "n < n + 1")).toBe(true);
  expect(numProves(safe("n"), "n <= 9007199254740991")).toBe(true);
  // Not known to be whole, or not for all of them.
  expect(numProves(["n < m"], "n + 1 <= m")).toBe(false);
  expect(numProves([...safe("n"), "n < m"], "n + 1 <= m")).toBe(false);
  expect(numProves(["!(n < m)"], "m <= n")).toBe(false);
  expect(numProves(safe("n"), "n < 0.5")).toBe(false);
});

test("sums of numbers are only read where they are exact", () => {
  expect(numProves(safe("n"), "Number.isSafeInteger(n + 1)")).toBe(false);
  expect(numProves(safe("n"), "n + 1 < n + 2")).toBe(false);
  expect(numProves([...safe("n"), "n < 9007199254740991"], "n + 1 < n + 2")).toBe(true);
  expect(numProves(safe("n", "m"), "n + m === m + n")).toBe(false);
  expect(numProves([...safe("n", "m"), "0 <= n", "0 <= m", "n <= 1000", "m <= 1000"], "n + m === m + n")).toBe(true);
  expect(numProves([...safe("n", "m"), "n * m <= 5"], "n * m <= 6")).toBe(false);
});

test("the two zeros are the same quantity and not the same value", () => {
  const same: Term = { k: "prim", op: "eq", args: [{ k: "var", name: "n" }, { k: "var", name: "m" }] };
  expect(decideArith([...safe("n", "m"), "n === m"].map(u), same)).toBe(false);
  expect(decideArith([...safe("n", "m"), "n <= m", "m <= n"].map(u), same)).toBe(false);
});
