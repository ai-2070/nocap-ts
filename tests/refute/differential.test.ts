// The kernel reasons about its own core language, not about what Bun runs.
// This test runs both on the same functions and the same inputs.
import { expect, test } from "bun:test";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import { isLiteralTag, isSome, tInt, type Def, type Program, type Term, type Type } from "../../src/kernel/term.ts";
import { substType } from "../../src/kernel/types.ts";
import { valuesOf } from "../../src/refute/refute.ts";
import { eq } from "../../lib/nocap-ts.ts";
import { fromDisk } from "../syntax/load.ts";
import * as nat from "../../examples/nat/nat.ts";
import * as natLaws from "../../examples/nat/laws.ts";
import * as sort from "../../examples/sort/sort.ts";
import * as list from "../../prelude/list.ts";
import * as effects from "../../prelude/effects.ts";
import * as shapes from "../../examples/number/shapes.ts";
import * as integers from "../valid/integers.ts";
import * as mutual from "../valid/mutual.ts";
import * as strings from "../valid/strings.ts";

const toJs = (t: Term): unknown => {
  switch (t.k) {
    case "int":
    case "bool":
    case "str":
    case "num":
      return t.v;
    case "lam": {
      const value = toJs(t.body);
      return () => value;
    }
    case "ctor": {
      if (isLiteralTag(t.tag)) return JSON.parse(t.tag);
      if (t.tag === "?null") return null;
      if (t.tag === "?undefined") return undefined;
      if (isSome(t.tag)) return toJs(t.fields[0]![1]);
      if (t.tag === "[]") return [];
      if (t.tag === "::") return [toJs(t.fields.find(([n]) => n === "head")![1]), ...(toJs(t.fields.find(([n]) => n === "tail")![1]) as unknown[])];
      return { ...(t.tag === "" ? {} : { tag: t.tag }), ...Object.fromEntries(t.fields.map(([n, f]) => [n, toJs(f)])) };
    }
    default:
      throw new Error(`not a closed value: ${show(t)}`);
  }
};

const product = <T>(lists: readonly (readonly T[])[], cap: number): T[][] =>
  lists.reduce<T[][]>((out, list) => out.flatMap((prefix) => list.map((item) => [...prefix, item])).slice(0, cap), [[]]);

/** Runs every function of a module in the core interpreter and in Bun, on the same small inputs. */
const compare = (prog: Program, file: string, mod: Record<string, unknown>): number => {
  let compared = 0;
  for (const def of prog.defs.values()) {
    if (!def.name.startsWith(`${file}:`) || def.params === null) continue;
    const name = def.name.slice(file.length + 1);
    const fn = mod[name] as (...args: unknown[]) => unknown;
    const concrete = new Map(def.tparams.map((t) => [t, tInt] as const));
    const types: Type[] = def.params.map((p) => substType(p.type, concrete));
    for (const args of product(types.map((t) => valuesOf(prog, t, 6, 12)), 400)) {
      const n = normalizer(prog, new Map(), { fuel: 200_000 });
      const core = n.norm({ k: "app", fn: { k: "ref", name: def.name }, args });
      const real = fn(...args.map(toJs));
      const same = typeof real === "function" || eq(toJs(core), real);
      if (!same) throw new Error(`${name}(${args.map((a) => show(a)).join(", ")}): core gives ${show(core)}, Bun gives ${String(real)}`);
      compared++;
    }
  }
  return compared;
};

const e = fromDisk(
  "examples/nat/nat.ts",
  "examples/sort/sort.ts",
  "prelude/list.ts",
  "prelude/effects.ts",
  "examples/nat/laws.ts",
  "examples/number/shapes.ts",
  "tests/valid/integers.ts",
  "tests/valid/mutual.ts",
  "tests/valid/strings.ts",
  "lib/nocap-ts.ts",
);

test("the core interpreter agrees with Bun on the examples and the prelude", () => {
  expect(compare(e.prog, "examples/nat/nat.ts", nat)).toBeGreaterThan(100);
  expect(compare(e.prog, "examples/sort/sort.ts", sort)).toBeGreaterThan(80);
  expect(compare(e.prog, "prelude/list.ts", list)).toBeGreaterThan(300);
  expect(compare(e.prog, "prelude/effects.ts", effects)).toBeGreaterThan(100);
});

test("the core interpreter agrees with Bun on numbers, recursion on bigint and mutual recursion", () => {
  // Numbers include NaN, -0 and Infinity; results are compared as the same value.
  expect(compare(e.prog, "examples/number/shapes.ts", shapes)).toBeGreaterThan(200);
  expect(compare(e.prog, "tests/valid/integers.ts", integers)).toBeGreaterThan(40);
  expect(compare(e.prog, "tests/valid/mutual.ts", mutual)).toBeGreaterThan(20);
});

test("the core interpreter agrees with Bun on string unions, null and optional fields", () => {
  expect(compare(e.prog, "tests/valid/strings.ts", strings)).toBeGreaterThan(90);
});

test("law statements evaluate the same in the core and in Bun", () => {
  let compared = 0;
  for (const src of e.laws.filter((l) => l.file === "examples/nat/laws.ts")) {
    const holds = (natLaws as Record<string, { holds: (...args: unknown[]) => boolean }>)[src.short]!.holds;
    for (const args of product(src.decl.params.map((p) => valuesOf(e.prog, p.type, 6, 10)), 300)) {
      const n = normalizer(e.prog, new Map(), { fuel: 200_000 });
      const env = new Map(src.decl.params.map((p, i) => [p.name, args[i]!] as const));
      expect(toJs(n.norm(src.decl.body, env))).toBe(holds(...args.map(toJs)));
      compared++;
    }
  }
  expect(compared).toBeGreaterThan(150);
});
