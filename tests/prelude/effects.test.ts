import { expect, test } from "bun:test";
import { checkProgram } from "../../src/kernel/check.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import { fromDisk, fromText } from "../syntax/load.ts";
import { readFileSync } from "node:fs";
import { parseExpression } from "../../src/syntax/parser.ts";
import { elaborate } from "../../src/syntax/elaborate.ts";
import { parseModule } from "../../src/syntax/parser.ts";

test("the effects prelude is in the subset and passes the kernel", () => {
  const e = fromDisk("prelude/effects.ts", "prelude/list.ts");
  expect([...e.rejected]).toEqual([]);
  expect([...checkProgram(e.prog)].map(([k, f]) => `${k}: ${f.code} ${f.title}`)).toEqual([]);
});

const COUNTER = `import { run, effectsOf, stateOf, type Step } from "./prelude/effects.ts";
import { count } from "./prelude/list.ts";
export type Tick = { readonly tag: "tick" } | { readonly tag: "reset" };
export type Beep = { readonly tag: "beep"; readonly at: bigint };
export const step = (n: bigint, e: Tick): Step<bigint, Beep> =>
  e.tag === "tick" ? { state: n + 1n, effects: [{ tag: "beep", at: n }] } : { state: 0n, effects: [] };
export const isBeep = (b: Beep): boolean => true;
export const go = (events: readonly Tick[]): Step<bigint, Beep> => run(step, 0n, events);
export const beeps = (events: readonly Tick[]): bigint => count(isBeep, effectsOf(go(events)));
`;

test("run folds events into a final state and the effects requested, in order", () => {
  const files = { "app.ts": COUNTER, "prelude/effects.ts": readFileSync("prelude/effects.ts", "utf8"), "prelude/list.ts": readFileSync("prelude/list.ts", "utf8") };
  const e = fromText(files);
  expect([...e.rejected]).toEqual([]);
  expect([...checkProgram(e.prog)].map(([k, f]) => `${k}: ${f.code} ${f.title}`)).toEqual([]);
  const n = normalizer(e.prog, new Map(), { fuel: 100_000 });
  const term = (src: string) => n.norm(e.world.expr("app.ts", parseExpression("app.ts", src), new Map()));
  expect(show(term('go([{ tag: "tick" }, { tag: "tick" }, { tag: "reset" }, { tag: "tick" }])'))).toBe("{ effects: [beep(0n), beep(1n), beep(0n)], state: 1n }");
  expect(show(term('beeps([{ tag: "tick" }, { tag: "reset" }, { tag: "tick" }])'))).toBe("2n");
  expect(show(term("go([])"))).toBe("{ effects: [], state: 0n }");
});

test("a run over unknown events stays folded instead of looping", () => {
  const files = { "app.ts": COUNTER, "prelude/effects.ts": readFileSync("prelude/effects.ts", "utf8"), "prelude/list.ts": readFileSync("prelude/list.ts", "utf8") };
  const e = elaborate(Object.entries(files).map(([f, t]) => parseModule(f, t)));
  const n = normalizer(e.prog, new Map(), { fuel: 100_000 });
  const scope = new Map([["es", {}], ["e", {}]]);
  const term = (src: string) => n.norm(e.world.expr("app.ts", parseExpression("app.ts", src), scope));
  expect(show(term("go(es)"))).toBe("run(step, 0n, es)");
  // One known event in front unfolds one layer, whatever the event turns out to be.
  expect(show(term("effectsOf(go([e, ...es]))"))).toBe("append(effectsOf(step(0n, e)), effectsOf(run(step, stateOf(step(0n, e)), es)))");
});
