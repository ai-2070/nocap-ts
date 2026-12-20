import { expect, test } from "bun:test";
import { render } from "../../src/diag/diagnostic.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import { subst, tInt, termKey, type Term } from "../../src/kernel/term.ts";
import { call, program, succ, x, zero } from "./build.ts";

const lam = (name: string, body: Term): Term => ({ k: "lam", params: [{ name, type: tInt }], body });

test("keys ignore bound names, field order and spans", () => {
  expect(termKey(lam("a", x("a")))).toBe(termKey(lam("b", x("b"))));
  expect(termKey(lam("a", x("free")))).not.toBe(termKey(lam("a", x("a"))));
  const ab: Term = { k: "ctor", tag: "p", fields: [["a", zero], ["b", zero]] };
  const ba: Term = { k: "ctor", tag: "p", fields: [["b", zero], ["a", zero]], at: { file: "f", start: 1, end: 2 } };
  expect(termKey(ab)).toBe(termKey(ba));
});

test("substitution does not capture", () => {
  // (y) => x, with x := y, must not become the identity function.
  const out = subst(lam("y", x("x")), new Map([["x", x("y")]]));
  expect(termKey(out)).toBe(termKey(lam("z", x("y"))));
});

test("a call unfolds only when its conditions are decided", () => {
  const n = normalizer(program(), new Map(), { fuel: 10_000 });
  expect(show(n.norm(call("add", succ(succ(zero)), x("b"))))).toBe("succ(succ(b))");
  expect(show(n.norm(call("add", x("a"), zero)))).toBe("add(a, zero)");
  expect(show(n.norm(call("add", succ(x("a")), zero)))).toBe("succ(add(a, zero))");
});

test("evaluation is bounded by fuel", () => {
  const n = normalizer(program(), new Map(), { fuel: 3 });
  expect(() => n.norm(call("add", succ(succ(zero)), zero))).toThrow();
});

test("rendering points at the source", () => {
  const sources = new Map([["proofs.ts", "line one\n    succ: (p) => refl,\n"]]);
  const text = render(
    { code: "P0201", title: "title", at: { file: "proofs.ts", start: 26, end: 30 }, label: "sides differ", notes: [{ label: "goal", text: "g" }], help: ["do this"] },
    sources,
  );
  expect(text).toBe(
    ["error[P0201]: title", " --> proofs.ts:2:18", "  |", "2 |     succ: (p) => refl,", "  |                  ^^^^ sides differ", "  |", "  = goal: g", "  = help: do this"].join("\n"),
  );
});
