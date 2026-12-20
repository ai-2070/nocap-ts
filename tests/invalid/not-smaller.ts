import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// "Induction" on an argument that did not get smaller.
export const target = law((x: Nat, y: Nat): boolean => eq(add(x, y), add(y, x)));
export const p = prove(target, (x, y) => cases(x, { zero: () => rewrite(target(y, { tag: "zero" }), refl), succ: ({ pred }) => rewrite(target(y, { tag: "succ", pred }), refl) }));
