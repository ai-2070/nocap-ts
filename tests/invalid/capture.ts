import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Reusing the name of a variable in scope must not confuse two values.
export const target = law((x: Nat, y: Nat): boolean => eq(add(x, y), add(y, x)));
export const p = prove(target, (x, y) => cases(x, { zero: () => cases(y, { zero: () => refl, succ: ({ pred }) => hole() }), succ: ({ pred: y }) => refl }));
