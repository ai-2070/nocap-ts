import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// A proof with a gap is not a proof.
export const target = law((x: Nat): boolean => eq(add(x, zero), x));
export const p = prove(target, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => have(eq(add(pred, zero), pred), hole(), (h) => rewrite(h, refl)) }));
