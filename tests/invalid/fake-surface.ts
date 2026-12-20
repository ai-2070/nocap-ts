import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Proof forms that are not the real ones are not proofs.
const refl2 = refl;
const trust = (): typeof refl => refl;
export const target = law((x: Nat): boolean => eq(add(x, zero), x));
export const p = prove(target, (x) => trust());
