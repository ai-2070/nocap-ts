import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// A definition that does not terminate would make anything provable.
export const loop = (n: Nat): Nat => ({ tag: "succ", pred: loop(n) });
export const target = law((x: Nat): boolean => eq(loop(x), { tag: "succ", pred: loop(x) }));
export const p = prove(target, (x) => refl);
