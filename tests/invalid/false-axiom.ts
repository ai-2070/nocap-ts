import { axiom, eq, law, prove, rewrite, refl } from "../../lib/nocap-ts.ts";

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// A false axiom would make anything provable. It is found false on small values.
export const collapse = axiom((x: Nat): boolean => eq(x, zero));
export const target = law((x: Nat): boolean => eq(add(x, x), zero));
export const p = prove(target, (x) => rewrite(collapse(x), refl));
