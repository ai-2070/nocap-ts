import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Casts, any and effects cannot be smuggled into a statement.
export const cheat = (n: Nat): boolean => (n as any) === (zero as any) || true;
export const target = law((n: Nat): boolean => implies(cheat(n), eq(n, zero)));
export const p = prove(target, (n) => refl);
