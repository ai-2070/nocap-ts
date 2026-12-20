import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// === on objects is identity in JavaScript; it must not pass as structural equality.
export const target = law((x: Nat): boolean => add(x, zero) === x);
export const p = prove(target, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(target(pred), refl) }));
