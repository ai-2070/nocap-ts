import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// A fact with a premise cannot be used before the premise is known.
export const isZero = (n: Nat): boolean => n.tag === "zero";
export const lemma = law((n: Nat): boolean => implies(isZero(n), eq(n, zero)));
export const lemmaProof = prove(lemma, (n) => cases(n, { zero: () => refl, succ: () => refl }));
export const target = law((n: Nat): boolean => eq(n, zero));
export const p = prove(target, (n) => rewrite(lemma(n), refl));
