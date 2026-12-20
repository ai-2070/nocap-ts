import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Case analysis on booleans, by variable and by term.
export const and = (a: boolean, b: boolean): boolean => a && b;
export const andComm = law((a: boolean, b: boolean): boolean => and(a, b) === and(b, a));
export const andCommProof = prove(andComm, (a, b) => cases(a, { true: () => cases(b, { true: () => refl, false: () => refl }), false: () => cases(b, { true: () => refl, false: () => refl }) }));
export const max = (a: bigint, b: bigint): bigint => (a <= b ? b : a);
export const maxBound = law((a: bigint, b: bigint): boolean => a <= max(a, b) && b <= max(a, b));
export const maxBoundProof = prove(maxBound, (a, b) => cases(a <= b, { true: () => arith, false: () => arith }));
export const maxComm = law((a: bigint, b: bigint): boolean => max(a, b) === max(b, a));
export const maxCommProof = prove(maxComm, (a, b) => cases(a <= b, { true: () => cases(b <= a, { true: () => arith, false: () => refl }), false: () => cases(b <= a, { true: () => refl, false: () => arith }) }));
