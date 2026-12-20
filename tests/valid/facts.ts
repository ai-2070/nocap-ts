import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Hypotheses, implications, have, absurd and rewriteBack.
export const isZero = (n: Nat): boolean => n.tag === "zero";
export const zeroOnly = law((n: Nat): boolean => implies(isZero(n), eq(n, zero)));
export const zeroOnlyProof = prove(zeroOnly, (n) => cases(isZero(n), { true: () => cases(n, { zero: () => refl, succ: () => absurd }), false: () => refl }));
export const addZero = law((x: Nat): boolean => eq(add(x, zero), x));
export const addZeroProof = prove(addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(addZero(pred), refl) }));
export const addZeroBack = law((x: Nat): boolean => eq(x, add(x, zero)));
export const addZeroBackProof = prove(addZeroBack, (x) => have(eq(add(x, zero), x), rewrite(addZero(x), refl), () => refl));
export const twice = law((x: Nat): boolean => eq(add(add(x, zero), zero), x));
export const twiceProof = prove(twice, (x) => rewrite(addZero(x), rewrite(addZero(x), refl)));
export const addSucc = law((x: Nat, y: Nat): boolean => eq(add(x, { tag: "succ", pred: y }), { tag: "succ", pred: add(x, y) }));
export const addSuccProof = prove(addSucc, (x, y) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(addSucc(pred, y), refl) }));
export const viaBack = law((x: Nat, y: Nat): boolean => eq({ tag: "succ", pred: add(x, y) }, add(x, { tag: "succ", pred: y })));
export const viaBackProof = prove(viaBack, (x, y) => rewriteBack(addSucc(x, y), refl));
