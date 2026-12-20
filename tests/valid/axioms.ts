import { axiom, cases, eq, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Taken as given here; it is true, and could be proved by induction instead.
export const addZero = axiom((x: Nat): boolean => eq(add(x, zero), x));

// Rests on the axiom directly.
export const addZeroTwice = law((x: Nat): boolean => eq(add(add(x, zero), zero), x));
export const addZeroTwiceProof = prove(addZeroTwice, (x) => rewrite(addZero(x), rewrite(addZero(x), refl)));

// Rests on it through another law.
export const thrice = law((x: Nat): boolean => eq(add(add(add(x, zero), zero), zero), x));
export const thriceProof = prove(thrice, (x) => rewrite(addZeroTwice(x), rewrite(addZero(x), refl)));

// Does not rest on it at all.
export const zeroLeft = law((x: Nat): boolean => eq(add(zero, x), x));
export const zeroLeftProof = prove(zeroLeft, (x) => cases(x, { zero: () => refl, succ: () => refl }));
