import { law, prove, refl } from "../../lib/nocap-ts.ts";

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };

// Each call shrinks something, but not the same thing: the arguments swap and grow back.
export const left = (a: Nat, b: Nat): boolean => (a.tag === "zero" ? true : right({ tag: "succ", pred: b }, a.pred));
export const right = (a: Nat, b: Nat): boolean => (b.tag === "zero" ? true : left({ tag: "succ", pred: a }, b.pred));
export const target = law((a: Nat, b: Nat): boolean => left(a, b));
export const p = prove(target, (a, b) => refl);
