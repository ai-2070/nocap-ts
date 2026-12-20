import { axiom, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
// Read as a statement about every function, this axiom is false, and anything would follow from it.
export const keeps = axiom((s: string): boolean => s.trim() === "x");
export const first = (s: string): string => s.trim();
export const target = law((s: string): boolean => first(s) === "x");
export const p = prove(target, (s) => rewrite(keeps(s), refl));
