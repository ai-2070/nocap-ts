import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A cast to one case of a union does not make the value that case.
export type Shape = { readonly kind: "box"; readonly size: number } | { readonly kind: "dot" };
export const size = (s: Shape): number => (s as { readonly kind: "box"; readonly size: number }).size;
export const target = law((s: Shape): boolean => typeof size(s) === "number");
export const proof = prove(target, () => auto);
