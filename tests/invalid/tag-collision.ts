import { cases, law, prove, refl } from "../../lib/nocap-ts.ts";

// Two unions that use the same tag for different cases cannot be joined.
export type A = { readonly tag: "job/run"; readonly id: bigint };
export type B = { readonly tag: "job/run"; readonly name: string };
export type Effect = A | B;
export const weight = (e: Effect): bigint => (e.tag === "job/run" ? 1n : 0n);
export const target = law((e: Effect): boolean => weight(e) === 1n);
export const p = prove(target, (e) => cases(e, { "job/run": () => refl }));
