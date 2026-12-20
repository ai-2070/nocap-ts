import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A set tells objects apart by identity: two equal ones are two elements.
export const target = law((): boolean => new Set([{ id: "a" }, { id: "a" }]).size === 1);
export const proof = prove(target, () => refl);
