import { auto, law, prove } from "../../lib/nocap-ts.ts";

// Nothing is at 0 in an empty array, and what is not found is at -1.
export const target = law((xs: readonly string[]): boolean => xs.findIndex((x) => x === "a") >= 0);
export const proof = prove(target, () => auto);
