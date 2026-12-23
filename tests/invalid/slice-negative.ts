import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A negative bound counts from the end: this gives the last element, and is not read.
export const target = law((a: bigint, b: bigint): boolean => [a, b].slice(-1).length === 2);
export const proof = prove(target, () => auto);
