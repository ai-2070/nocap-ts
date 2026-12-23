import { auto, law, prove } from "../../lib/nocap-ts.ts";

// The second bound is a place, not a number of elements.
export const target = law((a: bigint, b: bigint, c: bigint): boolean => [a, b, c].slice(1, 2).length === 2);
export const proof = prove(target, () => auto);
