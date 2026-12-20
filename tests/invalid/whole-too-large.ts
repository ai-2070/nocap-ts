import { auto, law, prove } from "../../lib/nocap-ts.ts";

// False for n = Number.MAX_SAFE_INTEGER + 1: adding 1 to 2^53 gives 2^53. Nothing says that `n` is safe, only that it is whole.
export const target = law((n: number): boolean => !Number.isInteger(n) || n < n + 1);
export const proof = prove(target, () => auto);
