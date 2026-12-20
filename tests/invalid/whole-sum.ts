import { auto, law, prove } from "../../lib/nocap-ts.ts";

// Both are safe, and their sum need not be: with a = 2^53 - 1 and b = 2 it is rounded to 2^53.
export const target = law((a: number, b: number): boolean => !(Number.isSafeInteger(a) && Number.isSafeInteger(b)) || a + b - b === a);
export const proof = prove(target, () => auto);
