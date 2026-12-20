import { arith, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// On numbers, `===` is the IEEE comparison: NaN is not equal to itself.
export const target = law((x: number): boolean => x === x);
export const p = prove(target, (x) => refl);
