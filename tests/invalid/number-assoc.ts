import { arith, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Addition of floats is not associative.
export const target = law((a: number, b: number, c: number): boolean => a + b + c === a + (b + c));
export const p = prove(target, (a, b, c) => arith);
