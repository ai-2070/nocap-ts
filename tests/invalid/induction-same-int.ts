import { arith, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// A law used on the very same integer is circular.
export const sumTo = (n: bigint): bigint => (n <= 0n ? 0n : n + sumTo(n - 1n));
export const target = law((n: bigint): boolean => 0n <= sumTo(n));
export const p = prove(target, (n) => rewrite(target(n), refl));
