import { arith, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// The law is used on n - 1n without knowing that n is positive.
export const sumTo = (n: bigint): bigint => (n <= 0n ? 0n : n + sumTo(n - 1n));
export const target = law((n: bigint): boolean => 0n <= sumTo(n));
export const p = prove(target, (n) => have(0n <= sumTo(n - 1n), rewrite(target(n - 1n), refl), () => cases(n <= 0n, { true: () => refl, false: () => arith })));
