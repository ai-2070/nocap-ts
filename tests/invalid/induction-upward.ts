import { arith, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// A law used inside its own proof on a larger argument proves nothing.
export const sumTo = (n: bigint): bigint => (n <= 0n ? 0n : n + sumTo(n - 1n));
export const target = law((n: bigint): boolean => sumTo(n) <= sumTo(n + 1n));
export const p = prove(target, (n) => have(sumTo(n + 1n) <= sumTo(n + 1n + 1n), rewrite(target(n + 1n), refl), () => arith));
