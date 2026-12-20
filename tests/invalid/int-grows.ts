import { arith, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// The argument moves away from the bound.
export const up = (n: bigint): bigint => (n <= 0n ? 0n : up(n + 1n));
export const target = law((n: bigint): boolean => up(n) === 0n);
export const p = prove(target, (n) => cases(n <= 0n, { true: () => refl, false: () => rewrite(target(n + 1n), refl) }));
