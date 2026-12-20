import { arith, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// Counting down with no lower bound never stops for a negative argument.
export const down = (n: bigint): bigint => (n === 0n ? 0n : down(n - 1n));
export const target = law((n: bigint): boolean => down(n) === 0n);
export const p = prove(target, (n) => cases(n === 0n, { true: () => refl, false: () => rewrite(target(n - 1n), refl) }));
