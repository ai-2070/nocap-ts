import { arith, cases, have, implies, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// Recursion on a bigint: each call is guarded so that the argument is non-negative and smaller.
export const replicate = (n: bigint, x: bigint): readonly bigint[] => (n <= 0n ? [] : [x, ...replicate(n - 1n, x)]);
export const size = (xs: readonly bigint[]): bigint => (xs.length === 0 ? 0n : 1n + size(xs.slice(1)));
export const sumTo = (n: bigint): bigint => {
  if (n <= 0n) return 0n;
  const before: bigint = n - 1n;
  return n + sumTo(before);
};

// Two functions that count down in turns.
export const tick = (n: bigint): bigint => (0n < n ? tock(n - 1n) : 0n);
export const tock = (n: bigint): bigint => (n < 1n ? 1n : tick(n - 1n));

// Induction on a bigint: the law is used on n - 1n where the facts show 0n <= n - 1n < n.
export const replicateSize = law((n: bigint, x: bigint): boolean => implies(0n <= n, size(replicate(n, x)) === n));
export const replicateSizeProof = prove(replicateSize, (n, x) =>
  cases(n <= 0n, {
    true: () => arith,
    false: () => have(0n <= n - 1n, arith, () => rewrite(replicateSize(n - 1n, x), arith)),
  }),
);

export const sumNonNegative = law((n: bigint): boolean => 0n <= sumTo(n));
export const sumNonNegativeProof = prove(sumNonNegative, (n) =>
  cases(n <= 0n, {
    true: () => refl,
    false: () => have(0n <= sumTo(n - 1n), rewrite(sumNonNegative(n - 1n), refl), () => arith),
  }),
);

export const sumAtLeast = law((n: bigint): boolean => n <= sumTo(n));
export const sumAtLeastProof = prove(sumAtLeast, (n) =>
  cases(n <= 0n, {
    true: () => arith,
    false: () => have(0n <= sumTo(n - 1n), rewrite(sumNonNegative(n - 1n), refl), () => arith),
  }),
);

export const tickSmall = law((): boolean => tick(5n) === 1n && tock(5n) === 0n);
export const tickSmallProof = prove(tickSmall, () => refl);
