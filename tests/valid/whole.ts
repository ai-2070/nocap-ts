import { arith, auto, cases, have, law, prove, refl } from "../../lib/nocap-ts.ts";

// Numbers that are known to be whole are read by `arith`, as far as they are exact.
const whole = (n: number): boolean => Number.isSafeInteger(n);

export const order = law((a: number, b: number, c: number): boolean => !(whole(a) && whole(b) && whole(c) && a < b && b <= c) || a < c);
export const orderProof = prove(order, () => auto);

// Below another safe integer there is room for one more.
export const oneMore = law((n: number, limit: number): boolean => !(Number.isSafeInteger(n) && Number.isSafeInteger(limit) && n < limit) || (n + 1 <= limit && Number.isSafeInteger(n + 1) && n + 1 > n));
export const oneMoreProof = prove(oneMore, () => auto);

export const countdown = law((n: number): boolean => !(Number.isSafeInteger(n) && n > 0) || (n - 1 >= 0 && n - 1 < n));
export const countdownProof = prove(countdown, (n) =>
  cases(Number.isSafeInteger(n) && n > 0, {
    true: () => have(n - 1 >= 0, arith, () => have(n - 1 < n, arith, () => auto)),
    false: () => auto,
  }),
);

// Small sums need no check of their own.
export const small = law((a: number, b: number): boolean => !(Number.isSafeInteger(a) && Number.isSafeInteger(b) && a >= 0 && a <= 1000 && b >= 0 && b <= 1000) || a + b - b === a);
export const smallProof = prove(small, () => auto);
