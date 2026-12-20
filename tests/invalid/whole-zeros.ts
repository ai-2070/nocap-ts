import { arith, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// `0 === -0`, and they are not the same value.
export const target = law((a: number, b: number): boolean => !(Number.isSafeInteger(a) && Number.isSafeInteger(b) && a <= b && b <= a) || eq(a, b));
export const proof = prove(target, (a, b) =>
  cases(Number.isSafeInteger(a) && Number.isSafeInteger(b) && a <= b && b <= a, { true: () => arith, false: () => arith }),
);
