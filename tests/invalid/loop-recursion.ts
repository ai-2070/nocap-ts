import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A loop that calls its own function on the same array never ends.
export const spin = (xs: readonly number[]): number => {
  for (const x of xs) if (x > 0) return spin(xs);
  return 0;
};
export const target = law((): boolean => spin([1]) === 0);
export const proof = prove(target, () => refl);
