import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `continue` adds one to `i` too.
export const places = (xs: readonly string[]): number => {
  let sum = 0;
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] === "skip") continue;
    sum += i;
  }
  return sum;
};
export const target = law((): boolean => places(["skip", "a"]) === 0);
export const proof = prove(target, () => auto);
