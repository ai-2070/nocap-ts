import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `ys` can be shorter than the array that the loop goes through.
export const both = (xs: readonly string[], ys: readonly string[]): boolean => {
  for (let i = 0; i < xs.length; i++) if (ys[i] === undefined) return false;
  return true;
};
export const target = law((xs: readonly string[], ys: readonly string[]): boolean => both(xs, ys));
export const proof = prove(target, () => auto);
