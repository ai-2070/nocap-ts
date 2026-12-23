import { auto, law, prove } from "../../lib/nocap-ts.ts";

// One round too many, where `xs[i]` is `undefined`. Such a loop is not read.
export const present = (xs: readonly string[]): boolean => {
  for (let i = 0; i <= xs.length; i++) if (xs[i] === undefined) return false;
  return true;
};
export const target = law((xs: readonly string[]): boolean => present(xs));
export const proof = prove(target, () => auto);
