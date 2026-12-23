import { auto, law, prove } from "../../lib/nocap-ts.ts";

// There is no element after the last one.
export const all = (xs: readonly string[]): boolean => {
  for (let i = 0; i < xs.length; i++) if (xs[i + 1] === undefined) return false;
  return true;
};
export const target = law((x: string): boolean => all([x]));
export const proof = prove(target, () => auto);
