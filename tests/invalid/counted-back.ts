import { auto, law, prove } from "../../lib/nocap-ts.ts";

// The loop never ends: it sets `i` back.
export const stay = (xs: readonly string[]): boolean => {
  for (let i = 0; i < xs.length; i++) i = -1;
  return true;
};
export const target = law((xs: readonly string[]): boolean => stay(xs));
export const proof = prove(target, () => auto);
