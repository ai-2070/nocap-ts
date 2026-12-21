import { auto, law, prove } from "../../lib/nocap-ts.ts";

// What is not used is still worked out, and throws.
export const ignore = (s: string): boolean => {
  const decoded = decodeURIComponent(s);
  return true;
};
export const target = law((s: string): boolean => ignore(s));
export const proof = prove(target, () => auto);
