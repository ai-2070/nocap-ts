import { law, prove, refl } from "../../lib/nocap-ts.ts";

// What a function adds to an array it was given, the caller sees.
export const fill = (xs: string[]): number => {
  xs.push("a");
  return xs.length;
};
export const after = (): number => {
  const a: string[] = [];
  const n = fill(a);
  return a.length + n - n;
};
export const target = law((): boolean => after() === 0);
export const proof = prove(target, () => refl);
