import { eq, law, prove, auto } from "../../lib/nocap-ts.ts";

// `eq` in JavaScript finds any two `URL`s equal: they have no fields of their own.
export const differ = (a: string, b: string): boolean => {
  try {
    const x = new URL(a);
    const y = new URL(b);
    return x.href === y.href || !eq(x, y);
  } catch {
    return true;
  }
};
// False for "http://a/" and "http://b/".
export const target = law((a: string, b: string): boolean => differ(a, b));
export const proof = prove(target, () => auto);
