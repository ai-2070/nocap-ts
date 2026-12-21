import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A function that may throw cannot be read inside an arrow function.
export const all = (xs: readonly string[]): readonly string[] => {
  try {
    return xs.map((x) => decodeURIComponent(x));
  } catch {
    return xs;
  }
};
// False: `all(["%41"])` is ["A"].
export const target = law((xs: readonly string[]): boolean => all(xs).length === xs.length && (xs.length === 0 || all(xs)[0] === xs[0]));
export const proof = prove(target, () => auto);
