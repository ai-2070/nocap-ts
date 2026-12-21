import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A callback that gives a `let` a new value changes it for what follows.
export const counted = (xs: readonly string[]): number => {
  let n = 0;
  const ys = xs.map((x) => {
    n = n + 1;
    return x;
  });
  return n + ys.length;
};
// False: `counted(["a"])` is 2.
export const target = law((): boolean => counted(["a"]) === 1);
export const proof = prove(target, () => refl);
