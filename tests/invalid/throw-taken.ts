import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A `throw` on a path that is taken makes the law false there.
export const small = (n: number): number => {
  if (n > 1) throw new Error("too big");
  return 0;
};
export const target = law((n: number): boolean => small(n) === 0);
export const proof = prove(target, () => auto);
