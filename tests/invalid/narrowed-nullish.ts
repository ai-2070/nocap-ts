import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A test that rules `undefined` out on one way only: on the other, `??` takes the right side.
export const pick = (a: boolean, x: bigint | undefined): bigint => {
  if (a && x === undefined) return 0n;
  return x ?? 1n;
};
// False: `pick(false, undefined)` is 1n.
export const target = law((a: boolean, x: bigint | undefined): boolean => x !== undefined || pick(a, x) === 0n);
export const proof = prove(target, () => auto);
