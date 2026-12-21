import { law, prove, refl } from "../../lib/nocap-ts.ts";

// An arrow function sees the value the `let` has when it runs, not when it was made.
export const later = (): number => {
  let n = 0;
  const get = (): number => n;
  n = 1;
  return get();
};
export const target = law((): boolean => later() === 0);
export const proof = prove(target, () => refl);
