import { law, prove, refl } from "../../lib/nocap-ts.ts";

// Going through an array while adding to it goes through what is added too.
export const grow = (): number => {
  const xs: number[] = [1];
  for (const x of xs) if (xs.length < 3) xs.push(x);
  return xs.length;
};
export const target = law((): boolean => grow() === 2);
export const proof = prove(target, () => refl);
