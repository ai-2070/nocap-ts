import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A throw in any round of a loop leaves the function.
export const hosts = (xs: readonly string[]): string => {
  let out = "";
  for (const x of xs) out += new URL(x).hostname;
  return out;
};
export const target = law((x: string): boolean => hosts([x]) === hosts([x]));
export const proof = prove(target, () => auto);
