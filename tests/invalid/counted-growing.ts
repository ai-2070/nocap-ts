import { auto, law, prove } from "../../lib/nocap-ts.ts";

// The loop never ends: it adds to the array that it goes through.
export const grow = (): boolean => {
  const xs: string[] = ["a"];
  for (let i = 0; i < xs.length; i++) xs.push("a");
  return true;
};
export const target = law((): boolean => grow());
export const proof = prove(target, () => auto);
