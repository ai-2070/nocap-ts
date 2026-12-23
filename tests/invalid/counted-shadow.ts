import { auto, law, prove } from "../../lib/nocap-ts.ts";

// In the arrow function `xs` is another array, so `xs[i]` is not the element that the loop is at.
export const found = (xs: readonly string[], rows: readonly (readonly string[])[]): boolean => {
  for (let i = 0; i < xs.length; i++) if (rows.some((xs) => xs[i] === "a")) return true;
  return false;
};
export const target = law((): boolean => found(["a"], [["b"]]));
export const proof = prove(target, () => auto);
