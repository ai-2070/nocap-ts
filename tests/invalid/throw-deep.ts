import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A throw three calls down is passed on to the law.
export const check = (s: string): string => {
  if (s === "x") throw new Error("no x");
  return s;
};
export const middle = (s: string): string => check(s) + "!";
export const outer = (s: string): string => middle(s) + "?";
export const target = law((s: string): boolean => outer(s) === outer(s));
export const proof = prove(target, () => auto);
