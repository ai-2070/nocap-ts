import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A function that checks its arguments and throws. A law about it says where it does
// not throw, and is proved for every input: where it would throw, `||` stops first.
export const isRank = (s: string): boolean => s.length > 0 && s.length < 10;
export const between = (a: string | null, b: string | null): string => {
  if (a !== null && !isRank(a)) throw new Error(`Not a rank: ${a}`);
  if (b !== null && !isRank(b)) throw new RangeError(`Not a rank: ${b}`);
  if (a === null) return b === null ? "m" : b;
  return a;
};
export const keepsTheFirst = law((a: string): boolean => !isRank(a) || between(a, null) === a);
export const keepsTheFirstProof = prove(keepsTheFirst, () => auto);

// A throw in a branch that is not taken does not count.
export const firstNonEmpty = (xs: readonly string[]): string => {
  for (const x of xs) {
    if (x !== "") return x;
  }
  throw new Error("all empty");
};
export const takesTheFirst = law((x: string): boolean => x === "" || firstNonEmpty([x, ""]) === x);
export const takesTheFirstProof = prove(takesTheFirst, () => auto);

// What `catch` catches includes a `throw` of the program, also from a function it calls.
export const orDefault = (a: string): string => {
  try {
    return between(a, null);
  } catch {
    return "m";
  }
};
export const alwaysSomething = law((a: string): boolean => orDefault(a) === a || orDefault(a) === "m");
export const alwaysSomethingProof = prove(alwaysSomething, () => auto);
