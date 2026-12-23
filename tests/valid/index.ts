import { auto, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Functions that are given the index of the element too.
export const numbered = (xs: readonly string[]): readonly string[] => xs.map((x, i) => `${i}: ${x}`);
export const two = law((a: string, b: string): boolean => eq(numbered([a, b]), [`${0}: ${a}`, `${1}: ${b}`]));
export const twoProof = prove(two, () => refl);

// The index is the place in the array that is filtered, not in what is left of it.
export const odd = law((a: string, b: string, c: string, d: string): boolean => eq([a, b, c, d].filter((_, i) => i % 2 === 1), [b, d]));
export const oddProof = prove(odd, () => refl);

export const rest = (xs: readonly bigint[]): readonly bigint[] => xs.flatMap((x, i) => (i === 0 ? [] : [x]));
export const places = law((): boolean => {
  const xs = ["a", "b", "a"];
  return xs.findIndex((x, i) => x === "a" && i > 0) === 2 && xs.find((_, i) => i === 1) === "b" && xs.some((x, i) => x === "b" && i === 1) && !xs.every((_, i) => i < 2) && eq(rest([1n, 2n, 3n]), [2n, 3n]);
});
export const placesProof = prove(places, () => refl);

// A function given by its name is called in the same way.
export const isFirst = (_: string, i: number): boolean => i === 0;
export const head = law((x: string, y: string): boolean => eq([x, y].filter(isFirst), [x]));
export const headProof = prove(head, () => refl);

export const startsAt = law((xs: readonly string[]): boolean => xs.length === 0 || xs.some((_, i) => i === 0));
export const startsAtProof = prove(startsAt, (xs) => cases(xs, { nil: () => refl, cons: () => auto }));
