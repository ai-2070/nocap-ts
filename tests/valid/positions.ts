import { auto, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Where something is in an array, and the parts of one between fixed places.
export const NAMES = ["ann", "bob", "cy"] as const;
export const found = law((): boolean => NAMES.indexOf("cy") === 2 && NAMES.findIndex((n) => n === "bob") === 1 && NAMES.findIndex((n) => n.length === 0) === -1);
export const foundProof = prove(found, () => refl);

// `===` compares numbers here: `NaN` is never found, and `-0` is `0`.
export const zeros = law((): boolean => [NaN, -0].indexOf(NaN) === -1 && [NaN, -0].indexOf(0) === 1);
export const zerosProof = prove(zeros, () => refl);

export const first = law((x: string, xs: readonly string[]): boolean => [x, ...xs].indexOf(x) === 0);
export const firstProof = prove(first, () => auto);

export const firstTwo = (xs: readonly string[]): readonly string[] => xs.slice(0, 2);
export const pair = law((a: string, b: string, xs: readonly string[]): boolean => eq(firstTwo([a, b, ...xs]), [a, b]));
export const pairProof = prove(pair, () => refl);
export const atMostTwo = law((xs: readonly string[]): boolean => firstTwo(xs).length <= 2);
export const atMostTwoProof = prove(atMostTwo, (xs) => cases(xs, { nil: () => refl, cons: ({ tail }) => cases(tail, { nil: () => refl, cons: () => refl }) }));

export const halves = law((xs: readonly bigint[]): boolean => eq([...xs.slice(0, 2), ...xs.slice(2)], xs));
export const halvesProof = prove(halves, (xs) => cases(xs, { nil: () => refl, cons: ({ tail }) => cases(tail, { nil: () => refl, cons: () => refl }) }));
export const copy = law((xs: readonly bigint[]): boolean => eq(xs.slice(), xs) && eq(xs.slice(0), xs) && eq(xs.slice(2, 1), []));
export const copyProof = prove(copy, () => auto);
