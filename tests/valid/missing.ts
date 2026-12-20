import { auto, law, prove, refl } from "../../lib/nocap-ts.ts";

// A version as its parts: a part that is not there is compared as JavaScript compares `undefined`.
export const supported = ([major, minor]: readonly number[]): boolean => major === 2 || (major === 1 && minor! >= 4) || major! >= 3;

export const twoAlways = law((minor: number): boolean => supported([2, minor]));
export const twoAlwaysProof = prove(twoAlways, () => auto);

export const partsMissing = law((): boolean => !supported([1]) && supported([1, 5]) && !supported([]) && supported([7]));
export const partsMissingProof = prove(partsMissing, () => refl);

export const sameMissing = law((x: number | null | undefined, y: number | null | undefined): boolean => x !== y || x !== undefined || y === undefined);
export const sameMissingProof = prove(sameMissing, () => auto);
