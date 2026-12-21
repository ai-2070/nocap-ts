import { auto, law, prove, refl } from "../../lib/nocap-ts.ts";

// A version as its parts: a part that is not there is compared as JavaScript compares `undefined`.
export const supported = ([major, minor]: readonly number[]): boolean => major === 2 || (major === 1 && minor! >= 4) || major! >= 3;

export const twoAlways = law((minor: number): boolean => supported([2, minor]));
export const twoAlwaysProof = prove(twoAlways, () => auto);

export const partsMissing = law((): boolean => !supported([1]) && supported([1, 5]) && !supported([]) && supported([7]));
export const partsMissingProof = prove(partsMissing, () => refl);

export const sameMissing = law((x: number | null | undefined, y: number | null | undefined): boolean => x !== y || x !== undefined || y === undefined);
export const sameMissingProof = prove(sameMissing, () => auto);

// A long chain of tests, some of them joined with `&&`: what follows each is read once.
export const reserved = ([a, b, c]: readonly number[]): boolean =>
  a === 0 ||
  (a === 1 && b === 2 && c === 3) ||
  (a === 4 && b! >= 5 && b! <= 6) ||
  (a === 7 && b === 8 && c === 9) ||
  (a === 10 && b! >= 11 && c! <= 12) ||
  (a === 13 && b === 14 && c === 15) ||
  (a === 16 && b! >= 17 && b! <= 18) ||
  (a === 19 && b === 20 && c === 21) ||
  (a === 22 && b === 23 && c! >= 24) ||
  (a === 25 && b === 26 && c === 27) ||
  (a === 28 && b! >= 29 && c === 30) ||
  (a === 31 && b === 32 && c === 33) ||
  (a === 34 && (b === 35 || b === 36)) ||
  a! >= 224;

export const reservedHigh = law((b: number, c: number): boolean => reserved([230, b, c]) && !reserved([100, b, c]));
export const reservedHighProof = prove(reservedHigh, () => auto);

// `c ? x : null` without a type is `null`, or what `x` is.
export type Team = { readonly leadId: string | null; readonly members: ReadonlySet<string> };
export const leadOf = (team: Team): string | null => {
  const lead = team.leadId && team.members.has(team.leadId) ? team.leadId : null;
  return lead;
};
export const leadIsMember = law((team: Team): boolean => {
  const lead = leadOf(team);
  return lead === null || team.members.has(lead);
});
export const leadIsMemberProof = prove(leadIsMember, () => auto);

// After `if (a && x === undefined) return`, `x` is there where `a` held, and may not be where
// it did not. `??` and `== null` are read on both ways.
export const labelOf = (strict: boolean, x: string | undefined): string => {
  if (strict && x === undefined) return "none";
  return x ?? "missing";
};
export const looseLabel = (strict: boolean, x: string | null): string => {
  if (strict && x == null) return "none";
  return x == null ? "missing" : x;
};
export const guarded = law((strict: boolean, x: string | undefined, y: string | null): boolean =>
  labelOf(strict, x) === (x === undefined ? (strict ? "none" : "missing") : x) &&
  looseLabel(strict, y) === (y === null ? (strict ? "none" : "missing") : y));
export const guardedProof = prove(guarded, () => auto);
