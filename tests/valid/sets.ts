import { auto, eq, law, opaque, prove, refl } from "../../lib/nocap-ts.ts";

// Which tools an agent may use: never one on the list, in any spelling, and only one it was given.
export const BLOCKED: ReadonlySet<string> = new Set(["delete_repo", "drop_table", "send_email", "delete_repo"]);

// Read by nothing: it has a loop. The laws hold whatever it gives.
export const spelled = (name: string): string => {
  let out = "";
  for (const c of name.toLowerCase()) out += c === "-" ? "_" : c;
  return out;
};
export const assumed = opaque(spelled);

export const allowed = (tool: string, granted: ReadonlySet<string>): boolean => !BLOCKED.has(spelled(tool)) && granted.has(tool);

export const blockedNever = law((tool: string, granted: ReadonlySet<string>): boolean => !BLOCKED.has(spelled(tool)) || !allowed(tool, granted));
export const blockedNeverProof = prove(blockedNever, () => auto);

export const onlyGranted = law((tool: string, granted: ReadonlySet<string>): boolean => !allowed(tool, granted) || granted.has(tool));
export const onlyGrantedProof = prove(onlyGranted, () => auto);

export const threeBlocked = law((): boolean => BLOCKED.size === 3);
export const threeBlockedProof = prove(threeBlocked, () => refl);

// A key that comes again keeps its place and takes the later value.
export const LIMITS: ReadonlyMap<string, number> = new Map([["free", 3], ["team", 20], ["free", 5]]);
export const limitOf = (plan: string): number => LIMITS.get(plan) ?? 0;

export const freeLimit = law((): boolean => limitOf("free") === 5 && eq([...LIMITS.keys()], ["free", "team"]));
export const freeLimitProof = prove(freeLimit, () => refl);

export const atMostTwenty = law((plan: string): boolean => limitOf(plan) <= 20);
export const atMostTwentyProof = prove(atMostTwenty, () => auto);

// Without the ones that come again, in the order they first came.
export const tagsOf = (xs: readonly string[]): readonly string[] => [...new Set(xs)];

export const firstOfEach = law((): boolean => eq(tagsOf(["b", "a", "b", "c", "a"]), ["b", "a", "c"]));
export const firstOfEachProof = prove(firstOfEach, () => refl);

export const copied = law((s: ReadonlySet<number>): boolean => eq(new Set(s), s));
export const copiedProof = prove(copied, () => refl);

// SameValueZero: `NaN` is found again, and `-0` is `0`.
export const zeros = law((): boolean => new Set([0, -0, NaN, NaN]).size === 2 && new Set([1, 1.0, 2]).size === 2 && new Set([NaN]).has(NaN));
export const zerosProof = prove(zeros, () => refl);

export const zeroKey = law((): boolean => eq(new Map([[0, "zero"], [-0, "minus zero"]]).get(0), "minus zero"));
export const zeroKeyProof = prove(zeroKey, () => refl);
