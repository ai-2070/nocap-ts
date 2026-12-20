import { auto, law, prove } from "../../lib/nocap-ts.ts";
// `a?.b` is `undefined` when `a` is missing, also when it is `null`.
export type Inner = { b: string | null };
export const read = (a: Inner | null): string | null | undefined => a?.b;
export const target = law((a: Inner | null): boolean => a !== null || read(a) === null);
export const p = prove(target, () => auto);
