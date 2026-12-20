import { law, prove, refl } from "../../lib/nocap-ts.ts";

// Code that is not read can add to a `Set`, so its value is not what it was made with.
export const NAMES: Set<string> = new Set(["a"]);
export const remember = (name: string): void => {
  NAMES.add(name);
};
export const target = law((): boolean => !NAMES.has("b"));
export const proof = prove(target, () => refl);
