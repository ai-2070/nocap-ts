import { law, prove, refl } from "../../lib/nocap-ts.ts";

// An arrow function reads the set when it runs, after the next change.
export const later = (): boolean => {
  const out = new Set<string>();
  const has = (x: string): boolean => out.has(x);
  out.add("a");
  return has("a");
};
export const target = law((): boolean => !later());
export const proof = prove(target, () => refl);
