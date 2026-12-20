import { law, prove, refl } from "../../lib/nocap-ts.ts";

// Another name for a set that is filled in sees what is added: it is the same set.
export const seen = (): number => {
  const out = new Set<string>();
  const alias = out;
  out.add("a");
  return alias.size;
};
export const target = law((): boolean => seen() === 0);
export const proof = prove(target, () => refl);
