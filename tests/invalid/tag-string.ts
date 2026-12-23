import { cases, law, prove, refl } from "../../lib/nocap-ts.ts";

// `tag` can be any string here, so no value of it may be taken for the only case.
export type Release = { readonly tag: string; readonly draft: boolean };
export const target = law((r: Release): boolean => r.tag === "");
export const proof = prove(target, (r) => cases(r, { record: () => refl }));
