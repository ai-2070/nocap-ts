import { cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// A field called `tag` that is not one string tells nothing apart. It is read like any other.
export type Release = { readonly tag: string; readonly draft: boolean };
export const publish = (r: Release): Release => ({ ...r, draft: false });
export const keepsTag = law((r: Release): boolean => publish(r).tag === r.tag);
export const keepsTagProof = prove(keepsTag, (r) => cases(r, { record: () => refl }));

export const retag = (r: Release, tag: string): Release => ({ tag, draft: r.draft });
export const retagged = law((r: Release, tag: string): boolean => eq(retag(r, tag), { tag, draft: r.draft }));
export const retaggedProof = prove(retagged, (r) => cases(r, { record: () => refl }));

// One of some strings, and one that may be missing.
export type Mark = { readonly tag: "old" | "new"; readonly n: bigint };
export const flip = (m: Mark): Mark => ({ tag: m.tag === "old" ? "new" : "old", n: m.n });
export const flipTwice = law((m: Mark): boolean => eq(flip(flip(m)), m));
export const flipTwiceProof = prove(flipTwice, (m) => cases(m, { record: ({ tag }) => cases(tag, { old: () => refl, new: () => refl }) }));
export type Note = { readonly tag?: string };
export const tagOf = (n: Note): string => n.tag ?? "none";
export const untagged = law((): boolean => tagOf({}) === "none");
export const untaggedProof = prove(untagged, () => refl);
