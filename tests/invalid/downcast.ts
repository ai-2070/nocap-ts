import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A value of the union is not a value of a member until its case is known.
export type Http = { readonly tag: "http/get"; readonly url: string };
export type Log = { readonly tag: "log/info"; readonly message: string };
export type Effect = Http | Log;
export const urlOf = (h: Http): string => h.url;
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const anyUrl = (e: Effect): string => urlOf(e);
export const target = law((e: Effect): boolean => anyUrl(e) === anyUrl(e));
export const p = prove(target, (e) => refl);
