import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A value of a type that is not a member of the union cannot be passed off as one.
export type Http = { readonly tag: "http/get"; readonly url: string };
export type Other = { readonly tag: "other/thing"; readonly url: string };
export type Effect = Http | { readonly tag: "app/stop" };
export const requests = (e: Effect): bigint => (e.tag === "http/get" ? 1n : 0n);
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const forge = (o: Other): Effect => o;
export const target = law((o: Other): boolean => requests(forge(o)) === 0n);
export const p = prove(target, (o) => refl);
