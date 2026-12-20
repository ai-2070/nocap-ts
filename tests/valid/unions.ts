import { cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Two "libraries" of requests, with namespaced tags.
export type Http = { readonly tag: "http/get"; readonly url: string } | { readonly tag: "http/post"; readonly url: string; readonly body: string };
export type Log = { readonly tag: "log/info"; readonly message: string };
export const httpGet = (url: string): Http => ({ tag: "http/get", url });
export const logInfo = (message: string): Log => ({ tag: "log/info", message });

// A union built out of both, plus a case of its own.
export type Effect = Http | Log | { readonly tag: "app/stop" };

// A member is used where the union is expected, alone and inside an array.
export const both = (url: string): readonly Effect[] => [httpGet(url), logInfo(url), { tag: "app/stop" }];
export const widen = (h: Http): Effect => h;

// Once a value of the union is known to be a member's case, it can be passed as the member.
export const urlOf = (h: Http): string => (h.tag === "http/get" ? h.url : h.url);
export const target = (e: Effect): string => {
  switch (e.tag) {
    case "http/get":
      return urlOf(e);
    case "http/post":
      return urlOf(e);
    case "log/info":
      return e.message;
    default:
      return "";
  }
};
export const isRequest = (e: Effect): boolean => e.tag === "http/get" || e.tag === "http/post";

export const getTarget = law((url: string): boolean => target(httpGet(url)) === url);
export const getTargetProof = prove(getTarget, (url) => refl);

export const widenKeeps = law((h: Http): boolean => eq(target(widen(h)), urlOf(h)));
export const widenKeepsProof = prove(widenKeeps, (h) => cases(h, { "http/get": () => refl, "http/post": () => refl }));

export const requestsHaveTargets = law((e: Effect): boolean => isRequest(e) === (e.tag === "http/get" || e.tag === "http/post"));
export const requestsHaveTargetsProof = prove(requestsHaveTargets, (e) =>
  cases(e, { "http/get": () => refl, "http/post": () => refl, "log/info": () => refl, "app/stop": () => refl }),
);
