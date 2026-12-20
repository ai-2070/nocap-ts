// Fetch one URL, retrying a bounded number of times. The program is a pure
// step function: it asks for requests and log lines, and performs neither.

import { httpGet, type Http, type HttpEvent } from "../../effects/http.ts";
import { logInfo, type Log } from "../../effects/log.ts";
import type { Step } from "../../prelude/effects.ts";

export type Effect = Http | Log;

export type Event = { readonly tag: "app/start" } | HttpEvent;

export type State =
  | { readonly tag: "idle" }
  | { readonly tag: "waiting"; readonly retriesLeft: bigint }
  | { readonly tag: "done"; readonly ok: boolean };

export const target: string = "https://example.com/data";
export const maxRetries: bigint = 2n;
export const initial: State = { tag: "idle" };

const stay = (s: State): Step<State, Effect> => ({ state: s, effects: [] });

export const step = (s: State, e: Event): Step<State, Effect> => {
  if (e.tag === "app/start") {
    return s.tag === "idle" ? { state: { tag: "waiting", retriesLeft: maxRetries }, effects: [httpGet(target), logInfo("started")] } : stay(s);
  }
  if (s.tag !== "waiting") return stay(s);
  if (e.tag === "http/response" && e.status === 200n) return { state: { tag: "done", ok: true }, effects: [logInfo("succeeded")] };
  return 0n < s.retriesLeft
    ? { state: { tag: "waiting", retriesLeft: s.retriesLeft - 1n }, effects: [httpGet(target), logInfo("retrying")] }
    : { state: { tag: "done", ok: false }, effects: [logInfo("gave up")] };
};

// ---- what the laws talk about ---------------------------------------------

/** A request is allowed only if it goes to the one target. */
export const allowed = (f: Effect): boolean => (f.tag === "http/get" ? f.url === target : true);

export const isRequest = (f: Effect): boolean => f.tag === "http/get";

/** How many more requests a state may still lead to. */
export const budget = (s: State): bigint => (s.tag === "idle" ? maxRetries + 1n : s.tag === "waiting" ? s.retriesLeft : 0n);

/** States the program can be in: the retry counter never goes below zero. */
export const valid = (s: State): boolean => (s.tag === "waiting" ? 0n <= s.retriesLeft : true);
