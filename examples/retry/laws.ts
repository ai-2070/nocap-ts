import { implies, law } from "../../lib/nocap-ts.ts";
import { effectsOf, run, stateOf } from "../../prelude/effects.ts";
import { all, count } from "../../prelude/list.ts";
import { allowed, initial, isRequest, maxRetries, step, valid, type Event, type State } from "./app.ts";

// Whatever state the program is in and whatever events arrive, in any order,
// every request it asks for goes to the one allowed target.
export const onlyTarget = law((s: State, events: readonly Event[]): boolean => all(allowed, effectsOf(run(step, s, events))));

// From the start, over any run, the program asks for at most maxRetries + 1 requests.
export const boundedRequests = law((events: readonly Event[]): boolean => count(isRequest, effectsOf(run(step, initial, events))) <= maxRetries + 1n);

// The retry counter never goes below zero.
export const staysValid = law((s: State, e: Event): boolean => implies(valid(s), valid(stateOf(step(s, e)))));
