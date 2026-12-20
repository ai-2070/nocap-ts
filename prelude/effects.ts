// Programs with effects, as pure functions.
//
// A program is a `step` function: given its state and an event, it returns
// the next state and the effects it asks for, as plain values. It performs
// nothing itself. `run` folds a list of events, so that laws can speak about
// everything a program asks for over a whole run.

import { append } from "./list.ts";

/** What one step gives back: the next state, and the effects requested. */
export type Step<S, F> = { readonly state: S; readonly effects: readonly F[] };

export const stateOf = <S, F>(result: Step<S, F>): S => result.state;

export const effectsOf = <S, F>(result: Step<S, F>): readonly F[] => result.effects;

/** Feeds the events to `step` in order. The result holds the final state and every effect requested, in order. */
export const run = <S, E, F>(step: (state: S, event: E) => Step<S, F>, state: S, events: readonly E[]): Step<S, F> => {
  if (events.length === 0) return { state, effects: [] };
  const rest: Step<S, F> = run(step, stateOf(step(state, events[0]!)), events.slice(1));
  return { state: stateOf(rest), effects: append(effectsOf(step(state, events[0]!)), effectsOf(rest)) };
};
