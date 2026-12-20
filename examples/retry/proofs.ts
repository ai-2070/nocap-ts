import { arith, cases, have, implies, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
import { effectsOf, run, stateOf } from "../../prelude/effects.ts";
import { all, append, count } from "../../prelude/list.ts";
import { allowed, budget, initial, isRequest, step, valid, type Effect, type Event, type State } from "./app.ts";
import * as laws from "./laws.ts";

// ---- lemmas about lists of effects ----------------------------------------

export const allAppend = law((xs: readonly Effect[], ys: readonly Effect[]): boolean => all(allowed, append(xs, ys)) === (all(allowed, xs) && all(allowed, ys)));

export const allAppendProof = prove(allAppend, (xs, ys) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) => cases(allowed(head), { true: () => rewrite(allAppend(tail, ys), refl), false: () => refl }),
  }),
);

export const countAppend = law((xs: readonly Effect[], ys: readonly Effect[]): boolean => count(isRequest, append(xs, ys)) === count(isRequest, xs) + count(isRequest, ys));

export const countAppendProof = prove(countAppend, (xs, ys) =>
  cases(xs, {
    nil: () => arith,
    cons: ({ head, tail }) => cases(isRequest(head), { true: () => rewrite(countAppend(tail, ys), arith), false: () => rewrite(countAppend(tail, ys), arith) }),
  }),
);

// ---- one step ---------------------------------------------------------------

// Every effect of one step is allowed.
export const stepAllowed = law((s: State, e: Event): boolean => all(allowed, effectsOf(step(s, e))));

export const stepAllowedProof = prove(stepAllowed, (s, e) =>
  cases(e, {
    "app/start": () => cases(s, { idle: () => refl, waiting: () => refl, done: () => refl }),
    "http/response": ({ status }) =>
      cases(s, {
        idle: () => refl,
        waiting: ({ retriesLeft }) => cases(status === 200n, { true: () => refl, false: () => cases(0n < retriesLeft, { true: () => refl, false: () => refl }) }),
        done: () => refl,
      }),
    "http/failed": () => cases(s, { idle: () => refl, waiting: ({ retriesLeft }) => cases(0n < retriesLeft, { true: () => refl, false: () => refl }), done: () => refl }),
  }),
);

// One step never spends more than it has: its requests plus what is left fit in what there was.
export const stepBudget = law((s: State, e: Event): boolean => implies(valid(s), count(isRequest, effectsOf(step(s, e))) + budget(stateOf(step(s, e))) <= budget(s)));

export const stepBudgetProof = prove(stepBudget, (s, e) =>
  cases(e, {
    "app/start": () => cases(s, { idle: () => refl, waiting: () => arith, done: () => refl }),
    "http/response": ({ status }) =>
      cases(s, {
        idle: () => refl,
        waiting: ({ retriesLeft }) => cases(status === 200n, { true: () => arith, false: () => cases(0n < retriesLeft, { true: () => arith, false: () => arith }) }),
        done: () => refl,
      }),
    "http/failed": () => cases(s, { idle: () => refl, waiting: ({ retriesLeft }) => cases(0n < retriesLeft, { true: () => arith, false: () => arith }), done: () => refl }),
  }),
);

export const staysValid = prove(laws.staysValid, (s, e) =>
  cases(e, {
    "app/start": () => cases(s, { idle: () => refl, waiting: () => refl, done: () => refl }),
    "http/response": ({ status }) =>
      cases(s, {
        idle: () => refl,
        waiting: ({ retriesLeft }) => cases(status === 200n, { true: () => refl, false: () => cases(0n < retriesLeft, { true: () => arith, false: () => refl }) }),
        done: () => refl,
      }),
    "http/failed": () => cases(s, { idle: () => refl, waiting: ({ retriesLeft }) => cases(0n < retriesLeft, { true: () => arith, false: () => refl }), done: () => refl }),
  }),
);

// ---- whole runs ---------------------------------------------------------------

export const onlyTarget = prove(laws.onlyTarget, (s, events) =>
  cases(events, {
    nil: () => refl,
    cons: ({ head, tail }) =>
      rewrite(
        allAppend(effectsOf(step(s, head)), effectsOf(run(step, stateOf(step(s, head)), tail))),
        rewrite(stepAllowed(s, head), rewrite(laws.onlyTarget(stateOf(step(s, head)), tail), refl)),
      ),
  }),
);

// From any valid state, a run asks for no more requests than the state's budget.
export const runBudget = law((s: State, events: readonly Event[]): boolean => implies(valid(s), count(isRequest, effectsOf(run(step, s, events))) <= budget(s)));

export const runBudgetProof = prove(runBudget, (s, events) =>
  cases(events, {
    nil: () => cases(s, { idle: () => refl, waiting: () => refl, done: () => refl }),
    cons: ({ head, tail }) =>
      cases(valid(s), {
        false: () => refl,
        true: () =>
          rewrite(
            countAppend(effectsOf(step(s, head)), effectsOf(run(step, stateOf(step(s, head)), tail))),
            // The next state is valid, so the induction hypothesis applies to the rest of the run.
            have(valid(stateOf(step(s, head))), rewrite(laws.staysValid(s, head), refl), () =>
              have(count(isRequest, effectsOf(run(step, stateOf(step(s, head)), tail))) <= budget(stateOf(step(s, head))), rewrite(runBudget(stateOf(step(s, head)), tail), refl), () =>
                have(count(isRequest, effectsOf(step(s, head))) + budget(stateOf(step(s, head))) <= budget(s), rewrite(stepBudget(s, head), refl), () => arith),
              ),
            ),
          ),
      }),
  }),
);

export const boundedRequests = prove(laws.boundedRequests, (events) => rewrite(runBudget(initial, events), refl));
