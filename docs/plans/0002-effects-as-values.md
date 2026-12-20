# Plan: effects as pure values, extended by imports

## Goal

- Verified code stays pure: it returns effect requests as data and never performs them.
- An effect library is an ordinary module: request types, constructors, an optional model.
- Laws say what a program requests, for every response the world could give.
- The verifier itself still does no IO; interpreters are separate, unverified code.

## What the current build cannot do yet

- `type Effect = Http | Log` is rejected: a union must list object types, and types are nominal.
- Tags must be plain names, so `"http/get"` is rejected.
- Tuples are not in the subset, so `step` returns a record, not `[state, effects]`.
- The axiom list in a verdict is always empty; nothing can be marked as an assumption.
- Only relative imports load, so a library cannot come from a package.

## Shape

- `type Step<S, F> = { readonly state: S; readonly effects: readonly F[] }`.
- `step(state, event): Step<State, Effect>`; responses come back as events.
- `run(step, state, events)` folds a list of events, so laws can talk about whole runs.
- Each step terminates, so a program that runs forever still passes the termination check.

## Milestones

1. Unions of unions: `type Effect = Http | Log` flattens the members' cases into one type; the kernel lets a member be used where the union is expected. Tags may be namespaced (`"http/get"`), and `cases` takes them as quoted keys.
2. Tag collisions: two members with the same tag is an error at the union, naming both modules, with the rename as help. Corpus cases for collisions and for passing a non-member.
3. Prelude: `prelude/effects.ts` with `Step`, `run`, and helpers for laws over effect lists (`all`, `count`).
4. Models as assumptions: `model(...)` in `lib/tsproof.ts` marks a pure function as a description of the world. Every model a law mentions is listed in the verdict's `axioms` with its hash, is covered by the claim hash, and shows up in `--against`.
5. Example: a retry state machine using an `http` and a `log` library. Laws: requests only go to allowed hosts; at most `maxRetries + 1` requests per run; proofs by induction on events with `arith`.
6. Reference libraries and shell, unverified: `effects/log.ts` and `effects/http.ts` (pure halves), `effects/log.run.ts` (the only interpreter that ships), `lib/shell.ts` (the loop). No real `http` interpreter: a test drives the `http` requests through the shell with a fake `fetch`, so nothing in the repo touches the network. The purity scan covers the pure halves.
7. Docs: an "Effects" section in the guide, the skill updated, and `docs/THREAT_MODEL.md` stating that interpreters are trusted and that laws cover requests, not the world.
8. Package imports: the loader in `main.ts` resolves bare specifiers, so a library can live in `node_modules`.

## Done means

- `bun test` and `bun check` pass; the calculus id is regenerated.
- The example's laws are proved; changing the retry bound in code refutes the bound law with a counterexample run.
- A law that mentions a model lists it; editing the model changes that law's claim and no other.
- `tests/invalid` gains: tag collision, forged effect of a non-member type, a model used without being listed.
- Two runs on the same input still produce identical bytes.

## Out of scope

- Continuations or free-monad style effects; `async` in verified code; tuples.
- Proving an interpreter correct, liveness, timing, or what ends up on disk or the wire.
- Body-less declarations (true axioms) and foreign code.

## Decisions

- Unions: kernel subsumption. A member type can be used where the union is expected.
- Tag namespaces: a convention (`"library/name"`) plus the collision error at the union. No declared-prefix rule.
- Package imports (milestone 8) are part of this work.
- Interpreters: `log` only. `http` ships as a pure library with a fake-`fetch` test.

## Outcome

All eight milestones are built on `LZL0/effects-as-values`, one commit each.

Where the build differs from this plan:

- `run` reads a step's result through `stateOf` and `effectsOf` rather than its fields, so that it unfolds one event at a time even when the step is not yet decided. Proofs about runs depend on this.
- A value of a union that has been narrowed to a member's case can be passed as the member. The plan did not ask for it; dispatching on a tag and handing the effect to a library function needs it.
- The kernel checks that a union really has every case of each union it claims to contain, instead of trusting the front end.
- The counterexample search was reworked to enumerate sequences, since a bug in a program shows up as a run of events.
- "A model used without being listed" is covered by tests of the listing, not by a file in `tests/invalid`: the corpus can only say that a law is not proved.
- The shell delivers only events that a handler emits before it finishes.
- Re-exports are not followed: a name is imported from the module that declares it.
