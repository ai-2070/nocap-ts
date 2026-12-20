# Threat model

What a `proved` verdict means, what it rests on, and what it does not cover.
Read this before relying on a verdict for anything that matters.

## What a proved law guarantees

If the trusted parts below are correct, then for every value of the law's
parameters the statement evaluates to `true`, in the semantics of the core
language the kernel checks.

It says nothing about time, memory, or what happens when a function overflows
the stack at run time. A verdict of `refuted` is as reliable as `proved`: the
counterexample is a concrete input on which the statement evaluates to `false`.

## What is trusted

- **The kernel** (`src/kernel/`): evaluation, type checking, termination, the
  proof rules and the arithmetic procedure. It has not been audited or proved
  sound. Review has found soundness bugs in it before; expect more.
- **The front end** (`src/syntax/`): proofs are about the core terms it
  produces. If it misreads TypeScript, a law is proved about the wrong
  program. A test compares the core interpreter with Bun on the examples and
  the prelude; the match is tested, not proved.
- **The statements.** A law can say less than it seems to. Read the laws.
- **The pipeline** (`src/check.ts`, `src/claim/`): which proof belongs to
  which law, and when a law that relies on others counts as proved.
- **Bun and JavaScriptCore**, which run both the verifier and the program.

Not trusted: the explainer, the counterexample search and the renderer. None
of them can turn a law into `proved`. The author of a proof is not trusted
either: a proof is data, it is never run, and it cannot add assumptions.

## Programs with effects

Verified code performs nothing. A program is a step function that returns the
effects it asks for as values; the shell performs them.

- **Laws cover requests, not the world.** A law about a program says which
  effects it asks for and in which states. It does not say that a request
  succeeded, what a server answered, or what ended up on disk or on the wire.
- **The strongest laws quantify over every answer.** Answers reach the program
  as events. A law stated for all sequences of events holds whatever the world
  does, including answers no real server would give.
- **A model is an assumption.** A function marked with `model(...)` describes
  how the world may respond. A law that mentions it is about the model. It says
  something about the world only as far as the model is right, and nothing
  checks that it is. Every such law lists the model in its verdict's `axioms`,
  and the claim hash covers it.
- **Interpreters and the shell are trusted and unverified.** `lib/shell.ts`
  and the `*.run.ts` files carry requests out. A handler that sends a request
  somewhere else, drops it, or sends it twice breaks what the laws promise
  without any law failing. Nothing in the verifier reads these files.
- **Effects that are not requested are not covered.** Code outside the
  verified subset can do anything. Laws constrain only what goes through the
  step function.
- **Tags identify effects.** The shell picks a handler by tag. Joining two
  libraries that use the same tag is an error; a handler registered under the
  wrong tag is not something the verifier can see.

## Reports and saved reports

- The same input gives the same report, byte for byte. The checker reads no
  file, clock, environment or cache.
- A claim hash covers the calculus, the statement with every definition it
  mentions, and the models it assumes. It does not cover the proof.
- A saved report is evidence only about the calculus it was made under.
  `--against` refuses one made under another, and reports any law that was
  proved there and is not proved, or is a different claim, now.
- Nothing stops a saved report from being edited. Keep it where the party
  being checked cannot write.

## Not defended against

- A hostile command line: whoever chooses the files and flags chooses what is
  checked. Run the final check somewhere the author of the change cannot alter.
- Hostile code outside the subset, hostile dependencies, or a compromised Bun.
- Laws that were weakened. Compare reports with `--against`, and review
  changes to the laws file.

## Known limits

- No `number`, no mutual recursion, no recursion on a bigint, no axioms beyond
  models, no foreign code.
- Events a handler emits after it has finished are not delivered by the shell.
- The counterexample search tries small values only. Not finding one means
  nothing.
