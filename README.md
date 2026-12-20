# tsproof

A formal verifier for pure TypeScript, built for AI agents to use. You state a
law as a boolean function; an agent writes a proof; the verifier accepts the
change only if every law is proved.

```ts
// laws.ts: what must always hold
export const sortSorted = law((xs: readonly bigint[]): boolean => isSorted(sort(xs)));

// proofs.ts: why it holds, checked and never run
export const sortSorted = prove(laws.sortSorted, (xs) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) =>
      have(isSorted(sort(tail)), rewrite(laws.sortSorted(tail), refl), () => rewrite(laws.insertSorted(head, sort(tail)), refl)),
  }),
);
```

```
$ bun src/main.ts check examples/sort/laws.ts examples/sort/proofs.ts --text
proved  insertSorted  examples/sort/laws.ts  claim <hash>
proved  sortSorted    examples/sort/laws.ts  claim <hash>
...
ok: 5 proved (calculus 1, <hash>)
```

Requires Bun 1.5 or later. There are no runtime dependencies.

## Use

    bun install                      # type definitions only
    bun src/main.ts check <laws.ts> <proofs.ts> [--text] [--against report.json]
    bun src/main.ts guide            # the whole language, sized for a model's context
    bun run build                    # dist/tsproof, a single executable

Exit status is 0 only when every law is proved. The default output is JSON;
`--text` prints the same report with Rust-style diagnostics. Give agents
[`skills/tsproof/SKILL.md`](skills/tsproof/SKILL.md) and `tsproof guide`.

Each law gets one verdict:

- `proved`: the kernel accepted the proof, and every law it relies on is proved.
- `open`: no proof yet, or the proof has a `hole()`.
- `invalid-proof`: a step does not check. The diagnostic shows the goal there.
- `refuted`: the law is false. The report gives a counterexample.
- `unsupported`: the law mentions code outside the verifiable subset.

## How it works

- **A subset of TypeScript.** Verified code is pure, total functions over
  `bigint`, `boolean`, `string`, readonly arrays and tagged unions. Anything else
  in a file is skipped unless a law mentions it. Modules are loaded by relative
  path or from packages that ship TypeScript source. See [`docs/GUIDE.md`](docs/GUIDE.md).
- **Proofs by evaluation.** A goal is proved when it evaluates to `true`. The
  proof forms split cases, rewrite with facts, use induction and call a linear
  arithmetic procedure. There is no solver and no search in the kernel.
- **One pure function.** `check(files)` in [`src/check.ts`](src/check.ts) maps
  source texts to a report. It reads no file, clock, environment or cache, and is
  bounded by step counts rather than time, so the same input gives the same
  bytes. Only [`src/main.ts`](src/main.ts) does IO; a test scans the rest for effects.
- **Verified suggestions.** A `help:` line marked `verified:` is a step the
  kernel has already accepted in that exact place.
- **Claims.** Every verdict has a hash of the calculus, the statement with every
  definition it mentions, and the axioms used. Renaming or reformatting does not
  change it; changing a rule or a definition does. `--against` compares a run
  with a saved report.

## Programs with effects

Verified code performs nothing. A program is a step function that returns the
effects it asks for as values, and an effect library is an ordinary module of
request types and constructors:

```ts
export type Effect = Http | Log;
export const step = (s: State, e: Event): Step<State, Effect> => ...

// For every state and every sequence of events, each request goes to the allowed target.
export const onlyTarget = law((s: State, events: readonly Event[]): boolean => all(allowed, effectsOf(run(step, s, events))));
```

[`examples/retry`](examples/retry) proves that law and a bound on the number of
requests. [`lib/shell.ts`](lib/shell.ts) performs the effects; it and the
interpreters are not verified. Laws cover what a program requests, not what
the world does: see [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md).

## What is trusted

A `proved` verdict is as good as these parts:

- The kernel in [`src/kernel/`](src/kernel): evaluation, type checking,
  termination and the proof rules.
- The front end in [`src/syntax/`](src/syntax): proofs are about the core terms
  it produces. A test runs the examples and the prelude in both the core
  interpreter and Bun and compares results, but the match with JavaScript is
  tested, not proved.
- The law statements. Read them: a law can say less than it seems to.
- Bun and JavaScriptCore.

The explainer, the counterexample search and the renderer are not trusted: they
cannot turn a law into `proved`. The full account is in
[`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md).

Known limits: no `number`, no mutual recursion, no recursion on a bigint, no
axioms beyond models, no foreign code. A function that overflows the stack at run
time is outside what a law says. The kernel has not been audited or proved
sound; `tests/invalid` holds proofs it must keep rejecting.

## Development

    bun test          # kernel, front end, pipeline, corpus, differential and purity tests
    bun check         # type-check everything, including the example proofs
    bun run calculus-id   # after changing src/kernel, src/syntax, src/claim, src/check.ts or prelude

The plans this was built from are in [`docs/plans/`](docs/plans).
