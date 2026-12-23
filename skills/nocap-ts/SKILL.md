---
name: nocap-ts
description: Prove laws about pure TypeScript functions with nocap-ts, and keep them proved. Use when the user says "nocap" or "no cap", or asks to add a proof, such as "add proof, nocap". Also use when a project has a laws.ts and proofs.ts, when asked to prove, verify or state a law about TypeScript code, or when `nocap-ts check` reports a law as open, invalid-proof, refuted or unsupported.
---

# nocap-ts

nocap-ts checks proofs that a boolean TypeScript function (a law) returns `true`
for every input. Proofs are data in a `.ts` file; the verifier never runs them.

## Setup

If the project does not have nocap-ts yet, add it, with what the project runs on:

    bun add -d nocap-ts          # Bun 1.5 or later; run it as `bunx nocap-ts`
    npm install -D nocap-ts      # Node 24 or later; run it as `npx nocap-ts`

The commands below are written as `nocap-ts`. On Node, import files by their whole
name, `"./code.ts"`, and set `"allowImportingTsExtensions": true` in `tsconfig.json`.
Law and proof files import from `"nocap-ts"`.

## Guide

Read the full language first. It is short and it is the only reference:

    nocap-ts guide

## Asked to add a proof

When the request is as short as "add proof, nocap":

1. Find the code it is about, usually what just changed. Ask if that is unclear.
   `nocap-ts doctor src --text` lists which functions laws can be about already,
   and everything that keeps the others out.
2. If no law covers the code, add one to `laws.ts` that says what the code is
   for, not how it works.
3. Prove it with the loop below. Tests passing is not a proof.
4. In your reply, quote each law you added and say what it does not cover. The
   human has to agree that it is what they meant.

## Rules

- Never edit `laws.ts` to make a check pass. Laws are the human's statement of
  what must hold. If a law is `refuted`, the code is wrong or the law is; say
  which, with the counterexample, and fix the code or ask.
- A law is done only when its status is `proved` and the run exits 0. `open`,
  `invalid-proof`, `unsupported` and `refuted` are all failures.
- Put helper lemmas in the proofs file as their own `law` + `prove` pairs.
- Do not rewrite code to fit the verifier before trying it: interfaces, `kind`
  fields, `?.`, defaults, spread, array methods, `ReadonlySet`/`ReadonlyMap` of
  strings or numbers, `for ... of` loops, `for (let i = 0; i < xs.length; i++)`, `let`, `throw new Error(...)`, and `try { ... } catch { ... }`
  around `new URL` or `decodeURIComponent` are read as they are.
- Where a function that a law reaches cannot be read and its result does not matter to
  the law, `export const assumed = opaque(thatFunction);` next to the laws keeps it out of the
  way. Say that you did: the law then rests on it being pure and never throwing.
- A law that throws for some input is false there. Where a function may throw, the
  law says where it does not: `decoded(s) === null || ...`.
- Do not use `any`, mutation or globals in code that laws mention;
  the diagnostic for each says what to write instead.
- Do not add an `axiom(...)` to get a law through. An axiom is a statement
  nobody checked; every law that rests on it says so in the report. Use one
  only when asked to, and say that you did.
- For a count of type `number`, put `Number.isSafeInteger(n)` in the premise: then `arith`
  and `auto` read `+`, `-` and comparisons, as long as a limit in the facts keeps sums
  below 2^53. For any other `number`, prove by `cases` on the comparisons. No algebra
  applies, and `NaN`, `-0` and `Infinity` are values every law must survive.
  Use `eq(a, b)`, not `===`, when a law means "equal".

## Loop

1. Run `nocap-ts check --fix --text`. It finds the law and proof files by their
   names, writes the proofs that need no idea of yours, and reports the rest. The
   proofs file has to exist and import `prove` and the laws.
   With `--cache` the next runs are faster and say the same. Leave it out in CI.
2. For a law with no proof, start with the line the `L0101` diagnostic gives:
   `export const nameProof = prove(laws.name, (x) => hole());`
3. Read each diagnostic: `goal` is what remains to show, `in scope` lists the
   variables, `fact` lists what is known.
4. If a `help:` line starts with `verified:`, apply it exactly as written. The
   kernel has already accepted that step in that place.
5. Otherwise make one step and leave `hole()` for the rest:
   - only cases are left, however many: `auto`. If it fails, `P0801` shows the case
     that needs an idea;
   - evaluation is stuck on a variable or a condition: `cases` on it;
   - the goal needs an induction hypothesis: `rewrite(laws.thisLaw(smaller), ...)`;
     for a bigint, split on its guard (`cases(n <= 0n, ...)`) first;
   - the goal is linear arithmetic over the facts: `arith`;
   - a comparison is hidden inside a call: `have(a <= b, arith, (h) => ...)`;
   - a case is impossible: `absurd`.
6. Repeat from 1 until every law is `proved`.

If the code that is really used wraps the proved function, or repeats it, add a test
with `assertSame` from `nocap-ts/compare`. Say that this part is tested, not proved.

A law about code that `check` reports `unsupported` can still be run: `nocap-ts test`
calls every law on many values and reports `tested`, `failed` with values, or `untested`.
Write such a law anyway, run it, and say that it is tested, not proved. Do not
rewrite code only to make a test pass.

## Programs with effects

Verified code never performs an effect. Write the program as
`step(state, event)` returning `{ state, effects }`, with effects as tagged
values from effect libraries (`httpGet(url)`), and let the shell perform them.

- State laws over whole runs: `run(step, s, events)` for every `s` and `events`.
- Prove them by induction on `events`, with one lemma about a single `step` and
  one about `append`. `examples/retry` shows the pattern.
- Do not put `fetch`, `console` or any other effect inside code that laws
  mention; return a request value instead.
- A law that mentions a `model(...)` is only as true as the model. Prefer laws
  that quantify over every answer.

## When the code changes

Rerun the check after every edit to code that laws mention. A proof written for
the old code usually becomes `invalid-proof`; repair it with the same loop. To
detect a law that silently stopped being proved, save a report and compare:

    nocap-ts check --json > report.json
    nocap-ts check --against report.json

## Checking in CI

A proof only protects code that is checked again when it changes. Once a project
has proved laws, offer to run the check in its CI. Do not add it unasked: "add
proof, nocap" is not a request to change the CI.

If the project has a workflow that runs on pull requests, add the last step to
it. Otherwise, for GitHub Actions, take the one for what the project runs on.

Node:

```yaml
# .github/workflows/nocap.yml
name: nocap
on:
  push:
    branches: [main]
  pull_request:
permissions:
  contents: read
jobs:
  proofs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-node@v7
        with:
          node-version: 24
      - run: npm ci
      - run: npx nocap-ts check --text
```

Bun:

```yaml
# .github/workflows/nocap.yml
name: nocap
on:
  push:
    branches: [main]
  pull_request:
permissions:
  contents: read
jobs:
  proofs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: oven-sh/setup-bun@v2
        with:
          bun-version: 1.5.0
      - run: bun install --frozen-lockfile
      - run: bunx nocap-ts check --text
```

- Use the project's own default branch, install command and runtime version.
  nocap-ts has to be in its dev dependencies and its lockfile, so that every run
  uses one version.
- `check` finds `laws.ts`, `proofs.ts`, `*.laws.ts` and `*.proofs.ts`. Do not keep
  laws in files with other names: unless something imports them they are not
  checked, and the run passes without them.
- The step fails by itself when a law is not proved. Do not hide that with
  `|| true` or `continue-on-error`.
- CI cannot tell that a law was deleted or weakened. Tell the human to review
  every change to the laws, for example with a `CODEOWNERS` entry for `laws.ts`
  and `*.laws.ts`.
- Leave `--against` out of it. It also fails when a law is still proved but the
  code it is about has changed, which most pull requests do.
