# Working on nocap-ts

nocap-ts checks proofs that a boolean TypeScript function (a law) returns `true`
for every input. This file is for agents changing nocap-ts itself. To write laws
and proofs with it, read [`skills/nocap-ts/SKILL.md`](skills/nocap-ts/SKILL.md)
and [`docs/GUIDE.md`](docs/GUIDE.md).

The one thing that must never happen is a false law reported as `proved`.
Rejecting a true law is an inconvenience. When in doubt, reject.

## Commands

Needs Bun 1.5 or later, also to work on what runs on Node. There are no runtime dependencies; do not add any.

    bun install --frozen-lockfile
    bun test                   # all tests; one file: bun test tests/kernel/arith.test.ts
    bun check                  # type-check
    bun lint                   # errors fail CI, warnings do not
    bun run calculus-id        # see below
    NOCAP_NODE=node bun test tests/node    # the npm package on Node 24 or later
    bun src/main.ts check examples/nat/laws.ts examples/nat/proofs.ts --text

The Lean proof needs [elan](https://github.com/leanprover/elan):

    cd formal && lake build && lake build conform && bun conformance.ts

## Map

| Path | What it is | Trusted |
| --- | --- | --- |
| `src/kernel/` | Evaluation, types, termination, proof rules, arithmetic | yes |
| `src/syntax/` | TypeScript source to core terms, with opaque functions as parameters (`lift.ts`) | yes |
| `src/check.ts`, `src/claim/` | The whole run, claim hashes, receipts | yes |
| `src/diag/`, `src/refute/` | Explanations and counterexamples | no |
| `src/auto.ts` | The search behind `auto`; the kernel checks what it finds | no |
| `src/searched.ts` | What is remembered between runs: searches that found nothing | no |
| `src/tested.ts` | `test`: laws run as code on many values; never a verdict of `check` | no |
| `src/fix.ts` | Applies suggested steps for `--fix`; the result is checked again | no |
| `src/doctor.ts` | What is in the subset, and what keeps the rest out | no |
| `src/main.ts` | The command line, on Bun and on Node | |
| `src/node-resolve.ts` | Which file Node loads for an import | yes |
| `build/` | What the npm package runs on Node; `bun run build:js` makes it | |
| `lib/`, `prelude/`, `effects/` | What users import | |
| `formal/` | Lean model of the kernel and its soundness proof | |
| `tests/valid/` | Files in which every law must be proved | |
| `tests/invalid/` | Files in which the law `target` must never be proved | |

Code that is not trusted must not be able to turn a law into `proved`.
[`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) says what a verdict rests on.

## Rules

- **`src/`, `lib/`, `prelude/` and `effects/` are pure.** Only `src/main.ts`,
  `lib/shell.ts` and `*.run.ts` may touch files, time, randomness, the process
  or the network. `tests/purity.test.ts` enforces it.
- **Never edit a test, a law or a file in `tests/invalid` to make a change
  pass.** If one fails, the change is wrong until shown otherwise.
- **Every soundness bug gets a regression test**: an attack in
  `tests/check/soundness.test.ts` or a file in `tests/invalid`.
- **Mean what JavaScript means.** If a construct cannot be read exactly as
  JavaScript runs it, reject it in `src/syntax` with a diagnostic that says what
  to write instead.
- **The same report everywhere.** Bun and Node must print the same bytes. What
  bounds the work is counted, never left to the stack, the clock or memory.
- **A new way to write something needs a place in `tests/refute/ordinary.test.ts`**,
  which runs random programs in the verifier and in Bun. Look at more of them with
  `ORDINARY_SEEDS=1,2,3 bun test tests/refute/ordinary.test.ts`.
- **Diagnostics have stable codes** (`S0125`, `T0140`, `P0301`). Search `src` for
  a code before using it for something new.
- **Do not edit `src/calculus-id.ts` by hand.**

## After a change to what counts as a proof

This is any change to `src/kernel`, `src/syntax`, `src/claim`, `src/check.ts`,
`prelude` or `lib/nocap-ts.ts`.

1. Run `bun run calculus-id` and commit the result. A test fails otherwise. Do
   this after a change to `src/refute` too.
   Reports that users saved under the old id stop matching; that is intended.
2. If behaviour in `src/kernel`, or how `src/check.ts` settles laws, changed,
   change the model in `formal/TsProof` to match and repair the proof.
   [`formal/README.md`](formal/README.md) says which file models which.
3. Run the comparison. Zero differences are expected. If it finds one, work out
   which side is wrong; do not exempt the case.
4. If you added a rule, check that the comparison reaches it: break the rule on
   purpose in a scratch copy and see that a difference is reported. If not, add
   inputs to `formal/conformance.ts`.
5. If what users can write changed, update `docs/GUIDE.md`, and the skill if it
   mentions it.

In the Lean files, no `sorry`, no `native_decide` and no new axioms.
`formal/TsProof/Axioms.lean` fails the build if the theorems come to rest on
them. Do not weaken a theorem's statement to get it through; if it has to
change, say so.

## Claims

Say "proved" only for what the Lean theorem covers: the model of the kernel. That
the TypeScript agrees with the model, that the front end reads source correctly
and that evaluation matches JavaScript are tested, not proved.

## Style

- Plain functions and readonly data. No classes except where an error must be
  thrown, no `any`, `.ts` in import paths.
- Comments say why, or what a reader could not see. Short sentences, no jargon
  where a plain word will do. The same goes for diagnostics and docs.
- Commit subjects are short and imperative ("Fix the lint errors that fail CI").
  Work on a branch and open a pull request.

## CI

Pull requests run the type check, lint, all tests, the npm package on Node 24, 25
and 26, the Lean proof, and the comparison on one fixed seed and one that changes.
A nightly job compares on 100 seeds. A failing comparison prints the command that
repeats it. A release needs all of these but lint to pass; how to make one, step by step, is in
[`docs/RELEASE_STEPS.md`](docs/RELEASE_STEPS.md).
