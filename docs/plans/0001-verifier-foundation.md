# Plan: pure, stateless TypeScript verifier for agents (Bun 1.5+)

## Goal

- A CLI that checks `proofs.ts` against `laws.ts` over a pure TypeScript subset.
- One verdict per law: proved, refuted, open, unsupported, or invalid-proof.
- Exit 0 only when every law is proved; every axiom used is listed.

## Constraints

- Bun >= 1.5.0 only: `main.ts` refuses older versions, no Node fallbacks.
- Only `src/main.ts` does IO; every other module exports pure functions.
- No network, clock, env, config files, or cache; proof code is parsed, never run.
- Fuel (step counts) instead of timeouts, so the same input gives the same bytes out.
- Built for agents: JSON by default, Rust-style text as a rendering, stable error codes.
- Zero runtime dependencies; own parser for the subset (Bun exposes no AST API).

## Claim identity

- Every verdict carries a claim hash: sha256 over a domain tag, the calculus id, the statement hash, and the axioms used.
- Calculus id: content hash of `src/kernel/`, `src/syntax/` and `prelude/`, not a hand-bumped number, so a forgotten bump cannot happen.
- A hand-bumped `calculus` number exists only as a readable label in messages.
- Statement hash: the law's elaborated core term plus, Merkle-style, every definition it mentions. Formatting changes do not move it; meaning changes do.
- The proof is not in the claim; it gets its own hash in the receipt, next to the Bun version.
- Fuel is a kernel constant, so it is covered by the calculus id.
- The id lives in a generated `src/calculus-id.ts` outside the hashed folders; a test recomputes it and fails on mismatch.
- The kernel never accepts a receipt as proof. Receipts are for harnesses, CI and any future memo cache, which must compare the calculus id first.

## Layout

- `src/kernel/`: core terms, fueled normalizer, proof checker. Imports nothing outside itself.
- `src/syntax/`: subset parser, subset gate, type checker, elaborator to core.
- `src/diag/`: `Diagnostic` type, explainer (untrusted), renderer.
- `src/main.ts`: the CLI shell.
- `prelude/`: list and integer helpers written in the subset.
- `tests/`: valid proofs, invalid proofs, golden diagnostics.

## Milestones

1. Kernel and diagnostics together: core terms for `bigint`, `boolean`, `string`, tagged unions, readonly arrays and functions; rules `refl`, `cases`, `induction`, `rewrite`, `hole`; `Diagnostic` value and renderer; canonical byte serialization of core terms; tests on hand-built terms, including wrong proofs.
2. Frontend: parser, gate with `S` error codes, own type checker, structural termination check, elaborator.
3. Surface and CLI: `law` and `prove` in TypeScript, `check` and `guide` commands, JSON schema, claim hash and receipt in each verdict, `K` error code for a receipt issued under another calculus id.
4. Explainer: smallest differing subterms, and `help` lines printed only after the tool has checked the suggestion works.
5. Refutation and fuzzing: run laws on generated inputs under `bun test`; compare the core interpreter against Bun on the same functions.
6. Integer arithmetic: a linear `bigint` decision procedure checked in the kernel.
7. Self-check and ship: purity gate over the tool's own source, `bun compile` binary, an agent skill file.

## Done means

- `bun test` passes and `bun check` (never `-i`) is clean.
- Two runs on the same input produce byte-identical output.
- Editing any kernel rule changes every claim hash; reformatting a law changes none.
- Every proof in `tests/invalid` is still rejected after any kernel change.
- Demo: `addZero` and a sort law are proved; a broken proof prints the `P0201`-style message with a working fix.

## Out of scope for now

- `number` and floats, effects or IO in verified code, classes, mutation, `async`.
- A second independent kernel, incremental checking, any cache.

## Outcome

All seven milestones are built on `LZL0/init`; the tool is named `tsproof`.

Where the build differs from this plan:

- The type checker is in `src/kernel/`, not `src/syntax/`: there is one checker, and it is the trusted one.
- The calculus id also covers `src/claim/` and `src/check.ts`, since they decide what a claim is and when a law counts as proved.
- `@types/bun` is a dev dependency, needed for `bun check`. There are still no runtime dependencies.
- Counterexample search runs inside the pure checker on small enumerated values, not under `bun test`; the differential test against Bun is a test of the tool.
- `tests/valid` and `tests/invalid` are the regression corpus.
- No axioms exist yet, so the axiom list in every verdict is empty.
