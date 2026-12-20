# Plan: axioms, mutual recursion, recursion on bigint, and number

## Goal

- Widen what verified code and laws can say, without weakening what `proved` means.
- Every item ships with proofs that must pass and proofs that must stay rejected.
- Caching is deferred; see "Out of scope".

## Order

Plan 0002 (effects as values) is built first. Then, smallest and most reused first: axioms, mutual recursion, recursion on bigint, number. One commit per milestone.

## Milestones

### 1. Axioms

- `axiom((x: T): boolean => ...)` in `lib/tsproof.ts`: declared like a law, has no proof, used in proofs as a fact.
- Declaring an axiom is enough to use it. There is no allowlist: the agent that writes the code is trusted to write it, and the declaration is the marker.
- What guards against a convenient axiom is that it cannot hide: the report's summary counts laws proved from axioms separately from laws proved outright.
- `--deny-axioms` turns any use of an axiom into an error, for a run that wants none.
- A verdict's `axioms` lists every axiom its proof relies on, including through other laws. The claim hash covers each axiom's statement.
- The counterexample search runs on axioms too. A refuted axiom is reported, and no law relying on it is proved.
- `--against` reports a law that was proved without an axiom and now needs one.
- Plan 0002 already lists models in a verdict's `axioms`. This milestone extends that listing to axioms rather than building a second one.

### 2. Mutual recursion

- Definitions are grouped by who calls whom. A group is accepted when each function has one chosen parameter, and every call inside the group passes a structurally smaller variable in the callee's chosen position.
- The choice is searched; it is bounded by the functions' arities.
- The current "call each other" error becomes one that shows the call that does not shrink.
- Claim hashes name the members of a group by position, as recursive types already are.
- Laws still may not rely on each other in a circle. A mutual fact is stated as one law with `&&`.

### 3. Recursion on bigint

- A recursive call `f(e)` on an integer parameter `n` is accepted when `arith` proves, from the conditions around the call, that `0n <= e` and `e < n`.
- A function shrinks one parameter, either structurally or as an integer, not a mix.
- Proofs get the matching rule: a law may be used inside its own proof on an integer argument `e` when the facts in scope give `0n <= e` and `e < n`.
- The normalizer does not change: a call still unfolds only when its conditions are decided.
- Examples: `replicate(n, x)` has length `n` for `n >= 0n`; `sumTo(n) >= n`.

### 4. number

- The kernel's type checker starts resolving operators by type and returns the resolved term. This is the one structural change in this plan.
- Semantics are JavaScript's: concrete values are computed with the host's doubles; `===` follows IEEE, so `NaN !== NaN` and `-0 === 0`.
- The shortcut "identical terms are equal" is turned off for number-typed terms.
- In the subset: literals, `+ - * / %`, comparisons, unary minus, `NaN`, `Infinity`.
- From `Math`, only functions whose result is exactly specified: `floor`, `ceil`, `trunc`, `round`, `abs`, `sign`, `min`, `max`, and the constants. Each is checked against the ECMAScript specification before it is admitted; `sqrt` joins only if the specification fixes its result.
- Not admitted: approximated functions such as `sin`, `exp`, `log` and `pow`, whose results can differ between platforms and would break "same input, same bytes"; `Math.random`, which is an effect.
- Not yet: bitwise operators, conversions to and from bigint.
- Symbolic numbers are opaque. `arith` does not read them and no algebra is applied. The guide says this plainly.
- Arrays keep their current forms; `length` and indexing by number stay outside.
- The counterexample search tries `0`, `1`, `-1`, `0.5`, `0.1`, `0.2`, `0.3`, `-0`, `NaN`, `Infinity`. Canonical keys tell `-0` and `NaN` apart.

## Done means

- `bun test` and `bun check` pass; the calculus id is regenerated.
- `tests/valid` gains: a law proved from an axiom, listed in its verdict, `isEven`/`isOdd`, `replicate`, a number function that uses `Math.floor`, proved by cases.
- `tests/invalid` gains: any axiom under `--deny-axioms`; a false axiom; a group with one call that does not shrink; `f(n - 1n)` with no lower bound; a law used on `n + 1n` or on `n` itself; `x === x` for a number; associativity of `+` on numbers (refuted).
- The differential test against Bun covers the new examples.
- Two runs on the same input still produce identical bytes.
- The README's limits, the guide and the skill are updated.

## Out of scope

- Caching. Deferred until a real project is slow; a full check of the examples takes well under a second. When built: the cache is an explicit input and output of the pure checker, holds only `proved` results, is opt-in, is marked in the verdict, and is never used for a final check.
- Laws that prove each other, lexicographic or user-written measures.
- Algebra over floats, approximated `Math` functions, number-indexed arrays.
- Body-less declarations of foreign functions.

## Decisions

- Axioms need no permission. They are declared inline with `axiom(...)`, always listed, and can be refused for a whole run with `--deny-axioms`.
- `Math` for number: the exactly specified functions only. They are what makes number code reach the gate at all; they add reach and refutation, not symbolic proofs.
- This plan follows plan 0002.

## Outcome

All four milestones are built on `LZL0/axioms-recursion-number`, one commit each.

Where the build differs from this plan:

- Number operators are resolved by the front end, not by the kernel's type checker. The front end picks the number or the bigint operation from the types in sight; the kernel checks the choice and rejects a wrong one (`T0143`). The kernel's checker still only validates, so the structural change the plan expected was not needed.
- `eq` is "the same value" on numbers (`NaN` equals itself, `0` differs from `-0`), and `===` is the IEEE comparison as a separate operation. This keeps `eq` reflexive and safe to rewrite with, instead of switching a shortcut off by type.
- `Math.sqrt` is admitted. The specification was read through a summarizing fetch, which reported its result as exactly specified.
- Hashing of declarations that refer to each other in a circle was redone for both functions and types: the scheme from plan 0001 depended on which member was reached first.
- A field read from a one-case value counts as smaller, and a proof may name fewer parameters than its law; both came up while writing the examples.
- A proved law that has a counterexample now blames its axioms when it rests on any, rather than reporting a kernel bug.
- An unreadable axiom is reported; laws that use it fail with "unknown law" rather than a message about the axiom.
