# Plan: functions that throw

Status: built, with `try` and `catch`, which this plan first left out. Where it differs
from what follows, the code and `docs/GUIDE.md` say what is.

- `try { ... } catch { ... }` is read: the block becomes a function of its own, as a loop
  does, whose `?Thrown` the `catch` takes. What was caught is not read, nor `finally`.
- What JavaScript's own functions throw is read for `decodeURIComponent`, `encodeURIComponent`,
  `decodeURI`, `encodeURI` and `new URL`: opaque, and may throw. Running out of stack, or
  a string that would be too long, is left out, also inside a `try`.
- A function of the program that may throw cannot be opaque. A function that may throw is
  only read where it is called, not inside an arrow function.
- The pass is `src/syntax/throws.ts`. The kernel and its Lean model did not change.

## Goal

- Read functions that check their arguments and throw, as in
  `if (!isRank(a)) throw new Error(...)`, without changing what `proved` means.
- On one real project, `throw` and `try` kept 65 functions out of 886 that are not
  read; for 37 of them, `throw` (with `new Error`) was the only problem.

## What a verdict means stays the same

- A law is proved when it returns `true` for every input. A law that throws for
  some input does not return `true` for it, so it is false there.
- So a law about a function that throws holds only where the function does not
  throw, and has to say so: `!isRank(a) || between(a, b) > a`. `||` does not
  evaluate the right side when the left is true, in the model as in JavaScript.
- A proof of such a law shows, among the rest, that nothing throws.
- Turned down: taking the checks at the top of a function as a precondition that
  every law about it assumes. Then a law could be `proved` and throw for an input
  of its type. That would change what `proved` means.

## The model

- A function may throw if it contains `throw`, or calls one that may throw. This
  is worked out over all definitions, to a fixed point.
- Such a function gives `?Throws<R>`: `?Ok(value: R)` or `?Thrown`. What is thrown
  is not kept: with no `catch`, nothing can tell two throws apart.
- Every call of one becomes a `match`. `?Thrown` is passed on, and the caller may
  throw too. JavaScript leaves the rest of the evaluation then, and so does the
  model. `&&`, `||`, `??` and `c ? a : b` evaluate only the side they take, so a
  throw in the other is never reached, as in JavaScript.
- A law's statement is read with `?Thrown` as `false`.
- Loops: a `throw` inside one is a `return` of `?Thrown`, which the loop's own
  function already passes out.
- This is all in the front end. The kernel and its Lean model do not change.
  Like the rest of the front end, it is tested against Bun, not proved.

## Out of scope

- `try` / `catch` / `finally`. Catching needs a model of what can be caught,
  also what JavaScript's own functions throw (`new URL`, `JSON.parse`) and running
  out of stack, which proofs leave out. 51 of the 65 functions have a `try`. They
  can be opaque today, if the `try` keeps everything from escaping, and the
  diagnostic could say so.
- What is thrown: its class, its message.
- An opaque function is still taken never to throw. One that contains `throw`
  still cannot be opaque.

## Reports

- The counterexample search reports a law that throws as false, with
  "the statement throws for the values below".
- `nocap-ts test` already counts a throw as a failure, so `check` and `test` agree.

## Tests

- `tests/invalid`:
  - A law that throws for one input must never be proved, also when the throw sits
    in a function three calls down, in a loop, or behind `??`.
  - A `throw` in a branch that is not taken must not count, and one that is taken
    must.
- The random-program test generates `throw` in conditions, branches and loops, and
  compares with Bun, where an exception counts as a value of its own.
- Every existing file keeps its verdicts and its claims: code without `throw`
  elaborates as before.

## Milestones

1. Which functions may throw, and their result types. A call of one is still
   refused.
2. Calls as matches that pass `?Thrown` on, and laws that read it as `false`, with
   regression files.
3. Counterexamples that say "throws", the random-program test, and docs.

## Open questions

- Is this worth its cost for 37 functions? Leaving them out is the alternative:
  they cannot be opaque either, since an opaque function is taken never to throw.
  Their callers can be read only if the check moves out of them, into a function
  that returns a tagged union.
- A helper `throws(() => f(x))` for laws that say where something throws. Without
  it, that can only be said by its absence.
