# Plan: positions in arrays

Status: built. Where it differs from what follows, the code and `docs/GUIDE.md` say what is.

## Goal

- Read code that counts through an array, which today has to be rewritten first:
  - `for (let i = 0; i < xs.length; i++)`, with `xs[i]` in it.
  - The index that `map`, `flatMap`, `filter`, `some`, `every` and `find` pass on:
    `xs.map((x, i) => ...)`.
  - `findIndex`, `indexOf`, and `slice` with fixed bounds.
- In the source of nocap-ts itself, `doctor` names `for` loops 36 times and `++` 37 times.
  For 3 functions a `for` loop is the only problem, so other gaps will still keep many
  out. Count again on a project that uses nocap-ts before building milestone 3.

## What a verdict means stays the same

- Nothing is added to the kernel or its Lean model. Each form becomes an ordinary
  recursive function on the rest of the array, as `for ... of` and `xs[i]` are now.
- So recursion ends for the reason it does today: the array gets shorter. The counter
  plays no part in that, and nothing has to be known about it as a number.

## Methods

They are definitions in `src/syntax/arrays.ts`, in the subset:

- `mapAt(xs, f, i)`, and the same for the others, gives `f(xs[0], i)` and goes on with
  `xs.slice(1)` and `i + 1`. It is used only for a function with two parameters. One with a
  single parameter keeps the definition it has, so that laws proved today keep their
  statements and their proofs.
- A function given by name whose second parameter is a `number` gets the index too, as
  in JavaScript. One whose second parameter can be left out stays out, as before: it
  would get the index and not its default, which is seldom meant. So does one with
  three, which would get the array.
- `reduce` with an index stays out at first.
- `findIndex(xs, f)` is `-1` for an empty array, `0` when `f(xs[0])`, and else one more
  than in the rest, unless that is `-1`.
- `indexOf(xs, x)` is the same with `===`: strings, bigints, booleans, and numbers by the
  IEEE comparison, so `[NaN].indexOf(NaN)` is `-1`. Not objects, which it compares by
  identity.
- `xs.slice()`, `xs.slice(a)` and `xs.slice(a, b)` where `a` and `b` are whole numbers
  written out, not negative. `xs.slice(1)` stays as it is, since recursion rests on it.

## Counted loops

- Read is one shape: `for (let i = 0; i < xs.length; i++)`, also with `i += 1` or `++i`.
- `xs` is a parameter, a `const`, or a field of one. The body does not change `i` or `xs`.
  An array that the function fills in cannot be the one it counts through.
- The loop becomes a function of the rest of `xs`, of `i`, and of every local name, as
  `loop` in `src/syntax/elaborate.ts` makes for `for ... of`. `break`, `continue` and
  `return` work as they do there. `continue` still adds one to `i`.
- `xs[i]` in the body is the first element of that rest, and is known to be there. So
  `xs[i]!` is read too. `xs[i + 1]` and `ys[i]` stay a `T | undefined`.
- An arrow function in the body may use `i`: each round of a `let` loop has its own.

## Out of scope

- `i < n` for a number `n`: with `Infinity` the loop never ends.
- `i <= xs.length`, other starts and steps, and counting down.
- `while`, `do`, and `++` anywhere else.
- `slice` with negative or computed bounds: JavaScript cuts off fractions and counts
  negative ones from the end.
- `sort`, `splice`, `entries()`.

## Limits to write down in the guide

- `arith` reads `i` only where a fact says `Number.isSafeInteger(i)`. Nothing gives one
  for the index of a loop or of `mapAt`, so a law such as `xs.indexOf(x) < xs.length` can
  be stated and tested, and may not be provable. Laws on what the elements are do not
  need it.
- A law by induction usually has to be stated for any start of `i`, and the functions
  made here have no name in the source to state it with.

## Tests

- `tests/invalid`, each a law that must never be proved:
  - `indexOf` finds `NaN`; `findIndex` gives `0` when nothing is found.
  - The index starts at 1; `filter` passes the position in the result and not in `xs`.
  - `slice(0, 2)` has two elements, for any array.
  - `xs[i + 1]` is there in a loop.
  - `continue` leaves `i` as it was.
  - A loop that pushes to the array it counts through, or changes `i`.
- `tests/valid`: each form, with a law on it that is proved.
- `tests/refute/ordinary.test.ts` makes all of them, and compares with Bun, with `NaN`,
  `-0` and empty arrays among the values.
- Every existing file keeps its verdicts.

## Milestones

1. `findIndex`, `indexOf` and `slice` with fixed bounds.
2. The index in functions given to array methods.
3. Counted loops.

Each comes with its regression files, its place in the random programs, the guide, the
messages that say today to write it otherwise, and a new calculus id.

## Open questions

- Should `arith` learn that the index of an array is a safe integer? No array in
  JavaScript is longer than 2^32 - 1, but the arrays of the model have no limit, so this
  would change the kernel and the Lean proof. Left for a plan of its own.
