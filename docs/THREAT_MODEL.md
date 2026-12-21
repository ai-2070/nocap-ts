# Threat model

What a `proved` verdict means, what it rests on, and what it does not cover.
Read this before relying on a verdict for anything that matters.

## What a proved law guarantees

If the trusted parts below are correct, then for every value of the law's
parameters the statement evaluates to `true`, in the semantics of the core
language the kernel checks.

It says nothing about time, memory, or what happens when a function overflows
the stack at run time. JavaScript throws then, and when a string or an array would be
too long; a proof leaves that out, also where a `try` would catch it. A verdict of `refuted` is as reliable as `proved`: the
counterexample is a concrete input on which the statement evaluates to `false`.

## What is trusted

- **The kernel** (`src/kernel/`): evaluation, type checking, termination, the
  proof rules and the arithmetic procedure. A Lean model of it
  is proved sound in [`formal/`](../formal/README.md). The TypeScript is
  compared with the model, not proved equal to it.
  Review has found soundness bugs in it before.
- **The front end** (`src/syntax/`): proofs are about the core terms it
  produces. If it misreads TypeScript, a law is proved about the wrong
  program. It reads string unions, `null` and optional fields as data, which is a
  larger step than the rest, and so is what it makes of `?.`, `||`, spread, defaults,
  conditions that are not booleans, array methods, `let`, and what may throw and
  what `try` catches: random programs over all of them are run in both. A test compares the core interpreter with Bun on the examples and
  the prelude; the match is tested, not proved.
- **That opaque functions are functions.** What `trim` or `toLowerCase` gives is not known to
  a proof, but it is taken for granted that they always return, and give the same for the
  same arguments. Those that may throw, such as `decodeURIComponent` and `new URL`, are
  taken to give the same value, or throw, for the same arguments. A function that the program declares with `opaque(...)` is trusted
  for the same without being read, and every law that reaches it lists it.
- **The statements.** A law can say less than it seems to. Read the laws.
- **The pipeline** (`src/check.ts`, `src/claim/`): which proof belongs to
  which law, and when a law that relies on others counts as proved.
- **Bun and JavaScriptCore, or Node and V8**, which run both the verifier and the
  program. The verifier reads the files that the one it runs on would load. A
  program that is run by the other, or put through a bundler, may load others.
- **The build of a package.** Node runs a package's JavaScript, and the verifier
  reads the TypeScript that the package names under the condition `nocap-ts` in
  its `exports`. Nothing checks that they agree. For the prelude, the build takes
  the types off and changes nothing else.

Not trusted: the explainer, the search behind `auto`, the counterexample search
and the renderer. None of them can turn a law into `proved`: what `auto` finds is
a proof like any other, and the kernel checks all of it. The author of a proof is not trusted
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

## Tests

`nocap-ts test` runs the project's code, which `check` never does. Its report says
`tested` for a law that returned `true` on the values tried, which is evidence and not
a proof. Its `tool` is `nocap-ts test`, so `--against` does not take it for a report of
`check`, and nothing in `check` reads it. It is not trusted: `src/tested.ts` can make
neither verdict. It is only as deterministic as the code that it runs; a run that does
not return within 5 s is stopped by the clock. `every input there is` says that each value
the parameters' types have was tried once. It is still a test: it rests on the code giving
the same answer every time, on the engine, and on the types saying all a value can be.

## Reports and saved reports

- The same input gives the same report, byte for byte. The checker reads no
  file, clock or environment.
- Reading, types and proofs are checked in full on every run. The one thing that
  is remembered between checks is that the search for a counterexample to a
  statement found none. `--watch` and `--fix` do this in memory, `--cache` in a file
  that anything on the machine may write, so CI should run without it. The key covers the
  calculus, the code of the search, the statement with everything it mentions, and
  the literals to try. Wrong keys cannot make a law `proved`: they can show a false
  law as `open` instead of `refuted`, and hide the warning that the kernel accepted
  a false law. Axioms, and laws that rest on them, are always searched.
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
- Hostile code outside the subset, hostile dependencies, or a compromised Bun or Node.
  Assigning to a function or to `Math` is noticed only within the same module.
- Laws that were weakened. Compare reports with `--against`, and review
  changes to the laws file.

## Axioms and numbers

- **An axiom is trusted by whoever accepts the report.** Nothing checks it
  beyond a search for a counterexample, on small values and the literals in the
  code, which finds only some false axioms. A false axiom makes every law provable. Every law that rests
  on an axiom lists it; `--deny-axioms` refuses them all. `--allow-opaque` lets named
  opaque functions through it, never an axiom.
- **Numbers are computed by the host.** The kernel evaluates number arithmetic
  and the admitted `Math` functions by calling JavaScript's own, on the
  assumption that the language fixes their results exactly. That was checked
  against the ECMAScript specification through a summarizing reader, not word
  for word. A proof that rests on such a computation is as good as that
  assumption and as the engine's conformance.
- **Sums of whole numbers are taken to be exact up to 2^53.** `arith` relies on it. In the
  Lean model that is a theorem about the model's own `+`, `-` and comparisons; that they are
  JavaScript's is compared on many values, not proved.
- **Which operation an operator stands for is chosen by the front end** from
  the types in sight, and checked by the kernel. A wrong choice is a type
  error, not a wrong proof.

## Known limits

- About a `number`, only sums, differences and comparisons of safe integers are provable beyond
  case analysis.
- A type means exactly the fields it declares. TypeScript also accepts a value
  with more fields, if it is not written as a literal in place. A law says
  nothing about such a value: `eq`, for one, compares all the fields there are.
  Verified code cannot pass one on as the smaller type itself.
- To the kernel an opaque function is a parameter of every law that reaches it, so a
  proof about one is a proof for all functions of that type. The kernel has no rule for it.
- A law over a function parameter holds for functions that always give the same
  answer to the same argument, as verified ones do. It says nothing about a
  function that reads the clock or counts its calls.
- A set or a map is a list of what it holds, in the order it was added. A law about
  one is proved for every such list, also one that holds an element twice, which no
  set does. That is more than there are, so it is sound; a counterexample is only
  given for one JavaScript could have. `eq` in `nocap-ts` compares sets and maps by
  what they hold, in that order, as the model does.
- Recursion must shrink one parameter on every call; laws may not prove each
  other in a circle; there is no foreign code.
- Events a handler emits after it has finished are not delivered by the shell.
- The counterexample search tries small values, and the literals in the law and its
  code. Not finding one means nothing.
