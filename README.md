![nocap-ts: verify the logic, not the slop.](docs/banner.jpg)

# nocap-ts

```
>be me
>ask AI to write code
>AI: "it works, trust me bro"
>it does not work
>mfw
>get nocap-ts
>say what must always be true
>AI has to prove it
>no proof, no pass
>tfw code actually does what I said
>many such cases
```

## Install

Give your agent the skill ([how `skills` works](https://github.com/vercel-labs/skills)):

    npx skills add ai-2070/nocap-ts

Then just tell it:

```
add proof, nocap
```

That's it. The skill tells your agent how to set up and run nocap-ts. You need
[Bun](https://bun.sh) 1.5 or later.

## What it does

You say what must **always** be true. Your agent writes a mathematical proof of
it, and nocap-ts checks that proof. A test tries a few inputs; a proof covers
every one.

```ts
// max.ts
import { arith, cases, law, prove } from "nocap-ts";

export const max = (a: bigint, b: bigint): bigint => (a > b ? a : b);

// the law: must be true for EVERY a and b (you write this)
export const maxIsBigger = law((a: bigint, b: bigint): boolean => max(a, b) >= a);

// the proof: check both sides of the `if` (your agent writes this)
export const proof = prove(maxIsBigger, (a, b) => cases(a > b, { true: () => arith, false: () => arith }));
```

```
$ bunx nocap-ts check max.ts --text
proved  maxIsBigger  max.ts  claim <hash>

ok: 1 proved (calculus 1, <hash>)
```

Now change `>=` to `>` in the law. That's false, and you get told why:
`a = 0, b = 0`.

Bigger examples, with laws and proofs in separate files, are in
[`examples/`](examples).

There are no runtime dependencies.

## Use

### Without the skill

With Bun 1.5 or later, from npm:

    bun add -d nocap-ts
    bunx nocap-ts check laws.ts proofs.ts --text

Or download a standalone binary, which needs no Bun, from
[GitHub Releases](https://github.com/ai-2070/nocap-ts/releases) for Linux, macOS
or Windows, on x64 or ARM64. `SHA256SUMS` lists the checksums. The macOS binaries
are not notarized; if macOS blocks one you downloaded in a browser, run
`xattr -d com.apple.quarantine nocap-ts`.

Law and proof files import from `"nocap-ts"`. The verifier understands that import
by itself; add the package too if you want your editor to type-check them.

The list functions in the [prelude](prelude/list.ts) are ordinary code to be
verified. Import them from the package:

```ts
import { append, length } from "nocap-ts/prelude/list.ts";
```

The binaries do not include the prelude, so add the package to use it.

### From a source checkout

    bun install                      # type definitions only
    bun src/main.ts check <laws.ts> <proofs.ts> [--text] [--deny-axioms] [--against report.json]
    bun src/main.ts guide            # the whole language, sized for a model's context
    bun run build                    # dist/nocap-ts, a single executable

Exit status is 0 only when every law is proved. The default output is JSON;
`--text` prints the same report with Rust-style diagnostics. Give agents
[`skills/nocap-ts/SKILL.md`](skills/nocap-ts/SKILL.md) and `nocap-ts guide`.

Each law gets one verdict:

- `proved`: the kernel accepted the proof, and every law it relies on is proved.
- `open`: no proof yet, or the proof has a `hole()`.
- `invalid-proof`: a step does not check. The diagnostic shows the goal there.
- `refuted`: the law is false. The report gives a counterexample.
- `unsupported`: the law mentions code outside the verifiable subset.

## How it works

- **A subset of TypeScript.** Verified code is pure, total functions over
  `bigint`, `number`, `boolean`, `string`, readonly arrays and tagged unions. Anything else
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
- **Axioms are visible.** `axiom(...)` states something without proof. Every
  law that rests on one lists it, the search for counterexamples runs on it,
  and `--deny-axioms` refuses them all.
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
  termination and the proof rules. A Lean model of most of it is proved sound in
  [`formal/`](formal/README.md), and the TypeScript is compared with that model.
  The model does not have `number`, unions made of unions, mutual recursion, or
  recursion and induction on bigint: nothing is proved about those.
- The front end in [`src/syntax/`](src/syntax): proofs are about the core terms
  it produces. A test runs the examples and the prelude in both the core
  interpreter and Bun and compares results, but the match with JavaScript is
  tested, not proved.
- The law statements. Read them: a law can say less than it seems to.
- Bun and JavaScriptCore.

The explainer, the counterexample search and the renderer are not trusted: they
cannot turn a law into `proved`. The full account is in
[`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md).

Known limits: nothing symbolic is provable about `number` beyond case analysis,
recursion must shrink one parameter on every call, laws may not prove each
other in a circle, and there is no foreign code and no cache. A function that overflows the stack at run
time is outside what a law says. Only part of the kernel is proved sound (see
above); `tests/invalid` and `tests/check/soundness.test.ts` hold proofs it must
keep rejecting.

## Development

    bun test          # kernel, front end, pipeline, corpus, differential and purity tests
    bun check         # type-check everything, including the example proofs
    bun lint          # CI fails on errors, not warnings
    bun run calculus-id   # after changing src/kernel, src/syntax, src/claim, src/check.ts or prelude

After changing the kernel, change the model in `formal/TsProof` to match, then:

    cd formal && lake build && lake build conform && bun conformance.ts

To release, set the version in `package.json`, then push the tag `v<version>`.
[`release.yml`](.github/workflows/release.yml) builds the binaries, publishes the
GitHub Release and publishes the package to npm with the `NPM_TOKEN` secret.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.
