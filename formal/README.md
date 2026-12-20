# The kernel, proved sound

A model of the kernel in Lean 4, and a proof that the model never accepts a
false law. The kernel has gained rules that the model does not have yet; they
are listed below, and nothing here speaks for them.

```lean
theorem soundness (p : Prog) (laws : List Law) ... {l : Law}
    (hl : l ∈ laws) (h : l.name ∈ verify p laws ord es) : LawTrue p l
```

`verify` is the model of the whole check: it admits the program, checks every
proof and settles which laws are proved. `LawTrue p l` says that the statement
of `l` evaluates to `true` for all values of its parameter types. There is no
`sorry`, and only Lean's standard axioms are used (`propext`,
`Classical.choice`, `Quot.sound`).

## What to read

To know what the theorem claims, read the definitions it is stated with:

- `Ev` in `TsProof/Eval.lean`: what a program computes.
- `Mem`, through `mem_fn` and `mem_data`, in `TsProof/Mem.lean`: the values of a type.
- `LawTrue` in `TsProof/CheckOk.lean`, and `verify` in `TsProof/Check.lean`.

| Kernel | Model | Main result |
| --- | --- | --- |
| `term.ts` | `Syntax`, `Norm`, `Rename` | `tr_of_key`, `replaceAll_le`, `subst_tr`: equal keys mean the same; replacement and substitution do not capture |
| `norm.ts` | `Norm` | `norm_ok`: a normal form has every value the term has |
| `arith.ts` | `Arith` | `decideArith_ok`: a yes from `arith` is right, in any elimination order |
| `types.ts` | `Types` | `tc_ok`: a well-typed term evaluates to a value of its type |
| `terminate.ts` | `Types` | `defs_ok`: every admitted definition is total |
| `proof.ts`, `check.ts` | `Check` | `checkProof_ok`, `checkLawProof_ok`, `soundness` |

`Eval`, `Refine` and `Order` define evaluation and the refinement relation that
"has every value" stands for.

## What the model does not have

- `number` and its operations.
- Unions made of other unions, and the subtyping that comes with them.
- Mutual recursion.
- Recursion and induction on a bigint, which `arith` shows to be smaller.
- Recursion on a field read out of a one-case type.
- Axioms. The theorem is about laws whose proofs rely only on proved laws; a law
  that assumes an axiom or a model is as true as what it assumes.

The model rejects what needs any of these. `conformance.ts` skips programs with
the first two, and counts as "beyond the model" what only the kernel accepts
where one of the others can be the reason. Any other difference is a failure.

## What is not proved

- **That the TypeScript is the model.** It was transcribed by hand.
  `conformance.ts` runs both on the examples, the corpus, known attacks and
  random changes to them, and compares verdicts, normal forms and step counts.
- **The front end.** The theorem is about core terms. `src/syntax` decides which
  core term a source file means.
- **That `Ev` is JavaScript.** The differential tests compare the two. Running
  out of stack or memory is not modelled.
- Claims, receipts and hashes, and everything that only explains or searches.

## Where the model differs on purpose

- Terms are compared as nameless terms, not as their printed keys. That two
  terms print alike only when they are alike is assumed.
- Errors carry no message. Where the TypeScript would go on with `undefined`,
  the model rejects.
- Scope is checked before types, and mutual recursion is found by ordering the
  definitions instead of searching for a cycle.
- A hole counts as a rejected proof: the model only decides what is proved.

## Running it

Needs [elan](https://github.com/leanprover/elan), which fetches the version of
Lean in `lean-toolchain`. There are no other dependencies.

    lake build                              # checks every proof
    lake build conform                      # compiles the model
    bun conformance.ts [cases] [seed]       # compares it with the kernel
