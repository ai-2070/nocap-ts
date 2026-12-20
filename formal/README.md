# The kernel, proved sound

A model of the kernel in Lean 4, and a proof that the model never accepts a
false law.

```lean
theorem soundness (p : Prog) (laws axioms : List Law) ... {l : Law} (hl : l ∈ laws) {as : List String}
    (h : (l.name, as) ∈ verify p laws axioms ord es)
    (hax : ∀ a ∈ axioms, a.name ∈ as → LawTrue p a) : LawTrue p l
```

`verify` is the model of the whole check: it takes an admitted program, checks
every proof, and returns the laws that are proved, each with the axioms its
proof rests on. `LawTrue p l` says that the statement of `l` evaluates to
`true` for all values of its parameter types. So a proved law is true if the
axioms listed for it are, and `soundness_pure` says that one that lists none is
true. There is no `sorry`, and only Lean's standard axioms are used (`propext`,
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
| `terminate.ts` | `Terminate`, `Known` | `group_ok`, `defs_ok`: every admitted definition is total, alone or in a group that calls each other |
| `proof.ts`, `check.ts` | `Check` | `checkProof_ok`, `checkLawProof_ok`, `soundness` |

`Eval`, `Refine` and `Order` define evaluation and the refinement relation that
"has every value" stands for.

## What is not proved

- **Axioms, and that a model describes the world.** A law is only as good as the
  axioms listed for it, and a law about a `model` is about that function.
- **That the TypeScript is the model.** It was transcribed by hand.
  `conformance.ts` runs both on the examples, the corpus, known attacks and
  random changes to them, and compares verdicts, normal forms and step counts.
- **The front end.** The theorem is about core terms. `src/syntax` decides which
  core term a source file means.
- **That `Ev` is JavaScript.** The differential tests compare the two. Running
  out of stack or memory is not modelled. Arithmetic on numbers is Lean's
  (`Num.lean`), and for most of it the theorem needs only that evaluation and the
  normalizer use the same one. Sums, differences and comparisons of whole numbers up to
  2^53 are computed on integers there, and proved exact, which `arith` rests on. That all of
  it is what JavaScript computes is compared by `conformance.ts`, not proved.
- Claims, receipts and hashes, and everything that only explains or searches.

## Where the model differs on purpose

- Terms are compared as nameless terms, not as their printed keys. That two
  terms print alike only when they are alike is assumed.
- Errors carry no message. Where the TypeScript would go on with `undefined`,
  the model rejects.
- Scope is checked before types.
- The parameter that each function of a group shrinks is found by trying all
  choices, without the TypeScript's limit on their number.
- The TypeScript also gives up on a bigint of more than 65,536 bits, on a string
  of more than 65,536 characters, on a term of more than 100,000 nodes or 4,000
  levels, and when 8,000 steps wait for each other. The model goes on. Giving up
  only ever rejects a proof.
- The search for counterexamples is left out. The TypeScript does not count a
  proof that rests on an axiom it finds false; the model does.
- A hole counts as a rejected proof: the model only decides what is proved.

## Running it

Needs [elan](https://github.com/leanprover/elan), which fetches the version of
Lean in `lean-toolchain`. There are no other dependencies.

    lake build                              # checks every proof
    lake build conform                      # compiles the model
    bun conformance.ts [cases] [seed]       # compares it with the kernel

CI does all of this on every pull request, and so does a release, with one fixed
seed and one that changes. Every night [`formal.yml`](../.github/workflows/formal.yml)
compares on 100 changing seeds. A failing run prints the command that repeats it.
