# nocap-ts guide

nocap-ts checks proofs of laws about pure TypeScript functions. A law is a
boolean function that must return `true` for every argument. A proof is a term
the verifier checks; it is never run. This guide is the whole language.

    nocap-ts check --text           # every law in the project; exit 0 only if all are proved
    nocap-ts check --json           # the same report as JSON, the default outside a terminal
    nocap-ts check src/money --text # one folder, or name files

Without file names it reads `laws.ts`, `proofs.ts`, `*.laws.ts` and `*.proofs.ts`,
in every folder but `node_modules`, `dist`, `build`, `out`, `coverage` and those
that start with a dot, and what these import. A law in any other file is not
checked. The last line says how many files were read; `files` in the report names them.

    nocap-ts check --fix --text     # write the proofs that follow from the suggested steps
    nocap-ts check --cache --text   # faster when little has changed
    nocap-ts doctor src              # which functions laws can be about, and what keeps the rest out

## Files

- Code: ordinary modules. Only what laws mention has to be in the subset.
- `laws.ts`: `export const name = law((x: T): boolean => ...)`. Humans own it.
- `proofs.ts`: `export const name = prove(laws.name, (x) => proof)`. One per law.
  Helper lemmas are laws too; declare them next to their proofs.

Import the surface from `nocap-ts` (in this repository: `lib/nocap-ts.ts`).
Other modules are imported by relative path, or from a package that ships its
TypeScript source, such as `nocap-ts/prelude/list.ts`. Every file reached this
way is loaded, and it is the file that Bun or Node, whichever runs the verifier,
would run. Node needs the whole file name, as in `"./code.ts"`. Import a name from
the module that declares it: re-exports are not followed.

## The verifiable subset

Code is read as it is usually written, as long as it is pure, always returns and
has types that can be told.

Types: `bigint`, `number`, `boolean`, `string`, arrays, function types, unions of
string literals (`"admin" | "member"`), `T | null`, `T | undefined`, and object types,
declared with `type` or `interface`, or written in place:

    type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
    interface User extends Base { id: string; note?: string }
    type Result<T> = { ok: true; value: T } | { ok: false; error: string };

- The cases of a union of objects are told apart by a field that holds another
  string, or `true` and `false`, in each: `tag`, `kind`, `type`, `ok`. All members of a
  union use the same one, and an alias that is part of two unions is told apart
  by one field in both. A string in such a field is a name, which may be
  namespaced, as in `"http/get"`. In an object type that is in no union, a `tag` that is a
  `string`, or one of several, is a field like any other.
- A union can be built out of other such unions: `type Effect = Http | Log`. A value of
  a member can be used where the union is expected.
- Optional fields: `note?: string` is a field that may be `undefined`, and leaving it
  out is the same thing, also for `eq`.
- `Readonly`, `Partial`, `Required`, `Pick`, `Omit`, `A & B` of object types, `keyof T`,
  `T["field"]`, and `Record<K, V>` where `K` is made of string literals.
- `Exclude` and `Extract` of string literals, and of a union of objects by the field that
  tells its cases apart: `Exclude<Sender, { kind: "system" }>`. A value that a test has
  narrowed to a case that is left can be given for one, as TypeScript allows.
- `const c = test ? x : null` without a type is `null`, or of the type of `x`.
- `(typeof NAMES)[number]` for `const NAMES = ["a", "b"] as const`, also
  `(typeof ITEMS)[number]["key"]`, and `keyof typeof TABLE`. `Parameters<typeof f>[0]` and
  `ReturnType<typeof f>`, which are handy in laws.
- `z.infer<typeof schema>`, for a schema of zod made of the usual builders.
- `x is T` as a result is `boolean`. What a type parameter `extends` is not used.
- In `T | null` the `T` cannot be a type parameter. Object types with the same
  fields are one type. One with more fields does not pass for one with fewer.

Declarations: `const f = (a: A, b: B): R => ...` or `function f(a: A): R { ... }`. Every
parameter has a type, or a default value that shows it. The result needs one when the
function is recursive or when it cannot be told from the body, as for `null`.
Parameters can be optional (`x?: T`), have a default (`x = 1`) or be taken apart
(`({ a, b = 1 }: T)`, `([key, value]: Pair)`). Not in a law, whose parameters are plain names
with types.

A constant `const c: T = ...` has a type that is `readonly` throughout, so that no other
code can change it in place, or `as const` after its value. Numbers and strings need
neither. It may only use what is declared above it, or in a module that does not
import this one back. A name is declared once. Generic functions are written
`<T,>(xs: readonly T[]): R => ...`.

Expressions: literals, `+ - *` and `< <= > >=` on bigint and on number, `/ %` on number,
`===` and `!==` on bigint, number, boolean and string, `x == null`, `&& || ! ??`, `?.` before a
field, `c ? a : b`, calls, arrow functions, object literals with `...spread`, array literals
with `...spread`, `LABELS[key]` where `key` is of a string literal type, `satisfies`,
`as const`, and `x as T` where `x` is shown to be a `T` already: `"admin" as Role`, or
`r as Role` where `r` is `"admin"`. A cast that claims more, such as `s as Role` for a
`string`, is not read: test the value first. Strings are joined with `+`, a template literal or
`concat(a, b)`, and numbers, booleans and what may be missing can stand in `${ }`.

- A condition can be a value of any type, and counts as false as in JavaScript: `""`, `0`,
  `NaN`, `null`, `undefined`. `a || b` gives `a` or `b`. For the value of `a && b`, `a` must be a
  boolean: in JavaScript the result is `a` itself when that counts as false.
- `{ ...a, x: 1 }` needs the type of `a`. A field that is optional in `a` cannot replace one
  that is given before the spread, since it may not be there.
- `x!` is read where `x` cannot be missing, and in `x! < y` (or `<=`, `>`, `>=`) where `x` may
  be `undefined`: JavaScript compares `NaN` then, so that is `x !== undefined && x < y`. Not
  where `x` may be `null`, which is compared as `0`.
- `x === y` on numbers that may be missing is read as JavaScript has it: missing is equal only
  to missing of the same kind, and numbers are compared as numbers, so `0 === -0`.

Statements in a block body: `const x = e;`, `const { a, b: c } = e;`, `const [a, , c = 1, ...rest] = e;`, `if (c) ... else ...`,
`switch (x.kind) { case "a": return ...; }`, `return e;`, `for (const x of xs) ...` with
`break` and `continue`, `for (let i = 0; i < xs.length; i++) ...`, `let x: T = e;` with `x = e;` and `x += e;`,
`try { ... } catch { ... }`, and `throw new Error(...)`. Every path returns or throws.

A `let` is a name that is given new values: from `x = e;` on, `x` is the new value. One
declared without a value, `let x: T;`, needs a type, and cannot be read until something
gives it one. A loop or a `try` that changes it passes the change on. It may be read in
an arrow function that an array method calls at once (`xs.map((y) => y + x)`), but
not in one that could run later, and only the function it is declared in gives it new
values.

A `for ... of` loop goes through an array, a set, or a map's `keys()`, `values()` or pairs
(`for (const [k, v] of m)`). It is read as a recursive function of its own, so it ends as
any other does; the function it is in needs a result type. Inside it, `return` returns
from the function. A set, a map or an array that the function makes itself can be filled in:
`out.add(x)`, `out.delete(x)`, `counts.set(k, n)`, `xs.push(x)`. It must be made in that
function (`const out = new Set<string>();`, `[]`), and only be read through its own methods,
`[...out]`, `for (const x of out)` or `return out`, and not inside an arrow function: those
could see it before and after a change, where JavaScript shows them the same object.
Once the function returns, nothing changes it, so `return keep(out)` may use it as it likes.
`Iterable<T>` is read as what a loop or `[...x]` goes through: an array, a set or a map can be
given for one. A law cannot hold for any `Iterable`, as a real one may never end.
`for (let i = 0; i < xs.length; i++)` goes through an array in the same way, with `i` as the
place. `xs` is a name, or a field reached by names, and the loop changes neither it nor
`i`. In the loop `xs[i]` is known to be there, and `xs[i + 1]` is a `T | undefined`.
`while`, `do`, other `for (let ...)` loops and `for ... in` are not read.
A `const` or a `let` cannot reuse a name that is already in scope.

`throw` throws: `throw new Error(...)`, or another error of the language (`TypeError`,
`RangeError`, ...), or any value. What is thrown is not kept, but what it is made of is
worked out first. A law about a function that checks its arguments says where it holds:

    export const between = (a: string, b: string): string => {
      if (!isRank(a)) throw new Error(`Not a rank: ${a}`);
      ...
    };
    export const above = law((a: string, b: string): boolean => !isRank(a) || !isRank(b) || between(a, b) > a);

Some of JavaScript's own functions throw for some arguments: `decodeURIComponent`,
`encodeURIComponent`, `decodeURI`, `encodeURI` and `new URL(text)`. They are opaque (see
below), and may throw: a proof holds whatever they give, and wherever they throw. A
function that calls one, or calls a function that does, may throw too, and a law that
throws for some input is false there, as it does not return `true`. `||`, `&&`, `??`
and `?:` only work out the side they take, so `decoded(s) === null || decoded(s) ===
decodeURIComponent(s)` does not throw.

`try { ... } catch { ... }` catches what the block throws. The block is read as a
function of its own, as a loop is, so the function it is in needs a result type, and
`break` and `continue` cannot leave it. What was thrown is not read: `catch (e)` is
allowed only when `e` is not used, and `finally` is not read. In `catch`, a `let` that the
block gives a new value has no known value: the block may have thrown before or after.

    export const hostOf = (text: string): string | null => {
      try {
        const url = new URL(text);
        return url.protocol === "https:" ? url.hostname : null;
      } catch {
        return null;
      }
    };

A `URL` is read as its parts, each a string: `href`, `origin`, `protocol`, `username`,
`password`, `host`, `hostname`, `port`, `pathname`, `search` and `hash`, and `toString()`.
It is not changed, compared with `===` or `eq`, nor the parameter of a law. JavaScript
throws in other places too: when a string would be too long, or the stack runs out. A
proof leaves those out, also inside a `try`.

Taking data apart:

- Union of objects: test `x.kind === "a"` (or `switch (x.kind)`, or `if (x.ok)`), then read the
  other fields of that case. `x` must be a parameter, a `const`, or a field of one. A field
  that every case has with the same type can be read without a test.
- String union: compare with `===`, or `switch (role) { case "admin": ... }`. It can
  be passed where a `string` or a larger union is expected.
- `T | null`, `T | undefined`: test `x === null`, `x == null` or `if (x)`; in the other branch `x`
  is a `T`. `x ?? d` and `x?.field` work too. `===` between two values that may be missing is
  not for numbers or objects; use `eq`.
- Array: after `xs.length === 0` is ruled out, `xs[0]` and `xs.slice(1)` are its head and
  tail, and recursion goes over `xs.slice(1)`. `xs[i]` is a `T | undefined`.

Array methods: `map`, `flatMap`, `filter`, `some`, `every`, `find`, `findIndex`, `includes` (strings,
bigints and booleans), `indexOf` (those and numbers), `concat`, `join`, `reduce` with a start value,
`slice` with whole numbers written out, from 0 up (`xs.slice(0, 3)`; recursion goes over
`xs.slice(1)` only), and `length`, which is a `number`. They are given a function of the element, or, but for
`reduce`, of the element and its index (`xs.map((x, i) => ...)`), or
`Boolean`: `xs.filter(Boolean)` keeps what `if (x)` would take. Each is an
ordinary recursive function to the verifier, so a law about one is proved by
induction, with `cases(xs, { nil, cons })`. The prelude (`nocap-ts/prelude/list.ts`) has
functions of the same kind, whose `length`, `count` and `sum` are bigints that `arith` can read.
`nocap-ts/prelude/filter.ts` has laws about `filter` and `includes` on arrays of strings,
proved already, so that a proof can cite one instead of doing the induction itself:

    import * as filter from "nocap-ts/prelude/filter.ts";
    // filter.filteredPassed(xs, keep, x): implies(xs.filter(keep).includes(x), keep(x))
    // filter.passedKept(xs, keep, x):     implies(xs.includes(x) && keep(x), xs.filter(keep).includes(x))
    // filter.filteredFrom(xs, keep, x):   implies(xs.filter(keep).includes(x), xs.includes(x))
    have(implies(tools.filter(allowed).includes(t), allowed(t)), rewrite(filter.filteredPassed(tools, allowed, t), refl), () => auto)

Tuples: `readonly [A, B]`, also with names, `readonly [key: string, value: number]`.
`t[0]`, `t.length`, `[a, b]` where a tuple is expected, and `const [a, b] = t`. Taking apart
an array the same way gives `T | undefined` past its end, as `xs[i]` does; a default
(`[a = ""]`) takes its place. `new Map(pairs)` takes an array of pairs.

Sets and maps: `ReadonlySet<T>` and `ReadonlyMap<K, V>`, where `T` and `K` are strings,
numbers, bigints, booleans or string literals. Read are `new Set(xs)`, `new Set<T>()`,
`new Map([[k, v], ...])`, `new Map(xs.map((x) => [k, v]))`, `has`, `get`, `size`, and
`[...s]`, `[...m.keys()]` and `[...m.values()]`. A set holds its elements in the order they
were first added, as JavaScript goes through them, and compares them as JavaScript does:
`NaN` is found again and `-0` is `0`. A key that comes again keeps its place and takes the
later value. `eq` on two sets compares what they hold in that order, so
`eq(new Set(["a", "b"]), new Set(["b", "a"]))` is false: spread, they differ. A constant
needs the type `ReadonlySet<T>` or `ReadonlyMap<K, V>`; with `Set<T>` other code could add to
it. `add`, `delete`, `set` and `clear` change the value, and are not read:
`new Set([...s, x])` is a set with `x` in it. A set of objects is not read either: it tells
them apart by identity.

From nocap-ts: `eq(a, b)` is structural equality ("the same value") on any data
that holds no functions (a generic function that uses it cannot be called at a
type that does), `implies(a, b)`, `concat(a, b)` joins strings. `implies` is an
ordinary function: `b` is evaluated even when `a` is false, so `a` does not
guard a recursive call in `b`. Write `!a || b` for that.

Not in the subset: `var`, assignment to anything but a `let`, loops other than `for ... of` and through the places of an array, classes, `this`, `async`,
methods that change an array (`push`, `sort`) or a set, other methods of objects, `new`
other than `new Set`, `new Map` and `new URL`, what a `catch` caught, `finally`,
`/ %` on bigint, `**`, `any`, `unknown`, casts that claim more than is known, and every
global (`console`, `Date`, ...) except the part of `Math` listed below. The error says what to
write instead.

## What is not looked into

Most code that a rule is in also makes texts. The functions of JavaScript that do
this are opaque: the verifier knows what they take and give, and nothing else.

    export const reply = (s: string, n: number): Reply =>
      s.trim() === "" || n > 3 ? { kind: "skip" } : { kind: "send", text: `${s.trim()} (${n})` };

A law about `reply` is proved for whatever `trim` gives, so it also holds for what it
really gives. `s.trim() === s.trim()` is provable and `s.trim().trim() === s.trim()` is not.
Whether a string is empty is known without them: `s === ""`, `if (s)`, `s.length > 0`.

- On strings: `trim`, `toLowerCase`, `toUpperCase`, `startsWith`, `endsWith`, `includes`, `indexOf`,
  `slice`, `substring`, `charAt`, `at`, `padStart`, `padEnd`, `split`, `replace`, `replaceAll`, `length`, and the
  order `a < b`. `replace`, `split` and `search` take regular expressions, and so does
  `/.../.test(s)`, where neither has a flag that makes one call depend on the last.
- `${n}`, `String(n)` and `n.toFixed(2)` for numbers, `Number(s)`, `parseFloat(s)` and
  `parseInt(s, 10)`. `Number.isInteger` and the like are read exactly.
- `decodeURIComponent`, `encodeURIComponent`, `decodeURI`, `encodeURI` and the parts of
  `new URL(text)`, which may also throw.

A function of your own can be opaque too, whatever it is written with. Say so next
to the laws:

    export const assumed = opaque(normalize, describe);

It needs types for its parameters and its result. When a law is `unsupported` because of a
function, the error says whether it can be opaque, and what it needs first: to be exported,
or a result type. Every law that reaches one lists it
under `axioms`, because the law rests on it being a function of its arguments that
always returns and never throws. Nothing checks that, except that the function does not
itself mention `throw`, `await`, `Date`, `Math.random` and the like, and is not read to
call one that may throw. `--deny-axioms` refuses
such laws, and `--deny-axioms --allow-opaque normalize,describe` lets through those that rest
only on the opaque functions named, by name or as `file.ts:name`, while it still refuses
every `axiom(...)`. A name that is not declared opaque is an error (`A0005`). An axiom
cannot be about an opaque function: give the law a premise.

Counterexamples are looked for with what JavaScript's own functions really give. Where a
law hangs on one of yours, none is found.

## Recursion

Recursion must get smaller. Every recursive call passes, in one fixed
parameter, either

- a field read out of that parameter (`x.pred`, `xs.slice(1)`, or `t.kids` of a
  one-case type), or
- a bigint that the conditions around the call show is non-negative and
  smaller: `n <= 0n ? base : f(n - 1n)`.

Functions may call each other. Then each has its own such parameter, and every
call between them passes something smaller than the caller's parameter into
the callee's. Passing the parameter on unchanged does not count.

## Numbers

`number` is JavaScript's 64-bit float, and the verifier treats it exactly so.

- Concrete values are computed as JavaScript computes them: `0.1 + 0.2 !== 0.3`
  evaluates to `true`.
- Nothing is simplified on a symbolic number. `x + 0`, `x * 1` and `x - x` stay
  as written, and `not(x < 0)` does not give `0 <= x`, because of `NaN`. Laws about
  numbers are proved by `cases` on the comparisons the code makes, until evaluation
  finishes, unless the numbers are whole:
- `arith` reads counters. Where a fact says `Number.isSafeInteger(n)`, `n` is a quantity
  like a bigint, and so are `+` and `-` of such numbers as long as the facts keep the
  result between -2^53 and 2^53, where floats are exact. From
  `Number.isSafeInteger(n) && Number.isSafeInteger(max) && n < max` follow `n + 1 <= max` and
  `Number.isSafeInteger(n + 1)`. Nothing follows for `n + 1` without an upper limit: at 2^53,
  `n + 1 === n`. `Number.isInteger` is not enough, and products are not read. So a law about a
  count says in its premise that it is a safe integer. The index that a loop or `map` gives,
  and what `indexOf` and `findIndex` give, are not known to be one either: that
  `xs.indexOf(x) < xs.length` can be stated and tested, and not proved this way. See
  [`examples/review`](../examples/review).
- `===` on numbers is the IEEE comparison: `NaN === NaN` is `false` and
  `0 === -0` is `true`. `eq(a, b)` is "the same value": `eq(NaN, NaN)` holds and
  `eq(0, -0)` does not. Use `eq` when a law means "equal".
- From `Math`: `floor`, `ceil`, `trunc`, `round`, `abs`, `sign`, `sqrt`, `min`
  and `max` of two arguments, and the constants (`Math.PI`, ...). Functions
  such as `sin`, `exp`, `log` and `pow` are not admitted: the language does not
  fix their results, so they can differ between machines.
- bigint and number do not mix, and there are no conversions between them.
- An operator is read as the number or the bigint one from the types in sight.
  If an operand's type cannot be seen (error `T0143`), bind it with an
  annotated `const` first.

Expect the counterexample search to find `NaN`, `-0` and `Infinity` whenever a
law about numbers forgets them.

## Goals and evaluation

The goal is the law's body with the proof's variables in it. It is proved when
it evaluates to `true`. Evaluation unfolds a call only when every condition on
its path is decided: `add(succ(p), y)` becomes `succ(add(p, y))`, but
`add(x, y)` stays as it is until `x` is split. So the usual move is to split
whatever a stuck call is waiting on.

Goals are printed compactly: `succ(p)` is `{ tag: "succ", pred: p }`, `[h, ...t]`
is an array, `a === b` is `eq(a, b)` except on numbers, where the two differ, and `implies(a, b)` is as written.

## Proof forms

    refl                                   the goal evaluates to true
    cases(v, { ... })                      split on a boolean, tagged union or array
    rewrite(fact, proof)                   replace the fact's left side by its right side in the goal
    rewriteBack(fact, proof)               the other direction
    have(claim, proof, (h) => proof)       prove a claim, then use it as the fact h
    auto                                   split on whatever evaluation is waiting for, until every case closes
    arith                                  the goal follows from the facts by linear integer arithmetic
    absurd                                 the facts in scope contradict each other
    hole()                                 a gap: reports the goal here, leaves the law open

`cases` arms, one per case, each an arrow function returning a proof:

    cases(x, { zero: () => p1, succ: ({ pred }) => p2 })             // x is a variable: it is replaced
    cases(xs, { nil: () => p1, cons: ({ head, tail }) => p2 })       // arrays have nil and cons
    cases(r, { true: ({ value }) => p1, false: ({ error }) => p2 })  // told apart by `ok`: true or false
    cases(pt, { record: ({ x, y }) => p1 })                          // a record has one case
    cases(role, { admin: () => p1, member: () => p2 })               // one case per string
    cases(x, { null: () => p1, some: ({ value }) => p2 })            // `undefined` likewise
    cases(e, { "http/get": ({ url }) => p1, "log/info": () => p2 })  // namespaced tags are quoted keys
    cases(x <= y, { true: (h) => p1, false: (h) => p2 })             // a term: h is the new fact
    cases(f(x), { zero: ({}, h) => p1, succ: ({ pred }, h) => p2 })  // h: f(x) === succ(pred)

The first parameter is a pattern over the case's fields; `{ pred: p }` renames.
Facts from `cases` and `have` are used by evaluation automatically.

`auto` is the proof for a goal that only needs its cases looked at. It splits,
again and again, on what evaluation is waiting for, and closes each case with
`refl`, `arith` or `absurd`. Where that is a test that a function makes, such as
`KNOWN.has(key)`, it first tries the test as a whole: two cases, and not one for
each element of a set of seventy. It uses the facts in scope, but no laws and no
induction, so it often stands at the end of a step:
`rewrite(laws.f(tail), auto)`. The search for the cases is not trusted: the kernel
checks every one. When a case does not close, `P0801` shows it.

A fact is a hypothesis `h`, or a law called with arguments: `laws.addZero(p)`.
If the fact is an equation, `rewrite` uses it left to right. A fact with a
premise, `implies(p, q)`, can be used once `p` is known: `have(p, ..., (h) => ...)`.

On bigints, `arith` reads `+`, `-`, `<`, `<=`, `===` and multiplication by a literal, in
the goal and in the facts in scope; everything else is an opaque quantity. A
comparison that is hidden inside a folded call is not visible to it. State it
first, and evaluation will then use it:

    have(head <= x, arith, (h) => refl)

The induction hypothesis for a variable you are about to split can be stated
with `have` before the split, so that it is split along with the variable:

    have(implies(isSorted(tail), isSorted(insert(x, tail))), rewrite(laws.insertSorted(x, tail), refl), (ih) =>
      cases(tail, { ... }))

Induction is a law used inside its own proof, on a variable that `cases`
took out of one of the proof's parameters:

    export const addZero = prove(laws.addZero, (x) =>
      cases(x, {
        zero: () => refl,
        succ: ({ pred }) => rewrite(laws.addZero(pred), refl),
      }),
    );

Induction on a bigint works the same way: the law may be used on an argument
that the facts in scope show is non-negative and below the proof's own
variable. Split on the guard first:

    export const sumNonNegative = prove(laws.sumNonNegative, (n) =>
      cases(n <= 0n, {
        true: () => refl,
        false: () => have(0n <= sumTo(n - 1n), rewrite(laws.sumNonNegative(n - 1n), refl), () => arith),
      }),
    );

A proof may use any other law; the law is proved only if those are, and they
may not rely on each other in a circle. A fact about two functions that call
each other is stated as one law with `&&`.

A proof may name fewer parameters than its law has; the rest keep the law's
names.

## Axioms

`export const name = axiom((x: T): boolean => ...)` states something that is
taken as true without proof. It is used in proofs like a law:
`rewrite(name(x), ...)`. Prefer a proved law. When an axiom is used:

- every law whose proof rests on it, directly or through other laws, lists it
  under `axioms`, and its claim hash changes;
- the report lists each axiom and the laws that use it;
- the counterexample search runs on it: a false axiom is reported (`A0002`),
  and nothing that rests on it is proved;
- `--deny-axioms` makes any use an error (`A0001`).

## Effects

Verified code performs nothing. A program with effects is a step function that
returns the effects it asks for, as values:

    import type { Step } from "nocap-ts/prelude/effects.ts";   // { state: S, effects: readonly F[] }
    export const step = (s: State, e: Event): Step<State, Effect> => ...

An effect library is an ordinary module: request types with namespaced tags,
and constructors such as `httpGet(url)`. Answers come back as events. The
shell (`lib/shell.ts`) and the interpreters (`*.run.ts`) perform the requests;
they are not verified and the verifier never reads them.

Laws speak about whole runs with `run(step, state, events)`, which gives the
final state and every effect requested, in order:

    law((s: State, events: readonly Event[]): boolean => all(allowed, effectsOf(run(step, s, events))))

Such a law holds for every sequence of events, so for anything the world
answers. Prove it by induction on `events`: split `events`, then use a lemma
about one `step`, a lemma about `append` (`all` or `count` of an appended
list), and the law itself on `stateOf(step(s, head))` and `tail`.
`examples/retry` is a complete instance.

`model((request: R): Answer => ...)` marks a pure function as a description of
how the world may respond. A law that mentions a model is listed with it under
`axioms`: it holds for the model, and for the world only as far as the model
is right.

## Working loop

1. Write `prove(laws.name, (x) => hole())` and run the check.
2. Read the `P0001` diagnostic: it shows the goal, the variables in scope and
   the facts. Replace the hole with one step and more holes.
3. Repeat until the law is `proved`.

A `help:` line that starts with `verified:` gives a step the kernel has already
accepted in that exact place: apply it as written. Other `help:` lines are
advice.

`nocap-ts check --fix` applies these steps for you, again and again, until a law
is proved, or until that has taken too many steps. It uses only laws that are proved
themselves. It also starts a proof for a law that has none, at the end of a file
that imports `prove` and the law, and adds what the steps need to the import. It
writes a proof only when the law ends up `proved`, and never touches a law. What
it cannot finish usually needs a lemma, and that is for you to find.

## Code around a proved function

A law covers the function it mentions, not the method or handler that is meant to
do the same. `nocap-ts/compare` runs both and shows the first input for which they
differ:

    import { assertSame, booleans } from "nocap-ts/compare";
    test("the service follows the rule", () => {
      assertSame(can, (role, owner) => service.check({ role }, owner), [["admin", "member"], booleans]);
    });

The last argument has the values to try for each parameter. `bigints(500n)`,
`numbers()` and `strings("root")` give common and awkward ones, along with those you
name; `records({ ... })` and `lists(...)` build larger values. `compare` returns the
difference instead of throwing. Both functions must return at once, not a promise.
This is a test: it can find a difference and cannot show that there is none. Keep it
in your test suite; the verifier does not run it.

## Running laws as tests

A law is a function, so it can be run, also when it mentions code that no proof can
read: loops, classes, dates, other packages. `nocap-ts test` loads the law files as
your program would and calls each law with many values of its parameters: small
ones, the literals that it and the files it imports name, and made-up ones, the same
on every run. Each law is `tested` when it returned `true` every time, `failed` with
the smallest values found and what happened (`returned false`, `threw`, or `did not
return within 5 s`), or `untested` with the reason, such as a type that values cannot
be made for. Axioms are run too. When the parameters can only take a few values,
booleans, strings of a union, `T | null` and objects of those, with no more than 2,000
combinations, each combination is run once, and the report says `every input there is`.

    nocap-ts test               # the laws in this folder, as text in a terminal
    nocap-ts test src --json

This runs your code, with whatever it does. It is a test: it can find a law false
and cannot show that one holds, its report says `tested` and never `proved`, and
`check` does not read it. A premise that few values meet makes the test weak. Runs in
which the code ran out of stack are left out and counted, as a proof leaves them out.
What a run gives depends on the engine that ran it: Bun calls in tail position
without taking stack, where Node runs out.

## Checking again

Most of the time goes into looking for counterexamples. `--cache` remembers, in
`node_modules/.cache/nocap-ts`, for which statements there was none to be found, and
does not look again until the law, a definition it mentions in any file, or the
version of nocap-ts changes. Proofs are checked in full every time, and the report
is the same. `--watch` and `--fix` do this by themselves while they run; with
`--cache` they also start from what was saved. Leave it out in CI, where a fresh
search is worth its time.

## Report

Each law gets a verdict: `proved`, `open` (no proof, or a hole), `invalid-proof`,
`unsupported` (the statement or something it mentions is outside the subset),
or `refuted`. Every law that is not proved is also evaluated on small values
of its parameters, and on the literals that it and its code mention, with the
numbers next to them; if one makes it `false`, the law is `refuted` and the
report gives that counterexample. No proof exists then: fix the code or the
law. `ok` is true only when every law is
proved. `axioms` lists the models a law's statement mentions, the functions declared
opaque that it reaches, and the axioms its proof rests on; `opaque` the functions of
JavaScript whose results it does not depend on. `claim` is a hash of the
calculus, the statement with every definition it mentions, and those axioms; it does not change when code is reformatted
or renamed, and it changes when any rule or definition does. To catch a law
that stops being proved, save a report and pass it back with
`--against report.json`: the run fails if a law that report proved is not
proved now (`K0002`) or if the report was made under other rules (`K0001`).

## Error codes

- `S....` outside the subset: syntax, types, effects.
- `T....` type errors and termination (`T03..`).
- `L....` laws and proof files: missing proof, not a proof, not a law.
- `R0001` the law is false: a counterexample is given.
- `A....` axioms: `A0001` used under `--deny-axioms`, `A0002` false, `A0003`
  proves a false law, `A0004` an opaque function under `--deny-axioms`, `A0005` an
  `--allow-opaque` name that is not declared opaque. `L014.` what
  cannot be opaque.
- `P....` proof steps: `P0001` open goal, `P02..` refl, `P03..` rewrite and
  facts, `P04..` induction, `P05..` cases, `P06..` absurd, `P07..` arith, `P08..` auto.
