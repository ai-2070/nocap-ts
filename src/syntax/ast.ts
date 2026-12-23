// Surface syntax tree of the verifiable subset of TypeScript.

import type { Diagnostic } from "../diag/diagnostic.ts";
import type { Span } from "../kernel/term.ts";

export type TypeExpr =
  | { readonly k: "name"; readonly name: string; readonly args: readonly TypeExpr[]; readonly at: Span }
  | { readonly k: "array"; readonly elem: TypeExpr; readonly readonly: boolean; readonly at: Span }
  /** `[A, B]`: an array of this length, with an element of each type. */
  | { readonly k: "tuple"; readonly elems: readonly TypeExpr[]; readonly readonly: boolean; readonly at: Span }
  | { readonly k: "fn"; readonly params: readonly TypeExpr[]; readonly result: TypeExpr; readonly at: Span }
  /** `parents` are what an interface extends: its own fields replace theirs. */
  | { readonly k: "object"; readonly fields: readonly FieldExpr[]; readonly parents?: readonly TypeExpr[]; readonly at: Span }
  | { readonly k: "union"; readonly members: readonly TypeExpr[]; readonly at: Span }
  /** `A & B` */
  | { readonly k: "both"; readonly members: readonly TypeExpr[]; readonly at: Span }
  | { readonly k: "strlit"; readonly value: string; readonly at: Span }
  /** `true` or `false` as a type */
  | { readonly k: "boollit"; readonly value: boolean; readonly at: Span }
  /** `typeof name` */
  | { readonly k: "typeof"; readonly name: string; readonly at: Span }
  /** `z.infer<typeof name>`: what a schema of zod gives, or with `input` what it takes. */
  | { readonly k: "schema"; readonly lib: string; readonly name: string; readonly input: boolean; readonly at: Span }
  | { readonly k: "keyof"; readonly of: TypeExpr; readonly at: Span }
  /** `T[number]` when `index` is null, or `T["field"]` */
  | { readonly k: "indexed"; readonly of: TypeExpr; readonly index: string | null; readonly at: Span };

/** Names of the surroundings that a program can act on, or that answer differently from one call to the next. */
export const EFFECTS = new Set([
  "console", "process", "Bun", "fetch", "Date", "globalThis", "window", "document", "require", "setTimeout", "setInterval",
  "setImmediate", "queueMicrotask", "performance", "crypto", "localStorage", "sessionStorage", "navigator", "XMLHttpRequest",
  "WebSocket", "Deno", "alert", "prompt", "Worker", "Promise",
]);

/** A field of an object type. `from` is the file whose names its type uses, when that is another one. */
export type FieldExpr = { readonly name: string; readonly type: TypeExpr; readonly readonly: boolean; /** `name?: T` */ readonly optional: boolean; readonly from?: string; readonly at: Span };

/** One name of `{ field, other: name, third = value }`. */
/** `position` is set in `[a, b]`: the element there, or with `rest` all from there on. */
export type PatternField = { readonly field: string; readonly name: string; readonly init?: Expr; readonly position?: number; readonly rest?: boolean; readonly at: Span };

/** A parameter. `pattern` is set for `({ field, other: name }) => ...`. */
export type ParamExpr = {
  readonly name: string;
  readonly pattern?: readonly PatternField[];
  readonly type?: TypeExpr;
  /** `name?: T` */
  readonly optional?: boolean;
  /** `name: T = init` */
  readonly init?: Expr;
  readonly at: Span;
};

export type Expr =
  | { readonly k: "bigint"; readonly v: bigint; readonly at: Span }
  | { readonly k: "num"; readonly text: string; readonly at: Span }
  | { readonly k: "str"; readonly v: string; readonly at: Span }
  | { readonly k: "bool"; readonly v: boolean; readonly at: Span }
  | { readonly k: "regex"; readonly text: string; readonly at: Span }
  | { readonly k: "id"; readonly name: string; readonly at: Span }
  | { readonly k: "unary"; readonly op: "!" | "-" | "typeof"; readonly arg: Expr; readonly at: Span }
  | { readonly k: "binary"; readonly op: string; readonly l: Expr; readonly r: Expr; readonly at: Span; readonly opAt: Span }
  | { readonly k: "cond"; readonly c: Expr; readonly t: Expr; readonly e: Expr; readonly at: Span }
  | { readonly k: "call"; readonly fn: Expr; readonly args: readonly Expr[]; readonly at: Span }
  /** `optional` is set for `obj?.name`; the `chain` around it says how far a missing `obj` reaches. */
  | { readonly k: "member"; readonly obj: Expr; readonly name: string; readonly optional?: boolean; readonly at: Span }
  | { readonly k: "chain"; readonly e: Expr; readonly at: Span }
  /** The text around the values, one more than there are values. */
  | { readonly k: "template"; readonly texts: readonly string[]; readonly values: readonly Expr[]; readonly at: Span }
  /** `e as const`, `e satisfies T`, and `e as readonly T[]`. At run time each is `e`. */
  | { readonly k: "as"; readonly how: "const" | "satisfies" | "type"; readonly e: Expr; readonly type?: TypeExpr; readonly at: Span }
  /** `e!` */
  | { readonly k: "nonnull"; readonly e: Expr; readonly at: Span }
  | { readonly k: "index"; readonly obj: Expr; readonly index: Expr; readonly at: Span }
  | { readonly k: "object"; readonly props: readonly { readonly name: string; readonly value: Expr; /** `...value`, without a name */ readonly spread?: boolean; readonly at: Span }[]; readonly at: Span }
  | { readonly k: "array"; readonly items: readonly { readonly spread: boolean; readonly e: Expr }[]; readonly at: Span }
  /** `new Set(...)` and `new Map(...)`, whose contents are a value, and `new URL(...)`, read as its parts. */
  | { readonly k: "new"; readonly name: "Set" | "Map" | "URL"; readonly targs: readonly TypeExpr[]; readonly args: readonly Expr[]; readonly at: Span }
  | { readonly k: "arrow"; readonly tparams: readonly string[]; readonly params: readonly ParamExpr[]; readonly ret?: TypeExpr; readonly body: Expr | readonly Stmt[]; readonly at: Span };

export type Stmt =
  | { readonly k: "const"; readonly name: string; readonly type?: TypeExpr; readonly init: Expr; readonly at: Span }
  /** `let x: T = init;`, or without a value yet: `let x: T;`. */
  | { readonly k: "let"; readonly name: string; readonly type?: TypeExpr; readonly init?: Expr; readonly at: Span }
  /** `x = value;` for a `let` of this function. */
  | { readonly k: "assign"; readonly target: string; readonly value: Expr; readonly at: Span }
  /** `throw new Error(...)`: what is thrown is not kept, but what it is made of is worked out. */
  | { readonly k: "throw"; readonly parts: readonly Expr[]; readonly at: Span }
  /** `try { ... } catch { ... }`. What was thrown is not looked at. */
  | { readonly k: "try"; readonly body: readonly Stmt[]; readonly handler: readonly Stmt[]; readonly at: Span }
  /** `for (const x of xs) ...`, or with a pattern: `for (const [k, v] of pairs)`. With `counts`, `for (let name = 0; name < of.length; name++) ...`. */
  | { readonly k: "for"; readonly name: string; readonly counts?: true; readonly pattern?: readonly PatternField[]; readonly of: Expr; readonly body: readonly Stmt[]; readonly at: Span }
  | { readonly k: "break" | "continue"; readonly at: Span }
  /** `acc.add(x);`: a set, a map or an array of this function that is filled in. */
  | { readonly k: "change"; readonly target: string; readonly method: string; readonly args: readonly Expr[]; readonly at: Span }
  /** `const { a, b: c } = init;` */
  | { readonly k: "open"; readonly pattern: readonly PatternField[]; readonly type?: TypeExpr; readonly init: Expr; readonly at: Span }
  | { readonly k: "return"; readonly value: Expr; readonly at: Span }
  | { readonly k: "if"; readonly cond: Expr; readonly then: readonly Stmt[]; readonly else?: readonly Stmt[]; readonly at: Span }
  | {
      readonly k: "switch";
      readonly subject: Expr;
      readonly cases: readonly { readonly tests: readonly Expr[]; readonly body: readonly Stmt[]; readonly at: Span }[];
      /** The body of `default`. When it is not `last`, running off its end runs into the next case. */
      readonly fallback?: { readonly body: readonly Stmt[]; readonly last: boolean };
      readonly at: Span;
    };

export type Decl =
  /** A `typeOnly` name is gone at run time, so it names no value. */
  | { readonly k: "import"; readonly from: string; readonly names: readonly { readonly name: string; readonly as: string; readonly typeOnly: boolean }[]; readonly star?: string; readonly at: Span }
  | { readonly k: "type"; readonly name: string; readonly tparams: readonly string[]; readonly type: TypeExpr; readonly exported: boolean; readonly at: Span }
  | { readonly k: "const"; readonly name: string; readonly type?: TypeExpr; readonly init: Expr; readonly exported: boolean; /** Declared with `function`: it exists before the module runs, and can be assigned to. */ readonly hoisted: boolean; readonly about: About; readonly at: Span; readonly nameAt: Span }
  /**
   * A declaration outside the subset. It can be skipped unless a law mentions
   * it. `binds` are all the names it may declare, and `changes` the names
   * declared elsewhere that it may give another meaning. `casts` are the names
   * it uses under another type, which takes `readonly` and `const` off them.
   */
  | { readonly k: "bad"; readonly name?: string; readonly callee?: string; readonly binds: readonly string[]; readonly changes: readonly string[]; readonly casts: readonly string[]; readonly diag: Diagnostic; /** The parameters and the result, when it is a function and those could be read. */ readonly header?: Expr & { readonly k: "arrow" }; readonly about: About; readonly at: Span };

/** What can be said about a declaration without reading it: its text, and something in it that a pure function does not have. */
export type About = { readonly text: string; readonly hazard?: { readonly what: string; readonly at: Span } };

/**
 * Declarations nested deeper than this are refused, so that every later pass
 * has stack to spare, and the answer does not depend on how large the stack is.
 */
export const MAX_NESTING = 2_000;
/** The same for the steps of a proof: each one evaluates, which needs far more stack than reading does. */
export const MAX_PROOF_NESTING = 500;

export const tooDeep = (at: Span, levels = MAX_NESTING): Diagnostic => ({
  code: "S0003",
  title: "this declaration is nested too deeply",
  at,
  label: `the verifier reads at most ${levels} levels`,
  notes: [],
  help: ["split it into smaller declarations; each element of an array literal and each operand of a long sum is a level"],
});

export type Module = {
  readonly file: string;
  readonly decls: readonly Decl[];
  /**
   * What each declaration calls, in the same order: `f` for `f(...)` and
   * `ns.f` for `ns.f(...)`, also inside code that was not understood.
   */
  readonly calls: readonly ReadonlySet<string>[];
  /** This is the surface of nocap-ts itself. Its functions have a meaning of their own. */
  readonly api: boolean;
  /** Why no declaration of the file could be read: its tokens are in doubt. */
  readonly unreadable?: Diagnostic;
};

/** Thrown by the parser and elaborator; caught per declaration. */
export class Reject {
  constructor(readonly diag: Diagnostic) {}
}

export const reject = (code: string, at: Span, title: string, label?: string, help: readonly string[] = []): never => {
  throw new Reject({ code, title, at, ...(label ? { label } : {}), notes: [], help });
};
