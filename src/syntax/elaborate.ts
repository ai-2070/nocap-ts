// The subset gate and elaborator: surface syntax to core terms.
//
// Each top-level declaration is admitted on its own. One that is outside the
// verifiable subset is recorded with its reason; it only matters if a law
// mentions it.

import type { Diagnostic } from "../diag/diagnostic.ts";
import {
  CONS,
  FALSE,
  LIST,
  LIST_DECL,
  ITERABLE,
  MAP,
  MISSING,
  SET,
  isTupleName,
  tupleName,
  NIL,
  TRUE,
  tBool,
  tInt,
  tList,
  tNum,
  tStr,
  typeKey,
  caseOf,
  caseTag,
  childrenOf,
  isLiteralTag,
  isOpaque,
  isSome,
  literalTag,
  plainTag,
  refsOf,
  type Arm,
  type Ctor,
  type DataDecl,
  type Def,
  type LawDecl,
  type NumOp,
  type Param,
  type Program,
  type Span,
  type Term,
  type Type,
} from "../kernel/term.ts";
import { KernelFail } from "../kernel/fail.ts";
import { shortName, showType } from "../kernel/show.ts";
import type { Proof } from "../kernel/proof.ts";
import { ctorFields, hasFn, synth } from "../kernel/types.ts";
import { hasApiName } from "./api.ts";
import { ARRAYS, ARRAY_SOURCE } from "./arrays.ts";
import { SETS, SET_SOURCE } from "./sets.ts";
import { EFFECTS, MAX_NESTING, Reject, reject, tooDeep, type Decl, type Expr, type FieldExpr, type Module, type PatternField, type Stmt, type TypeExpr } from "./ast.ts";
import { lift, type FnType, type Lifted } from "./lift.ts";
import { parseModule } from "./parser.ts";
import { BIGINT_TEXT, NUMBER_TEXT, PARSERS, STRING_LENGTH, STRING_LESS, TO_FIXED, isStringMethod, regexMethod, stringMethod, type Opaque } from "./strings.ts";
import { OK, THROW, THROWING, THROWN, THROWS, THROWS_DECL, URL_DECL, URL_PARTS, URL_TYPE, refusalOf, thrown, thrownType } from "./throws.ts";

export const API_NAMES = new Set(["law", "axiom", "prove", "model", "opaque", "refl", "auto", "hole", "absurd", "arith", "rewrite", "rewriteBack", "cases", "have", "eq", "implies", "concat"]);


/** The functions of `Math` whose result the language specifies exactly, with their operation and number of arguments. */
const MATH_FUNCTIONS: Record<string, readonly [NumOp, number]> = {
  floor: ["ffloor", 1],
  ceil: ["fceil", 1],
  trunc: ["ftrunc", 1],
  round: ["fround", 1],
  abs: ["fabs", 1],
  sign: ["fsign", 1],
  sqrt: ["fsqrt", 1],
  min: ["fmin", 2],
  max: ["fmax", 2],
};

/** The types that TypeScript brings along and the verifier reads, with the number of their arguments. */
const UTILITIES: Record<string, number> = { NonNullable: 1, Exclude: 2, Extract: 2, Readonly: 1, Partial: 1, Required: 1, Pick: 2, Omit: 2, Record: 2 };

/** Those that are not about object types alone. */
const OF_ANY = new Set(["Readonly", "NonNullable", "Exclude", "Extract"]);

/** How many cases joining types with `&` may give. */
const MAX_CASES = 200;

/** Array methods that are read, with their number of arguments. */
const ARRAY_METHODS: Record<string, number> = { map: 1, flatMap: 1, filter: 1, some: 1, every: 1, find: 1, findIndex: 1, includes: 1, indexOf: 1, concat: 1, join: 1, reduce: 2, slice: 2 };
/** The definitions a method can come to, where that is not the one of its own name. */
const ARRAY_PARTS: Readonly<Record<string, readonly string[]>> = { slice: ["rest", "take", "drop"], indexOf: ["indexOf", "indexOfNumber"], ...Object.fromEntries(["map", "flatMap", "filter", "some", "every", "find", "findIndex"].map((name) => [name, [name, `${name}At`]])) };

/**
 * How many statements and conditions one declaration may come to. What follows
 * an `if` is read once for each way to get there, so they can multiply.
 */
const MAX_PIECES = 20_000;

const MATH_CONSTANTS: Record<string, number> = {
  PI: Math.PI,
  E: Math.E,
  LN2: Math.LN2,
  LN10: Math.LN10,
  LOG2E: Math.LOG2E,
  LOG10E: Math.LOG10E,
  SQRT2: Math.SQRT2,
  SQRT1_2: Math.SQRT1_2,
};

/** Globals with a meaning here. A `const` of the same name inside a function would hide them for the whole block, also above it. */
const GLOBAL_VALUES = new Set(["Math", "NaN", "Infinity", "undefined"]);

const MATH_HELP = "admitted: `Math.floor`, `ceil`, `trunc`, `round`, `abs`, `sign`, `sqrt`, `min` and `max` of two arguments, and the constants; functions such as `sin`, `exp`, `log` and `pow` are not, because their results may differ between machines";

const BUILTINS = new Set([
  "Math", "Object", "Array", "JSON", "Number", "String", "BigInt", "Boolean", "Map", "Set", "WeakMap", "WeakSet", "Symbol",
  "Error", "RegExp", "parseInt", "parseFloat", "isNaN", "structuredClone", "Reflect", "Proxy", "Intl",
]);

const METHOD_HELP: Record<string, string> = {
  push: "build a new array instead: `[...xs, x]`",
  pop: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  shift: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  unshift: "build a new array instead: `[x, ...xs]`",
  sort: "write the sort as a recursive function, so that laws can talk about it",
  reverse: "it changes the array: call `reverse(xs)` from the prelude",
  slice: "on an array, `slice` is read with whole numbers written out, from 0 up",
  toString: "conversions to string are not in the subset yet",
};

/** What `+` and `<` are about. */
type Kind = "num" | "int" | "str" | "unknown";

export type Binding =
  | { readonly k: "def"; readonly key: string }
  | { readonly k: "api"; readonly name: string }
  | { readonly k: "ns"; readonly file: string }
  /** `import * as n from "nocap-ts"` */
  | { readonly k: "api-ns" }
  | { readonly k: "foreign"; readonly from: string; readonly spec: string }
  | { readonly k: "missing"; readonly from: string; readonly name: string };

type TypeBinding =
  | { readonly k: "alias"; readonly file: string; readonly name: string }
  | { readonly k: "foreign"; readonly from: string; readonly spec: string }
  | { readonly k: "missing"; readonly from: string; readonly name: string };

export type ModuleScope = {
  readonly file: string;
  readonly values: ReadonlyMap<string, Binding>;
  readonly types: ReadonlyMap<string, TypeBinding>;
  readonly own: ReadonlyMap<string, Decl>;
  readonly ownTypes: ReadonlyMap<string, Decl & { k: "type" }>;
};

/**
 * `name` is the variable that holds the value, when it is not the one called
 * like the path: once `x` is known not to be `null`, `x` means what is inside.
 */
export type Local = {
  readonly type?: Type;
  readonly narrowed?: string;
  readonly name?: string;
  /** A set, a map or an array that this function fills in. */
  readonly changing?: true;
  /** A `let`: it can be given new values. */
  readonly mutable?: true;
  /** Has no value here: a `let` without one yet, or one that a `try` may have changed before something was thrown. */
  readonly unset?: string;
  /** The index of a loop that counts through the array at `path`: there, `path[index]` is the value called `item`. */
  readonly counts?: { readonly path: string; readonly item: string };
  /** What a test has ruled out here, that the value could be before. */
  readonly gone?: readonly (keyof typeof MISSING)[];
};
export type Scope = ReadonlyMap<string, Local>;

/** A law, or an axiom: a statement of the same shape that is assumed instead of proved. */
export type LawSource = {
  readonly decl: LawDecl;
  readonly file: string;
  readonly short: string;
  readonly axiom: boolean;
  /** The statement as it is written, when what is checked passes throws on. */
  readonly written?: Term;
};
export type ProofSource = { readonly file: string; readonly name: string; readonly law: Expr; readonly body: Expr; readonly at: Span; readonly span: Span };

export type Elaborated = {
  readonly prog: Program;
  /** The files read, without nocap-ts itself. */
  readonly read: readonly string[];
  /** Definitions outside the subset, by global name, with the reason. */
  readonly rejected: ReadonlyMap<string, Diagnostic>;
  /** Why a type declared in a file is outside the subset, or null when it is in it. */
  readonly typeProblem: (file: string, name: string) => Diagnostic | null;
  readonly laws: readonly LawSource[];
  /** Laws whose statement is outside the subset. */
  readonly badLaws: readonly { readonly name: string; readonly short: string; readonly file: string; readonly at: Span; readonly whole: Span; readonly diag: Diagnostic; readonly axiom: boolean; /** Its parameters, when those can be read. For running it: nothing is proved about it. */ readonly params?: readonly Param[] }[];
  readonly proofs: readonly ProofSource[];
  /** Proof declarations that could not be read at all. */
  readonly badProofs: readonly { readonly file: string; readonly diag: Diagnostic }[];
  /** Files that could not be read at all, or that take another file for nocap-ts. */
  readonly unreadable: readonly Diagnostic[];
  /** Definitions declared with `model(...)`: descriptions of the world, assumed rather than run. */
  readonly models: ReadonlySet<string>;
  /** The functions declared with `opaque(...)`, by the name that they have as a parameter. */
  readonly opaques: ReadonlyMap<string, OpaqueSource>;
  readonly world: World;
};

/** A function that is taken to be pure, to always return and never to throw, without being read. */
export type OpaqueSource = { readonly short: string; readonly file: string; readonly text: string; readonly at: Span };

export type World = {
  readonly scopes: ReadonlyMap<string, ModuleScope>;
  readonly datas: ReadonlyMap<string, DataDecl>;
  /** Elaborates an expression of `file` with the given local variables. */
  readonly expr: (file: string, e: Expr, sc: Scope, want?: Type) => Term;
  /** The type of an expression, when it can be told from what is in sight. */
  readonly typeOf: (file: string, e: Expr, sc: Scope) => Type | undefined;
  /** A proof over definitions and laws as the kernel has them, with their opaque functions as parameters. */
  readonly lifted: (law: LawDecl, proof: Proof) => Proof;
  /** The types of a law's parameters, also of those that stand for opaque functions. */
  readonly lawParams: (key: string) => readonly Type[];
  /** Is this parameter of a law one that stands for an opaque function? */
  readonly hidden: (key: string, index: number) => boolean;
  /** The global name of the law an expression refers to, if any. */
  readonly lawRef: (file: string, e: Expr) => string | null;
  readonly api: (file: string, e: Expr) => string | null;
};

export const keyOf = (file: string, name: string): string => `${file}:${name}`;

const joinPath = (from: string, spec: string): string => {
  const parts = from.split("/").slice(0, -1).filter((seg, i) => seg !== "." && (seg !== "" || i === 0));
  for (const seg of spec.split("/")) {
    if (seg === "." || seg === "") continue;
    if (seg === "..") {
      if (parts.length && parts[parts.length - 1] !== "..") parts.pop();
      else parts.push("..");
    } else parts.push(seg);
  }
  return parts.join("/");
};

/**
 * Where each import leads: the key is the importing file and the specifier, as
 * `resolutionKey` builds it. The file need not be loaded, and "" says that the
 * import leads nowhere.
 */
export type Resolutions = ReadonlyMap<string, string>;

export const resolutionKey = (from: string, spec: string): string => `${from}\n${spec}`;

/**
 * The loaded module a specifier refers to, or how it fails to. The resolutions
 * decide; a relative path that they say nothing about is looked up among the
 * loaded files by name.
 */
export const resolveImport = (
  files: ReadonlySet<string>,
  from: string,
  spec: string,
  resolutions: Resolutions = new Map(),
): { k: "api" } | { k: "file"; file: string } | { k: "foreign" } | { k: "unloaded"; file: string } => {
  if (spec === "nocap-ts") return { k: "api" };
  // An import is whatever file the loader found for it. The checker itself looks nothing up.
  const found = resolutions.get(resolutionKey(from, spec));
  if (found !== undefined && files.has(found)) return { k: "file", file: found };
  if (!/^\.\.?(\/|$)/.test(spec)) return { k: "foreign" };
  const base = joinPath(from, spec);
  if (found !== undefined) return { k: "unloaded", file: found || base };
  const folder = /(^|\/)\.{0,2}$/.test(spec);
  for (const candidate of folder ? [base ? `${base}/index.ts` : "index.ts"] : [base, `${base}.ts`, `${base}/index.ts`]) if (files.has(candidate)) return { k: "file", file: candidate };
  return { k: "unloaded", file: base };
};

/** A tag is a name, optionally namespaced: `get`, `http/get`, `app.start`. */
const isTag = (s: string): boolean => /^[A-Za-z_$][A-Za-z0-9_$]*(?:[/.\-][A-Za-z0-9_$]+)*$/.test(s);
/** A field name must be one identifier: `x.a.b` would be ambiguous otherwise. `__proto__` is not stored as a field. */
const isField = (s: string): boolean => /^[\p{ID_Start}_$][\p{ID_Continue}$]*$/u.test(s) && s !== "__proto__";

export const bind = (sc: Scope, name: string, info: Local): Scope => {
  const out = new Map<string, Local>();
  for (const [k, val] of sc) {
    if (k === name || k.startsWith(name + ".")) continue;
    // Another value has the name of the array now, so an index into it is no longer one into this.
    const { counts, ...other } = val;
    out.set(k, counts && (counts.path === name || counts.path.startsWith(name + ".")) ? other : val);
  }
  out.set(name, info);
  return out;
};

/** Refuses a term that is nested too deeply for the passes that follow. */
const shallow = (term: Term, at: Span): Term => {
  let level: readonly Term[] = [term];
  for (let depth = 0; level.length > 0; depth++) {
    if (depth > MAX_NESTING) throw new Reject(tooDeep(at));
    level = level.flatMap(childrenOf);
  }
  return term;
};

/** What to do about an import that led to no TypeScript file. */
const loadHelp = (spec: string): readonly string[] =>
  spec.startsWith(".") && !spec.endsWith(".ts")
    ? [`name the file in full, as in \`./name.ts\`: Node adds no extension, and only TypeScript files are read`]
    : ["import from a relative path, or from a package that ships its TypeScript source"];

/** `"a" | "b"` */
export const isLiteralType = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && isLiteralTag(t.name);
/** `T | null` or `T | undefined` */
export const isMaybe = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && (t.name === MISSING.null || t.name === MISSING.undefined);
const mentionsAny = (t: Type, names: ReadonlySet<string>): boolean =>
  t.k === "tvar" ? names.has(t.name) : t.k === "data" ? t.args.some((a) => mentionsAny(a, names)) : t.k === "fn" ? [...t.params, t.result].some((p) => mentionsAny(p, names)) : false;
/** `value` as a `T | null`, for `of` that type. */
const some = (value: Term, of: Type & { k: "data" }, at: Span): Term => ({ k: "ctor", tag: `${of.name}.some`, fields: [["value", value]], at });

const IGNORED = "'ignored";

/** Evaluates `value`, drops it and goes on with `then`. What is already evaluated this way inside `value` is not repeated. */
const ignored = (value: Term, then: Term): Term =>
  value.k === "if" && value.else.k === "let" && value.else.name === IGNORED
    ? { k: "let", name: IGNORED, value: value.cond, body: ignored(value.then, then) }
    : { k: "let", name: IGNORED, value, body: then };

/** Removes local names, with the fields reached through them. */
const unbind = (sc: Scope, names: readonly string[]): Scope => new Map([...sc].filter(([k]) => !names.some((n) => k === n || k.startsWith(n + "."))));

/** The names a block declares itself. They are not visible after it. */
const constsOf = (stmts: readonly Stmt[]): string[] => stmts.flatMap((s) => (s.k === "const" || s.k === "let" ? [s.name] : s.k === "open" ? s.pattern.map((p) => p.name) : []));

/** Does every way through these statements end in `return`? Unsure is no. */
const returnsAlways = (stmts: readonly Stmt[]): boolean => {
  const last = stmts[stmts.length - 1];
  if (!last) return false;
  if (last.k === "return" || last.k === "throw") return true;
  if (last.k === "if") return last.else !== undefined && returnsAlways(last.then) && returnsAlways(last.else);
  if (last.k === "try") return returnsAlways(last.body) && returnsAlways(last.handler);
  return false;
};

/** The names that `acc.add(x);`, `x = ...;` and the like change, here and in the blocks inside. */
const changedIn = (stmts: readonly Stmt[]): ReadonlySet<string> => {
  const out = new Set<string>();
  const go = (ss: readonly Stmt[]): void => {
    for (const s of ss)
      if (s.k === "change" || s.k === "assign") out.add(s.target);
      else if (s.k === "try") {
        go(s.body);
        go(s.handler);
      } else if (s.k === "if") {
        go(s.then);
        if (s.else) go(s.else);
      } else if (s.k === "switch") {
        for (const c of s.cases) go(c.body);
        if (s.fallback) go(s.fallback.body);
      } else if (s.k === "for") go(s.body);
  };
  go(stmts);
  return out;
};

/**
 * Where a collection that is filled in is used other than through its own methods,
 * `[...acc]`, `return acc` or `for (const x of acc)`: anything else could keep the old
 * value, or see the new one, where the model would not. Inside an arrow function it may
 * not be used at all, as the function can run after the next change.
 */
/** Outside any arrow function, in one that an array method calls at once, or in one that may run later. */
type Where = 0 | 1 | 2;
const CALLBACKS = new Set(["map", "flatMap", "filter", "some", "every", "find", "findIndex", "reduce"]);
const looseUse = (stmts: readonly Stmt[], name: string, onlyInArrows = false): Span | null => {
  let found: Span | null = null;
  const at = (span: Span): void => {
    found ??= span;
  };
  const inside = (e: Expr & { k: "arrow" }, where: Where): void => {
    for (const p of e.params) {
      ex(p.init, 2);
      for (const f of p.pattern ?? []) ex(f.init, 2);
    }
    return Array.isArray(e.body) ? st(e.body as readonly Stmt[], where) : ex(e.body as Expr, where);
  };
  const ex = (e: Expr | undefined, inArrow: Where): void => {
    if (!e || found) return;
    switch (e.k) {
      case "id":
        if (e.name === name && (inArrow === 2 || !onlyInArrows)) at(e.at);
        return;
      case "member":
        if (e.obj.k === "id" && e.obj.name === name) return inArrow === 2 ? at(e.at) : undefined;
        return ex(e.obj, inArrow);
      case "array":
        for (const item of e.items)
          if (item.spread && item.e.k === "id" && item.e.name === name) {
            if (inArrow === 2) at(item.e.at);
          } else ex(item.e, inArrow);
        return;
      case "arrow":
        return inside(e, 2);
      case "unary":
        return ex(e.arg, inArrow);
      case "binary":
        ex(e.l, inArrow);
        return ex(e.r, inArrow);
      case "cond":
        ex(e.c, inArrow);
        ex(e.t, inArrow);
        return ex(e.e, inArrow);
      case "call": {
        ex(e.fn, inArrow);
        // A `let` may be read in a function that an array method calls at once and keeps not.
        const now = onlyInArrows && e.fn.k === "member" && CALLBACKS.has(e.fn.name);
        return e.args.forEach((a) => (now && a.k === "arrow" ? inside(a, inArrow === 2 ? 2 : 1) : ex(a, inArrow)));
      }
      case "new":
        return e.args.forEach((a) => ex(a, inArrow));
      case "template":
        return e.values.forEach((v) => ex(v, inArrow));
      case "object":
        return e.props.forEach((p) => ex(p.value, inArrow));
      case "index":
        ex(e.obj, inArrow);
        return ex(e.index, inArrow);
      case "chain":
      case "as":
      case "nonnull":
        return ex(e.e, inArrow);
      default:
        return;
    }
  };
  const st = (ss: readonly Stmt[], inArrow: Where): void => {
    for (const s of ss) {
      if (found) return;
      switch (s.k) {
        case "const":
          ex(s.init, inArrow);
          break;
        case "let":
          ex(s.init, inArrow);
          break;
        case "assign":
          if (s.target === name && inArrow !== 0) at(s.at);
          ex(s.value, inArrow);
          break;
        case "try":
          st(s.body, inArrow);
          st(s.handler, inArrow);
          break;
        case "throw":
          s.parts.forEach((p) => ex(p, inArrow));
          break;
        case "open":
          ex(s.init, inArrow);
          for (const f of s.pattern) ex(f.init, inArrow);
          break;
        case "return":
          // Nothing changes it once the function returns.
          if (inArrow || onlyInArrows) ex(s.value, inArrow);
          break;
        case "if":
          ex(s.cond, inArrow);
          st(s.then, inArrow);
          if (s.else) st(s.else, inArrow);
          break;
        case "switch":
          ex(s.subject, inArrow);
          for (const c of s.cases) {
            c.tests.forEach((t) => ex(t, inArrow));
            st(c.body, inArrow);
          }
          if (s.fallback) st(s.fallback.body, inArrow);
          break;
        case "for":
          // Going through a set while adding to it would go through what is added too.
          if (s.of.k === "id" && s.of.name === name) {
            if (inArrow === 2 || changedIn(s.body).has(name)) at(s.of.at);
          } else ex(s.of, inArrow);
          for (const f of s.pattern ?? []) ex(f.init, inArrow);
          st(s.body, inArrow);
          break;
        case "change":
          if (s.target === name && inArrow !== 0) at(s.at);
          s.args.forEach((a) => ex(a, inArrow));
          break;
        default:
          break;
      }
    }
  };
  st(stmts, 0);
  return found;
};

const T: Type = { k: "tvar", name: "T" };
const UNDEFINED_T: Type = { k: "data", name: MISSING.undefined, args: [T] };
const local = (name: string): Term => ({ k: "var", name });
/** Goes through an array, and gives `undefined` at its end. These cannot be written in the subset, as `T | undefined` is not read for a type parameter. */
const search = (name: string, extra: readonly Param[], found: Term, next: readonly Term[]): Def => ({
  name: `${ARRAYS}:${name}`,
  tparams: ["T"],
  params: [{ name: "xs", type: tList(T) }, ...extra],
  result: UNDEFINED_T,
  body: {
    k: "match",
    scrut: local("xs"),
    arms: [
      { tag: NIL, binders: [], body: { k: "ctor", tag: MISSING.undefined, fields: [] } },
      { tag: CONS, binders: [["head", "head"], ["tail", "tail"]], body: { k: "if", cond: found, then: { k: "ctor", tag: `${MISSING.undefined}.some`, fields: [["value", local("head")]] }, else: { k: "app", fn: { k: "ref", name: `${ARRAYS}:${name}` }, args: [local("tail"), ...next] } } },
    ],
  },
});
const ONE: Term = { k: "num", v: 1 };
const SEARCHES: Readonly<Record<string, Def>> = {
  find: search("find", [{ name: "f", type: { k: "fn", params: [T], result: tBool } }], { k: "app", fn: local("f"), args: [local("head")] }, [local("f")]),
  findAt: search("findAt", [{ name: "f", type: { k: "fn", params: [T, tNum], result: tBool } }, { name: "i", type: tNum }], { k: "app", fn: local("f"), args: [local("head"), local("i")] }, [local("f"), { k: "prim", op: "fadd", args: [local("i"), ONE] }]),
  /** An index that is negative, not whole or past the end never comes down to 0 before the array ends. */
  at: search("at", [{ name: "i", type: tNum }], { k: "prim", op: "feq", args: [local("i"), { k: "num", v: 0 }] }, [{ k: "prim", op: "fsub", args: [local("i"), ONE] }]),
};

/** The type parameters that a type mentions. */
const tvarsIn = (t: Type): readonly string[] => (t.k === "tvar" ? [t.name] : t.k === "data" ? t.args.flatMap(tvarsIn) : t.k === "fn" ? [...t.params, t.result].flatMap(tvarsIn) : []);

/** The array methods that the text of a proof uses, so that they are there when it is checked. */
const methodsIn = (e: unknown): readonly string[] => {
  if (typeof e !== "object" || e === null) return [];
  const node = e as { readonly k?: string; readonly name?: string };
  return [...(node.k === "member" && node.name !== undefined ? [node.name] : []), ...Object.values(e).flatMap(methodsIn)];
};

/** The smallest value of a type that is found in so many steps, if there is one. */
const someValue = (prog: Program, t: Type, steps: number): Term | null => {
  switch (t.k) {
    case "bool":
      return FALSE;
    case "int":
      return { k: "int", v: 0n };
    case "num":
      return { k: "num", v: 0 };
    case "str":
      return { k: "str", v: "" };
    case "data": {
      if (t.name === LIST) return { k: "ctor", tag: NIL, fields: [] };
      const decl = prog.datas.get(t.name);
      for (const ctor of steps > 0 ? (decl?.ctors ?? []) : []) {
        const fields = ctorFields(decl!, ctor, t.args).map((f) => [f.name, someValue(prog, f.type, steps - 1)] as const);
        if (fields.every((f): f is readonly [string, Term] => f[1] !== null)) return { k: "let", name: "'some", type: t, value: { k: "ctor", tag: ctor.tag, fields }, body: { k: "var", name: "'some" } };
      }
      return null;
    }
    default:
      return null;
  }
};

let arrayProgram: Program | undefined;
/** The definitions of the array methods, read once. They are the same for every program. */
const arrays = (): Program => (arrayProgram ??= elaborate([parseModule(ARRAYS, ARRAY_SOURCE)]).prog);
let setProgram: Program | undefined;
/** The definitions behind sets and maps, read once. */
const sets = (): Program => (setProgram ??= elaborate([parseModule(SETS, SET_SOURCE)]).prog);

/** A set or a map: its fields are not the fields of an object, and only its own methods read them. */
export const isCollection = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && (t.name === SET || t.name === MAP);
/** The function that a `for` loop is read as. No name in a program has a quote in it. */
const isLoop = (key: string): boolean => key.includes(":'loop");
/** A tuple: an array of a fixed length, with a type for each element. */
export const isTuple = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && isTupleName(t.name);
/** Data that is no object of the program: its fields are nothing a source can read as fields. */
const isBuiltin = (t: Type | undefined): t is Type & { k: "data" } => isCollection(t) || isTuple(t) || isIterable(t) || isUrl(t);
export const isUrl = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && t.name === URL_TYPE;
export const isIterable = (t: Type | undefined): t is Type & { k: "data" } => t?.k === "data" && t.name === ITERABLE;
/** Whether a type mentions `Iterable`, which a law cannot hold for: a real one may never end, or change as it is read. */
const mentionsIterable = (t: Type): boolean => (t.k === "data" ? t.name === ITERABLE || t.args.some(mentionsIterable) : t.k === "fn" ? [...t.params, t.result].some(mentionsIterable) : false);
/** The names of their fields, which no source can write. */
const ITEMS = "'items";
const KEYS = "'keys";
const VALUES = "'values";

export const elaborate = (modules: readonly Module[], resolutions: Resolutions = new Map()): Elaborated => {
  const files = new Set(modules.map((m) => m.file));
  const apiFiles = new Set(modules.filter((m) => m.api).map((m) => m.file));
  const strangers: Diagnostic[] = [];
  const scopes = new Map<string, ModuleScope>();
  const rejected = new Map<string, Diagnostic>();
  const rejectedTypes = new Map<string, Diagnostic>();
  /** The types of the opaque functions that are used, by name. */
  const opaqueTypes = new Map<string, FnType>();
  /** The functions of the program that are opaque, by their global name. */
  const declaredOpaque = new Map<string, OpaqueSource>();
  const opaqueName = (ref: string): string | null => (isOpaque(ref) ? ref : declaredOpaque.has(ref) ? `@${ref}` : null);
  const datas = new Map<string, DataDecl>();
  const defs = new Map<string, Def>();

  // ---- pass 1: names ------------------------------------------------------

  for (const m of modules) {
    const own = new Map<string, Decl>();
    const ownTypes = new Map<string, Decl & { k: "type" }>();
    for (const d of m.decls) {
      if (d.k === "const") own.set(d.name, d);
      else if (d.k === "type") ownTypes.set(d.name, d);
      else if (d.k === "bad") {
        for (const name of new Set([...(d.name !== undefined ? [d.name] : []), ...d.binds])) {
          if (!own.has(name)) own.set(name, d);
          rejected.set(keyOf(m.file, name), d.diag);
          rejectedTypes.set(keyOf(m.file, name), d.diag);
        }
      }
    }
    // Code outside the subset can give a function, or `Math`, another meaning than the one read here.
    for (const d of m.decls) {
      if (d.k !== "bad") continue;
      for (const name of d.changes) {
        const changed = own.get(name);
        if (name === "Math" ? changed !== undefined : changed?.k !== "const" || !changed.hoisted) continue;
        if (!changed) own.set(name, d);
        rejected.set(keyOf(m.file, name), { code: "S0135", title: `\`${name}\` may be changed by code outside the verifiable subset`, at: d.at, label: "this code assigns to it, or passes it on", notes: [], help: [name === "Math" ? "use only `Math.name(...)` in this module" : `declare it as \`const ${name} = (...) => ...\`, which cannot be assigned to`] });
      }
      for (const name of d.casts)
        if (own.get(name)?.k === "const" && !rejected.has(keyOf(m.file, name)))
          rejected.set(keyOf(m.file, name), { code: "S0135", title: `\`${name}\` may be changed by code outside the verifiable subset`, at: d.at, label: `this code uses it under another type, which takes away what protects it`, notes: [], help: [`use \`${name}\` there without \`as\``] });
    }
    scopes.set(m.file, { file: m.file, values: new Map(), types: new Map(), own, ownTypes });
  }

  for (const m of modules) {
    const scope = scopes.get(m.file)!;
    const values = scope.values as Map<string, Binding>;
    const types = scope.types as Map<string, TypeBinding>;
    for (const [name] of scope.own) values.set(name, { k: "def", key: keyOf(m.file, name) });
    for (const [name] of scope.ownTypes) types.set(name, { k: "alias", file: m.file, name });
    for (const d of m.decls) {
      if (d.k !== "import") continue;
      const target = resolveImport(files, m.file, d.from, resolutions);
      if (target.k === "file" && !apiFiles.has(target.file) && hasApiName(target.file) && d.names.some((n) => ["law", "axiom", "prove"].includes(n.name)))
        strangers.push({ code: "L0113", title: `\`${d.from}\` is not the nocap-ts that this verifier knows`, at: d.at, label: "its `law` and `prove` mean nothing here, so no law in this file is read", notes: [], help: ['import from `"nocap-ts"`, or copy `lib/nocap-ts.ts` of this version'] });
      if (target.k === "api" || (target.k === "file" && apiFiles.has(target.file))) {
        for (const n of d.names) if (!n.typeOnly) values.set(n.as, API_NAMES.has(n.name) ? { k: "api", name: n.name } : { k: "missing", from: d.from, name: n.name });
        if (d.star) values.set(d.star, { k: "api-ns" });
        continue;
      }
      if (target.k !== "file") {
        const from = target.k === "unloaded" ? target.file : d.from;
        for (const n of d.names) {
          if (!n.typeOnly) values.set(n.as, { k: "foreign", from, spec: d.from });
          types.set(n.as, { k: "foreign", from, spec: d.from });
        }
        if (d.star) values.set(d.star, { k: "foreign", from, spec: d.from });
        continue;
      }
      const other = scopes.get(target.file)!;
      if (d.star) values.set(d.star, { k: "ns", file: target.file });
      for (const n of d.names) {
        const value = other.own.get(n.name);
        const type = other.ownTypes.get(n.name);
        const exported = (x: Decl | undefined): boolean => x !== undefined && (x.k === "bad" || ((x.k === "const" || x.k === "type") && x.exported));
        if (exported(value) && !n.typeOnly) values.set(n.as, { k: "def", key: keyOf(target.file, n.name) });
        if (exported(type)) types.set(n.as, { k: "alias", file: target.file, name: n.name });
        if (!exported(value) && !exported(type)) {
          if (!n.typeOnly) values.set(n.as, { k: "missing", from: d.from, name: n.name });
          types.set(n.as, { k: "missing", from: d.from, name: n.name });
        }
      }
    }
  }

  // ---- types --------------------------------------------------------------

  /** The declaration a type name refers to from a file, if it is a type alias of a loaded module. */
  const aliasFor = (file: string, name: string): { file: string; decl: Decl & { k: "type" } } | null => {
    const binding = scopes.get(file)!.types.get(name);
    if (binding?.k !== "alias") return null;
    const decl = scopes.get(binding.file)!.ownTypes.get(binding.name);
    return decl ? { file: binding.file, decl } : null;
  };

  /** The name of a type that TypeScript brings along, when the module has none of its own by that name. */
  const utility = (file: string, t: TypeExpr): { name: string; args: readonly TypeExpr[]; at: Span } | null =>
    t.k === "name" && Object.hasOwn(UTILITIES, t.name) && t.args.length === UTILITIES[t.name] && !scopes.get(file)!.types.has(t.name) && !rejectedTypes.has(keyOf(file, t.name)) ? t : null;

  /** `Readonly<T>` holds the same values as `T`. Only `isMutable` asks whether they can be changed. */
  const bare = (file: string, t: TypeExpr): TypeExpr => {
    if (t.k === "schema")
      try {
        return bare(file, schemaType(file, t));
      } catch (e) {
        // `resolveType` finds the same again, and says so.
        if (!(e instanceof Reject)) throw e;
        return t;
      }
    const u = utility(file, t);
    return u?.name === "Readonly" ? bare(file, u.args[0]!) : t;
  };

  /**
   * The type of the values that a schema of zod gives. Read are the builders
   * below; what only checks a value, such as `min`, leaves its type as it is.
   */
  const schemaType = (file: string, te: TypeExpr & { k: "schema" }): TypeExpr => {
    const no = (at: Span, what: string): never => reject("S0125", at, `this part of the schema is outside the verifiable subset`, what, ["declare the type by hand, and check that the schema agrees: `satisfies z.ZodType<T>`"]);
    const isZod = (where: string, name: string): boolean => {
      const b = scopes.get(where)!.values.get(name) ?? scopes.get(where)!.types.get(name);
      return b?.k === "foreign" && /^zod(\/v[34])?$/.test(b.spec);
    };
    if (!isZod(file, te.lib)) return reject("S0125", te.at, "qualified type names are outside the verifiable subset", `\`${te.lib}\` is not zod`);
    const named = (name: string): TypeExpr => ({ k: "name", name, args: [], at: te.at });
    const strings = (values: readonly string[]): TypeExpr => ({ k: "union", members: values.map((value) => ({ k: "strlit", value, at: te.at })), at: te.at });
    type Read = { readonly type: TypeExpr; readonly optional: boolean };
    const plainly = (type: TypeExpr): Read => ({ type, optional: false });
    const maybe = (r: Read, which: string): TypeExpr => ({ k: "union", members: [r.type, named(which)], at: te.at });
    const read = (where: string, e: Expr, depth: number): Read => {
      if (depth > 60) return no(e.at, "it is nested too deeply, or made of itself");
      const on = (x: Expr): Read => read(where, x, depth + 1);
      if (e.k === "id") {
        const from = constant(where, e.name);
        return from ? read(from.file, from.init, depth + 1) : no(e.at, `\`${e.name}\` is not a constant that can be read`);
      }
      if (e.k !== "call" || e.fn.k !== "member") return no(e.at, "it is not a builder of zod");
      const { name, obj } = e.fn;
      const [first, second] = e.args;
      const texts = (x: Expr | undefined): readonly string[] => {
        const list = x?.k === "id" ? constant(where, x.name)?.init : x?.k === "as" ? x.e : x;
        return list?.k === "array" && list.items.length > 0 && list.items.every((i) => !i.spread && i.e.k === "str") ? list.items.map((i) => (i.e as Expr & { k: "str" }).v) : no(e.at, "the strings are not written out");
      };
      const fields = (x: Expr | undefined): FieldExpr[] =>
        x?.k === "object" && !x.props.some((p) => p.spread) ? x.props.map((p) => ({ name: p.name, ...on(p.value), readonly: false, from: where, at: te.at })) : no(e.at, "the fields are not written out");
      if (obj.k === "id" && isZod(where, obj.name)) {
        switch (name) {
          case "string":
          case "number":
          case "boolean":
          case "bigint":
            return plainly(named(name));
          case "email":
          case "url":
          case "uuid":
            return plainly(named("string"));
          case "int":
            return plainly(named("number"));
          case "enum":
            return plainly(strings(texts(first)));
          case "literal":
            return first?.k === "str" ? plainly({ k: "strlit", value: first.v, at: te.at }) : first?.k === "bool" ? plainly({ k: "boollit", value: first.v, at: te.at }) : no(e.at, "only a string or a boolean is read as a literal");
          case "array":
            return first ? plainly({ k: "array", elem: whole(on(first)), readonly: false, at: te.at }) : no(e.at, "an array of what?");
          case "object":
          case "strictObject":
            return plainly({ k: "object", fields: fields(first), at: te.at });
          case "union":
          case "discriminatedUnion": {
            const list = name === "union" ? first : second;
            return list?.k === "array" && !list.items.some((i) => i.spread) ? plainly({ k: "union", members: list.items.map((i) => whole(on(i.e))), at: te.at }) : no(e.at, "the members are not written out");
          }
          default:
            return no(e.at, `\`z.${name}\` is not read`);
        }
      }
      const inner = on(obj);
      const object = inner.type.k === "object" ? inner.type : null;
      switch (name) {
        case "optional":
          return { type: inner.type, optional: true };
        case "nullable":
          return { ...inner, type: maybe(inner, "null") };
        case "nullish":
          return { type: maybe(inner, "null"), optional: true };
        case "default":
          return { type: inner.type, optional: te.input };
        case "extend":
          return object ? plainly({ ...object, fields: [...object.fields.filter((f) => !fields(first).some((g) => g.name === f.name)), ...fields(first)] }) : no(e.at, "only an object is extended");
        case "partial":
          return object && e.args.length === 0 ? plainly({ ...object, fields: object.fields.map((f) => ({ ...f, optional: true })) }) : no(e.at, "`partial` is read without arguments");
        case "pick":
        case "omit": {
          const named = first?.k === "object" ? first.props.map((p) => p.name) : no(e.at, "the fields are not written out");
          return object ? plainly({ ...object, fields: object.fields.filter((f) => named.includes(f.name) === (name === "pick")) }) : no(e.at, "only an object has fields to choose from");
        }
        // These say which values there are, and not what type they have.
        case "min": case "max": case "length": case "nonempty": case "regex": case "email": case "url": case "uuid": case "describe": case "meta": case "int": case "positive":
        case "nonnegative": case "negative": case "gt": case "gte": case "lt": case "lte": case "finite": case "safe": case "trim": case "toLowerCase": case "startsWith": case "endsWith":
        case "includes": case "strict": case "refine": case "superRefine": case "readonly": case "multipleOf": case "datetime": case "date":
          return name === "nonempty" && inner.type.k === "array" ? no(e.at, "the type of an array that is not empty is not read") : inner;
        default:
          return no(e.at, `\`.${name}()\` is not read`);
      }
    };
    const whole = (r: Read): TypeExpr => (r.optional ? maybe(r, "undefined") : r.type);
    const from = constant(file, te.name);
    return from ? whole(read(from.file, from.init, 0)) : no(te.at, `\`${te.name}\` is not a constant that can be read`);
  };

  /** Does an alias declare data: an object type, or a union of object types and of other such unions? */
  const isDataShape = (file: string, written: TypeExpr, tparams: readonly string[], seen: ReadonlySet<string> = new Set()): boolean => {
    const t = bare(file, written);
    if (t.k === "object") return true;
    // What these are made of is looked at when the type is built, with a reason when it cannot be.
    if (t.k === "both" || (utility(file, t) && t.k === "name" && !OF_ANY.has(t.name))) return true;
    if (t.k !== "union") return false;
    return t.members.every((written) => {
      const m = bare(file, written);
      if (m.k === "object" || m.k === "both" || (utility(file, m) && m.k === "name" && !OF_ANY.has(m.name))) return true;
      if (m.k !== "name") return false;
      // A type parameter hides an alias of the same name. `buildData` says why it cannot be a member.
      if (tparams.includes(m.name)) return true;
      const target = aliasFor(file, m.name);
      if (!target) return false;
      const key = keyOf(target.file, target.decl.name);
      return !seen.has(key) && isDataShape(target.file, target.decl.type, target.decl.tparams, new Set([...seen, key]));
    });
  };

  type ObjectExpr = TypeExpr & { readonly k: "object" };
  /** One of the object types that a type is made of, and where it is written. `key` names the declaration it comes from. */
  type Shape = { readonly file: string; readonly key: string | null; readonly object: ObjectExpr };

  const fieldsIn = (s: Shape): readonly FieldExpr[] => s.object.fields.map((f) => (f.from === undefined && s.file !== "" ? { ...f, from: s.file } : f));
  const objectOf = (fields: readonly FieldExpr[], at: Span, file: string): Shape => ({ file, key: null, object: { k: "object", fields, at } });

  /**
   * `Exclude<Sender, { kind: "system" }>`: the cases of a union of objects without those
   * that the second type names by the field that tells them apart, or with only those
   * for `Extract`. TypeScript leaves out a case that can be given for the second type,
   * which a case is when that field has one of the values it names.
   */
  const casesKept = (file: string, how: "Exclude" | "Extract", of: TypeExpr, named: TypeExpr, seen: ReadonlySet<string>): readonly Shape[] | null => {
    const shapes = shapesOf(file, of, seen);
    if (!shapes) return null;
    const no = (): never =>
      reject("S0125", named.at, `\`${how}\` on a union of objects is read when the second type names cases by the field that tells them apart`, undefined, ['write it as `{ kind: "a" }`, or `{ kind: "a" } | { kind: "b" }`']);
    /** The value of a field that is one literal, or null. */
    const valuesOf = (f: FieldExpr, where: string): readonly (string | boolean)[] | null => {
      if (f.optional) return null;
      if (f.type.k === "boollit") return [f.type.value];
      try {
        return stringsOf(resolveType(f.from ?? where, f.type, new Set()));
      } catch (e) {
        if (!(e instanceof Reject)) throw e;
        return null;
      }
    };
    const names = shapesOf(file, named, seen) ?? no();
    const field = fieldsIn(names[0] ?? no())[0]?.name ?? no();
    const values = names.flatMap((n) => {
      const fields = fieldsIn(n);
      if (fields.length !== 1 || fields[0]!.name !== field) return no();
      return valuesOf(fields[0]!, n.file) ?? no();
    });
    return shapes.filter((shape) => {
      const own = fieldsIn(shape).find((f) => f.name === field);
      const value = own ? valuesOf(own, shape.file) : null;
      if (value?.length !== 1) return no();
      return values.includes(value[0]!) === (how === "Extract");
    });
  };

  /**
   * The object types that a type is made of, with `A & B`, `Pick` and the like
   * worked out. Null when it is not made of object types.
   */
  const shapesOf = (file: string, written: TypeExpr, seen: ReadonlySet<string> = new Set()): readonly Shape[] | null => {
    const t = bare(file, written);
    const each = (te: TypeExpr, where = file): readonly Shape[] => shapesOf(where, te, seen) ?? reject("S0125", te.at, "this is not an object type that the verifier can read", "it is put together with one here");
    switch (t.k) {
      case "object": {
        if (!t.parents) return [{ file, key: null, object: t }];
        let fields: FieldExpr[] = [];
        for (const parent of t.parents) {
          const shapes = each(parent);
          if (shapes.length !== 1) return reject("S0125", parent.at, "an interface cannot extend a union");
          fields = merged(fields, fieldsIn(shapes[0]!), parent.at);
        }
        const own = new Set(t.fields.map((f) => f.name));
        return [objectOf([...fields.filter((f) => !own.has(f.name)), ...t.fields.map((f) => ({ ...f, from: f.from ?? file }))], t.at, file)];
      }
      case "union": {
        const out: Shape[] = [];
        for (const m of t.members) {
          const shapes = shapesOf(file, m, seen);
          if (!shapes) return null;
          out.push(...shapes);
        }
        return out;
      }
      case "both": {
        let out: readonly Shape[] = [objectOf([], t.at, file)];
        for (const m of t.members) {
          const right = each(m);
          if (out.length * right.length > MAX_CASES) return reject("S0125", t.at, "this type has too many cases");
          out = out.flatMap((a) => right.map((b) => objectOf(merged(fieldsIn(a), fieldsIn(b), m.at), t.at, file)));
        }
        return out;
      }
      case "name": {
        const u = utility(file, t);
        if (u && (u.name === "Exclude" || u.name === "Extract")) return casesKept(file, u.name, u.args[0]!, u.args[1]!, seen);
        if (u && OF_ANY.has(u.name)) return null;
        if (u) {
          if (u.name === "Record") {
            const keys = stringsOf(resolveType(file, u.args[0]!, new Set()));
            if (!keys) return reject("S0125", t.at, "a `Record` is only read when its keys are string literals", "with any string as a key, a value may not be there", ['write out the keys: `Record<"a" | "b", T>`, or use an array']);
            return [objectOf(keys.map((name) => ({ name, type: u.args[1]!, readonly: false, optional: false, from: file, at: t.at })), t.at, file)];
          }
          const shapes = each(u.args[0]!);
          const named = u.args[1] ? stringsOf(resolveType(file, u.args[1], new Set())) : null;
          if (u.args[1] && !named) return reject("S0125", u.args[1].at, `\`${u.name}\` takes the names of fields, as string literals`);
          return shapes.map((s) => {
            const fields = fieldsIn(s);
            if (u.name === "Pick" || u.name === "Omit") {
              const missing = u.name === "Pick" ? named!.find((n) => !fields.some((f) => f.name === n)) : undefined;
              if (missing !== undefined) return reject("S0125", t.at, `there is no field \`${missing}\` to pick`);
              return objectOf(fields.filter((f) => named!.includes(f.name) === (u.name === "Pick")), t.at, file);
            }
            return objectOf(fields.map((f) => ({ ...f, optional: u.name === "Partial" })), t.at, file);
          });
        }
        const target = aliasFor(file, t.name);
        if (!target || t.args.length || target.decl.tparams.length) return null;
        const key = keyOf(target.file, target.decl.name);
        if (rejectedTypes.has(key)) throw new Reject(rejectedTypes.get(key)!);
        if (seen.has(key)) return reject("S0125", t.at, `the type \`${t.name}\` is made of itself`);
        const inner = shapesOf(target.file, target.decl.type, new Set([...seen, key]));
        return inner && inner.map((s) => (s.key === null ? { ...s, key } : s));
      }
      default:
        return null;
    }
  };

  /** The fields of `A & B`. One that both have must be written the same way in both. */
  const merged = (a: readonly FieldExpr[], b: readonly FieldExpr[], at: Span): FieldExpr[] => {
    const out = [...a];
    for (const f of b) {
      const index = out.findIndex((x) => x.name === f.name);
      if (index < 0) out.push(f);
      else if (typeKey(fieldType(out[index]!, new Set())) !== typeKey(fieldType(f, new Set())) || out[index]!.optional !== f.optional)
        return reject("S0125", at, `the field \`${f.name}\` has another type in each of the types that are joined here`, undefined, ["leave it out of one of them with `Omit`"]);
    }
    return out;
  };

  const fieldType = (f: FieldExpr, tvars: ReadonlySet<string>, file = f.from ?? ""): Type => {
    const type = resolveType(f.from ?? file, f.type, tvars);
    return f.optional ? orMissing("undefined", type, f.at) : type;
  };

  /** What a field holds if its type is one string or one boolean. Only such a field can tell cases apart. */
  const literalIn = (f: FieldExpr | undefined): string | boolean | undefined => (f && !f.optional && (f.type.k === "strlit" || f.type.k === "boollit") ? f.type.value : undefined);

  /** The strings that a field can hold, or the one boolean, when its type lists them. A field with several stands for a case for each. */
  const literalsIn = (f: FieldExpr | undefined): readonly (string | boolean)[] | undefined => {
    const one = literalIn(f);
    if (one !== undefined) return [one];
    if (!f || f.optional) return undefined;
    if (f.type.k === "union") return f.type.members.every((m) => m.k === "strlit") ? f.type.members.map((m) => (m as TypeExpr & { k: "strlit" }).value) : undefined;
    if (f.type.k !== "name" && f.type.k !== "indexed") return undefined;
    try {
      return stringsOf(resolveType(f.from ?? "", f.type, new Set())) ?? undefined;
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
      return undefined;
    }
  };
  /** One object type for each string that the field can hold. */
  const oneEach = (s: Shape, told: string | null): readonly Shape[] => {
    const values = told === null ? undefined : literalsIn(fieldsIn(s).find((f) => f.name === told));
    if (!values || values.length < 2) return [s];
    return values.map((value) => ({ ...s, object: { ...s.object, fields: s.object.fields.map((f) => (f.name === told ? { ...f, type: { k: "strlit", value: value as string, at: f.at } as const } : f)) } }));
  };

  /**
   * The field that tells the cases of a union apart: one that holds another
   * literal in each. `tag` goes first, then the order in which they are written.
   */
  const discriminantOf = (shapes: readonly Shape[], prefer: ReadonlySet<string>): string | null => {
    const objects = [...new Map(shapes.map((s) => [s.object, s] as const)).values()];
    const fits = (objects[0]?.object.fields ?? []).map((f) => f.name).filter((name) => {
      const values = objects.map((s) => literalsIn(fieldsIn(s).find((f) => f.name === name)));
      if (values.some((x) => x === undefined)) return false;
      const all = values.flatMap((x) => x!);
      return all.length <= MAX_CASES && new Set(all).size === all.length;
    });
    // One with a single string in each case says it best.
    const single = (name: string): number => (objects.every((s) => literalIn(s.object.fields.find((f) => f.name === name)) !== undefined) ? 0 : 1);
    fits.sort((a, b) => single(a) - single(b));
    return fits.find((n) => prefer.has(n)) ?? (fits.includes("tag") ? "tag" : (fits[0] ?? null));
  };

  /** For a declared type that is a member of a union: the field that the union tells it apart by. */
  const toldBy = new Map<string, string>();

  /** The type of some strings: one case each, in a fixed order, so that the same strings always make the same type. */
  const literals = (values: Iterable<string>): Type => {
    const tags = [...new Set(values)].map(literalTag).sort();
    const name = tags.join(" | ");
    if (!datas.has(name)) datas.set(name, { name, tparams: [], ctors: tags.map((tag) => ({ tag, fields: [] })) });
    return { k: "data", name, args: [] };
  };
  /** The strings of a type made of string literals. */
  const stringsOf = (t: Type): readonly string[] | null => (isLiteralType(t) ? datas.get(t.name)!.ctors.map((c) => plainTag(c.tag)) : null);

  /**
   * An object type that is written where it is used. Two that have the same
   * cases and fields are one type, as they are to TypeScript.
   */
  const anonymous = (ctors: readonly Ctor[]): Type => {
    const sorted = ctors.map((c) => ({ tag: c.tag, fields: [...c.fields].sort((a, b) => (a.name < b.name ? -1 : 1)) }));
    const key = sorted.map((c) => `${JSON.stringify(c.tag)}{${c.fields.map((f) => `${f.name}:${typeKey(f.type)}`).join(",")}}`).join("|");
    const tparams = [...new Set(sorted.flatMap((c) => c.fields.flatMap((f) => tvarsIn(f.type))))].sort();
    let name = shapeNames.get(key);
    if (name === undefined) {
      const text = sorted.map((c) => {
        const own = caseOf(c.tag);
        const parts = [...(c.tag === "" ? [] : [`${own.field}: ${JSON.stringify(own.value)}`]), ...c.fields.map((f) => `${f.name}: ${showType(f.type)}`)];
        return parts.length ? `{ ${parts.join("; ")} }` : "{}";
      }).join(" | ");
      // Types of the same name from two files look the same when printed.
      name = text;
      for (let i = 2; datas.has(name); i++) name = `${text} (${i})`;
      shapeNames.set(key, name);
      datas.set(name, { name, tparams, ctors: sorted });
    }
    return { k: "data", name, args: tparams.map((t) => ({ k: "tvar", name: t }) as Type) };
  };
  const shapeNames = new Map<string, string>();

  /** `base | null`, or `base | undefined`. */
  const orMissing = (which: keyof typeof MISSING, base: Type, at: Span): Type => {
    const name = MISSING[which];
    if (base.k === "data" && base.name === name) return base;
    // `undefined` goes around `null`, however they are written.
    if (which === "null" && base.k === "data" && base.name === MISSING.undefined) return orMissing("undefined", orMissing("null", base.args[0]!, at), at);
    if (base.k === "tvar")
      return reject("S0138", at, `\`${base.name} | ${which}\` is outside the verifiable subset`, `\`${base.name}\` is a type parameter, and may have \`${which}\` in it already`, ["state it for a concrete type, or use a tagged union"]);
    if (hasFn(base)) return reject("S0138", at, `a function that may be \`${which}\` is outside the verifiable subset`);
    declareMissing(which);
    return { k: "data", name, args: [base] };
  };
  const declareMissing = (which: keyof typeof MISSING): void => {
    const name = MISSING[which];
    if (!datas.has(name)) datas.set(name, { name, tparams: ["T"], ctors: [{ tag: name, fields: [] }, { tag: `${name}.some`, fields: [{ name: "value", type: { k: "tvar", name: "T" } }] }] });
  };

  /** `ReadonlySet<elem>`. What it holds has to be compared by value. */
  /** Does a value of this type hold a `URL`, also in a field? */
  const mentionsUrl = (t: Type, seen: ReadonlySet<string> = new Set()): boolean => {
    if (t.k === "fn") return [...t.params, t.result].some((x) => mentionsUrl(x, seen));
    if (t.k !== "data") return false;
    if (t.name === URL_TYPE) return true;
    if (t.args.some((x) => mentionsUrl(x, seen))) return true;
    if (seen.has(t.name)) return false;
    const more = new Set([...seen, t.name]);
    return (datas.get(t.name)?.ctors ?? []).some((c) => c.fields.some((f) => mentionsUrl(f.type, more)));
  };
  const urlType = (): Type => {
    if (!datas.has(URL_TYPE)) datas.set(URL_TYPE, URL_DECL);
    return { k: "data", name: URL_TYPE, args: [] };
  };
  const setType = (elem: Type, at: Span): Type => {
    held(elem, at, "set");
    if (!datas.has(SET)) datas.set(SET, { name: SET, tparams: ["T"], ctors: [{ tag: SET, fields: [{ name: ITEMS, type: tList(T) }] }] });
    return { k: "data", name: SET, args: [elem] };
  };
  /** `ReadonlyMap<key, value>`. Its keys are compared by value; its values can be anything. */
  const mapType = (key: Type, value: Type, at: Span): Type => {
    held(key, at, "map");
    if (!datas.has(MAP)) datas.set(MAP, { name: MAP, tparams: ["K", "V"], ctors: [{ tag: MAP, fields: [{ name: KEYS, type: tList({ k: "tvar", name: "K" }) }, { name: VALUES, type: tList({ k: "tvar", name: "V" }) }] }] });
    return { k: "data", name: MAP, args: [key, value] };
  };
  /** `readonly [A, B, ...]`. */
  const tupleType = (elems: readonly Type[]): Type => {
    const name = tupleName(elems.length);
    if (!datas.has(name)) {
      const tparams = elems.map((_, i) => `T${i}`);
      datas.set(name, { name, tparams, ctors: [{ tag: name, fields: tparams.map((t, i) => ({ name: String(i), type: { k: "tvar", name: t } as Type })) }] });
    }
    return { k: "data", name, args: elems };
  };
  /** Sets and maps tell objects apart by identity, and numbers by SameValueZero, which is read. */
  const held = (t: Type, at: Span, what: "set" | "map"): void => {
    if (t.k === "str" || t.k === "int" || t.k === "bool" || t.k === "num" || isLiteralType(t)) return;
    const of = what === "set" ? "what a set holds" : "the keys of a map";
    reject("S0125", at, `${of} must be strings, numbers, bigints or booleans`, t.k === "tvar" ? `\`${t.name}\` could be an object, which a ${what} tells apart from an equal one` : `a ${what} tells objects apart by identity, not by what they hold`, ["keep something that stands for each instead, such as its id"]);
  };

  /** A union that is not one of declared objects: of string literals, or of one type with `null` or `undefined`. */
  const resolveUnion = (file: string, te: TypeExpr & { k: "union" }, resolve: (t: TypeExpr) => Type, tvars: ReadonlySet<string>): Type => {
    const strings: string[] = [];
    const missing = new Set<keyof typeof MISSING>();
    const others: Type[] = [];
    const objects: Shape[] = [];
    const booleans = new Set<boolean>();
    for (const m of te.members) {
      if (m.k === "strlit") strings.push(m.value);
      else if (m.k === "boollit") booleans.add(m.value);
      else if (bare(file, m).k === "object") objects.push(...shapesOf(file, m)!);
      else if (m.k === "name" && (m.name === "null" || m.name === "undefined") && !scopes.get(file)!.types.has(m.name)) missing.add(m.name);
      else {
        let type = resolve(m);
        while (isMaybe(type)) {
          missing.add(type.name === MISSING.null ? "null" : "undefined");
          type = type.args[0]!;
        }
        if (isLiteralType(type)) strings.push(...stringsOf(type)!);
        else if (!others.some((o) => typeKey(o) === typeKey(type))) others.push(type);
      }
    }
    if (booleans.size === 2) others.push(tBool);
    else if (booleans.size === 1 && !others.some((o) => o.k === "bool")) return reject("S0125", te.at, "`true` or `false` by itself is outside the verifiable subset", "only as the type of the field that tells the cases of a union apart");
    if (objects.length) others.push(anonymous(casesOf(objects, te.at, tvars)));
    if (others.length + (strings.length ? 1 : 0) !== 1)
      return reject("S0125", te.at, "this union is outside the verifiable subset", "a union is made of string literals, of objects with a `tag`, or of one type and `null` or `undefined`", [
        'for different kinds of values: `type Name = { readonly tag: "a" } | { readonly tag: "b"; readonly value: bigint }`',
      ]);
    let out = others[0] ?? literals(strings);
    if (missing.has("null")) out = orMissing("null", out, te.at);
    if (missing.has("undefined")) out = orMissing("undefined", out, te.at);
    return out;
  };

  /** The value that a constant is declared with, without `as const` and the like, and whether `as const` is there. */
  const constant = (file: string, name: string): { file: string; init: Expr; fixed: boolean } | null => {
    const b = scopes.get(file)!.values.get(name);
    if (b?.k !== "def") return null;
    const where = b.key.slice(0, b.key.lastIndexOf(":"));
    const d = scopes.get(where)?.own.get(b.key.slice(where.length + 1));
    if (d?.k !== "const" || d.type) return null;
    let init = d.init;
    let fixed = false;
    while (init.k === "as") {
      fixed ||= init.how === "const";
      init = init.e;
    }
    return { file: where, init, fixed };
  };

  /** The function that `Parameters<typeof f>` and `ReturnType<typeof f>` are about, as it is written. */
  const functionOf = (file: string, t: TypeExpr & { k: "name" }): { file: string; arrow: Expr & { k: "arrow" } } | null => {
    const [of] = t.args;
    const b = of?.k === "typeof" ? scopes.get(file)!.values.get(of.name) : undefined;
    if (b?.k !== "def") return null;
    const where = b.key.slice(0, b.key.lastIndexOf(":"));
    const d = scopes.get(where)?.own.get(b.key.slice(where.length + 1));
    const arrow = d?.k === "const" ? d.init : d?.k === "bad" ? d.header : undefined;
    return arrow?.k === "arrow" && arrow.tparams.length === 0 ? { file: where, arrow } : null;
  };

  /** `(typeof NAMES)[number]`, `(typeof ITEMS)[number]["key"]`, `keyof typeof TABLE` and `T["field"]`. */
  const resolveLookup = (file: string, te: TypeExpr & { k: "indexed" | "keyof" }, tvars: ReadonlySet<string>): Type => {
    const no = (why: string): never => reject("S0125", te.at, "this type is worked out in a way that is outside the verifiable subset", why, ["read are: `(typeof NAMES)[number]` for a constant with `as const`, `keyof` and `T[\"field\"]`"]);
    const texts = (values: readonly (Expr | undefined)[]): Type => {
      const found = values.map((x) => (x?.k === "as" && x.how === "const" ? x.e : x));
      return found.length && found.every((x) => x?.k === "str") ? literals(found.map((x) => (x as Expr & { k: "str" }).v)) : no("every value that it goes over has to be a string");
    };
    const source = (t: TypeExpr): { init: Expr; fixed: boolean } | null => (t.k === "typeof" ? constant(file, t.name) : null);
    if (te.k === "keyof") {
      const from = source(te.of);
      if (te.of.k === "typeof") {
        if (from?.init.k !== "object" || from.init.props.some((p) => p.spread)) return no(`\`${te.of.name}\` is not a constant with the fields written out`);
        return from.init.props.length ? literals(from.init.props.map((p) => p.name)) : no("it has no fields");
      }
      const shapes = shapesOf(file, te.of);
      return shapes?.length === 1 && shapes[0]!.object.fields.length ? literals(shapes[0]!.object.fields.map((f) => f.name)) : no("`keyof` is only read for an object type");
    }
    // `Parameters<typeof f>[0]`
    const fn = te.of.k === "name" && te.of.name === "Parameters" && !scopes.get(file)!.types.has("Parameters") ? functionOf(file, te.of) : null;
    if (fn) {
      const p = fn.arrow.params[Number(te.index)];
      if (te.index === null || !p?.type) return no("that parameter has no type of its own");
      const type = resolveType(fn.file, p.type, new Set());
      return p.optional || p.init ? orMissing("undefined", type, te.at) : type;
    }
    if (te.index === null) {
      const from = source(te.of);
      if (te.of.k === "typeof") {
        if (from?.init.k !== "array" || !from.fixed || from.init.items.some((x) => x.spread)) return no(`\`${te.of.name}\` is not an array that is declared with \`as const\``);
        return texts(from.init.items.map((x) => x.e));
      }
      const type = resolveType(file, te.of, tvars);
      return type.k === "data" && type.name === LIST ? type.args[0]! : no("`[number]` is only read for an array");
    }
    // A field of the elements of a constant array.
    if (te.of.k === "indexed" && te.of.index === null && te.of.of.k === "typeof") {
      const from = source(te.of.of);
      if (from?.init.k !== "array" || !from.fixed) return no(`\`${te.of.of.name}\` is not an array that is declared with \`as const\``);
      return texts(from.init.items.map((x) => (!x.spread && x.e.k === "object" && !x.e.props.some((p) => p.spread) ? x.e.props.find((p) => p.name === te.index)?.value : undefined)));
    }
    const field = (shapesOf(file, te.of) ?? []).map((s) => fieldsIn(s).find((f) => f.name === te.index));
    if (field.length !== 1 || !field[0]) return no(`it has no field \`${te.index}\``);
    return fieldType(field[0], tvars);
  };

  /** `bound` gives the type parameters of the alias being expanded their types. */
  const resolveType = (file: string, written: TypeExpr, tvars: ReadonlySet<string>, depth = 0, bound: ReadonlyMap<string, Type> = new Map()): Type => {
    const te = bare(file, written);
    const scope = scopes.get(file)!;
    const sub = (t: TypeExpr): Type => resolveType(file, t, tvars, depth, bound);
    switch (te.k) {
      case "array":
        return tList(sub(te.elem));
      case "tuple":
        return tupleType(te.elems.map(sub));
      case "fn":
        return { k: "fn", params: te.params.map(sub), result: sub(te.result) };
      case "strlit":
        return literals([te.value]);
      case "schema":
        return sub(schemaType(file, te));
      case "boollit":
        return reject("S0125", te.at, `\`${te.value}\` by itself is outside the verifiable subset`, "only as the type of the field that tells the cases of a union apart");
      case "typeof":
        return reject("S0125", te.at, "`typeof` types are outside the verifiable subset", "only `(typeof NAMES)[number]` and `keyof typeof TABLE` are read", ["declare the type by name"]);
      case "indexed":
      case "keyof":
        return resolveLookup(file, te, tvars);
      case "union":
        return resolveUnion(file, te, sub, tvars);
      case "object":
      case "both": {
        if (bound.size) return reject("S0125", te.at, "an object type inside a generic alias is outside the verifiable subset", undefined, ["declare it first, by name"]);
        return anonymous(casesOf(shapesOf(file, te)!, te.at, tvars));
      }
      case "name": {
        if (bound.has(te.name)) return bound.get(te.name)!;
        if (tvars.has(te.name)) return { k: "tvar", name: te.name };
        if (utility(file, te) && OF_ANY.has(te.name)) {
          const from = sub(te.args[0]!);
          if (te.name === "NonNullable") {
            let inner = from;
            while (isMaybe(inner)) inner = inner.args[0]!;
            return inner;
          }
          const [all, some] = [stringsOf(from), stringsOf(sub(te.args[1]!))];
          if (all && some) {
            const left = all.filter((s) => some.includes(s) === (te.name === "Extract"));
            return left.length ? literals(left) : reject("S0125", te.at, `nothing is left of this union`);
          }
          const shapes = te.name === "NonNullable" ? null : shapesOf(file, te);
          if (shapes?.length) {
            // What is left keeps the tags it had, also when it is one case: so it is given where the union is wanted.
            const whole = shapesOf(file, te.args[0]!) ?? [];
            return anonymous(casesOf(shapes, te.at, tvars, whole.length > 1 ? discriminantOf(whole, new Set()) : null));
          }
          return reject("S0125", te.at, `\`${te.name}\` is only read for unions of string literals, and of objects told apart by a field`);
        }
        if (utility(file, te)) {
          if (bound.size) return reject("S0125", te.at, "an object type inside a generic alias is outside the verifiable subset", undefined, ["declare it first, by name"]);
          return anonymous(casesOf(shapesOf(file, te)!, te.at, tvars));
        }
        const binding = scope.types.get(te.name);
        if (!binding) {
          const hidden = ["Array", "ReadonlyArray", "Set", "ReadonlySet", "Map", "ReadonlyMap"].includes(te.name) || Object.hasOwn(UTILITIES, te.name) ? rejectedTypes.get(keyOf(file, te.name)) : undefined;
          if (hidden) throw new Reject(hidden);
          switch (te.name) {
            case "bigint":
              return tInt;
            case "boolean":
              return tBool;
            case "string":
              return tStr;
            case "number":
              return tNum;
            case "any":
            case "unknown":
            case "object":
              return reject("S0108", te.at, `\`${te.name}\` is outside the verifiable subset`, "every value has a precise type here");
            case "null":
            case "undefined":
            case "void":
              return reject("S0120", te.at, `\`${te.name}\` by itself is outside the verifiable subset`, "only as part of a union, as in `bigint | null`");
            case "ReadonlyArray":
            case "Array":
              if (te.args.length === 1) return tList(sub(te.args[0]!));
              return reject("S0125", te.at, `\`${te.name}\` takes one type argument`);
            case "Iterable":
              if (te.args.length === 1) {
                if (!datas.has(ITERABLE)) datas.set(ITERABLE, { name: ITERABLE, tparams: ["T"], ctors: [{ tag: ITERABLE, fields: [{ name: ITEMS, type: tList(T) }] }] });
                return { k: "data", name: ITERABLE, args: [sub(te.args[0]!)] };
              }
              return reject("S0125", te.at, "`Iterable` takes one type argument");
            case "URL":
              if (te.args.length === 0) return urlType();
              return reject("S0125", te.at, "`URL` takes no type arguments");
            case "ReadonlySet":
            case "Set":
              if (te.args.length === 1) return setType(sub(te.args[0]!), te.at);
              return reject("S0125", te.at, `\`${te.name}\` takes one type argument`);
            case "ReadonlyMap":
            case "Map":
              if (te.args.length === 2) return mapType(sub(te.args[0]!), sub(te.args[1]!), te.at);
              return reject("S0125", te.at, `\`${te.name}\` takes two type arguments`);
            case "ReturnType": {
              const fn = functionOf(file, te);
              if (fn?.arrow.ret) return resolveType(fn.file, fn.arrow.ret, new Set());
              return reject("S0125", te.at, "`ReturnType` is only read for `typeof` a function with a result type");
            }
            default:
              return reject("S0201", te.at, `unknown type \`${te.name}\``, "not declared or imported in this module");
          }
        }
        if (binding.k === "foreign") return reject("S0202", te.at, `type \`${te.name}\` comes from \`${binding.from}\`, which is not a loaded module`, "only types declared in verified modules can be used", loadHelp(binding.spec));
        if (binding.k === "missing") return reject("S0203", te.at, `\`${binding.from}\` has no exported type \`${binding.name}\``);
        const key = keyOf(binding.file, binding.name);
        const bad = rejectedTypes.get(key);
        if (bad) throw new Reject(bad);
        const alias = scopes.get(binding.file)!.ownTypes.get(binding.name)!;
        const args = te.args.map(sub);
        if (isDataShape(binding.file, alias.type, alias.tparams)) return { k: "data", name: key, args };
        if (depth > 32) return reject("S0125", te.at, `type alias \`${te.name}\` refers to itself`);
        if (alias.tparams.length !== args.length) return reject("S0125", te.at, `type \`${te.name}\` takes ${alias.tparams.length} type argument(s), found ${args.length}`);
        return resolveType(binding.file, alias.type, new Set(), depth + 1, new Map(alias.tparams.map((n, i) => [n, args[i]!] as const)));
      }
    }
  };

  /** Can a value of this type be changed in place by code that TypeScript accepts? `held` is set inside `Readonly<...>`. */
  const isMutable = (file: string, t: TypeExpr, seen: ReadonlySet<string> = new Set(), held = false): boolean => {
    switch (t.k) {
      case "array":
        return (!t.readonly && !held) || isMutable(file, t.elem, seen);
      case "tuple":
        return (!t.readonly && !held) || t.elems.some((e) => isMutable(file, e, seen));
      case "object":
        return t.fields.some((f) => (!f.readonly && !held) || isMutable(f.from ?? file, f.type, seen)) || (t.parents ?? []).some((p) => isMutable(file, p, seen, held));
      case "union":
      case "both":
        return t.members.some((m) => isMutable(file, m, seen, held));
      case "schema":
        return true;
      case "keyof":
        return false;
      case "indexed":
        // `(typeof NAMES)[number]` is a string. What else this is would have to be looked up.
        return t.of.k !== "typeof" && !(t.of.k === "indexed" && t.of.of.k === "typeof");
      case "name": {
        const u = utility(file, t);
        if (u?.name === "Readonly") return isMutable(file, u.args[0]!, seen, true);
        if (u?.name === "Record") return !held || isMutable(file, u.args[1]!, seen);
        if (u) return isMutable(file, u.args[0]!, seen, held);
        if (t.args.some((a) => isMutable(file, a, seen))) return true;
        const target = aliasFor(file, t.name);
        // `Readonly<Set<T>>` still has `add`.
        // A `URL` can be changed through its parts.
        if (!target) return (t.name === "Array" && !held) || t.name === "Set" || t.name === "Map" || t.name === "URL";
        const key = `${keyOf(target.file, target.decl.name)}${held ? "!" : ""}`;
        return !seen.has(key) && isMutable(target.file, target.decl.type, new Set([...seen, key]), held);
      }
      default:
        return false;
    }
  };

  const building = new Set<string>();

  /** The case that one object type is, given the field that tells it apart, if any does. */
  const ctorOf = (s: Shape, told: string | null, tvars: ReadonlySet<string>): Ctor => {
    const fields = fieldsIn(s);
    let tag = "";
    // Where no union tells it apart, a `tag` that is not one string is a field like any other.
    const own = fields.find((f) => (told === null ? f.name === "tag" && literalIn(f) !== undefined : f.name === told));
    if (own) {
      if (own.optional) return reject("S0125", own.at, `the \`${own.name}\` field cannot be optional`, "the tag tells the cases apart");
      const value = literalIn(own);
      if (value === undefined) return reject("S0125", own.at, `the \`${own.name}\` field must have a string literal type`, undefined, [`write \`readonly ${own.name}: "name"\``]);
      if (typeof value === "string" && !isTag(value))
        return reject("S0125", own.at, `the tag "${value}" is not a name`, "a tag is a name, optionally namespaced with `/`, `.` or `-`", ["write a tag such as \"get\" or \"http/get\""]);
      tag = caseTag(own.name, value);
    }
    for (const f of fields)
      if (!isField(f.name)) reject("S0125", f.at, `the field name "${f.name}" is outside the verifiable subset`, "a field name must be a plain identifier other than `__proto__`");
    const twice = fields.find((f, i) => fields.findIndex((x) => x.name === f.name) !== i);
    if (twice) reject("S0125", twice.at, `the field \`${twice.name}\` is declared twice`);
    return { tag, fields: fields.filter((f) => f !== own).map((f): Param => ({ name: f.name, type: fieldType(f, tvars) })) };
  };
  const untold = (at: Span): never =>
    reject("S0125", at, "every case of a union needs a `tag` field", "a field that holds another string, or `true` and `false`, in each case tells them apart", ["add `readonly tag: \"name\"` to this case"]);

  /** The cases of object types that are written in place. */
  /** `told` is the field that tells them apart, where the cases are what is left of a larger union. */
  const casesOf = (shapes: readonly Shape[], at: Span, tvars: ReadonlySet<string>, given: string | null = null): readonly Ctor[] => {
    const told = given ?? (shapes.length > 1 ? (discriminantOf(shapes, new Set()) ?? untold(shapes[1]?.object.at ?? at)) : null);
    return shapes.flatMap((s) => oneEach(s, told)).map((s) => ctorOf(s, told, tvars));
  };

  // Members of a union are told apart by a field that the union decides on, so the unions are looked at first, large ones before small.
  const unions: { readonly keys: readonly string[]; readonly shapes: readonly Shape[] }[] = [];
  for (const m of modules)
    for (const d of m.decls) {
      if (d.k !== "type" || bare(m.file, d.type).k === "object" || !isDataShape(m.file, d.type, d.tparams)) continue;
      const keys = new Set<string>();
      const reach = (file: string, decl: Decl & { k: "type" }): void => {
        const key = keyOf(file, decl.name);
        if (keys.has(key)) return;
        keys.add(key);
        const type = bare(file, decl.type);
        for (const written of type.k === "union" ? type.members : []) {
          const member = bare(file, written);
          const target = member.k === "name" && !decl.tparams.includes(member.name) ? aliasFor(file, member.name) : null;
          if (target) reach(target.file, target.decl);
        }
      };
      reach(m.file, d);
      try {
        unions.push({ keys: [...keys], shapes: shapesOf(m.file, d.type) ?? [] });
      } catch (e) {
        // `buildData` finds the same again, and says so.
        if (!(e instanceof Reject)) throw e;
      }
    }
  for (const { keys, shapes } of unions.sort((a, b) => b.shapes.length - a.shapes.length)) {
    const told = discriminantOf(shapes, new Set(keys.flatMap((k) => (toldBy.has(k) ? [toldBy.get(k)!] : []))));
    if (told !== null) for (const key of keys) if (!toldBy.has(key)) toldBy.set(key, told);
  }

  // ---- signatures ---------------------------------------------------------

  /** What a definition takes and gives, read from its annotations, or from its body where the result has none. */
  const signatures = new Map<string, Def | null>();
  const inferring = new Set<string>();
  const signatureOf = (key: string): Def | undefined => {
    const known = signatures.get(key);
    if (known !== undefined) return known ?? undefined;
    // The type of something that needs its own type is not worked out.
    if (inferring.has(key)) return undefined;
    inferring.add(key);
    let out: Def | null = null;
    try {
      out = signed(key);
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
    } finally {
      inferring.delete(key);
    }
    signatures.set(key, out);
    return out ?? undefined;
  };
  const signed = (key: string): Def | null => {
    // Where `throw` is: no value comes of it, so it passes for any.
    if (key === THROW) return { name: key, tparams: [], params: null, result: { k: "never" }, body: TRUE };
    const type = isOpaque(key) ? opaqueTypes.get(key) : undefined;
    if (type) return { name: key, tparams: [], params: type.params.map((t, i) => ({ name: `x${i}`, type: t })), result: type.result, body: TRUE };
    if (declaredOpaque.has(key)) return opaqueSignature(key);
    const file = key.slice(0, key.lastIndexOf(":"));
    const d = scopes.get(file)?.own.get(key.slice(file.length + 1));
    if (!scopes.has(file) || isLoop(key)) return defs.get(key) ?? null;
    if (d?.k !== "const") return null;
    const arrow = d.init.k === "arrow" ? d.init : d.init.k === "call" && d.init.args[0]?.k === "arrow" ? d.init.args[0] : null;
    if (!arrow) return { name: key, tparams: [], params: null, result: d.type ? resolveType(file, d.type, new Set()) : inferredConstant(file, d), body: TRUE };
    const tvars = new Set(arrow.tparams);
    const { params, inner } = elab(file, tvars, true).paramsOf(arrow, new Map());
    return { name: key, tparams: arrow.tparams, params, result: arrow.ret ? resolveType(file, arrow.ret, tvars) : elab(file, tvars, true).inferred(arrow, inner, key), body: TRUE };
  };
  const signatureProgram: Program = { datas, defs: { get: signatureOf, has: (key: string) => signatureOf(key) !== undefined } as unknown as ReadonlyMap<string, Def> };

  /** A function that is not read has to say what it takes and gives. */
  const opaqueSignature = (key: string): Def => {
    const { file, at, short } = declaredOpaque.get(key)!;
    const d = scopes.get(file)!.own.get(short)!;
    const fn = d.k === "const" ? (d.init.k === "arrow" ? d.init : undefined) : d.k === "bad" ? d.header : undefined;
    const no = (why: string): never => reject("L0140", at, `\`${short}\` cannot be opaque`, why, [`declare it as \`const ${short} = (x: T): R => ...\`, with the types written out`]);
    if (!fn) return no("it is not a function whose parameters and result can be read");
    if (fn.tparams.length) return no("it has type parameters");
    if (!fn.ret) return no("it has no result type");
    const { params } = elab(file).paramsOf(fn, new Map());
    const result = resolveType(file, fn.ret, new Set());
    if ([...params.map((p) => p.type), result].some((t) => hasFn(t) || t.k === "fn")) return no("it takes or gives a function");
    return { name: key, tparams: [], params, result, body: TRUE };
  };

  /** The type of a constant without an annotation. One that other code could change in place needs `as const`. */
  const inferredConstant = (file: string, d: Decl & { k: "const" }): Type => {
    const missing = (): never => reject("S0115", d.nameAt, `the constant \`${d.name}\` needs a type annotation`, "its type cannot be told from its value", [`write \`const ${d.name}: T = ...\``]);
    if (d.init.k === "as" && d.init.how === "const") return constantType(file, d.init.e, missing);
    const type = elab(file).typeOfExpr(d.init, new Map());
    if (!type) return missing();
    if (isCollection(type)) return reject("S0136", d.nameAt, `the constant \`${d.name}\` has a type that can be changed`, "TypeScript gives it a `Set` or a `Map`, which other code could add to", [`give it a type: \`const ${d.name}: ${showType(type)} = ...\``]);
    if (!isPlain(type)) return reject("S0136", d.nameAt, `the constant \`${d.name}\` has a type that can be changed`, "other code could change the value in place", ["write `as const` after the value, or give it a type with `readonly` before every field and array"]);
    return type;
  };
  /** The type of a value that has `as const` after it: its strings are the only ones there are. */
  const constantType = (file: string, e: Expr, missing: () => never): Type => {
    switch (e.k) {
      case "str":
        return literals([e.v]);
      case "array": {
        if (e.items.length === 0 || e.items.some((x) => x.spread)) return missing();
        return tList(e.items.map((x) => constantType(file, x.e, missing)).reduce((a, b) => joined(a, b) ?? missing()));
      }
      case "object":
        if (e.props.some((p) => p.spread)) return missing();
        return anonymous([{ tag: "", fields: e.props.map((p) => ({ name: isField(p.name) ? p.name : missing(), type: constantType(file, p.value, missing) })) }]);
      case "as":
        return constantType(file, e.e, missing);
      default: {
        // `as const` protects what is written out, and not what a call or another name gives.
        const type = elab(file).typeOfExpr(e, new Map());
        return type && isPlain(type) ? type : missing();
      }
    }
  };
  /** Is a value of this type one that nothing can change in place? */
  const isPlain = (t: Type): boolean => (isMaybe(t) ? isPlain(t.args[0]!) : t.k !== "data" ? t.k !== "fn" && t.k !== "tvar" : isLiteralType(t));
  /** One type for two values of a constant array: the strings of both, also in the fields of objects. */
  const joined = (a: Type, b: Type): Type | null => {
    if (typeKey(a) === typeKey(b)) return a;
    if (isLiteralType(a) && isLiteralType(b)) return literals([...stringsOf(a)!, ...stringsOf(b)!]);
    if (a.k !== "data" || b.k !== "data") return null;
    if (a.name === LIST && b.name === LIST) {
      const elem = joined(a.args[0]!, b.args[0]!);
      return elem && tList(elem);
    }
    const [ca, cb] = [datas.get(a.name)?.ctors, datas.get(b.name)?.ctors];
    if (!a.name.startsWith("{") || !b.name.startsWith("{") || ca?.length !== 1 || cb?.length !== 1 || ca[0]!.fields.length !== cb[0]!.fields.length) return null;
    const fields: Param[] = [];
    for (const f of ca[0]!.fields) {
      const other = cb[0]!.fields.find((g) => g.name === f.name);
      const type = other && joined(f.type, other.type);
      if (!type) return null;
      fields.push({ name: f.name, type });
    }
    return anonymous([{ tag: "", fields }]);
  };

  /** Builds the data declaration of a type alias, and first those of the unions it is made of. */
  const buildData = (file: string, d: Decl & { k: "type" }): void => {
    const key = keyOf(file, d.name);
    if (datas.has(key) || rejectedTypes.has(key)) return;
    building.add(key);
    try {
      const type = bare(file, d.type);
      const members = (type.k === "union" ? type.members : [type]).map((m) => bare(file, m));
      const told = toldBy.get(key) ?? null;
      const tvars = new Set(d.tparams);
      const ctors: Ctor[] = [];
      const includes: string[] = [];
      const origin = new Map<string, string>();
      const where = (source: string): string => `\`${source.slice(source.lastIndexOf(":") + 1)}\` (${source.slice(0, source.lastIndexOf(":"))})`;
      const add = (ctor: Ctor, source: string, at: Span): void => {
        const prev = origin.get(ctor.tag);
        // The same case can be reached twice, through two unions that both contain it.
        if (prev === source && ctor.from !== undefined) return;
        if (prev !== undefined)
          reject("S0132", at, `the tag "${plainTag(ctor.tag)}" is declared by both ${where(prev)} and ${where(source)}`, "the cases of a union are told apart by their tags", [
            "rename one of them; by convention a library's tags start with its name, as in \"http/get\"",
          ]);
        origin.set(ctor.tag, source);
        ctors.push(ctor);
      };
      for (const member of members) {
        if (member.k === "name" && !utility(file, member)) {
          if (tvars.has(member.name)) reject("S0125", member.at, `the type parameter \`${member.name}\` cannot be a member of a union`, "the cases of a union must be known where it is declared", [`put it in a field: \`{ readonly tag: "some"; readonly value: ${member.name} }\``]);
          const target = aliasFor(file, member.name)!;
          const inner = keyOf(target.file, target.decl.name);
          if (member.args.length || target.decl.tparams.length)
            reject("S0125", member.at, `\`${member.name}\` takes type arguments, which a member of a union cannot yet`, "a union is built out of plain tagged unions");
          if (building.has(inner)) reject("S0125", member.at, `the union \`${member.name}\` is made of itself`);
          buildData(target.file, target.decl);
          const bad = rejectedTypes.get(inner);
          if (bad) throw new Reject(bad);
          const decl = datas.get(inner)!;
          includes.push(inner, ...(decl.includes ?? []));
          for (const c of decl.ctors) {
            if (c.tag === "" && c.fields.some((f) => f.name === "tag"))
              reject("S0125", member.at, `the \`tag\` of \`${member.name}\` is not one string, so it cannot be a member of a union`, "the cases of a union are told apart by a field that holds another string in each", ["write `readonly tag: \"name\"` in it"]);
            if (c.tag === "") reject("S0125", member.at, `\`${member.name}\` has no \`tag\`, so it cannot be a member of a union`, undefined, ["add `readonly tag: \"name\"` to it"]);
            if (caseOf(c.tag).field !== (told ?? "tag")) reject("S0125", member.at, `the cases of \`${member.name}\` are told apart by \`${caseOf(c.tag).field}\`, and those of this union are not`, undefined, ["use one field for both, such as `tag`"]);
            add({ tag: c.tag, fields: c.fields, from: c.from ?? inner }, c.from ?? inner, member.at);
          }
          continue;
        }
        const shapes = shapesOf(file, member);
        if (!shapes) return reject("S0125", member.at, "a union must list its cases as object types or as other tagged unions");
        for (const s of shapes) {
          if (told === null && members.length + shapes.length > 2 && literalIn(s.object.fields.find((f) => f.name === "tag")) === undefined) untold(s.object.at);
          for (const one of oneEach(s, told)) add(ctorOf(one, told, tvars), key, s.object.at);
        }
      }
      datas.set(key, { name: key, tparams: d.tparams, ctors, ...(includes.length ? { includes: [...new Set(includes)] } : {}), at: d.at });
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
      rejectedTypes.set(key, e.diag);
    } finally {
      building.delete(key);
    }
  };

  for (const m of modules) for (const d of m.decls) if (d.k === "type" && isDataShape(m.file, d.type, d.tparams)) buildData(m.file, d);

  // Functions that the program says not to look into. What speaks against that is said here.
  const badOpaque: { file: string; diag: Diagnostic }[] = [];
  for (const m of modules)
    for (const d of m.api ? [] : m.decls) {
      if (d.k !== "const" || d.init.k !== "call") continue;
      const called = d.init.fn.k === "id" ? scopes.get(m.file)!.values.get(d.init.fn.name) : undefined;
      const inNamespace = d.init.fn.k === "member" && d.init.fn.obj.k === "id" && scopes.get(m.file)!.values.get(d.init.fn.obj.name)?.k === "api-ns" && d.init.fn.name === "opaque";
      if (!(called?.k === "api" && called.name === "opaque") && !inNamespace) continue;
      for (const arg of d.init.args) {
        const b = arg.k === "id" ? scopes.get(m.file)!.values.get(arg.name) : arg.k === "member" && arg.obj.k === "id" ? scopes.get(m.file)!.values.get(arg.obj.name) : undefined;
        const key = b?.k === "def" ? b.key : b?.k === "ns" && arg.k === "member" ? keyOf(b.file, arg.name) : null;
        const file = key?.slice(0, key.lastIndexOf(":")) ?? "";
        const short = key?.slice(file.length + 1) ?? "";
        const decl = scopes.get(file)?.own.get(short);
        if (key === null || !decl || decl.k === "import" || decl.k === "type") {
          badOpaque.push({ file: m.file, diag: { code: "L0140", title: "`opaque` takes functions of loaded modules, by name", at: arg.at, notes: [], help: ["write `export const assumed = opaque(name);`"] } });
          continue;
        }
        if (decl.about.hazard)
          badOpaque.push({ file: m.file, diag: { code: "L0140", title: `\`${short}\` cannot be opaque: it uses \`${decl.about.hazard.what}\``, at: decl.about.hazard.at, label: "an opaque function always returns, and only looks at its arguments", notes: [], help: ["pass what it needs in as an argument, or keep it out of what laws mention"] } });
        else declaredOpaque.set(key, { short, file, text: decl.about.text, at: arg.at });
      }
    }

  const declOf = (type: Type | undefined): DataDecl | undefined => (type?.k === "data" ? (type.name === LIST ? LIST_DECL : datas.get(type.name)) : undefined);

  // ---- expressions --------------------------------------------------------

  /** `body` is true inside a definition, whose evaluation must be shown to end. */
  const elab = (file: string, tvars: ReadonlySet<string> = new Set(), body = false) => {
    const scope = scopes.get(file)!;

    const bindingOf = (e: Expr, sc: Scope): Binding | null => {
      if (e.k === "id") return sc.has(e.name) ? null : (scope.values.get(e.name) ?? null);
      if (e.k === "member" && e.obj.k === "id" && !sc.has(e.obj.name)) {
        const ns = scope.values.get(e.obj.name);
        if (ns?.k === "api-ns") return API_NAMES.has(e.name) ? { k: "api", name: e.name } : { k: "missing", from: "nocap-ts", name: e.name };
        if (ns?.k !== "ns") return null;
        const other = scopes.get(ns.file)!;
        const decl = other.own.get(e.name);
        if (!decl || (decl.k === "const" && !decl.exported)) return { k: "missing", from: ns.file, name: e.name };
        return { k: "def", key: keyOf(ns.file, e.name) };
      }
      return null;
    };

    /** A name, or a field reached from one by names: `a.b.c`. */
    const written = (e: Expr): string | null => {
      if (e.k === "id") return e.name;
      const base = e.k === "member" && !e.optional ? written(e.obj) : null;
      return base === null || e.k !== "member" ? null : `${base}.${e.name}`;
    };

    /** The scope entry an expression denotes: a local, or a field reached by narrowing. */
    const place = (e: Expr, sc: Scope): string | null => {
      if (e.k === "id") return sc.has(e.name) ? e.name : null;
      // `xs[i]` in a loop that counts through `xs` with `i`.
      const counts = e.k === "index" && e.index.k === "id" ? sc.get(e.index.name)?.counts : undefined;
      if (counts && e.k === "index" && counts.path === written(e.obj)) return counts.item;
      let base: string | null = null;
      let field = "";
      if (e.k === "member") [base, field] = [place(e.obj, sc), e.name];
      else if (e.k === "index" && e.index.k === "num" && e.index.text === "0") [base, field] = [place(e.obj, sc), "head"];
      else if (e.k === "call" && e.fn.k === "member" && e.fn.name === "slice" && e.args.length === 1 && e.args[0]!.k === "num" && e.args[0]!.text === "1")
        [base, field] = [place(e.fn.obj, sc), "tail"];
      if (base === null) return null;
      // `xs[0]` and `xs.slice(1)` read arrays, `x.field` reads records and unions, and never the other way round.
      const type = sc.get(base)?.type;
      if ((type?.k === "data" && type.name === LIST) === (e.k === "member")) return null;
      const path = `${base}.${field}`;
      return sc.has(path) ? path : null;
    };

    /** The variable that holds the value of a path. */
    const varOf = (path: string, sc: Scope): string => sc.get(path)?.name ?? path;

    const narrow = (sc: Scope, path: string, type: Type & { k: "data" }, ctor: Ctor): Scope => {
      const decl = declOf(type)!;
      const out = new Map<string, Local>();
      for (const [k, val] of sc) if (!k.startsWith(path + ".")) out.set(k, val);
      // Not missing: from here on the path means the value itself.
      if (isSome(ctor.tag)) return out.set(path, { type: type.args[0]!, name: `${varOf(path, sc)}?`, gone: [...(sc.get(path)?.gone ?? []), plainTag(type.name) as keyof typeof MISSING] });
      out.set(path, { ...sc.get(path), type, narrowed: ctor.tag });
      for (const f of ctorFields(decl, ctor, type.args)) out.set(`${path}.${f.name}`, { type: f.type });
      return out;
    };

    /** The field that tells the cases of a type apart, if it is a union of objects. */
    const toldOf = (type: Type | undefined): string | null => {
      const tag = type?.k === "data" && type.name !== LIST && !isMaybe(type) && !isLiteralType(type) && !isBuiltin(type) ? declOf(type)?.ctors[0]?.tag : undefined;
      return tag === undefined || tag === "" ? null : caseOf(tag).field;
    };

    /** The type of a path, also one whose record has not been taken apart yet. */
    const typeAt = (e: Expr, sc: Scope): Type | undefined => {
      const path = place(e, sc);
      if (path !== null) return sc.get(path)?.type;
      const base = e.k === "member" ? typeAt(e.obj, sc) : undefined;
      const decl = base?.k === "data" && base.name !== LIST && !isMaybe(base) ? declOf(base) : undefined;
      return decl?.ctors.length === 1 && e.k === "member" ? ctorFields(decl, decl.ctors[0]!, (base as Type & { k: "data" }).args).find((f) => f.name === e.name)?.type : undefined;
    };

    type Test = { readonly path: string; readonly type: Type & { k: "data" }; readonly tag: string; readonly negate: boolean; readonly at: Span };

    /** Is this the value `null` or `undefined`? */
    const missingOf = (e: Expr, sc: Scope): keyof typeof MISSING | null => (e.k === "id" && (e.name === "null" || e.name === "undefined") && !sc.has(e.name) && !scope.values.has(e.name) ? e.name : null);

    /** Recognizes `x.tag === "c"`, `xs.length === 0`, `x === null` and `x === "a"`, which narrow. */
    const narrowingTest = (e: Expr, sc: Scope): Test | null => {
      // `if (result.ok)`: the field that tells the cases apart is a boolean.
      if (e.k === "member" && !e.optional) {
        const path = place(e.obj, sc);
        const type = path === null ? undefined : sc.get(path)?.type;
        return path !== null && type?.k === "data" && toldOf(type) === e.name && declOf(type)!.ctors.every((c) => typeof caseOf(c.tag).value === "boolean") ? { path, type, tag: caseTag(e.name, true), negate: false, at: e.at } : null;
      }
      if (e.k !== "binary" || !["===", "!==", ">"].includes(e.op)) return null;
      const sides: [Expr, Expr][] = e.op === ">" ? [[e.l, e.r]] : [[e.l, e.r], [e.r, e.l]];
      for (const [subject, literal] of sides) {
        const missing = missingOf(literal, sc);
        if (e.op !== ">" && (missing || literal.k === "str")) {
          const path = place(subject, sc);
          const type = path === null ? undefined : sc.get(path)?.type;
          if (path !== null && missing && isMaybe(type) && type.name === MISSING[missing]) return { path, type, tag: type.name, negate: e.op === "!==", at: e.at };
          if (path !== null && literal.k === "str" && isLiteralType(type)) {
            const tag = literalTag(literal.v);
            if (!declOf(type)!.ctors.some((c) => c.tag === tag)) return reject("S0139", literal.at, `\`${path}\` is never ${tag}`, `its type is \`${type.name}\``);
            return { path, type, tag, negate: e.op === "!==", at: e.at };
          }
        }
        if (subject.k !== "member" || subject.optional) continue;
        const path = place(subject.obj, sc);
        if (path === null) continue;
        const type = sc.get(path)?.type;
        const told = toldOf(type);
        if (told !== null && subject.name === told && (literal.k === "str" || literal.k === "bool") && e.op !== ">" && type?.k === "data") {
          const decl = declOf(type)!;
          const tag = caseTag(told, literal.v);
          if (!decl.ctors.some((c) => c.tag === tag))
            return reject("S0116", literal.at, `${JSON.stringify(literal.v)} is not a tag of this union`, `the tags are ${decl.ctors.map((c) => JSON.stringify(caseOf(c.tag).value)).join(", ")}`);
          return { path, type, tag, negate: e.op === "!==", at: e.at };
        }
        if (subject.name === "tag" && literal.k === "str" && e.op !== ">") {
          if (!type)
            return reject("S0116", subject.obj.at, `the type of \`${path}\` is not known here`, "a tag test needs to know which union it is testing", [
              `give \`${path}\` a type annotation where it is declared`,
            ]);
          const decl = type.k === "data" && type.name !== LIST && !isMaybe(type) && !isLiteralType(type) ? declOf(type) : undefined;
          if (!decl || type.k !== "data") return reject("S0116", subject.obj.at, `\`${path}\` is not a tagged union`, "only tagged unions have a `tag`");
          if (!decl.ctors.some((c) => c.fields.some((f) => f.name === "tag"))) return reject("S0116", subject.at, `\`${path}\` has no field \`tag\``);
        }
        if (subject.name === "length" && literal.k === "num" && literal.text === "0" && type?.k === "data" && type.name === LIST)
          return { path, type, tag: NIL, negate: e.op !== "===", at: e.at };
      }
      return null;
    };

    /**
     * The record to take apart so that a field of it can be narrowed: for
     * `user.note === undefined`, that is `user`. Null when there is none.
     */
    const toOpen = (e: Expr, sc: Scope): string | null => {
      if (e.k !== "member" || e.optional || place(e, sc) !== null) return null;
      const base = place(e.obj, sc);
      if (base === null) return toOpen(e.obj, sc);
      if (isMaybe(sc.get(base)?.type)) return null;
      const decl = declOf(sc.get(base)?.type);
      return decl?.ctors.length === 1 && !isLiteralType(sc.get(base)!.type) && decl.ctors[0]!.fields.some((f) => f.name === e.name) ? base : null;
    };
    /** The same for a test that would narrow the field: one on `null`, on a string of a literal type, on a tag or on a length. */
    const closedIn = (e: Expr, sc: Scope): string | null => {
      if (e.k !== "binary" || !["===", "!==", ">"].includes(e.op)) return null;
      for (const [subject, other] of [[e.l, e.r], [e.r, e.l]] as const) {
        if (subject.k !== "member") continue;
        const told = (other.k === "str" || other.k === "bool") && subject.name === toldOf(typeAt(subject.obj, sc));
        const inner = told || (subject.name === "length" && other.k === "num") ? toOpen(subject.obj, sc) : null;
        if (inner !== null) return inner;
        const base = toOpen(subject, sc);
        if (base === null) continue;
        if (missingOf(other, sc) || place(subject.obj, sc) === null) return base;
        const type = sc.get(base)!.type as Type & { k: "data" };
        const decl = declOf(type)!;
        if (other.k === "str" && isLiteralType(ctorFields(decl, decl.ctors[0]!, type.args).find((f) => f.name === subject.name)?.type)) return base;
      }
      return null;
    };
    const opened = (path: string, sc: Scope, at: Span, then: (sc: Scope) => Term): Term => {
      const type = sc.get(path)!.type as Type & { k: "data" };
      const ctor = declOf(type)!.ctors[0]!;
      return { k: "match", scrut: { k: "var", name: varOf(path, sc), at }, arms: [{ tag: ctor.tag, binders: ctor.fields.map((f) => [f.name, `${path}.${f.name}`] as const), body: then(narrow(sc, path, type, ctor)) }], at };
    };

    /** Counts what a declaration comes to, and gives up when that is too much. */
    const piece = (at: Span): void => {
      if (++pieces > MAX_PIECES) reject("S0003", at, "this declaration has too many paths through it", "what follows a condition is read once for each way to get there", ["split it into smaller functions"]);
    };
    let pieces = 0;

    /**
     * `x == null` is true for `null` and `undefined`. The type says which of
     * the two there can be, and which of them has to be ruled out first.
     */
    const loosely = (e: Expr & { k: "binary" }, sc: Scope): Expr => {
      const no = (): never => reject("S0114", e.opAt, `\`${e.op}\` is outside the verifiable subset`, "loose equality converts its operands", [`use \`${e.op}=\` on bigint, boolean and string, or \`eq(a, b)\` for data`]);
      const [subject, other] = missingOf(e.l, sc) ? [e.r, e.l] : [e.l, e.r];
      if (!missingOf(other, sc)) return no();
      let type = typeAt(subject, sc) ?? typeOfExpr(subject, sc);
      if (!type) return no();
      if (!isMaybe(type)) {
        // A test on the way here has ruled both out: the answer is known.
        const path = place(subject, sc);
        if (path !== null && sc.get(path)?.gone?.length) return { k: "bool", v: e.op !== "==", at: e.at };
        return reject("S0116", e.at, "this is never `null` or `undefined`", "its type includes neither");
      }
      const tests: Expr[] = [];
      for (; isMaybe(type); type = type.args[0]!) tests.push({ k: "binary", op: "===", l: subject, r: { k: "id", name: plainTag(type.name), at: other.at }, at: e.at, opAt: e.opAt });
      const any = tests.reduce((l, r): Expr => ({ k: "binary", op: "||", l, r, at: e.at, opAt: e.opAt }));
      return e.op === "==" ? any : { k: "unary", op: "!", arg: any, at: e.at };
    };

    /** Is the value of a term one that `if` takes for true? Null when every value of the type is. */
    const truthy = (t: Term, type: Type, at: Span): Term | null => {
      switch (type.k) {
        case "bool":
          return t;
        case "str":
          return { k: "prim", op: "not", args: [{ k: "prim", op: "eqPrim", args: [t, { k: "str", v: "" }], at }], at };
        case "int":
          return { k: "prim", op: "not", args: [{ k: "prim", op: "eqPrim", args: [t, { k: "int", v: 0n }], at }], at };
        case "num":
          // `NaN` is the one number that is not equal to itself.
          return { k: "if", cond: { k: "prim", op: "feq", args: [t, { k: "num", v: 0 }], at }, then: FALSE, else: { k: "prim", op: "feq", args: [t, t], at }, at };
        case "data":
          if (isLiteralType(type)) return stringsOf(type)!.includes("") ? truthy(asString(t, type), tStr, at) : null;
          if (isMaybe(type)) {
            const value: Term = { k: "var", name: "'value" };
            return { k: "match", scrut: t, arms: [{ tag: type.name, binders: [], body: FALSE }, { tag: `${type.name}.some`, binders: [["value", "'value"]], body: truthy(value, type.args[0]!, at) ?? TRUE }], at };
          }
          return null;
        default:
          return type.k === "fn" ? null : t;
      }
    };

    /** `typeof x === "string"`: whether `x` is there, if that is its type. Null when this is no such test. */
    const typeTest = (e: Expr, sc: Scope): Expr | null => {
      if (e.k !== "binary" || (e.op !== "===" && e.op !== "!==") || e.l.k !== "unary" || e.l.op !== "typeof" || e.r.k !== "str") return null;
      const subject = e.l.arg;
      const type = typeAt(subject, sc) ?? typeOfExpr(subject, sc);
      let inner = type;
      let holdsNull = false;
      while (isMaybe(inner)) {
        holdsNull ||= inner.name === MISSING.null;
        inner = inner.args[0]!;
      }
      const name = inner?.k === "str" || isLiteralType(inner) ? "string" : inner?.k === "num" ? "number" : inner?.k === "int" ? "bigint" : inner?.k === "bool" ? "boolean" : inner?.k === "data" ? "object" : undefined;
      // `null` is an "object" too, and a missing value is "undefined".
      if (!type || name !== e.r.v || (name === "object" && holdsNull)) return reject("S0119", e.l.at, "`typeof` is outside the verifiable subset", type ? "this test is not read for a value of this type" : "the type of the value is not known here", ["test for `null` or `undefined`"]);
      const there: Expr = isMaybe(type) ? { k: "binary", op: "!=", l: subject, r: { k: "id", name: "null", at: e.at }, at: e.at, opAt: e.opAt } : { k: "bool", v: true, at: e.at };
      return e.op === "===" ? there : { k: "unary", op: "!", arg: there, at: e.at };
    };

    const isConjunction = (e: Expr): boolean => e.k === "binary" && e.op === "&&";
    /** `a || b || c`, which JavaScript groups to the left, as its parts. */
    const disjuncts = (e: Expr): readonly Expr[] => (e.k === "binary" && e.op === "||" ? [...disjuncts(e.l), e.r] : [e]);
    /**
     * The value of `d0 || d1 || ...`, where `d0` is a boolean. That a test failed says how things are in what
     * follows; that `a && b` failed says nothing for certain about either. So what follows one is read once,
     * and not once for each way it can fail, which multiplies along a chain of them.
     */
    const anyOf = (ds: readonly Expr[], i: number, sc: Scope): Term => {
      const d = ds[i]!;
      if (i === ds.length - 1) return expr(d, sc);
      piece(d.at);
      if (isConjunction(d)) return { k: "if", cond: expr(d, sc), then: TRUE, else: anyOf(ds, i + 1, sc), at: d.at };
      return cond(d, sc, () => TRUE, (s) => anyOf(ds, i + 1, s));
    };
    const cond = (e: Expr, sc: Scope, yes: (sc: Scope) => Term, no: (sc: Scope) => Term): Term => {
      piece(e.at);
      const asked = typeTest(e, sc);
      if (asked) {
        // Known from the type alone, the answer must still rest on what gives the value: a function
        // outside the subset can say it gives a number and give something else.
        const subject = ((e as Expr & { k: "binary" }).l as Expr & { k: "unary" }).arg;
        const decided = asked.k === "bool" || (asked.k === "unary" && asked.arg.k === "bool");
        const plainName = place(subject, sc) !== null || (subject.k === "id" && sc.has(subject.name));
        const rest = cond(asked, sc, yes, no);
        return decided && !plainName ? ignored(expr(subject, sc), rest) : rest;
      }
      if (e.k === "binary" && (e.op === "==" || e.op === "!=")) return cond(loosely(e, sc), sc, yes, no);
      if (e.k === "bool") return e.v ? yes(sc) : no(sc);
      if (e.k === "unary" && e.op === "!") return cond(e.arg, sc, no, yes);
      if (e.k === "binary" && e.op === "&&") return cond(e.l, sc, (s) => cond(e.r, s, yes, no), no);
      if (e.k === "binary" && e.op === "||") return cond(e.l, sc, yes, (s) => cond(e.r, s, yes, no));
      const closed = closedIn(e, sc);
      if (closed !== null) return opened(closed, sc, e.at, (s) => cond(e, s, yes, no));
      const test = narrowingTest(e, sc);
      if (test) {
        const known = sc.get(test.path)?.narrowed;
        if (known !== undefined) return (known === test.tag) !== test.negate ? yes(sc) : no(sc);
        const decl = declOf(test.type)!;
        const arms: Arm[] = decl.ctors.map((ctor) => {
          const inner = narrow(sc, test.path, test.type, ctor);
          return {
            tag: ctor.tag,
            binders: isSome(ctor.tag) ? [["value", varOf(test.path, inner)]] : ctor.fields.map((f) => [f.name, `${test.path}.${f.name}`] as const),
            body: (ctor.tag === test.tag) !== test.negate ? yes(inner) : no(inner),
          };
        });
        return { k: "match", scrut: { k: "var", name: varOf(test.path, sc), at: test.at }, arms, at: e.at };
      }
      // `if (x)` for a value that is not a boolean.
      const path = place(e, sc);
      if (path !== null && isMaybe(sc.get(path)?.type)) {
        const missing: Expr = { k: "id", name: plainTag((sc.get(path)!.type as Type & { k: "data" }).name), at: e.at };
        return cond({ k: "binary", op: "!==", l: e, r: missing, at: e.at, opAt: e.at }, sc, (s) => cond(e, s, yes, no), no);
      }
      const base = isMaybe(typeAt(e, sc)) ? toOpen(e, sc) : null;
      if (base !== null) return opened(base, sc, e.at, (s) => cond(e, s, yes, no));
      const value = expr(e, sc);
      const type = typeOf(value, sc);
      const holds = type ? truthy(value, type, e.at) : value;
      // Every value of the type counts as true, but the value is still worked out.
      if (holds === null) return value.k === "var" ? yes(sc) : ignored(value, yes(sc));
      return { k: "if", cond: holds, then: yes(sc), else: no(sc), at: e.at };
    };

    /**
     * The value of a local. Once a value of a union is known to be a case that
     * the union took from another union, it is rebuilt as that case, so that it
     * can be passed where the other union is expected.
     */
    const valueAt = (path: string, sc: Scope, at: Span): Term => {
      const info = sc.get(path);
      if (info?.unset !== undefined) return reject("S0102", at, `\`${path}\` has no value here`, info.unset, [`give it a value first: \`${path} = ...;\``]);
      const decl = declOf(info?.type);
      const ctor = info?.narrowed !== undefined ? decl?.ctors.find((c) => c.tag === info.narrowed) : undefined;
      if (!ctor || ctor.from === undefined) return { k: "var", name: varOf(path, sc), at };
      return { k: "ctor", tag: ctor.tag, fields: ctor.fields.map((f) => [f.name, { k: "var", name: `${path}.${f.name}` } as Term] as const), at };
    };

    /**
     * A value that a test has narrowed to one case, given where a union with that case and
     * fewer others is wanted, as `Exclude<Sender, { kind: "system" }>`: it is that case there.
     */
    const narrowedTo = (path: string, sc: Scope, at: Span, want: Type | undefined): Term | null => {
      const info = sc.get(path);
      const have = info?.type;
      if (info?.narrowed === undefined || info.unset !== undefined || want?.k !== "data" || have?.k !== "data" || have.name === want.name || isMaybe(want) || isLiteralType(want) || isBuiltin(want)) return null;
      const [haveDecl, wantDecl] = [declOf(have), declOf(want)];
      const from = haveDecl?.ctors.find((c) => c.tag === info.narrowed);
      const to = wantDecl?.ctors.find((c) => c.tag === info.narrowed);
      if (!haveDecl || !wantDecl || !from || !to || isSome(from.tag)) return null;
      const [given, wanted] = [ctorFields(haveDecl, from, have.args), ctorFields(wantDecl, to, want.args)];
      if (given.length !== wanted.length || !wanted.every((f) => given.some((g) => g.name === f.name))) return null;
      const fields = wanted.map((f): readonly [string, Term] => [f.name, convert(valueAt(`${path}.${f.name}`, sc, at), given.find((g) => g.name === f.name)!.type, f.type)]);
      return typed({ k: "ctor", tag: to.tag, fields, at }, want);
    };

    const isMath = (e: Expr, sc: Scope): boolean => e.k === "id" && e.name === "Math" && !sc.has("Math") && !scope.values.has("Math");

    /** The declared result type of what a call calls, when it can be seen from here. */
    const resultOf = (fn: Expr, sc: Scope): Type | undefined => {
      const local = place(fn, sc);
      if (local !== null) {
        const type = sc.get(local)?.type;
        return type?.k === "fn" ? type.result : undefined;
      }
      const b = bindingOf(fn, sc);
      const def = b?.k === "def" ? signatureOf(b.key) : undefined;
      return def && def.params !== null ? def.result : undefined;
    };

    /**
     * Whether an expression is a number or a bigint, as far as the annotations
     * in sight say. This only picks which operation `+` or `<` stands for; the
     * kernel checks the choice, so a wrong guess is an error, never a wrong proof.
     */
    const kindOf = (e: Expr, sc: Scope): Kind => {
      // Every level of a long sum asks about all the levels below it.
      const known = kinds.get(e);
      if (known?.sc === sc) return known.kind;
      const kind = findKind(e, sc);
      kinds.set(e, { sc, kind });
      return kind;
    };
    const kinds = new WeakMap<Expr, { readonly sc: Scope; readonly kind: Kind }>();

    const findKind = (e: Expr, sc: Scope): Kind => {
      const of = (type: Type | undefined): Kind => (type?.k === "num" ? "num" : type?.k === "int" ? "int" : type?.k === "str" || isLiteralType(type) ? "str" : "unknown");
      const first = (...kinds: Kind[]): Kind => kinds.find((k) => k !== "unknown") ?? "unknown";
      switch (e.k) {
        case "num":
          return "num";
        case "bigint":
          return "int";
        case "str":
        case "template":
          return "str";
        case "nonnull":
          return kindOf(e.e, sc);
        case "as":
          return e.type ? "unknown" : kindOf(e.e, sc);
        case "id": {
          if (sc.has(e.name)) return of(sc.get(e.name)!.type);
          if (e.name === "NaN" || e.name === "Infinity") return "num";
          const b = scope.values.get(e.name);
          if (b?.k !== "def") return "unknown";
          const file = b.key.slice(0, b.key.lastIndexOf(":"));
          const decl = scopes.get(file)?.own.get(b.key.slice(file.length + 1));
          return decl?.k === "const" ? of(signatureOf(b.key)?.params === null ? signatureOf(b.key)!.result : undefined) : "unknown";
        }
        case "unary":
          return e.op === "-" ? kindOf(e.arg, sc) : "unknown";
        case "binary":
          if (e.op === "??" || e.op === "||") return of(typeOfExpr(e, sc));
          if (e.op === "+" && (kindOf(e.l, sc) === "str" || kindOf(e.r, sc) === "str")) return "str";
          return ["+", "-", "*", "/", "%"].includes(e.op) ? first(kindOf(e.l, sc), kindOf(e.r, sc)) : "unknown";
        case "cond":
          return first(kindOf(e.t, sc), kindOf(e.e, sc));
        case "member": {
          const path = place(e, sc);
          if (path !== null) return of(sc.get(path)?.type);
          if (isMath(e.obj, sc)) return "num";
          // A field of a one-case value, or of something computed.
          return of(typeAt(e, sc) ?? typeOfExpr(e, sc));
        }
        case "index":
        case "call": {
          const path = place(e, sc);
          if (path !== null) return of(sc.get(path)?.type);
          if (e.k === "call" && e.fn.k === "member" && isMath(e.fn.obj, sc)) return "num";
          const declared = e.k === "call" ? of(resultOf(e.fn, sc)) : "unknown";
          return declared !== "unknown" ? declared : of(typeOfExpr(e, sc));
        }
        default:
          return "unknown";
      }
    };

    /** What the field that tells cases apart holds in one case. */
    const caseValue = (tag: string, at: Span): Term => {
      const { value } = caseOf(tag);
      return typeof value === "boolean" ? { k: "bool", v: value, at } : { k: "str", v: value, at };
    };
    const caseRead = (scrut: Term, type: Type, at: Span): Term => ({ k: "match", scrut, arms: declOf(type)!.ctors.map((c) => ({ tag: c.tag, binders: [], body: caseValue(c.tag, at) })), at });

    /** A field that every case of a union has, with one type. */
    const inEveryCase = (scrut: Term, type: Type, e: Expr & { k: "member" }): Term | null => {
      const decl = toldOf(type) !== null ? declOf(type) : undefined;
      if (!decl || type.k !== "data") return null;
      const found = decl.ctors.map((c) => ctorFields(decl, c, type.args).find((f) => f.name === e.name)?.type);
      if (found.length === 0 || found.some((t) => t === undefined || typeKey(t) !== typeKey(found[0]!))) return null;
      return { k: "match", scrut, arms: decl.ctors.map((c) => ({ tag: c.tag, binders: c.fields.map((f) => [f.name, `'${f.name}`] as const), body: { k: "var", name: `'${e.name}` } as Term })), at: e.at };
    };

    /** A call of a function that is not looked into. */
    const opaque = (o: Opaque, args: readonly Term[], at: Span): Term => {
      opaqueTypes.set(o.name, o.type);
      if (o.type.result.k === "data" && o.type.result.name === MISSING.undefined) declareMissing("undefined");
      return { k: "app", fn: { k: "ref", name: o.name, at }, args, at };
    };

    /** The text of a regular expression, or of a constant that is one. */
    const regexOf = (e: Expr, sc: Scope): string | null => {
      if (e.k === "regex") return e.text;
      const init = e.k === "id" && !sc.has(e.name) ? constant(file, e.name)?.init : undefined;
      return init?.k === "regex" ? init.text : null;
    };

    /** A method of a string. Null when there is none of that name. */
    const onString = (e: Expr & { k: "call" }, name: string, object: Term, sc: Scope): Term | null => {
      if (!isStringMethod(name)) return null;
      const [first, ...others] = e.args;
      if (name === "concat") return first && others.length === 0 ? { k: "prim", op: "concat", args: [object, expr(first, sc, tStr)], at: e.at } : null;
      const regex = first ? regexOf(first, sc) : null;
      const o = regex === null ? stringMethod(name, e.args.length) : regexMethod(name, regex);
      if (!o || (regex !== null && others.length !== o.type.params.length - 1)) return reject("S0110", e.at, `this use of \`${name}\` is outside the verifiable subset`, regex !== null ? "not every method can be given every regular expression" : "it takes another number of arguments here");
      const args = regex === null ? e.args : others;
      const last = args[args.length - 1];
      if (name.startsWith("replace") && last?.k === "arrow") return reject("S0110", last.at, `\`${name}\` with a function is outside the verifiable subset`, "only a string is read as what to put in place");
      return opaque(o, [object, ...args.map((a, i) => expr(a, sc, o.type.params[i + 1]))], e.at);
    };

    /** The functions of the language that turn text into numbers and back, and those that ask what a number is. */
    const builtin = (e: Expr & { k: "call" }, sc: Scope): Term | null => {
      const global = (x: Expr, name: string): boolean => x.k === "id" && x.name === name && !sc.has(name) && !scope.values.has(name);
      const inNumber = e.fn.k === "member" && global(e.fn.obj, "Number");
      const name = e.fn.k === "id" && global(e.fn, e.fn.name) ? e.fn.name : inNumber ? (e.fn as Expr & { k: "member" }).name : null;
      const [first, second] = e.args;
      if (name === null || !first) return null;
      const arg = (): { t: Term; type: Type | undefined } => {
        const t = expr(first, sc);
        return { t, type: typeOf(t, sc) };
      };
      if (!inNumber && (name === "String" || name === "Boolean") && !second) {
        const { t, type } = arg();
        if (name === "String") return textOf(t, type, e.at);
        return cond(first, sc, () => TRUE, () => FALSE);
      }
      if (inNumber && ["isNaN", "isFinite", "isInteger", "isSafeInteger"].includes(name) && !second) {
        const { t, type } = arg();
        if (type?.k !== "num") return reject("S0131", e.at, `\`Number.${name}\` is only read on numbers`);
        const same = (a: Term, b: Term): Term => ({ k: "prim", op: "feq", args: [a, b], at: e.at });
        const both = (a: Term, b: Term): Term => ({ k: "if", cond: a, then: b, else: FALSE, at: e.at });
        const n: Term = { k: "var", name: "'n" };
        // `x - x` is 0, but for `NaN` and the infinities, where it is `NaN`.
        const finite = same({ k: "prim", op: "fsub", args: [n, n] }, { k: "num", v: 0 });
        const whole = both(finite, same({ k: "prim", op: "ffloor", args: [n] }, n));
        const body = name === "isNaN" ? ({ k: "prim", op: "not", args: [same(n, n)] } as Term) : name === "isFinite" ? finite : name === "isInteger" ? whole : ({ k: "prim", op: "fsafe", args: [n, n] } as Term);
        return { k: "let", name: "'n", type: tNum, value: t, body, at: e.at };
      }
      const uri = `=${name}`;
      if (!inNumber && Object.hasOwn(THROWING, uri) && !name.startsWith("URL")) {
        if (second) return reject("S0130", e.at, `\`${name}\` takes one argument, found ${e.args.length}`);
        const { t, type } = arg();
        if (type?.k !== "str" && !isLiteralType(type)) return reject("S0131", e.at, `\`${name}\` is only read on strings`);
        return opaque({ name: uri, type: THROWING[uri]! }, [convert(t, type, tStr)], e.at);
      }
      const parser = Object.hasOwn(PARSERS, name) && (name !== "Number" || !inNumber) ? PARSERS[name]! : null;
      if (!parser) return null;
      const { t, type } = arg();
      if (name === "Number" && type?.k === "num") return t;
      if (type?.k !== "str" && !isLiteralType(type)) return reject("S0131", e.at, `\`${name}\` is only read on strings`);
      if (name === "parseInt" ? !(second?.k === "num" && second.text === "10") : second !== undefined) return reject("S0131", e.at, `this use of \`${name}\` is outside the verifiable subset`, name === "parseInt" ? "write the base: `parseInt(text, 10)`" : undefined);
      return opaque(parser, [convert(t, type, tStr), ...(name === "parseInt" ? [{ k: "num", v: 10 } as Term] : [])], e.at);
    };

    /**
     * Whether a string is empty, asked by its length: \`s.length === 0\`, \`s.length > 0\`.
     * That needs no opaque function. Gives the string, and whether the test is for an empty one.
     */
    const emptiness = (e: Expr, sc: Scope): { of: Term; empty: boolean } | null => {
      if (e.k !== "binary" || e.l.k !== "member" || e.l.optional || e.l.name !== "length" || e.r.k !== "num") return null;
      const test = `${e.op} ${e.r.text}`;
      const empty = ["=== 0", "< 1", "<= 0"].includes(test);
      if (!empty && !["!== 0", "> 0", ">= 1"].includes(test)) return null;
      const type = typeOfExpr(e.l.obj, sc);
      return type?.k === "str" || isLiteralType(type) ? { of: convert(expr(e.l.obj, sc), type, tStr), empty } : null;
    };

    /** A call of one of the array methods. The definition becomes part of the program when it is first used. */
    const call = (name: string, args: readonly Term[], at: Span): Term => {
      useArray(name);
      return { k: "app", fn: { k: "ref", name: keyOf(ARRAYS, name), at }, args, at };
    };

    /** A call of a definition behind sets and maps. Those for numbers have `Number` in their names. */
    const setCall = (name: string, args: readonly Term[], at: Span): Term => {
      useSet(name);
      return { k: "app", fn: { k: "ref", name: keyOf(SETS, name), at }, args, at };
    };
    const forNumbers = (t: Type): string => (t.k === "num" ? "Number" : "");
    /** A field of a set or a map, which only its methods read. */
    const part = (t: Term, type: Type & { k: "data" }, field: string, at: Span): Term => {
      const decl = declOf(type)!;
      return { k: "match", scrut: t, arms: [{ tag: decl.ctors[0]!.tag, binders: decl.ctors[0]!.fields.map((f) => [f.name, `${f.name}'`] as const), body: { k: "var", name: `${field}'` } }], at };
    };
    const NIL_TERM: Term = { k: "ctor", tag: NIL, fields: [] };
    /** A set of these elements, without the ones that come again. */
    const setOf = (items: Term, elem: Type, at: Span): Term =>
      typed({ k: "ctor", tag: SET, fields: [[ITEMS, setCall(`addAll${forNumbers(elem)}`, [NIL_TERM, items], at)]], at }, setType(elem, at));
    /** A map of these keys and values, two lists of one length. A key that comes again keeps its place and takes the later value. */
    const mapOf = (keys: Term, values: Term, key: Type, value: Type, at: Span): Term => {
      const type = mapType(key, value, at);
      const n = forNumbers(key);
      const ks: Term = { k: "var", name: "'keys" };
      const vs: Term = { k: "var", name: "'values" };
      return {
        k: "let",
        name: "'keys",
        type: tList(key),
        value: keys,
        body: { k: "let", name: "'values", type: tList(value), value: values, body: typed({ k: "ctor", tag: MAP, fields: [[KEYS, setCall(`addAll${n}`, [NIL_TERM, ks], at)], [VALUES, setCall(`putAll${n}`, [NIL_TERM, NIL_TERM, ks, vs], at)]], at }, type), at },
        at,
      };
    };
    /** What TypeScript makes of the type of an element when nothing else is said: `"a"` is a `string`. */
    const widened = (t: Type): Type => (isLiteralType(t) ? tStr : t);

    /** `new Set(...)` and `new Map(...)`. */
    const built = (e: Expr & { k: "new" }, sc: Scope, want: Type | undefined): Term => {
      if (e.name === "URL") {
        if (e.targs.length) return reject("S0125", e.at, "`URL` takes no type arguments");
        if (e.args.length < 1 || e.args.length > 2) return reject("S0130", e.at, `\`new URL\` takes one or two arguments, found ${e.args.length}`);
        const args = e.args.map((a) => {
          const t = expr(a, sc);
          const type = typeOf(t, sc);
          if (type?.k !== "str" && !isLiteralType(type)) return reject("S0131", a.at, "`new URL` is only read on strings", "a `URL` given to it would be read as its text", ["pass `url.href`"]);
          return convert(t, type, tStr);
        });
        urlType();
        const name = e.args.length === 1 ? "=URL" : "=URL#2";
        return opaque({ name, type: THROWING[name]! }, args, e.at);
      }
      const name = e.name === "Set" ? SET : MAP;
      const wanted = want?.k === "data" && want.name === name ? want : undefined;
      const count = e.name === "Set" ? 1 : 2;
      if (e.targs.length !== 0 && e.targs.length !== count) return reject("S0125", e.at, `\`${e.name}\` takes ${count === 1 ? "one type argument" : "two type arguments"}`);
      const given = e.targs.map((t) => resolveType(file, t, tvars));
      if (e.args.length > 1) return reject("S0130", e.at, `\`new ${e.name}\` takes one argument, found ${e.args.length}`);
      const arg = e.args[0];
      const unknown = (): never => reject("S0120", e.at, `what this ${e.name === "Set" ? "set" : "map"} holds is not known here`, undefined, [`write \`new ${e.name}<${e.name === "Set" ? "T" : "K, V"}>()\`, or give the constant a type`]);
      if (e.name === "Set") {
        let elem = given[0] ?? wanted?.args[0];
        if (!arg) return setOf(NIL_TERM, elem ?? unknown(), e.at);
        // Literals written out are told apart here, once, and not each time the set is made.
        const distinct = literalItems(arg);
        if (distinct) {
          const items = expr(distinct, sc, elem ? tList(elem) : undefined);
          const have = typeOf(items, sc);
          if (have?.k === "data" && have.name === LIST) {
            elem ??= widened(have.args[0]!);
            return typed({ k: "ctor", tag: SET, fields: [[ITEMS, convert(items, have, tList(elem))]], at: e.at }, setType(elem, e.at));
          }
        }
        const items = expr(arg, sc, elem ? (isCollection(typeOfExpr(arg, sc)) ? setType(elem, e.at) : tList(elem)) : undefined);
        const have = typeOf(items, sc);
        // Another set: the same elements in the same order.
        if (have?.k === "data" && have.name === SET) {
          elem ??= have.args[0]!;
          return convert(items, have, setType(elem, e.at));
        }
        if (have?.k !== "data" || have.name !== LIST) return reject("S0110", arg.at, "`new Set` is only read with an array or a set", "of a string it would make a set of its characters");
        elem ??= widened(have.args[0]!);
        return setOf(convert(items, have, tList(elem)), elem, e.at);
      }
      let [key, value] = given.length ? given : (wanted?.args ?? []);
      if (!arg) return mapOf(NIL_TERM, NIL_TERM, key ?? unknown(), value ?? unknown(), e.at);
      const of = typeOfExpr(arg, sc);
      if (of?.k === "data" && of.name === MAP) {
        const t = expr(arg, sc);
        return convert(t, of, mapType(key ?? of.args[0]!, value ?? of.args[1]!, e.at));
      }
      // An array of pairs: their first elements, and their second.
      const pairs = pairsIn(arg) ?? (of?.k === "data" && of.name === LIST && isTuple(of.args[0]) && of.args[0].args.length === 2 ? halves(arg) : null);
      if (!pairs) return reject("S0110", arg.at, "this argument of `new Map` is outside the verifiable subset", "read are pairs written out", ["`new Map([[key, value], ...])`", "`new Map(xs.map((x) => [key, value]))`"]);
      const ks = expr(pairs.keys, sc, key ? tList(key) : undefined);
      const vs = expr(pairs.values, sc, value ? tList(value) : undefined);
      const [kt, vt] = [typeOf(ks, sc), typeOf(vs, sc)];
      if (kt?.k !== "data" || kt.name !== LIST || vt?.k !== "data" || vt.name !== LIST) return unknown();
      key ??= widened(kt.args[0]!);
      value ??= widened(vt.args[0]!);
      return mapOf(convert(ks, kt, tList(key)), convert(vs, vt, tList(value)), key, value, e.at);
    };
    /**
     * An array of literals without those that come again, as a set keeps them: the
     * first of each, in order. Null when one is not a literal that is compared by value.
     */
    const literalItems = (e: Expr): Expr | null => {
      if (e.k !== "array") return null;
      const seen = new Set<string>();
      const kept: { readonly spread: boolean; readonly e: Expr }[] = [];
      for (const item of e.items) {
        const x = item.e;
        if (item.spread) return null;
        // `0` and `0.0` are one number; `-0` is not a literal here, and `NaN` is a name.
        const key = x.k === "str" ? `s${x.v}` : x.k === "bigint" ? `i${x.v}` : x.k === "bool" ? `b${x.v}` : x.k === "num" ? `n${Number(x.text)}` : null;
        if (key === null) return null;
        if (!seen.has(key)) kept.push(item);
        seen.add(key);
      }
      return { ...e, items: kept };
    };
    /** `xs.map((p) => p[0])` and `xs.map((p) => p[1])`. */
    const halves = (xs: Expr): { readonly keys: Expr; readonly values: Expr } => {
      const at = xs.at;
      const half = (j: number): Expr => ({ k: "call", fn: { k: "member", obj: xs, name: "map", at }, args: [{ k: "arrow", tparams: [], params: [{ name: "'pair", at }], body: { k: "index", obj: { k: "id", name: "'pair", at }, index: { k: "num", text: String(j), at }, at }, at }], at });
      return { keys: half(0), values: half(1) };
    };
    /** The keys and the values of pairs written out: `[[k, v], ...]`, or `xs.map((x) => [k, v])`. */
    const pairsIn = (e: Expr): { readonly keys: Expr; readonly values: Expr } | null => {
      const pair = (x: Expr): readonly [Expr, Expr] | null => (x.k === "array" && x.items.length === 2 && !x.items.some((i) => i.spread) ? [x.items[0]!.e, x.items[1]!.e] : null);
      if (e.k === "array" && !e.items.some((i) => i.spread)) {
        const all = e.items.map((i) => pair(i.e));
        if (all.some((p) => p === null)) return null;
        const list = (j: 0 | 1): Expr => ({ k: "array", items: all.map((p) => ({ spread: false, e: p![j] })), at: e.at });
        return { keys: list(0), values: list(1) };
      }
      const f = e.k === "call" && e.fn.k === "member" && e.fn.name === "map" && !e.fn.optional && e.args.length === 1 ? e.args[0]! : null;
      const p = f?.k === "arrow" && !Array.isArray(f.body) ? pair(f.body as Expr) : null;
      if (!p || e.k !== "call" || f?.k !== "arrow") return null;
      const half = (j: 0 | 1): Expr => ({ ...e, args: [{ ...f, body: p[j] }] });
      return { keys: half(0), values: half(1) };
    };

    /** A method of a set or a map. */
    const ofCollection = (e: Expr & { k: "call" }, name: string, object: Term, type: Type & { k: "data" }, sc: Scope): Term | null => {
      const key = type.args[0]!;
      const n = forNumbers(key);
      const isSet = type.name === SET;
      const one = (): Expr => {
        if (e.args.length !== 1) reject("S0130", e.at, `\`${name}\` takes one argument, found ${e.args.length}`);
        return e.args[0]!;
      };
      switch (name) {
        case "has":
          return setCall(`has${n}`, [part(object, type, isSet ? ITEMS : KEYS, e.at), expr(one(), sc, key)], e.at);
        case "get": {
          if (isSet) return null;
          const value = type.args[1]!;
          if (missesAlready(value)) return reject("S0138", e.at, "`get` on a map that can hold `undefined` is outside the verifiable subset", "a key that has `undefined` could not be told from one that is not there");
          const result = orMissing("undefined", value, e.at) as Type & { k: "data" };
          const found = setCall(`lookup${n}`, [part(object, type, KEYS, e.at), part(object, type, VALUES, e.at), expr(one(), sc, key)], e.at);
          return {
            k: "match",
            scrut: found,
            arms: [
              { tag: NIL, binders: [], body: { k: "ctor", tag: MISSING.undefined, fields: [] } },
              { tag: CONS, binders: [["head", "'found"], ["tail", "'rest"]], body: some({ k: "var", name: "'found" }, result, e.at) },
            ],
            at: e.at,
          };
        }
        default:
          return null;
      }
    };
    /** A list that a set or a map gives to `...`: `[...s]`, `[...m.keys()]`, `[...m.values()]`. Null when it is none of these. */
    const spreadOf = (e: Expr, sc: Scope): Term | null => {
      const listed = e.k === "call" && e.fn.k === "member" && !e.fn.optional && e.args.length === 0 && ["keys", "values"].includes(e.fn.name) ? e.fn : null;
      const from = listed ? listed.obj : e;
      const type = typeOfExpr(from, sc);
      if (isIterable(type) && !listed) return part(expr(from, sc), type, ITEMS, e.at);
      if (!isCollection(type)) return null;
      if (type.name === MAP && !listed) return reject("S0118", e.at, "spreading a map is outside the verifiable subset", "it gives pairs, and arrays of a fixed length are not read", ["spread `m.keys()` or `m.values()`"]);
      return part(expr(from, sc), type, type.name === SET ? ITEMS : listed!.name === "keys" ? KEYS : VALUES, e.at);
    };

    const fieldAccess = (e: Expr & { k: "member" }, sc: Scope): Term => {
      const whole = typeOfExpr(e.obj, sc);
      if (isTuple(whole)) {
        if (e.name === "length") return ignored(expr(e.obj, sc), { k: "num", v: whole.args.length, at: e.at });
        return reject("S0116", e.at, `a tuple has no field \`${e.name}\` that is read`, "read are `length` and its elements: `t[0]`");
      }
      if (isUrl(whole)) {
        if ((URL_PARTS as readonly string[]).includes(e.name)) return part(expr(e.obj, sc), whole, `'${e.name}`, e.at);
        return reject("S0116", e.at, `a \`URL\` has no part \`${e.name}\` that is read`, `read are ${URL_PARTS.map((p) => `\`${p}\``).join(", ")}, each a string`);
      }
      if (isCollection(whole)) {
        if (e.name === "size") return setCall("length", [part(expr(e.obj, sc), whole, whole.name === SET ? ITEMS : KEYS, e.at)], e.at);
        return reject("S0116", e.at, `a ${whole.name === SET ? "set" : "map"} has no field \`${e.name}\` that is read`, "read are `size`, and the methods `has` and `get`");
      }
      const base = place(e.obj, sc);
      if (base === null) {
        if (e.obj.k === "id" && EFFECTS.has(e.obj.name) && !sc.has(e.obj.name) && !scope.values.has(e.obj.name)) return expr(e.obj, sc);
        // A field of something computed, or of another field: there is nothing to narrow, so the value needs no name.
        const whole = expr(e.obj, sc);
        const type = typeOf(whole, sc);
        if (isMaybe(type))
          return reject("S0116", e.at, `this may be \`${plainTag(type.name)}\` here`, "its fields can be read once that is ruled out", ["bind it first: `const value: T | null = ...;` then test `value`"]);
        const decl = declOf(type);
        const only = decl?.ctors.length === 1 && type?.k === "data" && type.name !== LIST ? decl.ctors[0]! : undefined;
        if (type && toldOf(type) === e.name) return caseRead(whole, type, e.at);
        if (type?.k === "data" && type.name === LIST && e.name === "length") return call("length", [whole], e.at);
        if ((type?.k === "str" || isLiteralType(type)) && e.name === "length") return opaque(STRING_LENGTH, [convert(whole, type, tStr)], e.at);
        const shared = type && only === undefined ? inEveryCase(whole, type, e) : null;
        if (shared) return shared;
        if (only && only.fields.some((f) => f.name === e.name))
          return { k: "match", scrut: whole, arms: [{ tag: only.tag, binders: only.fields.map((f) => [f.name, `'${f.name}`] as const), body: { k: "var", name: `'${e.name}` } }], at: e.at };
        return reject("S0116", e.obj.at, "fields can only be read from a named value", "the value must be a parameter, a `const`, or a field of one", [
          "bind it first: `const value: T = ...;` then read `value.field`",
        ]);
      }
      const info = sc.get(base)!;
      const type = info.type;
      if (!type) return reject("S0116", e.obj.at, `the type of \`${base}\` is not known here`, "reading a field needs the value's type", [`give \`${base}\` a type annotation where it is declared`]);
      if (type.k === "data" && type.name === LIST) {
        if (e.name === "length") return call("length", [valueAt(base, sc, e.obj.at)], e.at);
        return reject("S0110", e.at, `arrays have no property \`${e.name}\` in the verifiable subset`, "arrays are taken apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`");
      }
      if (isMaybe(type))
        return reject("S0116", e.at, `\`${base}\` may be \`${plainTag(type.name)}\` here`, "its fields can be read once that is ruled out", [`test it first: \`${base} === ${plainTag(type.name)} ? ... : ... ${base}.${e.name} ...\``]);
      if ((type.k === "str" || isLiteralType(type)) && e.name === "length") return opaque(STRING_LENGTH, [convert(valueAt(base, sc, e.obj.at), type, tStr)], e.at);
      const decl = declOf(type);
      if (!decl || type.k !== "data" || isLiteralType(type)) return reject("S0110", e.at, `this value has no property \`${e.name}\` in the verifiable subset`);
      if (e.name === toldOf(type)) return info.narrowed !== undefined ? caseValue(info.narrowed, e.at) : caseRead({ k: "var", name: varOf(base, sc) }, type, e.at);
      const having = decl.ctors.filter((c) => c.fields.some((f) => f.name === e.name));
      if (having.length === 0) return reject("S0116", e.at, `no case of this type has a field \`${e.name}\``);
      if (decl.ctors.length === 1) {
        const ctor = decl.ctors[0]!;
        return {
          k: "match",
          scrut: { k: "var", name: varOf(base, sc) },
          arms: [{ tag: ctor.tag, binders: ctor.fields.map((f) => [f.name, `${base}.${f.name}`] as const), body: { k: "var", name: `${base}.${e.name}` } }],
          at: e.at,
        };
      }
      const shared = info.narrowed === undefined ? inEveryCase({ k: "var", name: varOf(base, sc), at: e.obj.at }, type, e) : null;
      if (shared) return shared;
      if (info.narrowed !== undefined) return reject("S0116", e.at, `the case "${plainTag(info.narrowed)}" has no field \`${e.name}\``, `\`${e.name}\` belongs to ${having.map((c) => `"${plainTag(c.tag)}"`).join(", ")}`);
      return reject("S0116", e.at, `\`${base}.${e.name}\` is read before the case is known`, `only ${having.map((c) => `"${plainTag(c.tag)}"`).join(", ")} ${having.length === 1 ? "has" : "have"} this field`, [
        `test the tag first: \`${base}.${caseOf(having[0]!.tag).field} === ${JSON.stringify(caseOf(having[0]!.tag).value)} ? ... ${base}.${e.name} ... : ...\``,
      ]);
    };

    /** The type of a term, if it has one as far as can be seen from here. The kernel checks everything again. */
    const typeOf = (t: Term, sc: Scope): Type | undefined => {
      const vars = new Map<string, Type>();
      for (const [path, info] of sc) if (info.type) vars.set(info.name ?? path, info.type);
      try {
        return synth({ prog: signatureProgram, vars, tvars, compares: true }, t);
      } catch (err) {
        if (!(err instanceof KernelFail)) throw err;
        return undefined;
      }
    };
    const typeOfExpr = (e: Expr, sc: Scope): Type | undefined => {
      // What is nested is asked about at every level around it.
      const known = types.get(e);
      if (known?.sc === sc) return known.type;
      let type: Type | undefined;
      try {
        type = typeOf(expr(e, sc), sc);
      } catch (err) {
        if (!(err instanceof Reject)) throw err;
      }
      types.set(e, { sc, type });
      return type;
    };
    const types = new WeakMap<Expr, { readonly sc: Scope; readonly type: Type | undefined }>();
    /** Is this a boolean by the way it is written? */
    const isTest = (e: Expr): boolean =>
      e.k === "bool" || (e.k === "unary" && e.op === "!") || (e.k === "binary" && (["===", "!==", "==", "!=", "<", "<=", ">", ">="].includes(e.op) || ((e.op === "&&" || e.op === "||") && isTest(e.l) && isTest(e.r))));

    /** A value of one of these types has to be told what it is for: `"a"` is a string, or a case of `"a" | "b"`. */
    const needsType = (t: Type | undefined): boolean => t?.k === "str" || t?.k === "data";
    /** Expressions that mean different things for different types. */
    const isOpen = (e: Expr, sc: Scope): boolean => e.k === "str" || e.k === "object" || e.k === "array" || missingOf(e, sc) !== null || (e.k === "as" && e.how !== "type" && isOpen(e.e, sc)) || (e.k === "cond" && (isOpen(e.t, sc) || isOpen(e.e, sc)));

    /** The string that a value of a literal type is. */
    const asString = (t: Term, type: Type & { k: "data" }): Term => ({ k: "match", scrut: t, arms: declOf(type)!.ctors.map((c) => ({ tag: c.tag, binders: [], body: { k: "str", v: plainTag(c.tag) } as Term })), ...(t.at ? { at: t.at } : {}) });

    /**
     * Turns a value of type `have` into the same value at type `want`, where
     * TypeScript does so without a word: a literal type to a larger one or to
     * `string`, and `T` to `T | null`. Anything else is left as it is, for the
     * kernel to accept or reject.
     */
    const convert = (t: Term, have: Type | undefined, want: Type): Term => {
      if (!have || have.k === "never" || typeKey(have) === typeKey(want)) return t;
      const at = t.at ?? { file, start: 0, end: 0 };
      if (isLiteralType(have) && want.k === "str") return asString(t, have);
      if (isLiteralType(have) && isLiteralType(want)) {
        const cases = declOf(have)!.ctors;
        if (!cases.every((c) => declOf(want)!.ctors.some((w) => w.tag === c.tag))) return t;
        return { k: "match", scrut: t, arms: cases.map((c) => ({ tag: c.tag, binders: [], body: { k: "ctor", tag: c.tag, fields: [] } as Term })), at };
      }
      // An array, a set or a map given where an `Iterable` is wanted: what it would go through.
      if (isIterable(want) && have.k === "data" && (have.name === LIST || isCollection(have))) {
        const elems = have.name === LIST ? { list: t, of: have.args[0]! } : have.name === SET ? { list: part(t, have, ITEMS, at), of: have.args[0]! } : { list: setCall("pairs", [part(t, have, KEYS, at), part(t, have, VALUES, at)], at), of: tupleType([have.args[0]!, have.args[1]!]) };
        return typed({ k: "ctor", tag: ITERABLE, fields: [[ITEMS, convert(elems.list, tList(elems.of), tList(want.args[0]!))]], at }, want);
      }
      if (isCollection(have) && isCollection(want) && have.name === want.name) {
        // Literals read as strings stay apart, so nothing comes together and the order stays.
        const decl = declOf(have)!;
        const fields = decl.ctors[0]!.fields.map((f, i): readonly [string, Term] => {
          const [from, to] = have.name === SET || i === 0 ? [have.args[0]!, want.args[0]!] : [have.args[1]!, want.args[1]!];
          return [f.name, convert(part(t, have, f.name, at), tList(from), tList(to))];
        });
        return typed({ k: "ctor", tag: have.name, fields, at }, want);
      }
      if (have.k === "data" && want.k === "data" && have.name === LIST && want.name === LIST) {
        // Element by element, when the elements are read as another type.
        const item: Term = { k: "var", name: "'item" };
        const body = convert(item, have.args[0], want.args[0]!);
        return body === item ? t : call("map", [t, { k: "lam", params: [{ name: "'item", type: have.args[0]! }], body, at }], at);
      }
      const [from, to] = [declOf(have), declOf(want)];
      // Object types with the same fields are one type to TypeScript, whatever they are called. With more fields
      // the value would not be the same: `eq`, for one, sees them all.
      if (from && to && have.k === "data" && want.k === "data" && have.name !== want.name && have.name !== LIST && want.name !== LIST && !isMaybe(have) && !isMaybe(want) && !isLiteralType(have) && !isLiteralType(want) && !to.includes?.includes(have.name)) {
        const fields = (c: Ctor): string => c.fields.map((f) => f.name).sort().join(",");
        if (!from.ctors.every((c) => to.ctors.some((d) => d.tag === c.tag && fields(d) === fields(c)))) return t;
        return {
          k: "match",
          scrut: t,
          arms: from.ctors.map((c) => {
            const wanted = new Map(ctorFields(to, to.ctors.find((d) => d.tag === c.tag)!, want.args).map((f) => [f.name, f.type] as const));
            const held = ctorFields(from, c, have.args);
            return {
              tag: c.tag,
              binders: held.map((f) => [f.name, `'${f.name}`] as const),
              body: typed({ k: "ctor", tag: c.tag, fields: held.map((f) => [f.name, convert({ k: "var", name: `'${f.name}` }, f.type, wanted.get(f.name)!)] as const) }, want),
            };
          }),
          at,
        };
      }
      if (isMaybe(want)) {
        if (!isMaybe(have) || (have.name === MISSING.null && want.name === MISSING.undefined)) return some(convert(t, have, want.args[0]!), want, at);
        if (have.name !== want.name || !needsType(want.args[0]) || typeKey(have.args[0]!) === typeKey(want.args[0]!)) return t;
        const value: Term = { k: "var", name: "'value" };
        return { k: "match", scrut: t, arms: [{ tag: have.name, binders: [], body: { k: "ctor", tag: have.name, fields: [] } }, { tag: `${have.name}.some`, binders: [["value", "'value"]], body: some(convert(value, have.args[0], want.args[0]!), want, at) }], at };
      }
      return t;
    };

    /** An expression where a value of type `want` is expected, if that is known. */
    const expr = (e: Expr, sc: Scope, want?: Type): Term => {
      if (!want || want.k === "tvar") return plain(e, sc, undefined);
      const missing = missingOf(e, sc);
      if (isMaybe(want) && missing) {
        if (want.name === MISSING[missing]) return { k: "ctor", tag: want.name, fields: [], at: e.at };
        return isMaybe(want.args[0]) ? some(expr(e, sc, want.args[0]), want, e.at) : reject("S0120", e.at, `\`${missing}\` is not expected here`, `only \`${plainTag(want.name)}\` or a value`);
      }
      if (e.k === "str" && isLiteralType(want)) {
        const tag = literalTag(e.v);
        if (!declOf(want)!.ctors.some((c) => c.tag === tag)) return reject("S0139", e.at, `${tag} is not one of \`${want.name}\``);
        return { k: "ctor", tag, fields: [], at: e.at };
      }
      // The field that tells cases apart, where the strings it can hold are wanted as such.
      if (e.k === "member" && !e.optional && isLiteralType(want)) {
        const type = typeAt(e.obj, sc) ?? typeOfExpr(e.obj, sc);
        const decl = type && toldOf(type) === e.name ? declOf(type) : undefined;
        if (decl && decl.ctors.every((c) => typeof caseOf(c.tag).value === "string" && declOf(want)!.ctors.some((w) => w.tag === literalTag(plainTag(c.tag)))))
          return { k: "match", scrut: expr(e.obj, sc), arms: decl.ctors.map((c) => ({ tag: c.tag, binders: [], body: { k: "ctor", tag: literalTag(plainTag(c.tag)), fields: [] } as Term })), at: e.at };
      }
      if (e.k === "as" && e.how !== "type") return expr(e.e, sc, want);
      if (e.k === "cond" || (e.k === "binary" && (e.op === "??" || e.op === "||"))) return plain(e, sc, want);
      if (isMaybe(want) && (e.k === "str" || e.k === "object" || e.k === "array")) return some(expr(e, sc, want.args[0]), want, e.at);
      const t = plain(e, sc, want);
      return needsType(want) && e.k !== "str" && e.k !== "object" && e.k !== "array" ? convert(t, typeOf(t, sc), want) : t;
    };

    /** Says what type a value has, where the kernel would have to guess: `"a"` can be a case of several types. */
    const typed = (t: Term, type: Type): Term => (t.k === "ctor" || t.k === "if" || t.k === "match" ? { k: "let", name: "'typed", type, value: t, body: { k: "var", name: "'typed" }, ...(t.at ? { at: t.at } : {}) } : t);

    /** Two values that are compared, brought to one type. */
    const alike = (l: Expr, r: Expr, sc: Scope): { terms: [Term, Term]; type: Type | undefined } => {
      if (isOpen(l, sc) && !isOpen(r, sc)) {
        const { terms, type } = alike(r, l, sc);
        return { terms: [terms[1], terms[0]], type };
      }
      const a = expr(l, sc);
      const ta = typeOf(a, sc);
      // A literal that is none of the cases of the other side is compared as a string.
      const literal = r.k === "str" && isLiteralType(ta) && !declOf(ta)!.ctors.some((c) => c.tag === literalTag(r.v));
      const b = isOpen(r, sc) && ta && !literal ? typed(expr(r, sc, ta), ta) : expr(r, sc);
      const tb = typeOf(b, sc);
      if (!ta || !tb || typeKey(ta) === typeKey(tb)) return { terms: [a, b], type: ta ?? tb };
      if (isMaybe(ta) || isMaybe(tb)) {
        const type = isMaybe(ta) ? ta : (tb as Type);
        return { terms: [typed(convert(a, ta, type), type), typed(convert(b, tb, type), type)], type };
      }
      if (isLiteralType(ta) || isLiteralType(tb)) return { terms: [convert(a, ta, tStr), convert(b, tb, tStr)], type: tStr };
      return { terms: [a, b], type: ta };
    };

    /** `a === b` for values of a type with `null` or `undefined` around numbers, as JavaScript has it. */
    const sameOrMissing = (a: Term, b: Term, type: Type & { k: "data" }, at: Span): Term => {
      const inner = type.args[0]!;
      const some = `${type.name}.some`;
      const [x, y] = [`'l${type.name}`, `'r${type.name}`];
      const both = isMaybe(inner) ? sameOrMissing({ k: "var", name: x }, { k: "var", name: y }, inner, at) : ({ k: "prim", op: "feq", args: [{ k: "var", name: x }, { k: "var", name: y }], at } as Term);
      const side = (missing: Term, there: Term): Term => ({ k: "match", scrut: b, arms: [{ tag: type.name, binders: [], body: missing }, { tag: some, binders: [["value", y]], body: there }], at });
      return { k: "match", scrut: a, arms: [{ tag: type.name, binders: [], body: side(TRUE, FALSE) }, { tag: some, binders: [["value", x]], body: side(FALSE, both) }], at };
    };

    /**
     * `x! < y` where `x` may be `undefined`: JavaScript compares `NaN` then, which is never
     * less, nor more, nor equal. So it is `x !== undefined && x < y`. Not for `null`, which is `0`.
     */
    const pastMissing = (e: Expr & { k: "binary" }, sc: Scope): Expr | null => {
      const side = e.l.k === "nonnull" ? "l" : e.r.k === "nonnull" ? "r" : null;
      if (side === null) return null;
      const bare = (e[side] as Expr & { k: "nonnull" }).e;
      const type = typeOfExpr(bare, sc);
      if (!isMaybe(type) || type.name !== MISSING.undefined || isMaybe(type.args[0]) || place(bare, sc) === null) return null;
      const there: Expr = { k: "binary", op: "!==", l: bare, r: { k: "id", name: "undefined", at: e.at }, at: e.at, opAt: e.opAt };
      return { k: "binary", op: "&&", l: there, r: { ...e, [side]: bare }, at: e.at, opAt: e.opAt };
    };

    /** `===` between two values. It compares objects by identity, so for data only `eq` will do. */
    const equal = (e: Expr & { k: "binary" }, sc: Scope, numeric: boolean): Term => {
      const missing = missingOf(e.l, sc) ?? missingOf(e.r, sc);
      const other = missing ? typeOfExpr(missingOf(e.l, sc) ? e.r : e.l, sc) : undefined;
      if (missing && other && !isMaybe(other)) {
        // A test on the way here has ruled it out: the answer is known.
        const path = place(missingOf(e.l, sc) ? e.r : e.l, sc);
        if (path !== null && sc.get(path)?.gone?.includes(missing)) return FALSE;
        return reject("S0116", e.at, `this is never \`${missing}\``, `its type does not include \`${missing}\``);
      }
      const { terms, type } = alike(e.l, e.r, sc);
      const inner = isMaybe(type) ? (isMaybe(type.args[0]) ? type.args[0].args[0] : type.args[0]) : undefined;
      if (missing && !inner) return reject("S0116", e.at, `this is never \`${missing}\``, type ? `its type does not include \`${missing}\`` : "its type is not known here");
      if (!inner) return { k: "prim", op: numeric ? "feq" : isLiteralType(type) ? "eq" : "eqPrim", args: terms, at: e.at };
      // Numbers that may be missing: missing is only missing of the same kind, and numbers are compared by IEEE `===`.
      if (!missing && inner.k === "num") return sameOrMissing(terms[0], terms[1], type as Type & { k: "data" }, e.at);
      if (!missing && inner.k === "data" && !isLiteralType(inner)) return reject("T0141", e.at, "`===` compares object identity in JavaScript", undefined, ["use `eq(a, b)` from nocap-ts for structural equality"]);
      return { k: "prim", op: "eq", args: terms, at: e.at };
    };

    /** The function that a call calls, as far as its parameters can be seen. */
    const parametersOf = (fn: Expr, sc: Scope): readonly (Type | undefined)[] => {
      const path = place(fn, sc);
      const b = path === null ? bindingOf(fn, sc) : null;
      if (b?.k === "def") {
        const def = signatureOf(b.key);
        const names = new Set(def?.tparams ?? []);
        return (def?.params ?? []).map((p) => (mentionsAny(p.type, names) ? undefined : p.type));
      }
      if (fn.k === "arrow") return paramsOf(fn, sc).params.map((p) => p.type);
      const type = path !== null ? sc.get(path)?.type : undefined;
      return type?.k === "fn" ? type.params : [];
    };

    /** `want` is passed on to the parts that decide the value. */
    const plain = (e: Expr, sc: Scope, want: Type | undefined): Term => {
      switch (e.k) {
        case "bigint":
          return { k: "int", v: e.v, at: e.at };
        case "num": {
          const value = Number(e.text.replace(/_/g, ""));
          if (Number.isNaN(value)) return reject("S0109", e.at, `the number literal \`${e.text}\` is not in a form the verifier reads`, "decimal, hexadecimal, octal and binary literals are supported");
          return { k: "num", v: value, at: e.at };
        }
        case "str":
          return { k: "str", v: e.v, at: e.at };
        case "regex":
          return reject("S0113", e.at, "a regular expression as a value is outside the verifiable subset", "read are `/a/.test(text)`, and one given to `replace`, `split` or `search`");
        case "bool":
          return { k: "bool", v: e.v, at: e.at };
        case "id": {
          if (sc.has(e.name)) return narrowedTo(e.name, sc, e.at, want) ?? valueAt(e.name, sc, e.at);
          const b = scope.values.get(e.name);
          if (b) return useBinding(b, e.name, e.at);
          if (e.name === "undefined" || e.name === "null")
            return reject("S0120", e.at, `nothing here says that \`${e.name}\` is expected`, "the type it belongs to cannot be seen", ["give the value a type: `const x: bigint | null = null;`"]);
          if (e.name === "NaN") return { k: "num", v: NaN, at: e.at };
          if (e.name === "Infinity") return { k: "num", v: Infinity, at: e.at };
          if (EFFECTS.has(e.name))
            return reject("S0111", e.at, `\`${e.name}\` has effects, which are outside the verifiable subset`, "verified functions depend only on their arguments", [
              "do input and output outside the functions that laws mention, and pass the data in as arguments",
            ]);
          if (BUILTINS.has(e.name))
            return reject("S0131", e.at, `the JavaScript built-in \`${e.name}\` is outside the verifiable subset`, "its behaviour is not defined in the calculus", [
              "write the function you need in the subset, or take one from the prelude",
            ]);
          return reject("S0201", e.at, `unknown name \`${e.name}\``, "not a parameter, a `const`, or a declaration of this module");
        }
        case "unary": {
          if (e.op === "typeof") return reject("S0119", e.at, "`typeof` is outside the verifiable subset", "types are known statically here", ['read is a comparison such as `typeof x === "string"`']);
          if (e.op === "!") {
            const arg = expr(e.arg, sc);
            const type = typeOf(arg, sc);
            return !type || type.k === "bool" ? { k: "prim", op: "not", args: [arg], at: e.at } : cond(e.arg, sc, () => FALSE, () => TRUE);
          }
          if (e.arg.k === "bigint") return { k: "int", v: -e.arg.v, at: e.at };
          const arg = expr(e.arg, sc);
          if (arg.k === "num") return { k: "num", v: -arg.v, at: e.at };
          return { k: "prim", op: kindOf(e.arg, sc) === "num" ? "fneg" : "neg", args: [arg], at: e.at };
        }
        case "cond":
          return cond(
            e.c,
            sc,
            (s) => expr(e.t, s, want),
            (s) => expr(e.e, s, want),
          );
        case "binary": {
          const two = (): [Term, Term] => [expr(e.l, sc), expr(e.r, sc)];
          // Whether this is the number or the bigint operation: decided from the types that can be seen here.
          const numeric = (): boolean => kindOf(e.l, sc) === "num" || kindOf(e.r, sc) === "num";
          const ofStrings = (): boolean => emptiness(e, sc) !== null || (kindOf(e.l, sc) === "str" && kindOf(e.r, sc) === "str");
          /** `a < b` on strings. `a <= b` is `!(b < a)`, as any two of them are in order. */
          const order = (orEqual: boolean): Term => {
            const text = emptiness(e, sc);
            if (text) return isEmpty(text, e.at);
            const [l, r] = [e.l, e.r].map((x) => expr(x, sc, tStr)) as [Term, Term];
            const down = e.op === ">" || e.op === ">=";
            const less = opaque(STRING_LESS, down !== orEqual ? [r, l] : [l, r], e.at);
            return orEqual ? { k: "prim", op: "not", args: [less], at: e.at } : less;
          };
          const compare = (op: string): Term => {
            switch (op) {
              case "<":
                if (ofStrings()) return order(false);
                return { k: "prim", op: numeric() ? "flt" : "lt", args: two(), at: e.at };
              case "<=":
                if (ofStrings()) return order(true);
                return { k: "prim", op: numeric() ? "fle" : "le", args: two(), at: e.at };
              case ">": {
                if (narrowingTest(e, sc)) return cond(e, sc, () => TRUE, () => FALSE);
                if (ofStrings()) return order(false);
                const [l, r] = two();
                return { k: "prim", op: numeric() ? "flt" : "lt", args: [r, l], at: e.at };
              }
              default: {
                if (ofStrings()) return order(true);
                const [l, r] = two();
                return { k: "prim", op: numeric() ? "fle" : "le", args: [r, l], at: e.at };
              }
            }
          };
          switch (e.op) {
            case "&&":
              // The value is the left side when that counts as false: `undefined`, for one, and not `false`.
              if (leftOf(e, sc).k !== "bool") return reject("S0120", e.l.at, "the left side of `&&` is not a boolean, and the result is used as a value", "when it counts as false, it is what `&&` gives", ["compare it: `x !== null && ...`, or write `x ? ... : ...`"]);
              return cond(e.l, sc, (s) => expr(e.r, s), () => FALSE);
            case "||": {
              const l = leftOf(e, sc);
              return l.k === "bool" ? anyOf(disjuncts(e), 0, sc) : orElse(e, l, sc, want);
            }
            case "===":
            case "!==": {
              if (typeTest(e, sc) || closedIn(e, sc) !== null || narrowingTest(e, sc)) return cond(e, sc, () => TRUE, () => FALSE);
              const text = emptiness(e, sc);
              if (text) return isEmpty(text, e.at);
              const eq = equal(e, sc, numeric());
              return e.op === "===" ? eq : { k: "prim", op: "not", args: [eq], at: e.at };
            }
            case "??": {
              const l = expr(e.l, sc);
              const type = typeOf(l, sc);
              // A field or an element may be there for certain only because of a test above. Then the other side is not used.
              // So may a name, once a test has ruled out what it could be missing as.
              const ruledOut = e.l.k === "id" && (sc.get(e.l.name)?.gone?.length ?? 0) > 0;
              if (type && !isMaybe(type) && (e.l.k !== "id" || ruledOut)) return want ? expr(e.l, sc, want) : l;
              if (!isMaybe(type)) return reject("S0116", e.l.at, type ? "this is never `null` or `undefined`" : "the type of this value is not known here", type ? "so what follows `??` is never used" : "`??` needs to know what may be missing");
              // Both `null` and `undefined` give the right side.
              const inner = isMaybe(type.args[0]) ? type.args[0] : undefined;
              const value = (inner ?? type).args[0]!;
              const right = expr(e.r, sc, want ?? (isOpen(e.r, sc) ? value : undefined));
              const result = want ?? typeOf(right, sc) ?? value;
              const found = convert({ k: "var", name: "'value" }, value, result);
              const pick = (t: Term, of: Type & { k: "data" }, then: Term): Term => ({ k: "match", scrut: t, arms: [{ tag: of.name, binders: [], body: right }, { tag: `${of.name}.some`, binders: [["value", "'value"]], body: then }], at: e.at });
              return pick(l, type, inner ? pick({ k: "var", name: "'value" }, inner, found) : found);
            }
            case "+":
              if (kindOf(e, sc) === "str") {
                const [l, r] = two();
                const [tl, tr] = [typeOf(l, sc), typeOf(r, sc)];
                // Without a string on either side JavaScript adds numbers, also for `true + null`.
                if (![tl, tr].some((t) => t?.k === "str" || isLiteralType(t))) return reject("S0112", e.opAt, "neither side of this `+` is known to be a string", "JavaScript then adds numbers");
                return { k: "prim", op: "concat", args: [textOf(l, tl, e.l.at), textOf(r, tr, e.r.at)], at: e.at };
              }
              return { k: "prim", op: numeric() ? "fadd" : "add", args: two(), at: e.at };
            case "-":
              return { k: "prim", op: numeric() ? "fsub" : "sub", args: two(), at: e.at };
            case "*":
              return { k: "prim", op: numeric() ? "fmul" : "mul", args: two(), at: e.at };
            case "<":
            case "<=":
            case ">":
            case ">=": {
              const checked = pastMissing(e, sc);
              if (checked) return expr(checked, sc, want);
              return compare(e.op);
            }

            case "/":
            case "%":
              if (numeric()) return { k: "prim", op: e.op === "/" ? "fdiv" : "fmod", args: two(), at: e.at };
              return reject("S0112", e.opAt, `the operator \`${e.op}\` on bigint is outside the verifiable subset`, "on bigint it throws when the divisor is zero", [
                "write the operation as a recursive function that returns a tagged union for the failing case",
                "on `number` it is allowed: if these operands are numbers, give them a type the verifier can see",
              ]);
            case "**":
              return reject("S0112", e.opAt, "the operator `**` is outside the verifiable subset", "on bigint it throws for a negative exponent, and on number its result is not exactly specified", [
                "write the power as a recursive function",
              ]);
            case "==":
            case "!=":
              return cond(loosely(e, sc), sc, () => TRUE, () => FALSE);
            default:
              return reject("S0126", e.opAt, `the operator \`${e.op}\` is outside the verifiable subset`);
          }
        }
        case "member": {
          const path = place(e, sc);
          if (path !== null) return narrowedTo(path, sc, e.at, want) ?? valueAt(path, sc, e.at);
          if (isMath(e.obj, sc)) {
            if (Object.hasOwn(MATH_CONSTANTS, e.name)) return { k: "num", v: MATH_CONSTANTS[e.name]!, at: e.at };
            return reject("S0131", e.at, `\`Math.${e.name}\` is outside the verifiable subset`, "only what the language specifies exactly is admitted", [MATH_HELP]);
          }
          const b = bindingOf(e, sc);
          if (b) return useBinding(b, e.name, e.at);
          return fieldAccess(e, sc);
        }
        case "index": {
          const path = place(e, sc);
          if (path !== null) return valueAt(path, sc, e.at);
          const obj = expr(e.obj, sc);
          const type = typeOf(obj, sc);
          const decl = declOf(type);
          const key = e.index.k === "str" ? undefined : typeOfExpr(e.index, sc);
          // `LABELS[role]`: one field for each string that the index can be.
          if (isLiteralType(key) && decl?.ctors.length === 1 && type?.k === "data" && type.name !== LIST && !isLiteralType(type) && !isBuiltin(type) && toldOf(type) === null) {
            const ctor = decl.ctors[0]!;
            const strings = stringsOf(key)!;
            const unknown = strings.find((s) => !ctor.fields.some((f) => f.name === s));
            if (unknown !== undefined) return reject("S0116", e.at, `this value has no field \`${unknown}\``);
            return {
              k: "match",
              scrut: expr(e.index, sc),
              arms: strings.map((s) => ({ tag: literalTag(s), binders: [], body: { k: "match", scrut: obj, arms: [{ tag: ctor.tag, binders: ctor.fields.map((f) => [f.name, `'${f.name}`] as const), body: { k: "var", name: `'${s}` } }], at: e.at } as Term })),
              at: e.at,
            };
          }
          if (isTuple(type)) {
            const n = e.index.k === "num" && /^\d+$/.test(e.index.text) ? Number(e.index.text) : -1;
            if (n < 0 || n >= type.args.length) return reject("S0116", e.at, "this index into a tuple is outside the verifiable subset", `read are the numbers 0 to ${type.args.length - 1}, written out`);
            return part(obj, type, String(n), e.at);
          }
          if (type?.k === "data" && type.name === LIST && key?.k === "num") {
            const elem = type.args[0]!;
            if (want && !isMaybe(want)) return reject("S0116", e.at, "this index may be past the end of the array", "then the value is `undefined`", ["`xs[0]` is there in the branch where `xs.length === 0` is false", "give what follows a type with `undefined`, or recurse on `xs.slice(1)`"]);
            if (missesAlready(elem)) return reject("S0138", e.at, "an index into an array that can hold `undefined` is outside the verifiable subset", "one that is there could not be told from one that is not");
            return call("at", [obj, expr(e.index, sc)], e.at);
          }
          return reject("S0116", e.at, "this index is outside the verifiable subset", "read are a number into an array, and a string of a literal type into an object type with a field for each", [
            "`xs[0]` is there in the branch where `xs.length === 0` is false",
            "for other positions, recurse on `xs.slice(1)`",
          ]);
        }
        case "template":
          return e.values
            .map((x, i): Term => {
              const t = expr(x, sc);
              return { k: "prim", op: "concat", args: [textOf(t, typeOf(t, sc), x.at), { k: "str", v: e.texts[i + 1]! }], at: e.at };
            })
            .reduce<Term>((l, r) => ({ k: "prim", op: "concat", args: [l, r], at: e.at }), { k: "str", v: e.texts[0]!, at: e.at });
        case "as": {
          if (e.how === "const" && e.e.k === "str" && !want) return typed({ k: "ctor", tag: literalTag(e.e.v), fields: [], at: e.at }, literals([e.e.v]));
          if (e.how !== "type") return expr(e.e, sc, want);
          const type = resolveType(file, e.type!, tvars);
          if (isMutable(file, e.type!)) return reject("S0108", e.at, "`as` is outside the verifiable subset", "a cast to a type that can be changed takes `readonly` away");
          // A cast is read where the value has the type already, as far as can be seen: it changes nothing then.
          const value = expr(e.e, sc, type);
          const cast: Term = { k: "let", name: "'typed", type, value: convert(value, typeOf(value, sc), type), body: { k: "var", name: "'typed" }, at: e.at };
          // The kernel checks the value against the type it is given here.
          if (typeOf(cast, sc) === undefined) {
            const have = typeOfExpr(e.e, sc);
            return reject("S0108", e.at, "this cast claims a type that the value is not shown to have", have ? `it is a \`${showType(have)}\` here, and that is not always a \`${showType(type)}\`` : "the type of the value cannot be told here", ["test the value first, so that its type is known: `x.kind === \"a\"`, `typeof x === \"string\"`", "or give it the right type where it is made"]);
          }
          return cast;
        }
        case "nonnull": {
          const type = typeOfExpr(e.e, sc);
          // What cannot be read at all has a reason of its own.
          if (!type) expr(e.e, sc);
          if (!type || isMaybe(type))
            return reject("S0108", e.at, "the non-null assertion `!` is outside the verifiable subset", "an assertion can claim something that is not true: nothing here rules out that the value is missing", [
              "take arrays apart with `xs.length === 0`, and test for `null` or `undefined` first",
            ]);
          return expr(e.e, sc, want);
        }
        case "chain":
          return chain(e.e, sc, want);
        case "call": {
          const path = place(e, sc);
          if (path !== null) return valueAt(path, sc, e.at);
          const b = bindingOf(e.fn, sc);
          if (b?.k === "api") {
            if (b.name === "eq" && e.args.length === 2) {
              const { terms, type } = alike(e.args[0]!, e.args[1]!, sc);
              // It has no fields of its own, so JavaScript's `eq` finds every two equal.
              if (type && mentionsUrl(type)) return reject("T0141", e.at, "`eq` does not look into a `URL`", "in JavaScript it has no fields of its own, so any two are equal to it", ["compare their parts: `a.href === b.href`"]);
              return { k: "prim", op: "eq", args: terms, at: e.at };
            }
            const args = e.args.map((a) => expr(a, sc, b.name === "concat" ? tStr : undefined));
            const arity = (n: number): void => {
              if (args.length !== n) reject("S0130", e.at, `\`${b.name}\` takes ${n} arguments, found ${args.length}`);
            };
            switch (b.name) {
              case "eq":
                arity(2);
                return { k: "prim", op: "eq", args, at: e.at };
              case "concat":
                arity(2);
                return { k: "prim", op: "concat", args, at: e.at };
              case "implies":
                arity(2);
                // JavaScript evaluates the second argument even when the first is false, so a call
                // in it must also end then. The value is dropped, and evaluation never sees it.
                return { k: "if", cond: args[0]!, then: args[1]!, else: body && refsOf(args[1]!).size > 0 ? ignored(args[1]!, TRUE) : TRUE, at: e.at };
              default:
                return reject("S0130", e.at, `\`${b.name}\` is not a value`, "it belongs in a laws or proofs file, at the top level");
            }
          }
          if (e.fn.k === "member" && !b && isMath(e.fn.obj, sc)) {
            const name = e.fn.name;
            if (name === "random")
              return reject("S0111", e.at, "`Math.random` has effects, which are outside the verifiable subset", "verified functions depend only on their arguments", ["pass the random value in as an argument"]);
            const op = Object.hasOwn(MATH_FUNCTIONS, name) ? MATH_FUNCTIONS[name]! : undefined;
            if (!op)
              return reject("S0131", e.at, `\`Math.${name}\` is outside the verifiable subset`, "its result is not exactly specified, so it can differ between machines", [MATH_HELP]);
            if (e.args.length !== op[1]) return reject("S0131", e.at, `\`Math.${name}\` takes exactly ${op[1]} argument(s) in the verifiable subset, found ${e.args.length}`);
            return { k: "prim", op: op[0], args: e.args.map((a) => expr(a, sc)), at: e.at };
          }
          if (e.fn.k === "member" && !b) {
            const m = e.fn.name;
            // An unknown name or a global: the error is about that. `NaN` and `Infinity` are values, with methods like any other.
            const regex = m === "test" ? regexOf(e.fn.obj, sc) : null;
            if (regex !== null) {
              const o = regexMethod("test", regex);
              if (!o || e.args.length !== 1) return reject("S0113", e.at, "this use of a regular expression is outside the verifiable subset", "with the flag `g` or `y` it goes on where the last call ended");
              return opaque(o, [expr(e.args[0]!, sc, tStr)], e.at);
            }
            const known = builtin(e, sc);
            if (known) return known;
            if (e.fn.obj.k === "id" && !sc.has(e.fn.obj.name) && !scope.values.has(e.fn.obj.name)) expr(e.fn.obj, sc);
            const called = method(e, e.fn, sc, want);
            if (called) return called;
            return reject("S0110", e.at, `the method \`${m}\` is outside the verifiable subset`, "methods are not defined in the calculus", [(Object.hasOwn(METHOD_HELP, m) ? METHOD_HELP[m] : undefined) ?? "call a function declared in a verified module instead"]);
          }
          const known = builtin(e, sc);
          if (known) return known;
          const params = parametersOf(e.fn, sc);
          const args = e.args.map((a, i) => expr(a, sc, params[i]));
          // An argument that is left out is `undefined`.
          for (let i = args.length; i < params.length; i++) {
            const type = params[i];
            if (type?.k !== "data" || type.name !== MISSING.undefined) break;
            args.push({ k: "ctor", tag: type.name, fields: [], at: e.at });
          }
          return { k: "app", fn: expr(e.fn, sc), args, at: e.at };
        }
        case "object": {
          if (e.props.some((p) => p.spread)) return spreadObject(e, sc, want);
          if (!want && !e.props.some((p) => p.name === "tag" && namesCase(p.value))) {
            // Nothing says what it is for. If one declared type has just these fields it is that, and else a type of its own.
            const names = e.props.map((p) => p.name).sort().join(",");
            const same = [...datas.values()].filter((d) => !d.name.startsWith("{") && d.ctors.length === 1 && d.ctors[0]!.tag === "" && d.ctors[0]!.fields.map((f) => f.name).sort().join(",") === names);
            if (same.length === 1 && same[0]!.tparams.length === 0) {
              const type: Type = { k: "data", name: same[0]!.name, args: [] };
              return typed(plain(e, sc, type), type);
            }
            if (same.length === 0 && new Set(e.props.map((p) => p.name)).size === e.props.length && e.props.every((p) => isField(p.name))) {
              const fields = e.props.map((p) => ({ name: p.name, value: expr(p.value, sc) }));
              const types = fields.map((f) => typeOf(f.value, sc));
              if (types.every((t) => t !== undefined && t.k !== "fn" && !hasFn(t)))
                return typed({ k: "ctor", tag: "", fields: fields.map((f) => [f.name, f.value] as const), at: e.at }, anonymous([{ tag: "", fields: fields.map((f, i) => ({ name: f.name, type: types[i]! })) }]));
            }
          }
          const told = declOf(want) && want?.k === "data" && want.name !== LIST ? toldOf(want) : "tag";
          const tagProp = told === null ? undefined : e.props.find((p) => p.name === told);
          let own = tagProp?.value;
          while (own?.k === "as" && own.how !== "type") own = own.e;
          if (tagProp && own && own.k !== "str" && own.k !== "bool" && declOf(want) && want?.k === "data") {
            // Which case it is depends on a value: one of the strings there are.
            const known = declOf(want)!.ctors.map((c) => caseOf(c.tag).value);
            const type = known.every((x) => typeof x === "string") ? literals(known as string[]) : undefined;
            const value = type && expr(own, sc, type);
            if (value && typeKey(typeOf(typed(value, type), sc) ?? tNum) === typeKey(type))
              return { k: "match", scrut: typed(value, type), arms: stringsOf(type)!.map((v) => ({ tag: literalTag(v), binders: [], body: typed(plain({ ...e, props: e.props.map((p) => (p === tagProp ? { ...p, value: { k: "str", v, at: p.at } as const } : p)) }, sc, want), want) })), at: e.at };
          }
          if (tagProp && own?.k !== "str" && own?.k !== "bool") return reject("S0118", tagProp.at, `the \`${tagProp.name}\` of a value must be a string literal`, "the case must be known where the value is built");
          if (own?.k === "str" && !isTag(own.v)) return reject("S0118", tagProp!.at, `the tag "${own.v}" is not a name`);
          const seen = new Set<string>();
          for (const p of e.props) {
            if (seen.has(p.name)) reject("S0118", p.at, `the field \`${p.name}\` is given twice`);
            seen.add(p.name);
          }
          const tag = tagProp && (own?.k === "str" || own?.k === "bool") ? caseTag(tagProp.name, own.v) : "";
          const decl = declOf(want);
          const ctor = decl?.ctors.find((c) => c.tag === tag);
          const expected = new Map(decl && ctor && want?.k === "data" ? ctorFields(decl, ctor, want.args).map((f) => [f.name, f.type] as const) : []);
          const fields = e.props.filter((p) => p !== tagProp).map((p) => [p.name, expr(p.value, sc, expected.get(p.name))] as const);
          // An optional field that is left out is `undefined`.
          const left = [...expected].filter(([name, type]) => type.k === "data" && type.name === MISSING.undefined && !seen.has(name)).map(([name]) => [name, { k: "ctor", tag: MISSING.undefined, fields: [] } as Term] as const);
          return { k: "ctor", tag, fields: [...fields, ...left], at: e.at };
        }
        case "array": {
          if (isTuple(want)) {
            if (e.items.length !== want.args.length || e.items.some((x) => x.spread)) return reject("S0118", e.at, `a tuple of ${want.args.length} elements is written \`[${want.args.map((_, i) => `e${i}`).join(", ")}]\``, "each element in its place, without `...`");
            return typed({ k: "ctor", tag: want.name, fields: e.items.map((x, i) => [String(i), expr(x.e, sc, want.args[i])] as const), at: e.at }, want);
          }
          let out: Term = { k: "ctor", tag: NIL, fields: [], at: e.at };
          const items = [...e.items];
          const last = items[items.length - 1];
          const list = want?.k === "data" && want.name === LIST ? want : undefined;
          if (last?.spread) {
            out = spreadOf(last.e, sc) ?? expr(last.e, sc, list);
            items.pop();
          }
          for (const item of items.reverse()) {
            if (item.spread) {
              out = call("concat", [spreadOf(item.e, sc) ?? expr(item.e, sc, list), out], e.at);
              continue;
            }
            out = { k: "ctor", tag: CONS, fields: [["head", expr(item.e, sc, list?.args[0])], ["tail", out]], at: e.at };
          }
          return out;
        }
        case "new":
          return built(e, sc, want);
        case "arrow": {
          if (e.tparams.length) return reject("S0125", e.at, "generic arrow functions are only supported as top-level declarations");
          const { params, inner } = paramsOf(e, sc, want?.k === "fn" ? want.params : undefined);
          const result = e.ret ? resolveType(file, e.ret, tvars) : undefined;
          const body = bodyOf(e, inner, result ?? (want?.k === "fn" ? want.result : undefined));
          return {
            k: "lam",
            // JavaScript drops the arguments that a function has no parameter for.
            params: [...params, ...(want?.k === "fn" ? want.params.slice(params.length).map((type, i) => ({ name: `'dropped${i}`, type })) : [])],
            body: result ? { k: "let", name: "'result", type: result, value: body, body: { k: "var", name: "'result" } } : body,
            at: e.at,
          };
        }
      }
    };

    /** Can a value of this type be `undefined`, or is that not known? */
    const missesAlready = (t: Type): boolean => t.k === "tvar" || hasFn(t) || (t.k === "data" && t.name === MISSING.undefined);

    /** A name for a value that the source does not name. */
    let names = 0;
    const unnamed = (): string => `'it${++names}`;

    /** Gives the value of an expression a name, and goes on with that. */
    const naming = (value: Term, type: Type, sc: Scope, at: Span, then: (id: Expr, sc: Scope) => Term): Term => {
      const name = unnamed();
      return { k: "let", name, value, type, body: then({ k: "id", name, at }, bind(sc, name, { type })), at };
    };

    const isEmpty = ({ of, empty }: { of: Term; empty: boolean }, at: Span): Term => {
      const test: Term = { k: "prim", op: "eqPrim", args: [of, { k: "str", v: "" }], at };
      return empty ? test : { k: "prim", op: "not", args: [test], at };
    };

    /** The string that a value becomes inside another one. */
    const textOf = (t: Term, type: Type | undefined, at: Span): Term => {
      if (type?.k === "str") return t;
      if (isLiteralType(type)) return asString(t, type);
      const say = (v: string): Term => ({ k: "str", v, at });
      if (type?.k === "bool") return { k: "if", cond: t, then: say("true"), else: say("false"), at };
      if (isMaybe(type)) return { k: "match", scrut: t, arms: [{ tag: type.name, binders: [], body: say(plainTag(type.name)) }, { tag: `${type.name}.some`, binders: [["value", "'value"]], body: textOf({ k: "var", name: "'value" }, type.args[0], at) }], at };
      if (type?.k === "num" || type?.k === "int") return opaque(type.k === "num" ? NUMBER_TEXT : BIGINT_TEXT, [t], at);
      return reject("S0113", at, "this value inside a string is outside the verifiable subset", "only strings, numbers, booleans and what may be missing are turned into text");
    };

    /** The type of the left side of `&&` or `||`, where they are used for their value. */
    const leftOf = (e: Expr & { k: "binary" }, sc: Scope): Type => {
      if (isTest(e.l)) return tBool;
      const type = isOpen(e.l, sc) ? undefined : typeOfExpr(e.l, sc);
      if (type) return type;
      // Reading it again says what is wrong with it, if anything is.
      expr(e.l, sc);
      return reject("S0120", e.l.at, `the type of the left side of \`${e.op}\` is not known here`, undefined, ["give it a name first: `const value: T = ...;`"]);
    };

    /** `a || b` where `a` is not a boolean: `a` itself, unless it counts as false. */
    const orElse = (e: Expr & { k: "binary" }, type: Type, sc: Scope, want: Type | undefined): Term => {
      let present = type;
      while (isMaybe(present)) present = present.args[0]!;
      const right = isOpen(e.r, sc) ? undefined : typeOfExpr(e.r, sc);
      const missing = missingOf(e.r, sc);
      const open = want ?? (missing ? orMissing(missing, present, e.at) : !right ? present : wider(present, right));
      if (!open) return reject("S0120", e.at, "the two sides of `||` have different types", undefined, ["give the result a type: `const value: T = a || b;`"]);
      return naming(expr(e.l, sc), type, sc, e.l.at, (id, s) => cond(id, s, (yes) => expr(id, yes, open), (no) => expr(e.r, no, open)));
    };
    /** The type of either of two values, where one of the two, or the strings of both, will do. */
    const wider = (a: Type, b: Type): Type | null => {
      if (typeKey(a) === typeKey(b)) return a;
      if (isLiteralType(a) && isLiteralType(b)) return literals([...stringsOf(a)!, ...stringsOf(b)!]);
      if ((a.k === "str" && isLiteralType(b)) || (b.k === "str" && isLiteralType(a))) return tStr;
      if (!isMaybe(b)) return null;
      const inner = wider(a, b.args[0]!);
      return inner && { ...b, args: [inner] };
    };

    /**
     * `a?.b.c`: when `a` is missing the whole chain is `undefined`. The first
     * `?.` is taken out of the chain, and then the next.
     */
    const chain = (e: Expr, sc: Scope, want: Type | undefined): Term => {
      const find = (x: Expr): (Expr & { k: "member" }) | null => {
        const inner = x.k === "member" || x.k === "index" ? find(x.obj) : x.k === "call" ? find(x.fn) : null;
        return inner ?? (x.k === "member" && x.optional ? x : null);
      };
      const first = find(e);
      if (!first) return expr(e, sc, want);
      const put = (x: Expr, by: Expr): Expr => {
        if (x === first) return { k: "member", obj: by, name: first.name, at: first.at };
        if (x.k === "member") return { ...x, obj: put(x.obj, by) };
        if (x.k === "index") return { ...x, obj: put(x.obj, by) };
        return x.k === "call" ? { ...x, fn: put(x.fn, by) } : x;
      };
      const object = expr(first.obj, sc);
      const type = typeOf(object, sc);
      if (!type) return reject("S0116", first.obj.at, "the type of this value is not known here", "`?.` needs to know what may be missing");
      if (!isMaybe(type)) return chain(put(e, first.obj), sc, want);
      return naming(object, type, sc, first.obj.at, (id, s) => {
        const there = (x: Scope): Type => {
          const t = typeOfExpr({ k: "chain", e: put(e, id), at: e.at }, x);
          // Elaborating it again gives the reason.
          if (!t) chain(put(e, id), x, undefined);
          return t ?? reject("S0116", e.at, "the type of this value is not known here");
        };
        let result: Type | undefined = want && isMaybe(want) ? want : undefined;
        const value = cond({ k: "binary", op: "==", l: id, r: { k: "id", name: "null", at: e.at }, at: e.at, opAt: e.at }, s, () => TRUE, (x) => {
          result ??= orMissing("undefined", there(x), e.at);
          return TRUE;
        });
        if (!result || !value) return reject("S0116", e.at, "the type of this value is not known here");
        const of = result;
        const none = (): Term => expr({ k: "id", name: "undefined", at: e.at }, new Map(), of);
        return cond({ k: "binary", op: "==", l: id, r: { k: "id", name: "null", at: e.at }, at: e.at, opAt: e.at }, s, none, (x) => {
          const t = chain(put(e, id), x, undefined);
          return typed(convert(t, typeOf(t, x), of), of);
        });
      });
    };

    /** Can this be the string that says which case an object is? */
    const namesCase = (e: Expr): boolean => (e.k === "as" && e.how !== "type" ? namesCase(e.e) : e.k === "str" || e.k === "bool");

    /** `{ a: 1, ...rest }`: the fields of each part in turn, where a later one replaces an earlier one. */
    const spreadObject = (e: Expr & { k: "object" }, sc: Scope, want: Type | undefined): Term => {
      type Given = ReadonlyMap<string, Expr>;
      /** Sets fields, and keeps the values that they replace: JavaScript works those out too. */
      const replacing = (given: Given, s: Scope, set: readonly (readonly [string, Expr])[], then: (next: Given) => Term): Term => {
        const next = new Map(given);
        const lost: Expr[] = [];
        for (const [name, value] of set) {
          const old = next.get(name);
          if (old && !["id", "str", "num", "bigint", "bool"].includes(old.k) && !(old.k === "member" && old.obj.k === "id" && old.obj.name.startsWith("'it"))) lost.push(old);
          next.set(name, value);
        }
        return lost.reduce((term, old) => ignored(expr(old, s), term), then(next));
      };
      const go = (index: number, s: Scope, given: Given): Term => {
        const p = e.props[index];
        if (!p) return plain({ k: "object", props: [...given].map(([name, value]) => ({ name, value, at: value.at })), at: e.at }, s, want);
        if (!p.spread) return replacing(given, s, [[p.name, p.value]], (next) => go(index + 1, s, next));
        let source = p.value;
        while (source.k === "as" && source.how !== "type") source = source.e;
        // One that is written out needs no name.
        if (source.k === "object" && !source.props.some((x) => x.spread)) return replacing(given, s, source.props.map((x) => [x.name, x.value] as const), (next) => go(index + 1, s, next));
        const value = expr(p.value, s);
        const type = typeOf(value, s);
        const decl = type?.k === "data" && type.name !== LIST && !isMaybe(type) && !isLiteralType(type) && !isBuiltin(type) ? declOf(type) : undefined;
        if (!type || type.k !== "data" || !decl) return reject("S0118", p.at, "object spread is outside the verifiable subset, unless it is of an object type", "its fields have to be known here", ["write the fields out, or give the value a type"]);
        return naming(value, type, s, p.value.at, (id, inner) => {
          const name = (id as Expr & { k: "id" }).name;
          const arms = decl.ctors.map((ctor): Arm => {
            const fields: [string, Expr][] = [];
            const told = toldOf(type);
            if (told !== null) fields.push([told, { k: typeof caseOf(ctor.tag).value === "string" ? "str" : "bool", v: caseOf(ctor.tag).value, at: p.at } as Expr]);
            for (const f of ctorFields(decl, ctor, type.args)) {
              // Whether the field is there decides which value is kept, and an optional field does not say.
              if (given.has(f.name) && f.type.k === "data" && f.type.name === MISSING.undefined)
                return reject("S0118", p.at, `\`${f.name}\` may be missing in what is spread here, and has a value already`, "which of the two is kept depends on whether the field is there", [`write \`${f.name}: ...\` after the spread`]);
              fields.push([f.name, { k: "member", obj: id, name: f.name, at: p.at }]);
            }
            return { tag: ctor.tag, binders: ctor.fields.map((f) => [f.name, `${name}.${f.name}`] as const), body: replacing(given, inner, fields, (next) => go(index + 1, narrow(inner, name, type, ctor), next)) };
          });
          return { k: "match", scrut: { k: "var", name, at: p.at }, arms, at: p.at };
        });
      };
      return go(0, sc, new Map());
    };

    /** `xs.map(f)` and the like. Null when `xs` is no array, as far as can be told. */
    const method = (e: Expr & { k: "call" }, fn: Expr & { k: "member" }, sc: Scope, want: Type | undefined): Term | null => {
      const object = expr(fn.obj, sc);
      const type = typeOf(object, sc);
      // A constant that cannot be read says why, rather than the method.
      if (type === undefined && object.k === "ref" && !isOpaque(object.name)) signed(object.name);
      const name = fn.name;
      if (type?.k === "str" || isLiteralType(type)) return name === "toString" && e.args.length === 0 ? convert(object, type, tStr) : onString(e, name, convert(object, type, tStr), sc);
      if (type?.k === "num" && name === "toFixed") {
        const digits = e.args[0];
        // With more digits than it can give it throws.
        if (e.args.length !== 1 || digits?.k !== "num" || !/^\d+$/.test(digits.text) || Number(digits.text) > 100) return reject("S0110", e.at, "this use of `toFixed` is outside the verifiable subset", "the number of digits has to be written out, from 0 to 100");
        return opaque(TO_FIXED, [object, expr(digits, sc)], e.at);
      }
      if ((type?.k === "num" || type?.k === "int" || type?.k === "bool") && name === "toString" && e.args.length === 0) return textOf(object, type, e.at);
      if (isCollection(type)) return ofCollection(e, name, object, type, sc);
      if (isUrl(type)) {
        if ((name === "toString" || name === "toJSON") && e.args.length === 0) return part(object, type, "'href", e.at);
        return reject("S0110", e.at, `the method \`${name}\` of a \`URL\` is outside the verifiable subset`, "a `URL` is read as its parts, which are strings", ["read `url.href`, `url.hostname` and the like"]);
      }
      if (type?.k !== "data" || type.name !== LIST || !Object.hasOwn(ARRAY_METHODS, name)) return null;
      const elem = type.args[0]!;
      const [first, second] = e.args;
      const takes = ARRAY_METHODS[name]!;
      // Negative bounds count from the end, and fractions are cut off: neither is read.
      const bound = (x: Expr): boolean => x.k === "num" && /^(0|[1-9]\d*)$/.test(x.text) && Number.isSafeInteger(Number(x.text));
      if (name === "slice" ? e.args.length > takes || !e.args.every(bound) : e.args.length !== takes)
        return reject("S0110", e.at, `this use of \`${name}\` is outside the verifiable subset`, name === "slice" ? "its bounds have to be whole numbers written out, from 0 up" : `it takes ${takes} argument${takes === 1 ? "" : "s"} here`);
      const any: Type = { k: "tvar", name: "'any" };
      const callback = (given: Expr, params: readonly Type[], result: Type): Term => {
        // `xs.filter(Boolean)` keeps what `if (x)` would take: as `(x) => Boolean(x)`, which is read exactly.
        const truth = given.k === "id" && given.name === "Boolean" && !sc.has("Boolean") && !scope.values.has("Boolean") && params.length === 1;
        const f: Expr = truth ? { k: "arrow", tparams: [], params: [{ name: "'b", at: given.at }], body: { k: "call", fn: given, args: [{ k: "id", name: "'b", at: given.at }], at: given.at }, at: given.at } : given;
        const t = expr(f, sc, { k: "fn", params, result });
        const known = typeOf(t, sc);
        // Given another parameter, the function would see the index or the array.
        if (known?.k === "fn" && known.params.length !== params.length)
          return reject("S0110", f.at, `the function given to \`${name}\` takes ${known.params.length} parameters`, "JavaScript passes the index and the array too", [name === "reduce" ? "give it a function of the value so far and the element" : "give it a function of the element, or of the element and its index: `(x, i) => ...`"]);
        return t;
      };
      /** A call with a function of the element, or of the element and its index. */
      const each = (given: Expr, result: Type): Term => {
        // A second parameter that may be left out would get the index, and not its default: that is seldom meant, and not read.
        const known = given.k === "arrow" ? undefined : typeOfExpr(given, sc);
        const indexed = given.k === "arrow" ? given.params.length === 2 : known?.k === "fn" && known.params.length === 2 && known.params[1]!.k === "num";
        if (!indexed) return call(name, [object, callback(given, [elem], result)], e.at);
        return call(`${name}At`, [object, callback(given, [elem, tNum], result), { k: "num", v: 0, at: e.at }], e.at);
      };
      switch (name) {
        case "slice": {
          const [from, to] = [first, second].map((x) => (x?.k === "num" ? Number(x.text) : undefined));
          const count = (n: number): Term => ({ k: "num", v: n, at: e.at });
          // Recursion goes over `xs.slice(1)`, so that one keeps a definition of its own.
          const kept = !from ? object : from === 1 ? call("rest", [object], e.at) : call("drop", [object, count(from)], e.at);
          return to === undefined ? kept : call("take", [kept, count(Math.max(0, to - (from ?? 0)))], e.at);
        }
        case "map":
        case "flatMap": {
          const result = want?.k === "data" && want.name === LIST ? (name === "map" ? want.args[0]! : want) : any;
          return each(first!, result);
        }
        case "filter":
        case "some":
        case "every":
        case "findIndex":
          return each(first!, tBool);
        case "find":
          if (missesAlready(elem)) return reject("S0138", e.at, "`find` on an array that can hold `undefined` is outside the verifiable subset", "one that is found could not be told from none");
          return each(first!, tBool);
        case "concat":
        case "join":
          return call(name, name === "join" ? [convert(object, type, tList(tStr)), expr(first!, sc, tStr)] : [object, expr(first!, sc, type)], e.at);
        case "includes": {
          if (elem.k !== "str" && elem.k !== "int" && elem.k !== "bool" && !isLiteralType(elem))
            return reject("S0110", e.at, "`includes` is only read on arrays of strings, bigints and booleans", "it compares objects by identity, and numbers in a way of its own", ["use `some` with the comparison written out"]);
          return call(name, [object, expr(first!, sc, elem)], e.at);
        }
        case "indexOf": {
          if (elem.k !== "str" && elem.k !== "int" && elem.k !== "bool" && elem.k !== "num" && !isLiteralType(elem))
            return reject("S0110", e.at, "`indexOf` is only read on arrays of strings, numbers, bigints and booleans", "it compares objects by identity", ["use `findIndex` with the comparison written out"]);
          return call(elem.k === "num" ? "indexOfNumber" : name, [object, typed(expr(first!, sc, elem), elem)], e.at);
        }
        case "reduce": {
          const start = expr(second!, sc, want);
          const acc = want ?? (first?.k === "arrow" && first.params[0]?.type ? resolveType(file, first.params[0].type, tvars) : typeOf(start, sc));
          if (!acc) return reject("S0120", e.at, "the type of what `reduce` gives is not known here", undefined, ["annotate the first parameter of the function"]);
          return call(name, [object, callback(first!, [acc, elem], acc), typed(expr(second!, sc, acc), acc)], e.at);
        }
        default:
          return null;
      }
    };

    /** What a function without a result type gives, worked out from its body. */
    const inferred = (e: Expr & { k: "arrow" }, inner: Scope, key: string): Type => {
      const short = key.slice(key.lastIndexOf(":") + 1);
      const no = (why: string): never => reject("S0115", e.at, `\`${short}\` needs a return type annotation`, why, [`write \`(${e.params.map((p) => p.name || "...").join(", ")}): R => ...\``]);
      let body: Term;
      try {
        body = bodyOf(e, inner, undefined);
      } catch (err) {
        // What a value is for can be clear once the result has a type.
        if (err instanceof Reject && err.diag.code === "S0120") return no("its type cannot be told from what it returns");
        throw err;
      }
      return typeOf(body, inner) ?? no("its type cannot be told from what it returns");
    };

    const useBinding = (b: Binding, name: string, at: Span): Term => {
      switch (b.k) {
        case "def":
          if (declaredOpaque.has(b.key)) {
            const { params, result } = signatureOf(b.key) ?? opaqueSignature(b.key);
            opaqueTypes.set(`@${b.key}`, { k: "fn", params: params!.map((p) => p.type), result });
          }
          return { k: "ref", name: b.key, at };
        case "api":
          return reject("S0130", at, `\`${b.name}\` is not a value`, "it must be called");
        case "ns":
        case "api-ns":
          return reject("S0130", at, `the namespace \`${name}\` is not a value`, "read a declaration from it: `ns.name`");
        case "foreign":
          return reject("S0202", at, `\`${name}\` comes from \`${b.from}\`, which is not a loaded module`, "only code in verified modules can be reasoned about", loadHelp(b.spec));
        case "missing":
          return reject("S0203", at, `\`${b.from}\` has no export \`${b.name}\``, "the name must be declared and exported there");
      }
    };

    /** What a default value says about its parameter. `null` or an object does not say enough. */
    const defaultType = (init: Expr | undefined, sc: Scope): Type | undefined => {
      const type = init ? typeOfExpr(init, sc) : undefined;
      return type && (type.k === "str" || type.k === "num" || type.k === "int" || type.k === "bool") ? type : undefined;
    };

    /** `known` are the types of the arguments, where what the function is given to says so. */
    const paramsOf = (e: Expr & { k: "arrow" }, sc: Scope, known: readonly Type[] = []): { params: Param[]; inner: Scope } => {
      let inner = sc;
      const all = e.params.flatMap((p) => (p.pattern ? p.pattern.map((f) => f.name) : [p.name]));
      const params = e.params.map((p, i) => {
        const given = p.type ? resolveType(file, p.type, tvars) : (known[i] ?? defaultType(p.init, inner));
        if (!given || given.k === "tvar" && given.name === "'any") return reject("S0115", p.at, p.pattern ? "this parameter needs a type annotation" : `the parameter \`${p.name}\` needs a type annotation`, "its type cannot be told from here", [p.pattern ? "write `({ a, b }: T)`" : `write \`${p.name}: T\``]);
        for (const name of p.pattern ? p.pattern.map((f) => f.name) : [p.name])
          if (all.indexOf(name) !== all.lastIndexOf(name)) return reject("S0133", p.at, `two parameters are called \`${name}\``, "JavaScript does not allow it", ["choose another name"]);
        const type = p.optional || p.init ? orMissing("undefined", given, p.at) : given;
        const name = p.pattern ? `'arg${i}` : p.init ? `${p.name}'given` : p.name;
        inner = bind(inner, name, { type });
        return { name, type };
      });
      return { params, inner };
    };

    /**
     * The body of a function, after its parameters got their default values and
     * were taken apart. `what` goes on with the names that this brings.
     */
    const opening = (e: Expr & { k: "arrow" }, sc: Scope, what: (sc: Scope) => Term): Term => {
      const go = (i: number, s: Scope): Term => {
        const p = e.params[i];
        if (!p) return what(s);
        if (!p.pattern && !p.init) return go(i + 1, s);
        const name = p.pattern ? `'arg${i}` : `${p.name}'given`;
        const id: Expr = { k: "id", name, at: p.at };
        const open = (from: Expr, x: Scope): Term => (p.pattern ? takeApart(p.pattern, from, x, (y) => go(i + 1, y)) : go(i + 1, x));
        if (!p.init) return open(id, s);
        return orDefault(id, p.init, p.pattern ? unnamed() : p.name, s, p.at, (from, x) => open(from, x));
      };
      return go(0, sc);
    };

    /** Names the value of `e`, or that of `init` when it is `undefined`. */
    const orDefault = (e: Expr, init: Expr, name: string, sc: Scope, at: Span, then: (id: Expr, sc: Scope) => Term): Term => {
      const value = expr(e, sc);
      const type = typeOf(value, sc);
      if (type?.k !== "data" || type.name !== MISSING.undefined) return reject("S0128", init.at, "this default value is never used", type ? "the value is never `undefined`" : "the type of the value is not known here", ["leave it out"]);
      const inner = type.args[0]!;
      const some: Term = { k: "match", scrut: value, arms: [{ tag: type.name, binders: [], body: expr(init, sc, inner) }, { tag: `${type.name}.some`, binders: [["value", "'value"]], body: { k: "var", name: "'value" } }], at };
      return { k: "let", name, type: inner, value: some, body: then({ k: "id", name, at }, bind(sc, name, { type: inner })), at };
    };

    /** `const { a, b: c } = value;` */
    /** What `[a, b, ...rest]` takes out of an array or a tuple at one place. */
    const element = (from: Expr, f: PatternField, sc: Scope): Expr => {
      const position = f.position!;
      if (f.rest) {
        if (isTuple(typeOfExpr(from, sc))) return reject("S0121", f.at, "a rest element in a tuple is outside the verifiable subset", "name each element");
        let rest = from;
        for (let i = 0; i < position; i++) rest = { k: "call", fn: { k: "member", obj: rest, name: "slice", at: f.at }, args: [{ k: "num", text: "1", at: f.at }], at: f.at };
        return rest;
      }
      return { k: "index", obj: from, index: { k: "num", text: String(position), at: f.at }, at: f.at };
    };
    const takeApart = (pattern: readonly PatternField[], from: Expr, sc: Scope, then: (sc: Scope) => Term): Term => {
      const go = (i: number, s: Scope): Term => {
        const f = pattern[i];
        if (!f) return then(s);
        const field: Expr = f.position === undefined ? { k: "member", obj: from, name: f.field, at: f.at } : element(from, f, s);
        if (f.init) return orDefault(field, f.init, f.name, s, f.at, (_, x) => go(i + 1, x));
        const value = expr(field, s);
        const type = typeOf(value, s);
        return { k: "let", name: f.name, ...(type ? { type } : {}), value, body: go(i + 1, bind(s, f.name, type ? { type } : {})), at: f.at };
      };
      return go(0, sc);
    };

    /** `result` is what the function returns, when that is annotated. */
    const bodyOf = (e: Expr & { k: "arrow" }, sc: Scope, result: Type | undefined): Term => {
      const outer = returns;
      returns = result;
      try {
        return opening(e, sc, (s) => (Array.isArray(e.body) ? block(e.body as readonly Stmt[], s, e.at) : expr(e.body as Expr, s, result)));
      } finally {
        returns = outer;
      }
    };
    let returns: Type | undefined;

    /** What runs after a nested block: the statements that follow it, without the block's own names. */
    const follow =
      (inner: readonly Stmt[], rest: readonly Stmt[], at: Span, next: ((sc: Scope) => Term) | undefined) =>
      (sc: Scope): Term =>
        block(rest, unbind(sc, constsOf(inner)), at, next);

    /** The loops around what is read: what `break`, `continue` and `return` come to in each. */
    const frames: { readonly end: (sc: Scope) => Term; readonly next: (sc: Scope) => Term; readonly wrap: (value: Term) => Term }[] = [];

    /** `acc.add(x);`: from here on, `acc` is the set with `x` in it. */
    const change = (s: Stmt & { k: "change" }, sc: Scope, then: (sc: Scope) => Term): Term => {
      const info = sc.get(s.target);
      const type = info?.type;
      if (!info?.changing || !type)
        return reject("S0104", s.at, `calling \`${s.method}\` as a statement is outside the verifiable subset`, "only a set, a map or an array that this function makes can be filled in", [`make it in this function: \`const ${s.target} = new Set<T>();\` or \`[]\``]);
      const now: Term = { k: "var", name: varOf(s.target, sc), at: s.at };
      const arity = (n: number): void => {
        if (s.args.length !== n) reject("S0130", s.at, `\`${s.method}\` takes ${n} argument${n === 1 ? "" : "s"} here, found ${s.args.length}`);
      };
      const no = (): never => reject("S0104", s.at, `\`${s.method}\` on this value is outside the verifiable subset`, "read are `add`, `delete` and `clear` on a set, `set`, `delete` and `clear` on a map, and `push` on an array");
      let value: Term;
      if (type.k === "data" && type.name === LIST) {
        if (s.method !== "push") return no();
        value = call("concat", [now, s.args.reduceRight<Term>((tail, a) => ({ k: "ctor", tag: CONS, fields: [["head", expr(a, sc, type.args[0])], ["tail", tail]] }), NIL_TERM)], s.at);
      } else if (isCollection(type)) {
        const key = type.args[0]!;
        const n = forNumbers(key);
        if (type.name === SET) {
          const items = part(now, type, ITEMS, s.at);
          if (s.method === "clear") arity(0);
          else arity(1);
          const x = s.method === "clear" ? undefined : expr(s.args[0]!, sc, key);
          const list = s.method === "add" ? setCall(`add${n}`, [items, x!], s.at) : s.method === "delete" ? setCall(`remove${n}`, [items, x!], s.at) : s.method === "clear" ? NIL_TERM : no();
          value = typed({ k: "ctor", tag: SET, fields: [[ITEMS, list]], at: s.at }, type);
        } else {
          const [keys, values] = [part(now, type, KEYS, s.at), part(now, type, VALUES, s.at)];
          if (s.method === "set") arity(2);
          else if (s.method === "delete") arity(1);
          else if (s.method === "clear") arity(0);
          else return no();
          const k = s.method === "clear" ? undefined : expr(s.args[0]!, sc, key);
          const fields: readonly (readonly [string, Term])[] =
            s.method === "set"
              ? [[KEYS, setCall(`add${n}`, [keys, k!], s.at)], [VALUES, setCall(`put${n}`, [keys, values, k!, expr(s.args[1]!, sc, type.args[1])], s.at)]]
              : s.method === "delete"
                ? [[KEYS, setCall(`remove${n}`, [keys, k!], s.at)], [VALUES, setCall(`dropValue${n}`, [keys, values, k!], s.at)]]
                : [[KEYS, NIL_TERM], [VALUES, NIL_TERM]];
          value = typed({ k: "ctor", tag: MAP, fields, at: s.at }, type);
        }
      } else return no();
      const fresh = `${s.target}'${s.at.start}`;
      return { k: "let", name: fresh, type, value, body: then(bind(sc, s.target, { type, name: fresh, changing: true })), at: s.at };
    };

    /** What a `for` loop goes through: an array, the elements of a set, or the keys, values or pairs of a map. */
    const iterable = (e: Expr, sc: Scope): { readonly items: Term; readonly elem: Type } => {
      const listed = e.k === "call" && e.fn.k === "member" && !e.fn.optional && e.args.length === 0 && ["keys", "values", "entries"].includes(e.fn.name) ? e.fn : null;
      const from = listed && isCollection(typeOfExpr(listed.obj, sc)) ? listed.obj : e;
      const t = expr(from, sc);
      const type = typeOf(t, sc);
      if (type?.k === "data" && type.name === LIST) return { items: t, elem: type.args[0]! };
      if (type?.k === "data" && (type.name === SET || type.name === ITERABLE)) return { items: part(t, type, ITEMS, e.at), elem: type.args[0]! };
      if (type?.k === "data" && type.name === MAP) {
        const how = from === e ? "entries" : listed!.name;
        if (how === "keys") return { items: part(t, type, KEYS, e.at), elem: type.args[0]! };
        if (how === "values") return { items: part(t, type, VALUES, e.at), elem: type.args[1]! };
        const pair = tupleType([type.args[0]!, type.args[1]!]);
        return { items: setCall("pairs", [part(t, type, KEYS, e.at), part(t, type, VALUES, e.at)], e.at), elem: pair };
      }
      return reject("S0103", e.at, "a `for ... of` loop is read over arrays, sets and maps", type?.k === "str" ? "over a string it goes through characters" : "this is none of them");
    };

    /**
     * What a loop or a `try` block, read as a function of its own, is given and gives back:
     * every local name that has a value, and of those, the ones that it changes.
     */
    const carried = (body: readonly Stmt[], sc: Scope, what: "loop" | "try") => {
      const changed = changedIn(body);
      const state = [...sc].filter(([path, info]) => (info.changing || info.mutable) && info.type && changed.has(path)).map(([path, info]) => ({ path, type: info.type!, unset: info.unset, how: info.changing ? { changing: true as const } : { mutable: true as const } }));
      // In a `try`, one without a value yet can get one. A loop would need it in its first round.
      const empty = what === "loop" ? state.find((x) => x.unset !== undefined) : undefined;
      if (empty) reject("S0102", body[0]?.at ?? { file, start: 0, end: 0 }, `\`${empty.path}\` is changed in this loop, and has no value before it`, empty.unset, [`give it one before the loop: \`let ${empty.path}: T = ...;\``]);
      const seen = new Set<string>();
      const captured: { readonly path: string; readonly name: string; readonly type: Type }[] = [];
      for (const [path, info] of sc) {
        const name = info.name ?? path;
        if (!info.type || info.unset !== undefined || seen.has(name)) continue;
        seen.add(name);
        captured.push({ path, name, type: info.type });
      }
      return { state, captured };
    };

    /** `?Step`: what a loop comes to, a value that the function returns or the collections that it filled in. */
    const stepType = (result: Type, state: readonly Type[]): Type & { k: "data" } => {
      const name = `?Step${state.length}`;
      if (!datas.has(name)) {
        const params = state.map((_, i) => `S${i}`);
        datas.set(name, { name, tparams: ["R", ...params], ctors: [{ tag: `?Return${state.length}`, fields: [{ name: "value", type: { k: "tvar", name: "R" } }] }, { tag: `?End${state.length}`, fields: params.map((p, i) => ({ name: `s${i}`, type: { k: "tvar", name: p } as Type })) }] });
      }
      return { k: "data", name, args: [result, ...state] };
    };

    /**
     * `for (const x of xs) ...` as a function of its own, which goes through the rest of
     * `xs` and is given every local name: so recursion on the rest ends, as any does. It
     * returns what the function returns, or how the collections it filled in are at its end.
     */
    const loop = (s: Stmt & { k: "for" }, sc: Scope, after: (sc: Scope) => Term): Term => {
      const result = returns;
      if (!result) return reject("S0103", s.at, "a function with a loop needs a result type", "the loop is read as a function of its own, which has to say what it gives", ["write the result type: `(...): R => {`"]);
      const path = s.counts ? written(s.of) : null;
      if (s.counts) {
        const changed = changedIn(s.body);
        if (path === null) return reject("S0103", s.of.at, "a loop that counts goes through an array with a name", "it is looked at again in every round", ["give it a name first: `const xs = ...;`"]);
        if (changed.has(s.name)) return reject("S0102", s.at, `\`${s.name}\` is changed inside the loop that counts with it`, "the loop might not end then", ["go through all of the array, and use `continue` to pass over an element"]);
        if (changed.has(path.split(".")[0]!)) return reject("S0102", s.at, `\`${path}\` is changed in the loop that counts through it`, "the loop might not end then", ["fill in another array"]);
        const type = typeOfExpr(s.of, sc);
        if (type && !(type.k === "data" && type.name === LIST)) return reject("S0103", s.of.at, "a loop that counts is read over arrays", type.k === "str" ? "over a string it goes through parts of characters" : "this is none");
      }
      const { items, elem } = iterable(s.of, sc);
      const { state, captured } = carried(s.body, sc, "loop");
      const key = `${file}:'loop${s.at.start}`;
      const step = stepType(result, state.map((x) => x.type));
      const n = state.length;
      const end = (c: Scope): Term => typed({ k: "ctor", tag: `?End${n}`, fields: state.map((x, i) => [`s${i}`, valueAt(x.path, c, s.at)] as const), at: s.at }, step);
      const callWith = (list: Term, index: Term, c: Scope): Term => ({ k: "app", fn: { k: "ref", name: key, at: s.at }, args: [list, ...(s.counts ? [index] : []), ...captured.map((x) => ({ k: "var", name: varOf(x.path, c) }) as Term)], at: s.at });
      const [head, tail] = [`'item${s.at.start}`, `'rest${s.at.start}`];
      const names = s.pattern ? s.pattern.map((f) => f.name) : [s.name];
      for (const name of names) if (sc.has(name) || scope.values.has(name) || GLOBAL_VALUES.has(name)) reject("S0133", s.at, `\`${name}\` is already in scope`, "a `const` inside a function cannot reuse a name", ["choose another name"]);
      const further = (c: Scope): Term => callWith({ k: "var", name: tail }, { k: "prim", op: "fadd", args: [{ k: "var", name: s.name }, { k: "num", v: 1 }], at: s.at }, c);
      frames.push({ end, next: further, wrap: (value) => typed({ k: "ctor", tag: `?Return${n}`, fields: [["value", value]], at: s.at }, step) });
      let body: Term;
      try {
        const inner = bind(sc, head, { type: elem });
        const rest = (c: Scope): Term => block(s.body, c, s.at, further);
        body = s.counts
          ? rest(bind(inner, s.name, { type: tNum, counts: { path: path!, item: head } }))
          : s.pattern ? takeApart(s.pattern, { k: "id", name: head, at: s.at }, inner, rest) : { k: "let", name: s.name, type: elem, value: { k: "var", name: head }, body: rest(bind(inner, s.name, { type: elem })), at: s.at };
      } finally {
        frames.pop();
      }
      defs.set(key, {
        name: key,
        tparams: [...tvars],
        params: [{ name: "'items", type: tList(elem) }, ...(s.counts ? [{ name: s.name, type: tNum }] : []), ...captured.map((x) => ({ name: x.name, type: x.type }))],
        result: step,
        body: { k: "match", scrut: { k: "var", name: "'items" }, arms: [{ tag: NIL, binders: [], body: end(sc) }, { tag: CONS, binders: [["head", head], ["tail", tail]], body }], at: s.at },
        at: s.at,
      });
      const outer = frames[frames.length - 1];
      const returned: Term = { k: "var", name: `'returned${s.at.start}` };
      const ended = state.reduce((c, x) => bind(c, x.path, { type: x.type, name: `${x.path}'end${s.at.start}`, ...x.how }), sc);
      return {
        k: "match",
        scrut: callWith(items, { k: "num", v: 0, at: s.at }, sc),
        arms: [
          { tag: `?Return${n}`, binders: [["value", `'returned${s.at.start}`]], body: outer ? outer.wrap(returned) : returned },
          { tag: `?End${n}`, binders: state.map((x, i) => [`s${i}`, `${x.path}'end${s.at.start}`] as const), body: after(ended) },
        ],
        at: s.at,
      };
    };

    /**
     * `try { ... } catch { ... }`: the block as a function of its own, as a loop is, whose
     * call may throw. It gives back what the function returns, or the names that it
     * changed. The `catch` block runs where the `try` stands; what the block changes
     * has no known value there, as it may have thrown before or after the change.
     */
    const attempt = (s: Stmt & { k: "try" }, sc: Scope, after: (sc: Scope) => Term): Term => {
      const result = returns;
      if (!result) return reject("S0106", s.at, "a function with `try` needs a result type", "the block is read as a function of its own, which has to say what it gives", ["write the result type: `(...): R => {`"]);
      if (!datas.has(THROWS)) datas.set(THROWS, THROWS_DECL);
      const { state, captured } = carried(s.body, sc, "try");
      const key = `${file}:'try${s.at.start}`;
      const outer = frames[frames.length - 1];
      const call: Term = { k: "app", fn: { k: "ref", name: key, at: s.at }, args: captured.map((x): Term => ({ k: "var", name: varOf(x.path, sc) })), at: s.at };
      const unknown = state.reduce((c, x) => bind(c, x.path, { type: x.type, ...x.how, unset: x.unset ?? "the `try` block may have changed it before something was thrown" }), sc);
      const handler = (): Term => block(s.handler, unknown, s.at, (c) => after(unbind(c, constsOf(s.handler))));
      if (returnsAlways(s.body)) {
        // Then it gives what the function returns, and nothing follows it but by `catch`.
        frames.push({ end: () => reject("S0103", s.at, "`break` inside `try` is outside the verifiable subset"), next: () => reject("S0103", s.at, "`continue` inside `try` is outside the verifiable subset"), wrap: (value) => value });
        let body: Term;
        try {
          body = block(s.body, sc, s.at);
        } finally {
          frames.pop();
        }
        defs.set(key, { name: key, tparams: [...tvars], params: captured.map((x) => ({ name: x.name, type: x.type })), result, body, at: s.at });
        const returned: Term = { k: "var", name: `'returned${s.at.start}` };
        return { k: "match", scrut: call, arms: [{ tag: THROWN, binders: [], body: handler() }, { tag: OK, binders: [["value", `'returned${s.at.start}`]], body: outer ? outer.wrap(returned) : returned }], at: s.at };
      }
      const step = stepType(result, state.map((x) => x.type));
      const n = state.length;
      const end = (c: Scope): Term => typed({ k: "ctor", tag: `?End${n}`, fields: state.map((x, i) => [`s${i}`, valueAt(x.path, c, s.at)] as const), at: s.at }, step);
      const outside = (what: string) => (): Term =>
        reject("S0103", s.at, `\`${what}\` inside \`try\` is outside the verifiable subset`, "the block is read as a function of its own", [`decide in the block, and \`${what}\` after the \`try\``]);
      frames.push({ end: outside("break"), next: outside("continue"), wrap: (value) => typed({ k: "ctor", tag: `?Return${n}`, fields: [["value", value]], at: s.at }, step) });
      let body: Term;
      try {
        body = block(s.body, sc, s.at, end);
      } finally {
        frames.pop();
      }
      defs.set(key, { name: key, tparams: [...tvars], params: captured.map((x) => ({ name: x.name, type: x.type })), result: step, body, at: s.at });
      const returned: Term = { k: "var", name: `'returned${s.at.start}` };
      const ended = state.reduce((c, x) => bind(c, x.path, { type: x.type, name: `${x.path}'end${s.at.start}`, ...x.how }), sc);
      const done = `'step${s.at.start}`;
      return {
        k: "match",
        scrut: call,
        arms: [
          { tag: THROWN, binders: [], body: handler() },
          {
            tag: OK,
            binders: [["value", done]],
            body: {
              k: "match",
              scrut: { k: "var", name: done },
              arms: [
                { tag: `?Return${n}`, binders: [["value", `'returned${s.at.start}`]], body: outer ? outer.wrap(returned) : returned },
                { tag: `?End${n}`, binders: state.map((x, i) => [`s${i}`, `${x.path}'end${s.at.start}`] as const), body: after(ended) },
              ],
              at: s.at,
            },
          },
        ],
        at: s.at,
      };
    };

    /**
     * The type that TypeScript gives `c ? x : null` without an annotation: that of `x`, or
     * `null`. The other way round, and with `undefined`, the same.
     */
    const guessed = (init: Expr, sc: Scope): Type | undefined => {
      if (init.k !== "cond") return undefined;
      const [missing, other] = missingOf(init.e, sc) ? [missingOf(init.e, sc)!, init.t] : missingOf(init.t, sc) ? [missingOf(init.t, sc)!, init.e] : [null, null];
      if (!missing || !other || missingOf(other, sc)) return undefined;
      const type = typeOfExpr(other, sc);
      if (!type || isLiteralType(type)) return undefined;
      try {
        return orMissing(missing, type, init.at);
      } catch (e) {
        if (!(e instanceof Reject)) throw e;
        return undefined;
      }
    };

    /** `next` elaborates what follows the block, when control can run off its end. */
    const block = (stmts: readonly Stmt[], sc: Scope, at: Span, next?: (sc: Scope) => Term): Term => {
      const [s, ...rest] = stmts;
      piece(at);
      if (!s && next) return next(sc);
      if (!s) return reject("S0122", at, "this path does not return a value", "every path through a function must end in `return`");
      switch (s.k) {
        case "return": {
          if (rest.length) reject("S0122", rest[0]!.at, "this statement can never run", "it comes after a `return`");
          const value = expr(s.value, sc, returns);
          // Inside a loop, what is returned is passed out of the function that the loop is.
          return frames.length ? frames[frames.length - 1]!.wrap(value) : value;
        }
        case "break":
        case "continue": {
          const frame = frames[frames.length - 1];
          if (!frame) return reject("S0103", s.at, `\`${s.k}\` outside a loop`);
          if (rest.length) reject("S0122", rest[0]!.at, "this statement can never run", `it comes after \`${s.k}\``);
          return s.k === "break" ? frame.end(sc) : frame.next(sc);
        }
        case "change":
          return change(s, sc, (inner) => block(rest, inner, s.at, next));
        case "for":
          return loop(s, sc, (inner) => block(rest, inner, s.at, next));
        case "try":
          return attempt(s, sc, (inner) => block(rest, inner, s.at, next));
        case "throw": {
          if (rest.length) reject("S0122", rest[0]!.at, "this statement can never run", "it comes after a `throw`");
          if (!datas.has(THROWS)) datas.set(THROWS, THROWS_DECL);
          // What is thrown is not kept; what it is made of is worked out first, and may throw before.
          return [...s.parts].reverse().reduce<Term>((then, part) => ignored(expr(part, sc), then), { k: "ref", name: THROW, at: s.at });
        }
        case "let": {
          if (sc.has(s.name) || scope.values.has(s.name) || GLOBAL_VALUES.has(s.name))
            reject("S0133", s.at, `\`${s.name}\` is already in scope`, "a `let` inside a function cannot reuse a name", ["choose another name"]);
          const declared = s.type ? resolveType(file, s.type, tvars) : undefined;
          const seen = looseUse(rest, s.name, true);
          if (seen) return reject("S0102", seen, `\`${s.name}\` can be given new values, and is used in an arrow function`, "the function could run when it has another value", [`name the value it has: \`const now = ${s.name};\``]);
          if (!s.init) {
            if (!declared) return reject("S0121", s.at, `\`let ${s.name}\` without a value needs a type`, undefined, [`write \`let ${s.name}: T;\``]);
            return block(rest, bind(sc, s.name, { type: declared, mutable: true, unset: "it is declared without one, and nothing has given it one on the way here" }), s.at, next);
          }
          let value = expr(s.init, sc, declared);
          let type = declared ?? typeOf(value, sc);
          // `let x = "a"` is a `string` to TypeScript, which can be given other strings.
          if (!declared && isLiteralType(type)) [value, type] = [convert(value, type, tStr), tStr];
          if (!type) return reject("S0121", s.init.at, "the type of this value is not known here", undefined, [`write \`let ${s.name}: T = ...;\``]);
          return { k: "let", name: s.name, type, value, body: block(rest, bind(sc, s.name, { type, mutable: true }), s.at, next), at: s.at };
        }
        case "assign": {
          const info = sc.get(s.target);
          if (!info?.mutable || !info.type)
            return reject("S0102", s.at, `\`${s.target}\` cannot be given a new value`, "only a `let` of this function can", [sc.has(s.target) ? `declare it with \`let\`` : "declare a `let` in this function, and return what it ends with"]);
          const type = info.type;
          const raw = expr(s.value, sc, type);
          const fresh = `${s.target}'${s.at.start}`;
          return { k: "let", name: fresh, type, value: convert(raw, typeOf(raw, sc), type), body: block(rest, bind(sc, s.target, { type, mutable: true, name: fresh }), s.at, next), at: s.at };
        }
        case "const": {
          // In JavaScript the new name already hides the old one in its own initializer and earlier in the block.
          if (sc.has(s.name) || scope.values.has(s.name) || GLOBAL_VALUES.has(s.name))
            reject("S0133", s.at, `\`${s.name}\` is already in scope`, "a `const` inside a function cannot reuse a name", ["choose another name"]);
          const type = s.type ? resolveType(file, s.type, tvars) : guessed(s.init, sc);
          const value = expr(s.init, sc, type);
          const known = type ?? typeOf(value, sc);
          const filled = changedIn(rest).has(s.name);
          if (filled) {
            const fresh = s.init.k === "new" || s.init.k === "array";
            if (!fresh || !(isCollection(known) || (known?.k === "data" && known.name === LIST)))
              return reject("S0102", s.at, `\`${s.name}\` is changed, and is no set, map or array made here`, "only one that this function makes can be filled in: no other code has it", [`make it here: \`const ${s.name} = new Set<T>();\` or \`[]\``]);
            const loose = looseUse(rest, s.name);
            if (loose) return reject("S0102", loose, `\`${s.name}\` is filled in, and used here other than through its methods`, "anything else could keep the value it had, or an arrow function see the one it will have", ["read it with its methods, `[...x]`, or `return x`"]);
          }
          return { k: "let", name: s.name, ...(type ? { type } : {}), value, body: block(rest, bind(sc, s.name, known ? { type: known, ...(filled ? { changing: true as const } : {}) } : {}), s.at, next), at: s.at };
        }
        case "open": {
          for (const f of s.pattern)
            if (sc.has(f.name) || scope.values.has(f.name) || GLOBAL_VALUES.has(f.name) || s.pattern.some((g) => g !== f && g.name === f.name))
              reject("S0133", f.at, `\`${f.name}\` is already in scope`, "a `const` inside a function cannot reuse a name", ["choose another name"]);
          const value = expr(s.init, sc, s.type ? resolveType(file, s.type, tvars) : undefined);
          const type = s.type ? resolveType(file, s.type, tvars) : typeOf(value, sc);
          if (!type) return reject("S0121", s.init.at, "the type of this value is not known here", "it has to be, to take it apart", ["write `const { a }: T = ...`"]);
          return naming(value, type, sc, s.init.at, (id, inner) => takeApart(s.pattern, id, inner, (x) => block(rest, x, s.at, next)));
        }
        case "if":
          return cond(
            s.cond,
            sc,
            // A branch that does not return goes on with what follows, as one that changes something can.
            (c) => block(s.then, c, s.at, follow(s.then, rest, s.at, next)),
            (c) => (s.else ? block(s.else, c, s.at, follow(s.else, rest, s.at, next)) : block(rest, c, s.at, next)),
          );
        case "switch": {
          const closed = toOpen(s.subject, sc);
          if (closed !== null) return opened(closed, sc, s.at, (inner) => block(stmts, inner, at, next));
          const direct = place(s.subject, sc);
          const path = direct !== null ? (isLiteralType(sc.get(direct)?.type) ? direct : null) : s.subject.k === "member" && s.subject.name === (toldOf(typeAt(s.subject.obj, sc)) ?? "tag") ? place(s.subject.obj, sc) : null;
          if (path === null)
            return reject("S0123", s.subject.at, "only `switch (x.tag)`, or on a string of a literal type, is in the verifiable subset", "a switch selects the case of a union", [
              "switch on a parameter, a `const` or a field of one, or use `if`",
            ]);
          const go = (index: number, c: Scope): Term => {
            const cs = s.cases[index];
            if (!cs) {
              if (s.fallback) return block(s.fallback.body, c, s.at, s.fallback.last ? follow(s.fallback.body, rest, s.at, next) : undefined);
              if (rest.length || next) return block(rest, c, s.at, next);
              const left = c.get(path)?.narrowed;
              return reject("S0123", s.at, left !== undefined ? `the case "${plainTag(left)}" is not handled` : "this `switch` has no cases", "every case of the union must return a value", [
                left !== undefined ? `add \`case "${plainTag(left)}": return ...;\`` : "add a `case` for each tag",
              ]);
            }
            const test = cs.tests
              .map((t): Expr => ({ k: "binary", op: "===", l: s.subject, r: t, at: t.at, opAt: t.at }))
              .reduce((a, b): Expr => ({ k: "binary", op: "||", l: a, r: b, at: a.at, opAt: a.at }));
            return cond(
              test,
              c,
              (inner) => block(cs.body, inner, cs.at),
              (inner) => go(index + 1, inner),
            );
          };
          return go(0, sc);
        }
      }
    };

    return { expr, typeOfExpr, paramsOf, bodyOf, bindingOf, inferred };
  };

  // ---- pass 2: declarations -----------------------------------------------

  /** Puts an array method, and those that it uses, into the program. */
  const useArray = (name: string): void => {
    const key = keyOf(ARRAYS, name);
    if (defs.has(key)) return;
    if (Object.hasOwn(SEARCHES, name)) {
      declareMissing("undefined");
      defs.set(key, SEARCHES[name]!);
      return;
    }
    const def = arrays().defs.get(key)!;
    defs.set(key, def);
    for (const other of refsOf(def.body)) useArray(other.slice(ARRAYS.length + 1));
  };

  /** Puts a definition behind sets and maps, and those that it uses, into the program. */
  const useSet = (name: string): void => {
    const key = keyOf(SETS, name);
    if (defs.has(key)) return;
    const def = sets().defs.get(key)!;
    defs.set(key, def);
    for (const other of refsOf(def.body)) {
      if (other.startsWith(`${SETS}:`)) useSet(other.slice(SETS.length + 1));
      else if (other.startsWith(`${ARRAYS}:`)) useArray(other.slice(ARRAYS.length + 1));
    }
  };

  const laws: LawSource[] = [];
  const badLaws: { name: string; short: string; file: string; at: Span; whole: Span; diag: Diagnostic; axiom: boolean; params?: readonly Param[] }[] = [];
  const proofs: ProofSource[] = [];
  const badProofs: { file: string; diag: Diagnostic }[] = [];
  const models = new Set<string>();

  for (const m of modules) {
    // What its functions mean is built in, so their definitions are not read.
    if (m.api) continue;
    const E = elab(m.file);
    const values = scopes.get(m.file)!.values;
    /** The function of nocap-ts that a call such as `law` or `ns.law` means, if it is one. */
    const apiName = (call: string): string | null => {
      const [head, name] = call.split(".") as [string, string?];
      const b = values.get(head);
      return name === undefined ? (b?.k === "api" ? b.name : null) : b?.k === "api-ns" ? name : null;
    };
    for (const [index, d] of m.decls.entries()) {
      const apiCall = d.k === "const" && d.init.k === "call" ? E.bindingOf(d.init.fn, new Map()) : null;
      const which = apiCall?.k === "api" ? apiCall.name : null;
      // A law, an axiom or a proof that is written some other way must not go unnoticed.
      if (d.k === "bad" || (d.k === "const" && which !== "law" && which !== "axiom" && which !== "prove" && which !== "opaque")) {
        const called = new Set([...(m.calls[index] ?? [])].map(apiName));
        const declares = d.k === "bad" && d.callee !== undefined ? apiName(d.callee) : null;
        const short = d.name ?? "(unnamed)";
        const at = d.k === "const" ? d.nameAt : d.at;
        const odd = (what: string): Diagnostic => ({
          code: "L0114",
          title: `this ${what} is not declared in a way that is read`,
          at,
          notes: [],
          help: [what === "proof" ? "declare it at the top level: `export const name = prove(laws.name, (x) => ...)`" : `declare it at the top level: \`export const name = ${what}((x: T): boolean => ...)\``],
        });
        for (const what of ["law", "axiom"] as const) {
          if (!called.has(what)) continue;
          const diag = declares === what && d.k === "bad" ? d.diag : odd(what);
          badLaws.push({ name: keyOf(m.file, short), short, file: m.file, at: diag.at ?? at, whole: d.at, diag, axiom: what === "axiom" });
        }
        if (called.has("opaque")) badProofs.push({ file: m.file, diag: { code: "L0140", title: "this `opaque` is not declared in a way that is read", at, notes: [], help: ["declare it at the top level: `export const assumed = opaque(name);`"] } });
        if (called.has("prove")) badProofs.push({ file: m.file, diag: declares === "prove" && d.k === "bad" ? d.diag : odd("proof") });
      }
      if (d.k !== "const") continue;
      const key = keyOf(m.file, d.name);
      let known: { readonly params?: readonly Param[] } = {};
      try {
        if ((which === "law" || which === "axiom") && d.init.k === "call") {
          const arg = d.init.args[0];
          if (d.init.args.length !== 1 || arg?.k !== "arrow")
            reject("L0110", d.init.at, `\`${which}\` takes one arrow function`, "its parameters are the values the law holds for, and its body is a boolean", [
              `write \`${which}((x: T): boolean => ...)\``,
            ]);
          const arrow = arg as Expr & { k: "arrow" };
          const odd = arrow.params.find((p) => p.pattern || p.optional || p.init);
          if (odd) reject("L0110", odd.at, "the parameters of a law have plain names, without defaults", "they are the values that it holds for");
          if (arrow.tparams.length) reject("L0110", arrow.at, `${which === "law" ? "a law" : "an axiom"} cannot have type parameters yet`, "state it for a concrete type");
          const { params, inner } = E.paramsOf(arrow, new Map());
          const made = arrow.params.find((_, i) => mentionsUrl(params[i]!.type));
          // A search would try records that no `URL` is, and could call a true law false.
          if (made) reject("L0110", made.at, `${which === "law" ? "a law" : "an axiom"} over a \`URL\` is outside the verifiable subset`, "only a `URL` that `new URL` made is one", ["state it for the text: `(text: string) => ... new URL(text) ...`"]);
          const endless = arrow.params.find((_, i) => mentionsIterable(params[i]!.type));
          if (endless) reject("L0110", endless.at, `${which === "law" ? "a law" : "an axiom"} over any \`Iterable\` is outside the verifiable subset`, "a real one may never end, or give other values when it is read again", ["state it for an array: `readonly T[]`"]);
          known = { params };
          rejected.set(key, { code: "L0111", title: `\`${d.name}\` is ${which === "law" ? "a law" : "an axiom"}, not a function`, at: d.nameAt, notes: [], help: ["use it in a proof as a fact: `rewrite(laws.name(args), ...)`"] });
          laws.push({ decl: { name: key, params, body: shallow(E.bodyOf(arrow, inner, tBool), d.nameAt), at: d.nameAt }, file: m.file, short: d.name, axiom: which === "axiom" });
          continue;
        }
        if (which === "prove" && d.init.k === "call") {
          rejected.set(key, { code: "L0111", title: `\`${d.name}\` is a proof, not a function`, at: d.nameAt, notes: [], help: [] });
          const [law, body] = d.init.args;
          if (d.init.args.length !== 2 || !law || !body)
            reject("L0120", d.init.at, "`prove` takes a law and its proof", undefined, ["write `prove(laws.name, (x) => ...)`"]);
          for (const name of new Set(methodsIn(body))) if (name === "length" || Object.hasOwn(ARRAY_METHODS, name)) for (const part of ARRAY_PARTS[name] ?? [name]) useArray(part);
          proofs.push({ file: m.file, name: d.name, law: law!, body: body!, at: d.nameAt, span: d.at });
          continue;
        }
        if (which === "opaque") {
          rejected.set(key, { code: "L0111", title: `\`${d.name}\` says what is opaque, and is not a function`, at: d.nameAt, notes: [], help: [] });
          continue;
        }
        if (which === "model" && d.init.k === "call" && (d.init.args.length !== 1 || d.init.args[0]!.k !== "arrow"))
          reject("L0130", d.init.at, "`model` takes one arrow function", "a model is a pure function that describes how the world may respond", [
            "write `model((request: Request): Response => ...)`",
          ]);
        const fn = d.init.k === "arrow" ? d.init : which === "model" && d.init.k === "call" ? (d.init.args[0] as Expr & { k: "arrow" }) : null;
        if (fn) {
          const tvars = new Set(fn.tparams);
          const G = elab(m.file, tvars, true);
          const { params, inner } = G.paramsOf(fn, new Map());
          const result = fn.ret ? resolveType(m.file, fn.ret, tvars) : (signatureOf(key)?.result ?? G.inferred(fn, inner, key));
          defs.set(key, { name: key, tparams: fn.tparams, params, result, body: shallow(G.bodyOf(fn, inner, result), d.nameAt), at: d.nameAt });
          if (which === "model") models.add(key);
          continue;
        }
        if (d.type && isMutable(m.file, d.type))
          reject("S0136", d.nameAt, `the constant \`${d.name}\` has a type that can be changed`, "other code could change the value in place", ["write `readonly` before every field and array in its type: `readonly T[]`, `{ readonly field: T }`"]);
        const type = d.type ? resolveType(m.file, d.type, new Set()) : inferredConstant(m.file, d);
        defs.set(key, { name: key, tparams: [], params: null, result: type, body: shallow(E.expr(d.init, new Map(), type), d.nameAt), at: d.nameAt });
      } catch (e) {
        if (!(e instanceof Reject || e instanceof RangeError)) throw e;
        const diag = e instanceof Reject ? e.diag : tooDeep(d.nameAt);
        if (which === "law" || which === "axiom") badLaws.push({ name: key, short: d.name, file: m.file, at: d.nameAt, whole: d.at, diag, axiom: which === "axiom", ...known });
        else if (which === "prove") badProofs.push({ file: m.file, diag });
        else rejected.set(key, diag);
      }
    }
  }

  // ---- pass 3: the order in which constants get their values ----------------

  // A module runs from top to bottom, after the modules it imports. Reading a
  // constant or an arrow function before its declaration has run throws.
  // Modules that import each other run in an order that depends on which one
  // is asked for first, so nothing may be read across such a circle.
  const importsOf = new Map(
    modules.map((m) => {
      const targets = m.decls.flatMap((d) => {
        const t = d.k === "import" && (d.names.some((n) => !n.typeOnly) || d.names.length === 0) ? resolveImport(files, m.file, d.from, resolutions) : null;
        return t?.k === "file" ? [t.file] : [];
      });
      return [m.file, targets] as const;
    }),
  );
  const loads = new Map<string, ReadonlySet<string>>();
  const loadedBy = (file: string): ReadonlySet<string> => {
    const known = loads.get(file);
    if (known) return known;
    const seen = new Set<string>();
    const stack = [...(importsOf.get(file) ?? [])];
    while (stack.length) {
      const next = stack.pop()!;
      if (seen.has(next)) continue;
      seen.add(next);
      stack.push(...(importsOf.get(next) ?? []));
    }
    loads.set(file, seen);
    return seen;
  };
  const place = new Map(modules.flatMap((m) => m.decls.flatMap((d, index) => (d.k === "const" ? [[keyOf(m.file, d.name), { file: m.file, index, hoisted: d.hoisted }] as const] : []))));

  const mentioned = (start: string): ReadonlySet<string> => {
    const seen = new Set<string>();
    const stack = [...refsOf(defs.get(start)!.body)];
    while (stack.length) {
      const name = stack.pop()!;
      if (seen.has(name)) continue;
      seen.add(name);
      const next = defs.get(name);
      if (next) stack.push(...refsOf(next.body));
    }
    return seen;
  };

  for (const def of [...defs.values()]) {
    const own = place.get(def.name);
    if (def.params !== null || !own) continue;
    // The termination check rejects a constant that needs itself, and says so better.
    if (mentioned(def.name).has(def.name)) continue;
    // Everything its value may read or run: what it mentions, and what the functions among that mention.
    const seen = new Set<string>();
    const stack = [...refsOf(def.body)];
    while (stack.length) {
      const name = stack.pop()!;
      const used = place.get(name);
      if (seen.has(name) || !used) continue;
      seen.add(name);
      const circular = used.file !== own.file && loadedBy(used.file).has(own.file);
      if (!used.hoisted && (circular || (used.file === own.file && used.index > own.index))) {
        const short = name.slice(name.lastIndexOf(":") + 1);
        rejected.set(def.name, {
          code: "S0137",
          title: `the constant \`${def.name.slice(own.file.length + 1)}\` may read \`${short}\` before it has a value`,
          ...(def.at ? { at: def.at } : {}),
          label: circular ? `this module and \`${used.file}\` import each other, so either may run first` : `\`${short}\` is declared further down, and the module runs from top to bottom`,
          notes: [],
          help: [circular ? "move what both need into a module of its own" : `move \`${short}\` above it`],
        });
        break;
      }
      const body = defs.get(name);
      // A constant above this one has its value already.
      if (body && body.params !== null) stack.push(...refsOf(body.body));
    }
  }

  const typeProblem = (file: string, name: string): Diagnostic | null => {
    const known = rejectedTypes.get(keyOf(file, name));
    const decl = scopes.get(file)?.ownTypes.get(name);
    if (known || !decl) return known ?? null;
    try {
      resolveType(file, decl.type.k === "object" || isDataShape(file, decl.type, decl.tparams) ? { k: "name", name, args: decl.tparams.map((t) => ({ k: "name", name: t, args: [], at: decl.at })), at: decl.at } : decl.type, new Set(decl.tparams));
      return null;
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
      return e.diag;
    }
  };

  // What is rejected is not part of the program, also when its own text could be read.
  for (const name of rejected.keys()) defs.delete(name);
  badProofs.push(...badOpaque);
  for (const key of declaredOpaque.keys())
    try {
      opaqueSignature(key);
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
      badProofs.push({ file: key.slice(0, key.lastIndexOf(":")), diag: e.diag });
    }

  // What may throw gives `?Throws`, and every call of it passes a throw on.
  if ([...opaqueTypes.keys()].some((name) => name in THROWING)) datas.set(THROWS, THROWS_DECL);
  const typing: Program = {
    datas,
    defs: new Map([
      ...defs,
      ...[...opaqueTypes].map(([name, t]) => [name, { name, tparams: [], params: t.params.map((type, i) => ({ name: `x${i}`, type })), result: t.result, body: TRUE }] as const),
      [THROW, { name: THROW, tparams: [], params: null, result: { k: "never" }, body: TRUE }] as const,
    ]),
  };
  const passed = thrown(typing, defs);
  for (const [name, r] of passed.refused) rejected.set(name, { code: "S0106", title: r.title, ...(r.at ? { at: r.at } : {}), label: r.label, notes: [], help: [r.help] });
  defs.clear();
  for (const [name, def] of passed.defs) if (!passed.refused.has(name)) defs.set(name, def);
  for (const [name, t] of opaqueTypes) opaqueTypes.set(name, thrownType(name, t));
  for (const [key, o] of declaredOpaque)
    if (passed.may.has(key))
      badProofs.push({ file: o.file, diag: { code: "L0140", title: `\`${o.short}\` cannot be opaque: it may throw`, at: o.at, label: "an opaque function always returns", notes: [], help: ["catch what it throws in it, with `try { ... } catch { ... }`, or leave it to be read"] } });
  const readLaws = laws.flatMap((l): LawSource[] => {
    try {
      const body = passed.statement(l.decl.body, new Map(l.decl.params.map((p) => [p.name, p.type] as const)));
      return [{ ...l, decl: { ...l.decl, body }, ...(body === l.decl.body ? {} : { written: l.decl.body }) }];
    } catch (e) {
      const r = refusalOf(e);
      if (!r) throw e;
      badLaws.push({ name: l.decl.name, short: l.short, file: l.file, at: l.decl.at!, whole: l.decl.at!, axiom: l.axiom, params: l.decl.params, diag: { code: "S0106", title: r.title, ...(r.at ? { at: r.at } : {}), label: r.label, notes: [], help: [r.help] } });
      return [];
    }
  });

  // Opaque functions become parameters of what reaches them.
  const lifted: Lifted = lift({ datas, defs }, opaqueTypes, opaqueName);
  const statements = readLaws.flatMap((l): LawSource[] => {
    const reached = lifted.reached(l.decl);
    if (!l.axiom || reached.length === 0) return [{ ...l, decl: lifted.law(l.decl) }];
    // It would say that it holds for every function there is, and be false.
    badLaws.push({ name: l.decl.name, short: l.short, file: l.file, at: l.decl.at!, whole: l.decl.at!, axiom: true, params: l.decl.params, diag: { code: "L0141", title: `the axiom \`${l.short}\` is about ${reached.map((n) => `\`${shortName(n)}\``).join(", ")}, which is opaque`, ...(l.decl.at ? { at: l.decl.at } : {}), label: "what an opaque function gives cannot be assumed either", notes: [], help: ["make what it gives a parameter of the law, with a premise about it: `implies(p(text), ...)`"] } });
    return [];
  });
  /** Some function of a type, for what holds for all of them. */
  const anyFunction = (t: FnType, name: string): Term => {
    const value = someValue({ datas, defs }, t.result, 6);
    if (!value) return reject("L0142", { file: "", start: 0, end: 0 }, `a law used here is about \`${shortName(name)}\`, and the law that is proved is not`);
    return { k: "lam", params: t.params.map((type, i) => ({ name: `'a${i}`, type })), body: value };
  };

  const world: World = {
    scopes,
    datas,
    expr: (file, e, sc, want) => {
      const t = elab(file).expr(e, sc, want);
      if (passed.may.size === 0 && ![...opaqueTypes.keys()].some((name) => name in THROWING)) return t;
      const vars = new Map<string, Type>();
      for (const [path, info] of sc) if (info.type) vars.set(info.name ?? path, info.type);
      return passed.statement(t, vars);
    },
    typeOf: (file, e, sc) => elab(file).typeOfExpr(e, sc),
    lifted: (law, proof) => lifted.proof(law, proof, new Map(statements.map((l) => [l.decl.name, l.decl] as const)), anyFunction),
    lawParams: (key) => statements.find((l) => l.decl.name === key)?.decl.params.map((p) => p.type) ?? [],
    hidden: (key, index) => isOpaque(statements.find((l) => l.decl.name === key)?.decl.params[index]?.name ?? ""),
    lawRef: (file, e) => {
      const b = elab(file).bindingOf(e, new Map());
      return b?.k === "def" ? b.key : null;
    },
    api: (file, e) => {
      const b = elab(file).bindingOf(e, new Map());
      return b?.k === "api" ? b.name : null;
    },
  };

  return { prog: lifted.prog, opaques: new Map([...declaredOpaque].map(([key, o]) => [`@${key}`, o] as const)), read: modules.filter((m) => !m.api).map((m) => m.file), rejected, typeProblem, laws: statements, badLaws, proofs, badProofs, unreadable: [...modules.flatMap((m) => (m.unreadable ? [m.unreadable] : [])), ...strangers], models, world };
};
