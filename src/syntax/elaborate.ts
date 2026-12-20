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
  MISSING,
  NIL,
  TRUE,
  tBool,
  tInt,
  tList,
  tNum,
  tStr,
  typeKey,
  childrenOf,
  isLiteralTag,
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
import { ctorFields, hasFn, synth } from "../kernel/types.ts";
import { hasApiName } from "./api.ts";
import { MAX_NESTING, Reject, reject, tooDeep, type Decl, type Expr, type Module, type Stmt, type TypeExpr } from "./ast.ts";

export const API_NAMES = new Set(["law", "axiom", "prove", "model", "refl", "auto", "hole", "absurd", "arith", "rewrite", "rewriteBack", "cases", "have", "eq", "implies", "concat"]);

export const EFFECTS = new Set([
  "console", "process", "Bun", "fetch", "Date", "globalThis", "window", "document", "require", "setTimeout", "setInterval",
  "setImmediate", "queueMicrotask", "performance", "crypto", "localStorage", "sessionStorage", "navigator", "XMLHttpRequest",
  "WebSocket", "Deno", "alert", "prompt", "Worker", "Promise",
]);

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
  push: "build a new array instead: `[x, ...xs]`",
  pop: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  shift: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  unshift: "build a new array instead: `[x, ...xs]`",
  sort: "write the sort as a recursive function, so that laws can talk about it",
  reverse: "write `reverse` as a recursive function over the array",
  map: "call a recursive function such as `map(f, xs)` from the prelude",
  filter: "call a recursive function such as `filter(f, xs)` from the prelude",
  reduce: "call a recursive function such as `foldr(f, init, xs)` from the prelude",
  concat: "call `append(xs, ys)` from the prelude",
  includes: "write membership as a recursive function over the array",
  slice: "only `xs.slice(1)` is supported, after `xs.length === 0` has been ruled out",
  toString: "conversions to string are not in the subset yet",
};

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
export type Local = { readonly type?: Type; readonly narrowed?: string; readonly name?: string };
export type Scope = ReadonlyMap<string, Local>;

/** A law, or an axiom: a statement of the same shape that is assumed instead of proved. */
export type LawSource = { readonly decl: LawDecl; readonly file: string; readonly short: string; readonly axiom: boolean };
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
  readonly badLaws: readonly { readonly name: string; readonly short: string; readonly file: string; readonly at: Span; readonly whole: Span; readonly diag: Diagnostic; readonly axiom: boolean }[];
  readonly proofs: readonly ProofSource[];
  /** Proof declarations that could not be read at all. */
  readonly badProofs: readonly { readonly file: string; readonly diag: Diagnostic }[];
  /** Files that could not be read at all, or that take another file for nocap-ts. */
  readonly unreadable: readonly Diagnostic[];
  /** Definitions declared with `model(...)`: descriptions of the world, assumed rather than run. */
  readonly models: ReadonlySet<string>;
  readonly world: World;
};

export type World = {
  readonly scopes: ReadonlyMap<string, ModuleScope>;
  readonly datas: ReadonlyMap<string, DataDecl>;
  /** Elaborates an expression of `file` with the given local variables. */
  readonly expr: (file: string, e: Expr, sc: Scope, want?: Type) => Term;
  /** The type of an expression, when it can be told from what is in sight. */
  readonly typeOf: (file: string, e: Expr, sc: Scope) => Type | undefined;
  /** The types of a law's parameters. */
  readonly lawParams: (key: string) => readonly Type[];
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
  for (const [k, val] of sc) if (k !== name && !k.startsWith(name + ".")) out.set(k, val);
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
const constsOf = (stmts: readonly Stmt[]): string[] => stmts.flatMap((s) => (s.k === "const" ? [s.name] : []));

export const elaborate = (modules: readonly Module[], resolutions: Resolutions = new Map()): Elaborated => {
  const files = new Set(modules.map((m) => m.file));
  const apiFiles = new Set(modules.filter((m) => m.api).map((m) => m.file));
  const strangers: Diagnostic[] = [];
  const scopes = new Map<string, ModuleScope>();
  const rejected = new Map<string, Diagnostic>();
  const rejectedTypes = new Map<string, Diagnostic>();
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

  /** Does an alias declare data: an object type, or a union of object types and of other such unions? */
  const isDataShape = (file: string, t: TypeExpr, tparams: readonly string[], seen: ReadonlySet<string> = new Set()): boolean => {
    if (t.k === "object") return true;
    if (t.k !== "union") return false;
    return t.members.every((m) => {
      if (m.k === "object") return true;
      if (m.k !== "name") return false;
      // A type parameter hides an alias of the same name. `buildData` says why it cannot be a member.
      if (tparams.includes(m.name)) return true;
      const target = aliasFor(file, m.name);
      if (!target) return false;
      const key = keyOf(target.file, target.decl.name);
      return !seen.has(key) && isDataShape(target.file, target.decl.type, target.decl.tparams, new Set([...seen, key]));
    });
  };

  /** The type of some strings: one case each, in a fixed order, so that the same strings always make the same type. */
  const literals = (values: Iterable<string>): Type => {
    const tags = [...new Set(values)].map(literalTag).sort();
    const name = tags.join(" | ");
    if (!datas.has(name)) datas.set(name, { name, tparams: [], ctors: tags.map((tag) => ({ tag, fields: [] })) });
    return { k: "data", name, args: [] };
  };

  /** `base | null`, or `base | undefined`. */
  const orMissing = (which: keyof typeof MISSING, base: Type, at: Span): Type => {
    const name = MISSING[which];
    if (base.k === "data" && base.name === name) return base;
    // `undefined` goes around `null`, however they are written.
    if (which === "null" && base.k === "data" && base.name === MISSING.undefined) return orMissing("undefined", orMissing("null", base.args[0]!, at), at);
    if (base.k === "tvar")
      return reject("S0138", at, `\`${base.name} | ${which}\` is outside the verifiable subset`, `\`${base.name}\` is a type parameter, and may have \`${which}\` in it already`, ["state it for a concrete type, or use a tagged union"]);
    if (hasFn(base)) return reject("S0138", at, `a function that may be \`${which}\` is outside the verifiable subset`);
    if (!datas.has(name)) datas.set(name, { name, tparams: ["T"], ctors: [{ tag: name, fields: [] }, { tag: `${name}.some`, fields: [{ name: "value", type: { k: "tvar", name: "T" } }] }] });
    return { k: "data", name, args: [base] };
  };

  /** A union that is not one of objects: of string literals, or of one type with `null` or `undefined`. */
  const resolveUnion = (file: string, te: TypeExpr & { k: "union" }, resolve: (t: TypeExpr) => Type): Type => {
    const strings: string[] = [];
    const missing = new Set<keyof typeof MISSING>();
    const others: Type[] = [];
    for (const m of te.members) {
      if (m.k === "strlit") strings.push(m.value);
      else if (m.k === "name" && (m.name === "null" || m.name === "undefined") && !scopes.get(file)!.types.has(m.name)) missing.add(m.name);
      else {
        let type = resolve(m);
        while (isMaybe(type)) {
          missing.add(type.name === MISSING.null ? "null" : "undefined");
          type = type.args[0]!;
        }
        if (isLiteralType(type)) strings.push(...datas.get(type.name)!.ctors.map((c) => plainTag(c.tag)));
        else if (!others.some((o) => typeKey(o) === typeKey(type))) others.push(type);
      }
    }
    if (others.length + (strings.length ? 1 : 0) !== 1)
      return reject("S0125", te.at, "this union is outside the verifiable subset", "a union is made of string literals, of objects with a `tag`, or of one type and `null` or `undefined`", [
        'for different kinds of values: `type Name = { readonly tag: "a" } | { readonly tag: "b"; readonly value: bigint }`',
      ]);
    let out = others[0] ?? literals(strings);
    if (missing.has("null")) out = orMissing("null", out, te.at);
    if (missing.has("undefined")) out = orMissing("undefined", out, te.at);
    return out;
  };

  /** `bound` gives the type parameters of the alias being expanded their types. */
  const resolveType = (file: string, te: TypeExpr, tvars: ReadonlySet<string>, depth = 0, bound: ReadonlyMap<string, Type> = new Map()): Type => {
    const scope = scopes.get(file)!;
    const sub = (t: TypeExpr): Type => resolveType(file, t, tvars, depth, bound);
    switch (te.k) {
      case "array":
        return tList(sub(te.elem));
      case "fn":
        return { k: "fn", params: te.params.map(sub), result: sub(te.result) };
      case "strlit":
        return literals([te.value]);
      case "union":
        if (!te.members.some((m) => m.k === "object")) return resolveUnion(file, te, sub);
        return reject("S0125", te.at, "object types inside another type are outside the verifiable subset", "data types are declared once, by name", [
          "declare the objects first, then use the name: `type Found = User | null`",
        ]);
      case "object":
        return reject("S0125", te.at, "inline object and literal types are outside the verifiable subset", "data types are declared once, by name", [
          "declare it first: `type Name = { readonly tag: \"a\" } | { readonly tag: \"b\"; readonly value: bigint }`",
        ]);
      case "name": {
        if (bound.has(te.name)) return bound.get(te.name)!;
        if (tvars.has(te.name)) return { k: "tvar", name: te.name };
        const binding = scope.types.get(te.name);
        if (!binding) {
          const hidden = te.name === "Array" || te.name === "ReadonlyArray" ? rejectedTypes.get(keyOf(file, te.name)) : undefined;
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

  /** Can a value of this type be changed in place by code that TypeScript accepts? */
  const isMutable = (file: string, t: TypeExpr, seen: ReadonlySet<string> = new Set()): boolean => {
    switch (t.k) {
      case "array":
        return !t.readonly || isMutable(file, t.elem, seen);
      case "object":
        return t.fields.some((f) => !f.readonly || isMutable(file, f.type, seen));
      case "union":
        return t.members.some((m) => isMutable(file, m, seen));
      case "name": {
        if (t.args.some((a) => isMutable(file, a, seen))) return true;
        const target = aliasFor(file, t.name);
        if (!target) return t.name === "Array";
        const key = keyOf(target.file, target.decl.name);
        return !seen.has(key) && isMutable(target.file, target.decl.type, new Set([...seen, key]));
      }
      default:
        return false;
    }
  };

  const building = new Set<string>();

  // ---- signatures ---------------------------------------------------------

  /** What a definition takes and gives, read from its annotations, also before it is elaborated. */
  const signatures = new Map<string, Def | null>();
  const signatureOf = (key: string): Def | undefined => {
    const known = signatures.get(key);
    if (known !== undefined) return known ?? undefined;
    const file = key.slice(0, key.lastIndexOf(":"));
    const d = scopes.get(file)?.own.get(key.slice(file.length + 1));
    let out: Def | null = null;
    if (d?.k === "const")
      try {
        const arrow = d.init.k === "arrow" ? d.init : d.init.k === "call" && d.init.args[0]?.k === "arrow" ? d.init.args[0] : null;
        if (arrow && arrow.ret && arrow.params.every((p) => p.type)) {
          const tvars = new Set(arrow.tparams);
          out = { name: key, tparams: arrow.tparams, params: arrow.params.map((p) => ({ name: p.name, type: resolveType(file, p.type!, tvars) })), result: resolveType(file, arrow.ret, tvars), body: TRUE };
        } else if (!arrow && d.type) out = { name: key, tparams: [], params: null, result: resolveType(file, d.type, new Set()), body: TRUE };
      } catch (e) {
        if (!(e instanceof Reject)) throw e;
      }
    signatures.set(key, out);
    return out ?? undefined;
  };
  const signatureProgram: Program = { datas, defs: { get: signatureOf, has: (key: string) => signatureOf(key) !== undefined } as unknown as ReadonlyMap<string, Def> };

  /** Builds the data declaration of a type alias, and first those of the unions it is made of. */
  const buildData = (file: string, d: Decl & { k: "type" }): void => {
    const key = keyOf(file, d.name);
    if (datas.has(key) || rejectedTypes.has(key)) return;
    building.add(key);
    try {
      const members = d.type.k === "union" ? d.type.members : [d.type];
      const tvars = new Set(d.tparams);
      const ctors: Ctor[] = [];
      const includes: string[] = [];
      const origin = new Map<string, string>();
      const where = (source: string): string => `\`${source.slice(source.lastIndexOf(":") + 1)}\` (${source.slice(0, source.lastIndexOf(":"))})`;
      const add = (ctor: Ctor, source: string, at: Span): void => {
        const prev = origin.get(ctor.tag);
        // The same case can be reached twice, through two unions that both contain it.
        if (prev === source) return;
        if (prev !== undefined)
          reject("S0132", at, `the tag "${ctor.tag}" is declared by both ${where(prev)} and ${where(source)}`, "the cases of a union are told apart by their tags", [
            "rename one of them; by convention a library's tags start with its name, as in \"http/get\"",
          ]);
        origin.set(ctor.tag, source);
        ctors.push(ctor);
      };
      for (const member of members) {
        if (member.k === "name") {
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
            if (c.tag === "") reject("S0125", member.at, `\`${member.name}\` has no \`tag\`, so it cannot be a member of a union`, undefined, ["add `readonly tag: \"name\"` to it"]);
            add({ tag: c.tag, fields: c.fields, from: c.from ?? inner }, c.from ?? inner, member.at);
          }
          continue;
        }
        if (member.k !== "object") return reject("S0125", member.at, "a union must list its cases as object types or as other tagged unions");
        const tagField = member.fields.find((f) => f.name === "tag");
        if (!tagField && members.length > 1)
          return reject("S0125", member.at, "every case of a union needs a `tag` field", "the tag tells the cases apart", ["add `readonly tag: \"name\"` to this case"]);
        let tag = "";
        if (tagField) {
          if (tagField.optional) return reject("S0125", tagField.at, "the `tag` field cannot be optional", "the tag tells the cases apart");
          if (tagField.type.k !== "strlit") return reject("S0125", tagField.at, "the `tag` field must have a string literal type", undefined, ["write `readonly tag: \"name\"`"]);
          tag = tagField.type.value;
          if (!isTag(tag))
            return reject("S0125", tagField.at, `the tag "${tag}" is not a name`, "a tag is a name, optionally namespaced with `/`, `.` or `-`", ["write a tag such as \"get\" or \"http/get\""]);
        }
        for (const f of member.fields)
          if (!isField(f.name)) reject("S0125", f.at, `the field name "${f.name}" is outside the verifiable subset`, "a field name must be a plain identifier other than `__proto__`");
        const fields: Param[] = member.fields.filter((f) => f.name !== "tag").map((f) => {
          const type = resolveType(file, f.type, tvars);
          return { name: f.name, type: f.optional ? orMissing("undefined", type, f.at) : type };
        });
        add({ tag, fields }, key, member.at);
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

    /** The scope entry an expression denotes: a local, or a field reached by narrowing. */
    const place = (e: Expr, sc: Scope): string | null => {
      if (e.k === "id") return sc.has(e.name) ? e.name : null;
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
      if (isSome(ctor.tag)) return out.set(path, { type: type.args[0]!, name: `${varOf(path, sc)}?` });
      out.set(path, { ...sc.get(path), type, narrowed: ctor.tag });
      for (const f of ctorFields(decl, ctor, type.args)) out.set(`${path}.${f.name}`, { type: f.type });
      return out;
    };

    type Test = { readonly path: string; readonly type: Type & { k: "data" }; readonly tag: string; readonly negate: boolean; readonly at: Span };

    /** Is this the value `null` or `undefined`? */
    const missingOf = (e: Expr, sc: Scope): keyof typeof MISSING | null => (e.k === "id" && (e.name === "null" || e.name === "undefined") && !sc.has(e.name) && !scope.values.has(e.name) ? e.name : null);

    /** Recognizes `x.tag === "c"`, `xs.length === 0`, `x === null` and `x === "a"`, which narrow. */
    const narrowingTest = (e: Expr, sc: Scope): Test | null => {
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
        if (subject.k !== "member") continue;
        const path = place(subject.obj, sc);
        if (path === null) continue;
        const type = sc.get(path)?.type;
        if (subject.name === "tag" && literal.k === "str" && e.op !== ">") {
          if (!type)
            return reject("S0116", subject.obj.at, `the type of \`${path}\` is not known here`, "a tag test needs to know which union it is testing", [
              `give \`${path}\` a type annotation where it is declared`,
            ]);
          const decl = type.k === "data" && type.name !== LIST && !isMaybe(type) && !isLiteralType(type) ? declOf(type) : undefined;
          if (!decl || type.k !== "data") return reject("S0116", subject.obj.at, `\`${path}\` is not a tagged union`, "only tagged unions have a `tag`");
          if (decl.ctors.some((c) => c.tag === "")) return reject("S0116", subject.at, `\`${path}\` has no field \`tag\``);
          if (!decl.ctors.some((c) => c.tag === literal.v))
            return reject("S0116", literal.at, `"${literal.v}" is not a tag of this union`, `the tags are ${decl.ctors.map((c) => `"${c.tag}"`).join(", ")}`);
          return { path, type, tag: literal.v, negate: e.op === "!==", at: e.at };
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
      if (e.k !== "member" || place(e, sc) !== null) return null;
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
        const inner = (subject.name === "tag" && other.k === "str") || (subject.name === "length" && other.k === "num") ? toOpen(subject.obj, sc) : null;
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

    const cond = (e: Expr, sc: Scope, yes: (sc: Scope) => Term, no: (sc: Scope) => Term): Term => {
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
      return { k: "if", cond: expr(e, sc), then: yes(sc), else: no(sc), at: e.at };
    };

    /**
     * The value of a local. Once a value of a union is known to be a case that
     * the union took from another union, it is rebuilt as that case, so that it
     * can be passed where the other union is expected.
     */
    const valueAt = (path: string, sc: Scope, at: Span): Term => {
      const info = sc.get(path);
      const decl = declOf(info?.type);
      const ctor = info?.narrowed !== undefined ? decl?.ctors.find((c) => c.tag === info.narrowed) : undefined;
      if (!ctor || ctor.from === undefined) return { k: "var", name: varOf(path, sc), at };
      return { k: "ctor", tag: ctor.tag, fields: ctor.fields.map((f) => [f.name, { k: "var", name: `${path}.${f.name}` } as Term] as const), at };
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
    const kindOf = (e: Expr, sc: Scope): "num" | "int" | "unknown" => {
      // Every level of a long sum asks about all the levels below it.
      const known = kinds.get(e);
      if (known?.sc === sc) return known.kind;
      const kind = findKind(e, sc);
      kinds.set(e, { sc, kind });
      return kind;
    };
    const kinds = new WeakMap<Expr, { readonly sc: Scope; readonly kind: "num" | "int" | "unknown" }>();

    const findKind = (e: Expr, sc: Scope): "num" | "int" | "unknown" => {
      const of = (type: Type | undefined): "num" | "int" | "unknown" => (type?.k === "num" ? "num" : type?.k === "int" ? "int" : "unknown");
      const first = (...kinds: ("num" | "int" | "unknown")[]): "num" | "int" | "unknown" => kinds.find((k) => k !== "unknown") ?? "unknown";
      switch (e.k) {
        case "num":
          return "num";
        case "bigint":
          return "int";
        case "id": {
          if (sc.has(e.name)) return of(sc.get(e.name)!.type);
          if (e.name === "NaN" || e.name === "Infinity") return "num";
          const b = scope.values.get(e.name);
          if (b?.k !== "def") return "unknown";
          const file = b.key.slice(0, b.key.lastIndexOf(":"));
          const decl = scopes.get(file)?.own.get(b.key.slice(file.length + 1));
          if (decl?.k !== "const" || !decl.type) return "unknown";
          try {
            return of(resolveType(file, decl.type, new Set()));
          } catch (err) {
            if (!(err instanceof Reject)) throw err;
            return "unknown";
          }
        }
        case "unary":
          return e.op === "-" ? kindOf(e.arg, sc) : "unknown";
        case "binary":
          if (e.op === "??") return kindOf(e.r, sc);
          return ["+", "-", "*", "/", "%"].includes(e.op) ? first(kindOf(e.l, sc), kindOf(e.r, sc)) : "unknown";
        case "cond":
          return first(kindOf(e.t, sc), kindOf(e.e, sc));
        case "member": {
          const path = place(e, sc);
          if (path !== null) return of(sc.get(path)?.type);
          if (isMath(e.obj, sc)) return "num";
          // A field of a one-case value.
          const base = place(e.obj, sc);
          const decl = base !== null ? declOf(sc.get(base)?.type) : undefined;
          const type = sc.get(base ?? "")?.type;
          if (!decl || decl.ctors.length !== 1 || type?.k !== "data") return "unknown";
          return of(ctorFields(decl, decl.ctors[0]!, type.args).find((f) => f.name === e.name)?.type);
        }
        case "index":
        case "call": {
          const path = place(e, sc);
          if (path !== null) return of(sc.get(path)?.type);
          if (e.k === "call" && e.fn.k === "member" && isMath(e.fn.obj, sc)) return "num";
          return e.k === "call" ? of(resultOf(e.fn, sc)) : "unknown";
        }
        default:
          return "unknown";
      }
    };

    const fieldAccess = (e: Expr & { k: "member" }, sc: Scope): Term => {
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
        if (e.name === "length")
          return reject("S0109", e.at, "the length of an array is not a value in the verifiable subset", "only the test `xs.length === 0` is supported", [
            "count with a recursive function that returns a bigint, such as `length(xs)` from the prelude",
          ]);
        return reject("S0110", e.at, `arrays have no property \`${e.name}\` in the verifiable subset`, "arrays are taken apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`");
      }
      if (isMaybe(type))
        return reject("S0116", e.at, `\`${base}\` may be \`${plainTag(type.name)}\` here`, "its fields can be read once that is ruled out", [`test it first: \`${base} === ${plainTag(type.name)} ? ... : ... ${base}.${e.name} ...\``]);
      const decl = declOf(type);
      if (!decl || type.k !== "data" || isLiteralType(type)) return reject("S0110", e.at, `this value has no property \`${e.name}\` in the verifiable subset`);
      if (e.name === "tag" && decl.ctors.every((c) => c.tag !== "")) {
        if (info.narrowed !== undefined) return { k: "str", v: info.narrowed, at: e.at };
        return { k: "match", scrut: { k: "var", name: varOf(base, sc) }, arms: decl.ctors.map((c) => ({ tag: c.tag, binders: [], body: { k: "str", v: c.tag } as Term })), at: e.at };
      }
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
      if (info.narrowed !== undefined) return reject("S0116", e.at, `the case "${info.narrowed}" has no field \`${e.name}\``, `\`${e.name}\` belongs to ${having.map((c) => `"${c.tag}"`).join(", ")}`);
      return reject("S0116", e.at, `\`${base}.${e.name}\` is read before the case is known`, `only ${having.map((c) => `"${c.tag}"`).join(", ")} ${having.length === 1 ? "has" : "have"} this field`, [
        `test the tag first: \`${base}.tag === "${having[0]!.tag}" ? ... ${base}.${e.name} ... : ...\``,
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
      try {
        return typeOf(expr(e, sc), sc);
      } catch (err) {
        if (!(err instanceof Reject)) throw err;
        return undefined;
      }
    };

    /** A value of one of these types has to be told what it is for: `"a"` is a string, or a case of `"a" | "b"`. */
    const needsType = (t: Type | undefined): boolean => t?.k === "str" || isLiteralType(t) || isMaybe(t);
    /** Expressions that mean different things for different types. */
    const isOpen = (e: Expr, sc: Scope): boolean => e.k === "str" || e.k === "object" || e.k === "array" || missingOf(e, sc) !== null || (e.k === "cond" && (isOpen(e.t, sc) || isOpen(e.e, sc)));

    /** The string that a value of a literal type is. */
    const asString = (t: Term, type: Type & { k: "data" }): Term => ({ k: "match", scrut: t, arms: declOf(type)!.ctors.map((c) => ({ tag: c.tag, binders: [], body: { k: "str", v: plainTag(c.tag) } as Term })), ...(t.at ? { at: t.at } : {}) });

    /**
     * Turns a value of type `have` into the same value at type `want`, where
     * TypeScript does so without a word: a literal type to a larger one or to
     * `string`, and `T` to `T | null`. Anything else is left as it is, for the
     * kernel to accept or reject.
     */
    const convert = (t: Term, have: Type | undefined, want: Type): Term => {
      if (!have || typeKey(have) === typeKey(want)) return t;
      const at = t.at ?? { file, start: 0, end: 0 };
      if (isLiteralType(have) && want.k === "str") return asString(t, have);
      if (isLiteralType(have) && isLiteralType(want)) {
        const cases = declOf(have)!.ctors;
        if (!cases.every((c) => declOf(want)!.ctors.some((w) => w.tag === c.tag))) return t;
        return { k: "match", scrut: t, arms: cases.map((c) => ({ tag: c.tag, binders: [], body: { k: "ctor", tag: c.tag, fields: [] } as Term })), at };
      }
      if (isMaybe(want)) {
        if (!isMaybe(have) || (have.name === MISSING.null && want.name === MISSING.undefined)) return some(convert(t, have, want.args[0]!), want, at);
        if (have.name !== want.name || !needsType(want.args[0])) return t;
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
      if (e.k === "cond" || (e.k === "binary" && e.op === "??")) return plain(e, sc, want);
      if (isMaybe(want) && (e.k === "str" || e.k === "object" || e.k === "array")) return some(expr(e, sc, want.args[0]), want, e.at);
      const t = plain(e, sc, want);
      return needsType(want) && e.k !== "str" ? convert(t, typeOf(t, sc), want) : t;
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

    /** `===` between two values. It compares objects by identity, so for data only `eq` will do. */
    const equal = (e: Expr & { k: "binary" }, sc: Scope, numeric: boolean): Term => {
      const missing = missingOf(e.l, sc) ?? missingOf(e.r, sc);
      const other = missing ? typeOfExpr(missingOf(e.l, sc) ? e.r : e.l, sc) : undefined;
      if (missing && other && !isMaybe(other)) return reject("S0116", e.at, `this is never \`${missing}\``, `its type does not include \`${missing}\``);
      const { terms, type } = alike(e.l, e.r, sc);
      const inner = isMaybe(type) ? (isMaybe(type.args[0]) ? type.args[0].args[0] : type.args[0]) : undefined;
      if (missing && !inner) return reject("S0116", e.at, `this is never \`${missing}\``, type ? `its type does not include \`${missing}\`` : "its type is not known here");
      if (!inner) return { k: "prim", op: numeric ? "feq" : isLiteralType(type) ? "eq" : "eqPrim", args: terms, at: e.at };
      // With `null` on one side it does not matter what the value is.
      if (!missing && inner.k === "num")
        return reject("S0116", e.at, "compare these once both are known not to be missing", "`===` on numbers and `eq` differ for `NaN` and `-0`", ["test for `null` or `undefined` first, or use `eq(a, b)` if they should be the same value"]);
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
        case "bool":
          return { k: "bool", v: e.v, at: e.at };
        case "id": {
          if (sc.has(e.name)) return valueAt(e.name, sc, e.at);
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
          if (e.op === "!") return { k: "prim", op: "not", args: [expr(e.arg, sc)], at: e.at };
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
          switch (e.op) {
            case "&&":
              return cond(e.l, sc, (s) => expr(e.r, s), () => FALSE);
            case "||":
              return cond(e.l, sc, () => TRUE, (s) => expr(e.r, s));
            case "===":
            case "!==": {
              if (closedIn(e, sc) !== null || narrowingTest(e, sc)) return cond(e, sc, () => TRUE, () => FALSE);
              const eq = equal(e, sc, numeric());
              return e.op === "===" ? eq : { k: "prim", op: "not", args: [eq], at: e.at };
            }
            case "??": {
              const l = expr(e.l, sc);
              const type = typeOf(l, sc);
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
              return { k: "prim", op: numeric() ? "fadd" : "add", args: two(), at: e.at };
            case "-":
              return { k: "prim", op: numeric() ? "fsub" : "sub", args: two(), at: e.at };
            case "*":
              return { k: "prim", op: numeric() ? "fmul" : "mul", args: two(), at: e.at };
            case "<":
              return { k: "prim", op: numeric() ? "flt" : "lt", args: two(), at: e.at };
            case "<=":
              return { k: "prim", op: numeric() ? "fle" : "le", args: two(), at: e.at };
            case ">": {
              if (narrowingTest(e, sc)) return cond(e, sc, () => TRUE, () => FALSE);
              const [l, r] = two();
              return { k: "prim", op: numeric() ? "flt" : "lt", args: [r, l], at: e.at };
            }
            case ">=": {
              const [l, r] = two();
              return { k: "prim", op: numeric() ? "fle" : "le", args: [r, l], at: e.at };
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
              return reject("S0114", e.opAt, `\`${e.op}\` is outside the verifiable subset`, "loose equality converts its operands", [`use \`${e.op}=\` on bigint, boolean and string, or \`eq(a, b)\` for data`]);
            default:
              return reject("S0126", e.opAt, `the operator \`${e.op}\` is outside the verifiable subset`);
          }
        }
        case "member": {
          const path = place(e, sc);
          if (path !== null) return valueAt(path, sc, e.at);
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
          return reject("S0116", e.at, "array indexing is outside the verifiable subset", "an index can be out of bounds", [
            "only `xs[0]` is supported, in the branch where `xs.length === 0` is false",
            "for other positions, recurse on `xs.slice(1)`",
          ]);
        }
        case "call": {
          const path = place(e, sc);
          if (path !== null) return valueAt(path, sc, e.at);
          const b = bindingOf(e.fn, sc);
          if (b?.k === "api") {
            if (b.name === "eq" && e.args.length === 2) return { k: "prim", op: "eq", args: alike(e.args[0]!, e.args[1]!, sc).terms, at: e.at };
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
            if (m === "slice" && place(e.fn.obj, sc) !== null)
              return reject("S0116", e.at, "`slice` is read before the array is known to be non-empty", "only `xs.slice(1)` is supported, in the branch where `xs.length === 0` is false", [
                "write `xs.length === 0 ? ... : ... xs.slice(1) ...`",
              ]);
            // An unknown name or a global: the error is about that. `NaN` and `Infinity` are values, with methods like any other.
            if (e.fn.obj.k === "id" && !sc.has(e.fn.obj.name) && !scope.values.has(e.fn.obj.name)) expr(e.fn.obj, sc);
            return reject("S0110", e.at, `the method \`${m}\` is outside the verifiable subset`, "methods are not defined in the calculus", [(Object.hasOwn(METHOD_HELP, m) ? METHOD_HELP[m] : undefined) ?? "call a function declared in a verified module instead"]);
          }
          const params = parametersOf(e.fn, sc);
          return { k: "app", fn: expr(e.fn, sc), args: e.args.map((a, i) => expr(a, sc, params[i])), at: e.at };
        }
        case "object": {
          const tagProp = e.props.find((p) => p.name === "tag");
          if (tagProp && tagProp.value.k !== "str") return reject("S0118", tagProp.at, "the `tag` of a value must be a string literal", "the case must be known where the value is built");
          if (tagProp?.value.k === "str" && !isTag(tagProp.value.v)) return reject("S0118", tagProp.at, `the tag "${tagProp.value.v}" is not a name`);
          const seen = new Set<string>();
          for (const p of e.props) {
            if (seen.has(p.name)) reject("S0118", p.at, `the field \`${p.name}\` is given twice`);
            seen.add(p.name);
          }
          const tag = tagProp && tagProp.value.k === "str" ? tagProp.value.v : "";
          const decl = declOf(want);
          const ctor = decl?.ctors.find((c) => c.tag === tag);
          const expected = new Map(decl && ctor && want?.k === "data" ? ctorFields(decl, ctor, want.args).map((f) => [f.name, f.type] as const) : []);
          const fields = e.props.filter((p) => p.name !== "tag").map((p) => [p.name, expr(p.value, sc, expected.get(p.name))] as const);
          // An optional field that is left out is `undefined`.
          const left = [...expected].filter(([name, type]) => type.k === "data" && type.name === MISSING.undefined && !seen.has(name)).map(([name]) => [name, { k: "ctor", tag: MISSING.undefined, fields: [] } as Term] as const);
          return { k: "ctor", tag, fields: [...fields, ...left], at: e.at };
        }
        case "array": {
          let out: Term = { k: "ctor", tag: NIL, fields: [], at: e.at };
          const items = [...e.items];
          const last = items[items.length - 1];
          const list = want?.k === "data" && want.name === LIST ? want : undefined;
          if (last?.spread) {
            out = expr(last.e, sc, list);
            items.pop();
          }
          for (const item of items.reverse()) {
            if (item.spread)
              return reject("S0117", item.e.at, "a spread is only supported at the end of an array literal", "`[x, ...rest]` builds an array one element at a time", [
                "to join two arrays, call `append(xs, ys)` from the prelude",
              ]);
            out = { k: "ctor", tag: CONS, fields: [["head", expr(item.e, sc, list?.args[0])], ["tail", out]], at: e.at };
          }
          return out;
        }
        case "arrow": {
          if (e.tparams.length) return reject("S0125", e.at, "generic arrow functions are only supported as top-level declarations");
          const { params, inner } = paramsOf(e, sc);
          const result = e.ret ? resolveType(file, e.ret, tvars) : undefined;
          const body = bodyOf(e, inner, result ?? (want?.k === "fn" ? want.result : undefined));
          return {
            k: "lam",
            params,
            body: result ? { k: "let", name: "'result", type: result, value: body, body: { k: "var", name: "'result" } } : body,
            at: e.at,
          };
        }
      }
    };

    const useBinding = (b: Binding, name: string, at: Span): Term => {
      switch (b.k) {
        case "def":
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

    const paramsOf = (e: Expr & { k: "arrow" }, sc: Scope): { params: Param[]; inner: Scope } => {
      let inner = sc;
      const params = e.params.map((p) => {
        if (p.pattern) return reject("S0121", p.at, "destructuring parameters are outside the verifiable subset", "name the value and read its fields");
        if (!p.type) return reject("S0115", p.at, `the parameter \`${p.name}\` needs a type annotation`, "nothing is inferred in the verifiable subset", [`write \`${p.name}: T\``]);
        if (e.params.some((other) => other !== p && other.name === p.name)) return reject("S0133", p.at, `two parameters are called \`${p.name}\``, "JavaScript does not allow it", ["choose another name"]);
        const type = resolveType(file, p.type, tvars);
        inner = bind(inner, p.name, { type });
        return { name: p.name, type };
      });
      return { params, inner };
    };

    /** `result` is what the function returns, when that is annotated. */
    const bodyOf = (e: Expr & { k: "arrow" }, sc: Scope, result: Type | undefined): Term => {
      if (!Array.isArray(e.body)) return expr(e.body as Expr, sc, result);
      const outer = returns;
      returns = result;
      try {
        return block(e.body as readonly Stmt[], sc, e.at);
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

    /** `next` elaborates what follows the block, when control can run off its end. */
    const block = (stmts: readonly Stmt[], sc: Scope, at: Span, next?: (sc: Scope) => Term): Term => {
      const [s, ...rest] = stmts;
      if (!s && next) return next(sc);
      if (!s) return reject("S0122", at, "this path does not return a value", "every path through a function must end in `return`");
      switch (s.k) {
        case "return":
          if (rest.length) reject("S0122", rest[0]!.at, "this statement can never run", "it comes after a `return`");
          return expr(s.value, sc, returns);
        case "const": {
          // In JavaScript the new name already hides the old one in its own initializer and earlier in the block.
          if (sc.has(s.name) || scope.values.has(s.name) || GLOBAL_VALUES.has(s.name))
            reject("S0133", s.at, `\`${s.name}\` is already in scope`, "a `const` inside a function cannot reuse a name", ["choose another name"]);
          const type = s.type ? resolveType(file, s.type, tvars) : undefined;
          const value = expr(s.init, sc, type);
          const known = type ?? typeOf(value, sc);
          return { k: "let", name: s.name, ...(type ? { type } : {}), value, body: block(rest, bind(sc, s.name, known ? { type: known } : {}), s.at, next), at: s.at };
        }
        case "if":
          return cond(
            s.cond,
            sc,
            (c) => block(s.then, c, s.at),
            (c) => (s.else ? block(s.else, c, s.at, follow(s.else, rest, s.at, next)) : block(rest, c, s.at, next)),
          );
        case "switch": {
          const closed = toOpen(s.subject, sc);
          if (closed !== null) return opened(closed, sc, s.at, (inner) => block(stmts, inner, at, next));
          const direct = place(s.subject, sc);
          const path = direct !== null && isLiteralType(sc.get(direct)?.type) ? direct : s.subject.k === "member" && s.subject.name === "tag" ? place(s.subject.obj, sc) : null;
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

    return { expr, typeOfExpr, paramsOf, bodyOf, bindingOf };
  };

  // ---- pass 2: declarations -----------------------------------------------

  const laws: LawSource[] = [];
  const badLaws: { name: string; short: string; file: string; at: Span; whole: Span; diag: Diagnostic; axiom: boolean }[] = [];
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
      if (d.k === "bad" || (d.k === "const" && which !== "law" && which !== "axiom" && which !== "prove")) {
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
        if (called.has("prove")) badProofs.push({ file: m.file, diag: declares === "prove" && d.k === "bad" ? d.diag : odd("proof") });
      }
      if (d.k !== "const") continue;
      const key = keyOf(m.file, d.name);
      try {
        if ((which === "law" || which === "axiom") && d.init.k === "call") {
          const arg = d.init.args[0];
          if (d.init.args.length !== 1 || arg?.k !== "arrow")
            reject("L0110", d.init.at, `\`${which}\` takes one arrow function`, "its parameters are the values the law holds for, and its body is a boolean", [
              `write \`${which}((x: T): boolean => ...)\``,
            ]);
          const arrow = arg as Expr & { k: "arrow" };
          if (arrow.tparams.length) reject("L0110", arrow.at, `${which === "law" ? "a law" : "an axiom"} cannot have type parameters yet`, "state it for a concrete type");
          const { params, inner } = E.paramsOf(arrow, new Map());
          rejected.set(key, { code: "L0111", title: `\`${d.name}\` is ${which === "law" ? "a law" : "an axiom"}, not a function`, at: d.nameAt, notes: [], help: ["use it in a proof as a fact: `rewrite(laws.name(args), ...)`"] });
          laws.push({ decl: { name: key, params, body: shallow(E.bodyOf(arrow, inner, tBool), d.nameAt), at: d.nameAt }, file: m.file, short: d.name, axiom: which === "axiom" });
          continue;
        }
        if (which === "prove" && d.init.k === "call") {
          rejected.set(key, { code: "L0111", title: `\`${d.name}\` is a proof, not a function`, at: d.nameAt, notes: [], help: [] });
          const [law, body] = d.init.args;
          if (d.init.args.length !== 2 || !law || !body)
            reject("L0120", d.init.at, "`prove` takes a law and its proof", undefined, ["write `prove(laws.name, (x) => ...)`"]);
          proofs.push({ file: m.file, name: d.name, law: law!, body: body!, at: d.nameAt, span: d.at });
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
          if (!fn.ret)
            reject("S0115", d.nameAt, `\`${d.name}\` needs a return type annotation`, "nothing is inferred in the verifiable subset", [
              `write \`(${fn.params.map((p) => p.name).join(", ")}): R => ...\``,
            ]);
          const result = resolveType(m.file, fn.ret!, tvars);
          defs.set(key, { name: key, tparams: fn.tparams, params, result, body: shallow(G.bodyOf(fn, inner, result), d.nameAt), at: d.nameAt });
          if (which === "model") models.add(key);
          continue;
        }
        if (!d.type) reject("S0115", d.nameAt, `the constant \`${d.name}\` needs a type annotation`, "nothing is inferred in the verifiable subset", [`write \`const ${d.name}: T = ...\``]);
        if (isMutable(m.file, d.type!))
          reject("S0136", d.nameAt, `the constant \`${d.name}\` has a type that can be changed`, "other code could change the value in place", ["write `readonly` before every field and array in its type: `readonly T[]`, `{ readonly field: T }`"]);
        const type = resolveType(m.file, d.type!, new Set());
        defs.set(key, { name: key, tparams: [], params: null, result: type, body: shallow(E.expr(d.init, new Map(), type), d.nameAt), at: d.nameAt });
      } catch (e) {
        if (!(e instanceof Reject || e instanceof RangeError)) throw e;
        const diag = e instanceof Reject ? e.diag : tooDeep(d.nameAt);
        if (which === "law" || which === "axiom") badLaws.push({ name: key, short: d.name, file: m.file, at: d.nameAt, whole: d.at, diag, axiom: which === "axiom" });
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

  const world: World = {
    scopes,
    datas,
    expr: (file, e, sc, want) => elab(file).expr(e, sc, want),
    typeOf: (file, e, sc) => elab(file).typeOfExpr(e, sc),
    lawParams: (key) => laws.find((l) => l.decl.name === key)?.decl.params.map((p) => p.type) ?? [],
    lawRef: (file, e) => {
      const b = elab(file).bindingOf(e, new Map());
      return b?.k === "def" ? b.key : null;
    },
    api: (file, e) => {
      const b = elab(file).bindingOf(e, new Map());
      return b?.k === "api" ? b.name : null;
    },
  };

  return { prog: { datas, defs }, read: modules.filter((m) => !m.api).map((m) => m.file), rejected, typeProblem, laws, badLaws, proofs, badProofs, unreadable: [...modules.flatMap((m) => (m.unreadable ? [m.unreadable] : [])), ...strangers], models, world };
};
