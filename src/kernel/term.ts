// Core language of the kernel: types, terms, declarations, and the pure
// structural operations on them (canonical keys, substitution, replacement).

export type Span = { readonly file: string; readonly start: number; readonly end: number };

export type Type =
  | { readonly k: "int" }
  | { readonly k: "bool" }
  | { readonly k: "str" }
  /** A JavaScript number: a 64-bit float. */
  | { readonly k: "num" }
  | { readonly k: "never" }
  | { readonly k: "data"; readonly name: string; readonly args: readonly Type[] }
  | { readonly k: "fn"; readonly params: readonly Type[]; readonly result: Type }
  | { readonly k: "tvar"; readonly name: string };

/** Operations on numbers. They are separate from the bigint ones: no algebra applies to them. */
export type NumOp =
  | "fadd" | "fsub" | "fmul" | "fdiv" | "fmod" | "fneg"
  | "flt" | "fle" | "feq"
  /** Are both whole numbers that a float holds exactly, and their neighbours too: `Number.isSafeInteger`? */
  | "fsafe"
  | "ffloor" | "fceil" | "ftrunc" | "fround" | "fabs" | "fsign" | "fsqrt" | "fmin" | "fmax";

export type PrimOp = "add" | "sub" | "mul" | "neg" | "lt" | "le" | "eq" | "eqPrim" | "not" | "concat" | NumOp;

export type Param = { readonly name: string; readonly type: Type };

/** One arm of a match: `binders` pairs a field name with the variable bound to it. */
export type Arm = {
  readonly tag: string;
  readonly binders: readonly (readonly [string, string])[];
  readonly body: Term;
};

export type Term =
  | { readonly k: "var"; readonly name: string; readonly at?: Span }
  | { readonly k: "ref"; readonly name: string; readonly at?: Span }
  | { readonly k: "int"; readonly v: bigint; readonly at?: Span }
  | { readonly k: "bool"; readonly v: boolean; readonly at?: Span }
  | { readonly k: "str"; readonly v: string; readonly at?: Span }
  | { readonly k: "num"; readonly v: number; readonly at?: Span }
  | { readonly k: "ctor"; readonly tag: string; readonly fields: readonly (readonly [string, Term])[]; readonly at?: Span }
  | { readonly k: "lam"; readonly params: readonly Param[]; readonly body: Term; readonly at?: Span }
  | { readonly k: "app"; readonly fn: Term; readonly args: readonly Term[]; readonly at?: Span }
  | { readonly k: "prim"; readonly op: PrimOp; readonly args: readonly Term[]; readonly at?: Span }
  | { readonly k: "if"; readonly cond: Term; readonly then: Term; readonly else: Term; readonly at?: Span }
  | { readonly k: "match"; readonly scrut: Term; readonly arms: readonly Arm[]; readonly at?: Span }
  | { readonly k: "let"; readonly name: string; readonly type?: Type; readonly value: Term; readonly body: Term; readonly at?: Span };

/** One case of a tagged union. `from` names the type a case was taken from, when a union is built out of other unions. */
export type Ctor = { readonly tag: string; readonly fields: readonly Param[]; readonly from?: string };

export type DataDecl = {
  readonly name: string;
  readonly tparams: readonly string[];
  readonly ctors: readonly Ctor[];
  /** The unions this one is built out of. A value of any of them is a value of this type. */
  readonly includes?: readonly string[];
  readonly at?: Span;
};

/** A top-level definition. `params === null` marks a constant. */
export type Def = {
  readonly name: string;
  readonly tparams: readonly string[];
  readonly params: readonly Param[] | null;
  readonly result: Type;
  readonly body: Term;
  readonly at?: Span;
};

export type Program = {
  readonly datas: ReadonlyMap<string, DataDecl>;
  readonly defs: ReadonlyMap<string, Def>;
};

/** A law: for all `params`, `body` (a boolean term) is `true`. */
export type LawDecl = {
  readonly name: string;
  readonly params: readonly Param[];
  readonly body: Term;
  readonly at?: Span;
};

// ---- builtins -------------------------------------------------------------

export const LIST = "List";
export const NIL = "[]";
export const CONS = "::";

/**
 * Strings and missing values as data. The front end turns `"a" | "b"` into a
 * type with a case per string, whose tag is the string in quotes, and `T | null`
 * into one with the cases `?null` and `?null.some`. An object's tag never contains a
 * quote or a question mark, so none of these is ever taken for an object.
 */
export const MISSING = { null: "?null", undefined: "?undefined" } as const;
/**
 * `ReadonlySet<T>` and `ReadonlyMap<K, V>`, each a type with one case of the same
 * name. A set holds its elements and a map its keys and their values, in the
 * order they were first added. No source can write the names of their fields.
 */
export const SET = "?Set";
export const MAP = "?Map";
/** `Iterable<T>`: what a `for ... of` loop or `[...x]` would go through, in that order. */
export const ITERABLE = "?Iterable";
/** `readonly [A, B]`: in JavaScript an array of that length. Its fields are `0`, `1`, ... */
export const tupleName = (length: number): string => `?Tuple${length}`;
export const isTupleName = (name: string): boolean => /^\?Tuple\d+$/.test(name);
export const isSome = (tag: string): boolean => tag.startsWith("?") && tag.endsWith(".some");
export const literalTag = (value: string): string => JSON.stringify(value);
export const isLiteralTag = (tag: string): boolean => tag.startsWith('"');

/**
 * The field that tells the cases of a union apart need not be called `tag`.
 * Another name becomes part of the tag, `kind:a`, or `ok=true` for a boolean, so
 * that `{ kind: "a" }` is never taken for `{ tag: "a" }`.
 */
export const caseTag = (field: string, value: string | boolean): string => (typeof value === "boolean" ? `${field}=${value}` : field === "tag" ? value : `${field}:${value}`);
const CASE = /^([\p{ID_Start}_$][\p{ID_Continue}$]*)([:=])/u;
/** The field of an object that its tag was written in, and what it holds there. */
export const caseOf = (tag: string): { readonly field: string; readonly value: string | boolean } => {
  const named = CASE.exec(tag);
  if (!named) return { field: "tag", value: tag };
  const value = tag.slice(named[0].length);
  return { field: named[1]!, value: named[2] === "=" ? value === "true" : value };
};

/**
 * The names of opaque functions: `.trim` for a method, `=String` for a function
 * of the language, `@file:name` for one of the program, and `<` on strings. No name
 * in a program starts with any of these.
 */
export const isOpaque = (name: string): boolean => /^[.=@<]/.test(name);

/** A tag as the source writes it: `admin`, `null`, `some`. */
export const plainTag = (tag: string): string => (isLiteralTag(tag) ? (JSON.parse(tag) as string) : tag.startsWith("?") ? tag.slice(isSome(tag) ? tag.length - 4 : 1) : String(caseOf(tag).value));

export const tInt: Type = { k: "int" };
export const tBool: Type = { k: "bool" };
export const tStr: Type = { k: "str" };
export const tNum: Type = { k: "num" };

/** Canonical text of a number: `-0` and `NaN` are values of their own. */
export const numText = (v: number): string => (Object.is(v, -0) ? "-0" : String(v));
export const tNever: Type = { k: "never" };
export const tList = (elem: Type): Type => ({ k: "data", name: LIST, args: [elem] });

export const LIST_DECL: DataDecl = {
  name: LIST,
  tparams: ["T"],
  ctors: [
    { tag: NIL, fields: [] },
    { tag: CONS, fields: [{ name: "head", type: { k: "tvar", name: "T" } }, { name: "tail", type: tList({ k: "tvar", name: "T" }) }] },
  ],
};

export const dataOf = (prog: Program, name: string): DataDecl | undefined =>
  name === LIST ? LIST_DECL : prog.datas.get(name);

// ---- constructors ---------------------------------------------------------

export const TRUE: Term = { k: "bool", v: true };
export const FALSE: Term = { k: "bool", v: false };
export const v = (name: string): Term => ({ k: "var", name });
export const prim = (op: PrimOp, ...args: Term[]): Term => ({ k: "prim", op, args });

const byName = (a: readonly [string, unknown], b: readonly [string, unknown]): number =>
  a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0;

export const sortFields = <T>(fields: readonly (readonly [string, T])[]): readonly (readonly [string, T])[] =>
  [...fields].sort(byName);

export const isValue = (t: Term): boolean =>
  t.k === "int" || t.k === "bool" || t.k === "str" || t.k === "num" || t.k === "ctor" || t.k === "lam";

// ---- canonical keys -------------------------------------------------------

export type KeyOpts = {
  /** Maps a definition name to what stands for it (a content hash, for claims). */
  readonly ref?: (name: string) => string;
  /** Maps a data type name likewise. */
  readonly data?: (name: string) => string;
};

export const typeKey = (t: Type, opts: KeyOpts = {}): string => {
  switch (t.k) {
    case "int":
    case "bool":
    case "str":
    case "num":
    case "never":
      return t.k;
    case "tvar":
      return `'${JSON.stringify(t.name)}`;
    case "data":
      return `(${JSON.stringify(opts.data ? opts.data(t.name) : t.name)}${t.args.map((a) => " " + typeKey(a, opts)).join("")})`;
    case "fn":
      return `(fn [${t.params.map((p) => typeKey(p, opts)).join(" ")}] ${typeKey(t.result, opts)})`;
  }
};

/**
 * Canonical text of a term. Every name is quoted, so that no name can be read
 * as structure. Two terms have the same key exactly when they are
 * equal up to the names of bound variables, field order and source spans.
 */
export const termKey = (term: Term, opts: KeyOpts = {}): string => {
  const go = (t: Term, scope: ReadonlyMap<string, number>, depth: number): string => {
    switch (t.k) {
      case "var": {
        const level = scope.get(t.name);
        return level === undefined ? `v:${JSON.stringify(t.name)}` : `#${level}`;
      }
      case "ref":
        return `r:${JSON.stringify(opts.ref ? opts.ref(t.name) : t.name)}`;
      case "int":
        return `i${t.v}`;
      case "bool":
        return t.v ? "T" : "F";
      case "str":
        return `s${JSON.stringify(t.v)}`;
      case "num":
        return `n${numText(t.v)}`;
      case "ctor":
        return `(c ${JSON.stringify(t.tag)}${sortFields(t.fields).map(([n, f]) => ` ${JSON.stringify(n)}=${go(f, scope, depth)}`).join("")})`;
      case "lam": {
        const s = new Map(scope);
        t.params.forEach((p, i) => s.set(p.name, depth + i));
        const types = t.params.map((p) => typeKey(p.type, opts)).join(" ");
        return `(lam [${types}] ${go(t.body, s, depth + t.params.length)})`;
      }
      case "app":
        return `(app ${go(t.fn, scope, depth)}${t.args.map((a) => " " + go(a, scope, depth)).join("")})`;
      case "prim":
        return `(${t.op === "eqPrim" ? "eq" : t.op}${t.args.map((a) => " " + go(a, scope, depth)).join("")})`;
      case "if":
        return `(if ${go(t.cond, scope, depth)} ${go(t.then, scope, depth)} ${go(t.else, scope, depth)})`;
      case "match": {
        // Arms and binders keep their order: the elaborator always writes them in declaration order.
        const arms = t.arms.map((arm) => {
          const s = new Map(scope);
          arm.binders.forEach(([, name], i) => s.set(name, depth + i));
          return `(arm ${JSON.stringify(arm.tag)} [${arm.binders.map(([f]) => JSON.stringify(f)).join(" ")}] ${go(arm.body, s, depth + arm.binders.length)})`;
        });
        return `(match ${go(t.scrut, scope, depth)} ${arms.join(" ")})`;
      }
      case "let": {
        const s = new Map(scope);
        s.set(t.name, depth);
        return `(let ${go(t.value, scope, depth)} ${go(t.body, s, depth + 1)})`;
      }
    }
  };
  return go(term, new Map(), 0);
};

// ---- variables and substitution -------------------------------------------

export const freeVars = (term: Term): ReadonlySet<string> => {
  const out = new Set<string>();
  const go = (t: Term, bound: ReadonlySet<string>): void => {
    switch (t.k) {
      case "var":
        if (!bound.has(t.name)) out.add(t.name);
        return;
      case "ref":
      case "int":
      case "bool":
      case "str":
      case "num":
        return;
      case "ctor":
        t.fields.forEach(([, f]) => go(f, bound));
        return;
      case "lam":
        go(t.body, new Set([...bound, ...t.params.map((p) => p.name)]));
        return;
      case "app":
        go(t.fn, bound);
        t.args.forEach((a) => go(a, bound));
        return;
      case "prim":
        t.args.forEach((a) => go(a, bound));
        return;
      case "if":
        go(t.cond, bound);
        go(t.then, bound);
        go(t.else, bound);
        return;
      case "match":
        go(t.scrut, bound);
        t.arms.forEach((arm) => go(arm.body, new Set([...bound, ...arm.binders.map(([, n]) => n)])));
        return;
      case "let":
        go(t.value, bound);
        go(t.body, new Set([...bound, t.name]));
        return;
    }
  };
  go(term, new Set());
  return out;
};

/**
 * Capture-avoiding substitution of free variables. `avoid` holds every name
 * that is free in something still to be put in place. A renamed binder joins
 * it, so that no binder further in can capture the new name.
 */
export const subst = (term: Term, map: ReadonlyMap<string, Term>): Term => {
  if (map.size === 0) return term;
  const outer = new Set<string>();
  for (const t of map.values()) for (const n of freeVars(t)) outer.add(n);

  const rename = (name: string, body: Term, avoid: ReadonlySet<string>): string => {
    if (!avoid.has(name)) return name;
    const taken = new Set([...avoid, ...freeVars(body)]);
    const base = name.split("'")[0] ?? name;
    for (let i = 1; ; i++) {
      const candidate = `${base}'${i}`;
      if (!taken.has(candidate)) return candidate;
    }
  };

  /** Enters a binder: its new name, with `next` and `avoid` updated for the body. */
  const enter = (name: string, body: Term, next: Map<string, Term>, avoid: Set<string>): string => {
    const renamed = rename(name, body, avoid);
    if (renamed === name) next.delete(name);
    else {
      next.set(name, v(renamed));
      avoid.add(renamed);
    }
    return renamed;
  };

  const go = (t: Term, m: ReadonlyMap<string, Term>, avoid: ReadonlySet<string>): Term => {
    if (m.size === 0) return t;
    switch (t.k) {
      case "var":
        return m.get(t.name) ?? t;
      case "ref":
      case "int":
      case "bool":
      case "str":
      case "num":
        return t;
      case "ctor":
        return { ...t, fields: t.fields.map(([n, f]) => [n, go(f, m, avoid)] as const) };
      case "lam": {
        const next = new Map(m);
        const inner = new Set(avoid);
        const params = t.params.map((p) => ({ name: enter(p.name, t.body, next, inner), type: p.type }));
        return { ...t, params, body: go(t.body, next, inner) };
      }
      case "app":
        return { ...t, fn: go(t.fn, m, avoid), args: t.args.map((a) => go(a, m, avoid)) };
      case "prim":
        return { ...t, args: t.args.map((a) => go(a, m, avoid)) };
      case "if":
        return { ...t, cond: go(t.cond, m, avoid), then: go(t.then, m, avoid), else: go(t.else, m, avoid) };
      case "match":
        return {
          ...t,
          scrut: go(t.scrut, m, avoid),
          arms: t.arms.map((arm) => {
            const next = new Map(m);
            const inner = new Set(avoid);
            const binders = arm.binders.map(([field, name]) => [field, enter(name, arm.body, next, inner)] as const);
            return { tag: arm.tag, binders, body: go(arm.body, next, inner) };
          }),
        };
      case "let": {
        const next = new Map(m);
        const inner = new Set(avoid);
        const name = enter(t.name, t.body, next, inner);
        return { ...t, name, value: go(t.value, m, avoid), body: go(t.body, next, inner) };
      }
    }
  };
  return go(term, map, outer);
};

/**
 * Replaces every subterm with the same key as `from` by `to`. Returns the
 * count too. Under a binder that reuses a name free in `from` or `to`, that
 * name means something else, so nothing there is replaced.
 */
export const replaceAll = (term: Term, from: Term, to: Term): { readonly term: Term; readonly count: number } => {
  let count = 0;
  const fromKey = termKey(from);
  const free = new Set([...freeVars(from), ...freeVars(to)]);
  const under = (names: readonly string[], body: Term): Term => (names.some((n) => free.has(n)) ? body : go(body));
  const go = (t: Term): Term => {
    if (termKey(t) === fromKey) {
      count++;
      return to;
    }
    switch (t.k) {
      case "var":
      case "ref":
      case "int":
      case "bool":
      case "str":
      case "num":
        return t;
      case "ctor":
        return { ...t, fields: t.fields.map(([n, f]) => [n, go(f)] as const) };
      case "lam":
        return { ...t, body: under(t.params.map((p) => p.name), t.body) };
      case "app":
        return { ...t, fn: go(t.fn), args: t.args.map(go) };
      case "prim":
        return { ...t, args: t.args.map(go) };
      case "if":
        return { ...t, cond: go(t.cond), then: go(t.then), else: go(t.else) };
      case "match":
        return { ...t, scrut: go(t.scrut), arms: t.arms.map((arm) => ({ ...arm, body: under(arm.binders.map(([, n]) => n), arm.body) })) };
      case "let":
        return { ...t, value: go(t.value), body: under([t.name], t.body) };
    }
  };
  const out = go(term);
  return { term: out, count };
};

/** Does `part` occur in `term`? */
export const contains = (term: Term, part: Term): boolean => replaceAll(term, part, TRUE).count > 0;

/** Does a term compare anything for equality? */
export const hasEq = (t: Term): boolean => {
  switch (t.k) {
    case "var":
    case "ref":
    case "int":
    case "bool":
    case "str":
    case "num":
      return false;
    case "ctor":
      return t.fields.some(([, f]) => hasEq(f));
    case "lam":
      return hasEq(t.body);
    case "app":
      return hasEq(t.fn) || t.args.some(hasEq);
    case "prim":
      return t.op === "eq" || t.op === "eqPrim" || t.args.some(hasEq);
    case "if":
      return hasEq(t.cond) || hasEq(t.then) || hasEq(t.else);
    case "match":
      return hasEq(t.scrut) || t.arms.some((arm) => hasEq(arm.body));
    case "let":
      return hasEq(t.value) || hasEq(t.body);
  }
};

/** The terms directly inside a term. */
export const childrenOf = (t: Term): readonly Term[] => {
  switch (t.k) {
    case "var":
    case "ref":
    case "int":
    case "bool":
    case "str":
    case "num":
      return [];
    case "ctor":
      return t.fields.map(([, f]) => f);
    case "lam":
      return [t.body];
    case "app":
      return [t.fn, ...t.args];
    case "prim":
      return t.args;
    case "if":
      return [t.cond, t.then, t.else];
    case "match":
      return [t.scrut, ...t.arms.map((arm) => arm.body)];
    case "let":
      return [t.value, t.body];
  }
};

/** Every definition a term refers to. */
export const refsOf = (term: Term): ReadonlySet<string> => {
  const out = new Set<string>();
  const go = (t: Term): void => {
    switch (t.k) {
      case "ref":
        out.add(t.name);
        return;
      case "var":
      case "int":
      case "bool":
      case "str":
      case "num":
        return;
      case "ctor":
        t.fields.forEach(([, f]) => go(f));
        return;
      case "lam":
        go(t.body);
        return;
      case "app":
        go(t.fn);
        t.args.forEach(go);
        return;
      case "prim":
        t.args.forEach(go);
        return;
      case "if":
        go(t.cond);
        go(t.then);
        go(t.else);
        return;
      case "match":
        go(t.scrut);
        t.arms.forEach((arm) => go(arm.body));
        return;
      case "let":
        go(t.value);
        go(t.body);
        return;
    }
  };
  go(term);
  return out;
};
