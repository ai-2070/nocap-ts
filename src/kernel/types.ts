// The kernel's type checker. It validates core terms; it never rewrites them.
// Every variable and parameter is annotated, so checking is one bidirectional
// pass with no unification beyond matching a generic callee's parameters.

import { bail } from "./fail.ts";
import { showType } from "./show.ts";
import {
  CONS,
  LIST,
  NIL,
  dataOf,
  hasEq,
  isLiteralTag,
  plainTag,
  refsOf,
  tBool,
  tInt,
  tNever,
  tNum,
  tStr,
  typeKey,
  type Ctor,
  type DataDecl,
  type Def,
  type LawDecl,
  type Program,
  type Span,
  type Term,
  type Type,
} from "./term.ts";

export type TypeEnv = {
  readonly prog: Program;
  readonly vars: ReadonlyMap<string, Type>;
  readonly tvars: ReadonlySet<string>;
  /** May values whose type is a type parameter be compared? Set for definitions that `comparesGenerics`. */
  readonly compares: boolean;
};

const tagName = (tag: string): string => (tag === NIL ? "[]" : tag === CONS ? "[head, ...tail]" : tag === "" ? "{ ... }" : isLiteralTag(tag) ? tag : tag.startsWith("?") ? `\`${plainTag(tag)}\`` : `"${tag}"`);

export const substType = (t: Type, bind: ReadonlyMap<string, Type>): Type => {
  switch (t.k) {
    case "tvar":
      return bind.get(t.name) ?? t;
    case "data":
      return { k: "data", name: t.name, args: t.args.map((a) => substType(a, bind)) };
    case "fn":
      return { k: "fn", params: t.params.map((p) => substType(p, bind)), result: substType(t.result, bind) };
    default:
      return t;
  }
};

export const assignable = (prog: Program, from: Type, to: Type): boolean => {
  if (from.k === "never") return true;
  switch (to.k) {
    case "int":
    case "bool":
    case "str":
    case "num":
    case "never":
      return from.k === to.k;
    case "tvar":
      return from.k === "tvar" && from.name === to.name;
    case "data":
      if (from.k !== "data") return false;
      // A union built out of other unions accepts a value of any of them.
      if (from.name !== to.name) return dataOf(prog, to.name)?.includes?.includes(from.name) ?? false;
      return from.args.length === to.args.length && from.args.every((a, i) => assignable(prog, a, to.args[i]!));
    case "fn":
      return (
        from.k === "fn" &&
        from.params.length === to.params.length &&
        from.params.every((p, i) => assignable(prog, to.params[i]!, p)) &&
        assignable(prog, from.result, to.result)
      );
  }
};

const join = (prog: Program, a: Type, b: Type): Type | null => (assignable(prog, a, b) ? b : assignable(prog, b, a) ? a : null);

const mentions = (t: Type, names: ReadonlySet<string>): boolean => {
  switch (t.k) {
    case "tvar":
      return names.has(t.name);
    case "data":
      return t.args.some((a) => mentions(a, names));
    case "fn":
      return t.params.some((p) => mentions(p, names)) || mentions(t.result, names);
    default:
      return false;
  }
};

const matchType = (prog: Program, pattern: Type, actual: Type, tps: ReadonlySet<string>, bind: Map<string, Type>): void => {
  if (actual.k === "never") return;
  if (pattern.k === "tvar" && tps.has(pattern.name)) {
    const prev = bind.get(pattern.name);
    bind.set(pattern.name, prev ? (join(prog, prev, actual) ?? prev) : actual);
    return;
  }
  if (pattern.k === "data" && actual.k === "data" && pattern.name === actual.name) {
    pattern.args.forEach((a, i) => actual.args[i] && matchType(prog, a, actual.args[i]!, tps, bind));
    return;
  }
  if (pattern.k === "fn" && actual.k === "fn" && pattern.params.length === actual.params.length) {
    pattern.params.forEach((p, i) => matchType(prog, p, actual.params[i]!, tps, bind));
    matchType(prog, pattern.result, actual.result, tps, bind);
  }
};

const instantiate = (decl: DataDecl, args: readonly Type[]): ReadonlyMap<string, Type> =>
  new Map(decl.tparams.map((name, i) => [name, args[i] ?? tNever] as const));

export const ctorFields = (decl: DataDecl, ctor: Ctor, args: readonly Type[]): readonly { name: string; type: Type }[] => {
  const bind = instantiate(decl, args);
  return ctor.fields.map((f) => ({ name: f.name, type: substType(f.type, bind) }));
};

export const wfType = (env: TypeEnv, t: Type, at: Span | undefined): void => {
  switch (t.k) {
    case "tvar":
      if (!env.tvars.has(t.name)) bail("T0130", at, `unknown type parameter \`${t.name}\``, { label: "not declared on this definition" });
      return;
    case "data": {
      const decl = dataOf(env.prog, t.name);
      if (!decl) return bail("T0131", at, `unknown type \`${showType(t)}\``, { label: "no such type in the verifiable subset" });
      if (decl.tparams.length !== t.args.length)
        bail("T0132", at, `type \`${showType({ k: "data", name: t.name, args: [] })}\` takes ${decl.tparams.length} type argument(s), found ${t.args.length}`);
      t.args.forEach((a) => wfType(env, a, at));
      return;
    }
    case "fn":
      t.params.forEach((p) => wfType(env, p, at));
      wfType(env, t.result, at);
      return;
    default:
      return;
  }
};

const mismatch = (at: Span | undefined, expected: Type, found: Type, what = "mismatched types"): never =>
  bail("T0100", at, what, {
    label: `expected \`${showType(expected)}\`, found \`${showType(found)}\``,
    notes: [
      { label: "expected", text: showType(expected) },
      { label: "found", text: showType(found) },
    ],
  });

/** Does a value of this type hold a function? Fields never do by themselves (`checkData`), so the arguments decide. */
const hasTvar = (t: Type): boolean => t.k === "tvar" || (t.k === "data" && t.args.some(hasTvar)) || (t.k === "fn" && (t.params.some(hasTvar) || hasTvar(t.result)));

/** Can values of this type be compared, here? A type parameter can when no instance of it holds a function. */
const comparable = (env: TypeEnv, t: Type): boolean => !hasFn(t) && (env.compares || !hasTvar(t));

export const hasFn = (t: Type): boolean => t.k === "fn" || (t.k === "data" && t.args.some(hasFn));

/**
 * Does calling this definition compare values whose type is one of its type
 * parameters? Read off conservatively: any equality in a generic definition,
 * or in one it refers to, counts. Functions cannot be compared, so such a
 * definition cannot be used at a type that holds one.
 */
const comparesGenerics = (prog: Program, name: string): boolean => {
  const seen = new Set<string>();
  const stack = [name];
  while (stack.length) {
    const next = stack.pop()!;
    if (seen.has(next)) continue;
    seen.add(next);
    const def = prog.defs.get(next);
    if (!def || def.tparams.length === 0) continue;
    if (hasEq(def.body)) return true;
    stack.push(...refsOf(def.body));
  }
  return false;
};

const findCtors = (prog: Program, tag: string, fieldNames: readonly string[]): { decl: DataDecl; ctor: Ctor }[] => {
  const wanted = [...fieldNames].sort().join(",");
  const out: { decl: DataDecl; ctor: Ctor }[] = [];
  const consider = (decl: DataDecl): void => {
    for (const ctor of decl.ctors) {
      if (ctor.tag !== tag || ctor.from !== undefined) continue;
      if (ctor.fields.map((f) => f.name).sort().join(",") === wanted) out.push({ decl, ctor });
    }
  };
  if (tag === NIL || tag === CONS) consider(dataOf(prog, LIST)!);
  else for (const decl of prog.datas.values()) consider(decl);
  return out;
};

const applyParams = (
  env: TypeEnv,
  tparams: readonly string[],
  params: readonly { name: string; type: Type }[],
  result: Type,
  args: readonly Term[],
  what: string,
  at: Span | undefined,
  callee?: string,
): Type => {
  if (params.length !== args.length)
    bail("T0103", at, `${what} takes ${params.length} argument(s), found ${args.length}`, { label: `expected ${params.length} argument(s)` });
  if (tparams.length === 0) {
    args.forEach((a, i) => check(env, a, params[i]!.type));
    return result;
  }
  const tps = new Set(tparams);
  const bind = new Map<string, Type>();
  const found = args.map((a, i) => {
    const pt = params[i]!.type;
    if (!mentions(pt, tps)) {
      check(env, a, pt);
      return null;
    }
    const actual = synth(env, a);
    matchType(env.prog, pt, actual, tps, bind);
    return actual;
  });
  const full = new Map(tparams.map((name) => [name, bind.get(name) ?? tNever] as const));
  found.forEach((actual, i) => {
    const expected = substType(params[i]!.type, full);
    if (actual && !assignable(env.prog, actual, expected)) mismatch(args[i]!.at ?? at, expected, actual);
  });
  if (callee !== undefined && comparesGenerics(env.prog, callee) && ![...full.values()].every((t) => comparable(env, t)))
    bail("T0140", at, `${what} compares values with \`eq\`, and functions cannot be compared for equality`, { label: "used here at a type that holds a function" });
  return substType(result, full);
};

/**
 * The front end decides whether `+`, `<` or `===` is the bigint or the number
 * operation, from the annotations it can see. When it could not see that an
 * operand is a number, the operation arrives here as the bigint one.
 */
const unresolved = (at: Span | undefined): never =>
  bail("T0143", at, "this operates on a `number`, but reads as a bigint operation", {
    label: "the operand's type could not be seen where the operator is",
    help: [
      "give the operand a visible type: bind it first with `const x: number = ...`, or annotate the function it comes from",
      "in a proof, a name gets its type from the law's parameters or from splitting a variable with `cases`",
    ],
  });

/** The operands of a bigint operation. */
const bigints = (env: TypeEnv, t: Term & { k: "prim" }): void => {
  for (const arg of t.args) {
    const type = synth(env, arg);
    if (type.k === "num") unresolved(arg.at ?? t.at);
    if (!assignable(env.prog, type, tInt)) mismatch(arg.at ?? t.at, tInt, type);
  }
};

export const synth = (env: TypeEnv, t: Term): Type => {
  switch (t.k) {
    case "var": {
      const type = env.vars.get(t.name);
      return type ?? bail("T0101", t.at, `unknown variable \`${t.name}\``, { label: "not in scope" });
    }
    case "ref": {
      const def = env.prog.defs.get(t.name);
      if (!def) return bail("T0102", t.at, `unknown definition \`${t.name}\``, { label: "not a definition in the verifiable subset" });
      if (def.params === null) return def.result;
      if (def.tparams.length)
        bail("T0110", t.at, "a generic function can only be called, not passed as a value", {
          label: "wrap it in an arrow function with annotated parameters",
        });
      return { k: "fn", params: def.params.map((p) => p.type), result: def.result };
    }
    case "int":
      return tInt;
    case "bool":
      return tBool;
    case "str":
      return tStr;
    case "num":
      return tNum;
    case "ctor": {
      const names = t.fields.map(([n]) => n);
      const found = findCtors(env.prog, t.tag, names);
      if (found.length === 0)
        bail("T0120", t.at, `no type has a constructor ${tagName(t.tag)} with fields {${names.join(", ")}}`, {
          label: "unknown constructor",
        });
      if (found.length > 1)
        bail("T0121", t.at, `constructor ${tagName(t.tag)} is ambiguous`, {
          label: `could be ${found.map((f) => `\`${showType({ k: "data", name: f.decl.name, args: [] })}\``).join(" or ")}`,
          help: ["give the surrounding `const`, parameter or return position a type annotation"],
        });
      const { decl, ctor } = found[0]!;
      if (decl.tparams.length === 0) {
        t.fields.forEach(([n, f]) => check(env, f, ctor.fields.find((x) => x.name === n)!.type));
        return { k: "data", name: decl.name, args: [] };
      }
      const params = ctor.fields.map((f) => ({ name: f.name, type: f.type }));
      const args = params.map((p) => t.fields.find(([n]) => n === p.name)![1]);
      return applyParams(env, decl.tparams, params, { k: "data", name: decl.name, args: decl.tparams.map((name) => ({ k: "tvar", name }) as Type) }, args, "constructor", t.at);
    }
    case "lam": {
      t.params.forEach((p) => wfType(env, p.type, t.at));
      const vars = new Map(env.vars);
      t.params.forEach((p) => vars.set(p.name, p.type));
      return { k: "fn", params: t.params.map((p) => p.type), result: synth({ ...env, vars }, t.body) };
    }
    case "app": {
      if (t.fn.k === "ref") {
        const def = env.prog.defs.get(t.fn.name);
        if (def && def.params !== null) return applyParams(env, def.tparams, def.params, def.result, t.args, `\`${def.name.slice(def.name.lastIndexOf(":") + 1)}\``, t.at, def.name);
      }
      const ft = synth(env, t.fn);
      if (ft.k !== "fn") return bail("T0104", t.fn.at ?? t.at, "this is not a function", { label: `has type \`${showType(ft)}\`` });
      return applyParams(env, [], ft.params.map((type, i) => ({ name: `arg${i}`, type })), ft.result, t.args, "this function", t.at);
    }
    case "prim": {
      const [a, b] = t.args;
      switch (t.op) {
        case "add":
        case "sub":
        case "mul":
          bigints(env, t);
          return tInt;
        case "neg":
          bigints(env, t);
          return tInt;
        case "lt":
        case "le":
          bigints(env, t);
          return tBool;
        case "fadd":
        case "fsub":
        case "fmul":
        case "fdiv":
        case "fmod":
        case "fmin":
        case "fmax":
          check(env, a!, tNum);
          check(env, b!, tNum);
          return tNum;
        case "fneg":
        case "ffloor":
        case "fceil":
        case "ftrunc":
        case "fround":
        case "fabs":
        case "fsign":
        case "fsqrt":
          check(env, a!, tNum);
          return tNum;
        case "flt":
        case "fle":
        case "feq":
        case "fsafe":
          check(env, a!, tNum);
          check(env, b!, tNum);
          return tBool;
        case "not":
          check(env, a!, tBool);
          return tBool;
        case "concat":
          check(env, a!, tStr);
          check(env, b!, tStr);
          return tStr;
        case "eq":
        case "eqPrim": {
          const ta = synth(env, a!);
          const tb = synth(env, b!);
          const both = join(env.prog, ta, tb);
          if (!both) return mismatch(b!.at ?? t.at, ta, tb, "the two sides of an equality have different types");
          if (t.op === "eqPrim" && both.k === "num") unresolved(t.at);
          if (t.op === "eqPrim" && both.k !== "int" && both.k !== "bool" && both.k !== "str" && both.k !== "never")
            bail("T0141", t.at, "`===` compares object identity in JavaScript", {
              label: `both sides have type \`${showType(both)}\``,
              help: ["use `eq(a, b)` from nocap-ts for structural equality"],
            });
          if (!comparable(env, both)) bail("T0140", t.at, "functions cannot be compared for equality", { label: `type \`${showType(both)}\`` });
          return tBool;
        }
      }
    }
    // never falls through: every prim case returns
    case "if": {
      check(env, t.cond, tBool);
      const a = synth(env, t.then);
      const b = synth(env, t.else);
      return join(env.prog, a, b) ?? mismatch(t.else.at ?? t.at, a, b, "the two branches have different types");
    }
    case "match": {
      const arms = matchArms(env, t);
      let out: Type = tNever;
      for (const { vars, body } of arms) {
        const type = synth({ ...env, vars }, body);
        out = join(env.prog, out, type) ?? mismatch(body.at ?? t.at, out, type, "the arms have different types");
      }
      return out;
    }
    case "let": {
      const vars = new Map(env.vars);
      vars.set(t.name, letType(env, t));
      return synth({ ...env, vars }, t.body);
    }
  }
};

const letType = (env: TypeEnv, t: Term & { k: "let" }): Type => {
  if (!t.type) return synth(env, t.value);
  wfType(env, t.type, t.at);
  check(env, t.value, t.type);
  return t.type;
};

const matchArms = (env: TypeEnv, t: Term & { k: "match" }): { vars: ReadonlyMap<string, Type>; body: Term }[] => {
  const st = synth(env, t.scrut);
  const decl = st.k === "data" ? dataOf(env.prog, st.name) : undefined;
  if (st.k !== "data" || !decl) return bail("T0150", t.scrut.at ?? t.at, "only tagged unions and arrays can be matched on", { label: `has type \`${showType(st)}\`` });
  for (const ctor of decl.ctors) {
    const n = t.arms.filter((a) => a.tag === ctor.tag).length;
    if (n !== 1) bail("T0151", t.at, n === 0 ? `the case ${tagName(ctor.tag)} is not handled` : `the case ${tagName(ctor.tag)} is handled twice`);
  }
  return t.arms.map((arm) => {
    const ctor = decl.ctors.find((c) => c.tag === arm.tag);
    if (!ctor) return bail("T0152", t.at, `${tagName(arm.tag)} is not a case of \`${showType(st)}\``);
    const fields = ctorFields(decl, ctor, st.args);
    const vars = new Map(env.vars);
    for (const [field, name] of arm.binders) {
      const f = fields.find((x) => x.name === field);
      if (!f) return bail("T0153", t.at, `the case ${tagName(arm.tag)} has no field \`${field}\``);
      vars.set(name, f.type);
    }
    return { vars, body: arm.body };
  });
};

export const check = (env: TypeEnv, t: Term, expected: Type): void => {
  switch (t.k) {
    case "ctor": {
      if (expected.k !== "data") break;
      const decl = dataOf(env.prog, expected.name);
      if (!decl) break;
      const ctor = decl.ctors.find((c) => c.tag === t.tag);
      if (!ctor)
        return bail("T0122", t.at, `${tagName(t.tag)} is not a constructor of \`${showType(expected)}\``, {
          label: `expected one of ${decl.ctors.map((c) => tagName(c.tag)).join(", ")}`,
        });
      const fields = ctorFields(decl, ctor, expected.args);
      const given = t.fields.map(([n]) => n);
      const missing = fields.filter((f) => !given.includes(f.name)).map((f) => f.name);
      const extra = given.filter((n) => !fields.some((f) => f.name === n));
      if (missing.length || extra.length)
        bail("T0123", t.at, `wrong fields for ${tagName(t.tag)}`, {
          label: [missing.length ? `missing: ${missing.join(", ")}` : "", extra.length ? `unknown: ${extra.join(", ")}` : ""].filter(Boolean).join("; "),
        });
      distinct(given, t.at, "field");
      t.fields.forEach(([n, f]) => check(env, f, fields.find((x) => x.name === n)!.type));
      return;
    }
    case "if":
      check(env, t.cond, tBool);
      check(env, t.then, expected);
      check(env, t.else, expected);
      return;
    case "match":
      for (const { vars, body } of matchArms(env, t)) check({ ...env, vars }, body, expected);
      return;
    case "let": {
      const vars = new Map(env.vars);
      vars.set(t.name, letType(env, t));
      check({ ...env, vars }, t.body, expected);
      return;
    }
    case "lam": {
      if (expected.k !== "fn" || expected.params.length !== t.params.length) break;
      t.params.forEach((p, i) => {
        wfType(env, p.type, t.at);
        if (!assignable(env.prog, expected.params[i]!, p.type)) mismatch(t.at, expected.params[i]!, p.type, `parameter \`${p.name}\` has the wrong type`);
      });
      const vars = new Map(env.vars);
      t.params.forEach((p) => vars.set(p.name, p.type));
      check({ ...env, vars }, t.body, expected.result);
      return;
    }
    default:
      break;
  }
  const actual = synth(env, t);
  if (!assignable(env.prog, actual, expected)) mismatch(t.at, expected, actual);
};

// ---- declarations ---------------------------------------------------------

const distinct = (names: readonly string[], at: Span | undefined, what: string): void => {
  const seen = new Set<string>();
  for (const name of names) {
    if (seen.has(name)) bail("T0165", at, `the ${what} \`${name}\` appears twice`);
    seen.add(name);
  }
};

export const checkData = (prog: Program, decl: DataDecl): void => {
  checkIncludes(prog, decl);
  const env: TypeEnv = { prog, vars: new Map(), tvars: new Set(decl.tparams), compares: false };
  const tags = new Set<string>();
  distinct(decl.tparams, decl.at, "type parameter");
  for (const ctor of decl.ctors) {
    distinct(ctor.fields.map((f) => f.name), decl.at, "field");
    if (tags.has(ctor.tag)) bail("T0160", decl.at, `the tag ${tagName(ctor.tag)} appears twice in this union`);
    tags.add(ctor.tag);
    // A case without a tag is shown as `record`, which must not be confused with a tag of that name.
    if (ctor.tag === "" && decl.ctors.length > 1) bail("T0164", decl.at, "every case of a union needs a tag");
    for (const f of ctor.fields) {
      wfType(env, f.type, decl.at);
      if (hasFn(f.type))
        bail("T0161", decl.at, `field \`${f.name}\` holds a function`, {
          label: "data in the verifiable subset is first-order",
          help: ["keep functions out of tagged unions; pass them as parameters instead"],
        });
    }
  }
};

/** A union may only claim to contain another if it really has every case of it, unchanged. */
const checkIncludes = (prog: Program, decl: DataDecl): void => {
  for (const name of decl.includes ?? []) {
    const inner = dataOf(prog, name);
    if (!inner || inner.tparams.length) return bail("T0162", decl.at, `this union claims to contain \`${showType({ k: "data", name, args: [] })}\`, which is not a plain tagged union`);
    for (const ctor of inner.ctors) {
      const mine = decl.ctors.find((c) => c.tag === ctor.tag);
      const same =
        mine !== undefined &&
        mine.fields.length === ctor.fields.length &&
        ctor.fields.every((f) => {
          const g = mine.fields.find((x) => x.name === f.name);
          return g !== undefined && typeKey(g.type) === typeKey(f.type);
        });
      if (!same) bail("T0162", decl.at, `this union claims to contain \`${showType({ k: "data", name, args: [] })}\` but does not have its case ${tagName(ctor.tag)} unchanged`);
    }
  }
};

export const checkDef = (prog: Program, def: Def): void => {
  const env: TypeEnv = { prog, vars: new Map((def.params ?? []).map((p) => [p.name, p.type] as const)), tvars: new Set(def.tparams), compares: comparesGenerics(prog, def.name) };
  distinct(def.tparams, def.at, "type parameter");
  if (def.params === null && def.tparams.length) bail("T0163", def.at, "a constant cannot have type parameters");
  distinct((def.params ?? []).map((p) => p.name), def.at, "parameter");
  (def.params ?? []).forEach((p) => wfType(env, p.type, def.at));
  wfType(env, def.result, def.at);
  check(env, def.body, def.result);
};

export const checkLawStatement = (prog: Program, law: LawDecl): void => {
  const env: TypeEnv = { prog, vars: new Map(law.params.map((p) => [p.name, p.type] as const)), tvars: new Set(), compares: false };
  distinct(law.params.map((p) => p.name), law.at, "parameter");
  law.params.forEach((p) => wfType(env, p.type, law.at));
  check(env, law.body, tBool);
};
