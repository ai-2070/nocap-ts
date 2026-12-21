// Printing of terms and types. "goal" notation is compact and is what
// diagnostics show; "ts" notation is valid proof-file syntax, for suggestions.

import { CONS, ITERABLE, LIST, MAP, MISSING, NIL, SET, caseOf, isTupleName, isLiteralTag, isOpaque, isSome, numText, plainTag, type Term, type Type } from "./term.ts";

export const shortName = (name: string): string => (name.startsWith("=") ? name.slice(1) : name.slice(name.lastIndexOf(":") + 1));

export const showType = (t: Type): string => {
  switch (t.k) {
    case "int":
      return "bigint";
    case "bool":
      return "boolean";
    case "str":
      return "string";
    case "num":
      return "number";
    case "never":
      return "never";
    case "tvar":
      return t.name;
    case "fn":
      return `(${t.params.map(showType).join(", ")}) => ${showType(t.result)}`;
    case "data": {
      if (t.name === LIST) {
        const elem = t.args[0] ?? { k: "never" };
        const inner = showType(elem);
        return `readonly ${elem.k === "fn" ? `(${inner})` : inner}[]`;
      }
      // The names of these types are made up: `"a" | "b"`, and `?null` with one argument.
      if (isLiteralTag(t.name)) return t.name;
      if (t.name === SET || t.name === MAP) return `Readonly${t.name.slice(1)}<${t.args.map(showType).join(", ")}>`;
      if (isTupleName(t.name)) return `readonly [${t.args.map(showType).join(", ")}]`;
      if (t.name === ITERABLE) return `Iterable<${t.args.map(showType).join(", ")}>`;
      if (t.name === "?URL") return "URL";
      // What a function that may throw gives.
      if (t.name === "?Throws") return `${showType(t.args[0] ?? { k: "never" })}, or a throw`;
      if (t.name === MISSING.null || t.name === MISSING.undefined) {
        const inner = t.args[0] ? showType(t.args[0]) : "never";
        return `${t.args[0]?.k === "fn" ? `(${inner})` : inner} | ${t.name.slice(1)}`;
      }
      // An object type without a name is called what it looks like.
      if (t.name.startsWith("{")) return t.name;
      const args = t.args.length ? `<${t.args.map(showType).join(", ")}>` : "";
      return shortName(t.name) + args;
    }
  }
};

const enum P {
  Cond = 1,
  Or,
  And,
  Eq,
  Cmp,
  Add,
  Mul,
  Unary,
  Atom,
}

const isBool = (t: Term, value: boolean): boolean => t.k === "bool" && t.v === value;

/**
 * `numbers` names variables that are known to be numbers. On numbers `eq` is
 * not `===`, so there it is printed as written.
 */
export const show = (term: Term, ts = false, numbers: ReadonlySet<string> = new Set()): string => {
  const isNumber = (t: Term): boolean => t.k === "num" || (t.k === "var" && numbers.has(t.name)) || (t.k === "prim" && /^f/.test(t.op) && !["flt", "fle", "feq", "fsafe"].includes(t.op));

  const paren = (s: string, own: P, min: P): string => (own < min ? `(${s})` : s);

  /** The field of a set or a map that a match reads, as the front end writes it. */
  const partOf = (t: Term): { readonly obj: Term; readonly field: string } | null => {
    if (t.k !== "match" || t.arms.length !== 1) return null;
    const arm = t.arms[0]!;
    if ((arm.tag !== SET && arm.tag !== MAP) || arm.body.k !== "var") return null;
    const name = arm.body.name;
    const field = arm.binders.find(([, n]) => n === name)?.[0];
    return field === undefined ? null : { obj: t.scrut, field };
  };
  /** The items of a list that is written out to its end. */
  const listed = (t: Term): Term[] | null => {
    const items: Term[] = [];
    let cur = t;
    for (;;) {
      if (cur.k !== "ctor") return null;
      if (cur.tag === NIL) return items;
      const head = cur.fields.find(([n]) => n === "head");
      const tail = cur.fields.find(([n]) => n === "tail");
      if (cur.tag !== CONS || !head || !tail) return null;
      items.push(head[1]);
      cur = tail[1];
    }
  };
  const list = (t: Term): string | null => {
    const items: string[] = [];
    let cur = t;
    for (;;) {
      if (cur.k !== "ctor") break;
      if (cur.tag === NIL) return `[${items.join(", ")}]`;
      if (cur.tag !== CONS) break;
      const head = cur.fields.find(([n]) => n === "head");
      const tail = cur.fields.find(([n]) => n === "tail");
      if (!head || !tail) return null;
      items.push(go(head[1], P.Cond));
      cur = tail[1];
    }
    return items.length ? `[${items.join(", ")}, ...${go(cur, P.Unary)}]` : null;
  };

  const go = (t: Term, min: P): string => {
    switch (t.k) {
      case "var":
        return isOpaque(t.name) ? shortName(t.name) : t.name;
      case "ref":
        return shortName(t.name);
      case "int":
        return t.v < 0n ? paren(`${t.v}n`, P.Unary, min) : `${t.v}n`;
      case "bool":
        return String(t.v);
      case "str":
        return JSON.stringify(t.v);
      case "num":
        return t.v < 0 || Object.is(t.v, -0) ? paren(numText(t.v), P.Unary, min) : numText(t.v);
      case "ctor": {
        const asList = list(t);
        if (asList !== null) return asList;
        if (isLiteralTag(t.tag)) return t.tag;
        if (t.tag === MISSING.null || t.tag === MISSING.undefined) return t.tag.slice(1);
        if (isTupleName(t.tag)) return `[${t.fields.map(([, f]) => go(f, P.Cond)).join(", ")}]`;
        if (t.tag === "?Thrown" && t.fields.length === 0) return "thrown";
        if (t.tag === "?Ok" && t.fields.length === 1) return `ok(${go(t.fields[0]![1], P.Cond)})`;
        if (t.tag === ITERABLE && t.fields.length === 1) return go(t.fields[0]![1], min);
        if (t.tag === SET && t.fields.length === 1) {
          const items = t.fields[0]![1];
          const from = items.k === "app" && items.fn.k === "ref" && items.fn.name.startsWith("set:addAll") && items.args[0]?.k === "ctor" && items.args[0].tag === NIL ? items.args[1]! : items;
          return `new Set(${go(from, P.Cond)})`;
        }
        if (t.tag === MAP && t.fields.length === 2) {
          const [keys, values] = [listed(t.fields[0]![1]), listed(t.fields[1]![1])];
          if (keys && values && keys.length === values.length) return `new Map([${keys.map((k, i) => `[${go(k, P.Cond)}, ${go(values[i]!, P.Cond)}]`).join(", ")}])`;
          return `new Map(${go(t.fields[0]![1], P.Cond)}, ${go(t.fields[1]![1], P.Cond)})`;
        }
        if (isSome(t.tag) && t.fields.length === 1) return go(t.fields[0]![1], min);
        const fields = t.fields.map(([n, f]) => [n, go(f, P.Cond)] as const);
        const own = caseOf(t.tag);
        if (ts || t.tag === "" || own.field !== "tag" || own.value !== t.tag) {
          const parts = [...(t.tag === "" ? [] : [`${own.field}: ${JSON.stringify(own.value)}`]), ...fields.map(([n, f]) => `${n}: ${f}`)];
          return `{ ${parts.join(", ")} }`;
        }
        if (fields.length === 0) return t.tag;
        if (fields.length === 1) return `${t.tag}(${fields[0]![1]})`;
        return `${t.tag}{${fields.map(([n, f]) => `${n}: ${f}`).join(", ")}}`;
      }
      case "lam":
        return paren(`(${t.params.map((p) => (ts ? `${p.name}: ${showType(p.type)}` : p.name)).join(", ")}) => ${go(t.body, P.Cond)}`, P.Cond, min);
      case "app": {
        if (t.fn.k === "ref" && t.fn.name.startsWith("set:")) {
          const of = t.args[0] ? partOf(t.args[0]) : null;
          const fn = t.fn.name.slice(4).replace(/Number$/, "");
          if (of && fn === "has" && t.args[1]) return `${go(of.obj, P.Atom)}.has(${go(t.args[1], P.Cond)})`;
          if (of && fn === "length") return `${go(of.obj, P.Atom)}.size`;
        }
        const name = t.fn.k === "var" ? t.fn.name : "";
        if (name === "<" && t.args.length === 2) return paren(`${go(t.args[0]!, P.Cmp)} < ${go(t.args[1]!, P.Add)}`, P.Cmp, min);
        if (name.startsWith(".")) {
          // `.replace/ +/g` is the method with a regular expression as its first argument, `.slice#2` the one with two.
          const slash = name.indexOf("/");
          const method = name.slice(0, slash < 0 ? undefined : slash).replace(/#\d+$/, "");
          const given = [...(slash < 0 ? [] : [name.slice(slash)]), ...t.args.slice(1).map((a) => go(a, P.Cond))];
          return `${go(t.args[0]!, P.Atom)}${method}${name === ".length" ? "" : `(${given.join(", ")})`}`;
        }
        return `${go(t.fn, P.Atom)}(${t.args.filter((a) => a.k !== "var" || !isOpaque(a.name)).map((a) => go(a, P.Cond)).join(", ")})`;
      }
      case "prim": {
        const [a, b] = t.args;
        const bin = (op: string, own: P): string => paren(`${go(a!, own)} ${op} ${go(b!, (own + 1) as P)}`, own, min);
        switch (t.op) {
          case "add":
            return bin("+", P.Add);
          case "sub":
            return bin("-", P.Add);
          case "mul":
            return bin("*", P.Mul);
          case "lt":
            return bin("<", P.Cmp);
          case "le":
            return bin("<=", P.Cmp);
          case "eqPrim":
            return bin("===", P.Eq);
          case "eq":
            // In a proof file `===` needs no import, where it means the same.
            if (ts && [a!, b!].some((x) => x.k === "int" || x.k === "bool" || x.k === "str" || (x.k === "ctor" && (isLiteralTag(x.tag) || x.tag === MISSING.null || x.tag === MISSING.undefined)))) return bin("===", P.Eq);
            return ts || isNumber(a!) || isNumber(b!) ? `eq(${go(a!, P.Cond)}, ${go(b!, P.Cond)})` : bin("===", P.Eq);
          case "neg":
            return paren(`-${go(a!, P.Unary)}`, P.Unary, min);
          case "not":
            return paren(`!${go(a!, P.Unary)}`, P.Unary, min);
          case "concat":
            return `concat(${go(a!, P.Cond)}, ${go(b!, P.Cond)})`;
          case "fadd":
            return bin("+", P.Add);
          case "fsub":
            return bin("-", P.Add);
          case "fmul":
            return bin("*", P.Mul);
          case "fdiv":
            return bin("/", P.Mul);
          case "fmod":
            return bin("%", P.Mul);
          case "flt":
            return bin("<", P.Cmp);
          case "fle":
            return bin("<=", P.Cmp);
          case "feq":
            return bin("===", P.Eq);
          case "fsafe": {
            const one = (x: Term): string => `Number.isSafeInteger(${go(x, P.Cond)})`;
            return one(a!) === one(b!) ? one(a!) : paren(`${one(a!)} && ${one(b!)}`, P.And, min);
          }
          case "fneg":
            return paren(`-${go(a!, P.Unary)}`, P.Unary, min);
          case "ffloor":
          case "fceil":
          case "ftrunc":
          case "fround":
          case "fabs":
          case "fsign":
          case "fsqrt":
          case "fmin":
          case "fmax":
            return `Math.${t.op.slice(1)}(${t.args.map((x) => go(x, P.Cond)).join(", ")})`;
        }
      }
      // falls through is impossible: every prim case returns
      case "if": {
        if (isBool(t.else, true)) return `implies(${go(t.cond, P.Cond)}, ${go(t.then, P.Cond)})`;
        if (isBool(t.else, false)) return paren(`${go(t.cond, P.And)} && ${go(t.then, (P.And + 1) as P)}`, P.And, min);
        if (isBool(t.then, true)) return paren(`${go(t.cond, P.Or)} || ${go(t.else, (P.Or + 1) as P)}`, P.Or, min);
        return paren(`${go(t.cond, P.Or)} ? ${go(t.then, P.Cond)} : ${go(t.else, P.Cond)}`, P.Cond, min);
      }
      case "match": {
        // What the front end makes of `[...s]`, `[...m.keys()]` and `m.get(k)`.
        const whole = partOf(t);
        if (whole) return `[...${go(whole.obj, P.Atom)}${whole.field === "'keys" ? ".keys()" : whole.field === "'values" ? ".values()" : ""}]`;
        const found = t.scrut.k === "app" && t.scrut.fn.k === "ref" && t.scrut.fn.name.startsWith("set:lookup") ? partOf(t.scrut.args[0]!) : null;
        if (found && t.scrut.k === "app") return `${go(found.obj, P.Atom)}.get(${go(t.scrut.args[2]!, P.Cond)})`;
        const arms = t.arms.map((arm) => {
          const tag = arm.tag === NIL ? "nil" : arm.tag === CONS ? "cons" : arm.tag === "" ? "{}" : isLiteralTag(arm.tag) ? arm.tag : plainTag(arm.tag);
          const binders = arm.binders.length ? `(${arm.binders.map(([, n]) => n).join(", ")})` : "";
          return `${tag}${binders} => ${go(arm.body, P.Cond)}`;
        });
        return `match ${go(t.scrut, P.Atom)} { ${arms.join(", ")} }`;
      }
      case "let":
        // A value given its type, as the front end does: `'typed`.
        if (t.body.k === "var" && t.body.name === t.name && t.name.startsWith("'")) return go(t.value, min);
        return paren(`let ${t.name} = ${go(t.value, P.Cond)} in ${go(t.body, P.Cond)}`, P.Cond, min);
    }
  };
  return go(term, P.Cond);
};
