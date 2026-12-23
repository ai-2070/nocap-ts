// Parser for the verifiable subset. A file is split into top-level
// declarations first; each is parsed on its own, so a declaration outside the
// subset is recorded with its reason and does not disturb the others.

import type { Diagnostic } from "../diag/diagnostic.ts";
import type { Span } from "../kernel/term.ts";
import { EFFECTS, MAX_NESTING, Reject, type About, reject, tooDeep, type Decl, type Expr, type FieldExpr, type Module, type ParamExpr, type PatternField, type Stmt, type TypeExpr } from "./ast.ts";
import { isApiFile } from "./api.ts";
import { cooked, flatten, lex, type Tok } from "./lexer.ts";

const CONTINUES = new Set(["in", "instanceof", "as", "satisfies", "extends", "implements", "of", "is"]);

const BINARY: Record<string, number> = {
  "??": 1, "||": 2, "&&": 3, "|": 4, "^": 5, "&": 6,
  "===": 7, "!==": 7, "==": 7, "!=": 7,
  "<": 8, ">": 8, "<=": 8, ">=": 8, instanceof: 8, in: 8, as: 8, satisfies: 8,
  "<<": 9, "+": 10, "-": 10, "*": 11, "/": 11, "%": 11, "**": 12,
};

/** The errors of the language, which `throw new X(...)` may make. */
const ERRORS = new Set(["Error", "TypeError", "RangeError", "SyntaxError", "URIError", "ReferenceError", "EvalError"]);
const ASSIGN = new Set(["=", "+=", "-=", "*=", "/=", "%=", "**=", "<<=", "&=", "|=", "^=", "&&=", "||=", "??="]);

/** Names that mean a built-in type. */
const TYPE_WORDS = new Set(["any", "unknown", "never", "number", "bigint", "boolean", "string", "symbol", "void", "object", "undefined", "null"]);

const PURE = "verified code is made of pure functions";

/** Words that only a new declaration starts with, when they begin a line. The second set can also follow an operator. */
const STARTS = new Set(["export", "import", "const", "var", "enum"]);
const STARTS_AFTER_TYPE = new Set(["let", "function", "class", "type", "interface", "namespace", "module", "declare", "abstract", "async"]);

/** Splits a token stream into top-level declarations. */
const splitChunks = (toks: readonly Tok[]): Tok[][] => {
  const chunks: Tok[][] = [];
  let cur: Tok[] = [];
  let depth = 0;
  for (const t of toks) {
    if (t.kind === "eof") break;
    const prev = cur[cur.length - 1];
    const startsStatement = (t.kind === "id" && !CONTINUES.has(t.text)) || t.kind === "num" || t.kind === "bigint" || t.kind === "str" || t.kind === "template";
    const endsStatement = prev !== undefined && (prev.kind !== "punct" || prev.text === ")" || prev.text === "]" || prev.text === "}");
    // The `>` before a line break ends a type more often than it compares: `type A = Array<bigint>`.
    const afterType = prev !== undefined && prev.kind === "punct" && prev.text === ">" && (STARTS_AFTER_TYPE.has(t.text) || ["type", "declare"].includes(cur.find((x) => x.text !== "export")?.text ?? ""));
    if (cur.length > 0 && depth === 0 && t.nl && startsStatement && (endsStatement || afterType || (t.kind === "id" && STARTS.has(t.text)))) {
      chunks.push(cur);
      cur = [];
    }
    cur.push(t);
    if (t.kind !== "punct") continue;
    if (t.text === "(" || t.text === "[" || t.text === "{") depth++;
    else if (t.text === ")" || t.text === "]" || t.text === "}") depth = Math.max(0, depth - 1);
    else if (t.text === ";" && depth === 0) {
      chunks.push(cur);
      cur = [];
    }
  }
  if (cur.length) chunks.push(cur);
  return chunks;
};

const parser = (file: string, toks: readonly Tok[]) => {
  let i = 0;
  const span = (start: number, end: number): Span => ({ file, start, end });
  const at = (t: Tok): Span => span(t.start, t.end);
  const peek = (o = 0): Tok => toks[Math.min(i + o, toks.length - 1)]!;
  const is = (text: string, o = 0): boolean => {
    const t = peek(o);
    return (t.kind === "punct" || t.kind === "id") && t.text === text;
  };
  const eat = (text: string): boolean => {
    if (!is(text)) return false;
    i++;
    return true;
  };
  const unexpected = (what: string): never => {
    const t = peek();
    return reject("S0001", at(t), t.kind === "eof" ? `${what}, found the end of the declaration` : `${what}, found \`${t.text}\``, "this syntax is outside the verifiable subset");
  };
  const expect = (text: string): Tok => {
    if (!is(text)) unexpected(`expected \`${text}\``);
    return toks[i++]!;
  };
  const prevEnd = (): number => toks[i - 1]?.end ?? peek().start;
  const ident = (): Tok => {
    const t = peek();
    if (t.kind !== "id") unexpected("expected a name");
    i++;
    return t;
  };
  /** Index of the bracket that closes the one at the cursor. */
  const matching = (): number => closers.get(i) ?? toks.length - 1;
  const closers = new Map<number, number>();
  const opened: number[] = [];
  toks.forEach((t, j) => {
    if (isPunct(t, "(", "[", "{")) opened.push(j);
    else if (isPunct(t, ")", "]", "}") && opened.length) closers.set(opened.pop()!, j);
  });

  let nesting = 0;
  /** Reads something that can hold itself. */
  const level = <T>(read: () => T): T => {
    if (++nesting > MAX_NESTING) throw new Reject(tooDeep(span(toks[0]!.start, toks[toks.length - 1]!.end)));
    const out = read();
    nesting--;
    return out;
  };

  // ---- types --------------------------------------------------------------

  const unsupportedType = (t: Tok, what: string): never =>
    reject("S0125", at(t), `${what} are outside the verifiable subset`, "supported: bigint, number, boolean, string, unions of string literals, `T | null`, arrays, object types and unions of them, and function types");

  const parseType = (): TypeExpr => level(readType);
  const readType = (): TypeExpr => {
    const start = peek().start;
    eat("|");
    const members = [parseBoth()];
    while (eat("|")) members.push(parseBoth());
    return members.length === 1 ? members[0]! : { k: "union", members, at: span(start, prevEnd()) };
  };
  const parseBoth = (): TypeExpr => {
    const start = peek().start;
    eat("&");
    const members = [parseTypePostfix()];
    while (eat("&")) members.push(parseTypePostfix());
    return members.length === 1 ? members[0]! : { k: "both", members, at: span(start, prevEnd()) };
  };
  /** What a function returns: a type, or `x is T`, which is a boolean at run time. */
  const parseReturnType = (): TypeExpr => {
    const t = peek();
    if (t.kind !== "id" || !is("is", 1) || peek(1).nl) return parseType();
    i += 2;
    parseType();
    return { k: "name", name: "boolean", args: [], at: span(t.start, prevEnd()) };
  };
  /** The `<T, U extends V>` of a definition. What a parameter extends is not used: less is then known about it. */
  const parseTypeParams = (): string[] => {
    const out: string[] = [];
    if (!eat("<")) return out;
    while (!is(">")) {
      out.push(ident().text);
      if (eat("extends")) parseType();
      if (is("=")) reject("S0125", at(peek()), "defaults of type parameters are outside the verifiable subset");
      if (!eat(",")) break;
    }
    expect(">");
    return out;
  };
  /** The fields of an object type or an interface. */
  const parseFields = (): FieldExpr[] => {
    const fields: FieldExpr[] = [];
    expect("{");
    while (!is("}")) {
      const readonly = is("readonly") && !is(":", 1) && !is("?", 1);
      if (readonly) i++;
      const name = peek();
      if (name.kind !== "id" && name.kind !== "str") unexpected("expected a field name");
      i++;
      const optional = eat("?");
      if (is("(") || is("<")) unsupportedType(peek(), "method signatures");
      expect(":");
      fields.push({ name: name.value, type: parseType(), readonly, optional, at: at(name) });
      if (!eat(";") && !eat(",") && !is("}") && !peek().nl) unexpected("expected `;`");
    }
    expect("}");
    return fields;
  };

  const parseTypePostfix = (): TypeExpr => {
    const start = peek().start;
    if (is("readonly")) {
      i++;
      const t = level(parseTypePostfix);
      return t.k === "array" || t.k === "tuple" ? { ...t, readonly: true } : t;
    }
    let t = parseTypePrimary();
    while (is("[") && !peek().nl) {
      i++;
      if (eat("]")) {
        t = { k: "array", elem: t, readonly: false, at: span(start, prevEnd()) };
        continue;
      }
      const index = peek();
      const at0 = index.kind === "num" && /^\d+$/.test(index.text) && t.k === "name" && t.name === "Parameters";
      if (index.kind !== "str" && index.text !== "number" && !at0) unsupportedType(index, "indexed access types other than `T[number]` and `T[\"field\"]`");
      i++;
      expect("]");
      t = { k: "indexed", of: t, index: index.kind === "str" ? index.value : at0 ? index.text : null, at: span(start, prevEnd()) };
    }
    return t;
  };

  const parseTypePrimary = (): TypeExpr => {
    const t = peek();
    const start = t.start;
    if (t.kind === "str") {
      i++;
      return { k: "strlit", value: t.value, at: at(t) };
    }
    if (is("(")) {
      if (toks[matching() + 1]?.text === "=>") {
        i++;
        const params: TypeExpr[] = [];
        while (!is(")")) {
          if (peek().kind === "id" && (is(":", 1) || is("?", 1))) {
            i++;
            if (is("?")) unsupportedType(peek(), "optional parameters");
            expect(":");
          }
          params.push(parseType());
          if (!eat(",")) break;
        }
        expect(")");
        expect("=>");
        const result = parseReturnType();
        return { k: "fn", params, result, at: span(start, prevEnd()) };
      }
      i++;
      const inner = parseType();
      expect(")");
      return inner;
    }
    if (is("{")) return { k: "object", fields: parseFields(), at: span(start, prevEnd()) };
    if (is("[")) {
      i++;
      const elems: TypeExpr[] = [];
      while (!is("]")) {
        if (is("...")) unsupportedType(peek(), "rest elements in tuple types");
        // A name for an element, `[key: K, value: V]`, says nothing to the verifier.
        if (peek().kind === "id" && (is(":", 1) || is("?", 1))) {
          i++;
          if (is("?")) unsupportedType(peek(), "optional elements in tuple types");
          expect(":");
        }
        elems.push(parseType());
        if (is("?")) unsupportedType(peek(), "optional elements in tuple types");
        if (!eat(",")) break;
      }
      expect("]");
      if (elems.length === 0) unsupportedType(t, "empty tuple types");
      return { k: "tuple", elems, readonly: false, at: span(start, prevEnd()) };
    }
    if (t.kind === "id") {
      if (t.text === "typeof") {
        i++;
        const name = ident();
        if (is(".") || is("<")) unsupportedType(peek(), "`typeof` types of anything but a name");
        return { k: "typeof", name: name.text, at: span(start, prevEnd()) };
      }
      if (t.text === "keyof") {
        i++;
        return { k: "keyof", of: level(parseTypePostfix), at: span(start, prevEnd()) };
      }
      if (["infer", "unique", "new", "abstract", "asserts"].includes(t.text)) unsupportedType(t, `\`${t.text}\` types`);
      i++;
      if (t.text === "true" || t.text === "false") return { k: "boollit", value: t.text === "true", at: at(t) };
      if (is(".")) {
        const what = peek(1).text;
        if (!["infer", "input", "output"].includes(what) || !is("<", 2) || !is("typeof", 3) || peek(4).kind !== "id" || !is(">", 5)) unsupportedType(peek(), "qualified type names");
        const name = peek(4).text;
        i += 6;
        return { k: "schema", lib: t.text, name, input: what === "input", at: span(start, prevEnd()) };
      }
      const args: TypeExpr[] = [];
      if (eat("<")) {
        do args.push(parseType());
        while (eat(","));
        expect(">");
      }
      return { k: "name", name: t.text, args, at: span(start, prevEnd()) };
    }
    return unexpected("expected a type");
  };

  // ---- expressions --------------------------------------------------------

  const parseExpr = (): Expr => level(readExpr);
  const readExpr = (): Expr => {
    const start = peek().start;
    const c = parseBinary(0);
    if (peek().kind === "punct" && ASSIGN.has(peek().text))
      reject("S0102", at(peek()), "assignment is outside the verifiable subset", "a value never changes once it has a name", [
        "bind a new name with `const`, or return a new value",
      ]);
    if (!eat("?")) return c;
    const t = parseExpr();
    expect(":");
    const e = parseExpr();
    return { k: "cond", c, t, e, at: span(start, prevEnd()) };
  };

  /** Is the `<` at the cursor closed by a `>` that a call follows? TypeScript then reads type arguments, not two comparisons. */
  const typeArgumentsFollow = (): boolean => {
    let angles = 0;
    let depth = 0;
    for (let j = i; j < toks.length; j++) {
      const t = toks[j]!;
      if (t.kind !== "punct") continue;
      if (t.text === "(" || t.text === "[" || t.text === "{") depth++;
      else if (t.text === ")" || t.text === "]" || t.text === "}") {
        if (--depth < 0) return false;
      } else if (depth > 0) continue;
      else if (t.text === "<") angles++;
      else if (t.text === ">") {
        if (--angles === 0) return toks[j + 1]?.text === "(" || toks[j + 1]?.kind === "template";
      } else if (t.text === "-" ? toks[j - 1]!.text !== "<" && toks[j - 1]!.text !== "," : ![",", "|", "&", "=>", "."].includes(t.text)) return false;
    }
    return false;
  };

  /** Expressions written in parentheses, where that makes a difference. */
  const inParens = new WeakSet<Expr>();

  const parseBinary = (min: number): Expr => {
    const start = peek().start;
    let left = parseUnary();
    for (;;) {
      const t = peek();
      if (t.kind !== "punct" && t.kind !== "id") break;
      const prec = Object.hasOwn(BINARY, t.text) ? BINARY[t.text]! : undefined;
      if (prec === undefined || prec < min) break;
      if (t.text === "<" && typeArgumentsFollow())
        reject("S0125", at(t), "type arguments on a call are outside the verifiable subset", "JavaScript reads `f(a < b, c > (d))` as a call of `a<b, c>` too", ["leave the type arguments out", "to compare, put each comparison in parentheses"]);
      i++;
      if (t.text === "as" || t.text === "satisfies") {
        const how = t.text === "satisfies" ? "satisfies" : eat("const") ? "const" : "type";
        // Whether the value has the type is for the elaborator to see.
        const type = how === "const" ? undefined : parseType();
        left = { k: "as", how, e: left, ...(type ? { type } : {}), at: span(start, prevEnd()) };
        continue;
      }
      const right = parseBinary(prec + 1);
      if (t.text === "??" && [left, right].some((x) => x.k === "binary" && (x.op === "&&" || x.op === "||") && !inParens.has(x)))
        reject("S0001", at(t), "`??` cannot be mixed with `&&` or `||` without parentheses", "JavaScript does not allow it");
      left = { k: "binary", op: t.text, l: left, r: right, at: span(start, prevEnd()), opAt: at(t) };
    }
    return left;
  };

  const parseUnary = (): Expr => {
    const t = peek();
    if (t.kind === "punct" && (t.text === "!" || t.text === "-")) {
      i++;
      const arg = level(parseUnary);
      return { k: "unary", op: t.text, arg, at: span(t.start, prevEnd()) };
    }
    if (t.kind === "punct" && (t.text === "++" || t.text === "--"))
      reject("S0102", at(t), `\`${t.text}\` is outside the verifiable subset`, "a value never changes once it has a name", ["write `x + 1n` and bind the result with `const`"]);
    if (t.kind === "punct" && (t.text === "+" || t.text === "~")) reject("S0126", at(t), `the unary operator \`${t.text}\` is outside the verifiable subset`);
    if (t.kind === "id" && (t.text === "await" || t.text === "yield"))
      reject("S0107", at(t), `\`${t.text}\` is outside the verifiable subset`, PURE, ["keep asynchronous code outside the functions that laws mention"]);
    if (t.kind === "id" && t.text === "typeof") {
      i++;
      const arg = level(parseUnary);
      return { k: "unary", op: "typeof", arg, at: span(t.start, prevEnd()) };
    }
    if (t.kind === "id" && (t.text === "void" || t.text === "delete"))
      reject("S0119", at(t), `\`${t.text}\` is outside the verifiable subset`, "types are known statically here", ["test a tagged union with `x.tag === \"name\"`"]);
    return parsePostfix();
  };

  const METHOD_HELP: Record<string, string> = {
    push: "build a new array instead: `[x, ...xs]`",
    pop: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
    shift: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
    unshift: "build a new array instead: `[x, ...xs]`",
    sort: "write the sort as a recursive function, so that laws can talk about it",
    reverse: "write `reverse` as a recursive function over the array",
    splice: "build a new array with a recursive function",
    map: "call a recursive function such as `map(f, xs)` from the prelude",
    filter: "call a recursive function such as `filter(f, xs)` from the prelude",
    reduce: "call a recursive function such as `foldr(f, init, xs)` from the prelude",
    concat: "call `append(xs, ys)` from the prelude",
    includes: "write membership as a recursive function over the array",
  };

  const parsePostfix = (): Expr => {
    const start = peek().start;
    let e = parsePrimary();
    let chained = false;
    for (;;) {
      if (eat(".")) {
        const name = ident();
        e = { k: "member", obj: e, name: name.text, at: span(start, prevEnd()) };
      } else if (is("?.")) {
        if (peek(1).kind !== "id") reject("S0119", at(peek()), "`?.` before a call or an index is outside the verifiable subset", "it is read before the name of a field", ["write the test out: `x === null ? ... : ...`"]);
        i++;
        chained = true;
        e = { k: "member", obj: e, name: ident().text, optional: true, at: span(start, prevEnd()) };
      } else if (is("[") && !peek().nl) {
        i++;
        const index = parseExpr();
        expect("]");
        e = { k: "index", obj: e, index, at: span(start, prevEnd()) };
      } else if (is("(") && !peek().nl) {
        i++;
        const args: Expr[] = [];
        while (!is(")")) {
          if (is("...")) reject("S0118", at(peek()), "spread arguments are outside the verifiable subset", "pass each argument explicitly");
          args.push(parseExpr());
          if (!eat(",")) break;
        }
        expect(")");
        e = { k: "call", fn: e, args, at: span(start, prevEnd()) };
      } else if (is("!") && !peek().nl) {
        if (chained) reject("S0108", at(peek()), "the non-null assertion `!` after `?.` is outside the verifiable subset", "an assertion can claim something that is not true");
        i++;
        e = { k: "nonnull", e, at: span(start, prevEnd()) };
      } else if (is("++") || is("--"))
        reject("S0102", at(peek()), `\`${peek().text}\` is outside the verifiable subset`, "a value never changes once it has a name", ["write `x + 1n` and bind the result with `const`"]);
      else if (peek().kind === "template" && !peek().nl) reject("S0113", at(peek()), "tagged templates are outside the verifiable subset");
      else break;
    }
    // Where the object before a `?.` is missing, all that follows it in the same chain is skipped.
    return chained ? { k: "chain", e, at: e.at } : e;
  };

  const readTemplate = (t: Tok): Expr => {
    i++;
    const texts = t.template!.raw.map((raw) => cooked(raw) ?? reject("S0113", at(t), "an escape in this template literal is outside the verifiable subset"));
    const values = t.template!.codes.map((code) => {
      const end = code[code.length - 1]?.end ?? t.end;
      const inner = parser(file, [...code, { kind: "eof", text: "", value: "", start: end, end, nl: true }]);
      const value = level(inner.parseExpr);
      if (!inner.done()) inner.unexpected("expected `}`");
      return value;
    });
    return { k: "template", texts, values, at: at(t) };
  };

  const parsePrimary = (): Expr => {
    const t = peek();
    switch (t.kind) {
      case "bigint":
        i++;
        return { k: "bigint", v: BigInt(t.value), at: at(t) };
      case "num":
        i++;
        return { k: "num", text: t.text, at: at(t) };
      case "str":
        i++;
        return { k: "str", v: t.value, at: at(t) };
      case "template":
        return readTemplate(t);
      case "regex":
        i++;
        return { k: "regex", text: t.text, at: at(t) };
      case "id": {
        if (t.text === "true" || t.text === "false") {
          i++;
          return { k: "bool", v: t.text === "true", at: at(t) };
        }
        if (is("=>", 1)) return parseArrow(false)!;
        if (t.text === "function") reject("S0127", at(t), "`function` expressions are outside the verifiable subset", "one way to write a function keeps things uniform", ["use an arrow function: `(x: T): R => ...`"]);
        if (t.text === "new" && peek(1).kind === "id" && (peek(1).text === "Set" || peek(1).text === "Map" || peek(1).text === "URL")) {
          const name = peek(1).text as "Set" | "Map" | "URL";
          i += 2;
          const targs: TypeExpr[] = [];
          if (eat("<")) {
            do targs.push(parseType());
            while (eat(","));
            expect(">");
          }
          expect("(");
          const args: Expr[] = [];
          while (!is(")")) {
            if (is("...")) reject("S0118", at(peek()), "spread arguments are outside the verifiable subset", "pass each argument explicitly");
            args.push(parseExpr());
            if (!eat(",")) break;
          }
          expect(")");
          return { k: "new", name, targs, args, at: span(t.start, prevEnd()) };
        }
        if (t.text === "new" || t.text === "this" || t.text === "class" || t.text === "super")
          reject("S0105", at(t), `\`${t.text}\` is outside the verifiable subset`, "objects with identity or state cannot be reasoned about as values", [
            "model the data as a tagged union and the methods as functions over it",
          ]);
        if (t.text === "async") reject("S0107", at(t), "`async` functions are outside the verifiable subset", PURE);
        i++;
        return { k: "id", name: t.text, at: at(t) };
      }
      case "punct": {
        if (t.text === "(") {
          const after = toks[matching() + 1];
          if (after?.kind === "punct" && after.text === "=>") return parseArrow(false)!;
          if (after?.kind === "punct" && after.text === ":") {
            const arrow = parseArrow(true);
            if (arrow) return arrow;
          }
          i++;
          const e = parseExpr();
          expect(")");
          inParens.add(e);
          return e;
        }
        if (t.text === "<") return parseArrow(false)!;
        if (t.text === "[") {
          i++;
          const items: { spread: boolean; e: Expr }[] = [];
          while (!is("]")) {
            if (is(",")) reject("S0118", at(peek()), "array holes are outside the verifiable subset");
            const spread = eat("...");
            items.push({ spread, e: parseExpr() });
            if (!eat(",")) break;
          }
          expect("]");
          return { k: "array", items, at: span(t.start, prevEnd()) };
        }
        if (t.text === "{") {
          i++;
          const props: { name: string; value: Expr; spread?: boolean; at: Span }[] = [];
          while (!is("}")) {
            if (is("...")) {
              const dots = toks[i++]!;
              props.push({ name: "", value: parseExpr(), spread: true, at: span(dots.start, prevEnd()) });
              if (!eat(",")) break;
              continue;
            }
            if (is("[")) reject("S0118", at(peek()), "computed property names are outside the verifiable subset");
            const name = peek();
            if (name.kind !== "id" && name.kind !== "str") unexpected("expected a field name");
            i++;
            if (is("(")) reject("S0118", at(name), "methods are outside the verifiable subset", "data here holds values only", ["write a function that takes the value as a parameter"]);
            const value: Expr = eat(":") ? parseExpr() : { k: "id", name: name.value, at: at(name) };
            props.push({ name: name.value, value, at: at(name) });
            if (!eat(",")) break;
          }
          expect("}");
          return { k: "object", props, at: span(t.start, prevEnd()) };
        }
        return unexpected("expected an expression");
      }
      default:
        return unexpected("expected an expression");
    }
  };

  const parseParam = (): ParamExpr => {
    const start = peek();
    if (is("...")) reject("S0128", at(start), "rest parameters are outside the verifiable subset", "every parameter is named and typed");
    if (is("this")) reject("S0105", at(start), "a `this` parameter is outside the verifiable subset", "it is not a parameter at run time");
    const pattern = is("{") || is("[") ? parsePattern() : undefined;
    const name = pattern ? "" : ident().text;
    const optional = is("?") && (is(":", 1) || is(",", 1) || is(")", 1)) && eat("?");
    const type = eat(":") ? parseType() : undefined;
    const init = eat("=") ? parseExpr() : undefined;
    return { name, ...(pattern ? { pattern } : {}), ...(type ? { type } : {}), ...(optional ? { optional } : {}), ...(init ? { init } : {}), at: span(start.start, prevEnd()) };
  };

  /** `{ a, b: c, d = value }` */
  const parsePattern = (): PatternField[] => {
    if (is("[")) return parseElements();
    const pattern: PatternField[] = [];
    expect("{");
    while (!is("}")) {
      if (is("...") || is("[")) reject("S0121", at(peek()), "this kind of destructuring is outside the verifiable subset", "name each field that is needed");
      const field = ident();
      if (is(":") && (is("{", 1) || is("[", 1))) reject("S0121", at(peek(1)), "destructuring inside destructuring is outside the verifiable subset", "take one value apart at a time");
      const bound = eat(":") ? ident() : field;
      const init = eat("=") ? parseExpr() : undefined;
      pattern.push({ field: field.text, name: bound.text, ...(init ? { init } : {}), at: at(bound) });
      if (!eat(",")) break;
    }
    expect("}");
    return pattern;
  };

  /** `[a, , b = value, ...rest]` */
  const parseElements = (): PatternField[] => {
    const pattern: PatternField[] = [];
    expect("[");
    for (let position = 0; !is("]"); position++) {
      if (eat(",")) continue;
      const rest = eat("...");
      if (is("{") || is("[")) reject("S0121", at(peek()), "destructuring inside destructuring is outside the verifiable subset", "take one value apart at a time");
      const bound = ident();
      const init = !rest && eat("=") ? parseExpr() : undefined;
      pattern.push({ field: String(position), name: bound.text, position, ...(rest ? { rest } : {}), ...(init ? { init } : {}), at: at(bound) });
      if (rest && !is("]")) reject("S0121", at(peek()), "a rest element comes last");
      if (!eat(",")) break;
    }
    expect("]");
    return pattern;
  };

  /** Parses an arrow function. When `speculative`, returns null if the header does not parse. */
  const parseArrow = (speculative: boolean): Expr | null => {
    const saved = i;
    const savedNesting = nesting;
    const start = peek().start;
    const header = parseHeader(speculative, saved, savedNesting);
    if (!header) return null;
    const body = is("{") ? parseBlock() : parseExpr();
    return { k: "arrow", ...header, body, at: span(start, prevEnd()) };
  };

  /** What comes before the body of an arrow function, with the `=>`. */
  const parseHeader = (speculative: boolean, saved = i, savedNesting = nesting): { tparams: readonly string[]; params: ParamExpr[]; ret?: TypeExpr } | null => {
    let tparams: string[] = [];
    const params: ParamExpr[] = [];
    let ret: TypeExpr | undefined;
    try {
      tparams = parseTypeParams();
      if (peek().kind === "id") {
        const n = ident();
        params.push({ name: n.text, at: at(n) });
      } else {
        expect("(");
        while (!is(")")) {
          params.push(parseParam());
          if (!eat(",")) break;
        }
        expect(")");
      }
      if (eat(":")) ret = parseReturnType();
      expect("=>");
    } catch (e) {
      if (!speculative || !(e instanceof Reject) || e.diag.code === "S0128") throw e;
      i = saved;
      nesting = savedNesting;
      return null;
    }
    return { tparams, params, ...(ret ? { ret } : {}) };
  };

  /** The `(params): Ret` part of a `function` declaration. */
  const parseArrowHeader = (): { params: ParamExpr[]; ret?: TypeExpr } => {
    const params: ParamExpr[] = [];
    expect("(");
    while (!is(")")) {
      params.push(parseParam());
      if (!eat(",")) break;
    }
    expect(")");
    const ret = eat(":") ? parseReturnType() : undefined;
    return { params, ...(ret ? { ret } : {}) };
  };

  // ---- statements ---------------------------------------------------------

  const parseBlock = (): Stmt[] => {
    expect("{");
    const out: Stmt[] = [];
    while (!is("}")) {
      if (eat(";")) continue;
      out.push(parseStmt());
    }
    expect("}");
    return out;
  };

  const parseBody = (): Stmt[] => (is("{") ? parseBlock() : [parseStmt()]);

  const parseStmt = (): Stmt => level(readStmt);
  const readStmt = (): Stmt => {
    const t = peek();
    const start = t.start;
    if (t.kind === "id") {
      switch (t.text) {
        case "const": {
          i++;
          if (is("{") || is("[")) {
            const pattern = parsePattern();
            const type = eat(":") ? parseType() : undefined;
            expect("=");
            const init = parseExpr();
            if (is(",")) reject("S0121", at(peek()), "declare one name per `const`");
            eat(";");
            return { k: "open", pattern, ...(type ? { type } : {}), init, at: span(start, prevEnd()) };
          }
          const name = ident();
          const type = eat(":") ? parseType() : undefined;
          expect("=");
          const init = parseExpr();
          if (is(",")) reject("S0121", at(peek()), "declare one name per `const`");
          eat(";");
          return { k: "const", name: name.text, ...(type ? { type } : {}), init, at: span(start, prevEnd()) };
        }
        case "let": {
          i++;
          if (is("{") || is("[")) return reject("S0101", at(t), "`let` with a pattern is outside the verifiable subset", "each name that changes is declared on its own", ["write `let x: T = ...;`, or `const` for the names that do not change"]);
          const name = ident();
          const type = eat(":") ? parseType() : undefined;
          const init = eat("=") ? parseExpr() : undefined;
          if (is(",")) reject("S0121", at(peek()), "declare one name per `let`");
          eat(";");
          return { k: "let", name: name.text, ...(type ? { type } : {}), ...(init ? { init } : {}), at: span(start, prevEnd()) };
        }
        case "var":
          return reject("S0101", at(t), "`var` is outside the verifiable subset", "it reaches out of the block it is declared in", ["use `const`, or `let` for a name that is given new values"]);
        case "return": {
          i++;
          if (is(";") || is("}")) reject("S0122", at(t), "`return` needs a value", "every function returns a value");
          if (peek().nl) reject("S0122", at(t), "`return` needs its value on the same line", "JavaScript ends the statement here and returns `undefined`", ["start the value on this line, or open a parenthesis on it"]);
          const value = parseExpr();
          eat(";");
          return { k: "return", value, at: span(start, prevEnd()) };
        }
        case "if": {
          i++;
          expect("(");
          const cond = parseExpr();
          expect(")");
          const then = parseBody();
          const otherwise = eat("else") ? parseBody() : undefined;
          return { k: "if", cond, then, ...(otherwise ? { else: otherwise } : {}), at: span(start, prevEnd()) };
        }
        case "switch": {
          i++;
          expect("(");
          const subject = parseExpr();
          expect(")");
          expect("{");
          const cases: { tests: Expr[]; body: Stmt[]; at: Span }[] = [];
          let fallback: { body: Stmt[]; last: boolean } | undefined;
          // All cases share one scope, except for what is inside a block of their own.
          const names = new Set<string>();
          const ended = (): boolean => is("case") || is("default") || is("}");
          const body = (): Stmt[] => {
            const out: Stmt[] = [];
            while (!ended()) {
              if (eat(";")) continue;
              if (is("break")) reject("S0123", at(peek()), "`break` is outside the verifiable subset", "every case returns a value", ["end the case with `return`"]);
              if (is("{")) {
                out.push(...parseBlock());
                while (eat(";")) continue;
                if (!ended()) reject("S0001", at(peek()), "a block must be the last thing in its case", "a block here would only scope names");
                break;
              }
              const s = parseStmt();
              for (const name of s.k === "const" ? [s.name] : s.k === "open" ? s.pattern.map((p) => p.name) : []) {
                if (names.has(name)) reject("S0133", s.at, `\`${name}\` is already in scope`, "the cases of a `switch` share one scope", ["choose another name, or put each case in a block"]);
                names.add(name);
              }
              out.push(s);
            }
            return out;
          };
          while (!is("}")) {
            // `case "a": case "b": default:` are labels of one body.
            const c = peek();
            const tests: Expr[] = [];
            let isDefault = false;
            do {
              if (is("default")) {
                if (fallback || isDefault) reject("S0123", at(peek()), "a `switch` has one `default`");
                i++;
                isDefault = true;
              } else {
                expect("case");
                tests.push(parseExpr());
              }
              expect(":");
            } while (is("case") || is("default"));
            const stmts = body();
            if (tests.length) cases.push({ tests, body: stmts, at: at(c) });
            if (isDefault) fallback = { body: stmts, last: is("}") };
          }
          expect("}");
          return { k: "switch", subject, cases, ...(fallback ? { fallback } : {}), at: span(start, prevEnd()) };
        }
        case "for": {
          // `for (const x of xs)`: as a recursive function over `xs`. Other loops need state that changes.
          if (is("(", 1) && is("const", 2) && (peek(3).kind === "id" || is("[", 3) || is("{", 3))) {
            i += 3;
            const pattern = is("[") || is("{") ? parsePattern() : undefined;
            const name = pattern ? "" : ident().text;
            if (!is("of")) return reject("S0103", at(t), "only `for (const x of xs)` loops are in the verifiable subset", "`for ... in` goes through the names of fields", ["go through `Object.keys(...)`, or an array"]);
            i++;
            const of = parseExpr();
            expect(")");
            const body = parseBody();
            return { k: "for", name, ...(pattern ? { pattern } : {}), of, body, at: span(start, prevEnd()) };
          }
          // `for (let i = 0; i < xs.length; i++)`: over `xs` too, with the place in it.
          if (is("(", 1) && is("let", 2) && peek(3).kind === "id" && is("=", 4)) {
            const other = (): never => reject("S0103", at(t), "this `for` loop is outside the verifiable subset", "of loops that count, only one shape is read: it goes through an array once, and so ends", ["write `for (let i = 0; i < xs.length; i++)`, or `for (const x of xs)`"]);
            i += 3;
            const name = ident().text;
            i++;
            if (peek().kind !== "num" || peek().text !== "0" || !is(";", 1)) return other();
            i += 2;
            const test = parseExpr();
            if (test.k !== "binary" || test.op !== "<" || test.l.k !== "id" || test.l.name !== name || test.r.k !== "member" || test.r.name !== "length" || test.r.optional || !eat(";")) return other();
            const own = (n: number): boolean => peek(n).kind === "id" && peek(n).text === name;
            if (is("++") && own(1) && is(")", 2)) i += 2;
            else if (own(0) && is("++", 1) && is(")", 2)) i += 2;
            else if (own(0) && is("+=", 1) && peek(2).kind === "num" && peek(2).text === "1" && is(")", 3)) i += 3;
            else return other();
            expect(")");
            const body = parseBody();
            return { k: "for", name, counts: true, of: test.r.obj, body, at: span(start, prevEnd()) };
          }
          return reject("S0103", at(t), "`for` loops are outside the verifiable subset", "a loop needs state that changes", ["write `for (const x of xs)`, or a recursive function over an array"]);
        }
        case "break":
        case "continue":
          if (is(";", 1) || is("}", 1) || peek(1).nl) {
            i++;
            eat(";");
            return { k: t.text, at: at(t) };
          }
          return reject("S0103", at(t), `\`${t.text}\` with a label is outside the verifiable subset`);
        case "while":
        case "do":
          return reject("S0103", at(t), `\`${t.text}\` loops are outside the verifiable subset`, "a loop needs state that changes", [
            "write the loop as a recursive function over a tagged union or an array",
          ]);
        case "try": {
          i++;
          const body = parseBlock();
          if (is("finally")) return reject("S0106", at(peek()), "`finally` is outside the verifiable subset", "it runs on every way out of the block, which is not read", ["put what it does after the `try`, or in both blocks"]);
          if (!eat("catch")) return reject("S0106", at(peek()), "`try` without `catch` is outside the verifiable subset", "`finally` runs on every way out of the block, which is not read", ["catch what is thrown: `try { ... } catch { ... }`"]);
          // What was thrown may be named, and is not looked at.
          let caught: Tok | undefined;
          if (eat("(")) {
            caught = peek();
            ident();
            if (eat(":")) parseType();
            expect(")");
          }
          const from = i;
          const handler = parseBlock();
          const named = caught && toks.slice(from, i).some((x, j) => x.kind === "id" && x.text === caught.text && !isPunct(toks[from + j - 1], ".", "?."));
          if (is("finally")) return reject("S0106", at(peek()), "`finally` is outside the verifiable subset", "it runs on every way out of the block, which is not read", ["put what it does after the `try`, or in both blocks"]);
          if (named && caught) return reject("S0106", at(caught), "what a `catch` caught is not read", "a proof does not know what was thrown, or what JavaScript throws", ["leave it out: `catch { ... }`"]);
          return { k: "try", body, handler, at: span(start, prevEnd()) };
        }
        case "throw": {
          i++;
          if (peek().nl) reject("S0106", at(t), "`throw` needs its value on the same line", "JavaScript would end the statement here");
          // `new Error(...)`, and its kin of the language: what they are made of is all there is to them.
          if (is("new") && peek(1).kind === "id" && ERRORS.has(peek(1).text) && !is(".", 2)) {
            i += 2;
            const parts: Expr[] = [];
            if (eat("(")) {
              while (!is(")")) {
                parts.push(parseExpr());
                if (!eat(",")) break;
              }
              expect(")");
            }
            eat(";");
            return { k: "throw", parts, at: span(start, prevEnd()) };
          }
          const value = parseExpr();
          eat(";");
          return { k: "throw", parts: [value], at: span(start, prevEnd()) };
        }
        case "function":
        case "class":
          return reject("S0127", at(t), `nested \`${t.text}\` declarations are outside the verifiable subset`, undefined, ["declare a `const` arrow function instead"]);
        default:
          break;
      }
    }
    if (is("{")) reject("S0001", at(t), "nested blocks are outside the verifiable subset", "a block here would only scope names");
    // `x = value;` and `x += value;`: whether `x` is a `let` is for the elaborator to see.
    if (t.kind === "id" && peek(1).kind === "punct" && ASSIGN.has(peek(1).text)) {
      const op = peek(1);
      i += 2;
      const r = parseExpr();
      eat(";");
      // `x += y` is `x = x + y`: reading `x` has no effect, so neither does reading it once more.
      const value: Expr = op.text === "=" ? r : { k: "binary", op: op.text.slice(0, -1), l: { k: "id", name: t.text, at: at(t) }, r, at: span(start, prevEnd()), opAt: at(op) };
      return { k: "assign", target: t.text, value, at: span(start, prevEnd()) };
    }
    const e = parseExpr();
    // Filling in a set, a map or an array of the function. Whether it is one is for the elaborator to see.
    if (e.k === "call" && e.fn.k === "member" && e.fn.obj.k === "id" && !e.fn.optional && ["add", "set", "push", "delete", "clear"].includes(e.fn.name)) {
      eat(";");
      return { k: "change", target: e.fn.obj.name, method: e.fn.name, args: e.args, at: e.at };
    }
    if (e.k === "call" && e.fn.k === "member") {
      const method = e.fn.name;
      return reject("S0104", e.at, `calling \`${method}\` as a statement is outside the verifiable subset`, "a statement that returns nothing can only act by changing something", [
        (Object.hasOwn(METHOD_HELP, method) ? METHOD_HELP[method] : undefined) ?? "return a new value instead of changing an existing one",
      ]);
    }
    return reject("S0124", e.at, "this statement has no effect in pure code", "only `const`, `if`, `switch` and `return` are statements here");
  };

  return { parseType, parseTypeParams, parseFields, parseExpr, parseHeader, parseArrowHeader, parseBlock, peek, is, eat, expect, ident, at, span, prevEnd, unexpected, done: () => peek().kind === "eof", METHOD_HELP };
};

const KEYWORD_REASON: Record<string, [string, string, string]> = {
  let: ["S0101", "top-level `let` is outside the verifiable subset", "use `const`"],
  var: ["S0101", "top-level `var` is outside the verifiable subset", "use `const`"],
  class: ["S0105", "classes are outside the verifiable subset", "model the data as a tagged union and the methods as functions over it"],
  enum: ["S0125", "enums are outside the verifiable subset", "use a tagged union: `type T = { tag: \"a\" } | { tag: \"b\" }`"],
  namespace: ["S0125", "namespaces are outside the verifiable subset", "use modules"],
  declare: ["S0111", "ambient declarations are outside the verifiable subset", "a declared value has no body to verify"],
  async: ["S0107", "`async` functions are outside the verifiable subset", "keep asynchronous code outside the functions that laws mention"],
  abstract: ["S0105", "classes are outside the verifiable subset", "model the data as a tagged union and the methods as functions over it"],
};

const isPunct = (t: Tok | undefined, ...texts: readonly string[]): boolean => t?.kind === "punct" && texts.includes(t.text);

/**
 * Every name that a declaration which was not understood may declare, so that
 * none of them is taken for a global or for something unknown. It may list too
 * many. A `var` reaches out of the block it is in.
 */
const bindsOf = (chunk: readonly Tok[]): readonly string[] => {
  const out = new Set<string>();
  let depth = 0;
  for (let j = 0; j < chunk.length; j++) {
    const t = chunk[j]!;
    if (isPunct(t, "(", "[", "{")) depth++;
    else if (isPunct(t, ")", "]", "}")) depth--;
    if (t.kind !== "id" || isPunct(chunk[j - 1], ".", "?.")) continue;
    if (t.text === "import" && j <= 1) for (const other of chunk.slice(j + 1)) if (other.kind === "id") out.add(other.text);
    if (depth === 0 && ["function", "class", "enum", "namespace", "module", "interface"].includes(t.text)) {
      const name = chunk.slice(j + 1).find((x) => !isPunct(x, "*"));
      if (name?.kind === "id") out.add(name.text);
    }
    if (t.text !== "var" && !(depth === 0 && (t.text === "let" || t.text === "const"))) continue;
    // Declarators, separated by the commas outside every bracket. All names in a pattern count.
    let inner = 0;
    let target = true;
    for (const x of chunk.slice(j + 1)) {
      if (x.kind === "id" && target) {
        out.add(x.text);
        if (inner === 0) target = false;
      }
      if (isPunct(x, "(", "[", "{")) inner++;
      else if (isPunct(x, ")", "]", "}")) {
        if (--inner < 0) break;
        if (inner === 0) target = false;
      } else if (inner === 0 && isPunct(x, ",")) target = true;
      else if (inner === 0 && isPunct(x, ";")) break;
    }
  }
  return [...out];
};

/** Names declared elsewhere that the code of a chunk assigns to. `Math` is an object, so any use but `Math.name` counts. */
const changesOf = (code: readonly Tok[]): readonly string[] => {
  const chunk = flatten(code);
  const out = new Set<string>();
  const assigned = (from: number, to: number): boolean =>
    (chunk[to + 1]?.kind === "punct" && ASSIGN.has(chunk[to + 1]!.text)) || isPunct(chunk[to + 1], "++", "--") || isPunct(chunk[from - 1], "++", "--") || chunk[from - 1]?.text === "delete";
  chunk.forEach((t, j) => {
    const before = chunk[j - 1];
    if (t.kind !== "id" || isPunct(before, ".", "?.", "#")) return;
    if (t.text === "Math") {
      if (!isPunct(chunk[j + 1], ".", "?.") || chunk[j + 2]?.kind !== "id" || assigned(j, j + 2)) out.add("Math");
    } else if (assigned(j, j) && !(before?.kind === "id" && ["const", "let", "var", "type"].includes(before.text))) out.add(t.text);
  });
  return [...out];
};

/** Names followed by `as`, unless that renames something imported or exported. */
const castsOf = (code: readonly Tok[]): readonly string[] => {
  if (code[0]?.text === "import" || (code[0]?.text === "export" && isPunct(code[1], "{", "*"))) return [];
  const chunk = flatten(code);
  // `x as const` changes nothing, and through `x as readonly string[]` nothing can be changed, unless another cast follows.
  const harmless = (j: number): boolean => chunk[j]?.text === "const" || (chunk[j]?.text === "readonly" && ["string", "number", "bigint", "boolean"].includes(chunk[j + 1]?.text ?? "") && isPunct(chunk[j + 2], "[") && isPunct(chunk[j + 3], "]") && !isPunct(chunk[j + 4], "["));
  if (chunk.every((t, j) => t.kind !== "id" || t.text !== "as" || harmless(j + 1))) return [];
  return [...new Set(chunk.filter((t, j) => t.kind === "id" && !isPunct(chunk[j - 1], ".", "?.", "#") && chunk[j + 1]?.kind === "id" && chunk[j + 1]!.text === "as").map((t) => t.text))];
};

/** What `const name = callee(...)` calls. */
const calleeOf = (chunk: readonly Tok[]): string | undefined => {
  const eq = chunk.findIndex((t) => t.kind === "punct" && t.text === "=");
  return eq >= 0 && chunk[eq + 1]?.kind === "id" && chunk[eq + 2]?.text === "(" ? chunk[eq + 1]!.text : undefined;
};

const callsOf = (chunk: readonly Tok[]): ReadonlySet<string> => {
  const out = new Set<string>();
  chunk.forEach((t, j) => {
    if (t.kind !== "id" || !isPunct(chunk[j + 1], "(", "<")) return;
    if (!isPunct(chunk[j - 1], ".", "?.")) out.add(t.text);
    else if (chunk[j - 2]?.kind === "id") out.add(`${chunk[j - 2]!.text}.${t.text}`);
  });
  return out;
};

/** Words that a function with an answer for every argument, and nothing else, does not have. */
const HAZARDS = new Set([...EFFECTS, "throw", "await", "async", "yield", "this", "super", "eval", "Function", "Intl", "Temporal"]);
const HAZARD_METHODS = new Set(["toLocaleString", "toLocaleDateString", "toLocaleTimeString", "toLocaleLowerCase", "toLocaleUpperCase", "localeCompare", "now", "random"]);

const aboutOf = (file: string, code: readonly Tok[]): About => {
  const chunk = flatten(code).filter((t) => t.kind !== "eof");
  const found = chunk.find((t, j) => t.kind === "id" && (isPunct(chunk[j - 1], ".", "?.") ? HAZARD_METHODS.has(t.text) : HAZARDS.has(t.text) && !isPunct(chunk[j + 1], ":")));
  return { text: code.map((t) => t.text).join(" "), ...(found ? { hazard: { what: found.text, at: { file, start: found.start, end: found.end } } } : {}) };
};

/** The parameters and the result of a function whose body could not be read. */
const headerOf = (file: string, chunk: readonly Tok[], eof: Tok, at: Span): (Expr & { k: "arrow" }) | undefined => {
  const p = parser(file, [...chunk, eof]);
  try {
    p.eat("export");
    let header: { tparams: readonly string[]; params: ParamExpr[]; ret?: TypeExpr } | null = null;
    if (p.eat("function")) {
      p.ident();
      const tparams = p.parseTypeParams();
      header = { tparams, ...p.parseArrowHeader() };
    } else if (p.eat("const")) {
      p.ident();
      if (p.eat("=")) header = p.parseHeader(false);
    }
    return header ? { k: "arrow", ...header, body: [], at } : undefined;
  } catch (e) {
    if (!(e instanceof Reject || e instanceof RangeError)) throw e;
    return undefined;
  }
};

const parseDecl = (file: string, chunk: readonly Tok[]): Decl => {
  const first = chunk[0]!;
  const last = chunk[chunk.length - 1]!;
  const whole: Span = { file, start: first.start, end: last.end };
  const eof: Tok = { kind: "eof", text: "", value: "", start: last.end, end: last.end, nl: true };
  const p = parser(file, [...chunk, eof]);
  let name: string | undefined;
  const about = aboutOf(file, chunk);
  const bad = (diag: Diagnostic, callee?: string): Decl => {
    const header = name ? headerOf(file, chunk, eof, whole) : undefined;
    return { k: "bad", ...(name ? { name } : {}), ...(callee ? { callee } : {}), binds: bindsOf(chunk), changes: changesOf(chunk), casts: castsOf(chunk), diag, ...(header ? { header } : {}), about, at: whole };
  };
  try {
    const exported = p.eat("export");
    const kw = p.peek();
    if (kw.kind !== "id") return p.unexpected("expected a declaration");

    if (kw.text === "import") {
      p.eat("import");
      // `import type from "x"` imports a value that is called `type`.
      const typeOnly = !p.is("from", 1) && !p.is(",", 1) && p.eat("type");
      const names: { name: string; as: string; typeOnly: boolean }[] = [];
      let star: string | undefined;
      if (p.peek().kind === "str") return { k: "import", from: p.peek().value, names, at: whole };
      if (p.peek().kind === "id" && !p.is("from")) {
        names.push({ name: "default", as: p.ident().text, typeOnly });
        p.eat(",");
      }
      if (p.eat("*")) {
        p.expect("as");
        star = p.ident().text;
      } else if (p.eat("{")) {
        while (!p.is("}")) {
          const type = p.peek(1).kind === "id" && !p.is("as", 1) && p.eat("type");
          const n = p.ident().text;
          names.push({ name: n, as: p.eat("as") ? p.ident().text : n, typeOnly: typeOnly || type });
          if (!p.eat(",")) break;
        }
        p.expect("}");
      }
      p.expect("from");
      const from = p.peek();
      if (from.kind !== "str") return p.unexpected("expected a module path");
      return { k: "import", from: from.value, names, ...(star ? { star } : {}), at: whole };
    }

    if (kw.text === "type") {
      p.eat("type");
      const n = p.ident();
      name = n.text;
      if (TYPE_WORDS.has(name)) reject("S0125", p.at(n), `\`${name}\` cannot be declared: it is a built-in type`);
      const tparams = p.parseTypeParams();
      p.expect("=");
      const type = p.parseType();
      p.eat(";");
      if (!p.done()) p.unexpected("expected the end of the type");
      return { k: "type", name, tparams, type, exported, at: whole };
    }

    if (kw.text === "interface") {
      p.eat("interface");
      const n = p.ident();
      name = n.text;
      if (TYPE_WORDS.has(name)) reject("S0125", p.at(n), `\`${name}\` cannot be declared: it is a built-in type`);
      const tparams = p.parseTypeParams();
      const parents: TypeExpr[] = [];
      if (p.eat("extends"))
        do parents.push(p.parseType());
        while (p.eat(","));
      const start = p.peek().start;
      const fields = p.parseFields();
      p.eat(";");
      if (!p.done()) p.unexpected("expected the end of the interface");
      return { k: "type", name, tparams, type: { k: "object", fields, ...(parents.length ? { parents } : {}), at: p.span(start, p.prevEnd()) }, exported, at: whole };
    }

    if (kw.text === "const") {
      p.eat("const");
      if (p.is("{") || p.is("[")) reject("S0121", p.at(p.peek()), "destructuring is outside the verifiable subset", "name one value at a time");
      const n = p.ident();
      name = n.text;
      const type = p.eat(":") ? p.parseType() : undefined;
      p.expect("=");
      const init = p.parseExpr();
      if (p.is(",")) reject("S0121", p.at(p.peek()), "declare one name per `const`");
      p.eat(";");
      if (!p.done()) p.unexpected("expected the end of the declaration");
      return { k: "const", name, ...(type ? { type } : {}), init, exported, hoisted: false, about, at: whole, nameAt: p.at(n) };
    }

    if (kw.text === "function") {
      p.eat("function");
      if (p.is("*")) reject("S0107", p.at(p.peek()), "generators are outside the verifiable subset", PURE);
      const n = p.ident();
      name = n.text;
      // `function f<T>(a: A): R { ... }` reads as `const f = <T>(a: A): R => { ... }`.
      const tparams = p.parseTypeParams();
      const header = p.parseArrowHeader();
      const body = p.parseBlock();
      if (!p.done()) p.unexpected("expected the end of the function");
      const init: Expr = { k: "arrow", tparams, params: header.params, ...(header.ret ? { ret: header.ret } : {}), body, at: whole };
      return { k: "const", name, init, exported, hoisted: true, about, at: whole, nameAt: p.at(n) };
    }

    const reason = Object.hasOwn(KEYWORD_REASON, kw.text) ? KEYWORD_REASON[kw.text] : undefined;
    const next = chunk.find((t, j) => j > chunk.indexOf(kw) && t.kind === "id" && !["function", "class", "const", "let", "var"].includes(t.text));
    if (reason) {
      name = next?.text;
      return bad({ code: reason[0], title: reason[1], at: p.at(kw), notes: [], help: [reason[2]] });
    }
    return bad({ code: "S0129", title: "top-level statements are outside the verifiable subset", at: p.at(kw), label: "a verified module only declares types and constants", notes: [], help: [] });
  } catch (e) {
    if (e instanceof RangeError) return bad(tooDeep(whole), calleeOf(chunk));
    if (!(e instanceof Reject)) throw e;
    // `const name = callee(...`: remember the callee, so a law or proof that fails to parse is reported as one.
    return bad(e.diag, calleeOf(chunk));
  }
};

/** JavaScript refuses a module that declares a name twice. Which of the two is meant is not for the verifier to say. */
const withoutDuplicates = (decls: readonly Decl[]): readonly Decl[] => {
  const count = new Map<string, number>();
  const add = (key: string): unknown => count.set(key, (count.get(key) ?? 0) + 1);
  for (const d of decls) {
    if (d.k === "const" || d.k === "type") add(`${d.k} ${d.name}`);
    if (d.k === "import") for (const n of [...d.names, ...(d.star ? [{ as: d.star, typeOnly: false }] : [])]) if (!n.typeOnly) add(`const ${n.as}`);
  }
  return decls.map((d): Decl => {
    if ((d.k !== "const" && d.k !== "type") || count.get(`${d.k} ${d.name}`)! < 2) return d;
    const callee = d.k === "const" && d.init.k === "call" && d.init.fn.k === "id" ? d.init.fn.name : undefined;
    const at = d.k === "const" ? d.nameAt : d.at;
    return { k: "bad", name: d.name, ...(callee ? { callee } : {}), binds: [d.name], changes: [], casts: [], diag: { code: "S0134", title: `\`${d.name}\` is declared twice in this module`, at, notes: [], help: ["rename or remove one of them"] }, about: d.k === "const" ? d.about : { text: "" }, at: d.at };
  });
};

export const parseModule = (file: string, text: string): Module => {
  let toks: readonly Tok[];
  try {
    toks = lex(file, text);
  } catch (e) {
    if (!(e instanceof Reject)) throw e;
    return { file, decls: [], calls: [], api: false, unreadable: e.diag };
  }
  const chunks = splitChunks(toks);
  return { file, api: isApiFile(file, text), decls: withoutDuplicates(chunks.map((chunk) => parseDecl(file, chunk))), calls: chunks.map(callsOf) };
};

/** The module specifiers a file imports, for the loader. */
export const importsOf = (file: string, text: string): readonly string[] =>
  parseModule(file, text).decls.flatMap((d) => (d.k === "import" ? [d.from] : []));

/** Parses one expression, for tests and tools. */
export const parseExpression = (file: string, text: string): Expr => parser(file, lex(file, text)).parseExpr();
