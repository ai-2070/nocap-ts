// Tokens of TypeScript source. The lexer accepts all of TypeScript's lexical
// grammar, so that declarations outside the verifiable subset can be skipped
// over; the parser decides what is in the subset.
//
// Everything after a token that is read differently from JavaScript is read
// differently too: a comment can become code, and code a comment. So where the
// end of a token is in doubt the whole file is refused, with a `Reject`.

import { reject } from "./ast.ts";

export type TokKind = "id" | "num" | "bigint" | "str" | "template" | "regex" | "punct" | "eof";

export type Tok = {
  readonly kind: TokKind;
  /** The source text of the token. */
  readonly text: string;
  /** Decoded value for strings, digits for bigints; otherwise the text. */
  readonly value: string;
  readonly start: number;
  readonly end: number;
  /** True when a line break separates this token from the previous one. */
  readonly nl: boolean;
  /** The tokens of the code inside `${ }`, for a template literal that has any. */
  readonly inside?: readonly Tok[];
  /** For a template literal: the source text around the `${ }`, and the tokens in each. */
  readonly template?: { readonly raw: readonly string[]; readonly codes: readonly (readonly Tok[])[] };
};

const PUNCT = [
  "...", "===", "!==", "**=", "<<=", "&&=", "||=", "??=",
  "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--",
  "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "**", "<<",
];

/** Reserved words after which an expression starts, so that `/` starts a regular expression. */
const REGEX_AFTER_WORD = new Set(["return", "typeof", "case", "do", "else", "in", "instanceof", "void", "throw", "new", "delete", "await", "yield", "default", "extends"]);
/** Words whose parenthesis is followed by a statement, not by an operator. */
const STATEMENT_HEAD = new Set(["if", "while", "for", "with"]);

const isIdStart = (c: string): boolean => /^[\p{ID_Start}_$]$/u.test(c);
const isIdPart = (c: string): boolean => /^[\p{ID_Continue}$\u200c\u200d]$/u.test(c);
/** The four characters that end a line, and so a `//` comment, in JavaScript. */
const isLineEnd = (c: string): boolean => c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029";
const isDigit = (c: string): boolean => c >= "0" && c <= "9";

const ESCAPES: Readonly<Record<string, string>> = { n: "\n", t: "\t", r: "\r", b: "\b", f: "\f", v: "\v" };

const DIGITS = "[0-9](?:_?[0-9])*";
const WHOLE = "(?:0|[1-9](?:_?[0-9])*)";
const NUMBER = new RegExp(
  `0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*n?|0[oO][0-7](?:_?[0-7])*n?|0[bB][01](?:_?[01])*n?|${WHOLE}n|(?:${WHOLE}(?:\\.(?:${DIGITS})?)?|\\.${DIGITS})(?:[eE][+-]?${DIGITS})?`,
  "y",
);

type Scanned = { readonly toks: Tok[]; readonly end: number };

/** Reads tokens from `from`: to the end, or, inside `${ }`, to the `}` that closes it. */
const scan = (file: string, text: string, from: number, nested: boolean): Scanned => {
  const toks: Tok[] = [];
  let i = from;
  let nl = false;
  const refuse = (start: number, title: string, label: string, help: readonly string[] = []): never =>
    reject("S0002", { file, start, end: Math.min(text.length, Math.max(i, start + 1)) }, title, label, help);

  /** Whether the tokens so far end in a value, so that an operator comes next. */
  let value = false;
  /** Whether that cannot be told: `}` may end a block or a value, and `>` a type or be a comparison. */
  let doubt = false;
  /** One entry per open bracket: is it the parenthesis of `if (...)` and the like, or of `for (...)`? */
  const open: { readonly statement: boolean; readonly loop: boolean }[] = [];
  const prev = (n = 1): Tok | undefined => toks[toks.length - n];
  /** Is the n-th last token a field name, as in `x.return`? */
  const isField = (n: number): boolean => [".", "?.", "#"].includes(prev(n + 1)?.text ?? "");

  const push = (kind: TokKind, start: number, end: number, val?: string, template?: Tok["template"]): void => {
    const inside = template?.codes.flat() ?? [];
    const t = text.slice(start, end);
    const wasValue = value;
    const wasDoubt = doubt;
    doubt = kind === "punct" && (t === "}" || t === ">" || (["!", "++", "--"].includes(t) && wasDoubt && !nl));
    toks.push({ kind, text: t, value: val ?? t, start, end, nl, ...(inside.length ? { inside } : {}), ...(template ? { template } : {}) });
    if (kind === "id") {
      const inLoop = open[open.length - 1]?.loop === true;
      value = isField(1) || !(REGEX_AFTER_WORD.has(t) || (t === "of" && inLoop && wasValue));
    } else if (kind !== "punct") value = true;
    else if (t === "(" || t === "[" || t === "{") {
      const word = prev(2)?.text === "await" && prev(3)?.text === "for" ? 3 : 2;
      const head = t === "(" && prev(word)?.kind === "id" && STATEMENT_HEAD.has(prev(word)!.text) && !isField(word);
      open.push({ statement: head, loop: head && prev(word)!.text === "for" });
      value = false;
    } else if (t === ")" || t === "]" || t === "}") value = open.pop()?.statement !== true;
    // After a value on the same line these are postfix: `x!`, `x++`.
    else if (t === "!" || t === "++" || t === "--") value = wasValue && !nl;
    else value = false;
    nl = false;
  };

  /** Decodes the escape at `i`, which is at the backslash, and moves past it. */
  const escape = (start: number): string => {
    const e = text[i + 1] ?? "";
    const hex = (digits: string, length: number): string => {
      i += length;
      const code = /^[0-9a-fA-F]+$/.test(digits) ? parseInt(digits, 16) : -1;
      if (code < 0 || code > 0x10ffff) refuse(start, "this escape in a string is not valid", "JavaScript does not accept it");
      return String.fromCodePoint(code);
    };
    if (e === "u" && text[i + 2] === "{") {
      const close = text.indexOf("}", i);
      if (close < 0) refuse(start, "this escape in a string is not closed", "expected `}`");
      return hex(text.slice(i + 3, close), close + 1 - i);
    }
    if (e === "u") return hex(text.slice(i + 2, i + 6).padEnd(4, "?"), 6);
    if (e === "x") return hex(text.slice(i + 2, i + 4).padEnd(2, "?"), 4);
    if (isDigit(e) && (e !== "0" || isDigit(text[i + 2] ?? "")))
      refuse(start, "octal escapes are outside the verifiable subset", "JavaScript modules do not allow them, and runtimes differ on what they mean", ["write `\\x41` or `\\u0041`"]);
    i += e === "\r" && text[i + 2] === "\n" ? 3 : 2;
    // A backslash before the end of a line continues the string on the next one.
    if (isLineEnd(e)) return "";
    return e === "0" ? "\0" : Object.hasOwn(ESCAPES, e) ? ESCAPES[e]! : e;
  };

  while (i < text.length) {
    const c = String.fromCodePoint(text.codePointAt(i)!);
    if (isLineEnd(c)) {
      nl = true;
      i++;
    } else if (/\s/.test(c)) i++;
    else if (c === "/" && text[i + 1] === "/") {
      while (i < text.length && !isLineEnd(text[i]!)) i++;
    } else if (c === "/" && text[i + 1] === "*") {
      const close = text.indexOf("*/", i + 2);
      if (close < 0) refuse(i, "this comment is not closed", "expected `*/`");
      if (/[\n\r\u2028\u2029]/.test(text.slice(i, close))) nl = true;
      i = close + 2;
    } else if (text.startsWith("<!--", i) || (text.startsWith("-->", i) && (nl || toks.length === 0))) {
      refuse(i, "HTML-style comments are outside the verifiable subset", "some runtimes read the rest of this line as a comment", ["use `//`, or put spaces between the operators"]);
    } else if (isIdStart(c)) {
      const start = i;
      for (let d = c; d !== "" && isIdPart(d); d = i < text.length ? String.fromCodePoint(text.codePointAt(i)!) : "") i += d.length;
      if (text[i] === "\\") refuse(start, "escapes in names are outside the verifiable subset", "two spellings of one name", ["write the character itself"]);
      push("id", start, i);
    } else if (c === "\\") {
      refuse(i, "escapes in names are outside the verifiable subset", "two spellings of one name", ["write the character itself"]);
    } else if (isDigit(c) || (c === "." && isDigit(text[i + 1] ?? ""))) {
      const start = i;
      NUMBER.lastIndex = i;
      i += NUMBER.exec(text)?.[0].length ?? 1;
      const after = text[i] ?? "";
      if (isIdPart(after) || after === "\\") {
        while (i < text.length && isIdPart(text[i]!)) i++;
        refuse(start, `the number literal \`${text.slice(start, i)}\` is not valid`, "JavaScript modules do not allow it", ["write it without a leading `0`, and with `_` only between digits"]);
      }
      const raw = text.slice(start, i);
      if (raw.endsWith("n")) push("bigint", start, i, raw.slice(0, -1).replace(/_/g, ""));
      else push("num", start, i);
    } else if (c === '"' || c === "'") {
      const start = i++;
      let out = "";
      for (;;) {
        const d = text[i] ?? "\n";
        if (d === "\n" || d === "\r") refuse(start, "this string is not closed", `expected \`${c}\` on the same line`);
        if (d === c) break;
        if (d === "\\") out += escape(start);
        else {
          out += d;
          i++;
        }
      }
      push("str", start, ++i, out);
    } else if (c === "`") {
      const start = i++;
      const raw: string[] = [];
      const codes: (readonly Tok[])[] = [];
      let from = i;
      while (text[i] !== "`") {
        if (i >= text.length) refuse(start, "this template literal is not closed", "expected a backtick");
        if (text[i] === "\\") i += 2;
        else if (text.startsWith("${", i)) {
          const code = scan(file, text, i + 2, true);
          raw.push(text.slice(from, i));
          codes.push(code.toks);
          i = from = code.end;
        } else i++;
      }
      raw.push(text.slice(from, i));
      push("template", start, ++i, undefined, { raw, codes });
    } else if (c === "/" && doubt) {
      refuse(i, `cannot tell whether this \`/\` divides or starts a regular expression`, `it comes right after \`${prev()!.text}\``, ["put the value before it, or the regular expression, in parentheses"]);
    } else if (c === "/" && !value) {
      const start = i++;
      let inClass = false;
      for (;;) {
        const d = text[i] ?? "\n";
        if (isLineEnd(d)) refuse(start, "this regular expression is not closed", "expected `/` on the same line");
        if (d === "/" && !inClass) break;
        if (d === "[") inClass = true;
        else if (d === "]") inClass = false;
        else if (d === "\\" && !isLineEnd(text[i + 1] ?? "\n")) i++;
        i++;
      }
      i++;
      while (i < text.length && isIdPart(text[i]!)) i++;
      push("regex", start, i);
    } else if (nested && c === "}" && open.length === 0) return { toks, end: i + 1 };
    else {
      const p = PUNCT.find((x) => text.startsWith(x, i)) ?? c;
      push("punct", i, i + p.length);
      i += p.length;
    }
  }
  if (nested) refuse(from - 2, "this `${` is not closed", "expected `}`");
  toks.push({ kind: "eof", text: "", value: "", start: text.length, end: text.length, nl: true });
  return { toks, end: i };
};

/**
 * The text that a part of a template literal stands for. Null when it has an
 * escape that is not read here: JavaScript refuses some, unless the template is tagged.
 */
export const cooked = (raw: string): string | null => {
  let ok = true;
  // Every way to end a line counts as `\n`.
  const out = raw.replace(/\r\n?/g, "\n").replace(/\\(u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|[^])/gu, (_, e: string) => {
    if (e.length > 1) {
      const code = parseInt(e.replace(/[^0-9a-fA-F]/g, ""), 16);
      if (code > 0x10ffff) ok = false;
      return ok ? String.fromCodePoint(code) : "";
    }
    if (isLineEnd(e)) return "";
    if (isDigit(e) || e === "u" || e === "x") ok = false;
    return Object.hasOwn(ESCAPES, e) ? ESCAPES[e]! : e;
  });
  return ok ? out : null;
};

/** Tokens, with those inside template literals put after their template. */
export const flatten = (toks: readonly Tok[]): readonly Tok[] => toks.flatMap((t) => (t.inside ? [t, ...flatten(t.inside)] : [t]));

/** The tokens of a file. Throws a `Reject` when the file cannot be read the way JavaScript reads it. */
export const lex = (file: string, text: string): Tok[] => {
  // A first line that starts with `#!` is for the system's shell.
  const start = /^\ufeff?#!/.test(text) ? text.search(/[\n\r\u2028\u2029]|$/) : 0;
  return scan(file, text, start, false).toks;
};
