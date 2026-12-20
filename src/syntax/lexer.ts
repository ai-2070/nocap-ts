// Tokens of TypeScript source. The lexer accepts all of TypeScript's lexical
// grammar, so that declarations outside the verifiable subset can be skipped
// over; the parser decides what is in the subset.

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
};

const PUNCT = [
  "...", "===", "!==", "**=", "<<=", "&&=", "||=", "??=",
  "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--",
  "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "**", "<<",
];

const REGEX_AFTER_WORD = new Set(["return", "typeof", "case", "do", "else", "in", "of", "void", "throw", "new", "delete", "await", "yield"]);

const isIdStart = (c: string): boolean => /^[\p{ID_Start}_$]$/u.test(c);
const isIdPart = (c: string): boolean => /^[\p{ID_Continue}$\u200c\u200d]$/u.test(c);
/** The four characters that end a line, and so a `//` comment, in JavaScript. */
const isLineEnd = (c: string): boolean => c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029";
const isDigit = (c: string): boolean => c >= "0" && c <= "9";

const ESCAPES: Record<string, string> = { n: "\n", t: "\t", r: "\r", b: "\b", f: "\f", v: "\v", "0": "\0" };

const decode = (raw: string): string => {
  let out = "";
  for (let i = 0; i < raw.length; i++) {
    const c = raw[i]!;
    if (c !== "\\") {
      out += c;
      continue;
    }
    const e = raw[++i] ?? "";
    if (e === "u" && raw[i + 1] === "{") {
      const close = raw.indexOf("}", i);
      out += String.fromCodePoint(parseInt(raw.slice(i + 2, close), 16) || 0);
      i = close;
    } else if (e === "u") {
      out += String.fromCharCode(parseInt(raw.slice(i + 1, i + 5), 16) || 0);
      i += 4;
    } else if (e === "x") {
      out += String.fromCharCode(parseInt(raw.slice(i + 1, i + 3), 16) || 0);
      i += 2;
    } else if (e === "\n") out += "";
    else out += ESCAPES[e] ?? e;
  }
  return out;
};

export const lex = (text: string): Tok[] => {
  const toks: Tok[] = [];
  let i = 0;
  let nl = false;
  const push = (kind: TokKind, start: number, end: number, value?: string): void => {
    const t = text.slice(start, end);
    toks.push({ kind, text: t, value: value ?? t, start, end, nl });
    nl = false;
  };
  const regexAllowed = (): boolean => {
    const prev = toks[toks.length - 1];
    if (!prev) return true;
    if (prev.kind === "punct") return ![")", "]", "}"].includes(prev.text);
    return prev.kind === "id" && REGEX_AFTER_WORD.has(prev.text);
  };

  while (i < text.length) {
    const c = text[i]!;
    if (isLineEnd(c)) {
      nl = true;
      i++;
    } else if (/\s/.test(c)) i++;
    else if (c === "/" && text[i + 1] === "/") {
      while (i < text.length && !isLineEnd(text[i]!)) i++;
    } else if (c === "/" && text[i + 1] === "*") {
      const close = text.indexOf("*/", i + 2);
      const end = close < 0 ? text.length : close + 2;
      if ([...text.slice(i, end)].some(isLineEnd)) nl = true;
      i = end;
    } else if (isIdStart(c)) {
      const start = i;
      while (i < text.length && isIdPart(text[i]!)) i++;
      push("id", start, i);
    } else if (isDigit(c) || (c === "." && isDigit(text[i + 1] ?? ""))) {
      const start = i;
      while (i < text.length && /[0-9A-Za-z_.]/.test(text[i]!)) {
        if ((text[i] === "e" || text[i] === "E") && (text[i + 1] === "+" || text[i + 1] === "-") && !/^0[xXbBoO]/.test(text.slice(start, i))) i++;
        i++;
      }
      const raw = text.slice(start, i);
      if (/^[0-9][0-9_]*n$/.test(raw)) push("bigint", start, i, raw.slice(0, -1).replace(/_/g, ""));
      else push("num", start, i);
    } else if (c === '"' || c === "'") {
      const start = i++;
      while (i < text.length && text[i] !== c && text[i] !== "\n") i += text[i] === "\\" ? 2 : 1;
      i = Math.min(i + 1, text.length);
      push("str", start, i, decode(text.slice(start + 1, i - 1)));
    } else if (c === "`") {
      const start = i++;
      let depth = 0;
      while (i < text.length) {
        const d = text[i]!;
        if (d === "\\") i += 2;
        else if (depth === 0 && d === "`") break;
        else if (d === "$" && text[i + 1] === "{") {
          depth++;
          i += 2;
        } else if (depth > 0 && d === "{") {
          depth++;
          i++;
        } else if (depth > 0 && d === "}") {
          depth--;
          i++;
        } else i++;
      }
      i = Math.min(i + 1, text.length);
      push("template", start, i);
    } else if (c === "/" && regexAllowed()) {
      const start = i++;
      let inClass = false;
      while (i < text.length && text[i] !== "\n") {
        const d = text[i]!;
        if (d === "\\") i += 2;
        else if (d === "[") {
          inClass = true;
          i++;
        } else if (d === "]") {
          inClass = false;
          i++;
        } else if (d === "/" && !inClass) break;
        else i++;
      }
      i = Math.min(i + 1, text.length);
      while (i < text.length && isIdPart(text[i]!)) i++;
      push("regex", start, i);
    } else {
      const p = PUNCT.find((x) => text.startsWith(x, i)) ?? c;
      push("punct", i, i + p.length);
      i += p.length;
    }
  }
  toks.push({ kind: "eof", text: "", value: "", start: text.length, end: text.length, nl: true });
  return toks;
};
