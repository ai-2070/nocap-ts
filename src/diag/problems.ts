// What else is wrong with a declaration that was rejected. The front end stops
// at the first construct it does not accept; someone moving code into the
// subset wants to see them all. This looks for the usual ones in the tokens.
//
// It is not trusted and decides nothing: a declaration gets here only after it
// was rejected, and stays rejected whatever is found. It may miss things.

import type { Span } from "../kernel/term.ts";
import { EFFECTS, Reject } from "../syntax/ast.ts";
import { lex, type Tok } from "../syntax/lexer.ts";
import type { Diagnostic } from "./diagnostic.ts";

const PURE = "verified code is made of pure functions";
const NO_STATE = "a value never changes once it has a name";
const METHODS: Readonly<Record<string, string>> = {
  pop: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  shift: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  unshift: "build a new array instead: `[x, ...xs]`",
  splice: "build a new array with a recursive function",
  sort: "write the sort as a recursive function, so that laws can talk about it",
  reverse: "call `reverse(xs)` from the prelude",
  forEach: "return a new value instead of acting on each element",
  exec: "say what the text has to look like with `/.../.test(text)`",
  match: "say what the text has to look like with `/.../.test(text)`",
  localeCompare: "it depends on the language of the machine: compare with `<`",
};

type Found = readonly [code: string, title: string, label?: string, help?: string];

const OUTSIDE = "is outside the verifiable subset";
const WORDS: Readonly<Record<string, Found>> = {
  var: ["S0101", `\`var\` ${OUTSIDE}`, "it reaches out of the block it is declared in", "use `const`, or `let` for a name that is given new values"],
  for: ["S0103", "`for` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  while: ["S0103", "`while` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  do: ["S0103", "`do` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  finally: ["S0106", `\`finally\` ${OUTSIDE}`, "it runs on every way out of the block, which is not read", "put what it does after the `try`, or in both blocks"],
  await: ["S0107", `\`await\` ${OUTSIDE}`, PURE, "keep asynchronous code outside the functions that laws mention"],
  yield: ["S0107", `\`yield\` ${OUTSIDE}`, PURE, "keep asynchronous code outside the functions that laws mention"],
  async: ["S0107", "`async` functions are outside the verifiable subset", PURE, "keep asynchronous code outside the functions that laws mention"],
  new: ["S0105", `\`new\` ${OUTSIDE}`, "objects with identity or state cannot be reasoned about as values", "model the data as a tagged union and the methods as functions over it"],
  this: ["S0105", `\`this\` ${OUTSIDE}`, "objects with identity or state cannot be reasoned about as values", "model the data as a tagged union and the methods as functions over it"],
  typeof: ["S0119", `\`typeof\` ${OUTSIDE}`, "types are known statically here", 'test a tagged union with `x.tag === "name"`'],
  void: ["S0119", `\`void\` ${OUTSIDE}`, "types are known statically here"],
  delete: ["S0119", `\`delete\` ${OUTSIDE}`, NO_STATE],
  any: ["S0108", `\`any\` ${OUTSIDE}`, "every value has a precise type here"],
  unknown: ["S0108", `\`unknown\` ${OUTSIDE}`, "every value has a precise type here"],
};

const PUNCTUATION: Readonly<Record<string, Found>> = {
  "++": ["S0102", `\`++\` ${OUTSIDE}`, NO_STATE, "write `x + 1n` and bind the result with `const`"],
  "--": ["S0102", `\`--\` ${OUTSIDE}`, NO_STATE, "write `x - 1n` and bind the result with `const`"],
  "**": ["S0112", "the operator `**` is outside the verifiable subset", undefined, "write the power as a recursive function"],
};
const ASSIGNS = new Set(["+=", "-=", "*=", "/=", "%=", "**=", "<<=", "&=", "|=", "^=", "&&=", "||=", "??="]);

/** Every problem recognized in the declaration at `at`, in the order of the source, each kind once. */
export const problemsIn = (text: string, at: Span): readonly Diagnostic[] => {
  let toks: readonly Tok[];
  try {
    toks = lex(at.file, text.slice(at.start, at.end));
  } catch (e) {
    if (!(e instanceof Reject || e instanceof RangeError)) throw e;
    return [];
  }
  const out = new Map<string, Diagnostic>();
  const tok = (i: number): Tok | undefined => toks[i];
  const is = (i: number, ...texts: readonly string[]): boolean => tok(i) !== undefined && tok(i)!.kind !== "str" && texts.includes(tok(i)!.text);
  const add = (i: number, [code, title, label, help]: Found): void => {
    const t = toks[i]!;
    if (!out.has(title)) out.set(title, { code, title, at: { file: at.file, start: at.start + t.start, end: at.start + t.end }, ...(label ? { label } : {}), notes: [], help: help ? [help] : [] });
  };

  /** Is this `for` one that counts through an array, `for (let i = 0; i < xs.length; i++)`? Then where its `++` is, or -1. */
  const countsAt = (i: number): number => {
    if (!(is(i, "for") && is(i + 1, "(") && is(i + 2, "let") && is(i + 4, "=") && is(i + 5, "0") && is(i + 6, ";") && is(i + 8, "<"))) return -1;
    let j = i + 9;
    while (tok(j)?.kind === "id" || is(j, ".")) j++;
    return is(j - 1, "length") && is(j, ";") && is(j + 3, ")") ? (is(j + 1, "++") ? j + 1 : is(j + 2, "++") ? j + 2 : -1) : -1;
  };
  const counting = new Set(toks.map((_, i) => countsAt(i)));

  // Brackets: where each one closes, and which parentheses hold the parameters of a function.
  const close = new Map<number, number>();
  const inside: number[] = [];
  const open: number[] = [];
  toks.forEach((t, i) => {
    inside[i] = open[open.length - 1] ?? -1;
    if (t.kind !== "punct") return;
    if (["(", "[", "{"].includes(t.text)) open.push(i);
    else if ([")", "]", "}"].includes(t.text) && open.length) close.set(open.pop()!, i);
  });
  const holdsParams = (i: number): boolean => {
    if (!is(i, "(")) return false;
    const end = close.get(i) ?? -1;
    return is(end + 1, "=>") || is(i - 1, "function") || is(i - 2, "function") || (is(end + 1, ":") && toks.slice(end + 2).some((t) => t.text === "=>") && !is(i - 1, "if", "while", "for", "switch"));
  };

  /** Does a comparison follow the name, or the field of one, that starts at `i`? */
  const comparedAt = (i: number): boolean => {
    let j = i + 1;
    while (is(j, ".", "?.")) j += 2;
    return is(j, "===", "!==");
  };

  // A `let` can be given new values, and nothing else can.
  const lets = new Set(toks.flatMap((t, i) => (t.kind === "id" && t.text === "let" && tok(i + 1)?.kind === "id" ? [tok(i + 1)!.text] : [])));
  const assigned = (i: number): void => {
    const target = tok(i - 1);
    const whole = target?.kind === "id" && !is(i - 2, ".", "?.", "]");
    if (whole && lets.has(target.text)) return;
    if (whole) add(i - 1, ["S0102", `\`${target.text}\` cannot be given a new value`, "only a `let` of this function can", `declare it with \`let\``]);
    else add(i, ["S0102", "assignment is outside the verifiable subset", NO_STATE, "bind a new name with `const`, or return a new value"]);
  };

  toks.forEach((t, i) => {
    const field = is(i - 1, ".", "?.");
    const key = is(i + 1, ":") && (is(i - 1, "{", ",", ";", "readonly") || (t.nl && is(inside[i]!, "{")));
    if (t.kind === "template" && tok(i - 1)?.kind === "id" && !t.nl && !is(i - 1, "return", "case", "typeof", "in", "of")) add(i, ["S0113", "tagged templates are outside the verifiable subset"]);
    if (t.kind === "regex" && !(is(i + 1, ".") && is(i + 2, "test")) && !(is(i - 1, "(") && is(i - 2, "replace", "replaceAll", "split", "search"))) add(i, ["S0113", "a regular expression as a value is outside the verifiable subset", "read are `/a/.test(text)`, and one given to `replace`, `split` or `search`"]);
    if (t.kind === "id" && field && is(i + 1, "(") && Object.hasOwn(METHODS, t.text)) add(i, ["S0110", `the method \`${t.text}\` is outside the verifiable subset`, "methods are not defined in the calculus", METHODS[t.text]]);
    if (t.kind === "id" && !field && !key) {
      // `as const` and `as readonly T[]` are read.
      if (Object.hasOwn(WORDS, t.text) && !is(i + 1, "=", ",", ")") && !(t.text === "new" && (is(i + 1, "Set", "Map", "URL") || (is(i - 1, "throw") && is(i + 1, "Error", "TypeError", "RangeError", "SyntaxError", "URIError", "ReferenceError", "EvalError")))) && !(t.text === "for" && is(i + 1, "(") && (is(i + 2, "const") || countsAt(i) !== -1)) && !(t.text === "typeof" && ((is(i - 1, "(", "keyof", ":", "=") && is(i + 2, ")", "[", ";")) || comparedAt(i + 1)))) add(i, WORDS[t.text]!);
      if (["==", "!="].some((op) => is(i + 1, op)) && !is(i + 2, "null", "undefined")) add(i + 1, ["S0114", `\`${tok(i + 1)!.text}\` ${OUTSIDE}`, "loose equality converts its operands", `use \`${tok(i + 1)!.text}=\` on bigint, boolean and string, or \`eq(a, b)\` for data`]);
      if ((t.text === "any" || t.text === "unknown") && is(i - 1, ":", "<", "|", "=>", "readonly")) add(i, WORDS[t.text]!);
      if (EFFECTS.has(t.text)) add(i, ["S0111", `\`${t.text}\` has effects, which are outside the verifiable subset`, "verified functions depend only on their arguments", "do input and output outside the functions that laws mention, and pass the data in as arguments"]);
      if (t.text === "Math" && is(i + 1, ".") && is(i + 2, "random")) add(i, ["S0111", "`Math.random` has effects, which are outside the verifiable subset", "verified functions depend only on their arguments", "pass the random value in as an argument"]);
      if (t.text === "let" && is(i + 1, "{", "[")) add(i, ["S0101", "`let` with a pattern is outside the verifiable subset", "each name that changes is declared on its own", "write `let x: T = ...;`, or `const` for the names that do not change"]);
      if (t.text === "class") add(i, ["S0105", "classes are outside the verifiable subset", undefined, "model the data as a tagged union and the methods as functions over it"]);
      if (t.text === "function" && inside[i]! >= 0) add(i, ["S0127", "nested functions written with `function` are outside the verifiable subset", undefined, "use an arrow function: `(x: T): R => ...`"]);
    }
    // The parameters of the declaration itself. Those of a function inside it can often be told.
    if (t.kind === "id" && !field && is(i + 1, ",", ")") && is(i - 1, "(", ",") && inside[i]! >= 0 && inside[inside[i]!] === -1 && holdsParams(inside[i]!))
      add(i, ["S0115", `the parameter \`${t.text}\` needs a type annotation`, "its type cannot be told from here", `write \`${t.text}: T\``]);
    if (t.kind !== "punct") return;
    const params = inside[i]! >= 0 && holdsParams(inside[i]!);
    if (Object.hasOwn(PUNCTUATION, t.text) && !counting.has(i)) add(i, PUNCTUATION[t.text]!);
    else if (ASSIGNS.has(t.text)) assigned(i);
    else if (t.text === "..." && params) add(i, ["S0128", "rest parameters are outside the verifiable subset", "every parameter is named and typed"]);
    else if (t.text === "=") {
      // `const [a = 1] = ...` and `{ a = 1 }` in a pattern: a default, not an assignment.
      const bracket = inside[i]!;
      const inPattern = bracket >= 0 && (is(bracket, "[") || (is(bracket, "{") && is(bracket - 1, "const", "let", "(", ","))) && tok(i - 1)?.kind === "id" && is(i - 2, "[", ",", "{");
      if (!params && !inPattern && inside[i]! >= 0) {
        // Back to where the statement starts: one that declares something is no assignment.
        let j = i;
        while (j - 1 > inside[i]! && !(inside[j - 1] === inside[i] && is(j - 1, ";", "}")) && !(tok(j)!.nl && inside[j] === inside[i])) j--;
        if (!is(j, "const", "let", "var", "type")) assigned(i);
      }
    }
  });
  return [...out.values()];
};

/** The reason a declaration was rejected, and then every other problem found in it. */
export const allProblems = (reason: Diagnostic, text: string | undefined, at: Span | undefined): readonly Diagnostic[] => {
  const found = text === undefined || at === undefined ? [] : problemsIn(text, at);
  return [reason, ...found.filter((d) => d.title !== reason.title && !(d.code === reason.code && d.at?.start === reason.at?.start))];
};
