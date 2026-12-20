// What else is wrong with a declaration that was rejected. The front end stops
// at the first construct it does not accept; someone moving code into the
// subset wants to see them all. This looks for the usual ones in the tokens.
//
// It is not trusted and decides nothing: a declaration gets here only after it
// was rejected, and stays rejected whatever is found. It may miss things.

import type { Span } from "../kernel/term.ts";
import { Reject } from "../syntax/ast.ts";
import { EFFECTS } from "../syntax/elaborate.ts";
import { lex, type Tok } from "../syntax/lexer.ts";
import type { Diagnostic } from "./diagnostic.ts";

const PURE = "verified code is made of pure functions";
const NO_STATE = "a value never changes once it has a name";
const METHODS: Readonly<Record<string, string>> = {
  push: "build a new array instead: `[x, ...xs]`",
  pop: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  shift: "take the array apart with `xs.length === 0`, `xs[0]` and `xs.slice(1)`",
  unshift: "build a new array instead: `[x, ...xs]`",
  splice: "build a new array with a recursive function",
  sort: "write the sort as a recursive function, so that laws can talk about it",
  reverse: "call `reverse(xs)` from the prelude",
  map: "call `map(f, xs)` from the prelude",
  filter: "call `filter(f, xs)` from the prelude",
  reduce: "call `foldr(f, init, xs)` from the prelude",
  forEach: "return a new value instead of acting on each element",
  concat: "call `append(xs, ys)` from the prelude, or `concat(a, b)` on strings",
  includes: "write membership as a recursive function over the array",
  find: "write the search as a recursive function that returns a tagged union",
  some: "write it as a recursive function over the array",
  every: "call `all(f, xs)` from the prelude",
  join: "write it as a recursive function with `concat(a, b)`",
  split: "strings cannot be taken apart here",
  trim: "strings cannot be taken apart here",
  toLowerCase: "strings cannot be taken apart here",
  toUpperCase: "strings cannot be taken apart here",
  startsWith: "strings cannot be taken apart here",
  endsWith: "strings cannot be taken apart here",
  toString: "conversions to string are not in the subset yet",
};

type Found = readonly [code: string, title: string, label?: string, help?: string];

const OUTSIDE = "is outside the verifiable subset";
const WORDS: Readonly<Record<string, Found>> = {
  let: ["S0101", `\`let\` ${OUTSIDE}`, "a mutable binding can change after it is named", "use `const`; to accumulate a result, recurse with it as a parameter"],
  var: ["S0101", `\`var\` ${OUTSIDE}`, "a mutable binding can change after it is named", "use `const`; to accumulate a result, recurse with it as a parameter"],
  for: ["S0103", "`for` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  while: ["S0103", "`while` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  do: ["S0103", "`do` loops are outside the verifiable subset", "a loop needs state that changes", "write the loop as a recursive function over a tagged union or an array"],
  throw: ["S0106", `\`throw\` ${OUTSIDE}`, "verified functions return a value for every input", 'return a tagged union such as `{ tag: "err", message }` instead of throwing'],
  try: ["S0106", `\`try\` ${OUTSIDE}`, "verified functions return a value for every input", 'return a tagged union such as `{ tag: "err", message }` instead of throwing'],
  await: ["S0107", `\`await\` ${OUTSIDE}`, PURE, "keep asynchronous code outside the functions that laws mention"],
  yield: ["S0107", `\`yield\` ${OUTSIDE}`, PURE, "keep asynchronous code outside the functions that laws mention"],
  async: ["S0107", "`async` functions are outside the verifiable subset", PURE, "keep asynchronous code outside the functions that laws mention"],
  new: ["S0105", `\`new\` ${OUTSIDE}`, "objects with identity or state cannot be reasoned about as values", "model the data as a tagged union and the methods as functions over it"],
  this: ["S0105", `\`this\` ${OUTSIDE}`, "objects with identity or state cannot be reasoned about as values", "model the data as a tagged union and the methods as functions over it"],
  typeof: ["S0119", `\`typeof\` ${OUTSIDE}`, "types are known statically here", 'test a tagged union with `x.tag === "name"`'],
  void: ["S0119", `\`void\` ${OUTSIDE}`, "types are known statically here"],
  delete: ["S0119", `\`delete\` ${OUTSIDE}`, NO_STATE],
  as: ["S0108", `\`as\` ${OUTSIDE}`, "a cast can claim a type the value does not have", "give the value the right type instead"],
  satisfies: ["S0108", `\`satisfies\` ${OUTSIDE}`, "a cast can claim a type the value does not have", "give the value the right type instead"],
  any: ["S0108", `\`any\` ${OUTSIDE}`, "every value has a precise type here"],
  unknown: ["S0108", `\`unknown\` ${OUTSIDE}`, "every value has a precise type here"],
};

const PUNCTUATION: Readonly<Record<string, Found>> = {
  "?.": ["S0119", "optional chaining is outside the verifiable subset", "it gives `undefined` also for `null`", "write the test out: `x === null ? ... : x.name`"],
  "++": ["S0102", `\`++\` ${OUTSIDE}`, NO_STATE, "write `x + 1n` and bind the result with `const`"],
  "--": ["S0102", `\`--\` ${OUTSIDE}`, NO_STATE, "write `x - 1n` and bind the result with `const`"],
  "==": ["S0114", `\`==\` ${OUTSIDE}`, "loose equality converts its operands", "use `===` on bigint, boolean and string, or `eq(a, b)` for data"],
  "!=": ["S0114", `\`!=\` ${OUTSIDE}`, "loose equality converts its operands", "use `!==` on bigint, boolean and string, or `!eq(a, b)` for data"],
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

  toks.forEach((t, i) => {
    const field = is(i - 1, ".", "?.");
    const key = is(i + 1, ":") && (is(i - 1, "{", ",", ";", "readonly") || (t.nl && is(inside[i]!, "{")));
    if (t.kind === "template") add(i, tok(i - 1)?.kind === "id" && !t.nl && !is(i - 1, "return") ? ["S0113", "tagged templates are outside the verifiable subset"] : ["S0113", "template literals are outside the verifiable subset", "strings are built explicitly here", "join strings with `concat(a, b)` from nocap-ts"]);
    if (t.kind === "regex") add(i, ["S0113", "regular expressions are outside the verifiable subset", "write the check as a recursive function"]);
    if (t.kind === "id" && field && is(i + 1, "(") && Object.hasOwn(METHODS, t.text)) add(i, ["S0110", `the method \`${t.text}\` is outside the verifiable subset`, "methods are not defined in the calculus", METHODS[t.text]]);
    if (t.kind === "id" && !field && !key) {
      if (Object.hasOwn(WORDS, t.text) && !is(i + 1, "=", ",", ")")) add(i, WORDS[t.text]!);
      if ((t.text === "any" || t.text === "unknown") && is(i - 1, ":", "<", "|", "=>", "readonly")) add(i, WORDS[t.text]!);
      if (EFFECTS.has(t.text)) add(i, ["S0111", `\`${t.text}\` has effects, which are outside the verifiable subset`, "verified functions depend only on their arguments", "do input and output outside the functions that laws mention, and pass the data in as arguments"]);
      if (t.text === "Math" && is(i + 1, ".") && is(i + 2, "random")) add(i, ["S0111", "`Math.random` has effects, which are outside the verifiable subset", "verified functions depend only on their arguments", "pass the random value in as an argument"]);
      if (t.text === "class") add(i, ["S0105", "classes are outside the verifiable subset", undefined, "model the data as a tagged union and the methods as functions over it"]);
      if (t.text === "function" && inside[i]! >= 0) add(i, ["S0127", "nested functions written with `function` are outside the verifiable subset", undefined, "use an arrow function: `(x: T): R => ...`"]);
    }
    // Annotations: nothing is inferred.
    if (t.kind === "id" && !field && ((is(i + 1, ",", ")") && is(i - 1, "(", ",") && inside[i]! >= 0 && holdsParams(inside[i]!)) || (is(i + 1, "=>") && !is(i - 1, ":", ".", "|", ">"))))
      add(i, ["S0115", `the parameter \`${t.text}\` needs a type annotation`, "nothing is inferred in the verifiable subset", `write \`${t.text}: T\``]);
    if (is(i, "(") && inside[i] === -1 && holdsParams(i) && is(close.get(i)! + 1, "=>", "{")) {
      const name = toks.slice(0, i).find((x, j) => x.kind === "id" && is(j - 1, "const", "let", "var", "function"));
      if (name) add(toks.indexOf(name), ["S0115", `\`${name.text}\` needs a return type annotation`, "nothing is inferred in the verifiable subset", "write `(...): R => ...`"]);
    }
    if (t.kind !== "punct") return;
    const params = inside[i]! >= 0 && holdsParams(inside[i]!);
    if (Object.hasOwn(PUNCTUATION, t.text)) add(i, PUNCTUATION[t.text]!);
    else if (ASSIGNS.has(t.text)) add(i, ["S0102", "assignment is outside the verifiable subset", NO_STATE, "bind a new name with `const`, or return a new value"]);
    else if (t.text === "?" && is(i + 1, ":", ",", ")", "=") && params) add(i, ["S0128", "optional parameters are outside the verifiable subset", "every parameter is always passed"]);
    else if (t.text === "..." && params) add(i, ["S0128", "rest parameters are outside the verifiable subset", "every parameter is named and typed"]);
    else if (t.text === "..." && is(inside[i]!, "{")) add(i, ["S0118", "object spread is outside the verifiable subset", "write every field out", 'list the fields explicitly: `{ tag: "name", field: value }`']);
    else if (t.text === "!" && !t.nl && i > 0 && (tok(i - 1)!.kind === "id" || is(i - 1, ")", "]")) && !is(i - 1, "return", "case", "else", "typeof", "in", "of", "do"))
      add(i, ["S0108", "the non-null assertion `!` is outside the verifiable subset", "an assertion can claim something that is not true", 'take arrays apart with `xs.length === 0` and tagged unions with `x.tag === "name"`']);
    else if (t.text === "=") {
      if (params) add(i, ["S0128", "default values are outside the verifiable subset", "every parameter is always passed"]);
      else if (inside[i]! >= 0) {
        // Back to where the statement starts: one that declares something is no assignment.
        let j = i;
        while (j - 1 > inside[i]! && !(inside[j - 1] === inside[i] && is(j - 1, ";", "}")) && !(tok(j)!.nl && inside[j] === inside[i])) j--;
        if (!is(j, "const", "let", "var", "type")) add(i, ["S0102", "assignment is outside the verifiable subset", NO_STATE, "bind a new name with `const`, or return a new value"]);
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
