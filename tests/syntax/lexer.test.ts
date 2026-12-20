// The lexer has to end every token where JavaScript does. One that ends
// elsewhere turns code into a comment, or a comment into code.
import { expect, test } from "bun:test";
import { Reject } from "../../src/syntax/ast.ts";
import { lex } from "../../src/syntax/lexer.ts";

const texts = (src: string): string[] => lex("m.ts", src).slice(0, -1).map((t) => `${t.kind} ${t.text}`);
const refusal = (src: string): string => {
  try {
    return texts(src).join(", ");
  } catch (e) {
    if (!(e instanceof Reject)) throw e;
    return e.diag.code;
  }
};
const last = (src: string): string => texts(src).at(-1)!;

test("a `/` after a value divides, and anywhere else starts a regular expression", () => {
  for (const before of ["x", "1", '"s"', "f()", "xs[0]", "`t`", "x!", "x++", "of", "x.return", "x?.in", "this.#in", "(a) ", "/r/"]) expect([before, last(`${before} / y /* c */`)]).toEqual([before, "id y"]);
  for (const before of ["", "(", "return ", "typeof ", "x = ", "a && ", "!", "x\n!", "if (c) ", "while (a()) ", "for (;;) ", "for (const x of ", "x instanceof ", "export default ", "=> "])
    expect([before, last(`${before}/a\\/*b[/]/g`)]).toEqual([before, "regex /a\\/*b[/]/g"]);
  for (const before of ["{}", "{} !", "a as B<C> "]) expect([before, refusal(`${before}/ 1 /x`)]).toEqual([before, "S0002"]);
});

test("a template literal ends where its code says, not at the first backtick", () => {
  const src = '`a${"}`" + `${{ a: /`/ }.a}` /* ` */}b` + x';
  expect(texts(src)).toEqual([`template ${src.slice(0, -4)}`, "punct +", "id x"]);
});

test("strings are decoded as JavaScript decodes them", () => {
  for (const [src, value] of [
    ['"a\\\r\nb"', "ab"],
    ['"a\\\rb"', "ab"],
    ['"a\\\u2028b"', "ab"],
    ['"a\u2028b"', "a\u2028b"],
    ['"\\u{1F600}\\x41\\u0042\\0\\q\\\\"', "\u{1F600}AB\0q\\"],
  ])
    expect(lex("m.ts", src!)[0]!.value).toBe(value!);
});

test("numbers are read as JavaScript reads them", () => {
  expect(["0x10n", "0b1_1n", "1_000n"].map((n) => BigInt(lex("m.ts", n)[0]!.value))).toEqual([16n, 3n, 1000n]);
  expect(texts("1.5.toFixed() 1..x .5e-3 1e+3 0xe+1")).toEqual(["num 1.5", "punct .", "id toFixed", "punct (", "punct )", "num 1.", "punct .", "id x", "num .5e-3", "num 1e+3", "num 0xe", "punct +", "num 1"]);
});

test("what runtimes refuse or disagree on is refused", () => {
  for (const src of [
    "010", "08", "01n", "1__0", "1_", "1_n", "0_1", "3in x", "0xfg", "1e5n",
    '"\\101"', '"\\1"', '"\\08"', '"\\8"', '"\\u{41"', '"\\u{110000}"', '"\\xg0"', '"\\u12"',
    '"open', "'a\nb'", "`open", "`${a", "/* open", "x = /open",
    "\\u004dath", "a\\u0062",
    "--> x", "a;\n--> x", "/* c */ --> x", "a <!-- b",
  ])
    expect([src, refusal(src)]).toEqual([src, "S0002"]);
  expect(texts("a --> b")).toEqual(["id a", "punct --", "punct >", "id b"]);
});

test("a first line for the shell is skipped, up to its end", () => {
  expect(texts("#! /* x\na")).toEqual(["id a"]);
  expect(texts("\ufeff#! /* x\ra")).toEqual(["id a"]);
});
