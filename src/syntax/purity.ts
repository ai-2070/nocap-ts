// A purity scan: finds uses of ambient effects in a source text. The subset
// gate rejects these inside verified code; this scan applies the same list to
// whole files, and the project runs it over its own source.

import type { Diagnostic } from "../diag/diagnostic.ts";
import { EFFECTS } from "./elaborate.ts";
import { flatten, lex } from "./lexer.ts";

/** Further globals whose result depends on more than the arguments, or that run text as code. */
const AMBIENT = new Set([...EFFECTS, "eval", "Function", "Intl", "Temporal"]);
const AMBIENT_METHODS = new Set(["toLocaleString", "toLocaleDateString", "toLocaleTimeString", "localeCompare"]);

export const effectsIn = (file: string, text: string): readonly Diagnostic[] => {
  const toks = flatten(lex(file, text));
  const out: Diagnostic[] = [];
  const flag = (i: number, what: string): void => {
    const t = toks[i]!;
    out.push({ code: "S0111", title: `${what} has effects`, at: { file, start: t.start, end: t.end }, label: "only the command line may do this", notes: [], help: [] });
  };
  toks.forEach((t, i) => {
    const prev = toks[i - 1];
    const next = toks[i + 1];
    const is = (x: typeof t | undefined, ...texts: string[]): boolean => x?.kind === "punct" && texts.includes(x.text);
    if (t.kind !== "id") return;
    const property = is(prev, ".", "?.");
    const key = is(next, ":") && is(prev, "{", ",");
    if (AMBIENT.has(t.text) && !property && !key) flag(i, `\`${t.text}\``);
    if (AMBIENT_METHODS.has(t.text) && property) flag(i, `\`${t.text}\``);
    if (t.text === "Math" && !property && !key) {
      if (is(next, ".") && toks[i + 2]?.text === "random") flag(i, "`Math.random`");
      // `Math["random"]`, or `random` taken out of it: any use but `Math.name`.
      else if (!is(next, ".")) flag(i, "`Math` as a value");
    }
    if (t.text === "import" && is(next, "(")) flag(i, "a dynamic `import`");
    if (t.text === "import" && is(next, ".")) flag(i, "`import.meta`");
    // A pure module imports only its neighbours. A package, or a module of the runtime, may do anything.
    if ((t.text === "from" || t.text === "import") && next?.kind === "str" && !property && !/^\.\.?\//.test(next.value)) flag(i + 1, `the module \`${next.value}\``);
  });
  return out;
};
