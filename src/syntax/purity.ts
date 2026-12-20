// A purity scan: finds uses of ambient effects in a source text. The subset
// gate rejects these inside verified code; this scan applies the same list to
// whole files, and the project runs it over its own source.

import type { Diagnostic } from "../diag/diagnostic.ts";
import { EFFECTS } from "./elaborate.ts";
import { lex } from "./lexer.ts";

const IMPURE_MODULE = /^(node:|bun:|bun$)/;

export const effectsIn = (file: string, text: string): readonly Diagnostic[] => {
  const toks = lex(file, text);
  const out: Diagnostic[] = [];
  const flag = (i: number, what: string): void => {
    const t = toks[i]!;
    out.push({ code: "S0111", title: `${what} has effects`, at: { file, start: t.start, end: t.end }, label: "only the command line may do this", notes: [], help: [] });
  };
  toks.forEach((t, i) => {
    const prev = toks[i - 1];
    const next = toks[i + 1];
    if (t.kind === "id") {
      const property = prev?.kind === "punct" && (prev.text === "." || prev.text === "?.");
      const key = next?.kind === "punct" && next.text === ":" && prev?.kind === "punct" && (prev.text === "{" || prev.text === ",");
      if (EFFECTS.has(t.text) && !property && !key) flag(i, `\`${t.text}\``);
      if (t.text === "Math" && next?.text === "." && toks[i + 2]?.text === "random") flag(i, "`Math.random`");
      if (t.text === "import" && next?.kind === "punct" && next.text === "(") flag(i, "a dynamic `import`");
      if (t.text === "from" && next?.kind === "str" && IMPURE_MODULE.test(next.value)) flag(i + 1, `the module \`${next.value}\``);
    }
  });
  return out;
};
