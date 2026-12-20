// A diagnostic is a plain value. Rendering it is a separate pure function.

import type { Failure, Note } from "../kernel/fail.ts";
import type { Span } from "../kernel/term.ts";

export type Diagnostic = {
  readonly code: string;
  readonly title: string;
  readonly at?: Span;
  readonly label?: string;
  readonly notes: readonly Note[];
  readonly help: readonly string[];
  /** A change that the kernel has accepted: the text to put at `at`, and what it needs imported from nocap-ts. */
  readonly fix?: { readonly at: Span; readonly text: string; readonly needs: readonly string[] };
};

export type Sources = ReadonlyMap<string, string>;

export const fromFailure = (f: Failure): Diagnostic => ({
  code: f.code,
  title: f.title,
  ...(f.at ? { at: f.at } : {}),
  ...(f.label ? { label: f.label } : {}),
  notes: f.notes,
  help: f.help,
  ...(f.step !== undefined && f.at ? { fix: { at: f.at, text: f.step, needs: [] } } : {}),
});

export type Position = { readonly line: number; readonly column: number };

/** 1-based line and column of an offset. Columns count UTF-16 code units. */
export const positionOf = (text: string, offset: number): Position => {
  let line = 1;
  let lineStart = 0;
  const end = Math.min(offset, text.length);
  for (let i = 0; i < end; i++) {
    if (text.charCodeAt(i) === 10) {
      line++;
      lineStart = i + 1;
    }
  }
  return { line, column: end - lineStart + 1 };
};

const lineAt = (text: string, line: number): string => text.split("\n")[line - 1]?.replace(/\r$/, "") ?? "";

/** Rust-style text for one diagnostic. Plain ASCII, no colors. */
export const render = (d: Diagnostic, sources: Sources): string => {
  const out: string[] = [`error[${d.code}]: ${d.title}`];
  const text = d.at ? sources.get(d.at.file) : undefined;
  let gutter = 1;
  if (d.at && text !== undefined) {
    const start = positionOf(text, d.at.start);
    const stop = positionOf(text, Math.max(d.at.start, d.at.end));
    gutter = String(start.line).length;
    const pad = " ".repeat(gutter);
    const source = lineAt(text, start.line);
    const width = stop.line === start.line ? Math.max(1, stop.column - start.column) : Math.max(1, source.length - start.column + 1);
    out.push(`${pad}--> ${d.at.file}:${start.line}:${start.column}`);
    out.push(`${pad} |`);
    out.push(`${String(start.line).padStart(gutter)} | ${source}`);
    out.push(`${pad} | ${" ".repeat(start.column - 1)}${"^".repeat(width)}${d.label ? " " + d.label : ""}`);
    if (d.notes.length || d.help.length) out.push(`${pad} |`);
  } else if (d.at) {
    out.push(` --> ${d.at.file}`);
    if (d.label) out.push(`  = ${d.label}`);
  } else if (d.label) out.push(`  = ${d.label}`);

  const pad = " ".repeat(gutter);
  const widest = d.notes.reduce((w, n) => Math.max(w, n.label.length), 0);
  for (const n of d.notes) out.push(`${pad} = ${(n.label + ":").padEnd(widest + 1)} ${n.text}`);
  for (const h of d.help) out.push(`${pad} = help: ${h}`);
  return out.join("\n");
};

export type JsonDiagnostic = Diagnostic & { readonly line?: number; readonly column?: number; readonly rendered: string };

export const toJson = (d: Diagnostic, sources: Sources): JsonDiagnostic => {
  const text = d.at ? sources.get(d.at.file) : undefined;
  const pos = d.at && text !== undefined ? positionOf(text, d.at.start) : undefined;
  return { ...d, ...(pos ? { line: pos.line, column: pos.column } : {}), rendered: render(d, sources) };
};
