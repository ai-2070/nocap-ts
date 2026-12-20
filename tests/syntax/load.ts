// Test helper: reads files from disk and runs the pure frontend on them.
import { readFileSync } from "node:fs";
import { elaborate, type Elaborated } from "../../src/syntax/elaborate.ts";
import { parseModule } from "../../src/syntax/parser.ts";

export const fromDisk = (...files: string[]): Elaborated => elaborate(files.map((f) => parseModule(f, readFileSync(f, "utf8"))));
export const fromText = (files: Record<string, string>): Elaborated => elaborate(Object.entries(files).map(([f, text]) => parseModule(f, text)));
