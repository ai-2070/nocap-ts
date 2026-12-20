// The files that make up the calculus, and their combined hash.
import { Glob } from "bun";
import { sha256Hex } from "../src/claim/sha256.ts";

const PATTERNS = ["src/kernel/**/*.ts", "src/syntax/**/*.ts", "src/claim/**/*.ts", "src/check.ts", "prelude/**/*.ts", "lib/nocap-ts.ts"];

export const calculusFiles = async (): Promise<[string, string][]> => {
  const paths = new Set<string>();
  for (const pattern of PATTERNS) for await (const path of new Glob(pattern).scan(".")) paths.add(path.replaceAll("\\", "/"));
  const out: [string, string][] = [];
  for (const path of [...paths].sort()) out.push([path, await Bun.file(path).text()]);
  return out;
};

export const calculusIdOf = (files: readonly (readonly [string, string])[]): string =>
  sha256Hex(files.map(([path, text]) => `${path}\n${sha256Hex(text)}`).join("\n"));
