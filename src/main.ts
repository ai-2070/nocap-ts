#!/usr/bin/env bun
// The command line. This is the only module that touches files, arguments,
// the process or standard output; everything it calls is pure.

import guide from "../docs/GUIDE.md" with { type: "text" };
import pkg from "../package.json" with { type: "json" };
import { CALCULUS, CALCULUS_ID } from "./calculus-id.ts";
import { against, check, renderReport } from "./check.ts";
import { resolveImport } from "./syntax/elaborate.ts";
import { importsOf } from "./syntax/parser.ts";

const VERSION = pkg.version;
const MIN_BUN = "1.5.0";

const USAGE = `tsproof ${VERSION}: checks proofs of laws about pure TypeScript

usage:
  tsproof check <file.ts>...   check every law in these files and the modules they import
      --text                   print Rust-style text instead of JSON
      --against <report.json>  also compare with a saved report: fail if a law it proved
                               is not proved now, or if it was made under another calculus
  tsproof guide                print the guide to the subset, the proof forms and the error codes
  tsproof version              print the version and the calculus id

exit status: 0 when every law is proved, 1 otherwise, 2 for a usage error`;

const fail = (message: string): never => {
  console.error(`tsproof: ${message}`);
  process.exit(2);
};

const clean = (path: string): string => path.replaceAll("\\", "/").replace(/^(\.\/)+/, "");

/** Reads the given files and every module they import by a relative path. */
const load = async (entries: readonly string[]): Promise<Map<string, string>> => {
  const files = new Map<string, string>();
  const queue = entries.map(clean);
  while (queue.length) {
    const path = queue.shift()!;
    if (files.has(path)) continue;
    const file = Bun.file(path);
    if (!(await file.exists())) fail(`cannot read ${path}`);
    const text = await file.text();
    files.set(path, text);
    for (const spec of importsOf(path, text)) {
      // Ask the pure resolver which path this would be, then see what exists.
      const probe = resolveImport(new Set(), path, spec);
      if (probe.k !== "unloaded") continue;
      for (const candidate of [probe.file, `${probe.file}.ts`, `${probe.file}/index.ts`]) {
        if (candidate.endsWith(".ts") && (await Bun.file(candidate).exists())) {
          queue.push(candidate);
          break;
        }
      }
    }
  }
  return files;
};

const main = async (argv: readonly string[]): Promise<number> => {
  if (!Bun.semver.satisfies(Bun.version, `>=${MIN_BUN}`)) fail(`needs Bun ${MIN_BUN} or later, found ${Bun.version}`);
  const [command, ...rest] = argv;
  switch (command) {
    case "check": {
      const text = rest.includes("--text");
      const at = rest.indexOf("--against");
      const baseline = at >= 0 ? rest[at + 1] : undefined;
      if (at >= 0 && (baseline === undefined || baseline.startsWith("-"))) fail(`--against needs a file\n\n${USAGE}`);
      const args = rest.filter((_, i) => at < 0 || (i !== at && i !== at + 1));
      const unknown = args.find((a) => a.startsWith("-") && a !== "--text");
      if (unknown) fail(`unknown option ${unknown}\n\n${USAGE}`);
      const entries = args.filter((a) => !a.startsWith("-"));
      if (entries.length === 0) fail(`check needs at least one file\n\n${USAGE}`);
      let report = check(await load(entries));
      if (baseline !== undefined) {
        const saved = Bun.file(baseline);
        if (!(await saved.exists())) fail(`cannot read ${baseline}`);
        report = against(report, await saved.text());
      }
      console.log(text ? renderReport(report) : JSON.stringify(report, null, 2));
      return report.ok ? 0 : 1;
    }
    case "guide":
      console.log(guide.trimEnd());
      return 0;
    case "version":
    case "--version":
      console.log(`tsproof ${VERSION}\ncalculus ${CALCULUS} ${CALCULUS_ID}`);
      return 0;
    case undefined:
    case "help":
    case "--help":
      console.log(USAGE);
      return command === undefined ? 2 : 0;
    default:
      return fail(`unknown command ${command}\n\n${USAGE}`);
  }
};

process.exit(await main(process.argv.slice(2)));
