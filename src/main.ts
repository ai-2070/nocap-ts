#!/usr/bin/env bun
// The command line. This is the only module that touches files, arguments,
// the process or standard output; everything it calls is pure.

import { dirname, relative, resolve } from "node:path";
import guide from "../docs/GUIDE.md" with { type: "text" };
import pkg from "../package.json" with { type: "json" };
import { CALCULUS, CALCULUS_ID } from "./calculus-id.ts";
import { against, check, renderReport } from "./check.ts";
import { resolutionKey, resolveImport } from "./syntax/elaborate.ts";
import { importsOf } from "./syntax/parser.ts";

const VERSION = pkg.version;
const MIN_BUN = "1.5.0";

const USAGE = `nocap-ts ${VERSION}: checks proofs of laws about pure TypeScript

usage:
  nocap-ts check <file.ts>...   check every law in these files and the modules they import,
                                by relative path or from packages that ship TypeScript source
      --text                    print Rust-style text instead of JSON
      --deny-axioms             make any use of an axiom an error
      --against <report.json>   also compare with a saved report: fail if a law it proved
                                is not proved now, or if it was made under another calculus
  nocap-ts guide                print the guide to the subset, the proof forms and the error codes
  nocap-ts version              print the version and the calculus id

exit status: 0 when every law is proved, 1 otherwise, 2 for a usage error`;

const fail = (message: string): never => {
  console.error(`nocap-ts: ${message}`);
  process.exit(2);
};

const clean = (path: string): string => path.replaceAll("\\", "/").replace(/^(\.\/)+/, "");

/** How a file on disk is named in the report: relative to the working directory when it is inside it. */
const keyFor = (absolute: string): string => {
  const rel = relative(process.cwd(), absolute);
  return clean(rel.startsWith("..") ? absolute : rel);
};

/** The TypeScript source file a package import leads to, if there is one. */
const resolvePackage = (spec: string, importer: string): string | null => {
  if (spec.startsWith("node:") || spec.startsWith("bun:") || spec === "bun") return null;
  try {
    const found = Bun.resolveSync(spec, dirname(resolve(importer)));
    return found.endsWith(".ts") && !found.endsWith(".d.ts") ? keyFor(found) : null;
  } catch {
    return null;
  }
};

/**
 * Reads the given files and every module they import, by relative path or
 * from a package that ships TypeScript source. Returns the texts, and which
 * file each package import led to.
 */
const load = async (entries: readonly string[]): Promise<{ files: Map<string, string>; resolutions: Map<string, string> }> => {
  const files = new Map<string, string>();
  const resolutions = new Map<string, string>();
  const queue = entries.map(clean);
  while (queue.length) {
    const path = queue.shift()!;
    if (files.has(path)) continue;
    const file = Bun.file(path);
    if (!(await file.exists())) fail(`cannot read ${path}`);
    const text = await file.text();
    files.set(path, text);
    for (const spec of importsOf(path, text)) {
      // Ask the pure resolver what kind of import this is, then see what exists.
      const probe = resolveImport(new Set(), path, spec);
      if (probe.k === "foreign") {
        const found = resolvePackage(spec, path);
        if (found !== null) {
          resolutions.set(resolutionKey(path, spec), found);
          queue.push(found);
        }
        continue;
      }
      if (probe.k !== "unloaded") continue;
      for (const candidate of [probe.file, `${probe.file}.ts`, `${probe.file}/index.ts`]) {
        if (candidate.endsWith(".ts") && (await Bun.file(candidate).exists())) {
          queue.push(candidate);
          break;
        }
      }
    }
  }
  return { files, resolutions };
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
      const unknown = args.find((a) => a.startsWith("-") && a !== "--text" && a !== "--deny-axioms");
      if (unknown) fail(`unknown option ${unknown}\n\n${USAGE}`);
      const entries = args.filter((a) => !a.startsWith("-"));
      if (entries.length === 0) fail(`check needs at least one file\n\n${USAGE}`);
      const { files, resolutions } = await load(entries);
      let report = check(files, { resolutions, denyAxioms: args.includes("--deny-axioms") });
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
      console.log(`nocap-ts ${VERSION}\ncalculus ${CALCULUS} ${CALCULUS_ID}`);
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
