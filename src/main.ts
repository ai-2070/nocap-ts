#!/usr/bin/env bun
// The command line. This is the only module that touches files, arguments,
// the process or standard output; everything it calls is pure.

import { spawnSync } from "node:child_process";
import { readFileSync, realpathSync, statSync } from "node:fs";
import { isBuiltin } from "node:module";
import { dirname, relative, resolve } from "node:path";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import guide from "../docs/GUIDE.md" with { type: "text" };
import pkg from "../package.json" with { type: "json" };
import { CALCULUS, CALCULUS_ID } from "./calculus-id.ts";
import { against, check, renderReport } from "./check.ts";
import { resolveForNode } from "./node-resolve.ts";
import { resolutionKey, resolveImport } from "./syntax/elaborate.ts";
import { importsOf } from "./syntax/parser.ts";

const VERSION = pkg.version;
const MIN_BUN = "1.5.0";
const MIN_NODE = 24;
const onBun = process.versions["bun"] !== undefined;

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

/**
 * How a file on disk is named in the report: relative to the working directory
 * when it is inside it. Links are followed, as Bun and Node do, so a file has
 * one name however it was reached.
 */
const keyFor = (path: string): string => {
  const absolute = realpathSync(resolve(path));
  const rel = relative(realpathSync(process.cwd()), absolute);
  return slashes(/^\.\.([\\/]|$)/.test(rel) ? absolute : rel);
};

const slashes = (path: string): string => path.replaceAll("\\", "/");
const stat = (path: string) => statSync(path, { throwIfNoEntry: false });
const disk = {
  isFile: (path: string): boolean => stat(path)?.isFile() === true,
  isFolder: (path: string): boolean => stat(path)?.isDirectory() === true,
  read: (path: string): string => readFileSync(path, "utf8"),
  real: (path: string): string => slashes(realpathSync(path)),
  isBuiltin,
};

/**
 * The file that is loaded for an import, if there is one. What runs the
 * verifier is taken to run the program too: Bun and Node have different rules.
 */
const resolved = (spec: string, importer: string): string | null => {
  if (spec.startsWith("node:") || spec.startsWith("bun:") || spec === "bun") return null;
  try {
    const found = onBun ? Bun.resolveSync(spec, dirname(resolve(importer))) : resolveForNode(disk, spec, slashes(resolve(importer)));
    return found === null ? null : keyFor(found);
  } catch {
    return null;
  }
};

/** The text of a file, without a byte order mark. Null when there is no such file. */
const read = (path: string): string | null => (disk.isFile(path) ? new TextDecoder().decode(readFileSync(path)) : null);

/**
 * Reads the given files and every module they import, by relative path or
 * from a package that ships TypeScript source. Returns the texts, and which
 * file each import led to: also when that is not TypeScript, so that the
 * checker does not take another file for it.
 */
const load = (entries: readonly string[]): { files: Map<string, string>; resolutions: Map<string, string> } => {
  const files = new Map<string, string>();
  const resolutions = new Map<string, string>();
  const queue = entries.map((entry) => {
    try {
      return keyFor(entry);
    } catch {
      return fail(`cannot read ${entry}`);
    }
  });
  while (queue.length) {
    const path = queue.shift()!;
    if (files.has(path)) continue;
    const text = read(path) ?? fail(`cannot read ${path}`);
    files.set(path, text);
    for (const spec of importsOf(path, text)) {
      if (resolveImport(new Set(), path, spec).k === "api") continue;
      const found = resolved(spec, path);
      resolutions.set(resolutionKey(path, spec), found ?? "");
      if (found !== null && found.endsWith(".ts") && !found.endsWith(".d.ts")) queue.push(found);
    }
  }
  return { files, resolutions };
};

/** Everything a check needs, so that it can be handed to a worker. */
type Job = { readonly files: Map<string, string>; readonly resolutions: Map<string, string>; readonly denyAxioms: boolean; readonly saved: string | null; readonly text: boolean };
type Done = { readonly ok: boolean; readonly out: string };

const perform = (job: Job): Done => {
  let report = check(job.files, { resolutions: job.resolutions, denyAxioms: job.denyAxioms });
  if (job.saved !== null) report = against(report, job.saved);
  return { ok: report.ok, out: job.text ? renderReport(report) : JSON.stringify(report, null, 2) };
};

/**
 * Node gives its main thread about a megabyte of stack, less than the limits
 * of evaluation need. A worker can be given more.
 */
const performInWorker = (job: Job): Promise<Done> =>
  new Promise((done, failed) => {
    const worker = new Worker(new URL(import.meta.url), { workerData: job, resourceLimits: { stackSizeMb: 64, maxOldGenerationSizeMb: 4096 } });
    worker.once("message", done);
    worker.once("error", failed);
    worker.once("exit", () => failed(new Error("the check ended without a report")));
  });

/**
 * Runs the same command with Bun, when Bun started it (`bunx` goes by the first
 * line of the file, which names Node) or when this Node is too old. Null when
 * there is no reason to, or no Bun.
 */
const handToBun = (argv: readonly string[]): number | null => {
  const tooOld = Number(process.versions.node.split(".")[0]) < MIN_NODE;
  if (!tooOld && !process.env["npm_config_user_agent"]?.startsWith("bun/")) return null;
  const ran = spawnSync("bun", [process.argv[1]!, ...argv], { stdio: "inherit" });
  if (!ran.error) return ran.status ?? 1;
  return tooOld ? fail(`needs Node ${MIN_NODE} or later, or Bun ${MIN_BUN} or later; found Node ${process.versions.node}`) : null;
};

const main = async (argv: readonly string[]): Promise<number> => {
  if (onBun) {
    if (!Bun.semver.satisfies(Bun.version, `>=${MIN_BUN}`)) fail(`needs Bun ${MIN_BUN} or later, found ${Bun.version}`);
  } else {
    const code = handToBun(argv);
    if (code !== null) return code;
  }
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
      const job: Job = {
        ...load(entries),
        denyAxioms: args.includes("--deny-axioms"),
        saved: baseline === undefined ? null : (read(baseline) ?? fail(`cannot read ${baseline}`)),
        text,
      };
      const { ok, out } = onBun ? perform(job) : await performInWorker(job);
      console.log(out);
      return ok ? 0 : 1;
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

if (onBun) process.exit(await main(process.argv.slice(2)));
// Output to a pipe may still be on its way, so Node is left to end by itself.
else if (isMainThread) process.exitCode = await main(process.argv.slice(2));
else parentPort!.postMessage(perform(workerData as Job));
