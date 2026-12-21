#!/usr/bin/env bun
// The command line. This is the only module that touches files, arguments,
// the process or standard output; everything it calls is pure.

import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, readdirSync, realpathSync, renameSync, rmSync, statSync, watch, writeFileSync } from "node:fs";
import { isBuiltin } from "node:module";
import { dirname, join, relative, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import guide from "../docs/GUIDE.md" with { type: "text" };
import pkg from "../package.json" with { type: "json" };
import { CALCULUS, CALCULUS_ID } from "./calculus-id.ts";
import { against, checkKnowing, renderReport, type Report } from "./check.ts";
import { doctor, renderDoctor } from "./doctor.ts";
import { fix } from "./fix.ts";
import { renderTests, runnables, stuck, testReport, tryLaw, type Runnable, type TestResult } from "./tested.ts";
import { parseSearched, remembered, renderSearched } from "./searched.ts";
import { resolveForNode } from "./node-resolve.ts";
import { resolutionKey, resolveImport } from "./syntax/elaborate.ts";
import { importsOf } from "./syntax/parser.ts";

const VERSION = pkg.version;
const MIN_BUN = "1.5.0";
const MIN_NODE = 24;
const onBun = process.versions["bun"] !== undefined;

const USAGE = `nocap-ts ${VERSION}: checks proofs of laws about pure TypeScript

usage:
  nocap-ts check [path]...      check every law in these files and the modules they import,
                                by relative path or from packages that ship TypeScript source.
                                A folder means the files in it called laws.ts, proofs.ts,
                                *.laws.ts or *.proofs.ts; without a path, those of this folder
      --text, --json            print Rust-style text, or JSON. The default is text in a
                                terminal and JSON anywhere else
      --fix                     write the proofs that follow from the steps that check suggests,
                                for laws that end up proved; never changes a law
      --cache                   remember, in node_modules/.cache/nocap-ts, which statements were
                                searched for a counterexample; proofs are always checked again
      --watch                   check again whenever a file that was read changes
      --deny-axioms             make any use of an axiom an error
      --allow-opaque <names>    with --deny-axioms: let laws rest on these opaque functions, given
                                by name or as file:name, comma-separated; axioms are still refused
      --against <report.json>   also compare with a saved report: fail if a law it proved
                                is not proved now, or if it was made under another calculus
  nocap-ts test [path]...       run the laws in these files as ordinary code on many values, also
                                those about code that cannot be proved about. This runs your
                                code, finds laws false and proves none (--text, --json)
  nocap-ts doctor [path]...     list which functions in these files and folders laws can be about,
                                and everything that keeps the others out (--text, --json)
  nocap-ts guide                print the guide to the subset, the proof forms and the error codes
  nocap-ts version              print the version and the calculus id

exit status: 0 when every law is proved, or for \`test\` when every law was run and none failed,
1 otherwise, 2 for a usage error. \`doctor\` gives 0`;

/** Something is wrong with the command line, or with a file it names. */
class UsageError extends Error {}
const fail = (message: string): never => {
  throw new UsageError(message);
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

const HOLDS_LAWS = /^(?:.+\.)?(?:laws|proofs)\.ts$/;
/** Folders that hold other people's code, or copies of this one. */
const SKIPPED = new Set(["node_modules", "dist", "build", "out", "coverage"]);

/** The files of a folder and those in it whose names fit. */
const findIn = (folder: string, fits: (name: string) => boolean): string[] =>
  readdirSync(folder, { withFileTypes: true })
    .sort((a, b) => (a.name < b.name ? -1 : 1))
    .flatMap((entry) => {
      const path = folder === "." ? entry.name : `${folder}/${entry.name}`;
      if (entry.isDirectory()) return entry.name.startsWith(".") || SKIPPED.has(entry.name) ? [] : findIn(path, fits);
      return fits(entry.name) && disk.isFile(path) ? [path] : [];
    });

/** The files to start from: the given ones, and what is found in the given folders. */
const entriesOf = (paths: readonly string[], fits: (name: string) => boolean, what: string): string[] =>
  (paths.length ? paths : ["."]).flatMap((path) => {
    if (!disk.isFolder(path)) return [path];
    const found = findIn(slashes(path).replace(/(.)\/+$/, "$1"), fits);
    return found.length ? found : fail(`no ${what} in ${path === "." ? "this folder" : path}`);
  });
const lawFiles = (paths: readonly string[]): string[] => entriesOf(paths, (name) => HOLDS_LAWS.test(name), "files called laws.ts, proofs.ts, *.laws.ts or *.proofs.ts");
/** TypeScript source, without declarations, tests, laws and proofs. */
const codeFiles = (paths: readonly string[]): string[] => entriesOf(paths, (name) => name.endsWith(".ts") && !/\.(?:d|test|spec)\.ts$/.test(name) && !HOLDS_LAWS.test(name), "TypeScript files");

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

/** Files that `--fix` may write: those under this folder, but not installed packages. */
const editable = (path: string): boolean => !path.startsWith("/") && !/^[A-Za-z]:/.test(path) && !/(^|\/)node_modules\//.test(path);

/** Everything a check needs, so that it can be handed to a worker. `known` is for `checkKnowing`. */
type Job = { readonly known: ReadonlySet<string>; readonly fix: boolean; readonly doctor?: readonly string[]; readonly test?: boolean; readonly files: Map<string, string>; readonly resolutions: Map<string, string>; readonly denyAxioms: boolean; readonly allowOpaque?: readonly string[]; readonly saved: string | null; readonly text: boolean };
type Done = { readonly ok: boolean; readonly out: string; readonly searched?: ReadonlySet<string>; /** Files to write, with their new text. */ readonly write?: ReadonlyMap<string, string>; readonly fixed?: readonly string[] };

const perform = (job: Job): Done => {
  if (job.doctor) {
    const report = doctor(job.files, job.doctor, job.resolutions);
    return { ok: true, out: job.text ? renderDoctor(report) : JSON.stringify(report, null, 2) };
  }
  const options = { resolutions: job.resolutions, denyAxioms: job.denyAxioms, allowOpaque: job.allowOpaque ?? [], autos: new Map() };
  // Every step of `--fix` checks the same laws again.
  const known = new Set(job.known);
  const searched = new Set<string>();
  const checked = (now: ReadonlyMap<string, string>, focus?: string): Report => {
    const run = checkKnowing(now, known, { ...options, ...(focus === undefined ? {} : { focus }) });
    for (const key of run.searched) {
      known.add(key);
      searched.add(key);
    }
    return run.report;
  };
  let files: ReadonlyMap<string, string> = job.files;
  let write: ReadonlyMap<string, string> = new Map();
  let fixed: readonly string[] = [];
  if (job.fix) {
    const done = fix(files, editable, checked);
    write = done.files;
    files = new Map([...files, ...write]);
    fixed = done.laws.map((l) => l.law);
  }
  let report = checked(files);
  if (job.saved !== null) report = against(report, job.saved);
  return { ok: report.ok, out: job.text ? renderReport(report) : JSON.stringify(report, null, 2), searched, write, fixed };
};

/** How long one run of a law may take. The code may loop for ever: Bun, for one, makes tail calls without growing the stack. */
const RUN_SECONDS = 5;

/** What a worker that runs laws says. */
type Heard = { readonly k: "law"; readonly index: number } | { readonly k: "try"; readonly runs: number; readonly args: Readonly<Record<string, string>> } | { readonly k: "result"; readonly result: TestResult } | { readonly k: "end" };

/**
 * Loads the project's own modules and runs their laws, in a worker, from law
 * number `from` on. Only `test` does this: `check` reads code and never runs it.
 */
const runLaws = async (job: Job, from: number, say: (heard: Heard) => void): Promise<void> => {
  // What the code prints must not end up in the report.
  console.log = console.info = console.debug = console.error;
  const { prog, laws } = runnables(job.files, job.resolutions);
  const loaded = new Map<string, { readonly exports?: Readonly<Record<string, unknown>>; readonly problem?: string }>();
  for (const file of new Set(laws.map((l) => l.file))) {
    try {
      loaded.set(file, { exports: (await import(pathToFileURL(resolve(file)).href)) as Record<string, unknown> });
    } catch (e) {
      loaded.set(file, { problem: `${file} cannot be loaded: ${(e instanceof Error ? e.message : String(e)).split("\n")[0]}` });
    }
  }
  const one = (l: Runnable, trying: (runs: number, args: Readonly<Record<string, string>>) => void): TestResult => {
    const { exports, problem } = loaded.get(l.file)!;
    const holds = (exports?.[l.law] as { readonly holds?: unknown } | undefined)?.holds;
    if (typeof holds === "function") return tryLaw(prog, l, holds as (...args: unknown[]) => unknown, trying);
    return { law: l.law, file: l.file, axiom: l.axiom, status: "untested", runs: 0, reason: problem ?? "it is not exported" };
  };
  for (const [index, l] of laws.entries()) {
    if (index < from) continue;
    say({ k: "law", index });
    say({ k: "result", result: one(l, (runs, args) => say({ k: "try", runs, args })) });
  }
  say({ k: "end" });
};

/** Runs the laws, and starts again after one that does not return, with the next. */
const runTests = async (job: Job): Promise<Done> => {
  const { laws } = runnables(job.files, job.resolutions);
  const results: TestResult[] = [];
  while (results.length < laws.length) {
    await new Promise<void>((done, failed) => {
      const worker = new Worker(new URL(import.meta.url), { workerData: { job, from: results.length }, resourceLimits: { stackSizeMb: 64, maxOldGenerationSizeMb: 4096 } });
      let last: { runs: number; args: Readonly<Record<string, string>> } = { runs: 0, args: {} };
      let timer: ReturnType<typeof setTimeout> | undefined;
      const watch = (): void => {
        clearTimeout(timer);
        timer = setTimeout(() => {
          results.push(stuck(laws[results.length]!, last.runs + 1, last.args, RUN_SECONDS));
          void worker.terminate().then(() => done());
        }, RUN_SECONDS * 1000);
      };
      worker.on("message", (heard: Heard) => {
        if (heard.k === "law") last = { runs: 0, args: {} };
        else if (heard.k === "try") last = heard;
        else if (heard.k === "result") results.push(heard.result);
        if (heard.k === "end") {
          clearTimeout(timer);
          void worker.terminate().then(() => done());
        } else watch();
      });
      worker.once("error", (e) => {
        clearTimeout(timer);
        failed(e);
      });
      watch();
    });
  }
  const report = testReport(results);
  return { ok: report.ok, out: job.text ? renderTests(report) : JSON.stringify(report, null, 2) };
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

/**
 * Runs now, and after every change in a folder that holds a file of the last
 * run or that was named. Ends only with the process.
 */
const again = async (run: () => Promise<{ readonly read: readonly string[] }>, paths: readonly string[]): Promise<never> => {
  const named = (paths.length ? paths : ["."]).map((path) => (disk.isFolder(path) ? path : dirname(path)));
  const watched = new Map<string, ReturnType<typeof watch>>();
  let wake = (): void => {};
  for (;;) {
    const changed = new Promise<void>((done) => (wake = done));
    if (process.stdout.isTTY) process.stdout.write("\x1b[2J\x1b[3J\x1b[H");
    let read: readonly string[] = [];
    try {
      read = (await run()).read;
    } catch (e) {
      // A file may be gone for a moment while an editor saves it.
      if (!(e instanceof UsageError)) throw e;
      console.error(`nocap-ts: ${e.message}`);
    }
    for (const folder of [...named, ...read.map((file) => dirname(file))])
      if (!watched.has(folder)) watched.set(folder, watch(folder, (_, name) => (name === null || String(name).endsWith(".ts")) && wake()));
    console.error("\nwatching for changes; press Ctrl-C to stop");
    await changed;
    // Saving one file can be several changes.
    await new Promise((done) => setTimeout(done, 50));
  }
};

/** Writes files that were read before, or none of them if one is not, byte for byte, what was read. */
const update = (before: ReadonlyMap<string, string>, after: ReadonlyMap<string, string>): void => {
  const marks = new Map<string, string>();
  for (const path of after.keys()) {
    const bytes = readFileSync(path);
    const mark = ["", "\ufeff"].find((m) => bytes.equals(Buffer.from(m + before.get(path)!)));
    if (mark === undefined) return fail(`${path} changed while it was being checked, or is not UTF-8, so nothing was written`);
    marks.set(path, mark);
  }
  for (const [path, text] of after) writeFileSync(path, marks.get(path)! + text);
};

/** Where `--cache` keeps its file: with the packages of the project, which no one commits. */
const cacheFile = (): string => {
  for (let folder = process.cwd(); ; folder = dirname(folder)) {
    if (disk.isFile(join(folder, "package.json"))) return join(folder, "node_modules", ".cache", "nocap-ts", "searched");
    if (dirname(folder) === folder) return fail("--cache needs a package.json in this folder or one above it");
  }
};
const readCache = (path: string): ReadonlySet<string> => {
  try {
    return parseSearched(read(path));
  } catch {
    return new Set();
  }
};
/** Puts the whole file in place at once, so that another run never reads half of it. Not being able to is no reason to fail. */
const writeCache = (path: string, keys: ReadonlySet<string>): void => {
  const draft = `${path}.${process.pid}`;
  try {
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(draft, renderSearched(keys));
    renameSync(draft, path);
  } catch (e) {
    try {
      rmSync(draft, { force: true });
    } catch {
      // It was never made.
    }
    console.error(`nocap-ts: the cache was not saved: ${e instanceof Error ? e.message : String(e)}`);
  }
};

const asText = (args: readonly string[]): boolean => {
  if (args.includes("--text") && args.includes("--json")) fail("--text and --json exclude each other");
  return args.includes("--text") || (!args.includes("--json") && process.stdout.isTTY === true);
};
const performHere = (job: Job): Promise<Done> | Done => (job.test ? runTests(job) : onBun ? perform(job) : performInWorker(job));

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
      const at = rest.indexOf("--against");
      const baseline = at >= 0 ? rest[at + 1] : undefined;
      if (at >= 0 && (baseline === undefined || baseline.startsWith("-"))) fail(`--against needs a file\n\n${USAGE}`);
      const allowAt = rest.flatMap((a, i) => (a === "--allow-opaque" ? [i] : []));
      const allowOpaque = allowAt.flatMap((i) => {
        const names = rest[i + 1];
        if (names === undefined || names.startsWith("-")) return fail(`--allow-opaque needs the names of opaque functions\n\n${USAGE}`);
        return names.split(",").map((n) => n.trim()).filter((n) => n !== "");
      });
      if (allowAt.length && !rest.includes("--deny-axioms")) fail("--allow-opaque goes with --deny-axioms: without it, every opaque function is allowed");
      const taken = new Set([...(at >= 0 ? [at, at + 1] : []), ...allowAt.flatMap((i) => [i, i + 1])]);
      const args = rest.filter((_, i) => !taken.has(i));
      const unknown = args.find((a) => a.startsWith("-") && !["--text", "--json", "--deny-axioms", "--watch", "--fix", "--cache"].includes(a));
      if (unknown) fail(`unknown option ${unknown}\n\n${USAGE}`);
      if (args.includes("--fix") && args.includes("--watch")) fail("--fix and --watch exclude each other");
      const paths = args.filter((a) => !a.startsWith("-"));
      const cache = args.includes("--cache") ? cacheFile() : null;
      let known: ReadonlySet<string> = cache === null ? new Set<string>() : readCache(cache);
      const run = async (): Promise<{ ok: boolean; read: readonly string[] }> => {
        const job: Job = {
          ...load(lawFiles(paths)),
          known,
          fix: args.includes("--fix"),
          denyAxioms: args.includes("--deny-axioms"),
          allowOpaque,
          saved: baseline === undefined ? null : (read(baseline) ?? fail(`cannot read ${baseline}`)),
          text: asText(args),
        };
        const { ok, out, searched, write, fixed } = await performHere(job);
        const before = known;
        known = remembered(before, searched ?? new Set());
        if (cache !== null && [...known].some((key) => !before.has(key))) writeCache(cache, known);
        if (write) update(job.files, write);
        if (fixed?.length) console.error(`proved ${fixed.join(", ")}; wrote ${[...write!.keys()].join(", ")}\n`);
        else if (job.fix) console.error(`nothing to fix${[...job.files.keys()].some(editable) ? "" : ": --fix only writes files in the folder it is run from, and none of these are"}\n`);
        console.log(out);
        return { ok, read: [...job.files.keys()] };
      };
      if (args.includes("--watch")) return await again(run, paths);
      return (await run()).ok ? 0 : 1;
    }
    case "test": {
      const unknown = rest.find((a) => a.startsWith("-") && a !== "--text" && a !== "--json");
      if (unknown) fail(`unknown option ${unknown}\n\n${USAGE}`);
      const text = asText(rest);
      const print = console.log;
      const { ok, out } = await performHere({ ...load(lawFiles(rest.filter((a) => !a.startsWith("-")))), known: new Set(), fix: false, test: true, denyAxioms: false, saved: null, text });
      print(out);
      return ok ? 0 : 1;
    }
    case "doctor": {
      const unknown = rest.find((a) => a.startsWith("-") && a !== "--text" && a !== "--json");
      if (unknown) fail(`unknown option ${unknown}\n\n${USAGE}`);
      const entries = codeFiles(rest.filter((a) => !a.startsWith("-")));
      const text = asText(rest);
      const { out } = await performHere({ ...load(entries), known: new Set(), fix: false, doctor: [...new Set(entries.map(keyFor))], denyAxioms: false, saved: null, text });
      console.log(out);
      return 0;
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

const start = async (): Promise<number> => {
  try {
    return await main(process.argv.slice(2));
  } catch (e) {
    if (!(e instanceof UsageError)) throw e;
    console.error(`nocap-ts: ${e.message}`);
    return 2;
  }
};

if (onBun && isMainThread) process.exit(await start());
// Output to a pipe may still be on its way, so Node is left to end by itself.
else if (isMainThread) process.exitCode = await start();
else if ("from" in (workerData as object)) {
  const { job, from } = workerData as { readonly job: Job; readonly from: number };
  await runLaws(job, from, (heard) => parentPort!.postMessage(heard));
} else parentPort!.postMessage(perform(workerData as Job));
