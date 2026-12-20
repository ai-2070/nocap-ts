// Which file Node loads for an import. Bun answers this itself; Node does not
// let a program ask on behalf of another file, so its rules are written out
// here. The result decides which source is verified, so whatever is not
// certain is refused: the import then leads nowhere, and laws about it are
// unsupported.
//
// Paths are absolute and use `/`. The file system is passed in.

export type Disk = {
  readonly isFile: (path: string) => boolean;
  readonly isFolder: (path: string) => boolean;
  readonly read: (path: string) => string;
  /** Follows links. Node names a module by where it really is. */
  readonly real: (path: string) => string;
  readonly isBuiltin: (name: string) => boolean;
};

/**
 * A package that ships compiled JavaScript names its TypeScript source under
 * this condition. That the two agree is up to the package.
 */
const SOURCE = "nocap-ts";
const CONDITIONS = new Set([SOURCE, "node", "import", "module-sync", "node-addons", "default"]);

type Json = null | boolean | number | string | readonly Json[] | { readonly [key: string]: Json };

const parent = (path: string): string => path.slice(0, Math.max(0, path.lastIndexOf("/")));

const join = (folder: string, path: string): string => {
  const parts = folder.split("/");
  for (const part of path.split("/")) {
    if (part === "..") {
      if (parts.length > 1) parts.pop();
    } else if (part !== "." && part !== "") parts.push(part);
  }
  return parts.join("/");
};

/** An import is a URL to Node: in these, `%`, `?`, `#` and `\` do not mean themselves. */
const isPlain = (path: string): boolean => !/[%?#\\]/.test(path);

const isObject = (x: Json | undefined): x is { readonly [key: string]: Json } => typeof x === "object" && x !== null && !Array.isArray(x);

type Target = { readonly path: string; readonly source: boolean };

/** Follows the conditions of one `exports` entry. `undefined` goes on to the next one, `null` stops. */
const follow = (target: Json, star: string | null, source: boolean): Target | null | undefined => {
  if (typeof target === "string") {
    if (!target.startsWith("./") || target.split("/").some((part, i) => (i > 0 && (part === "." || part === "..")) || part === "node_modules")) return null;
    return { path: star === null ? target : target.replaceAll("*", () => star), source };
  }
  if (!isObject(target)) return null;
  for (const [condition, inner] of Object.entries(target)) {
    if (!CONDITIONS.has(condition)) continue;
    const found = follow(inner, star, source || condition === SOURCE);
    if (found !== undefined) return found;
  }
  return undefined;
};

/** Finds a subpath such as `.` or `./list.ts` in a package's `exports`. */
const exported = (exports: Json, subpath: string): Target | null => {
  const isMap = isObject(exports) && Object.keys(exports).some((key) => key.startsWith("."));
  if (!isMap) return subpath === "." ? (follow(exports, null, false) ?? null) : null;
  if (Object.hasOwn(exports, subpath) && !subpath.includes("*")) return follow(exports[subpath]!, null, false) ?? null;
  // Of the patterns that fit, the one with the longest text before its `*`.
  const fits = Object.keys(exports)
    .filter((key) => key.split("*").length === 2)
    .map((key) => ({ key, head: key.slice(0, key.indexOf("*")), tail: key.slice(key.indexOf("*") + 1) }))
    .filter(({ head, tail }) => subpath.startsWith(head) && subpath.endsWith(tail) && subpath.length > head.length + tail.length)
    .sort((a, b) => b.head.length - a.head.length || b.key.length - a.key.length);
  const best = fits[0];
  if (!best) return null;
  const star = subpath.slice(best.head.length, subpath.length - best.tail.length);
  if (star.split("/").some((part) => part === "." || part === ".." || part === "node_modules")) return null;
  return follow(exports[best.key]!, star, false) ?? null;
};

/** The file that Node loads when `importer` imports `spec`, or null when it loads none or that is not certain. */
export const resolveForNode = (disk: Disk, spec: string, importer: string): string | null => {
  if (!isPlain(spec) || disk.isBuiltin(spec)) return null;
  const file = (path: string): string | null => (disk.isFile(path) ? disk.real(path) : null);
  // No extension is added and no `index` is looked for.
  if (/^\.\.?\//.test(spec)) return /(^|\/)\.{0,2}$/.test(spec) ? null : file(join(parent(importer), spec));

  const name = /^(?:@[^/]+\/)?[^/@.][^/]*/.exec(spec)?.[0];
  if (name === undefined) return null;
  const subpath = `.${spec.slice(name.length)}`;
  if (subpath !== "." && !subpath.startsWith("./")) return null;

  const manifest = (folder: string): { readonly [key: string]: Json } | null => {
    if (!disk.isFile(`${folder}/package.json`)) return null;
    try {
      const read: Json = JSON.parse(disk.read(`${folder}/package.json`));
      return isObject(read) ? read : null;
    } catch {
      return null;
    }
  };
  const inPackage = (folder: string, json: { readonly [key: string]: Json } | null): string | null => {
    const exports = json?.["exports"];
    let target: Target | null;
    if (exports !== undefined && exports !== null) target = exported(exports, subpath);
    else {
      const main = json?.["main"];
      const path = subpath !== "." ? subpath : typeof main === "string" ? main : "./index.js";
      target = { path, source: false };
    }
    const found = target && file(join(folder, target.path));
    // Node does not read TypeScript under `node_modules`.
    return found && found.endsWith(".ts") && found.includes("/node_modules/") && !target!.source ? null : found;
  };

  // A package may import itself by name, if it has `exports`.
  for (let folder = parent(importer); folder && !folder.endsWith("/node_modules"); folder = parent(folder)) {
    if (!disk.isFile(`${folder}/package.json`)) continue;
    const json = manifest(folder);
    if (json?.["name"] === name && json["exports"] !== undefined && json["exports"] !== null) return inPackage(folder, json);
    break;
  }
  for (let folder = parent(importer); ; folder = parent(folder)) {
    const candidate = `${folder}/node_modules/${name}`;
    if (disk.isFolder(candidate)) return inPackage(candidate, manifest(candidate));
    if (!folder) return null;
  }
};
