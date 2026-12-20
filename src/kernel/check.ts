// The kernel's entry points. Each is a pure function from declarations to
// failures; nothing here reads a clock, a file or a cache.

import { KernelFail, failure, type Failure } from "./fail.ts";
import { FUEL, OutOfFuel, type Budget } from "./norm.ts";
import { initialCtx, runProof, type Proof, type ProofEnv, type ProofFailure, type ProofResult } from "./proof.ts";
import { show, shortName } from "./show.ts";
import { checkTermination, decreasing } from "./terminate.ts";
import { refsOf, type LawDecl, type Program, type Span } from "./term.ts";
import { checkData, checkDef, checkLawStatement } from "./types.ts";

const guard = (run: () => void): Failure | null => {
  try {
    run();
    return null;
  } catch (e) {
    if (e instanceof KernelFail) return e.failure;
    if (e instanceof OutOfFuel) return failure("P0900", undefined, "evaluation ran out of fuel");
    throw e;
  }
};

/** Type-checks and termination-checks every declaration. Keyed by name. */
export const checkProgram = (prog: Program): ReadonlyMap<string, Failure> => {
  const out = new Map<string, Failure>();
  for (const decl of prog.datas.values()) {
    const f = guard(() => checkData(prog, decl));
    if (f) out.set(decl.name, f);
  }
  for (const def of prog.defs.values()) {
    const f = guard(() => checkDef(prog, def)) ?? guard(() => checkTermination(prog, def));
    if (f) out.set(def.name, f);
  }
  return out;
};

/**
 * The part of a program that proofs may rely on. Declarations that fail are
 * taken out, and what is left is checked again, until nothing fails: a
 * declaration that mentions a rejected one is rejected with it. Statements and
 * proofs are checked against `prog`, in which every declaration is sound.
 */
export const admit = (prog: Program): { readonly prog: Program; readonly broken: ReadonlyMap<string, Failure> } => {
  const broken = new Map<string, Failure>();
  for (let p = prog; ; ) {
    const failed = checkProgram(p);
    if (failed.size === 0) return { prog: p, broken };
    for (const [name, f] of failed) broken.set(name, f);
    const kept = <T>(decls: ReadonlyMap<string, T>): ReadonlyMap<string, T> => new Map([...decls].filter(([name]) => !failed.has(name)));
    p = { datas: kept(p.datas), defs: kept(p.defs) };
  }
};

/** Every definition a term depends on, directly or through other definitions. */
export const closureOf = (prog: Program, roots: Iterable<string>): ReadonlySet<string> => {
  const seen = new Set<string>();
  const stack = [...roots];
  while (stack.length) {
    const name = stack.pop()!;
    if (seen.has(name)) continue;
    seen.add(name);
    const def = prog.defs.get(name);
    if (def) for (const next of refsOf(def.body)) stack.push(next);
  }
  return seen;
};

/** Is the statement a well-typed boolean over sound definitions? `prog` and `broken` come from `admit`. */
export const checkStatement = (prog: Program, broken: ReadonlyMap<string, Failure>, law: LawDecl): Failure | null => {
  for (const name of refsOf(law.body)) {
    const f = broken.get(name);
    if (f)
      return failure("L0201", law.at, `law \`${shortName(law.name)}\` mentions \`${shortName(name)}\`, which is outside the verifiable subset`, {
        label: "a law may only mention definitions that pass the subset gate",
        notes: [{ label: "because", text: `${f.code}: ${f.title}` }],
      });
  }
  return guard(() => checkLawStatement(prog, law));
};

/**
 * Checks `proof` against `law`, over a program that came from `admit`. `names` are the names the proof gives to the
 * law's parameters. Other laws are taken as true here; the caller decides
 * whether they are.
 */
export const checkLawProof = (
  prog: Program,
  laws: ReadonlyMap<string, LawDecl>,
  law: LawDecl,
  names: readonly string[],
  proof: Proof,
  at: Span | undefined,
): ProofResult => {
  // A proof may name fewer parameters than the law has; the rest keep the law's own names.
  if (names.length < law.params.length) {
    const taken = new Set(names);
    names = [...names, ...law.params.slice(names.length).map((p) => {
      let name = p.name;
      for (let i = 2; taken.has(name); i++) name = `${p.name}${i}`;
      taken.add(name);
      return name;
    })];
  }
  if (names.length !== law.params.length)
    return {
      errors: [
        failure("P0101", at, `law \`${shortName(law.name)}\` has ${law.params.length} parameter(s), but the proof names ${names.length}`, {
          label: "the proof's parameters stand for the law's, in order; it may name fewer, never more",
          notes: [{ label: "law", text: `(${law.params.map((p) => p.name).join(", ")}) => ${show(law.body)}` }],
        }),
      ],
      holes: [],
      deps: [],
    };
  if (new Set(names).size !== names.length)
    return { errors: [failure("P0102", at, "the proof gives two parameters the same name")], holes: [], deps: [] };

  const budget: Budget = { fuel: FUEL };
  const E: ProofEnv = { prog, laws, self: law.name, budget, holes: [], selfUses: [], deps: new Set() };
  const error = runProof(E, initialCtx(law, names), proof);
  const errors: ProofFailure[] = error ? [error] : [];

  if (!error && E.selfUses.length && decreasing(E.selfUses, names.length).length === 0) {
    const bad = E.selfUses.find((u) => u.candidates.length === 0) ?? E.selfUses[0]!;
    errors.push(
      failure("P0401", bad.at, "this inductive use of the law is not on a smaller argument", {
        label: "a law may be used inside its own proof only on a structurally smaller value",
        notes: [{ label: "use", text: `${shortName(law.name)}(${bad.args.map((a) => show(a)).join(", ")})` }],
        help: [
          "pass a variable that a `cases` on one of the proof's parameters brought into scope",
          "or, for a bigint parameter `n`, an argument that the facts in scope show is non-negative and below `n`: split on `n <= 0n` first",
          "every inductive use must shrink the same parameter",
        ],
      }),
    );
  }
  return { errors, holes: E.holes, deps: [...E.deps].sort() };
};
