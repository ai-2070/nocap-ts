// Elaboration of proof files: the expression after `prove(law, ...)` becomes
// a kernel proof term. Nothing here is executed.

import type { Proof, ProofArm, FactRef } from "../kernel/proof.ts";
import { CONS, LIST, LIST_DECL, NIL, isLiteralTag, literalTag, plainTag, type LawDecl, type Span, type Type } from "../kernel/term.ts";
import { ctorFields } from "../kernel/types.ts";
import { MAX_PROOF_NESTING, Reject, reject, tooDeep, type Expr } from "./ast.ts";
import { API_NAMES, bind, isLiteralType, isMaybe, type ProofSource, type Scope, type World } from "./elaborate.ts";

const FORMS = "`refl`, `auto`, `arith`, `absurd`, `hole()`, `rewrite(fact, proof)`, `rewriteBack(fact, proof)`, `cases(value, { ... })`, `have(claim, proof, (h) => proof)`";

/**
 * `autos` are the places of the holes that were written as `auto`. The kernel has
 * no such step: to it they are goals without a proof until one is put there.
 */
export const elaborateProof = (world: World, src: ProofSource, law: LawDecl): { readonly names: readonly string[]; readonly proof: Proof; readonly autos: readonly Span[] } => {
  const file = src.file;
  if (src.body.k !== "arrow")
    return reject("L0301", src.body.at, "the second argument of `prove` is the proof, as an arrow function", "its parameters stand for the law's, in order", [
      `write \`prove(law, (${law.params.map((p) => p.name).join(", ")}) => hole())\``,
    ]);
  let sc: Scope = new Map();
  const names = src.body.params.map((p, i) => {
    if (p.pattern) return reject("L0301", p.at, "a proof names each of the law's parameters with a plain name");
    const type = law.params[i]?.type;
    sc = bind(sc, p.name, type ? { type } : {});
    return p.name;
  });
  if (Array.isArray(src.body.body)) return reject("L0301", src.body.at, "a proof is one expression, not a block", "there are no statements in a proof", ["write `(x) => cases(x, { ... })`"]);

  let unnamed = 0;

  /** The tag of the case that an arm is named after. Strings, `null` and `undefined` are written as they are. */
  const tagOf = (type: Type | undefined, label: string): string => caseNamed(type, label) ?? valueTag(type, label);
  /** The tag of the case of a union of objects whose own field, `kind` for one, holds what the arm is called. */
  const caseNamed = (type: Type | undefined, label: string): string | undefined =>
    type?.k === "data" && type.name !== LIST && !isLiteralType(type) && !isMaybe(type) ? world.datas.get(type.name)?.ctors.find((c) => c.tag !== "" && !isLiteralTag(c.tag) && plainTag(c.tag) === label)?.tag : undefined;
  const valueTag = (type: Type | undefined, label: string): string =>
    isLiteralType(type) ? literalTag(label) : isMaybe(type) && label === "some" ? `${type.name}.some` : isMaybe(type) && `?${label}` === type.name ? type.name : label;

  /** The types of the fields of one case of a value of this type. */
  const fieldTypes = (type: Type | undefined, label: string): ReadonlyMap<string, Type> => {
    if (type?.k !== "data") return new Map();
    const decl = type.name === LIST ? LIST_DECL : world.datas.get(type.name);
    const tag = type.name === LIST ? (label === "nil" ? NIL : CONS) : label === "record" ? "" : tagOf(type, label);
    const ctor = decl?.ctors.find((c) => c.tag === tag);
    return new Map(decl && ctor ? ctorFields(decl, ctor, type.args).map((f) => [f.name, f.type] as const) : []);
  };

  const fact = (e: Expr, scope: Scope, hyps: ReadonlySet<string>): FactRef => {
    if (e.k === "id" && hyps.has(e.name)) return { k: "hyp", name: e.name, at: e.at };
    if (e.k === "call") {
      const key = world.lawRef(file, e.fn);
      const takes = key === null ? [] : world.lawParams(key);
      const own = takes.filter((_, i) => !world.hidden(key!, i)).length;
      // The kernel counts the opaque functions too, which the proof does not write.
      if (key !== null && own < takes.length && e.args.length !== own) return reject("P0303", e.at, `this law takes ${own} argument(s), found ${e.args.length}`);
      if (key !== null) return { k: "law", name: key, args: e.args.map((a, i) => world.expr(file, a, scope, world.lawParams(key)[i])), at: e.at };
    }
    if (world.lawRef(file, e) !== null)
      return reject("L0302", e.at, "a law becomes a fact when it is called", "its arguments say which instance is meant", ["write `laws.name(x, y)`"]);
    return reject("L0302", e.at, "this is not a fact", "a fact is a hypothesis in scope or a law called with arguments", [
      "hypotheses are the `h` parameters of `cases` arms and of `have`",
      "laws are used as `laws.name(args)`",
    ]);
  };

  const autos: Span[] = [];
  let nesting = 0;
  const proof = (e: Expr, scope: Scope, hyps: ReadonlySet<string>): Proof => {
    if (++nesting > MAX_PROOF_NESTING) throw new Reject(tooDeep(src.at, MAX_PROOF_NESTING));
    const out = step(e, scope, hyps);
    nesting--;
    return out;
  };

  const step = (e: Expr, scope: Scope, hyps: ReadonlySet<string>): Proof => {
    const name = world.api(file, e.k === "call" ? e.fn : e);
    if (e.k !== "call" && (name === "refl" || name === "absurd" || name === "arith" || name === "hole")) return { k: name, at: e.at };
    if (e.k !== "call" && name === "auto") {
      autos.push(e.at);
      return { k: "hole", at: e.at };
    }
    if (e.k === "call" && name !== null) {
      const arity = (n: number, shape: string): void => {
        if (e.args.length !== n) reject("L0303", e.at, `\`${name}\` takes ${n} argument(s), found ${e.args.length}`, undefined, [`write \`${shape}\``]);
      };
      switch (name) {
        case "hole":
          arity(0, "hole()");
          return { k: "hole", at: e.at };
        case "refl":
        case "auto":
        case "absurd":
        case "arith":
          return reject("L0303", e.at, `\`${name}\` is a proof by itself, not a function`, undefined, [`write \`${name}\` without parentheses`]);
        case "rewrite":
        case "rewriteBack":
          arity(2, `${name}(fact, proof)`);
          return { k: "rewrite", fact: fact(e.args[0]!, scope, hyps), back: name === "rewriteBack", then: proof(e.args[1]!, scope, hyps), at: e.at };
        case "have": {
          arity(3, "have(claim, proof, (h) => proof)");
          const then = e.args[2]!;
          if (then.k !== "arrow" || then.params.length > 1 || then.params[0]?.pattern || Array.isArray(then.body))
            return reject("L0303", then.at, "the third argument of `have` names the new fact and continues the proof", undefined, ["write `(h) => proof`"]);
          // An unnamed fact still takes part in evaluation; it only cannot be referred to.
          const hyp = then.params[0]?.name ?? `_have${++unnamed}`;
          return {
            k: "have",
            claim: world.expr(file, e.args[0]!, scope),
            by: proof(e.args[1]!, scope, hyps),
            hyp,
            then: proof(then.body as Expr, scope, new Set([...hyps, hyp])),
            at: e.at,
          };
        }
        case "cases": {
          arity(2, "cases(value, { name: (fields, h) => proof, ... })");
          const table = e.args[1]!;
          if (table.k !== "object") return reject("L0303", table.at, "the second argument of `cases` lists one arm per case", undefined, ["write `{ zero: () => proof, succ: ({ pred }) => proof }`"]);
          const type = world.typeOf(file, e.args[0]!, scope);
          const arms: ProofArm[] = table.props.map((prop) => {
            const arm = prop.value;
            if (arm.k !== "arrow" || Array.isArray(arm.body) || arm.params.length > 2)
              return reject("L0303", prop.value.at, `the arm \`${prop.name}\` must be an arrow function returning a proof`, undefined, [`write \`${prop.name}: (fields, h) => proof\``]);
            const [first, second] = arm.params;
            const boolean = prop.name === "true" || prop.name === "false";
            let inner = scope;
            let binders: (readonly [string, string])[] = [];
            let hyp: string | undefined;
            let whole: string | undefined;
            if (first?.pattern) {
              binders = first.pattern.map((b) => [b.field, b.name] as const);
              // The fields of a split variable keep their types, so that operators on them resolve.
              const fields = fieldTypes(type, prop.name);
              for (const b of first.pattern) {
                const type = fields.get(b.field);
                inner = bind(inner, b.name, type ? { type } : {});
              }
              hyp = second?.name;
            } else if (first) {
              if (boolean && !second) hyp = first.name;
              else whole = first.name;
            }
            if (second?.pattern) return reject("L0303", second.at, "the second parameter of an arm names the hypothesis", undefined, ["write a plain name such as `h`"]);
            return {
              tag: tagOf(type, prop.name),
              binders,
              ...(hyp !== undefined ? { hyp } : {}),
              ...(whole !== undefined ? { whole } : {}),
              body: proof(arm.body as Expr, inner, hyp !== undefined ? new Set([...hyps, hyp]) : hyps),
              at: prop.at,
            };
          });
          return { k: "cases", scrut: world.expr(file, e.args[0]!, scope), arms, at: e.at };
        }
        default:
          break;
      }
    }
    const head = e.k === "call" ? e.fn : e;
    if (head.k === "id" && API_NAMES.has(head.name) && !scope.has(head.name))
      return reject("L0304", head.at, `\`${head.name}\` is not imported`, "proof forms come from nocap-ts", [`add \`${head.name}\` to this file's import from nocap-ts`]);
    return reject("L0301", e.at, "this is not a proof", "a proof is built only from the proof forms", [`the forms are ${FORMS}`]);
  };

  return { names, proof: world.lifted(law, proof(src.body.body as Expr, sc, new Set())), autos };
};
