/-
The proof checker, transcribed from `src/kernel/proof.ts` and the end of
`src/kernel/check.ts`, and the settling of laws from `src/check.ts`.

Error messages are dropped: `none` is any failure. A `hole` fails, because the
model only decides "proved". What the TypeScript writes to `selfUses` and
`deps` is returned as a log.
-/
import TsProof.Terminate
namespace TsProof

inductive Fact where
  | hyp (name : String)
  | law (name : String) (args : List Term)
  deriving Repr, Inhabited

/-- The pattern of an arm: its case, the names it gives to fields, the name of its hypothesis. -/
structure PArm where
  tag : String
  binders : List (String × String)
  hyp : Option String
  deriving Repr, Inhabited

inductive Proof where
  | refl | hole | absurd | arith
  | rewrite (fact : Fact) (back : Bool) (next : Proof)
  | cases (scrut : Term) (arms : List PArm) (bodies : List Proof)
  | have_ (claim : Term) (by_ : Proof) (hyp : String) (next : Proof)
  deriving Repr, Inhabited

structure Ctx where
  vars : TVars
  hyps : List (String × Term)
  goal : Term
  /-- Per law parameter: the variables that still stand for it. -/
  same : List (List String)
  /-- Per law parameter: the variables that are smaller than it. -/
  small : List (List String)
  deriving Repr, Inhabited

/-- A use of a law: of the law being proved, with the parameters it shrinks, or of another. -/
inductive Use where
  | self (shrinks : List Nat)
  | dep (name : String)
  deriving Repr, Inhabited

abbrev Log := List Use

structure PEnv where
  prog : Prog
  laws : List Law
  self : String
  ord : List Lin → List C

def Ctx.names (c : Ctx) : List String := c.vars.map (·.1)

/-! ### Normalizing with a budget -/

def nfS (p : Prog) (scope : List String) (rs : Rules) (t : Term) (env : Env) (st : St) : Option (Term × St) :=
  match norm ⟨p, scope⟩ (st.fuel + 1) rs t env false st with
  | .ok t st => some (t, st)
  | _ => none

/-- A new normalizer: its counter for fresh names starts at zero. -/
def nf (p : Prog) (scope : List String) (rs : Rules) (t : Term) (fuel : Nat) : Option (Term × Nat) :=
  (nfS p scope rs t [] ⟨fuel, 0⟩).map fun r => (r.1, r.2.fuel)

/-! ### Hypotheses as rules -/

/-- The rules of the facts known so far, newest first. -/
def rulesFrom (facts : List (Option Term)) : Rules :=
  facts.foldl (fun rs f => match f with
    | some t => rulesFromFact t ++ rs
    | none => rs) []

/-- Re-reads each hypothesis in the light of all the others. -/
def sweep (p : Prog) (scope : List String) : List (Option Term) → List (Option Term × Term) → Nat → Option (List (Option Term) × Bool × Nat)
  | done, [], fuel => some (done, false, fuel)
  | done, (old, h) :: rest, fuel =>
    match nf p scope (rulesFrom (done ++ rest.map (·.1))) h fuel with
    | none => none
    | some (t, fuel) =>
      let same := match old with
        | some o => keyEq o t
        | none => false
      match sweep p scope (done ++ [if same then old else some t]) rest fuel with
      | none => none
      | some (r, changed, fuel) => some (r, !same || changed, fuel)

def sweeps (p : Prog) (scope : List String) (hyps : List Term) : Nat → List (Option Term) → Nat → Option (List (Option Term) × Nat)
  | 0, facts, fuel => some (facts, fuel)
  | n + 1, facts, fuel =>
    match sweep p scope [] (facts.zip hyps) fuel with
    | none => none
    | some (facts, changed, fuel) => if changed then sweeps p scope hyps n facts fuel else some (facts, fuel)

structure RuleSet where
  rules : Rules
  facts : List Term
  fuel : Nat

def RuleSet.absurd (r : RuleSet) : Bool := r.facts.any fun t => isB false t

/-- `rulesOf` -/
def rulesOf (E : PEnv) (c : Ctx) (fuel : Nat) : Option RuleSet :=
  let hyps := c.hyps.map (·.2)
  match sweeps E.prog c.names hyps 3 (hyps.map fun _ => none) fuel with
  | none => none
  | some (facts, fuel) => some ⟨rulesFrom facts, facts.filterMap id, fuel⟩

/-! ### Facts -/

def Ctx.env (E : PEnv) (c : Ctx) : TEnv := ⟨E.prog, c.vars, [], false⟩

def checkArgs (env : TEnv) : List Ty → List Term → Bool
  | [], [] => true
  | t :: ts, a :: as => check env a t && checkArgs env ts as
  | _, _ => false

def nfArgs (p : Prog) (scope : List String) (rs : Rules) : List Term → St → Option (List Term × St)
  | [], st => some ([], st)
  | a :: as, st => match nfS p scope rs a [] st with
    | none => none
    | some (a, st) => match nfArgs p scope rs as st with
      | none => none
      | some (as, st) => some (a :: as, st)

/-- What has to be shown for induction on an integer: the argument is non-negative and below the proof's own variable. -/
def belowGoal (a : Term) (y : String) : Term := .ite (.prim .le [.int 0, a]) (.prim .lt [a, .var y]) FALSE

/-- The parameters an inductive use shrinks, from parameter `i` on. -/
def selfArgs (E : PEnv) (c : Ctx) (r : RuleSet) : Nat → List (String × Ty) → List Term → St → Option (List Nat × St)
  | i, q :: ps, a :: as, st =>
    let self := if q.2 = .int then ((c.same[i]?).getD []).find? fun y => c.names.contains y else none
    match (match self with
      | none => some (false, st)
      | some y => (nfS E.prog c.names r.rules (belowGoal a y) [] st).map fun g => (decideArith E.ord r.facts g.1, g.2)) with
    | none => none
    | some (below, st) => match selfArgs E c r (i + 1) ps as st with
      | none => none
      | some (is, st) => some (if aliasOf ((c.small[i]?).getD []) a || below then i :: is else is, st)
  | _, _, _, st => some ([], st)

/-- `resolveFact`: the fact as it reads here, the rules in force, the fuel left. -/
def resolveFact (E : PEnv) (c : Ctx) (f : Fact) (fuel : Nat) : Option (Term × Rules × Nat × Log) :=
  match f with
  | .hyp n => match c.hyps.findIdx? (·.1 == n), rulesOf E c fuel with
    | some i, some r => match r.facts[i]? with
      | some t => if r.facts.length == c.hyps.length then some (t, r.rules, r.fuel, []) else none
      | none => none
    | _, _ => none
  | .law n args => match E.laws.find? (·.name == n) with
    | none => none
    | some l =>
      if checkArgs (c.env E) (l.params.map (·.2)) args then
        match rulesOf E c fuel with
        | none => none
        | some r => match nfArgs E.prog c.names r.rules args ⟨r.fuel, 0⟩ with
          | none => none
          | some (es, st) => match (if n == E.self then (selfArgs E c r 0 l.params args st).map fun u => (Use.self u.1, u.2) else some (.dep n, st)) with
            | none => none
            | some (use, st) => match nfS E.prog c.names r.rules l.body (bindEnv (l.params.map (·.1)) es []) st with
              | none => none
              | some (t, st) => some (t, r.rules, st.fuel, [use])
      else none

/-- Uses one conjunct of a fact in the goal. Returns how many places changed. -/
def useFact (back : Bool) (goal : Term) (c : Term) : Option (Term × Nat) :=
  match c with
  | .prim .eq [l, r] => some (if back then replaceAll goal r l else replaceAll goal l r)
  | .prim .not [a] => some (replaceAll goal a FALSE)
  | .ite p q (.bool true) =>
    let w := replaceAll goal (.ite p q (.bool true)) TRUE
    if w.2 > 0 then some w else none
  | c => some (replaceAll goal c TRUE)

def useFacts (back : Bool) : Term → List Term → Option (Term × Nat)
  | goal, [] => some (goal, 0)
  | goal, c :: cs => match useFact back goal c with
    | none => none
    | some (g, n) => match useFacts back g cs with
      | none => none
      | some (g, m) => some (g, n + m)

/-! ### Cases -/

structure Split where
  tag : String
  label : String
  fields : List (String × Ty)
  deriving Repr, Inhabited

/-- `splitsOf` -/
def splitsOf (p : Prog) : Ty → Option (List Split)
  | .bool => some [⟨"true", "true", []⟩, ⟨"false", "false", []⟩]
  | .data n args => match p.dataOf n with
    | none => none
    | some d => some (d.ctors.map fun k =>
      ⟨k.tag, if n == LIST then (if k.tag == "[]" then "nil" else "cons") else if k.tag == "" then "record" else k.tag, ctorFields d k args⟩)
  | _ => none

def freshField (taken : List String) (b : String) : Option String :=
  if !taken.contains b then some b else
  let rec go : Nat → Nat → Option String
    | 0, _ => none
    | g + 1, n =>
      let x := b ++ "'" ++ toString n
      if taken.contains x then go g (n + 1) else some x
  go (taken.length + 1) 1

/-- The name for one field: the one the pattern gives, if it is free, or a generated one. -/
def fieldName (used vars : List String) (binders : List (String × String)) (taken : List String) (f : String) : Option String :=
  match binders.find? (·.1 == f) with
  | some b => if (used ++ vars ++ taken).contains b.2 then none else some b.2
  | none => freshField (vars ++ taken) f

/-- Names for the fields of a case. `used` are the names that may not be chosen, `vars` those a generated name must avoid. -/
def fieldNames (used vars : List String) (binders : List (String × String)) : List String → List String → Option (List String)
  | _, [] => some []
  | taken, f :: fs =>
    match fieldName used vars binders taken f with
    | none => none
    | some x => match fieldNames used vars binders (x :: taken) fs with
      | none => none
      | some xs => some (x :: xs)

def forget (s names : List String) : List String := without s names

def caseValue (ty : Ty) (s : Split) (names : List String) : Term :=
  if ty = .bool then (if s.tag == "true" then TRUE else FALSE) else .ctor s.tag (s.fields.map (·.1)) (names.map .var)

def substHyps (m : Env) : List (String × Term) → Option (List (String × Term))
  | [] => some []
  | h :: hs => match subst h.2 m, substHyps m hs with
    | some t, some r => some ((h.1, t) :: r)
    | _, _ => none

/-- The context of an arm when a variable is split: the case takes its place. -/
def varCtx (c : Ctx) (x : String) (s : Split) (names : List String) (value : Term) : Option Ctx :=
  let m : Env := [(x, value)]
  match substHyps m c.hyps, subst c.goal m with
  | some hyps, some goal => some {
      vars := (names.zip (s.fields.map (·.2))).reverse ++ c.vars.filter (·.1 != x)
      hyps, goal
      same := c.same.map fun l => forget l (x :: names)
      small := (c.same.zip c.small).map fun l =>
        if l.1.contains x || l.2.contains x then forget l.2 [x] ++ names else forget l.2 (x :: names) }
  | _, _ => none

/-- The context of an arm when a term is split: the case is a hypothesis. -/
def termCtx (c : Ctx) (ty : Ty) (t : Term) (s : Split) (names : List String) (value : Term) (hyp : String) : Ctx :=
  let h := if ty = .bool then (if s.tag == "true" then t else .prim .not [t]) else .prim .eq [t, value]
  { vars := (names.zip (s.fields.map (·.2))).reverse ++ c.vars
    hyps := c.hyps ++ [(hyp, h)]
    goal := c.goal
    same := c.same.map fun l => forget l names
    small := c.small.map fun l => forget l names }

/-- The variable a split term is, if it is one. -/
def asVar (c : Ctx) : Term → Option String
  | .var x => if c.names.contains x then some x else none
  | _ => none

def armCtx (c : Ctx) (ty : Ty) (t : Term) (splits : List Split) (a : PArm) : Option Ctx :=
  match splits.find? (·.label == a.tag) with
  | none => none
  | some s =>
    if !(a.binders.all fun b => (s.fields.map (·.1)).contains b.1) then none else
    match fieldNames (c.hyps.map (·.1)) c.names a.binders [] (s.fields.map (·.1)) with
    | none => none
    | some names =>
      let value := caseValue ty s names
      match asVar c t with
      | some x => if a.hyp.isSome then none else varCtx c x s names value
      | none =>
        match (match a.hyp with
          | some h => if (c.hyps.map (·.1) ++ c.names ++ names).contains h then none else some h
          | none => freshField (c.names ++ names ++ c.hyps.map (·.1)) "_h") with
        | none => none
        | some h => some (termCtx c ty t s names value h)

/-! ### The rules -/

mutual
/-- `checkProof`: the fuel left and the laws used, if the proof is accepted. -/
def checkProof (E : PEnv) : Proof → Ctx → Nat → Option (Nat × Log)
  | .hole, _, _ => none
  | .refl, c, fuel => match rulesOf E c fuel with
    | none => none
    | some r => match nf E.prog c.names r.rules c.goal r.fuel with
      | some (g, fuel) => if isB true g then some (fuel, []) else none
      | none => none
  | .absurd, c, fuel => match rulesOf E c fuel with
    | none => none
    | some r => if r.absurd then some (r.fuel, []) else none
  | .arith, c, fuel => match rulesOf E c fuel with
    | none => none
    | some r => match nf E.prog c.names r.rules c.goal r.fuel with
      | some (g, fuel) => if isB true g || decideArith E.ord r.facts g then some (fuel, []) else none
      | none => none
  | .rewrite f back next, c, fuel => match resolveFact E c f fuel with
    | none => none
    | some (fact, rules, fuel, log) =>
      if isB true fact || isB false fact then none else
      match nf E.prog c.names rules c.goal fuel with
      | none => none
      | some (g, fuel) =>
        if isB true g then none else
        match useFacts back g (conjs fact) with
        | none => none
        | some (g', n) =>
          if n = 0 then none else
          match checkProof E next { c with goal := g' } fuel with
          | none => none
          | some (fuel, log') => some (fuel, log ++ log')
  | .have_ claim by_ hyp next, c, fuel =>
    if !check (c.env E) claim .bool then none else
    if (c.hyps.map (·.1) ++ c.names).contains hyp then none else
    match checkProof E by_ { c with goal := claim } fuel with
    | none => none
    | some (fuel, log) => match checkProof E next { c with hyps := c.hyps ++ [(hyp, claim)] } fuel with
      | none => none
      | some (fuel, log') => some (fuel, log ++ log')
  | .cases scrut arms bodies, c, fuel =>
    match synth (c.env E) scrut with
    | none => none
    | some ty => match splitsOf E.prog ty, rulesOf E c fuel with
      | some splits, some r => match nf E.prog c.names r.rules scrut r.fuel with
        | none => none
        | some (t, fuel) =>
          if isVal t || ((asVar c t).isNone && hasFn ty) || arms.length != bodies.length ||
            !(splits.all fun s => (arms.filter (·.tag == s.label)).length == 1) then none
          else checkArmsP E c ty t splits arms bodies fuel
      | _, _ => none
def checkArmsP (E : PEnv) (c : Ctx) (ty : Ty) (t : Term) (splits : List Split) : List PArm → List Proof → Nat → Option (Nat × Log)
  | a :: as, b :: bs, fuel => match armCtx c ty t splits a with
    | none => none
    | some c' => match checkProof E b c' fuel with
      | none => none
      | some (fuel, log) => match checkArmsP E c ty t splits as bs fuel with
        | none => none
        | some (fuel, log') => some (fuel, log ++ log')
  | _, _, fuel => some (fuel, [])
end

/-! ### Laws -/

def FUEL := 2000000

def initialCtx (l : Law) (names : List String) : Option Ctx :=
  match subst l.body (bindEnv (l.params.map (·.1)) (names.map .var) []) with
  | none => none
  | some goal => some { vars := (names.zip (l.params.map (·.2))).reverse, hyps := [], goal, same := names.map fun n => [n], small := names.map fun _ => [] }

def Use.deps : Log → List String := fun l => l.filterMap fun u => match u with
  | .dep n => some n
  | _ => none
def Use.selfs : Log → List (List Nat) := fun l => l.filterMap fun u => match u with
  | .self s => some s
  | _ => none

/-- A proof may name fewer parameters than the law has; the rest keep the law's own names, or get a number. -/
def padNames (names : List String) (ps : List (String × Ty)) : Option (List String) :=
  (ps.drop names.length).foldl (fun taken q => taken.bind fun taken =>
    let rec go : Nat → Nat → Option String
      | 0, _ => none
      | g + 1, n => if taken.contains (q.1 ++ toString n) then go g (n + 1) else some (q.1 ++ toString n)
    (if taken.contains q.1 then go (taken.length + 1) 2 else some q.1).map fun x => taken ++ [x]) (some names)

/-- The other laws the proof relies on, if it is accepted. -/
def checkNamed (p : Prog) (laws : List Law) (ord : List Lin → List C) (l : Law) (names : List String) (pf : Proof) : Option (List String) :=
  if names.length != l.params.length || !nodupB names then none else
  match initialCtx l names with
  | none => none
  | some c => match checkProof ⟨p, laws, l.name, ord⟩ pf c FUEL with
    | none => none
    | some (_, log) =>
      let uses := Use.selfs log
      if uses.isEmpty || (List.range names.length).any fun i => uses.all fun u => u.contains i then some (Use.deps log) else none

/-- `checkLawProof` -/
def checkLawProof (p : Prog) (laws : List Law) (ord : List Lin → List C) (l : Law) (names : List String) (pf : Proof) : Option (List String) :=
  (padNames names l.params).bind fun names => checkNamed p laws ord l names pf

/-- The proof given for a law, with the names it gives to the law's parameters. -/
structure Entry where
  law : String
  names : List String
  proof : Proof
  deriving Repr, Inhabited

/-- The laws whose proofs are accepted, with what they rely on. Proofs may use axioms like laws. -/
def accepted (p : Prog) (laws axioms : List Law) (ord : List Lin → List C) (es : List Entry) : List (String × List String) :=
  es.filterMap fun e => match laws.find? (·.name == e.law) with
    | some l => if checkLaw p l then (checkLawProof p (laws ++ axioms) ord l e.names e.proof).map fun d => (e.law, d) else none
    | none => none

/-- What a law and the axioms it rests on are recorded as. -/
abbrev Settled := List (String × List String)

/-- The axioms these laws rest on, if all of them are settled. -/
def restsOn (done : Settled) : List String → Option (List String)
  | [] => some []
  | d :: ds => match done.find? (·.1 == d), restsOn done ds with
    | some e, some r => some (e.2 ++ r)
    | _, _ => none

/-- A law is proved when its proof is accepted and every law it relies on was proved before it. -/
def settle (acc : List (String × List String)) : Nat → Settled → Settled
  | 0, done => done
  | g + 1, done => settle acc g (done ++ acc.filterMap fun a =>
      if done.any (·.1 == a.1) then none else (restsOn done a.2).map fun r => (a.1, r.eraseDups))

/--
The names of the laws that are proved, each with the axioms its proof rests
on, directly or through other laws. A law whose statement is not well typed is
left out from the start: the TypeScript lets a proof name it, and then does
not count that proof either. The TypeScript also looks for counterexamples to
axioms, and does not count proofs that rest on one it finds false.
-/
def verify (p : Prog) (laws axioms : List Law) (ord : List Lin → List C) (es : List Entry) : Settled :=
  let axioms := axioms.filter (checkLaw p)
  if checkProg p ord && nodupB ((laws ++ axioms).map (·.name)) then
    (settle (accepted p (laws.filter (checkLaw p)) axioms ord es) es.length (axioms.map fun a => (a.name, [a.name]))).filter fun r => laws.any (·.name == r.1)
  else []

end TsProof
