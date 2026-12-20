/-
The type checker and the termination checker, transcribed from
`src/kernel/types.ts` and `src/kernel/terminate.ts`.

Differences from the TypeScript: error messages are dropped (`none` and
`false` are rejections); recursion between checking and synthesis is bounded by
a counter that starts above the size of the term; the order of definitions is
found by peeling off those whose references are settled instead of by searching
for cycles, and decides the same thing for a whole program.
-/
import TsProof.Norm
namespace TsProof

/-! ### Types -/

mutual
def substTy (b : String → Option Ty) : Ty → Ty
  | .int => .int
  | .bool => .bool
  | .str => .str
  | .never => .never
  | .tvar n => (b n).getD (.tvar n)
  | .data n as => .data n (substTyL b as)
  | .fn ps r => .fn (substTyL b ps) (substTy b r)
def substTyL (b : String → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => substTy b t :: substTyL b ts
end

mutual
def assignable : Ty → Ty → Bool
  | .never, _ => true
  | .int, .int | .bool, .bool | .str, .str => true
  | .tvar a, .tvar b => a == b
  | .data n as, .data m bs => n == m && assignL as bs
  | .fn ps r, .fn qs s => assignL qs ps && assignable r s
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
/-- Pairwise, and of equal length. -/
def assignL : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => assignable a b && assignL as bs
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
end

def join (a b : Ty) : Option Ty := if assignable a b then some b else if assignable b a then some a else none

mutual
/-- Does the type mention one of these parameters? -/
def mentions (ns : List String) : Ty → Bool
  | .tvar n => ns.contains n
  | .data _ as => mentionsL ns as
  | .fn ps r => mentionsL ns ps || mentions ns r
  | _ => false
def mentionsL (ns : List String) : List Ty → Bool
  | [] => false
  | t :: ts => mentions ns t || mentionsL ns ts
end

mutual
def hasFn : Ty → Bool
  | .fn _ _ => true
  | .data _ as => hasFnL as
  | _ => false
def hasFnL : List Ty → Bool
  | [] => false
  | t :: ts => hasFn t || hasFnL ts
end

mutual
def hasTvar : Ty → Bool
  | .tvar _ => true
  | .data _ as => hasTvarL as
  | .fn ps r => hasTvarL ps || hasTvar r
  | _ => false
def hasTvarL : List Ty → Bool
  | [] => false
  | t :: ts => hasTvar t || hasTvarL ts
end

abbrev TVars := List (String × Ty)
def tyOf (vs : TVars) (x : String) : Option Ty := (vs.find? (·.1 == x)).map (·.2)

mutual
/-- `matchType`: what the parameters must be for the pattern to cover the type. Only a guess: the result is checked. -/
def matchTy (ps : List String) : Ty → Ty → TVars → TVars
  | _, .never, b => b
  | .tvar n, a, b =>
    if ps.contains n then
      match tyOf b n with
      | some prev => (n, (join prev a).getD prev) :: b
      | none => (n, a) :: b
    else b
  | .data n as, .data m bs, b => if n == m then matchTyL ps as bs b else b
  | .fn qs r, .fn us s, b => if qs.length == us.length then matchTy ps r s (matchTyL ps qs us b) else b
  | _, _, b => b
def matchTyL (ps : List String) : List Ty → List Ty → TVars → TVars
  | a :: as, x :: xs, b => matchTyL ps as xs (matchTy ps a x b)
  | _, _, b => b
end

structure TEnv where
  prog : Prog
  vars : TVars
  tvars : List String
  compares : Bool

mutual
/-- `wfType` -/
def wfTy (p : Prog) (tv : List String) : Ty → Bool
  | .tvar n => tv.contains n
  | .data n as => (match p.dataOf n with
    | some d => d.tparams.length == as.length
    | none => false) && wfTyL p tv as
  | .fn ps r => wfTyL p tv ps && wfTy p tv r
  | _ => true
def wfTyL (p : Prog) (tv : List String) : List Ty → Bool
  | [] => true
  | t :: ts => wfTy p tv t && wfTyL p tv ts
end

/-- `instantiate` -/
def bindOf (tps : List String) (args : List Ty) (n : String) : Option Ty := (idx n tps).map fun i => (args[i]?).getD .never

def ctorFields (d : Data) (c : Ctor) (args : List Ty) : List (String × Ty) := c.fields.map fun f => (f.1, substTy (bindOf d.tparams args) f.2)

mutual
def hasEq : Term → Bool
  | .ctor _ _ as => hasEqL as
  | .lam _ b => hasEq b
  | .app f as => hasEq f || hasEqL as
  | .prim o as => o == .eq || o == .eqPrim || hasEqL as
  | .ite c a b => hasEq c || hasEq a || hasEq b
  | .mtch s _ bs => hasEq s || hasEqL bs
  | .lett _ _ v b => hasEq v || hasEq b
  | _ => false
def hasEqL : List Term → Bool
  | [] => false
  | t :: ts => hasEq t || hasEqL ts
end

mutual
def refsOf : Term → List String
  | .ref f => [f]
  | .ctor _ _ as => refsOfL as
  | .lam _ b => refsOf b
  | .app f as => refsOf f ++ refsOfL as
  | .prim _ as => refsOfL as
  | .ite c a b => refsOf c ++ refsOf a ++ refsOf b
  | .mtch s _ bs => refsOf s ++ refsOfL bs
  | .lett _ _ v b => refsOf v ++ refsOf b
  | _ => []
def refsOfL : List Term → List String
  | [] => []
  | t :: ts => refsOf t ++ refsOfL ts
end

/-- `comparesGenerics`, with a bound on the number of definitions looked at. Soundness does not depend on it. -/
def comparesG (p : Prog) : Nat → List String → List String → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | g + 1, seen, f :: stack =>
    if seen.contains f then comparesG p g seen stack else
    match p.defOf f with
    | none => comparesG p g (f :: seen) stack
    | some d =>
      if d.tparams.isEmpty then comparesG p g (f :: seen) stack
      else if hasEq d.body then true
      else comparesG p g (f :: seen) ((refsOf d.body).eraseDups ++ stack)

def compares (p : Prog) (f : String) : Bool := comparesG p ((p.defs.length + 2) * (p.defs.length + 2)) [] [f]

def TEnv.comparable (env : TEnv) (t : Ty) : Bool := !hasFn t && (env.compares || !hasTvar t)

/-! ### Terms -/

structure Chk where
  synth : TEnv → Term → Option Ty
  check : TEnv → Term → Ty → Bool

section
variable (c : Chk) (env : TEnv)

def checkAll : List Ty → List Term → Bool
  | [], [] => true
  | t :: ts, a :: as => c.check env a t && checkAll ts as
  | _, _ => false

/-- The types of the arguments whose parameter type mentions a type parameter; the others are checked. -/
def argTys (tps : List String) : List Ty → List Term → Option (List (Option Ty))
  | [], [] => some []
  | t :: ts, a :: as =>
    match (if mentions tps t then (c.synth env a).map some else if c.check env a t then some none else none), argTys tps ts as with
    | some o, some r => some (o :: r)
    | _, _ => none
  | _, _ => none

def argsFit (b : String → Option Ty) : List Ty → List (Option Ty) → Bool
  | [], [] => true
  | t :: ts, o :: os => (match o with
    | some a => assignable a (substTy b t)
    | none => true) && argsFit b ts os
  | _, _ => false

def guess (tps : List String) : List Ty → List (Option Ty) → TVars → TVars
  | t :: ts, some a :: os, b => guess tps ts os (matchTy tps t a b)
  | _ :: ts, none :: os, b => guess tps ts os b
  | _, _, b => b

/-- A definition that compares values of its type parameters is used only at comparable types. -/
def calleeFits (tps : List String) (full : String → Option Ty) : Option String → Bool
  | some f => !compares env.prog f || tps.all fun n => env.comparable ((full n).getD .never)
  | none => true

def applyParams (tps : List String) (pts : List Ty) (result : Ty) (args : List Term) (callee : Option String) : Option Ty :=
  if tps.isEmpty then if checkAll c env pts args then some result else none else
  match argTys c env tps pts args with
  | none => none
  | some found =>
    let b := guess tps pts found []
    let full : String → Option Ty := fun n => if tps.contains n then some ((tyOf b n).getD .never) else none
    if argsFit full pts found && calleeFits env tps full callee then some (substTy full result) else none

/-- The variables a pattern brings into scope. -/
def bindFieldTys (fs : List (String × Ty)) : List (String × String) → TVars → Option TVars
  | [], vs => some vs
  | (f, x) :: bs, vs => match tyOf fs f with
    | some t => bindFieldTys fs bs ((x, t) :: vs)
    | none => none

def armEnvs (d : Data) (args : List Ty) : List (String × List (String × String)) → Option (List TVars)
  | [] => some []
  | h :: hs => match d.ctors.find? (·.tag == h.1) with
    | none => none
    | some k => match bindFieldTys (ctorFields d k args) h.2 env.vars, armEnvs d args hs with
      | some vs, some r => some (vs :: r)
      | _, _ => none

/-- `matchArms` -/
def matchArms (s : Term) (hdr : List (String × List (String × String))) (bs : List Term) : Option (List TVars) :=
  match c.synth env s with
  | some (.data n args) => match env.prog.dataOf n with
    | some d =>
      if hdr.length == bs.length && d.ctors.all fun k => (hdr.filter (·.1 == k.tag)).length == 1 then armEnvs env d args hdr else none
    | none => none
  | _ => none

def synthArms : Ty → List TVars → List Term → Option Ty
  | out, vs :: r, b :: bs => match c.synth { env with vars := vs } b with
    | some t => match join out t with
      | some out' => synthArms out' r bs
      | none => none
    | none => none
  | out, _, _ => some out

def checkArms (t : Ty) : List TVars → List Term → Bool
  | vs :: r, b :: bs => c.check { env with vars := vs } b t && checkArms t r bs
  | _, _ => true

def letTy (ty : Option Ty) (v : Term) : Option Ty :=
  match ty with
  | none => c.synth env v
  | some t => if wfTy env.prog env.tvars t && c.check env v t then some t else none

def argOf (n : String) : List String → List Term → Option Term := fieldT n

def argsOf (ns : List String) (as : List Term) : List String → Option (List Term) := fieldsT ns as

/-- The constructors a constructor term could be. -/
def findCtors (p : Prog) (t : String) (ns : List String) : List (Data × Ctor) :=
  (if t == "[]" || t == "::" then [listDecl] else p.datas).flatMap fun d =>
    (d.ctors.filter fun k => k.tag == t && sortNames (k.fields.map (·.1)) == sortNames ns).map fun k => (d, k)

/-- Each given field has the type its name says. -/
def checkFields (fs : List (String × Ty)) : List String → List Term → Bool
  | [], [] => true
  | n :: ns, a :: as => (match tyOf fs n with
    | some t => c.check env a t
    | none => false) && checkFields fs ns as
  | _, _ => false

def synthStep (t : Term) : Option Ty :=
  match t with
  | .var x => tyOf env.vars x
  | .ref f => match env.prog.defOf f with
    | none => none
    | some d => match d.params with
      | none => some d.result
      | some ps => if d.tparams.isEmpty then some (.fn (ps.map (·.2)) d.result) else none
  | .int _ => some .int
  | .bool _ => some .bool
  | .str _ => some .str
  | .ctor t ns as => match findCtors env.prog t ns with
    | [(d, k)] =>
      if d.tparams.isEmpty then if checkFields c env k.fields ns as then some (.data d.name []) else none
      else if ns.length == as.length then
        match fieldsT ns as (k.fields.map (·.1)) with
        | some args => applyParams c env d.tparams (k.fields.map (·.2)) (.data d.name (d.tparams.map .tvar)) args none
        | none => none
      else none
    | _ => none
  | .lam ps b =>
    if ps.all fun p => wfTy env.prog env.tvars p.2 then
      (c.synth { env with vars := ps.reverse ++ env.vars } b).map fun r => .fn (ps.map (·.2)) r
    else none
  | .app f as =>
    let viaType := fun (_ : Unit) => match c.synth env f with
      | some (.fn ps r) => applyParams c env [] ps r as none
      | _ => none
    match f with
    | .ref g => match env.prog.defOf g with
      | some d => match d.params with
        | some ps => applyParams c env d.tparams (ps.map (·.2)) d.result as (some g)
        | none => viaType ()
      | none => viaType ()
    | _ => viaType ()
  | .prim o as => match o, as with
    | .add, [a, b] | .sub, [a, b] | .mul, [a, b] => if c.check env a .int && c.check env b .int then some .int else none
    | .neg, [a] => if c.check env a .int then some .int else none
    | .lt, [a, b] | .le, [a, b] => if c.check env a .int && c.check env b .int then some .bool else none
    | .not, [a] => if c.check env a .bool then some .bool else none
    | .concat, [a, b] => if c.check env a .str && c.check env b .str then some .str else none
    | .eq, [a, b] | .eqPrim, [a, b] => match c.synth env a, c.synth env b with
      | some s, some t => match join s t with
        | some u =>
          if (o == .eqPrim && !(u == .int || u == .bool || u == .str || u == .never)) || !env.comparable u then none else some .bool
        | none => none
      | _, _ => none
    | _, _ => none
  | .ite q a b => if c.check env q .bool then match c.synth env a, c.synth env b with
      | some s, some t => join s t
      | _, _ => none
    else none
  | .mtch s hdr bs => match matchArms c env s hdr bs with
    | some vs => synthArms c env .never vs bs
    | none => none
  | .lett x ty v b => match letTy c env ty v with
    | some t => c.synth { env with vars := (x, t) :: env.vars } b
    | none => none

def viaSynth (t : Term) (e : Ty) : Bool := match c.synth env t with
  | some a => assignable a e
  | none => false

def checkStep (t : Term) (e : Ty) : Bool :=
  match t with
  | .ctor t ns as => match e with
    | .data n args => match env.prog.dataOf n with
      | some d => match d.ctors.find? (·.tag == t) with
        | some k =>
          let fs := ctorFields d k args
          sortNames ns == sortNames (fs.map (·.1)) && checkFields c env fs ns as
        | none => false
      | none => viaSynth c env (.ctor t ns as) e
    | _ => viaSynth c env (.ctor t ns as) e
  | .ite q a b => c.check env q .bool && c.check env a e && c.check env b e
  | .mtch s hdr bs => match matchArms c env s hdr bs with
    | some vs => checkArms c env e vs bs
    | none => false
  | .lett x ty v b => match letTy c env ty v with
    | some t => c.check { env with vars := (x, t) :: env.vars } b e
    | none => false
  | .lam ps b => match e with
    | .fn es r =>
      if es.length == ps.length then
        (ps.all fun p => wfTy env.prog env.tvars p.2) && assignL es (ps.map (·.2)) &&
          c.check { env with vars := ps.reverse ++ env.vars } b r
      else viaSynth c env (.lam ps b) e
    | _ => viaSynth c env (.lam ps b) e
  | t => viaSynth c env t e
end

def tc : Nat → Chk
  | 0 => ⟨fun _ _ => none, fun _ _ _ => false⟩
  | g + 1 => ⟨synthStep (tc g), checkStep (tc g)⟩

mutual
def Term.depth : Term → Nat
  | .ctor _ _ as => depthL as + 1
  | .lam _ b => b.depth + 1
  | .app f as => max f.depth (depthL as) + 1
  | .prim _ as => depthL as + 1
  | .ite c a b => max c.depth (max a.depth b.depth) + 1
  | .mtch s _ bs => max s.depth (depthL bs) + 1
  | .lett _ _ v b => max v.depth b.depth + 1
  | _ => 1
def depthL : List Term → Nat
  | [] => 0
  | t :: ts => max t.depth (depthL ts)
end

/-- Are all free names in scope? The TypeScript finds this out on the way (`T0101`); here it is asked separately. -/
def inScope (vs : TVars) (t : Term) : Bool := (fvs t).all fun x => (vs.map (·.1)).contains x

/-- Checking a term may hand it to synthesis once, so twice the depth is enough. -/
def check (env : TEnv) (t : Term) (e : Ty) : Bool := inScope env.vars t && (tc (2 * t.depth + 2)).check env t e
def synth (env : TEnv) (t : Term) : Option Ty := if inScope env.vars t then (tc (2 * t.depth + 2)).synth env t else none

/-! ### Declarations -/

def nodupB : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

def checkData (p : Prog) (d : Data) : Bool :=
  nodupB d.tparams && nodupB (d.ctors.map (·.tag)) &&
  (d.ctors.length == 1 || d.ctors.all fun k => k.tag != "") &&
  d.ctors.all fun k => nodupB (k.fields.map (·.1)) && k.fields.all fun f => wfTy p d.tparams f.2 && !hasFn f.2

def checkDef (p : Prog) (d : Def) : Bool :=
  let ps := d.params.getD []
  nodupB d.tparams && (d.params.isSome || d.tparams.isEmpty) && nodupB (ps.map (·.1)) && (ps.all fun q => wfTy p d.tparams q.2) && wfTy p d.tparams d.result &&
  check ⟨p, ps.reverse, d.tparams, compares p d.name⟩ d.body d.result

structure Law where
  name : String
  params : List (String × Ty)
  body : Term
  deriving Repr, Inhabited

def checkLaw (p : Prog) (l : Law) : Bool :=
  nodupB (l.params.map (·.1)) && (l.params.all fun q => wfTy p [] q.2) && check ⟨p, l.params.reverse, [], false⟩ l.body .bool

/-! ### Termination -/

/-- Drops names that a binder hides. -/
def without (s names : List String) : List String := s.filter fun x => !names.contains x

mutual
/--
Every call of `self` passes, as argument `i`, a variable in `small`. `same`
holds the variables that still stand for parameter `i`, `small` those that
stand for a part of it.
-/
def callsOK (self : String) (i : Nat) (same small : List String) : Term → Bool
  | .var _ | .int _ | .bool _ | .str _ => true
  | .ref f => f != self
  | .ctor _ _ as => callsOKL self i same small as
  | .lam ps b => let ns := ps.map (·.1); callsOK self i (without same ns) (without small ns) b
  | .app (.ref f) as => (f != self || (match as[i]? with
      | some (.var x) => small.contains x
      | _ => false)) && callsOKL self i same small as
  | .app f as => callsOK self i same small f && callsOKL self i same small as
  | .prim _ as => callsOKL self i same small as
  | .ite c a b => callsOK self i same small c && callsOK self i same small a && callsOK self i same small b
  | .mtch s hdr bs => callsOK self i same small s && callsOKB self i same small (match s with
      | .var x => same.contains x || small.contains x
      | _ => false) hdr bs
  | .lett x _ v b => callsOK self i same small v &&
      callsOK self i (match v with
        | .var y => if same.contains y then x :: without same [x] else without same [x]
        | _ => without same [x]) (match v with
        | .var y => if small.contains y then x :: without small [x] else without small [x]
        | _ => without small [x]) b
def callsOKL (self : String) (i : Nat) (same small : List String) : List Term → Bool
  | [] => true
  | t :: ts => callsOK self i same small t && callsOKL self i same small ts
/-- `part`: is the scrutinee the parameter, or a part of it? Then so are its fields. -/
def callsOKB (self : String) (i : Nat) (same small : List String) (part : Bool) : List (String × List (String × String)) → List Term → Bool
  | h :: hs, t :: ts =>
    let ns := h.2.map (·.2)
    callsOK self i (without same ns) (if part then ns ++ without small ns else without small ns) t && callsOKB self i same small part hs ts
  | _, _ => true
end

/-- A recursive function shrinks one fixed parameter. -/
def terminates (d : Def) : Bool :=
  match d.params with
  | none => !(refsOf d.body).contains d.name
  | some ps => !(refsOf d.body).contains d.name ||
      (List.range ps.length).any fun i => callsOK d.name i [((ps.map (·.1))[i]?).getD ""] [] d.body

/-- Definitions can be put in an order in which each refers only to itself and to earlier ones. -/
def peel (p : Prog) : Nat → List String → List String → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | g + 1, done, todo =>
    let ready := todo.filter fun f => match p.defOf f with
      | some d => (refsOf d.body).all fun r => r == f || done.contains r
      | none => false
    let rest := todo.filter fun f => !ready.contains f
    !ready.isEmpty && peel p g (ready ++ done) rest

/-- `checkProgram` finds nothing wrong. -/
def checkProg (p : Prog) : Bool :=
  p.allDatas.all (checkData p) && (p.defs.all fun d => checkDef p d && terminates d) && nodupB (p.defs.map (·.name)) &&
  nodupB (p.allDatas.map (·.name)) && peel p p.defs.length [] (p.defs.map (·.name))

end TsProof
