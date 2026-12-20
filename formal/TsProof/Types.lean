/-
The type checker, transcribed from `src/kernel/types.ts`.

Differences from the TypeScript: error messages are dropped (`none` and
`false` are rejections); recursion between checking and synthesis is bounded by
a counter that starts above the size of the term.
-/
import TsProof.Norm
namespace TsProof

/-! ### Types -/

mutual
def substTy (b : String → Option Ty) : Ty → Ty
  | .int => .int
  | .bool => .bool
  | .str => .str
  | .num => .num
  | .never => .never
  | .tvar n => (b n).getD (.tvar n)
  | .data n as => .data n (substTyL b as)
  | .fn ps r => .fn (substTyL b ps) (substTy b r)
def substTyL (b : String → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => substTy b t :: substTyL b ts
end

/-- Is the union `m` built out of the union `n`? -/
def incl (p : Prog) (m n : String) : Bool := match p.dataOf m with
  | some d => d.includes.contains n
  | none => false

mutual
def assignable (p : Prog) : Ty → Ty → Bool
  | .never, _ => true
  | .int, .int | .bool, .bool | .str, .str | .num, .num => true
  | .tvar a, .tvar b => a == b
  | .data n as, .data m bs => if n == m then assignL p as bs else incl p m n
  | .fn ps r, .fn qs s => assignL p qs ps && assignable p r s
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
/-- Pairwise, and of equal length. -/
def assignL (p : Prog) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => assignable p a b && assignL p as bs
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
end

def join (p : Prog) (a b : Ty) : Option Ty := if assignable p a b then some b else if assignable p b a then some a else none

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
def matchTy (p : Prog) (ps : List String) : Ty → Ty → TVars → TVars
  | _, .never, b => b
  | .tvar n, a, b =>
    if ps.contains n then
      match tyOf b n with
      | some prev => (n, (join p prev a).getD prev) :: b
      | none => (n, a) :: b
    else b
  | .data n as, .data m bs, b => if n == m then matchTyL p ps as bs b else b
  | .fn qs r, .fn us s, b => if qs.length == us.length then matchTy p ps r s (matchTyL p ps qs us b) else b
  | _, _, b => b
def matchTyL (p : Prog) (ps : List String) : List Ty → List Ty → TVars → TVars
  | a :: as, x :: xs, b => matchTyL p ps as xs (matchTy p ps a x b)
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
    | some a => assignable env.prog a (substTy b t)
    | none => true) && argsFit b ts os
  | _, _ => false

def guess (tps : List String) : List Ty → List (Option Ty) → TVars → TVars
  | t :: ts, some a :: os, b => guess tps ts os (matchTy env.prog tps t a b)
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
    let b := guess env tps pts found []
    let full : String → Option Ty := fun n => if tps.contains n then some ((tyOf b n).getD .never) else none
    if argsFit env full pts found && calleeFits env tps full callee then some (substTy full result) else none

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
    | some t => match join env.prog out t with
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

/-- The constructors a constructor term could be: in a union's own cases, not in those it takes from others. -/
def findCtors (p : Prog) (t : String) (ns : List String) : List (Data × Ctor) :=
  (if t == "[]" || t == "::" then [listDecl] else p.datas).flatMap fun d =>
    (d.ctors.filter fun k => k.tag == t && !k.taken && sortNames (k.fields.map (·.1)) == sortNames ns).map fun k => (d, k)

/-- Each given field has the type its name says. -/
def checkFields (fs : List (String × Ty)) : List String → List Term → Bool
  | [], [] => true
  | n :: ns, a :: as => (match tyOf fs n with
    | some t => c.check env a t
    | none => false) && checkFields fs ns as
  | _, _ => false

/-- `bigints`: the type of an operand of a bigint operation is found first, to report numbers apart. -/
def synthStep (t : Term) : Option Ty :=
  let bigint := fun a => match c.synth env a with
    | some s => assignable env.prog s .int
    | none => false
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
  | .num _ => some .num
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
    | .add, [a, b] | .sub, [a, b] | .mul, [a, b] => if bigint a && bigint b then some .int else none
    | .neg, [a] => if bigint a then some .int else none
    | .lt, [a, b] | .le, [a, b] => if bigint a && bigint b then some .bool else none
    | .not, [a] => if c.check env a .bool then some .bool else none
    | .concat, [a, b] => if c.check env a .str && c.check env b .str then some .str else none
    | .f1 _, [a] => if c.check env a .num then some .num else none
    | .f2 _, [a, b] => if c.check env a .num && c.check env b .num then some .num else none
    | .fc _, [a, b] => if c.check env a .num && c.check env b .num then some .bool else none
    | .eq, [a, b] | .eqPrim, [a, b] => match c.synth env a, c.synth env b with
      | some s, some t => match join env.prog s t with
        | some u =>
          if (o == .eqPrim && !(u == .int || u == .bool || u == .str || u == .never)) || !env.comparable u then none else some .bool
        | none => none
      | _, _ => none
    | _, _ => none
  | .ite q a b => if c.check env q .bool then match c.synth env a, c.synth env b with
      | some s, some t => join env.prog s t
      | _, _ => none
    else none
  | .mtch s hdr bs => match matchArms c env s hdr bs with
    | some vs => synthArms c env .never vs bs
    | none => none
  | .lett x ty v b => match letTy c env ty v with
    | some t => c.synth { env with vars := (x, t) :: env.vars } b
    | none => none

def viaSynth (t : Term) (e : Ty) : Bool := match c.synth env t with
  | some a => assignable env.prog a e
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
        (ps.all fun p => wfTy env.prog env.tvars p.2) && assignL env.prog es (ps.map (·.2)) &&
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

/-- `checkIncludes`: a union has every case of the unions it is built out of, unchanged. -/
def checkIncludes (p : Prog) (d : Data) : Bool := d.includes.all fun n => match p.dataOf n with
  | some e => e.tparams.isEmpty && e.ctors.all fun k => match d.ctors.find? (·.tag == k.tag) with
    | some m => decide (sortF m.fields = sortF k.fields)
    | none => false
  | none => false

def checkData (p : Prog) (d : Data) : Bool :=
  checkIncludes p d &&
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

end TsProof
