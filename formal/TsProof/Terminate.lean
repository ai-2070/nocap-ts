/-
The termination checker, transcribed from `src/kernel/terminate.ts`.

Functions that call each other form a group. Each gets one parameter, and
every call inside the group must pass, in the callee's parameter, something
smaller than the caller's: a part of it, or an integer that the conditions on
the way to the call show to be non-negative and below it.

Differences from the TypeScript: the assignment of parameters is found by
trying all of them instead of by backtracking, and there is no limit on their
number. `peel` also asks that groups can be put in an order in which each
refers only to itself and to earlier ones. For groups found by searching for
cycles that is always so; here it is checked, so nothing has to be proved
about the search.
-/
import TsProof.Types
import TsProof.Rename
import TsProof.Arith
namespace TsProof

/-- Drops names that a binder hides. -/
def without (s names : List String) : List String := s.filter fun x => !names.contains x

/--
What is known at a point in a body. `same`: the variables that stand for the
chosen parameter. `small`: those that stand for a part of it. `facts`: the
conditions of the branches taken. `lets`: what local names stand for.
-/
structure Known where
  same : List String
  small : List String
  facts : List Term
  lets : Env

/-- One member of a group, and how it must call the others. -/
structure Group where
  prog : Prog
  ord : List Lin → List C
  /-- The chosen parameter of each member; `none` outside the group. -/
  pick : String → Option Nat
  /-- The chosen parameter of this member, and whether it is an integer. -/
  par : String
  parInt : Bool

/-- Do the terms leave these names alone? -/
def clear (names : List String) (t : Term) : Bool := (fvs t).all fun x => !names.contains x

/-- `shadow`: a name that is bound again no longer means what the facts say about it. -/
def Known.shadowF (k : Known) (names : List String) : List Term := k.facts.filter (clear names)
def Known.shadowL (k : Known) (names : List String) : Env := k.lets.filter fun q => !names.contains q.1 && clear names q.2

def Known.drop (k : Known) (names : List String) : Known :=
  ⟨without k.same names, without k.small names, k.shadowF names, k.shadowL names⟩

def Known.fact (k : Known) (c : Term) : Known := { k with facts := k.facts ++ [c] }

/-- `fieldRoot`: the variable a term is a field of, at any depth. -/
def fieldRoot : Term → Option String
  | .mtch s [h] [.var x] => if (h.2.map (·.2)).contains x then (match s with
    | .var y => some y
    | s => fieldRoot s) else none
  | _ => none

/-- Is the term the parameter, or a part of it? -/
def Known.part (k : Known) : Term → Bool
  | .var y => k.same.contains y || k.small.contains y
  | _ => false

/-- Is the term a field of the parameter or of a part of it? -/
def Known.field (k : Known) (t : Term) : Bool := match fieldRoot t with
  | some y => k.same.contains y || k.small.contains y
  | none => false

def aliasOf (s : List String) : Term → Bool
  | .var y => s.contains y
  | _ => false

def Known.arm (k : Known) (s : Term) (names : List String) : Known :=
  let d := k.drop names
  if k.part s then { d with small := names ++ d.small } else d

def Known.bindLet (k : Known) (x : String) (v : Term) : Known :=
  let d := k.drop [x]
  { same := if aliasOf k.same v then x :: d.same else d.same
    small := if aliasOf k.small v || k.field v then x :: d.small else d.small
    facts := d.facts
    lets := match subst v k.lets with
      | some v' => if (fvs v').contains x then d.lets else d.lets ++ [(x, v')]
      | none => d.lets }

/-- Do the conditions show that the argument is non-negative and below the parameter? -/
def Known.below (k : Known) (g : Group) (a : Term) : Bool :=
  g.parInt && k.same.contains g.par && match subst a k.lets with
    | some a' => decideArith g.ord (k.facts.filterMap (subst · k.lets)) (.ite (.prim .le [.int 0, a']) (.prim .lt [a', .var g.par]) FALSE)
    | none => false

/-- Does the call pass something smaller, in the callee's chosen parameter? -/
def Known.shrinks (k : Known) (g : Group) (f : String) (as : List Term) : Bool :=
  match g.pick f, g.prog.defOf f with
  | some j, some d => match d.params with
    | some ps => ps.length == as.length && match ps[j]?, as[j]? with
      | some q, some a => aliasOf k.small a || k.field a || (decide (q.2 = .int) && k.below g a)
      | _, _ => false
    | none => false
  | _, _ => false

mutual
/-- Every call of a member of the group passes something smaller. -/
def callsOK (g : Group) : Known → Term → Bool
  | _, .var _ | _, .int _ | _, .bool _ | _, .str _ | _, .num _ => true
  | _, .ref f => (g.pick f).isNone
  | k, .ctor _ _ as => callsOKL g k as
  | k, .lam ps b => callsOK g (k.drop (ps.map (·.1))) b
  | k, .app (.ref f) as => ((g.pick f).isNone || k.shrinks g f as) && callsOKL g k as
  | k, .app f as => callsOK g k f && callsOKL g k as
  | k, .prim _ as => callsOKL g k as
  | k, .ite c a b => callsOK g k c && callsOK g (k.fact c) a && callsOK g (k.fact (.prim .not [c])) b
  | k, .mtch s hdr bs => callsOK g k s && callsOKB g k s hdr bs
  | k, .lett x _ v b => callsOK g k v && callsOK g (k.bindLet x v) b
def callsOKL (g : Group) : Known → List Term → Bool
  | _, [] => true
  | k, t :: ts => callsOK g k t && callsOKL g k ts
def callsOKB (g : Group) : Known → Term → List (String × List (String × String)) → List Term → Bool
  | k, s, h :: hs, t :: ts => callsOK g (k.arm s (h.2.map (·.2))) t && callsOKB g k s hs ts
  | _, _, _, _ => true
end

/-! ### Groups -/

def reachFrom (p : Prog) : Nat → List String → List String → List String
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | g + 1, seen, f :: stack =>
    if seen.contains f then reachFrom p g seen stack
    else reachFrom p g (f :: seen) ((match p.defOf f with
      | some d => refsOf d.body
      | none => []) ++ stack)

/-- What a definition refers to, directly or through others. -/
def reach (p : Prog) (f : String) : List String :=
  let refs := fun g => match p.defOf g with
    | some d => refsOf d.body
    | none => []
  reachFrom p ((p.defs.map fun d => (refsOf d.body).length).sum + (refs f).length + 1) [] (refs f)

/-- `groupOf`: the definitions that call each other in a circle with `f`, itself included. Empty when it is not recursive. -/
def groupOf (p : Prog) (f : String) : List String :=
  let from_ := reach p f
  let members := (p.defs.map (·.name)).filter fun g => g != f && from_.contains g && (reach p g).contains f
  if members.isEmpty && !from_.contains f then [] else f :: members

/-- All ways to choose one parameter for each member. -/
def choices (p : Prog) : List String → List (List (String × Nat))
  | [] => [[]]
  | f :: fs =>
    let n := match p.defOf f with
      | some d => (d.params.getD []).length
      | none => 0
    (List.range n).flatMap fun i => (choices p fs).map fun c => (f, i) :: c

/-- Does this choice shrink on every call of a member `f`? -/
def shrinksBy (p : Prog) (ord : List Lin → List C) (group : List String) (c : List (String × Nat)) (f : String) : Bool :=
  let pick := fun g => if group.contains g then (c.find? (·.1 == g)).map (·.2) else none
  match pick f, p.defOf f with
  | some i, some d => match d.params with
    | some ps => match ps[i]? with
      | some q => callsOK ⟨p, ord, pick, q.1, decide (q.2 = .int)⟩ ⟨[q.1], [], [], []⟩ d.body
      | none => false
    | none => false
  | _, _ => false

/-- `checkTermination` -/
def terminates (p : Prog) (ord : List Lin → List C) (group : List String) : Bool :=
  group.isEmpty || (choices p group).any fun c => group.all (shrinksBy p ord group c)

/-- Does the group of `f` refer only to itself and to what is done? -/
def ready (p : Prog) (done : List String) (f : String) : Bool :=
  let group := groupOf p f
  (if group.isEmpty then [f] else group).all fun g => match p.defOf g with
    | some d => (refsOf d.body).all fun r => group.contains r || done.contains r
    | none => false

def peel (p : Prog) : Nat → List String → List String → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | g + 1, done, todo =>
    let now := todo.filter (ready p done)
    !now.isEmpty && peel p g (now ++ done) (todo.filter fun f => !now.contains f)

/-- `checkProgram` finds nothing wrong. -/
def checkProg (p : Prog) (ord : List Lin → List C) : Bool :=
  p.allDatas.all (checkData p) && (p.defs.all fun d => checkDef p d && terminates p ord (groupOf p d.name)) && nodupB (p.defs.map (·.name)) &&
  nodupB (p.allDatas.map (·.name)) && peel p p.defs.length [] (p.defs.map (·.name))

end TsProof
