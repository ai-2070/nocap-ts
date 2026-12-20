/-
The normalizer, transcribed from `src/kernel/norm.ts` and the parts of
`src/kernel/term.ts` it uses.

Differences from the TypeScript, none of which can make it accept more:
* keys are nameless terms instead of their printed text;
* exceptions are results (`R.stuck`, `R.oof`), and the counters are passed along;
* a malformed term (a constructor whose names and arguments do not line up, a
  pattern over a missing field) ends in `oof`, where the TypeScript would go on
  with `undefined`. Well-typed input never gets there.
-/
import TsProof.Free
namespace TsProof

/-! ### Programs -/

structure Ctor where
  tag : String
  fields : List (String × Ty)
  /-- Is the case taken from another union? Then a constructor term is read as one of that union. -/
  taken : Bool := false
  deriving Repr, Inhabited, DecidableEq

structure Data where
  name : String
  tparams : List String
  ctors : List Ctor
  /-- The unions this one is built out of. -/
  includes : List String := []
  deriving Repr, Inhabited

structure Def where
  name : String
  tparams : List String
  /-- `none` marks a constant. -/
  params : Option (List (String × Ty))
  result : Ty
  body : Term
  deriving Repr, Inhabited

structure Prog where
  datas : List Data
  defs : List Def
  deriving Repr, Inhabited

def LIST := "List"
def tList (t : Ty) : Ty := .data LIST [t]
def listDecl : Data :=
  { name := LIST, tparams := ["T"], ctors := [⟨"[]", [], false⟩, ⟨"::", [("head", .tvar "T"), ("tail", tList (.tvar "T"))], false⟩] }

def Prog.allDatas (p : Prog) : List Data := listDecl :: p.datas
def Prog.dataOf (p : Prog) (n : String) : Option Data := p.allDatas.find? (·.name == n)
def Prog.defOf (p : Prog) (n : String) : Option Def := p.defs.find? (·.name == n)

def sortNames (ns : List String) : List String := (sortF (ns.map fun n => (n, ()))).map (·.1)

/-! ### Terms -/

def TRUE : Term := .bool true
def FALSE : Term := .bool false

def isVal : Term → Bool
  | .int _ | .bool _ | .str _ | .num _ | .ctor .. | .lam .. => true
  | _ => false

mutual
/-- `freeVars` -/
def fvs : Term → List String
  | .var x => [x]
  | .ref _ | .int _ | .bool _ | .str _ | .num _ => []
  | .ctor _ _ as => fvsL as
  | .lam ps b => (fvs b).filter fun x => !(ps.map (·.1)).contains x
  | .app f as => fvs f ++ fvsL as
  | .prim _ as => fvsL as
  | .ite c a b => fvs c ++ fvs a ++ fvs b
  | .mtch s hdr bs => fvs s ++ fvsB hdr bs
  | .lett x _ v b => fvs v ++ (fvs b).filter (· != x)
def fvsL : List Term → List String
  | [] => []
  | t :: ts => fvs t ++ fvsL ts
def fvsB : List (String × List (String × String)) → List Term → List String
  | h :: hs, t :: ts => (fvs t).filter (fun x => !(h.2.map (·.2)).contains x) ++ fvsB hs ts
  | _, _ => []
end

section
variable (src dst : Term) (free : List String)
/-- The whole term is replaced, or its parts are looked at. -/
@[macro_inline] def hit (t : Term) (r : Term × Nat) : Term × Nat := if keyEq t src then (dst, 1) else r

mutual
/-- `replaceAll`: the new term and how many places changed. -/
def repl : Term → Term × Nat
  | .var x => hit src dst (.var x) (.var x, 0)
  | .ref f => hit src dst (.ref f) (.ref f, 0)
  | .int i => hit src dst (.int i) (.int i, 0)
  | .bool b => hit src dst (.bool b) (.bool b, 0)
  | .str s => hit src dst (.str s) (.str s, 0)
  | .num n => hit src dst (.num n) (.num n, 0)
  | .ctor t ns as => hit src dst (.ctor t ns as) (let r := replL as; (.ctor t ns r.1, r.2))
  | .lam ps b => hit src dst (.lam ps b) (if (ps.map (·.1)).any free.contains then (.lam ps b, 0) else let r := repl b; (.lam ps r.1, r.2))
  | .app f as => hit src dst (.app f as) (let r := repl f; let s := replL as; (.app r.1 s.1, r.2 + s.2))
  | .prim o as => hit src dst (.prim o as) (let r := replL as; (.prim o r.1, r.2))
  | .ite c a b => hit src dst (.ite c a b) (let r := repl c; let s := repl a; let u := repl b; (.ite r.1 s.1 u.1, r.2 + s.2 + u.2))
  | .mtch s hdr bs => hit src dst (.mtch s hdr bs) (let r := repl s; let u := replB hdr bs; (.mtch r.1 hdr u.1, r.2 + u.2))
  | .lett x ty v b => hit src dst (.lett x ty v b)
      (let r := repl v; if free.contains x then (.lett x ty r.1 b, r.2) else let s := repl b; (.lett x ty r.1 s.1, r.2 + s.2))
def replL : List Term → List Term × Nat
  | [] => ([], 0)
  | t :: ts => let r := repl t; let s := replL ts; (r.1 :: s.1, r.2 + s.2)
def replB : List (String × List (String × String)) → List Term → List Term × Nat
  | h :: hs, t :: ts =>
    let s := replB hs ts
    if (h.2.map (·.2)).any free.contains then (t :: s.1, s.2) else let r := repl t; (r.1 :: s.1, r.2 + s.2)
  | _, ts => (ts, 0)
end
end

def replaceAll (t src dst : Term) : Term × Nat := repl src dst (fvs src ++ fvs dst) t
def contains (t part : Term) : Bool := (replaceAll t part TRUE).2 > 0

/-! ### Rules -/

abbrev Rules := List (Term × Term)

/-- The newest rule for a key wins. -/
def rule (rs : Rules) (t : Term) : Term :=
  match rs.find? fun r => keyEq r.1 t with
  | some r => r.2
  | none => t

/-- `conjuncts` -/
def conjs : Term → List Term
  | .ite c a (.bool false) => conjs c ++ conjs a
  | t => [t]

def factRule (c : Term) : Rules :=
  match c with
  | .prim .eq [l, r] =>
    if isVal r && !isVal l && !contains r l then [(l, r)]
    else if isVal l && !isVal r && !contains l r then [(r, l)]
    else [(c, TRUE)]
  | .prim .not [a] => [(a, FALSE)]
  | .bool _ => []
  | _ => [(c, TRUE)]

/-- `rulesFromFact`, newest first. -/
def rulesFromFact (fact : Term) : Rules := ((conjs fact).flatMap factRule).reverse

def rulesFromFalse (c : Term) : Rules :=
  match c with
  | .prim .not [a] => rulesFromFact a
  | _ => [(c, FALSE)]

/-! ### Operators on normal terms -/

def notN (rs : Rules) : Term → Term
  | .bool b => .bool (!b)
  | .prim .not [a] => a
  | a => rule rs (.prim .not [a])

/-- The result for a condition that is not decided, from the results for its branches. -/
def iteN (rs : Rules) (c a b : Term) : Term :=
  if keyEq a b then a else
  match a, b with
  | .bool x, .bool _ => if x then c else notN rs c
  | a, b => rule rs (.ite c a b)

def conjAll : List Term → Term
  | [] => TRUE
  | [p] => p
  | p :: ps => .ite p (conjAll ps) FALSE

/-- Are the names in canonical order? Always so in a normal term. -/
def sorted : List String → Bool
  | a :: b :: r => decide (a ≤ b) && sorted (b :: r)
  | _ => true

/-- An equation neither of whose sides says enough. -/
def eqStuck (rs : Rules) (a b : Term) : Term :=
  match rs.find? fun r => keyEq r.1 (.prim .eq [a, b]) with
  | some r => r.2
  | none => match rs.find? fun r => keyEq r.1 (.prim .eq [b, a]) with
    | some r => r.2
    | none => .prim .eq [a, b]

def isB (b : Bool) : Term → Bool
  | .bool c => c == b
  | _ => false

/-- Adds the result for one field to the results for the later ones. -/
def addPart (p : Term) (q : Option (List Term)) : Option (List Term) :=
  if isB false p then none else
  match q with
  | none => none
  | some ps => if isB true p then some ps else some (p :: ps)

mutual
/-- `eq`, for terms with different keys. -/
def eqCore (rs : Rules) : Term → Term → Term
    | .int _, .int _ | .bool _, .bool _ | .str _, .str _ | .num _, .num _ => FALSE
    | .ctor t ns as, .ctor u ms bs =>
      if t = u then
        if sorted ns && sorted ms && ns.length == as.length && ms.length == bs.length then
          if as.length = bs.length then match eqNL rs as bs with
            | none => FALSE
            | some ps => conjAll ps
          else FALSE
        else .prim .eq [.ctor t ns as, .ctor u ms bs]
      else FALSE
    | .bool x, .int i => rule rs (.prim .eq [.bool x, .int i])
    | .bool x, .str i => rule rs (.prim .eq [.bool x, .str i])
    | .bool x, .num i => rule rs (.prim .eq [.bool x, .num i])
    | .num i, .bool x => rule rs (.prim .eq [.num i, .bool x])
    | .int i, .bool x => rule rs (.prim .eq [.int i, .bool x])
    | .str i, .bool x => rule rs (.prim .eq [.str i, .bool x])
    | .bool x, b => if x then b else notN rs b
    | a, .bool x => if x then a else notN rs a
    | a, b => eqStuck rs a b
/-- The parts that stay undecided, or `none` when one is false. -/
def eqNL (rs : Rules) : List Term → List Term → Option (List Term)
  | a :: as, b :: bs =>
    addPart (if keyEq a b then TRUE else eqCore rs a b) (eqNL rs as bs)
  | _, _ => some []
end

/-- `eq` -/
def eqN (rs : Rules) (a b : Term) : Term := if keyEq a b then TRUE else eqCore rs a b

def primN (rs : Rules) (o : Op) (as : List Term) : Term :=
  match o, as with
  | .add, [.int a, .int b] => .int (a + b)
  | .sub, [.int a, .int b] => .int (a - b)
  | .mul, [.int a, .int b] => .int (a * b)
  | .neg, [.int a] => .int (-a)
  | .lt, [.int a, .int b] => .bool (decide (a < b))
  | .le, [.int a, .int b] => .bool (decide (a ≤ b))
  | .concat, [.str a, .str b] => .str (a ++ b)
  | .not, [a] => notN rs a
  | .eq, [a, b] => eqN rs a b
  | .eqPrim, [a, b] => eqN rs a b
  | .f1 o, [.num a] => .num (o.run a)
  | .f2 o, [.num a, .num b] => .num (o.run a b)
  | .fc o, [.num a, .num b] => .bool (o.run a b)
  | o, as => rule rs (.prim o as)

/-! ### The evaluator -/

/-- Fuel left, and the last number used for a fresh name. -/
structure St where
  fuel : Nat
  fresh : Nat
  deriving Repr

inductive R (α : Type) where
  | ok (a : α) (st : St)
  /-- An undecided condition, while unfolding a definition. -/
  | stuck (st : St)
  /-- Out of fuel. -/
  | oof
  deriving Repr

def M (α : Type) := St → R α

instance : Monad M where
  pure a := fun st => .ok a st
  bind x f := fun st => match x st with
    | .ok a st => f a st
    | .stuck st => .stuck st
    | .oof => .oof

def M.oof {α} : M α := fun _ => .oof
def M.stuck {α} : M α := fun st => .stuck st
/-- `x`, or `y` if `x` gets stuck. -/
def M.orElse' {α} (x y : M α) : M α := fun st => match x st with
  | .stuck st => y st
  | r => r
def tick : M Unit := fun st => if st.fuel = 0 then .oof else .ok () { st with fuel := st.fuel - 1 }

def mapT (f : Term → M Term) : List Term → M (List Term)
  | [] => pure []
  | t :: ts => do
    let u ← f t
    let us ← mapT f ts
    pure (u :: us)

/-- The part of a name before its first quote. -/
def base (x : String) : List Char := x.toList.takeWhile (· != '\'')
def mkName (b : List Char) (n : Nat) : String := String.ofList (b ++ '\'' :: (Nat.repr n).toList)

/-- The next number whose name is not in scope. One of `scope.length + 1` numbers must do. -/
def freshNum (scope : List String) (b : List Char) : Nat → Nat → Option Nat
  | 0, _ => none
  | g + 1, n => if scope.contains (mkName b (n + 1)) then freshNum scope b g (n + 1) else some (n + 1)

def freshName (scope : List String) (x : String) : M String := fun st =>
  match freshNum scope (base x) (scope.length + 1) st.fresh with
  | some n => .ok (mkName (base x) n) { st with fresh := n }
  | none => .oof

def freshAll (scope : List String) : List String → M (List String)
  | [] => pure []
  | x :: xs => do
    let y ← freshName scope x
    let ys ← freshAll scope xs
    pure (y :: ys)

abbrev Env := List (String × Term)
def Env.get (e : Env) (x : String) : Option Term := (e.find? (·.1 == x)).map (·.2)
/-- Binds names in order; a later one hides an earlier one. -/
def bindEnv (xs : List String) (es : List Term) (env : Env) : Env := (xs.zip es).reverse ++ env

structure Cfg where
  prog : Prog
  scope : List String

/-- Is a constructor with this tag certain to have exactly these fields? -/
def shapeKnown (p : Prog) (tag : String) (fields : List String) : Bool :=
  let cs := (p.allDatas.flatMap (·.ctors)).filter (·.tag == tag)
  !cs.isEmpty && cs.all fun c => sortNames (c.fields.map (·.1)) == sortNames fields

def armT (t : String) : List (String × List (String × String)) → List Term → Option (List (String × String) × Term)
  | h :: hs, b :: bs => if h.1 = t then some (h.2, b) else armT t hs bs
  | _, _ => none

def fieldT (f : String) : List String → List Term → Option Term
  | n :: ns, a :: as => if n = f then some a else fieldT f ns as
  | _, _ => none

def fieldsT (ns : List String) (as : List Term) : List String → Option (List Term)
  | [] => some []
  | f :: fs => match fieldT f ns as, fieldsT ns as fs with
    | some a, some r => some (a :: r)
    | _, _ => none

abbrev Rec := Rules → Term → Env → Bool → M Term

section
variable (cf : Cfg) (rec : Rec)

/-- `apply` -/
def applyT (rs : Rules) (f : Term) (as : List Term) (unf : Bool) : M Term :=
  match f with
  | .lam ps b =>
    if ps.length = as.length then rec rs b (bindEnv (ps.map (·.1)) as []) unf else pure (rule rs (.app f as))
  | .ref g =>
    match cf.prog.defOf g with
    | some { params := some ps, body := b, .. } =>
      if ps.length = as.length then (rec rs b (bindEnv (ps.map (·.1)) as []) true).orElse' (pure (rule rs (.app f as)))
      else pure (rule rs (.app f as))
    | _ => pure (rule rs (.app f as))
  | _ => pure (rule rs (.app f as))

/-- The arms of a match that is not decided. Inside an arm the scrutinee is this case. -/
def armsN (rs : Rules) (s : Term) (env : Env) : List (String × List (String × String)) → List Term →
    M (List (String × List (String × String)) × List Term)
  | h :: hs, b :: bs => do
    let ys ← freshAll cf.scope (h.2.map (·.2))
    let fs := h.2.map (·.1)
    let known : Rules :=
      if !isVal s && shapeKnown cf.prog h.1 fs then
        let ps := sortF (fs.zip (ys.map .var))
        [(s, .ctor h.1 (ps.map (·.1)) (ps.map (·.2)))]
      else []
    let b' ← rec (known ++ rs) b (bindEnv (h.2.map (·.2)) (ys.map .var) env) false
    let r ← armsN rs s env hs bs
    pure ((h.1, fs.zip ys) :: r.1, b' :: r.2)
  | _, _ => pure ([], [])

def mtchN (rs : Rules) (s : Term) (hdr : List (String × List (String × String))) (bs : List Term) (env : Env) (unf : Bool) : M Term :=
  if unf then M.stuck else do
    let r ← armsN cf rec rs s env hdr bs
    pure (rule rs (.mtch s r.1 r.2))

/-- One step of `norm`, calling `rec` for everything below. -/
def step (rs : Rules) (t : Term) (env : Env) (unf : Bool) : M Term := do
  tick
  match t with
  | .var x => pure (match env.get x with
    | some e => e
    | none => rule rs (.var x))
  | .ref f => match cf.prog.defOf f with
    | some { params := none, body := b, .. } => rec rs b [] unf
    | _ => pure (.ref f)
  | .int i => pure (.int i)
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => pure (.num n)
  | .ctor t ns as => do
    let as' ← mapT (fun a => rec rs a env unf) as
    let fs := sortF (ns.zip as')
    pure (.ctor t (fs.map (·.1)) (fs.map (·.2)))
  | .lam ps b => do
    let ys ← freshAll cf.scope (ps.map (·.1))
    let b' ← rec rs b (bindEnv (ps.map (·.1)) (ys.map .var) env) false
    pure (.lam (ys.zip (ps.map (·.2))) b')
  | .lett x _ v b => do
    let v' ← rec rs v env unf
    rec rs b ((x, v') :: env) unf
  | .ite c a b => do
    let c' ← rec rs c env unf
    match c' with
    | .bool true => rec rs a env unf
    | .bool false => rec rs b env unf
    | c' =>
      if unf then M.stuck else do
        let a' ← rec (rulesFromFact c' ++ rs) a env false
        let b' ← rec (rulesFromFalse c' ++ rs) b env false
        pure (iteN rs c' a' b')
  | .mtch s hdr bs => do
    let s' ← rec rs s env unf
    match s' with
    | .ctor t ns as =>
      match armT t hdr bs with
      | some (binds, b) =>
        if sorted ns && ns.length == as.length then
          match fieldsT ns as (binds.map (·.1)) with
          | some es => rec rs b (bindEnv (binds.map (·.2)) es env) unf
          | none => M.oof
        else M.oof
      | none => mtchN cf rec rs s' hdr bs env unf
    | s' => mtchN cf rec rs s' hdr bs env unf
  | .app f as => do
    let f' ← rec rs f env unf
    let as' ← mapT (fun a => rec rs a env unf) as
    applyT cf rec rs f' as' unf
  | .prim o as => do
    let as' ← mapT (fun a => rec rs a env unf) as
    pure (primN rs o as')
end

/-- `norm`. The first argument bounds the depth of calls; any bound above the fuel is no bound at all. -/
def norm (cf : Cfg) : Nat → Rec
  | 0 => fun _ _ _ _ => M.oof
  | g + 1 => step cf (norm cf g)

end TsProof
