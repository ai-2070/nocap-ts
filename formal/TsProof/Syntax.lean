/-
The core language of the kernel (`src/kernel/term.ts`): types, named terms,
and nameless terms.

A named term mirrors the TypeScript data structure. A nameless term (`C`) is
what `termKey` prints: bound variables are numbers, field order is canonical
and `eqPrim` is `eq`. Meaning is given to nameless terms, so "equal keys" is
equality of the things that are evaluated.
-/
import TsProof.Num
namespace TsProof

/-- A JavaScript string: a sequence of UTF-16 code units. -/
abbrev JStr := List UInt16

inductive Ty where
  | int | bool | str | num | never
  | data (name : String) (args : List Ty)
  | fn (params : List Ty) (result : Ty)
  | tvar (name : String)
  deriving Repr, Inhabited, BEq

inductive Op where
  | add | sub | mul | neg | lt | le | eq | eqPrim | not | concat
  /-- The operations on numbers. -/
  | f1 (o : F1) | f2 (o : F2) | fc (o : FC)
  deriving Repr, DecidableEq, Inhabited

/-- `eqPrim` differs from `eq` only in what the type checker allows. -/
def Op.canon : Op → Op
  | .eqPrim => .eq
  | o => o

/-- Named terms. Lists of fields and arms are kept as a header and a list of terms. -/
inductive Term where
  | var (x : String)
  | ref (f : String)
  | int (i : Int)
  | bool (b : Bool)
  | str (s : JStr)
  | num (n : Num)
  | ctor (tag : String) (names : List String) (args : List Term)
  | lam (params : List (String × Ty)) (body : Term)
  | app (fn : Term) (args : List Term)
  | prim (op : Op) (args : List Term)
  | ite (c a b : Term)
  /-- Arm `i` has tag `(hdr i).1`, binds the fields `(hdr i).2` (field, variable), and body `bodies i`. -/
  | mtch (s : Term) (hdr : List (String × List (String × String))) (bodies : List Term)
  | lett (x : String) (ty : Option Ty) (v b : Term)
  deriving Repr, Inhabited

/-- Nameless terms. `fv` is a free name: it has no value of its own. -/
inductive C where
  | fv (x : String)
  | bv (i : Nat)
  | ref (f : String)
  | int (i : Int)
  | bool (b : Bool)
  | str (s : JStr)
  | num (n : Num)
  | ctor (tag : String) (names : List String) (args : List C)
  | lam (tys : List Ty) (body : C)
  | app (fn : C) (args : List C)
  | prim (op : Op) (args : List C)
  | ite (c a b : C)
  | mtch (s : C) (hdr : List (String × List String)) (bodies : List C)
  | lett (v b : C)
  deriving Repr, Inhabited

/-! ### Decidable equality of types and nameless terms -/

mutual
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .int, .int | .bool, .bool | .str, .str | .num, .num | .never, .never => isTrue rfl
  | .data n as, .data m bs =>
    match instDecidableEqString n m, Ty.decEqL as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .fn ps r, .fn qs s =>
    match Ty.decEqL ps qs, Ty.decEq r s with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .tvar n, .tvar m =>
    match instDecidableEqString n m with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .int, .bool | .int, .str | .int, .num | .int, .never | .int, .data .. | .int, .fn .. | .int, .tvar _
  | .bool, .int | .bool, .str | .bool, .num | .bool, .never | .bool, .data .. | .bool, .fn .. | .bool, .tvar _
  | .str, .int | .str, .bool | .str, .num | .str, .never | .str, .data .. | .str, .fn .. | .str, .tvar _
  | .num, .int | .num, .bool | .num, .str | .num, .never | .num, .data .. | .num, .fn .. | .num, .tvar _
  | .never, .int | .never, .bool | .never, .str | .never, .num | .never, .data .. | .never, .fn .. | .never, .tvar _
  | .data .., .int | .data .., .bool | .data .., .str | .data .., .num | .data .., .never | .data .., .fn .. | .data .., .tvar _
  | .fn .., .int | .fn .., .bool | .fn .., .str | .fn .., .num | .fn .., .never | .fn .., .data .. | .fn .., .tvar _
  | .tvar _, .int | .tvar _, .bool | .tvar _, .str | .tvar _, .num | .tvar _, .never | .tvar _, .data .. | .tvar _, .fn .. =>
    isFalse (by intro e; cases e)
def Ty.decEqL : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match Ty.decEq a b, Ty.decEqL as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
end
instance : DecidableEq Ty := Ty.decEq

/-! A Boolean test for nameless terms, with a proof that it decides equality. -/

mutual
def C.beq : C → C → Bool
  | .fv a, .fv b => a == b
  | .bv a, .bv b => a == b
  | .ref a, .ref b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .num a, .num b => a == b
  | .ctor t ns as, .ctor u ms bs => t == u && ns == ms && C.beqL as bs
  | .lam ts a, .lam us b => decide (ts = us) && C.beq a b
  | .app f as, .app g bs => C.beq f g && C.beqL as bs
  | .prim o as, .prim p bs => decide (o = p) && C.beqL as bs
  | .ite a b c, .ite d e f => C.beq a d && C.beq b e && C.beq c f
  | .mtch s h as, .mtch t k bs => C.beq s t && h == k && C.beqL as bs
  | .lett a b, .lett c d => C.beq a c && C.beq b d
  | _, _ => false
def C.beqL : List C → List C → Bool
  | [], [] => true
  | a :: as, b :: bs => C.beq a b && C.beqL as bs
  | _, _ => false
end

mutual
theorem C.eq_of_beq : (a b : C) → C.beq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [C.beq] at h <;> try (subst h; rfl)
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [C.eqL_of_beq _ _ h]
  · obtain ⟨rfl, h⟩ := h; rw [C.eq_of_beq _ _ h]
  · obtain ⟨h, h'⟩ := h; rw [C.eq_of_beq _ _ h, C.eqL_of_beq _ _ h']
  · obtain ⟨rfl, h⟩ := h; rw [C.eqL_of_beq _ _ h]
  · obtain ⟨⟨h, h'⟩, h''⟩ := h; rw [C.eq_of_beq _ _ h, C.eq_of_beq _ _ h', C.eq_of_beq _ _ h'']
  · obtain ⟨⟨h, rfl⟩, h''⟩ := h; rw [C.eq_of_beq _ _ h, C.eqL_of_beq _ _ h'']
  · obtain ⟨h, h'⟩ := h; rw [C.eq_of_beq _ _ h, C.eq_of_beq _ _ h']
theorem C.eqL_of_beq : (a b : List C) → C.beqL a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [C.beqL] at h
  · rfl
  · obtain ⟨h, h'⟩ := h; rw [C.eq_of_beq _ _ h, C.eqL_of_beq _ _ h']
end

/-! ### Canonical field order -/

/-- Inserts by name, after equal names: a stable insertion sort. -/
def insF {α} (p : String × α) : List (String × α) → List (String × α)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insF p qs

/-- `sortFields` of `term.ts`. -/
def sortF {α} : List (String × α) → List (String × α)
  | [] => []
  | p :: ps => insF p (sortF ps)

/-! ### From named to nameless -/

/-- Position of the first occurrence. -/
def idx (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (idx x ys).map (· + 1)

mutual
/--
The nameless form of a term. `sc` lists the enclosing binders, innermost
first; `ρ` gives what stands for each free name.
-/
def tr (sc : List String) (ρ : String → C) : Term → C
  | .var x => match idx x sc with
    | some i => .bv i
    | none => ρ x
  | .ref f => .ref f
  | .int i => .int i
  | .bool b => .bool b
  | .str s => .str s
  | .num n => .num n
  | .ctor t ns as =>
    let fs := sortF (ns.zip (trL sc ρ as))
    .ctor t (fs.map (·.1)) (fs.map (·.2))
  | .lam ps b => .lam (ps.map (·.2)) (tr ((ps.map (·.1)).reverse ++ sc) ρ b)
  | .app f as => .app (tr sc ρ f) (trL sc ρ as)
  | .prim o as => .prim o.canon (trL sc ρ as)
  | .ite c a b => .ite (tr sc ρ c) (tr sc ρ a) (tr sc ρ b)
  | .mtch s hdr bs => .mtch (tr sc ρ s) (hdr.map fun h => (h.1, h.2.map (·.1))) (trB sc ρ hdr bs)
  | .lett x _ v b => .lett (tr sc ρ v) (tr (x :: sc) ρ b)
def trL (sc : List String) (ρ : String → C) : List Term → List C
  | [] => []
  | t :: ts => tr sc ρ t :: trL sc ρ ts
/-- Arm bodies, each under its own binders. -/
def trB (sc : List String) (ρ : String → C) : List (String × List (String × String)) → List Term → List C
  | h :: hs, t :: ts => tr ((h.2.map (·.2)).reverse ++ sc) ρ t :: trB sc ρ hs ts
  | _, _ => []
end

/-- The key of a term: what `termKey` prints. -/
def key (t : Term) : C := tr [] C.fv t

def keyEq (t u : Term) : Bool := (key t).beq (key u)

theorem keyEq_iff {t u : Term} (h : keyEq t u = true) : key t = key u := C.eq_of_beq _ _ h

end TsProof
