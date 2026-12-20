/-
What programs compute. `Ev P e v k`: the closed term `e` evaluates to the value
`v`, call by value, with `k` calls. Anything that would be a type error has no
value: adding a string to a number, comparing functions, a missing case.

This relation is the meaning of laws, so it is meant to be read. It is the
reference that the normalizer and the proof rules are proved against.
-/
import TsProof.Subst
namespace TsProof

/-- A program as evaluation sees it. Bodies are nameless; `shape` says which constructors are declared. -/
structure Sem where
  /-- A function: its number of parameters and its body. -/
  func : String → Option (Nat × C)
  /-- A constant's body. -/
  const : String → Option C
  /-- Is there a constructor with this tag and exactly these fields, in canonical order? -/
  shape : String → List String → Prop
  func_cl : ∀ {f n b}, func f = some (n, b) → Cl n b
  const_cl : ∀ {f b}, const f = some b → Cl 0 b

mutual
/-- Structural equality of values. It has no answer on functions, or on values of different kinds. -/
def veq : C → C → Option Bool
  | .int a, .int b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (a == b)
  | .num a, .num b => some (a == b)
  | .ctor t ns as, .ctor u ms bs =>
    if t = u then (if ns = ms then veqL as bs else none) else some false
  | _, _ => none
def veqL : List C → List C → Option Bool
  | [], [] => some true
  | a :: as, b :: bs => match veq a b, veqL as bs with
    | some x, some y => some (x && y)
    | _, _ => none
  | _, _ => none
end

/-- The operators. -/
def primSem : Op → List C → Option C
  | .add, [.int a, .int b] => some (.int (a + b))
  | .sub, [.int a, .int b] => some (.int (a - b))
  | .mul, [.int a, .int b] => some (.int (a * b))
  | .neg, [.int a] => some (.int (-a))
  | .lt, [.int a, .int b] => some (.bool (decide (a < b)))
  | .le, [.int a, .int b] => some (.bool (decide (a ≤ b)))
  | .not, [.bool a] => some (.bool (!a))
  | .concat, [.str a, .str b] => some (.str (a ++ b))
  | .eq, [a, b] => (veq a b).map .bool
  | .f1 o, [.num a] => some (.num (o.run a))
  | .f2 o, [.num a, .num b] => some (.num (o.run a b))
  | .fc o, [.num a, .num b] => some (.bool (o.run a b))
  | _, _ => none

/-- The body a function value runs when called with these arguments. The last parameter is bound variable `0`. -/
def callee (P : Sem) (f : C) (vs : List C) : Option C :=
  match f with
  | .lam ts b => if vs.length = ts.length then some (opn vs.reverse b) else none
  | .ref g => match P.func g with
    | some (n, b) => if vs.length = n then some (opn vs.reverse b) else none
    | none => none
  | _ => none

/-- The arm for a tag: its fields and body. -/
def arm (t : String) : List (String × List String) → List C → Option (List String × C)
  | h :: hs, b :: bs => if h.1 = t then some (h.2, b) else arm t hs bs
  | _, _ => none

/-- The value of field `f`. -/
def field (f : String) : List String → List C → Option C
  | n :: ns, a :: as => if n = f then some a else field f ns as
  | _, _ => none

def fieldsOf (ns : List String) (as : List C) : List String → Option (List C)
  | [] => some []
  | f :: fs => match field f ns as, fieldsOf ns as fs with
    | some a, some r => some (a :: r)
    | _, _ => none

mutual
inductive Ev (P : Sem) : C → C → Nat → Prop
  | int (i) : Ev P (.int i) (.int i) 0
  | bool (b) : Ev P (.bool b) (.bool b) 0
  | str (s) : Ev P (.str s) (.str s) 0
  | num (n) : Ev P (.num n) (.num n) 0
  | lam (ts b) : Ev P (.lam ts b) (.lam ts b) 0
  | func {f x} : P.func f = some x → Ev P (.ref f) (.ref f) 0
  | const {f b v k} : P.func f = none → P.const f = some b → Ev P b v k → Ev P (.ref f) v (k + 1)
  | ctor {t ns as vs k} : P.shape t ns → ns.length = as.length → EvL P as vs k → Ev P (.ctor t ns as) (.ctor t ns vs) k
  | app {f as g vs b v k₁ k₂ k₃} : Ev P f g k₁ → EvL P as vs k₂ → callee P g vs = some b → Ev P b v k₃ →
      Ev P (.app f as) v (k₁ + k₂ + k₃ + 1)
  | prim {o as vs v k} : EvL P as vs k → primSem o vs = some v → Ev P (.prim o as) v k
  | iteT {c a b v k₁ k₂} : Ev P c (.bool true) k₁ → Ev P a v k₂ → Ev P (.ite c a b) v (k₁ + k₂)
  | iteF {c a b v k₁ k₂} : Ev P c (.bool false) k₁ → Ev P b v k₂ → Ev P (.ite c a b) v (k₁ + k₂)
  | mtch {s hdr bs t ns vs fs b us v k₁ k₂} : Ev P s (.ctor t ns vs) k₁ → arm t hdr bs = some (fs, b) →
      fieldsOf ns vs fs = some us → Ev P (opn us.reverse b) v k₂ → Ev P (.mtch s hdr bs) v (k₁ + k₂)
  | lett {a b u v k₁ k₂} : Ev P a u k₁ → Ev P (opn [u] b) v k₂ → Ev P (.lett a b) v (k₁ + k₂)
inductive EvL (P : Sem) : List C → List C → Nat → Prop
  | nil : EvL P [] [] 0
  | cons {a as v vs k₁ k₂} : Ev P a v k₁ → EvL P as vs k₂ → EvL P (a :: as) (v :: vs) (k₁ + k₂)
end

/-- `e` evaluates to `v`. -/
def Evals (P : Sem) (e v : C) : Prop := ∃ k, Ev P e v k

variable {P : Sem}

mutual
/-- Evaluation has at most one result. -/
theorem Ev.det {e v k} : Ev P e v k → ∀ {w m}, Ev P e w m → v = w ∧ k = m
  | .int _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .bool _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .str _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .num _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .lam _ _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .func hf, _, _, h => by
    cases h with
    | func => exact ⟨rfl, rfl⟩
    | const h' => rw [hf] at h'; cases h'
  | .const hf hc hb, _, _, h => by
    cases h with
    | func h' => rw [hf] at h'; cases h'
    | const _ hc' hb' => rw [hc] at hc'; cases hc'; have := hb.det hb'; exact ⟨this.1, by rw [this.2]⟩
  | .ctor _ _ ha, _, _, h => by
    cases h with
    | ctor _ _ ha' => have := ha.det ha'; exact ⟨by rw [this.1], this.2⟩
  | .app hf ha hc hb, _, _, h => by
    cases h with
    | app hf' ha' hc' hb' =>
      have h1 := hf.det hf'; have h2 := ha.det ha'
      obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
      rw [hc] at hc'; cases hc'
      have := hb.det hb'; exact ⟨this.1, by rw [this.2]⟩
  | .prim ha ho, _, _, h => by
    cases h with
    | prim ha' ho' => obtain ⟨rfl, rfl⟩ := ha.det ha'; rw [ho] at ho'; cases ho'; exact ⟨rfl, rfl⟩
  | .iteT hc ha, _, _, h => by
    cases h with
    | iteT hc' ha' => have h1 := hc.det hc'; have h2 := ha.det ha'; exact ⟨h2.1, by rw [h1.2, h2.2]⟩
    | iteF hc' _ => have h1 := (hc.det hc').1; cases h1
  | .iteF hc ha, _, _, h => by
    cases h with
    | iteF hc' ha' => have h1 := hc.det hc'; have h2 := ha.det ha'; exact ⟨h2.1, by rw [h1.2, h2.2]⟩
    | iteT hc' _ => have h1 := (hc.det hc').1; cases h1
  | .mtch hs ha hf hb, _, _, h => by
    cases h with
    | mtch hs' ha' hf' hb' =>
      obtain ⟨h1, rfl⟩ := hs.det hs'; cases h1
      rw [ha] at ha'; cases ha'
      rw [hf] at hf'; cases hf'
      have := hb.det hb'; exact ⟨this.1, by rw [this.2]⟩
  | .lett ha hb, _, _, h => by
    cases h with
    | lett ha' hb' =>
      obtain ⟨rfl, rfl⟩ := ha.det ha'
      have := hb.det hb'; exact ⟨this.1, by rw [this.2]⟩
theorem EvL.det {es vs k} : EvL P es vs k → ∀ {ws m}, EvL P es ws m → vs = ws ∧ k = m
  | .nil, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .cons ha has, _, _, h => by
    cases h with
    | cons ha' has' =>
      have h1 := ha.det ha'; have h2 := has.det has'
      exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩
end

theorem EvL.length {es vs k} : EvL P es vs k → vs.length = es.length
  | .nil => rfl
  | .cons _ h => by simp [h.length]

theorem arm_cl {t : String} : {hs : List (String × List String)} → {bs : List C} → {fs : List String} → {b : C} →
    ClB 0 hs bs → arm t hs bs = some (fs, b) → Cl fs.length b
  | [], _, _, _, _, h => by simp [arm] at h
  | _ :: _, [], _, _, _, h => by simp [arm] at h
  | h :: hs, b :: bs, fs, c, hc, ha => by
    simp only [arm] at ha
    split at ha
    · cases ha; simpa using hc.1
    · exact arm_cl hc.2 ha

theorem field_mem {f : String} : {ns : List String} → {as : List C} → {a : C} → field f ns as = some a → a ∈ as
  | n :: ns, b :: as, a, h => by
    simp only [field] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (field_mem h)
  | [], _, _, h => by simp [field] at h
  | _ :: _, [], _, h => by simp [field] at h

theorem fieldsOf_mem {ns : List String} {as : List C} : {fs : List String} → {us : List C} → fieldsOf ns as fs = some us →
    us.length = fs.length ∧ ∀ u ∈ us, u ∈ as
  | [], us, h => by simp [fieldsOf] at h; subst h; simp
  | f :: fs, us, h => by
    simp only [fieldsOf] at h
    split at h
    · next a r h1 h2 =>
      cases h
      have := fieldsOf_mem h2
      refine ⟨by simp [this.1], ?_⟩
      intro u hu
      cases hu with
      | head => exact field_mem h1
      | tail _ hu => exact this.2 _ hu
    · cases h

/-- Operators return literals. -/
theorem primSem_lit {o : Op} {vs : List C} {v : C} (h : primSem o vs = some v) :
    (∃ i, v = .int i) ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s) ∨ (∃ n, v = .num n) := by
  unfold primSem at h
  split at h
  all_goals first
    | (cases h; simp; done)
    | (simp at h; done)
    | (simp at h; rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)

mutual
/-- Closed terms have closed values. -/
theorem Ev.cl {e v k} : Ev P e v k → (Cl 0 e → Cl 0 v)
  | .int _ => id
  | .bool _ => id
  | .str _ => id
  | .num _ => id
  | .lam _ _ => id
  | .func _ => id
  | .const _ hc hb => fun _ => hb.cl (P.const_cl hc)
  | .ctor _ _ ha => fun h => ha.cl h
  | .app hf ha hc hb => fun h => by
    have hg := hf.cl h.1
    have hv := (clL_iff _ _).1 (ha.cl h.2)
    refine hb.cl ?_
    unfold callee at hc
    split at hc
    · split at hc
      · cases hc; exact opn_cl (by simpa using hv) _
      · cases hc
    · split at hc
      · split at hc
        · cases hc; exact opn_cl (by simpa using hv) _
        · cases hc
      · cases hc
    · cases hc
  | .prim _ ho => fun _ => by rcases primSem_lit ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  | .iteT _ ha => fun h => ha.cl h.2.1
  | .iteF _ ha => fun h => ha.cl h.2.2
  | .mtch hs _ hf hb => fun h => by
    have hv := (clL_iff _ _).1 (hs.cl h.1)
    refine hb.cl (opn_cl ?_ _)
    intro u hu
    exact hv _ ((fieldsOf_mem hf).2 _ (by simpa using hu))
  | .lett ha hb => fun h => by
    have := ha.cl h.1
    refine hb.cl (opn_cl ?_ _)
    intro u hu
    simp at hu; subst hu; exact this
theorem EvL.cl {es vs k} : EvL P es vs k → (ClL 0 es → ClL 0 vs)
  | .nil => fun _ => trivial
  | .cons ha has => fun h => ⟨ha.cl h.1, has.cl h.2⟩
end

mutual
/-- A value evaluates to itself at no cost. -/
theorem Ev.val {e v k} : Ev P e v k → Ev P v v 0
  | .int i => .int i
  | .bool b => .bool b
  | .str s => .str s
  | .num s => .num s
  | .lam ts b => .lam ts b
  | .func h => .func h
  | .const _ _ hb => hb.val
  | .ctor hs hl ha => .ctor hs (by rw [ha.length]; exact hl) ha.val
  | .app _ _ _ hb => hb.val
  | .prim _ ho => by
    rcases primSem_lit ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .int _
    · exact .bool _
    · exact .str _
    · exact .num _
  | .iteT _ ha => ha.val
  | .iteF _ ha => ha.val
  | .mtch _ _ _ hb => hb.val
  | .lett _ hb => hb.val
theorem EvL.val {es vs k} : EvL P es vs k → EvL P vs vs 0
  | .nil => .nil
  | .cons ha has => .cons (k₁ := 0) (k₂ := 0) ha.val has.val
end

end TsProof
