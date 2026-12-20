/-
Closed terms, parallel substitution for bound variables, and how it commutes
with the translation from named terms.
-/
import TsProof.Syntax
namespace TsProof

mutual
/-- Every bound variable is below `k`. -/
def Cl (k : Nat) : C → Prop
  | .bv i => i < k
  | .fv _ | .ref _ | .int _ | .bool _ | .str _ | .num _ => True
  | .ctor _ _ as => ClL k as
  | .lam ts b => Cl (k + ts.length) b
  | .app f as => Cl k f ∧ ClL k as
  | .prim _ as => ClL k as
  | .ite c a b => Cl k c ∧ Cl k a ∧ Cl k b
  | .mtch s hdr bs => Cl k s ∧ ClB k hdr bs
  | .lett v b => Cl k v ∧ Cl (k + 1) b
def ClL (k : Nat) : List C → Prop
  | [] => True
  | a :: as => Cl k a ∧ ClL k as
def ClB (k : Nat) : List (String × List String) → List C → Prop
  | h :: hs, b :: bs => Cl (k + h.2.length) b ∧ ClB k hs bs
  | _, _ => True
end

mutual
/-- Replaces bound variable `d + i` by `σ i`, under `d` binders. The `σ i` are closed, so nothing is shifted. -/
def sub (d : Nat) (σ : Nat → C) : C → C
  | .bv i => if i < d then .bv i else σ (i - d)
  | .fv x => .fv x
  | .ref f => .ref f
  | .int i => .int i
  | .bool b => .bool b
  | .str s => .str s
  | .num n => .num n
  | .ctor t ns as => .ctor t ns (subL d σ as)
  | .lam ts b => .lam ts (sub (d + ts.length) σ b)
  | .app f as => .app (sub d σ f) (subL d σ as)
  | .prim o as => .prim o (subL d σ as)
  | .ite c a b => .ite (sub d σ c) (sub d σ a) (sub d σ b)
  | .mtch s hdr bs => .mtch (sub d σ s) hdr (subB d σ hdr bs)
  | .lett v b => .lett (sub d σ v) (sub (d + 1) σ b)
def subL (d : Nat) (σ : Nat → C) : List C → List C
  | [] => []
  | a :: as => sub d σ a :: subL d σ as
def subB (d : Nat) (σ : Nat → C) : List (String × List String) → List C → List C
  | h :: hs, b :: bs => sub (d + h.2.length) σ b :: subB d σ hs bs
  | _, bs => bs
end

/-- A term without a value, for positions that are out of range. -/
abbrev bot : C := .fv ""

/-- The values of `vs` by position. -/
def nth (vs : List C) (i : Nat) : C := vs.getD i bot

/-- Puts `vs` for the bound variables `0, 1, ...`. -/
def opn (vs : List C) (b : C) : C := sub 0 (nth vs) b

@[simp] theorem subL_eq_map (d σ) (as : List C) : subL d σ as = as.map (sub d σ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [subL, ih]

theorem clL_iff (k) (as : List C) : ClL k as ↔ ∀ a ∈ as, Cl k a := by
  induction as with
  | nil => simp [ClL]
  | cons a as ih => simp [ClL, ih]

mutual
theorem Cl.mono {k m : Nat} (h : k ≤ m) : (t : C) → Cl k t → Cl m t := by
  intro t ht
  cases t <;> simp only [Cl] at ht ⊢
  · exact Nat.lt_of_lt_of_le ht h
  · exact ClL.mono h _ ht
  · exact Cl.mono (Nat.add_le_add_right h _) _ ht
  · exact ⟨Cl.mono h _ ht.1, ClL.mono h _ ht.2⟩
  · exact ClL.mono h _ ht
  · exact ⟨Cl.mono h _ ht.1, Cl.mono h _ ht.2.1, Cl.mono h _ ht.2.2⟩
  · exact ⟨Cl.mono h _ ht.1, ClB.mono h _ _ ht.2⟩
  · exact ⟨Cl.mono h _ ht.1, Cl.mono (Nat.add_le_add_right h _) _ ht.2⟩
theorem ClL.mono {k m : Nat} (h : k ≤ m) : (ts : List C) → ClL k ts → ClL m ts := by
  intro ts ht
  cases ts with
  | nil => trivial
  | cons a as => exact ⟨Cl.mono h _ ht.1, ClL.mono h _ ht.2⟩
theorem ClB.mono {k m : Nat} (h : k ≤ m) : (hs : List (String × List String)) → (ts : List C) → ClB k hs ts → ClB m hs ts := by
  intro hs ts ht
  cases ts with
  | nil => cases hs <;> simp [ClB]
  | cons a as =>
    cases hs with
    | nil => simp [ClB]
    | cons h' hs => exact ⟨Cl.mono (Nat.add_le_add_right h _) _ ht.1, ClB.mono h _ _ ht.2⟩
end

mutual
/-- Substitution leaves a closed term alone. -/
theorem sub_cl {d : Nat} {σ : Nat → C} : (t : C) → Cl d t → sub d σ t = t := by
  intro t ht
  cases t <;> simp only [Cl, sub] at ht ⊢
  · simp [ht]
  · rw [subL_cl _ ht]
  · rw [sub_cl _ ht]
  · rw [sub_cl _ ht.1, subL_cl _ ht.2]
  · rw [subL_cl _ ht]
  · rw [sub_cl _ ht.1, sub_cl _ ht.2.1, sub_cl _ ht.2.2]
  · rw [sub_cl _ ht.1]
    congr 1
    exact subB_cl _ _ ht.2
  · rw [sub_cl _ ht.1, sub_cl _ ht.2]
theorem subL_cl {d : Nat} {σ : Nat → C} : (ts : List C) → ClL d ts → subL d σ ts = ts := by
  intro ts ht
  cases ts with
  | nil => rfl
  | cons a as => rw [subL, sub_cl _ ht.1, subL_cl _ ht.2]
theorem subB_cl {d : Nat} {σ : Nat → C} : (hs : List (String × List String)) → (ts : List C) → ClB d hs ts → subB d σ hs ts = ts := by
  intro hs ts ht
  cases ts with
  | nil => cases hs <;> rfl
  | cons a as =>
    cases hs with
    | nil => rfl
    | cons h' hs => rw [subB, sub_cl _ ht.1, subB_cl _ _ ht.2]
end

/-- `τ` for the first `n` bound variables, `σ` for the rest. -/
def scons (n : Nat) (τ σ : Nat → C) (i : Nat) : C := if i < n then τ i else σ (i - n)

mutual
/-- Substituting under a binder and then for that binder is substituting once. -/
theorem sub_sub {n : Nat} {τ σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (t : C) → (d : Nat) →
    sub d τ (sub (d + n) σ t) = sub d (scons n τ σ) t := by
  intro t d
  cases t with
  | bv i =>
    by_cases h1 : i < d + n
    · by_cases h2 : i < d
      · simp [sub, h1, h2]
      · have : i - d < n := by omega
        simp [sub, h1, h2, scons, this]
    · have h2 : ¬ i < d := by omega
      have h3 : ¬ i - d < n := by omega
      have h4 : i - d - n = i - (d + n) := by omega
      simp only [sub, h1, h2, scons, h3, ite_false, h4]
      exact sub_cl _ (Cl.mono (Nat.zero_le _) _ (hσ _))
  | fv | ref | int | bool | str | num => rfl
  | ctor _ _ as => simp only [sub]; rw [subL_sub hσ]
  | lam ts b =>
    simp only [sub]
    rw [show d + n + ts.length = (d + ts.length) + n by omega, sub_sub hσ]
  | app f as => simp only [sub]; rw [sub_sub hσ, subL_sub hσ]
  | prim _ as => simp only [sub]; rw [subL_sub hσ]
  | ite c a b => simp only [sub]; rw [sub_sub hσ, sub_sub hσ, sub_sub hσ]
  | mtch s hdr bs => simp only [sub]; rw [sub_sub hσ, subB_sub hσ]
  | lett v b =>
    simp only [sub]
    rw [show d + n + 1 = (d + 1) + n by omega, sub_sub hσ, sub_sub hσ]
theorem subL_sub {n : Nat} {τ σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (ts : List C) → (d : Nat) →
    subL d τ (subL (d + n) σ ts) = subL d (scons n τ σ) ts := by
  intro ts d
  cases ts with
  | nil => rfl
  | cons a as => simp only [subL]; rw [sub_sub hσ, subL_sub hσ]
theorem subB_sub {n : Nat} {τ σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (hs : List (String × List String)) → (ts : List C) → (d : Nat) →
    subB d τ hs (subB (d + n) σ hs ts) = subB d (scons n τ σ) hs ts := by
  intro hs ts d
  cases ts with
  | nil => cases hs <;> rfl
  | cons a as =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [subB]
      rw [show d + n + h.2.length = (d + h.2.length) + n by omega, sub_sub hσ, subB_sub hσ]
end

mutual
/-- A substitution by closed terms closes a term. -/
theorem cl_sub {σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (t : C) → (d : Nat) → Cl d (sub d σ t) := by
  intro t d
  cases t with
  | bv i =>
    by_cases h : i < d
    · simp [sub, h, Cl]
    · simp only [sub, h, ite_false]; exact Cl.mono (Nat.zero_le _) _ (hσ _)
  | fv | ref | int | bool | str | num => trivial
  | ctor _ _ as => exact cl_subL hσ as d
  | lam ts b => exact cl_sub hσ b _
  | app f as => exact ⟨cl_sub hσ f d, cl_subL hσ as d⟩
  | prim _ as => exact cl_subL hσ as d
  | ite c a b => exact ⟨cl_sub hσ c d, cl_sub hσ a d, cl_sub hσ b d⟩
  | mtch s hdr bs => exact ⟨cl_sub hσ s d, cl_subB hσ hdr bs d⟩
  | lett v b => exact ⟨cl_sub hσ v d, cl_sub hσ b _⟩
theorem cl_subL {σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (ts : List C) → (d : Nat) → ClL d (subL d σ ts) := by
  intro ts d
  cases ts with
  | nil => trivial
  | cons a as => exact ⟨cl_sub hσ a d, cl_subL hσ as d⟩
theorem cl_subB {σ : Nat → C} (hσ : ∀ i, Cl 0 (σ i)) : (hs : List (String × List String)) → (ts : List C) → (d : Nat) → ClB d hs (subB d σ hs ts) := by
  intro hs ts d
  cases ts with
  | nil => cases hs <;> simp [subB, ClB]
  | cons a as =>
    cases hs with
    | nil => simp [subB, ClB]
    | cons h hs => exact ⟨cl_sub hσ a _, cl_subB hσ hs as d⟩
end

theorem nth_cl {vs : List C} (h : ∀ v ∈ vs, Cl 0 v) (i : Nat) : Cl 0 (nth vs i) := by
  unfold nth
  by_cases hi : i < vs.length
  · simp [List.getD, hi]; exact h _ (List.getElem_mem hi)
  · simp [List.getD, hi, Cl]

theorem opn_cl {vs : List C} (h : ∀ v ∈ vs, Cl 0 v) (b : C) : Cl 0 (opn vs b) := cl_sub (nth_cl h) b 0

/-- Opening after a substitution under the binder. -/
theorem opn_sub {vs : List C} {σ : Nat → C} {n : Nat} (hσ : ∀ i, Cl 0 (σ i)) (b : C) :
    opn vs (sub n σ b) = sub 0 (scons n (nth vs) σ) b := by
  have := sub_sub (τ := nth vs) (n := n) hσ b 0
  simpa [opn] using this

/-! ### Named environments -/

/-- Updates `ρ` so that the names `ns`, innermost first, stand for `τ`. -/
def upd (ns : List String) (τ : Nat → C) (ρ : String → C) (x : String) : C :=
  match idx x ns with
  | some i => τ i
  | none => ρ x

theorem idx_lt {x : String} : {ns : List String} → {i : Nat} → idx x ns = some i → i < ns.length
  | y :: ys, i, h => by
    simp only [idx] at h
    split at h
    · cases h; simp
    · cases h' : idx x ys with
      | none => simp [h'] at h
      | some j => simp [h'] at h; subst h; have := idx_lt h'; simp; omega

theorem idx_none {x : String} : {ns : List String} → (idx x ns = none ↔ x ∉ ns)
  | [] => by simp [idx]
  | y :: ys => by
    simp only [idx]
    split
    · next h => simp [h]
    · next h => simp [idx_none (ns := ys), h]

theorem idx_append (x : String) (as bs : List String) :
    idx x (as ++ bs) = match idx x as with
      | some i => some i
      | none => (idx x bs).map (· + as.length) := by
  induction as with
  | nil => simp [idx]
  | cons a as ih =>
    simp only [List.cons_append, idx, ih]
    split
    · rfl
    · cases idx x as with
      | some i => simp
      | none => cases idx x bs <;> simp; omega

theorem sortF_map {α β} (f : α → β) (ps : List (String × α)) :
    sortF (ps.map fun p => (p.1, f p.2)) = (sortF ps).map fun p => (p.1, f p.2) := by
  have hi : ∀ (p : String × α) qs, insF (p.1, f p.2) (qs.map fun p => (p.1, f p.2)) = (insF p qs).map fun p => (p.1, f p.2) := by
    intro p qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, insF]
      split
      · simp
      · simp [ih]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, sortF, ih, hi]

theorem zip_map_right' {α β γ} (f : β → γ) (as : List α) (bs : List β) :
    as.zip (bs.map f) = (as.zip bs).map fun p => (p.1, f p.2) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih => cases bs <;> simp [ih]

mutual
/-- Substituting for the outermost names of the scope is updating the environment. -/
theorem sub_tr {ns : List String} {τ : Nat → C} {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) : (t : Term) → (sc : List String) →
    sub sc.length τ (tr (sc ++ ns) ρ t) = tr sc (upd ns τ ρ) t := by
  intro t sc
  cases t with
  | var x =>
    simp only [tr, idx_append]
    cases h : idx x sc with
    | some i => simp [sub, idx_lt h]
    | none =>
      simp only [upd]
      cases h' : idx x ns with
      | some j => simp [sub]; intro h; omega
      | none => simp; exact sub_cl _ (Cl.mono (Nat.zero_le _) _ (hρ _))
  | ref | int | bool | str | num => rfl
  | ctor t ms as =>
    simp only [tr, sub]
    have h := subL_tr (τ := τ) (ns := ns) hρ as sc
    rw [← h]
    simp only [subL_eq_map, zip_map_right', sortF_map, List.map_map]
    rfl
  | lam ps b =>
    simp only [tr, sub]
    have := sub_tr (τ := τ) (ns := ns) hρ b ((ps.map (·.1)).reverse ++ sc)
    rw [← this]
    simp [Nat.add_comm]
  | app f as => simp only [tr, sub]; rw [sub_tr hρ, subL_tr hρ]
  | prim o as => simp only [tr, sub]; rw [subL_tr hρ]
  | ite c a b => simp only [tr, sub]; rw [sub_tr hρ, sub_tr hρ, sub_tr hρ]
  | mtch s hdr bs => simp only [tr, sub]; rw [sub_tr hρ, subB_tr hρ]
  | lett x ty v b =>
    simp only [tr, sub]
    have := sub_tr (τ := τ) (ns := ns) hρ b (x :: sc)
    rw [sub_tr hρ, ← this]
    simp
theorem subL_tr {ns : List String} {τ : Nat → C} {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) : (ts : List Term) → (sc : List String) →
    subL sc.length τ (trL (sc ++ ns) ρ ts) = trL sc (upd ns τ ρ) ts := by
  intro ts sc
  cases ts with
  | nil => rfl
  | cons a as => simp only [trL, subL]; rw [sub_tr hρ, subL_tr hρ]
theorem subB_tr {ns : List String} {τ : Nat → C} {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) :
    (hs : List (String × List (String × String))) → (ts : List Term) → (sc : List String) →
    subB sc.length τ (hs.map fun h => (h.1, h.2.map (·.1))) (trB (sc ++ ns) ρ hs ts) = trB sc (upd ns τ ρ) hs ts := by
  intro hs ts sc
  cases hs with
  | nil => simp [trB, subB]
  | cons h hs =>
    cases ts with
    | nil => simp [trB, subB]
    | cons a as =>
      simp only [trB, subB, List.map_cons]
      have := sub_tr (τ := τ) (ns := ns) hρ a ((h.2.map (·.2)).reverse ++ sc)
      rw [subB_tr hρ, ← this]
      simp [Nat.add_comm]
end

/-- Opening the body of a binder that binds `ns`. -/
theorem opn_tr {ns : List String} {vs : List C} {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) (b : Term) :
    opn vs (tr ns ρ b) = tr [] (upd ns (nth vs) ρ) b := by
  have := sub_tr (τ := nth vs) (ns := ns) hρ b []
  simpa [opn] using this

mutual
/-- Replacing free names in a key gives the translation. -/
def inst (ρ : String → C) : C → C
  | .fv x => ρ x
  | .bv i => .bv i
  | .ref f => .ref f
  | .int i => .int i
  | .bool b => .bool b
  | .str s => .str s
  | .num n => .num n
  | .ctor t ns as => .ctor t ns (instL ρ as)
  | .lam ts b => .lam ts (inst ρ b)
  | .app f as => .app (inst ρ f) (instL ρ as)
  | .prim o as => .prim o (instL ρ as)
  | .ite c a b => .ite (inst ρ c) (inst ρ a) (inst ρ b)
  | .mtch s hdr bs => .mtch (inst ρ s) hdr (instL ρ bs)
  | .lett v b => .lett (inst ρ v) (inst ρ b)
def instL (ρ : String → C) : List C → List C
  | [] => []
  | a :: as => inst ρ a :: instL ρ as
end

theorem instL_eq_map (ρ) (as : List C) : instL ρ as = as.map (inst ρ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [instL, ih]

mutual
theorem inst_tr (ρ : String → C) : (t : Term) → (sc : List String) → inst ρ (tr sc C.fv t) = tr sc ρ t := by
  intro t sc
  cases t with
  | var x => simp only [tr]; cases idx x sc <;> rfl
  | ref | int | bool | str | num => rfl
  | ctor t ms as =>
    simp only [tr, inst]
    rw [← instL_tr ρ as sc]
    simp only [instL_eq_map, zip_map_right', sortF_map, List.map_map]
    rfl
  | lam ps b => simp only [tr, inst]; rw [inst_tr]
  | app f as => simp only [tr, inst]; rw [inst_tr, instL_tr]
  | prim o as => simp only [tr, inst]; rw [instL_tr]
  | ite c a b => simp only [tr, inst]; rw [inst_tr, inst_tr, inst_tr]
  | mtch s hdr bs => simp only [tr, inst]; rw [inst_tr, instB_tr]
  | lett x ty v b => simp only [tr, inst]; rw [inst_tr, inst_tr]
theorem instL_tr (ρ : String → C) : (ts : List Term) → (sc : List String) → instL ρ (trL sc C.fv ts) = trL sc ρ ts := by
  intro ts sc
  cases ts with
  | nil => rfl
  | cons a as => simp only [trL, instL]; rw [inst_tr, instL_tr]
theorem instB_tr (ρ : String → C) : (hs : List (String × List (String × String))) → (ts : List Term) → (sc : List String) →
    instL ρ (trB sc C.fv hs ts) = trB sc ρ hs ts := by
  intro hs ts sc
  cases hs with
  | nil => simp [trB, instL]
  | cons h hs =>
    cases ts with
    | nil => simp [trB, instL]
    | cons a as => simp only [trB, instL]; rw [inst_tr, instB_tr]
end

/-- **Equal keys, equal meaning**, in every environment. -/
theorem tr_of_key {t u : Term} (h : key t = key u) (ρ : String → C) : tr [] ρ t = tr [] ρ u := by
  rw [← inst_tr ρ t [], ← inst_tr ρ u []]
  exact congrArg (inst ρ) h

mutual
theorem tr_cl {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) : (t : Term) → (sc : List String) → Cl sc.length (tr sc ρ t) := by
  intro t sc
  cases t with
  | var x =>
    simp only [tr]
    cases h : idx x sc with
    | some i => exact idx_lt h
    | none => exact Cl.mono (Nat.zero_le _) _ (hρ x)
  | ref | int | bool | str | num => trivial
  | ctor t ms as =>
    simp only [tr, Cl, clL_iff]
    have h := (clL_iff _ _).1 (trL_cl hρ as sc)
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have hm : ∀ (q : String × C) (l : List (String × C)), p ∈ insF q l → p = q ∨ p ∈ l := by
      intro q l
      induction l with
      | nil => simp [insF]
      | cons r l ih =>
        simp only [insF]
        split
        · simp
        · simp only [List.mem_cons]
          rintro (h | h)
          · exact .inr (.inl h)
          · rcases ih h with h | h
            · exact .inl h
            · exact .inr (.inr h)
    have hs : ∀ l : List (String × C), p ∈ sortF l → p ∈ l := by
      intro l
      induction l with
      | nil => simp [sortF]
      | cons r l ih =>
        intro h
        rcases hm _ _ h with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ (ih h)
    exact h _ (List.of_mem_zip (hs _ hp)).2
  | lam ps b => have := tr_cl hρ b ((ps.map (·.1)).reverse ++ sc); simpa [tr, Cl, Nat.add_comm] using this
  | app f as => exact ⟨tr_cl hρ f sc, trL_cl hρ as sc⟩
  | prim o as => exact trL_cl hρ as sc
  | ite c a b => exact ⟨tr_cl hρ c sc, tr_cl hρ a sc, tr_cl hρ b sc⟩
  | mtch s hdr bs => exact ⟨tr_cl hρ s sc, trB_cl hρ hdr bs sc⟩
  | lett x ty v b => exact ⟨tr_cl hρ v sc, tr_cl hρ b (x :: sc)⟩
theorem trL_cl {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) : (ts : List Term) → (sc : List String) → ClL sc.length (trL sc ρ ts) := by
  intro ts sc
  cases ts with
  | nil => trivial
  | cons a as => exact ⟨tr_cl hρ a sc, trL_cl hρ as sc⟩
theorem trB_cl {ρ : String → C} (hρ : ∀ x, Cl 0 (ρ x)) : (hs : List (String × List (String × String))) → (ts : List Term) → (sc : List String) →
    ClB sc.length (hs.map fun h => (h.1, h.2.map (·.1))) (trB sc ρ hs ts) := by
  intro hs ts sc
  cases hs with
  | nil => simp [trB, ClB]
  | cons h hs =>
    cases ts with
    | nil => simp [trB, ClB]
    | cons a as =>
      refine ⟨?_, trB_cl hρ hs as sc⟩
      have := tr_cl hρ a ((h.2.map (·.2)).reverse ++ sc)
      simpa [Nat.add_comm] using this
end

end TsProof
