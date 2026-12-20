/-
Free names of a term, as a predicate: `FreeIn A t` says every free name of `t`
satisfies `A`. Only those names matter for the meaning of `t`.
-/
import TsProof.Subst
namespace TsProof

mutual
def FreeIn (A : String → Prop) : Term → Prop
  | .var x => A x
  | .ref _ | .int _ | .bool _ | .str _ | .num _ => True
  | .ctor _ _ as => FreeInL A as
  | .lam ps b => FreeIn (fun x => x ∈ ps.map (·.1) ∨ A x) b
  | .app f as => FreeIn A f ∧ FreeInL A as
  | .prim _ as => FreeInL A as
  | .ite c a b => FreeIn A c ∧ FreeIn A a ∧ FreeIn A b
  | .mtch s hdr bs => FreeIn A s ∧ FreeInB A hdr bs
  | .lett x _ v b => FreeIn A v ∧ FreeIn (fun y => y = x ∨ A y) b
def FreeInL (A : String → Prop) : List Term → Prop
  | [] => True
  | t :: ts => FreeIn A t ∧ FreeInL A ts
/-- Arms that have no header, or headers that have no arm, do not count: they can never be reached. -/
def FreeInB (A : String → Prop) : List (String × List (String × String)) → List Term → Prop
  | h :: hs, t :: ts => FreeIn (fun x => x ∈ h.2.map (·.2) ∨ A x) t ∧ FreeInB A hs ts
  | _, _ => True
end

theorem freeInL_iff {A} {ts : List Term} : FreeInL A ts ↔ ∀ t ∈ ts, FreeIn A t := by
  induction ts with
  | nil => simp [FreeInL]
  | cons t ts ih => simp [FreeInL, ih]

mutual
theorem FreeIn.mono {A B : String → Prop} (h : ∀ x, A x → B x) : (t : Term) → FreeIn A t → FreeIn B t := by
  intro t ht
  cases t with
  | var x => exact h _ ht
  | ref | int | bool | str | num => trivial
  | ctor _ _ as => exact FreeInL.mono h as ht
  | lam ps b => exact FreeIn.mono (fun x hx => hx.imp id (h x)) b ht
  | app f as => exact ⟨FreeIn.mono h f ht.1, FreeInL.mono h as ht.2⟩
  | prim _ as => exact FreeInL.mono h as ht
  | ite c a b => exact ⟨FreeIn.mono h c ht.1, FreeIn.mono h a ht.2.1, FreeIn.mono h b ht.2.2⟩
  | mtch s hdr bs => exact ⟨FreeIn.mono h s ht.1, FreeInB.mono h hdr bs ht.2⟩
  | lett x ty v b => exact ⟨FreeIn.mono h v ht.1, FreeIn.mono (fun x hx => hx.imp id (h x)) b ht.2⟩
theorem FreeInL.mono {A B : String → Prop} (h : ∀ x, A x → B x) : (ts : List Term) → FreeInL A ts → FreeInL B ts := by
  intro ts ht
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨FreeIn.mono h t ht.1, FreeInL.mono h ts ht.2⟩
theorem FreeInB.mono {A B : String → Prop} (h : ∀ x, A x → B x) : (hs : List (String × List (String × String))) → (ts : List Term) → FreeInB A hs ts → FreeInB B hs ts := by
  intro hs ts ht
  cases ts with
  | nil => cases hs <;> simp [FreeInB]
  | cons t ts =>
    cases hs with
    | nil => simp [FreeInB]
    | cons hd hs => exact ⟨FreeIn.mono (fun x hx => hx.imp id (h x)) t ht.1, FreeInB.mono h hs ts ht.2⟩
end

mutual
/-- The translation only looks at free names. -/
theorem tr_congr {A : String → Prop} {ρ ρ' : String → C} : (t : Term) → (sc : List String) → FreeIn A t →
    (∀ x, A x → x ∉ sc → ρ x = ρ' x) → tr sc ρ t = tr sc ρ' t := by
  intro t sc ht h
  cases t with
  | var x =>
    simp only [tr]
    cases hx : idx x sc with
    | some i => rfl
    | none => exact h x ht (idx_none.1 hx)
  | ref | int | bool | str | num => rfl
  | ctor t ns as => simp only [tr]; rw [trL_congr as sc ht h]
  | lam ps b =>
    simp only [tr]
    rw [tr_congr b _ ht]
    intro x hx hn
    simp only [List.mem_append, List.mem_reverse, not_or] at hn
    exact h x (hx.resolve_left hn.1) hn.2
  | app f as => simp only [tr]; rw [tr_congr f sc ht.1 h, trL_congr as sc ht.2 h]
  | prim o as => simp only [tr]; rw [trL_congr as sc ht h]
  | ite c a b => simp only [tr]; rw [tr_congr c sc ht.1 h, tr_congr a sc ht.2.1 h, tr_congr b sc ht.2.2 h]
  | mtch s hdr bs => simp only [tr]; rw [tr_congr s sc ht.1 h, trB_congr hdr bs sc ht.2 h]
  | lett x ty v b =>
    simp only [tr]
    rw [tr_congr v sc ht.1 h, tr_congr b _ ht.2]
    intro y hy hn
    simp only [List.mem_cons, not_or] at hn
    exact h y (hy.resolve_left hn.1) hn.2
theorem trL_congr {A : String → Prop} {ρ ρ' : String → C} : (ts : List Term) → (sc : List String) → FreeInL A ts →
    (∀ x, A x → x ∉ sc → ρ x = ρ' x) → trL sc ρ ts = trL sc ρ' ts := by
  intro ts sc ht h
  cases ts with
  | nil => rfl
  | cons t ts => simp only [trL]; rw [tr_congr t sc ht.1 h, trL_congr ts sc ht.2 h]
theorem trB_congr {A : String → Prop} {ρ ρ' : String → C} : (hs : List (String × List (String × String))) → (ts : List Term) → (sc : List String) →
    FreeInB A hs ts → (∀ x, A x → x ∉ sc → ρ x = ρ' x) → trB sc ρ hs ts = trB sc ρ' hs ts := by
  intro hs ts sc ht h
  cases hs with
  | nil => simp [trB]
  | cons hd hs =>
    cases ts with
    | nil => simp [trB]
    | cons t ts =>
      simp only [trB]
      rw [trB_congr hs ts sc ht.2 h, tr_congr t _ ht.1]
      intro x hx hn
      simp only [List.mem_append, List.mem_reverse, not_or] at hn
      exact h x (hx.resolve_left hn.1) hn.2
end

theorem trL_eq_map (sc ρ) (ts : List Term) : trL sc ρ ts = ts.map (tr sc ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [trL, ih]

/-- A name that is not free may stand for anything. -/
theorem tr_upd {A : String → Prop} {ns : List String} {τ : Nat → C} {ρ : String → C} {t : Term} (ht : FreeIn A t)
    (h : ∀ x ∈ ns, ¬ A x) : tr [] (upd ns τ ρ) t = tr [] ρ t := by
  apply tr_congr t [] ht
  intro x hx _
  have : idx x ns = none := idx_none.2 fun hm => h x hm hx
  simp [upd, this]

end TsProof
