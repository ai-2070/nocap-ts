/-
What the termination checker knows at a point in a body is true there, and a
call it lets through passes something smaller than the chosen parameter.
-/
import TsProof.Typed
namespace TsProof
variable {p : Prog} {P : Sem}

theorem idx_get {x : String} : {l : List String} → {j : Nat} → idx x l = some j → l[j]? = some x
  | [], _, h => by simp [idx] at h
  | y :: l, j, h => by
    simp only [idx] at h
    split at h
    · next hy => cases h; simp [hy]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j', h, rfl⟩ := h
      simpa using idx_get h

/-- A term refines itself when what its names stand for is refined. -/
theorem tr_le {ρ ρ' : String → C} (h1 : ClE ρ) (h2 : ClE ρ') (h : ∀ x, Le P (ρ x) (ρ' x)) (t : Term) : Le P (tr [] ρ t) (tr [] ρ' t) := by
  have e : ∀ {σ : String → C}, sub 0 (fun i => σ ((fvs t)[i]?.getD "")) (tr (fvs t) C.fv t) = tr [] σ t := by
    intro σ
    have := sub_tr (ns := fvs t) (τ := fun i => σ ((fvs t)[i]?.getD "")) (ρ := C.fv) cl_fv t []
    simp only [List.nil_append, List.length_nil] at this
    rw [this]
    refine tr_congr t [] (free_fvs t) fun x hx _ => ?_
    obtain ⟨i, hi⟩ := idx_some_mem hx
    simp [upd, hi, idx_get hi]
  rw [← e, ← e]
  exact Le.sub (fun i => ⟨h1 _, h2 _, h _⟩) _

theorem tr_clear {names : List String} {t : Term} (h : clear names t = true) {δ δ' : String → C} (hd : ∀ x, x ∉ names → δ' x = δ x) :
    tr [] δ' t = tr [] δ t := by
  refine tr_congr t [] (free_fvs t) fun x hx _ => hd x ?_
  simpa using (List.all_eq_true.1 h) x hx

/-- What is known is true. `V` is the value of the chosen parameter. -/
structure Knows (p : Prog) (g : Group) (V : C) (δ : String → C) (k : Known) : Prop where
  same : ∀ x ∈ k.same, δ x = V ∧ Ev p.sem V V 0 ∧ (g.parInt = true → ∃ n, V = .int n)
  small : ∀ x ∈ k.small, Ev p.sem (δ x) (δ x) 0 ∧ csize (δ x) < csize V
  facts : ∀ f ∈ k.facts, Tru p.sem δ f
  lets : ∀ q ∈ k.lets, Le p.sem (δ q.1) (tr [] δ q.2)

variable {g : Group} {V : C} {δ δ' : String → C} {k : Known}

theorem mem_without {x : String} {s ns : List String} : x ∈ without s ns ↔ x ∈ s ∧ x ∉ ns := by simp [without]

theorem Knows.drop (h : Knows p g V δ k) {names : List String} (hd : ∀ x, x ∉ names → δ' x = δ x) : Knows p g V δ' (k.drop names) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun f hf => ?_, fun q hq => ?_⟩
  · have hx := mem_without.1 hx; rw [hd x hx.2]; exact h.same x hx.1
  · have hx := mem_without.1 hx; rw [hd x hx.2]; exact h.small x hx.1
  · have hf := List.mem_filter.1 hf
    unfold Tru; rw [tr_clear hf.2 hd]; exact h.facts f hf.1
  · have hq := List.mem_filter.1 hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    rw [tr_clear hq.2.2 hd, hd q.1 (by simpa using hq.2.1)]; exact h.lets q hq.1

theorem Knows.fact (h : Knows p g V δ k) {c : Term} (hc : Tru p.sem δ c) : Knows p g V δ (k.fact c) :=
  ⟨h.same, h.small, fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · exact h.facts f hf
    · simp only [List.mem_singleton] at hf; subst hf; exact hc, h.lets⟩

theorem Knows.arm (h : Knows p g V δ k) {s : Term} {names : List String} (hd : ∀ x, x ∉ names → δ' x = δ x)
    (hs : k.part s = true → ∀ x ∈ names, Ev p.sem (δ' x) (δ' x) 0 ∧ csize (δ' x) < csize V) : Knows p g V δ' (k.arm s names) := by
  have hdr := h.drop hd
  unfold Known.arm
  simp only
  split
  · next hp =>
    refine ⟨hdr.same, fun x hx => ?_, hdr.facts, hdr.lets⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hs hp x hx
    · exact hdr.small x hx
  · exact hdr

/-- The value of a variable that is the parameter or a part of it. -/
theorem Knows.part_val (h : Knows p g V δ k) {y : String} (hy : (k.same.contains y || k.small.contains y) = true) :
    Ev p.sem (δ y) (δ y) 0 ∧ csize (δ y) ≤ csize V := by
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hy
  rcases hy with hy | hy
  · obtain ⟨e, h1, _⟩ := h.same y hy; rw [e]; exact ⟨h1, Nat.le_refl _⟩
  · have := h.small y hy; exact ⟨this.1, Nat.le_of_lt this.2⟩

theorem evL_self : {vs : List C} → {n : Nat} → EvL P vs vs n → ∀ w ∈ vs, Ev P w w 0
  | [], _, _, _, hw => by cases hw
  | a :: vs, _, h, w, hw => by
    cases h with
    | cons h1 h2 =>
      cases hw with
      | head => exact h1.val
      | tail _ hw => exact evL_self h2 w hw

/-- A field of a value is smaller than the value. -/
theorem field_small : (t : Term) → ∀ {y u}, fieldRoot t = some y → Ev P (δ y) (δ y) 0 → ClE δ → Evals P (tr [] δ t) u → csize u < csize (δ y) := by
  intro t y u hr hv hδ hu
  unfold fieldRoot at hr
  split at hr
  · next s h x =>
    split at hr
    · next hx =>
      obtain ⟨_, hu⟩ := hu
      simp only [tr, trB, List.map_cons, List.map_nil] at hu
      cases hu with
      | mtch hs ha hf hb =>
        simp only [arm] at ha
        split at ha
        · cases ha
          simp only [List.append_nil] at hb
          have hus := fieldsOf_mem hf
          obtain ⟨j, hj⟩ := idx_some_mem (show x ∈ (h.2.map (·.2)).reverse by simpa using hx)
          have hlt := idx_lt hj
          simp [hj, opn, sub] at hb
          next vs us _ _ _ =>
          have hm : nth us.reverse j ∈ us := by
            have : j < us.reverse.length := by simp only [List.length_reverse, List.length_map] at hlt ⊢; rw [hus.1]; simpa using hlt
            simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
            simp
          have hself : ∀ w ∈ vs, Ev P w w 0 := by
            have := hs.val
            cases this with
            | ctor _ _ hl => exact evL_self hl
          have hv' := hself _ (hus.2 _ hm)
          have e := (hv'.det hb).1
          subst e
          have hsz := csize_mem (hus.2 _ hm)
          split at hr
          · cases hr
            have := (hv.det hs).1
            rw [this]; simp only [csize]; omega
          · have := field_small s hr hv hδ ⟨_, hs⟩
            simp only [csize] at this; omega
        · cases ha
    · cases hr
  · cases hr
termination_by t => sizeOf t

theorem alias_val {s : List String} {v : Term} {u : C} (h : aliasOf s v = true) (hu : Evals P (tr [] δ v) u) (hv : ∀ y ∈ s, Ev P (δ y) (δ y) 0) : ∃ y ∈ s, u = δ y := by
  cases v <;> simp only [aliasOf, Bool.false_eq_true, List.contains_iff_mem] at h
  next y =>
  obtain ⟨_, hu⟩ := hu
  exact ⟨y, h, ((hv y h).det hu).1.symm⟩

/-- A term that is a part of the parameter has a smaller value. -/
theorem Knows.small_val (h : Knows p g V δ k) (hδ : ClE δ) {v : Term} {u : C} (hs : (aliasOf k.small v || k.field v) = true) (hu : Evals p.sem (tr [] δ v) u) :
    Ev p.sem u u 0 ∧ csize u < csize V := by
  refine ⟨hu.choose_spec.val, ?_⟩
  simp only [Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · obtain ⟨y, hy, rfl⟩ := alias_val hs hu fun y hy => (h.small y hy).1
    exact (h.small y hy).2
  · unfold Known.field at hs
    split at hs
    · next y hy =>
      have := h.part_val hs
      exact Nat.lt_of_lt_of_le (field_small v hy this.1 hδ hu) this.2
    · cases hs

/-- Replacing names by what they stand for only refines a term. -/
theorem Knows.subst (h : Knows p g V δ k) (hδ : ClE δ) {t t' : Term} (ht : TsProof.subst t k.lets = some t') : Le p.sem (tr [] δ t) (tr [] δ t') := by
  rw [subst_tr ht]
  refine tr_le hδ (fun x => ?_) (fun x => ?_) t
  · split
    · exact hδ.tr _
    · exact hδ x
  · split
    · next e he =>
      simp only [Env.get, Option.map_eq_some_iff] at he
      obtain ⟨q, hq, rfl⟩ := he
      have := h.lets q (List.mem_of_find?_eq_some hq)
      have e : q.1 = x := by simpa using List.find?_some hq
      rwa [e] at this
    · exact Le.refl (hδ x)

theorem Knows.bindLet (h : Knows p g V δ k) (hδ : ClE δ) {x : String} {v : Term} {u : C} (hu : Evals p.sem (tr [] δ v) u)
    (hx : δ' x = u) (hd : ∀ y, y ∉ [x] → δ' y = δ y) : Knows p g V δ' (k.bindLet x v) := by
  have hdr := h.drop hd
  unfold Known.bindLet
  refine ⟨fun y hy => ?_, fun y hy => ?_, hdr.facts, fun q hq => ?_⟩
  · simp only at hy
    split at hy
    · next ha =>
      cases hy with
      | head =>
        obtain ⟨z, hz, e⟩ := alias_val ha hu fun z hz => by obtain ⟨e, h1, _⟩ := h.same z hz; rw [e]; exact h1
        have := h.same z hz
        rw [hx, e]; exact this
      | tail _ hy => exact hdr.same y hy
    · exact hdr.same y hy
  · simp only at hy
    split at hy
    · next ha =>
      cases hy with
      | head => rw [hx]; exact h.small_val hδ ha hu
      | tail _ hy => exact hdr.small y hy
    · exact hdr.small y hy
  · simp only at hq
    split at hq
    · next v' hv' =>
      split at hq
      · exact hdr.lets q hq
      · next hnx =>
        rcases List.mem_append.1 hq with hq | hq
        · exact hdr.lets q hq
        · simp only [List.mem_singleton] at hq; subst hq
          have hc : clear [x] v' = true := by
            simp only [clear, List.all_eq_true, Bool.not_eq_true']
            intro y hy
            have : y ≠ x := fun e => hnx (by rw [← e]; simpa using hy)
            simpa using this
          simp only
          rw [hx, tr_clear hc hd]
          obtain ⟨_, hu⟩ := hu
          exact (Le.from_val hu (hδ.tr v)).trans (h.subst hδ hv')
    · exact hdr.lets q hq

/-- What `0 <= a && a < y` evaluates to. -/
theorem below_evals {ρ : String → C} {a : Term} {y : String} {m n : Int} (ha : Evals P (tr [] ρ a) (.int m)) (hy : ρ y = .int n) :
    Evals P (tr [] ρ (.ite (.prim .le [.int 0, a]) (.prim .lt [a, .var y]) FALSE)) (.bool (decide (0 ≤ m) && decide (m < n))) := by
  have hp1 : Evals P (tr [] ρ (.prim .le [.int 0, a])) (.bool (decide (0 ≤ m))) :=
    evals_prim.2 ⟨[.int 0, .int m], evalsL_cons.2 ⟨_, _, rfl, evals_int.2 rfl, evalsL_cons.2 ⟨_, _, rfl, ha, evalsL_nil.2 rfl⟩⟩, rfl⟩
  have hp2 : Evals P (tr [] ρ (.prim .lt [a, .var y])) (.bool (decide (m < n))) :=
    evals_prim.2 ⟨[.int m, .int n], evalsL_cons.2 ⟨_, _, rfl, ha, evalsL_cons.2 ⟨_, _, rfl, by simp only [tr, idx, hy]; exact evals_int.2 rfl, evalsL_nil.2 rfl⟩⟩, rfl⟩
  refine evals_ite.2 ?_
  cases hd : decide (0 ≤ m) with
  | true => rw [hd] at hp1; exact .inl ⟨hp1, by simpa using hp2⟩
  | false => rw [hd] at hp1; exact .inr ⟨hp1, by simp only [Bool.false_and]; exact evals_bool.2 rfl⟩

theorem below_size {m n : Int} (h : (decide (0 ≤ m) && decide (m < n)) = true) : csize (.int m) < csize (.int n) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [csize]; omega

/-- An integer that the facts show to be below the parameter is smaller. -/
theorem Knows.below (h : Knows p g V δ k) (hδ : ClE δ) {a : Term} {m : Int} (hb : k.below g a = true) (ha : Evals p.sem (tr [] δ a) (.int m)) :
    csize (.int m) < csize V := by
  unfold Known.below at hb
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hb
  obtain ⟨⟨hi, hs⟩, hb⟩ := hb
  obtain ⟨e, h1, h2⟩ := h.same _ hs
  obtain ⟨n, rfl⟩ := h2 hi
  split at hb
  · next a' ha' =>
    obtain ⟨j, ha⟩ := ha
    obtain ⟨w, j', hw, hle⟩ := (h.subst hδ ha').ev ha
    rw [hle.int] at hw
    have hf : ∀ t ∈ k.facts.filterMap (TsProof.subst · k.lets), Tru p.sem δ t := by
      intro t ht
      obtain ⟨f, hf, e⟩ := List.mem_filterMap.1 ht
      exact (h.subst hδ e).bool (h.facts f hf)
    exact below_size (decideArith_ok hf hb (below_evals ⟨_, hw⟩ e))
  · cases hb

end TsProof
