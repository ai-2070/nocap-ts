/-
`replaceAll` is correct: replacing a term by one that refines it, anywhere in
a term, refines the whole.
-/
import TsProof.NormOk
namespace TsProof

mutual
theorem free_fvs : (t : Term) → FreeIn (fun x => x ∈ fvs t) t := by
  intro t
  cases t with
  | var x => simp [FreeIn, fvs]
  | ref | int | bool | str | num => trivial
  | ctor _ _ as => exact free_fvsL as
  | lam ps b =>
    refine (free_fvs b).mono (fun x hx => ?_) _
    by_cases h : x ∈ ps.map (·.1)
    · exact .inl h
    · refine .inr ?_; simp only [fvs, List.mem_filter]; exact ⟨hx, by simpa using h⟩
  | app f as => exact ⟨(free_fvs f).mono (fun x hx => by simp [fvs, hx]) _, (free_fvsL as).mono (fun x hx => by simp [fvs, hx]) _⟩
  | prim _ as => exact free_fvsL as
  | ite c a b => exact ⟨(free_fvs c).mono (fun x hx => by simp [fvs, hx]) _, (free_fvs a).mono (fun x hx => by simp [fvs, hx]) _, (free_fvs b).mono (fun x hx => by simp [fvs, hx]) _⟩
  | mtch s hdr bs => exact ⟨(free_fvs s).mono (fun x hx => by simp [fvs, hx]) _, (free_fvsB hdr bs).mono (fun x hx => by simp [fvs, hx]) _ _⟩
  | lett x ty v b =>
    refine ⟨(free_fvs v).mono (fun x hx => by simp [fvs, hx]) _, (free_fvs b).mono (fun y hy => ?_) _⟩
    by_cases h : y = x
    · exact .inl h
    · refine .inr ?_; simp [fvs, hy, h]
theorem free_fvsL : (ts : List Term) → FreeInL (fun x => x ∈ fvsL ts) ts := by
  intro ts
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨(free_fvs t).mono (fun x hx => by simp [fvsL, hx]) _, (free_fvsL ts).mono (fun x hx => by simp [fvsL, hx]) _⟩
theorem free_fvsB : (hs : List (String × List (String × String))) → (ts : List Term) → FreeInB (fun x => x ∈ fvsB hs ts) hs ts := by
  intro hs ts
  cases hs with
  | nil => simp [FreeInB]
  | cons h hs =>
    cases ts with
    | nil => simp [FreeInB]
    | cons t ts =>
      refine ⟨(free_fvs t).mono (fun x hx => ?_) _, (free_fvsB hs ts).mono (fun x hx => by simp [fvsB, hx]) _ _⟩
      by_cases h' : x ∈ h.2.map (·.2)
      · exact .inl h'
      · refine .inr ?_; simp only [fvsB, List.mem_append, List.mem_filter]; exact .inl ⟨hx, by simpa using h'⟩
end

variable {P : Sem}

theorem Le.ite {c c' a a' b b' : C} (hc : Le P c c') (ha : Le P a a') (hb : Le P b b') (hcl : Cl 0 (.ite c' a' b')) : Le P (.ite c a b) (.ite c' a' b') :=
  iteLe hc (fun h => ha.trans ((ite_take hcl).1 h)) (fun h => hb.trans ((ite_take hcl).2 h))

theorem not_any {xs free : List String} (h : ¬ (xs.any free.contains) = true) : ∀ x ∈ xs, x ∉ free := by
  intro x hx hf
  exact h (List.any_eq_true.2 ⟨x, hx, by simpa using hf⟩)

section
variable (src dst : Term)

/-- `src` may be replaced by `dst` when names have the meaning `ρ` gives them. -/
def Good (P : Sem) (ρ : String → C) : Prop := ClE ρ ∧ Le P (tr [] ρ src) (tr [] ρ dst)

variable {src dst}

theorem Good.upd {ρ} (h : Good src dst P ρ) {ns vs} (hv : ClL 0 vs) (hn : ∀ x ∈ ns, x ∉ fvs src ++ fvs dst) : Good src dst P (upd ns (nth vs) ρ) := by
  refine ⟨h.1.upd hv, ?_⟩
  rw [tr_upd (free_fvs src) fun x hx hm => hn x hx (by simp [hm]), tr_upd (free_fvs dst) fun x hx hm => hn x hx (by simp [hm])]
  exact h.2

theorem hit_le {ρ t r} (h : Good src dst P ρ) (hr : Le P (tr [] ρ t) (tr [] ρ r.1)) : Le P (tr [] ρ t) (tr [] ρ (hit src dst t r).1) := by
  unfold hit
  split
  · next hk => rw [tr_of_key (keyEq_iff hk) ρ]; exact h.2
  · exact hr

abbrev fs' (src dst : Term) := fvs src ++ fvs dst

theorem revCl {vs : List C} (h : ClL 0 vs) : ClL 0 vs.reverse := (clL_iff _ _).2 fun v hv => (clL_iff _ _).1 h v (by simpa using hv)

mutual
theorem repl_le : (t : Term) → ∀ {ρ}, Good src dst P ρ → Le P (tr [] ρ t) (tr [] ρ (repl src dst (fs' src dst) t).1) := by
  intro t ρ h
  cases t with
  | var x => exact hit_le h (Le.refl (h.1.tr (.var x)))
  | ref x => exact hit_le h (Le.refl (h.1.tr (.ref x)))
  | int x => exact hit_le h (Le.refl (h.1.tr (.int x)))
  | bool x => exact hit_le h (Le.refl (h.1.tr (.bool x)))
  | str x => exact hit_le h (Le.refl (h.1.tr (.str x)))
  | num x => exact hit_le h (Le.refl (h.1.tr (.num x)))
  | ctor t ns as =>
    refine hit_le h ?_
    obtain ⟨h1, h2⟩ := (replL_le as h).sort ns
    simp only [tr]
    rw [h1]; exact Le.ctor h2.leL
  | app f as => exact hit_le h (Le.app (repl_le f h) (replL_le as h).leL)
  | prim o as => exact hit_le h (Le.prim (replL_le as h).leL)
  | ite c a b => exact hit_le h (Le.ite (repl_le c h) (repl_le a h) (repl_le b h) (h.1.tr (.ite _ _ _)))
  | lam ps b =>
    refine hit_le h ?_
    split
    · exact Le.refl (h.1.tr (.lam ps b))
    · next hn =>
      have hn := not_any hn
      simp only [tr, List.append_nil]
      refine Le.lam rfl ?_ ?_ fun vs hv hc hl => ?_
      · have := tr_cl h.1 b (ps.map (·.1)).reverse; simpa using this
      · have := tr_cl h.1 (repl src dst (fs' src dst) b).1 (ps.map (·.1)).reverse; simpa using this
      · rw [opn_tr h.1, opn_tr h.1]
        exact repl_le b (h.upd (revCl hc) (by simpa using hn))
  | lett x ty v b =>
    refine hit_le h ?_
    have hv := repl_le v h
    have step : ∀ b', (∀ u, Cl 0 u → Le P (opn [u] (tr [x] ρ b)) (opn [u] (tr [x] ρ b'))) →
        Le P (tr [] ρ (.lett x ty v b)) (tr [] ρ (.lett x ty (repl src dst (fs' src dst) v).1 b')) := by
      intro b' hb
      refine Le.of_ev fun w k hw => ?_
      simp only [tr] at hw
      cases hw with
      | lett e1 e2 =>
        obtain ⟨u', j, e1', hu⟩ := hv.ev e1
        have hc := e1'.cl (h.1.tr _)
        obtain ⟨w', j', e2', hw⟩ := ((Le.opn (P := P) (fun n => .cons (hu n) .nil) (tr [x] ρ b)).trans (hb u' hc)).ev e2
        exact ⟨w', _, .lett e1' e2', hw⟩
    simp only
    split
    · exact step b fun u hu => Le.refl (opn_cl (by simpa using hu) _)
    · next hn =>
      refine step _ fun u hu => ?_
      rw [opn_tr h.1, opn_tr h.1]
      exact repl_le b (h.upd (vs := [u]) ⟨hu, trivial⟩ (by simpa using hn))
  | mtch s hdr bs =>
    refine hit_le h (Le.of_ev fun w k hw => ?_)
    simp only [tr] at hw
    cases hw with
    | mtch e1 e2 e3 e4 =>
      obtain ⟨u, j, e1', hu⟩ := (repl_le s h).ev e1
      obtain ⟨ws, rfl, hvw⟩ := hu.ctor_inv
      obtain ⟨us', hu'⟩ := fieldsOf_total hvw.all2 e3
      have huw := fieldsOf_all2 hvw.all2 e3 hu'
      obtain ⟨b', hb', hle⟩ := replB_le hdr bs h _ _ _ e2
      have hcw := (clL_iff _ _).1 (e1'.cl (h.1.tr _))
      have hcu : ClL 0 us' := (clL_iff _ _).2 fun x hx => hcw _ ((fieldsOf_mem hu').2 x hx)
      obtain ⟨w', j', e4', hw⟩ := ((Le.opn (P := P) huw.vleL.rev _).trans (hle us' hcu)).ev e4
      exact ⟨w', _, .mtch e1' hb' hu' e4', hw⟩
theorem replL_le : (ts : List Term) → ∀ {ρ}, Good src dst P ρ → All2 (Le P) (trL [] ρ ts) (trL [] ρ (replL src dst (fs' src dst) ts).1) := by
  intro ts ρ h
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨repl_le t h, replL_le ts h⟩
theorem replB_le : (hdr : List (String × List (String × String))) → (bs : List Term) → ∀ {ρ}, Good src dst P ρ → ∀ t fs b,
    arm t (hdr.map fun h => (h.1, h.2.map (·.1))) (trB [] ρ hdr bs) = some (fs, b) →
    ∃ b', arm t (hdr.map fun h => (h.1, h.2.map (·.1))) (trB [] ρ hdr (replB src dst (fs' src dst) hdr bs).1) = some (fs, b') ∧
      ∀ us, ClL 0 us → Le P (opn us.reverse b) (opn us.reverse b') := by
  intro hdr bs ρ h t fs b ha
  cases hdr with
  | nil => simp [arm] at ha
  | cons hd hdr =>
    cases bs with
    | nil => simp [trB, arm] at ha
    | cons c cs =>
      simp only [replB]
      have out : ∀ c', (∀ us, ClL 0 us → Le P (opn us.reverse (tr (hd.2.map (·.2)).reverse ρ c)) (opn us.reverse (tr (hd.2.map (·.2)).reverse ρ c'))) →
          ∃ b', arm t ((hd :: hdr).map fun h => (h.1, h.2.map (·.1))) (trB [] ρ (hd :: hdr) (c' :: (replB src dst (fs' src dst) hdr cs).1)) = some (fs, b') ∧
            ∀ us, ClL 0 us → Le P (opn us.reverse b) (opn us.reverse b') := by
        intro c' hc
        simp only [List.map_cons, trB, arm, List.append_nil] at ha ⊢
        split at ha
        · next ht => cases ha; exact ⟨_, by rw [ite_eq_left ht], hc⟩
        · next ht => rw [ite_eq_right ht]; exact replB_le hdr cs h t fs b ha
      split
      · exact out c fun us hu => Le.refl (opn_cl ((clL_iff _ _).1 (revCl hu)) _)
      · next hn =>
        refine out _ fun us hu => ?_
        rw [opn_tr h.1, opn_tr h.1]
        exact repl_le c (h.upd (revCl hu) (by simpa using not_any hn))
end

theorem hit_free {A t r} (hd : FreeIn A dst) (hr : FreeIn A r.1) : FreeIn A (hit src dst t r).1 := by
  unfold hit; split
  · exact hd
  · exact hr

mutual
theorem repl_free {fr : List String} : (t : Term) → ∀ {A}, FreeIn A dst → FreeIn A t → FreeIn A (repl src dst fr t).1 := by
  intro t A hd ht
  cases t with
  | var | ref | int | bool | str | num => exact hit_free hd ht
  | ctor t ns as => exact hit_free hd (replL_free as hd ht)
  | app f as => exact hit_free hd ⟨repl_free f hd ht.1, replL_free as hd ht.2⟩
  | prim o as => exact hit_free hd (replL_free as hd ht)
  | ite c a b => exact hit_free hd ⟨repl_free c hd ht.1, repl_free a hd ht.2.1, repl_free b hd ht.2.2⟩
  | lam ps b =>
    refine hit_free hd ?_
    split
    · exact ht
    · exact repl_free b (hd.mono (fun _ => .inr) _) ht
  | lett x ty v b =>
    refine hit_free hd ?_
    simp only
    split
    · exact ⟨repl_free v hd ht.1, ht.2⟩
    · exact ⟨repl_free v hd ht.1, repl_free b (hd.mono (fun _ => .inr) _) ht.2⟩
  | mtch s hdr bs => exact hit_free hd ⟨repl_free s hd ht.1, replB_free hdr bs hd ht.2⟩
theorem replL_free {fr : List String} : (ts : List Term) → ∀ {A}, FreeIn A dst → FreeInL A ts → FreeInL A (replL src dst fr ts).1 := by
  intro ts A hd ht
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨repl_free t hd ht.1, replL_free ts hd ht.2⟩
theorem replB_free {fr : List String} : (hs : List (String × List (String × String))) → (ts : List Term) → ∀ {A}, FreeIn A dst → FreeInB A hs ts → FreeInB A hs (replB src dst fr hs ts).1 := by
  intro hs ts A hd ht
  cases hs with
  | nil => simp [FreeInB]
  | cons h hs =>
    cases ts with
    | nil => simp [replB, FreeInB]
    | cons t ts =>
      simp only [replB]
      split
      · exact ⟨ht.1, replB_free hs ts hd ht.2⟩
      · exact ⟨repl_free t (hd.mono (fun _ => .inr) _) ht.1, replB_free hs ts hd ht.2⟩
end
end

/-- **Replacement.** -/
theorem replaceAll_le {ρ} (hρ : ClE ρ) {t src dst : Term} (h : Le P (tr [] ρ src) (tr [] ρ dst)) :
    Le P (tr [] ρ t) (tr [] ρ (replaceAll t src dst).1) := repl_le t ⟨hρ, h⟩
theorem replaceAll_free {A} {t src dst : Term} (hd : FreeIn A dst) (ht : FreeIn A t) : FreeIn A (replaceAll t src dst).1 := repl_free t hd ht

end TsProof
