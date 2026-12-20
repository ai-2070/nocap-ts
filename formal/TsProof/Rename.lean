/-
Capture-avoiding substitution, transcribed from `subst` in
`src/kernel/term.ts`, and its correctness: the meaning of the result is the
meaning of the term with the names bound to what was put for them.
-/
import TsProof.Replace
namespace TsProof

/-- What to put for names, the names that must not be captured. -/
structure Sub where
  m : Env
  avoid : List String

/-- Enters a binder. `fv` are the free names of its body. -/
def Sub.enter (s : Sub) (x : String) (fv : List String) : Option (String × Sub) :=
  if s.avoid.contains x then
    let taken := s.avoid ++ fv
    match freshNum taken (base x) (taken.length + 1) 0 with
    | some n => some (mkName (base x) n, ⟨(x, .var (mkName (base x) n)) :: s.m, mkName (base x) n :: s.avoid⟩)
    | none => none
  else some (x, ⟨s.m.filter (·.1 != x), s.avoid⟩)

def Sub.enterAll (s : Sub) (fv : List String) : List String → Option (List String × Sub)
  | [] => some ([], s)
  | x :: xs => match s.enter x fv with
    | none => none
    | some (y, s1) => match s1.enterAll fv xs with
      | none => none
      | some (ys, s2) => some (y :: ys, s2)

mutual
def Sub.go (s : Sub) : Term → Option Term
  | .var x => some ((s.m.get x).getD (.var x))
  | .ref f => some (.ref f)
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | .str b => some (.str b)
  | .num b => some (.num b)
  | .ctor t ns as => match s.goL as with
    | some as' => some (.ctor t ns as')
    | none => none
  | .lam ps b => match s.enterAll (fvs b) (ps.map (·.1)) with
    | some (ys, s') => match s'.go b with
      | some b' => some (.lam (ys.zip (ps.map (·.2))) b')
      | none => none
    | none => none
  | .app f as => match s.go f, s.goL as with
    | some f', some as' => some (.app f' as')
    | _, _ => none
  | .prim o as => match s.goL as with
    | some as' => some (.prim o as')
    | none => none
  | .ite c a b => match s.go c, s.go a, s.go b with
    | some c', some a', some b' => some (.ite c' a' b')
    | _, _, _ => none
  | .mtch t hdr bs => match s.go t, s.goB hdr bs with
    | some t', some r => some (.mtch t' r.1 r.2)
    | _, _ => none
  | .lett x ty v b => match s.go v, s.enterAll (fvs b) [x] with
    | some v', some (ys, s') => match s'.go b with
      | some b' => some (.lett (ys.headD x) ty v' b')
      | none => none
    | _, _ => none
def Sub.goL (s : Sub) : List Term → Option (List Term)
  | [] => some []
  | t :: ts => match s.go t, s.goL ts with
    | some t', some ts' => some (t' :: ts')
    | _, _ => none
def Sub.goB (s : Sub) : List (String × List (String × String)) → List Term → Option (List (String × List (String × String)) × List Term)
  | h :: hs, t :: ts => match s.enterAll (fvs t) (h.2.map (·.2)), s.goB hs ts with
    | some (ys, s'), some r => match s'.go t with
      | some t' => some ((h.1, (h.2.map (·.1)).zip ys) :: r.1, t' :: r.2)
      | none => none
    | _, _ => none
  | [], [] => some ([], [])
  | _, _ => none
end

/-- `subst`. `none` would mean that no fresh name was found, which cannot happen. -/
def subst (t : Term) (m : Env) : Option Term := Sub.go ⟨m, m.flatMap fun p => fvs p.2⟩ t

/-! ### Correctness -/

variable {σ ρ : String → C}

mutual
/-- Names that do not occur may be left out of the scope. -/
theorem tr_ctx {sc' : List String} : (t : Term) → (sc : List String) → FreeIn (fun x => x ∈ sc ∨ x ∉ sc') t → tr (sc ++ sc') ρ t = tr sc ρ t := by
  intro t sc h
  cases t with
  | var x =>
    simp only [tr, idx_append]
    cases hi : idx x sc with
    | some i => rfl
    | none =>
      have : x ∉ sc' := (show x ∈ sc ∨ x ∉ sc' from h).resolve_left (idx_none.1 hi)
      rw [idx_none.2 this]; rfl
  | ref | int | bool | str | num => rfl
  | ctor t ns as => simp only [tr]; rw [trL_ctx as sc h]
  | lam ps b =>
    simp only [tr]
    rw [← List.append_assoc, tr_ctx b _ (FreeIn.mono (fun x hx => ?_) _ h)]
    rcases hx with hx | hx | hx
    · exact .inl (by simp only [List.mem_append, List.mem_reverse]; exact .inl hx)
    · exact .inl (by simp [hx])
    · exact .inr hx
  | app f as => simp only [tr]; rw [tr_ctx f sc h.1, trL_ctx as sc h.2]
  | prim o as => simp only [tr]; rw [trL_ctx as sc h]
  | ite c a b => simp only [tr]; rw [tr_ctx c sc h.1, tr_ctx a sc h.2.1, tr_ctx b sc h.2.2]
  | mtch s hdr bs => simp only [tr]; rw [tr_ctx s sc h.1, trB_ctx hdr bs sc h.2]
  | lett x ty v b =>
    simp only [tr]
    rw [tr_ctx v sc h.1, ← List.cons_append, tr_ctx b (x :: sc) (FreeIn.mono (fun y hy => ?_) _ h.2)]
    rcases hy with hy | hy | hy
    · exact .inl (by simp [hy])
    · exact .inl (by simp [hy])
    · exact .inr hy
theorem trL_ctx {sc' : List String} : (ts : List Term) → (sc : List String) → FreeInL (fun x => x ∈ sc ∨ x ∉ sc') ts → trL (sc ++ sc') ρ ts = trL sc ρ ts := by
  intro ts sc h
  cases ts with
  | nil => rfl
  | cons t ts => simp only [trL]; rw [tr_ctx t sc h.1, trL_ctx ts sc h.2]
theorem trB_ctx {sc' : List String} : (hs : List (String × List (String × String))) → (ts : List Term) → (sc : List String) →
    FreeInB (fun x => x ∈ sc ∨ x ∉ sc') hs ts → trB (sc ++ sc') ρ hs ts = trB sc ρ hs ts := by
  intro hs ts sc h
  cases hs with
  | nil => simp [trB]
  | cons hd hs =>
    cases ts with
    | nil => simp [trB]
    | cons t ts =>
      simp only [trB]
      rw [trB_ctx hs ts sc h.2, ← List.append_assoc, tr_ctx t _ (FreeIn.mono (fun x hx => ?_) _ h.1)]
      rcases hx with hx | hx | hx
      · exact .inl (by simp only [List.mem_append, List.mem_reverse]; exact .inl hx)
      · exact .inl (by simp [hx])
      · exact .inr hx
end

/-- How a name is treated on both sides: it is bound at the same place, or it means the same. -/
def Rn (sc sc' : List String) (m : Env) (σ ρ : String → C) (z : String) : Prop :=
  match idx z sc with
  | some i => (m.get z = none ∧ idx z sc' = some i) ∨ ∃ y, m.get z = some (.var y) ∧ idx y sc' = some i
  | none => (m.get z = none ∧ idx z sc' = none ∧ σ z = ρ z) ∨ ∃ e, m.get z = some e ∧ (∀ y ∈ fvs e, y ∉ sc') ∧ σ z = tr [] ρ e

/-- `avoid` covers what is to be put in place. -/
def Sub.OK (s : Sub) : Prop := ∀ z e, s.m.get z = some e → ∀ y ∈ fvs e, y ∈ s.avoid

theorem get_cons {m : Env} {x z : String} {e : Term} : Env.get ((x, e) :: m) z = if z = x then some e else m.get z := by
  simp only [Env.get, List.find?_cons]
  by_cases h : z = x
  · subst h; simp
  · have : (x == z) = false := by simpa using Ne.symm h
    simp [this, h]

theorem get_filter {m : Env} {x z : String} : Env.get (m.filter (·.1 != x)) z = if z = x then none else m.get z := by
  induction m with
  | nil => simp [Env.get]
  | cons p m ih =>
    obtain ⟨k, e⟩ := p
    simp only [List.filter_cons]
    by_cases hk : k = x
    · subst hk
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ih, get_cons]
      by_cases hz : z = k <;> simp [hz]
    · have : (k != x) = true := by simpa using hk
      simp only [this, ite_true, get_cons, ih]
      by_cases hz : z = k
      · subst hz; simp [hk]
      · simp [hz]

theorem enter_ok {s s1 : Sub} {x y : String} {fv sc sc' : List String} (h : s.enter x fv = some (y, s1)) (hs : s.OK) :
    s1.OK ∧ (∀ z ∈ fv, (z = x ∨ Rn sc sc' s.m σ ρ z) → Rn (x :: sc) (y :: sc') s1.m σ ρ z) := by
  unfold Sub.enter at h
  split at h
  · simp only at h
    split at h
    · next n hn =>
      cases h
      have hfr := (freshNum_spec hn).2
      simp only [List.mem_append, not_or] at hfr
      generalize mkName (base x) n = y at hfr
      refine ⟨?_, ?_⟩
      · intro z e he w hw
        rw [get_cons] at he
        split at he
        · cases he; simp [fvs] at hw; subst hw; simp
        · exact List.mem_cons_of_mem _ (hs z e he w hw)
      · intro z hz h
        unfold Rn
        simp only [get_cons, idx]
        by_cases hzx : z = x
        · subst hzx; simp
        · have hzy : z ≠ y := fun e => hfr.2 (e ▸ hz)
          have h := h.resolve_left hzx
          unfold Rn at h
          simp only [hzx, hzy, ite_false]
          cases hi : idx z sc with
          | some i =>
            rw [hi] at h
            simp only [Option.map_some]
            rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
            · exact .inl ⟨h1, by simp [h2]⟩
            · have : w ≠ y := fun e => hfr.1 (e ▸ hs z _ h1 w (by simp [fvs]))
              exact .inr ⟨w, h1, by simp [this, h2]⟩
          | none =>
            rw [hi] at h
            simp only [Option.map_none]
            rcases h with ⟨h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
            · exact .inl ⟨h1, by simp [h2], h3⟩
            · refine .inr ⟨e, h1, fun w hw => ?_, h3⟩
              have : w ≠ y := fun e' => hfr.1 (e' ▸ hs z _ h1 w hw)
              simp [this, h2 w hw]
    · cases h
  · next hx =>
    cases h
    have hx : x ∉ s.avoid := by simpa using hx
    refine ⟨?_, ?_⟩
    · intro z e he w hw
      rw [get_filter] at he
      split at he
      · cases he
      · exact hs z e he w hw
    · intro z hz h
      unfold Rn
      simp only [get_filter, idx]
      by_cases hzx : z = x
      · subst hzx; simp
      · have h := h.resolve_left hzx
        unfold Rn at h
        simp only [hzx, ite_false]
        cases hi : idx z sc with
        | some i =>
          rw [hi] at h
          simp only [Option.map_some]
          rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
          · exact .inl ⟨h1, by simp [h2]⟩
          · have : w ≠ x := fun e => hx (e ▸ hs z _ h1 w (by simp [fvs]))
            exact .inr ⟨w, h1, by simp [this, h2]⟩
        | none =>
          rw [hi] at h
          simp only [Option.map_none]
          rcases h with ⟨h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
          · exact .inl ⟨h1, by simp [h2], h3⟩
          · refine .inr ⟨e, h1, fun w hw => ?_, h3⟩
            have : w ≠ x := fun e' => hx (e' ▸ hs z _ h1 w hw)
            simp [this, h2 w hw]

theorem enterAll_ok {fv : List String} : {xs : List String} → {s s1 : Sub} → {ys sc sc' : List String} → s.enterAll fv xs = some (ys, s1) → s.OK →
    s1.OK ∧ ys.length = xs.length ∧ (∀ z ∈ fv, (z ∈ xs ∨ Rn sc sc' s.m σ ρ z) → Rn (xs.reverse ++ sc) (ys.reverse ++ sc') s1.m σ ρ z)
  | [], s, s1, ys, sc, sc', h, hs => by
    simp only [Sub.enterAll] at h; cases h
    exact ⟨hs, rfl, fun z _ h => by simpa using h⟩
  | x :: xs, s, s1, ys, sc, sc', h, hs => by
    simp only [Sub.enterAll] at h
    cases he : s.enter x fv with
    | none => simp [he] at h
    | some q =>
      obtain ⟨y, s2⟩ := q
      simp only [he] at h
      cases he2 : s2.enterAll fv xs with
      | none => simp [he2] at h
      | some q =>
        obtain ⟨ys', s3⟩ := q
        simp only [he2] at h; cases h
        obtain ⟨a1, a2⟩ := enter_ok (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') he hs
        obtain ⟨b1, b2, b3⟩ := enterAll_ok (sc := x :: sc) (sc' := y :: sc') he2 a1
        refine ⟨b1, by simp [b2], fun z hz h => ?_⟩
        have := b3 z hz (by
          rcases h with h | h
          · cases h with
            | head => exact .inr (a2 _ hz (.inl rfl))
            | tail _ h => exact .inl h
          · exact .inr (a2 z hz (.inr h)))
        simpa using this

theorem enterAll_len {fv : List String} : {xs : List String} → {s s1 : Sub} → {ys : List String} → s.enterAll fv xs = some (ys, s1) → ys.length = xs.length
  | [], _, _, _, h => by simp only [Sub.enterAll] at h; cases h; rfl
  | x :: xs, s, s1, ys, h => by
    simp only [Sub.enterAll] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next he => cases h; simp [enterAll_len he]

theorem rn_body {s s1 : Sub} {b : Term} {xs ys sc sc' : List String} (h : s.enterAll (fvs b) xs = some (ys, s1)) (hs : s.OK)
    (hb : FreeIn (fun x => x ∈ xs ∨ Rn sc sc' s.m σ ρ x) b) : FreeIn (Rn (xs.reverse ++ sc) (ys.reverse ++ sc') s1.m σ ρ) b :=
  (freeIn_and b (free_fvs b) hb).mono (fun z hz => (enterAll_ok h hs).2.2 z hz.1 hz.2) _

mutual
theorem go_tr : (t : Term) → ∀ {s t' sc sc'}, Sub.go s t = some t' → s.OK → FreeIn (Rn sc sc' s.m σ ρ) t → tr sc' ρ t' = tr sc σ t := by
  intro t s t' sc sc' h hs hr
  cases t with
  | var z =>
    simp only [Sub.go, Option.some.injEq] at h; subst h
    unfold FreeIn Rn at hr
    simp only [tr]
    cases hi : idx z sc with
    | some i =>
      rw [hi] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨y, h1, h2⟩
      · simp [h1, tr, h2]
      · simp [h1, tr, h2]
    | none =>
      rw [hi] at hr
      rcases hr with ⟨h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
      · simp [h1, tr, h2, h3]
      · simp only [h1, Option.getD_some, h3]
        exact tr_ctx (sc' := sc') e [] ((free_fvs e).mono (fun x hx => .inr (h2 x hx)) _)
  | ref | int | bool | str | num => simp only [Sub.go, Option.some.injEq] at h; subst h; rfl
  | ctor c ns as =>
    simp only [Sub.go] at h
    cases h1 : s.goL as with
    | none => simp [h1] at h
    | some as' => simp only [h1] at h; cases h; simp only [tr]; rw [goL_tr as h1 hs hr]
  | lam ps b =>
    simp only [Sub.go] at h
    cases h1 : s.enterAll (fvs b) (ps.map (·.1)) with
    | none => simp [h1] at h
    | some q =>
      obtain ⟨ys, s'⟩ := q
      simp only [h1] at h
      cases h2 : s'.go b with
      | none => simp [h2] at h
      | some b' =>
        simp only [h2] at h; cases h
        have hl := (enterAll_ok (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') h1 hs).2.1
        have hn1 : (ys.zip (ps.map (·.2))).map (·.1) = ys := List.map_fst_zip (by simpa using Nat.le_of_eq hl)
        have hn2 : (ys.zip (ps.map (·.2))).map (·.2) = ps.map (·.2) := List.map_snd_zip (by simpa using Nat.le_of_eq hl.symm)
        simp only [tr, hn1, hn2]
        rw [go_tr b h2 (enterAll_ok (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') h1 hs).1 (rn_body h1 hs hr)]
  | app f as =>
    simp only [Sub.go] at h
    cases h1 : s.go f <;> cases h2 : s.goL as <;> simp only [h1, h2] at h <;> cases h
    simp only [tr]; rw [go_tr f h1 hs hr.1, goL_tr as h2 hs hr.2]
  | prim o as =>
    simp only [Sub.go] at h
    cases h1 : s.goL as with
    | none => simp [h1] at h
    | some as' => simp only [h1] at h; cases h; simp only [tr]; rw [goL_tr as h1 hs hr]
  | ite c a b =>
    simp only [Sub.go] at h
    cases h1 : s.go c <;> cases h2 : s.go a <;> cases h3 : s.go b <;> simp only [h1, h2, h3] at h <;> cases h
    simp only [tr]; rw [go_tr c h1 hs hr.1, go_tr a h2 hs hr.2.1, go_tr b h3 hs hr.2.2]
  | mtch t hdr bs =>
    simp only [Sub.go] at h
    cases h1 : s.go t <;> cases h2 : s.goB hdr bs <;> simp only [h1, h2] at h <;> cases h
    have := goB_tr hdr bs h2 hs hr.2
    simp only [tr]; rw [go_tr t h1 hs hr.1, this.1, this.2]
  | lett x ty v b =>
    simp only [Sub.go] at h
    cases h1 : s.go v <;> cases h2 : s.enterAll (fvs b) [x] <;> simp only [h1, h2] at h <;> try (cases h; done)
    next v' q =>
      obtain ⟨ys, s'⟩ := q
      simp only at h
      cases h3 : s'.go b with
      | none => simp [h3] at h
      | some b' =>
        simp only [h3] at h; cases h
        have he := enterAll_ok (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') h2 hs
        have hb := go_tr b h3 he.1 (rn_body (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') h2 hs (hr.2.mono (fun y hy => by simpa using hy) _))
        obtain ⟨y, rfl⟩ : ∃ y, ys = [y] := by
          match ys, he.2.1 with
          | [y], _ => exact ⟨y, rfl⟩
        simp only [tr, List.headD_cons]
        rw [go_tr v h1 hs hr.1]
        simpa using hb
theorem goL_tr : (ts : List Term) → ∀ {s ts' sc sc'}, Sub.goL s ts = some ts' → s.OK → FreeInL (Rn sc sc' s.m σ ρ) ts → trL sc' ρ ts' = trL sc σ ts := by
  intro ts s ts' sc sc' h hs hr
  cases ts with
  | nil => simp only [Sub.goL] at h; cases h; rfl
  | cons t ts =>
    simp only [Sub.goL] at h
    cases h1 : s.go t <;> cases h2 : s.goL ts <;> simp only [h1, h2] at h <;> cases h
    simp only [trL]; rw [go_tr t h1 hs hr.1, goL_tr ts h2 hs hr.2]
theorem goB_tr : (hdr : List (String × List (String × String))) → (ts : List Term) → ∀ {s r sc sc'}, Sub.goB s hdr ts = some r → s.OK →
    FreeInB (Rn sc sc' s.m σ ρ) hdr ts → trB sc' ρ r.1 r.2 = trB sc σ hdr ts ∧
      (r.1.map fun h => (h.1, h.2.map (·.1))) = hdr.map fun h => (h.1, h.2.map (·.1)) := by
  intro hdr ts s r sc sc' h hs hr
  cases hdr with
  | nil =>
    cases ts with
    | nil => simp only [Sub.goB] at h; cases h; exact ⟨rfl, rfl⟩
    | cons => simp [Sub.goB] at h
  | cons hd hds =>
    cases ts with
    | nil => simp [Sub.goB] at h
    | cons t ts =>
      simp only [Sub.goB] at h
      cases h1 : s.enterAll (fvs t) (hd.2.map (·.2)) <;> cases h2 : s.goB hds ts <;> simp only [h1, h2] at h <;> try (cases h; done)
      next q r' =>
        obtain ⟨ys, s'⟩ := q
        simp only at h
        cases h3 : s'.go t with
        | none => simp [h3] at h
        | some t' =>
          simp only [h3] at h; cases h
          have he := enterAll_ok (σ := σ) (ρ := ρ) (sc := sc) (sc' := sc') h1 hs
          have hn1 : ((hd.2.map (·.1)).zip ys).map (·.1) = hd.2.map (·.1) := List.map_fst_zip (by simp [he.2.1])
          have hn2 : ((hd.2.map (·.1)).zip ys).map (·.2) = ys := List.map_snd_zip (by simp [he.2.1])
          have ih := goB_tr hds ts h2 hs hr.2
          refine ⟨?_, by simp only [List.map_cons, hn1, ih.2]⟩
          simp only [trB, hn2]
          rw [go_tr t h3 he.1 (rn_body h1 hs hr.1), ih.1]
end

/-- **Substitution.** The result means what the term means when its names are bound to what was put for them. -/
theorem subst_tr {t t' : Term} {m : Env} (h : subst t m = some t') (ρ : String → C) :
    tr [] ρ t' = tr [] (fun x => match m.get x with | some e => tr [] ρ e | none => ρ x) t := by
  unfold subst at h
  refine go_tr t (sc := []) (sc' := []) h ?_ ((free_fvs t).mono (fun z _ => ?_) _)
  · intro z e he y hy
    simp only [Env.get, Option.map_eq_some_iff] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact List.mem_flatMap.2 ⟨p, List.mem_of_find?_eq_some hp, hy⟩
  · unfold Rn
    simp only [idx]
    cases hm : m.get z with
    | none => simp
    | some e => simp

/-! ### Free names of the result -/

/-- What a name turns into mentions only names in `B`. -/
def Fn (m : Env) (B : String → Prop) (z : String) : Prop :=
  match m.get z with
  | some e => FreeIn B e
  | none => B z

theorem enter_free {s s1 : Sub} {x y : String} {fv : List String} {B : String → Prop} (h : s.enter x fv = some (y, s1)) {z : String}
    (hz : z = x ∨ Fn s.m B z) : Fn s1.m (fun w => w = y ∨ B w) z := by
  unfold Sub.enter at h
  split at h
  · simp only at h
    split at h
    · cases h
      unfold Fn
      simp only [get_cons]
      by_cases hzx : z = x
      · simp [hzx, FreeIn]
      · have hz := hz.resolve_left hzx
        unfold Fn at hz
        simp only [hzx, ite_false]
        split at hz
        · exact hz.mono (fun _ => .inr) _
        · exact .inr hz
    · cases h
  · cases h
    unfold Fn
    simp only [get_filter]
    by_cases hzx : z = x
    · simp [hzx]
    · have hz := hz.resolve_left hzx
      unfold Fn at hz
      simp only [hzx, ite_false]
      split at hz
      · exact hz.mono (fun _ => .inr) _
      · exact .inr hz

theorem Fn.mono {m : Env} {A B : String → Prop} (h : ∀ x, A x → B x) {z} (hz : Fn m A z) : Fn m B z := by
  unfold Fn at hz ⊢
  split at hz
  · exact hz.mono h _
  · exact h _ hz

theorem enterAll_free {fv : List String} : {xs : List String} → {s s1 : Sub} → {ys : List String} → {B : String → Prop} → s.enterAll fv xs = some (ys, s1) →
    ∀ {z}, (z ∈ xs ∨ Fn s.m B z) → Fn s1.m (fun w => w ∈ ys ∨ B w) z
  | [], s, s1, ys, B, h, z, hz => by
    simp only [Sub.enterAll] at h; cases h
    exact (hz.resolve_left (by simp)).mono fun _ => .inr
  | x :: xs, s, s1, ys, B, h, z, hz => by
    simp only [Sub.enterAll] at h
    cases he : s.enter x fv with
    | none => simp [he] at h
    | some q =>
      obtain ⟨y, s2⟩ := q
      simp only [he] at h
      cases he2 : s2.enterAll fv xs with
      | none => simp [he2] at h
      | some q =>
        obtain ⟨ys', s3⟩ := q
        simp only [he2] at h; cases h
        have h1 : z ∈ xs ∨ Fn s2.m (fun w => w = y ∨ B w) z := by
          rcases hz with hz | hz
          · cases hz with
            | head => exact .inr (enter_free he (.inl rfl))
            | tail _ hz => exact .inl hz
          · exact .inr (enter_free he (.inr hz))
        refine (enterAll_free he2 h1).mono fun w hw => ?_
        rcases hw with hw | hw | hw
        · exact .inl (List.mem_cons_of_mem _ hw)
        · exact .inl (by simp [hw])
        · exact .inr hw

mutual
theorem go_free : (t : Term) → ∀ {s t' B}, Sub.go s t = some t' → FreeIn (Fn s.m B) t → FreeIn B t' := by
  intro t s t' B h hr
  cases t with
  | var z =>
    simp only [Sub.go, Option.some.injEq] at h; subst h
    unfold FreeIn Fn at hr
    cases hm : s.m.get z with
    | none => simp only [hm] at hr; exact hr
    | some e => simp only [hm] at hr; exact hr
  | ref | int | bool | str | num => simp only [Sub.go, Option.some.injEq] at h; subst h; trivial
  | ctor c ns as =>
    simp only [Sub.go] at h
    cases h1 : s.goL as <;> simp only [h1] at h <;> cases h
    exact goL_free as h1 hr
  | lam ps b =>
    simp only [Sub.go] at h
    cases h1 : s.enterAll (fvs b) (ps.map (·.1)) with
    | none => simp [h1] at h
    | some q =>
      obtain ⟨ys, s'⟩ := q
      simp only [h1] at h
      cases h2 : s'.go b with
      | none => simp [h2] at h
      | some b' =>
        simp only [h2] at h; cases h
        have hl := enterAll_len h1
        have hn1 : (ys.zip (ps.map (·.2))).map (·.1) = ys := List.map_fst_zip (by simpa using Nat.le_of_eq hl)
        simp only [FreeIn, hn1]
        exact go_free b h2 (FreeIn.mono (fun z hz => enterAll_free h1 hz) _ hr)
  | app f as =>
    simp only [Sub.go] at h
    cases h1 : s.go f <;> cases h2 : s.goL as <;> simp only [h1, h2] at h <;> cases h
    exact ⟨go_free f h1 hr.1, goL_free as h2 hr.2⟩
  | prim o as =>
    simp only [Sub.go] at h
    cases h1 : s.goL as <;> simp only [h1] at h <;> cases h
    exact goL_free as h1 hr
  | ite c a b =>
    simp only [Sub.go] at h
    cases h1 : s.go c <;> cases h2 : s.go a <;> cases h3 : s.go b <;> simp only [h1, h2, h3] at h <;> cases h
    exact ⟨go_free c h1 hr.1, go_free a h2 hr.2.1, go_free b h3 hr.2.2⟩
  | mtch t hdr bs =>
    simp only [Sub.go] at h
    cases h1 : s.go t <;> cases h2 : s.goB hdr bs <;> simp only [h1, h2] at h <;> cases h
    exact ⟨go_free t h1 hr.1, goB_free hdr bs h2 hr.2⟩
  | lett x ty v b =>
    simp only [Sub.go] at h
    cases h1 : s.go v <;> cases h2 : s.enterAll (fvs b) [x] <;> simp only [h1, h2] at h <;> try (cases h; done)
    next v' q =>
      obtain ⟨ys, s'⟩ := q
      simp only at h
      cases h3 : s'.go b with
      | none => simp [h3] at h
      | some b' =>
        simp only [h3] at h; cases h
        refine ⟨go_free v h1 hr.1, (go_free b h3 (hr.2.mono (fun y hy => enterAll_free h2 (by simpa using hy)) _)).mono (fun w hw => ?_) _⟩
        have : ∃ y, ys = [y] := by
          simp only [Sub.enterAll] at h2
          split at h2
          · cases h2
          · cases h2; exact ⟨_, rfl⟩
        obtain ⟨y, rfl⟩ := this
        simpa using hw
theorem goL_free : (ts : List Term) → ∀ {s ts' B}, Sub.goL s ts = some ts' → FreeInL (Fn s.m B) ts → FreeInL B ts' := by
  intro ts s ts' B h hr
  cases ts with
  | nil => simp only [Sub.goL] at h; cases h; trivial
  | cons t ts =>
    simp only [Sub.goL] at h
    cases h1 : s.go t <;> cases h2 : s.goL ts <;> simp only [h1, h2] at h <;> cases h
    exact ⟨go_free t h1 hr.1, goL_free ts h2 hr.2⟩
theorem goB_free : (hdr : List (String × List (String × String))) → (ts : List Term) → ∀ {s r B}, Sub.goB s hdr ts = some r →
    FreeInB (Fn s.m B) hdr ts → FreeInB B r.1 r.2 := by
  intro hdr ts s r B h hr
  cases hdr with
  | nil =>
    cases ts with
    | nil => simp only [Sub.goB] at h; cases h; trivial
    | cons => simp [Sub.goB] at h
  | cons hd hds =>
    cases ts with
    | nil => simp [Sub.goB] at h
    | cons t ts =>
      simp only [Sub.goB] at h
      cases h1 : s.enterAll (fvs t) (hd.2.map (·.2)) <;> cases h2 : s.goB hds ts <;> simp only [h1, h2] at h <;> try (cases h; done)
      next q r' =>
        obtain ⟨ys, s'⟩ := q
        simp only at h
        cases h3 : s'.go t with
        | none => simp [h3] at h
        | some t' =>
          simp only [h3] at h; cases h
          refine ⟨?_, goB_free hds ts h2 hr.2⟩
          have hl := (enterAll_len h1)
          have hn2 : ((hd.2.map (·.1)).zip ys).map (·.2) = ys := List.map_snd_zip (by simp [hl])
          simp only [hn2]
          exact go_free t h3 (hr.1.mono (fun z hz => enterAll_free h1 hz) _)
end

theorem subst_free {t t' : Term} {m : Env} {A B : String → Prop} (h : subst t m = some t') (ht : FreeIn A t) (hm : ∀ z, A z → Fn m B z) : FreeIn B t' :=
  go_free t h (ht.mono hm _)

end TsProof
