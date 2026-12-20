/-
Refinement: `e ≼ e'` when every value `e` has, `e'` has too, with functions
compared by what they do. The normalizer replaces terms by terms that refine
them, so this relation is what its correctness is stated in.

Functions take functions, so the relation on function values cannot be defined
by recursion on values. It is indexed by a number of calls instead (a
step-indexed logical relation), and `≼` holds when every index does.
-/
import TsProof.Eval
namespace TsProof

mutual
/-- Lifts a relation on function values to all values. -/
inductive VS (P : Sem) (R : C → C → Prop) : C → C → Prop
  | int (i) : VS P R (.int i) (.int i)
  | bool (b) : VS P R (.bool b) (.bool b)
  | str (s) : VS P R (.str s) (.str s)
  | num (s) : VS P R (.num s) (.num s)
  | ctor {t ns as bs} : P.shape t ns → ns.length = as.length → VSL P R as bs → VS P R (.ctor t ns as) (.ctor t ns bs)
  | fn {v w} : R v w → VS P R v w
inductive VSL (P : Sem) (R : C → C → Prop) : List C → List C → Prop
  | nil : VSL P R [] []
  | cons {a b as bs} : VS P R a b → VSL P R as bs → VSL P R (a :: as) (b :: bs)
end

/-- A closed function value. -/
def FnV (P : Sem) (v : C) : Prop := Cl 0 v ∧ ((∃ ts b, v = .lam ts b) ∨ ∃ f x, v = .ref f ∧ P.func f = some x)

/-- `w` does what `v` does, as far as `n` calls can tell. -/
def FR (P : Sem) (n : Nat) (v w : C) : Prop :=
  FnV P v ∧ FnV P w ∧ ∀ m, (_ : m < n) → ∀ as bs, VSL P (fun a b => FR P m a b) as bs →
    ∀ b, callee P v as = some b → ∃ b', callee P w bs = some b' ∧
      ∀ k u, (_ : k ≤ m) → Ev P b u k → ∃ u' k', Ev P b' u' k' ∧ VS P (fun a b => FR P (m - k) a b) u u'
termination_by n
decreasing_by all_goals omega

abbrev VR (P : Sem) (n : Nat) := VS P (FR P n)
abbrev VRL (P : Sem) (n : Nat) := VSL P (FR P n)

/-- Refinement of closed terms, up to `n` calls. -/
def ER (P : Sem) (n : Nat) (e e' : C) : Prop :=
  ∀ k u, k ≤ n → Ev P e u k → ∃ u' k', Ev P e' u' k' ∧ VR P (n - k) u u'

variable {P : Sem}

theorem FR_iff {n v w} : FR P n v w ↔ FnV P v ∧ FnV P w ∧ ∀ m, m < n → ∀ as bs, VRL P m as bs →
    ∀ b, callee P v as = some b → ∃ b', callee P w bs = some b' ∧ ER P m b b' := by
  rw [FR]; rfl

mutual
theorem VS.imp {R S : C → C → Prop} (h : ∀ a b, R a b → S a b) : {v w : C} → VS P R v w → VS P S v w
  | _, _, .int i => .int i
  | _, _, .bool b => .bool b
  | _, _, .str s => .str s
  | _, _, .num s => .num s
  | _, _, .ctor hs hl ha => .ctor hs hl (ha.imp h)
  | _, _, .fn hr => .fn (h _ _ hr)
theorem VSL.imp {R S : C → C → Prop} (h : ∀ a b, R a b → S a b) : {v w : List C} → VSL P R v w → VSL P S v w
  | _, _, .nil => .nil
  | _, _, .cons ha has => .cons (ha.imp h) (has.imp h)
end

theorem FR.mono {n m v w} (h : m ≤ n) (hr : FR P n v w) : FR P m v w := by
  rw [FR_iff] at hr ⊢
  exact ⟨hr.1, hr.2.1, fun j hj => hr.2.2 j (by omega)⟩
theorem VR.mono {n m v w} (h : m ≤ n) (hr : VR P n v w) : VR P m v w := hr.imp fun _ _ => FR.mono h
theorem VRL.mono {n m v w} (h : m ≤ n) (hr : VRL P n v w) : VRL P m v w := hr.imp fun _ _ => FR.mono h

theorem ER.mono {n m e e'} (h : m ≤ n) (hr : ER P n e e') : ER P m e e' := by
  intro k u hk hu
  obtain ⟨u', k', h1, h2⟩ := hr k u (by omega) hu
  exact ⟨u', k', h1, VR.mono (by omega) h2⟩

theorem VSL.length {R} : {v w : List C} → VSL P R v w → v.length = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem FnV.ev {v} (h : FnV P v) : Ev P v v 0 := by
  rcases h.2 with ⟨ts, b, rfl⟩ | ⟨f, x, rfl, hf⟩
  · exact .lam _ _
  · exact .func hf

mutual
/-- Related things are closed values. -/
theorem VS.vals {R : C → C → Prop} (h : ∀ a b, R a b → FnV P a ∧ FnV P b) : {v w : C} → VS P R v w →
    (Ev P v v 0 ∧ Cl 0 v) ∧ (Ev P w w 0 ∧ Cl 0 w)
  | _, _, .int i => ⟨⟨.int i, trivial⟩, ⟨.int i, trivial⟩⟩
  | _, _, .bool i => ⟨⟨.bool i, trivial⟩, ⟨.bool i, trivial⟩⟩
  | _, _, .str i => ⟨⟨.str i, trivial⟩, ⟨.str i, trivial⟩⟩
  | _, _, .num i => ⟨⟨.num i, trivial⟩, ⟨.num i, trivial⟩⟩
  | _, _, .ctor hs hl ha =>
    have h' := ha.vals h
    ⟨⟨.ctor hs hl h'.1.1, h'.1.2⟩, ⟨.ctor hs (by rw [hl, ha.length]) h'.2.1, h'.2.2⟩⟩
  | _, _, .fn hr => ⟨⟨(h _ _ hr).1.ev, (h _ _ hr).1.1⟩, ⟨(h _ _ hr).2.ev, (h _ _ hr).2.1⟩⟩
theorem VSL.vals {R : C → C → Prop} (h : ∀ a b, R a b → FnV P a ∧ FnV P b) : {v w : List C} → VSL P R v w →
    (EvL P v v 0 ∧ ClL 0 v) ∧ (EvL P w w 0 ∧ ClL 0 w)
  | _, _, .nil => ⟨⟨.nil, trivial⟩, ⟨.nil, trivial⟩⟩
  | _, _, .cons ha has =>
    have h1 := ha.vals h
    have h2 := has.vals h
    ⟨⟨.cons (k₁ := 0) (k₂ := 0) h1.1.1 h2.1.1, ⟨h1.1.2, h2.1.2⟩⟩, ⟨.cons (k₁ := 0) (k₂ := 0) h1.2.1 h2.2.1, ⟨h1.2.2, h2.2.2⟩⟩⟩
end

theorem FR.fns {n a b} (h : FR P n a b) : FnV P a ∧ FnV P b := by rw [FR_iff] at h; exact ⟨h.1, h.2.1⟩
theorem VR.vals {n v w} (h : VR P n v w) : (Ev P v v 0 ∧ Cl 0 v) ∧ (Ev P w w 0 ∧ Cl 0 w) := VS.vals (fun _ _ => FR.fns) h
theorem VRL.vals {n v w} (h : VRL P n v w) : (EvL P v v 0 ∧ ClL 0 v) ∧ (EvL P w w 0 ∧ ClL 0 w) := VSL.vals (fun _ _ => FR.fns) h

/-- Related values are related terms. -/
theorem VR.er {n v w} (h : VR P n v w) : ER P n v w := by
  intro k u _ hu
  have hv := VR.vals h
  obtain ⟨rfl, rfl⟩ := hv.1.1.det hu
  exact ⟨w, 0, hv.2.1, h⟩

theorem VSL.rev {R} {v w : List C} (h : VSL P R v w) : VSL P R v.reverse w.reverse := by
  have app : ∀ {a b c d : List C}, VSL P R a b → VSL P R c d → VSL P R (a ++ c) (b ++ d) := by
    intro a b c d h1 h2
    induction a generalizing b with
    | nil => cases h1; exact h2
    | cons x xs ih => cases h1 with | cons hx hxs => exact .cons hx (ih hxs)
  induction v generalizing w with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons hx hxs => simp only [List.reverse_cons]; exact app (ih hxs) (.cons hx .nil)

theorem VSL.get {R} : {v w : List C} → VSL P R v w → ∀ i, i < v.length → VS P R (nth v i) (nth w i)
  | _, _, .cons ha _, 0, _ => by simpa [nth] using ha
  | _, _, .cons _ has, i + 1, h => by simpa [nth] using has.get i (by simpa using h)

mutual
theorem veq_rel {R} (hR : ∀ a b, R a b → FnV P a ∧ FnV P b) : (a b : C) → {a' b' : C} → {x : Bool} → VS P R a a' → VS P R b b' →
    veq a b = some x → veq a' b' = some x := by
  intro a b a' b' x ha hb h
  have fnl : ∀ {v c}, FnV P v → veq v c = none := by
    intro v c hv; rcases hv.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> cases c <;> rfl
  have fnr : ∀ {v c}, FnV P v → veq c v = none := by
    intro v c hv; rcases hv.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> cases c <;> rfl
  cases ha with
  | fn hr => rw [fnl (hR _ _ hr).1] at h; cases h
  | int i => cases hb with
    | fn hr => rw [fnr (hR _ _ hr).1] at h; cases h
    | int => exact h
    | _ => simp [veq] at h
  | bool i => cases hb with
    | fn hr => rw [fnr (hR _ _ hr).1] at h; cases h
    | bool => exact h
    | _ => simp [veq] at h
  | str i => cases hb with
    | fn hr => rw [fnr (hR _ _ hr).1] at h; cases h
    | str => exact h
    | _ => simp [veq] at h
  | num i => cases hb with
    | fn hr => rw [fnr (hR _ _ hr).1] at h; cases h
    | num => exact h
    | _ => simp [veq] at h
  | ctor _ _ has => cases hb with
    | fn hr => rw [fnr (hR _ _ hr).1] at h; cases h
    | ctor _ _ hbs =>
      simp only [veq] at h ⊢
      split
      · next ht => rw [ite_eq_left ht] at h; split
                   · next hn => rw [ite_eq_left hn] at h; exact veqL_rel hR _ _ has hbs h
                   · next hn => rw [ite_eq_right hn] at h; cases h
      · next ht => rw [ite_eq_right ht] at h; exact h
    | _ => simp [veq] at h
theorem veqL_rel {R} (hR : ∀ a b, R a b → FnV P a ∧ FnV P b) : (a b : List C) → {a' b' : List C} → {x : Bool} → VSL P R a a' → VSL P R b b' →
    veqL a b = some x → veqL a' b' = some x := by
  intro a b a' b' x ha hb h
  cases ha with
  | nil => cases hb with
    | nil => exact h
    | cons => simp [veqL] at h
  | cons ha has => cases hb with
    | nil => simp [veqL] at h
    | cons hb hbs =>
      simp only [veqL] at h ⊢
      split at h
      · next h1 h2 => rw [veq_rel hR _ _ ha hb h1, veqL_rel hR _ _ has hbs h2]; exact h
      · cases h
end

theorem primSem_rel {R} (hR : ∀ a b, R a b → FnV P a ∧ FnV P b) {o : Op} {vs ws : List C} {v : C} (h : VSL P R vs ws)
    (ho : primSem o vs = some v) : primSem o ws = some v := by
  have lit : ∀ {a b : C}, VS P R a b → (∀ t ns as, a ≠ .ctor t ns as) → ¬ FnV P a → b = a := by
    intro a b hab h1 h2
    cases hab with
    | ctor => exact absurd rfl (h1 _ _ _)
    | fn hr => exact absurd (hR _ _ hr).1 h2
    | _ => rfl
  have ni : ∀ i, ¬ FnV P (.int i) := by rintro i ⟨_, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩ <;> cases h
  have nb : ∀ i, ¬ FnV P (.bool i) := by rintro i ⟨_, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩ <;> cases h
  have ns : ∀ i, ¬ FnV P (.str i) := by rintro i ⟨_, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩ <;> cases h
  have nn : ∀ i, ¬ FnV P (.num i) := by rintro i ⟨_, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩ <;> cases h
  unfold primSem at ho
  split at ho
  case h_9 =>
    cases h with | cons ha h => cases h with | cons hb h => cases h with | nil =>
    simp only [primSem, Option.map_eq_some_iff] at ho ⊢
    obtain ⟨x, hx, rfl⟩ := ho
    exact ⟨x, veq_rel hR _ _ ha hb hx, rfl⟩
  case h_13 => cases ho
  case h_4 | h_7 | h_10 =>
    cases h with | cons ha h => cases h with | nil =>
    cases lit ha (by intros; simp) (by first | exact ni _ | exact nb _ | exact nn _)
    simpa [primSem] using ho
  all_goals
    cases h with | cons ha h => cases h with | cons hb h => cases h with | nil =>
    cases lit ha (by intros; simp) (by first | exact ni _ | exact nb _ | exact ns _ | exact nn _)
    cases lit hb (by intros; simp) (by first | exact ni _ | exact nb _ | exact ns _ | exact nn _)
    simpa [primSem] using ho

theorem field_rel {R} {f : String} : {ns : List String} → {as bs : List C} → {a : C} → VSL P R as bs → field f ns as = some a →
    ∃ b, field f ns bs = some b ∧ VS P R a b
  | [], _, _, _, _, h => by simp [field] at h
  | _ :: _, _, _, _, .nil, h => by simp [field] at h
  | n :: ns, _, _, a, .cons hb hbs, h => by
    simp only [field] at h ⊢
    split
    · next hn => rw [ite_eq_left hn] at h; cases h; exact ⟨_, rfl, hb⟩
    · next hn => rw [ite_eq_right hn] at h; exact field_rel hbs h

theorem fieldsOf_rel {R} {ns : List String} {as bs : List C} (hab : VSL P R as bs) : {fs : List String} → {us : List C} →
    fieldsOf ns as fs = some us → ∃ ws, fieldsOf ns bs fs = some ws ∧ VSL P R us ws
  | [], us, h => by simp [fieldsOf] at h; subst h; exact ⟨[], rfl, .nil⟩
  | f :: fs, us, h => by
    simp only [fieldsOf] at h
    split at h
    · next h1 h2 =>
      cases h
      obtain ⟨b, hb, hr⟩ := field_rel hab h1
      obtain ⟨r, hr', hrr⟩ := fieldsOf_rel hab h2
      exact ⟨b :: r, by simp [fieldsOf, hb, hr'], .cons hr hrr⟩
    · cases h

/-! ### The fundamental theorem -/

/-- Related closed substitutions, index by index. -/
def SR (P : Sem) (n : Nat) (σ σ' : Nat → C) : Prop := ∀ i, Cl 0 (σ i) ∧ Cl 0 (σ' i) ∧ ER P n (σ i) (σ' i)

theorem SR.mono {n m σ σ'} (h : m ≤ n) (hs : SR P n σ σ') : SR P m σ σ' := fun i => ⟨(hs i).1, (hs i).2.1, (hs i).2.2.mono h⟩

theorem not_ev_fv {x v k} : ¬ Ev P (.fv x) v k := by intro h; cases h
theorem ER.fv {n x e} : ER P n (.fv x) e := fun _ _ _ h => absurd h not_ev_fv

theorem SR.nth {n us ws} (h : VRL P n us ws) : SR P n (nth us) (nth ws) := by
  intro i
  have hv := VRL.vals h
  refine ⟨nth_cl ((clL_iff _ _).1 hv.1.2) i, nth_cl ((clL_iff _ _).1 hv.2.2) i, ?_⟩
  by_cases hi : i < us.length
  · exact VR.er (VSL.get h i hi)
  · have : TsProof.nth us i = bot := by simp [TsProof.nth, List.getD, Nat.le_of_not_lt hi]
    rw [this]; exact ER.fv

theorem SR.scons {m k σ σ' us ws} (h : VRL P m us ws) (hs : SR P m σ σ') :
    SR P m (scons k (TsProof.nth us) σ) (scons k (TsProof.nth ws) σ') := by
  intro i
  unfold TsProof.scons
  split
  · exact SR.nth h i
  · exact hs _

theorem ER.opn {m k σ σ' us ws b} (h : VRL P m us ws) (hs : SR P m σ σ')
    (hb : ∀ τ τ', SR P m τ τ' → ER P m (sub 0 τ b) (sub 0 τ' b)) :
    ER P m (opn us (sub k σ b)) (opn ws (sub k σ' b)) := by
  rw [opn_sub (fun i => (hs i).1), opn_sub (fun i => (hs i).2.1)]
  exact hb _ _ (hs.scons h)

/-- Refinement of lists of terms, left to right. -/
def ERL (P : Sem) (n : Nat) (es es' : List C) : Prop :=
  ∀ k us, k ≤ n → EvL P es us k → ∃ us' k', EvL P es' us' k' ∧ VRL P (n - k) us us'

theorem ERL.cons {n e e' es es'} (h : ER P n e e') (hs : ERL P n es es') : ERL P n (e :: es) (e' :: es') := by
  intro k us hk hu
  cases hu with
  | cons h1 h2 =>
    obtain ⟨u', j, h1', hr⟩ := h _ _ (by omega) h1
    obtain ⟨us', j', h2', hrs⟩ := hs _ _ (by omega) h2
    exact ⟨_, _, .cons h1' h2', .cons (VR.mono (by omega) hr) (VRL.mono (by omega) hrs)⟩

theorem ERL.nil {n} : ERL P n [] [] := by
  intro k us _ hu; cases hu; exact ⟨[], 0, .nil, .nil⟩

theorem callee_fn {v vs b} (h : callee P v vs = some b) (hv : Cl 0 v) : FnV P v := by
  unfold callee at h
  split at h
  · exact ⟨hv, .inl ⟨_, _, rfl⟩⟩
  · split at h
    · next hf => exact ⟨hv, .inr ⟨_, _, rfl, hf⟩⟩
    · cases h
  · cases h

theorem VR.toFR {n v w} (h : VR P n v w) (hv : FnV P v) : FR P n v w := by
  cases h with
  | fn h => exact h
  | _ => rcases hv.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h

theorem ER.app {n f f' as as'} (hf : ER P n f f') (ha : ERL P n as as') : ER P n (.app f as) (.app f' as') := by
  intro k u hk hu
  cases hu with
  | @app _ _ g vs b _ k₁ k₂ k₃ h1 h2 h3 h4 =>
    obtain ⟨g', j1, e1, r1⟩ := hf _ _ (by omega) h1
    obtain ⟨ws, j2, e2, r2⟩ := ha _ _ (by omega) h2
    have hr := (FR_iff.1 (VR.toFR r1 (callee_fn h3 (VR.vals r1).1.2))).2.2 (n - (k₁ + k₂ + 1)) (by omega) vs ws (VRL.mono (by omega) r2) b h3
    obtain ⟨b', hb', hr⟩ := hr
    obtain ⟨u', j3, e3, r3⟩ := hr _ _ (by omega) h4
    exact ⟨u', _, .app e1 e2 hb' e3, VR.mono (by omega) r3⟩

theorem ER.prim {n o as as'} (ha : ERL P n as as') : ER P n (.prim o as) (.prim o as') := by
  intro k u hk hu
  cases hu with
  | prim h1 h2 =>
    obtain ⟨ws, j, e, r⟩ := ha _ _ hk h1
    have h3 := primSem_rel (P := P) (fun _ _ => FR.fns) r h2
    refine ⟨u, j, .prim e h3, ?_⟩
    rcases primSem_lit h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .int _
    · exact .bool _
    · exact .str _
    · exact .num _

theorem ER.ctor {n t ns as as'} (ha : ERL P n as as') : ER P n (.ctor t ns as) (.ctor t ns as') := by
  intro k u hk hu
  cases hu with
  | ctor hs hl h1 =>
    obtain ⟨ws, j, e, r⟩ := ha _ _ hk h1
    have l1 := h1.length
    have l2 := e.length
    have l3 := r.length
    exact ⟨_, j, .ctor hs (by omega) e, .ctor hs (by omega) r⟩

theorem VS.bool_inv {R b w} (hR : ∀ a b, R a b → FnV P a ∧ FnV P b) (h : VS P R (.bool b) w) : w = .bool b := by
  cases h with
  | bool => rfl
  | fn h => rcases (hR _ _ h).1.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h

theorem VS.ctor_inv {R t ns as w} (hR : ∀ a b, R a b → FnV P a ∧ FnV P b) (h : VS P R (.ctor t ns as) w) :
    ∃ bs, w = .ctor t ns bs ∧ VSL P R as bs := by
  cases h with
  | ctor _ _ h => exact ⟨_, rfl, h⟩
  | fn h => rcases (hR _ _ h).1.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h

section
variable (n : Nat) (IH : ∀ m, m < n → ∀ (t : C) σ σ', SR P m σ σ' → ER P m (sub 0 σ t) (sub 0 σ' t))
include IH
set_option linter.unusedSectionVars false
mutual
theorem fund_step : (t : C) → ∀ m, m ≤ n → ∀ σ σ', SR P m σ σ' → ER P m (sub 0 σ t) (sub 0 σ' t) := by
  intro t m hm σ σ' hs
  cases t with
  | bv i => simpa [sub] using (hs i).2.2
  | fv x => exact ER.fv
  | int i => intro k u _ hu; cases hu; exact ⟨_, _, .int i, .int i⟩
  | bool i => intro k u _ hu; cases hu; exact ⟨_, _, .bool i, .bool i⟩
  | str i => intro k u _ hu; cases hu; exact ⟨_, _, .str i, .str i⟩
  | num i => intro k u _ hu; cases hu; exact ⟨_, _, .num i, .num i⟩
  | ref f =>
    intro k u hk hu
    cases hu with
    | func hf =>
      refine ⟨_, _, .func hf, .fn (FR_iff.2 ⟨⟨show Cl 0 (.ref f) from trivial, .inr ⟨_, _, rfl, hf⟩⟩, ⟨show Cl 0 (.ref f) from trivial, .inr ⟨_, _, rfl, hf⟩⟩, ?_⟩)⟩
      intro j hj as bs hab b hb
      simp only [callee, hf] at hb ⊢
      rw [← hab.length]
      split at hb
      · next hl =>
        cases hb
        exact ⟨_, by rw [ite_eq_left hl]; rfl, IH j (by omega) _ _ _ (SR.nth hab.rev)⟩
      · cases hb
    | @const _ b _ k hf hc hb =>
      have h := IH (m - 1) (by omega) b (fun _ => bot) (fun _ => bot) (fun i => ⟨trivial, trivial, ER.fv⟩)
      rw [sub_cl _ (P.const_cl hc)] at h
      obtain ⟨w, j, e, r⟩ := h _ _ (by omega) hb
      exact ⟨w, _, .const hf hc e, VR.mono (by omega) r⟩
  | ctor t ns as => exact ER.ctor (fund_stepL as m hm σ σ' hs)
  | app f as => exact ER.app (fund_step f m hm σ σ' hs) (fund_stepL as m hm σ σ' hs)
  | prim o as => exact ER.prim (fund_stepL as m hm σ σ' hs)
  | lam ts b =>
    intro k u hk hu
    simp only [sub] at hu ⊢
    cases hu
    have c1 := cl_sub (fun i => (hs i).1) (.lam ts b) 0
    have c2 := cl_sub (fun i => (hs i).2.1) (.lam ts b) 0
    refine ⟨_, _, .lam _ _, .fn (FR_iff.2 ⟨⟨c1, .inl ⟨_, _, rfl⟩⟩, ⟨c2, .inl ⟨_, _, rfl⟩⟩, ?_⟩)⟩
    intro j hj as bs hab c hc
    simp only [callee] at hc ⊢
    rw [← hab.length]
    split at hc
    · next hl =>
      cases hc
      exact ⟨_, by rw [ite_eq_left hl], ER.opn hab.rev (hs.mono (by omega)) fun τ τ' hτ => IH j (by omega) _ _ _ hτ⟩
    · cases hc
  | ite c a b =>
    intro k u hk hu
    simp only [sub] at hu ⊢
    cases hu with
    | iteT h1 h2 =>
      obtain ⟨w, j, e, r⟩ := fund_step c m hm σ σ' hs _ _ (by omega) h1
      cases VS.bool_inv (fun _ _ => FR.fns) r
      obtain ⟨w, j', e', r'⟩ := fund_step a m hm σ σ' hs _ _ (by omega) h2
      exact ⟨w, _, .iteT e e', VR.mono (by omega) r'⟩
    | iteF h1 h2 =>
      obtain ⟨w, j, e, r⟩ := fund_step c m hm σ σ' hs _ _ (by omega) h1
      cases VS.bool_inv (fun _ _ => FR.fns) r
      obtain ⟨w, j', e', r'⟩ := fund_step b m hm σ σ' hs _ _ (by omega) h2
      exact ⟨w, _, .iteF e e', VR.mono (by omega) r'⟩
  | mtch s hdr bs =>
    intro k u hk hu
    simp only [sub] at hu ⊢
    cases hu with
    | @mtch _ _ _ t ns vs fs b us _ k₁ k₂ h1 h2 h3 h4 =>
      obtain ⟨w, j, e, r⟩ := fund_step s m hm σ σ' hs _ _ (by omega) h1
      obtain ⟨ws, rfl, r2⟩ := VS.ctor_inv (fun _ _ => FR.fns) r
      obtain ⟨us', hus, r3⟩ := fieldsOf_rel r2 h3
      obtain ⟨b', hb', r'⟩ := fund_stepB hdr bs t fs b m hm σ σ' hs h2
      obtain ⟨w, j', e', r''⟩ := r' (m - k₁) (by omega) us us' r3 _ _ (by omega) h4
      exact ⟨w, _, .mtch e hb' hus e', VR.mono (by omega) r''⟩
  | lett a b =>
    intro k u hk hu
    simp only [sub] at hu ⊢
    cases hu with
    | @lett _ _ v _ k₁ k₂ h1 h2 =>
      obtain ⟨w, j, e, r⟩ := fund_step a m hm σ σ' hs _ _ (by omega) h1
      have := ER.opn (k := 0 + 1) (.cons r .nil) (hs.mono (Nat.sub_le m k₁)) fun τ τ' hτ => fund_step b (m - k₁) (by omega) τ τ' hτ
      obtain ⟨w', j', e', r'⟩ := this _ _ (by omega) h2
      exact ⟨w', _, .lett e e', VR.mono (by omega) r'⟩
theorem fund_stepL : (ts : List C) → ∀ m, m ≤ n → ∀ σ σ', SR P m σ σ' → ERL P m (subL 0 σ ts) (subL 0 σ' ts) := by
  intro ts m hm σ σ' hs
  cases ts with
  | nil => exact ERL.nil
  | cons a as => exact ERL.cons (fund_step a m hm σ σ' hs) (fund_stepL as m hm σ σ' hs)
theorem fund_stepB : (hdr : List (String × List String)) → (bs : List C) → ∀ t fs b, ∀ m, m ≤ n → ∀ σ σ', SR P m σ σ' →
    arm t hdr (subB 0 σ hdr bs) = some (fs, b) → ∃ b', arm t hdr (subB 0 σ' hdr bs) = some (fs, b') ∧
      ∀ j, j ≤ m → ∀ us us', VRL P j us us' → ER P j (opn us.reverse b) (opn us'.reverse b') := by
  intro hdr bs t fs b m hm σ σ' hs h
  cases hdr with
  | nil => simp [arm] at h
  | cons hd hdr =>
    cases bs with
    | nil => simp [subB, arm] at h
    | cons c cs =>
      simp only [subB, arm] at h ⊢
      split at h
      · next ht =>
        cases h
        refine ⟨_, by rw [ite_eq_left ht], ?_⟩
        intro j hj us us' hu
        exact ER.opn hu.rev (hs.mono hj) fun τ τ' hτ => fund_step c j (by omega) τ τ' hτ
      · next ht =>
        rw [ite_eq_right ht]
        exact fund_stepB hdr cs t fs b m hm σ σ' hs h
end
end

end TsProof
