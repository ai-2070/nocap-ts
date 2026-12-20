/-
The rules and operators of the normalizer are correct: each rewrite step gives
a term that refines the one it replaces.
-/
import TsProof.Norm
import TsProof.Order
namespace TsProof

theorem cl_fv (x : String) : Cl 0 (C.fv x) := trivial

/-- What a program computes. -/
def Prog.sem (p : Prog) : Sem where
  func f := match p.defOf f with
    | some { params := some ps, body := b, .. } => some (ps.length, tr (ps.map (·.1)).reverse C.fv b)
    | _ => none
  const f := match p.defOf f with
    | some { params := none, body := b, .. } => some (tr [] C.fv b)
    | _ => none
  shape t ns := ∃ d ∈ p.allDatas, ∃ c ∈ d.ctors, c.tag = t ∧ ns = sortNames (c.fields.map (·.1))
  func_cl := by
    intro f n b h
    split at h
    · cases h
      have := tr_cl (ρ := C.fv) cl_fv ‹Term› (List.map (·.1) ‹List (String × Ty)›).reverse
      simpa using this
    · cases h
  const_cl := by
    intro f b h
    split at h
    · cases h; exact tr_cl cl_fv _ []
    · cases h

variable {P : Sem} {ρ : String → C}

/-- Environments map names to closed terms. -/
def ClE (ρ : String → C) : Prop := ∀ x, Cl 0 (ρ x)

theorem ClE.tr (h : ClE ρ) (t : Term) : Cl 0 (tr [] ρ t) := tr_cl h t []
theorem ClE.upd (h : ClE ρ) {ns vs} (hv : ClL 0 vs) : ClE (upd ns (nth vs) ρ) := by
  intro x
  unfold TsProof.upd
  split
  · exact nth_cl ((clL_iff _ _).1 hv) _
  · exact h x

def EvalsL (P : Sem) (es vs : List C) : Prop := ∃ k, EvL P es vs k

theorem evalsL_nil {vs} : EvalsL P [] vs ↔ vs = [] := by
  constructor
  · rintro ⟨_, h⟩; cases h; rfl
  · rintro rfl; exact ⟨0, .nil⟩
theorem evalsL_cons {e es vs} : EvalsL P (e :: es) vs ↔ ∃ u us, vs = u :: us ∧ Evals P e u ∧ EvalsL P es us := by
  constructor
  · rintro ⟨_, h⟩; cases h with | cons h1 h2 => exact ⟨_, _, rfl, ⟨_, h1⟩, ⟨_, h2⟩⟩
  · rintro ⟨_, _, rfl, ⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨_, .cons h1 h2⟩

theorem evals_prim {o es v} : Evals P (.prim o es) v ↔ ∃ vs, EvalsL P es vs ∧ primSem o vs = some v := by
  constructor
  · rintro ⟨_, h⟩; cases h with | prim h1 h2 => exact ⟨_, ⟨_, h1⟩, h2⟩
  · rintro ⟨_, ⟨_, h1⟩, h2⟩; exact ⟨_, .prim h1 h2⟩
theorem evals_int {i v} : Evals P (.int i) v ↔ v = .int i := ⟨fun ⟨_, h⟩ => by cases h; rfl, by rintro rfl; exact ⟨_, .int i⟩⟩
theorem evals_bool {i v} : Evals P (.bool i) v ↔ v = .bool i := ⟨fun ⟨_, h⟩ => by cases h; rfl, by rintro rfl; exact ⟨_, .bool i⟩⟩
theorem evals_str {i v} : Evals P (.str i) v ↔ v = .str i := ⟨fun ⟨_, h⟩ => by cases h; rfl, by rintro rfl; exact ⟨_, .str i⟩⟩
theorem evals_num {i v} : Evals P (.num i) v ↔ v = .num i := ⟨fun ⟨_, h⟩ => by cases h; rfl, by rintro rfl; exact ⟨_, .num i⟩⟩
theorem evals_ite {c a b v} : Evals P (.ite c a b) v ↔ (Evals P c (.bool true) ∧ Evals P a v) ∨ (Evals P c (.bool false) ∧ Evals P b v) := by
  constructor
  · rintro ⟨_, h⟩; cases h with
    | iteT h1 h2 => exact .inl ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    | iteF h1 h2 => exact .inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  · rintro (⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩)
    · exact ⟨_, .iteT h1 h2⟩
    · exact ⟨_, .iteF h1 h2⟩

theorem evals_not {e v} : Evals P (.prim .not [e]) v ↔ ∃ b, Evals P e (.bool b) ∧ v = .bool (!b) := by
  rw [evals_prim]
  constructor
  · rintro ⟨vs, h, ho⟩
    obtain ⟨u, us, rfl, h1, h2⟩ := evalsL_cons.1 h
    rw [evalsL_nil] at h2; subst h2
    cases u <;> simp [primSem] at ho
    exact ⟨_, h1, ho.symm⟩
  · rintro ⟨b, h, rfl⟩
    exact ⟨[.bool b], evalsL_cons.2 ⟨_, _, rfl, h, evalsL_nil.2 rfl⟩, rfl⟩
theorem evals_eq {a b v} : Evals P (.prim .eq [a, b]) v ↔ ∃ x y r, Evals P a x ∧ Evals P b y ∧ veq x y = some r ∧ v = .bool r := by
  rw [evals_prim]
  constructor
  · rintro ⟨vs, h, ho⟩
    obtain ⟨x, us, rfl, h1, h2⟩ := evalsL_cons.1 h
    obtain ⟨y, us, rfl, h3, h4⟩ := evalsL_cons.1 h2
    rw [evalsL_nil] at h4; subst h4
    simp only [primSem, Option.map_eq_some_iff] at ho
    obtain ⟨r, hr, rfl⟩ := ho
    exact ⟨x, y, r, h1, h3, hr, rfl⟩
  · rintro ⟨x, y, r, h1, h2, hr, rfl⟩
    exact ⟨[x, y], evalsL_cons.2 ⟨_, _, rfl, h1, evalsL_cons.2 ⟨_, _, rfl, h2, evalsL_nil.2 rfl⟩⟩, by simp [primSem, hr]⟩

/-- A term whose only values are literals is refined by any term with the same values. -/
theorem Le.lits {e e'} (h : ∀ v, Evals P e v → Evals P e' v ∧ ((∃ i, v = .int i) ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s) ∨ ∃ n, v = .num n)) : Le P e e' :=
  Le.of_ev fun v k hv => by
    obtain ⟨⟨j, h1⟩, h2⟩ := h v ⟨k, hv⟩
    refine ⟨v, j, h1, fun n => ?_⟩
    rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .int _
    · exact .bool _
    · exact .str _
    · exact .num _

mutual
/-- Values that are equal are the same. -/
theorem veq_true : (v w : C) → veq v w = some true → v = w := by
  intro v w h
  cases v <;> cases w <;> simp only [veq] at h <;> first
    | (cases h; done)
    | (simp at h; rw [h]; done)
    | skip
  split at h
  · next ht =>
    split at h
    · next hn => rw [ht, hn, veqL_true _ _ h]
    · cases h
  · cases h
theorem veqL_true : (v w : List C) → veqL v w = some true → v = w := by
  intro v w h
  cases v <;> cases w <;> simp [veqL] at h
  · rfl
  · split at h
    · next h1 h2 =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      rw [veq_true _ _ h1, veqL_true _ _ h2]
    · cases h
end
mutual
theorem veq_self : (v : C) → (r : Bool) → veq v v = some r → r = true := by
  intro v r h
  cases v <;> simp only [veq] at h <;> first
    | (cases h; done)
    | (simp at h; exact h)
    | exact veqL_self _ _ (by simpa using h)
theorem veqL_self : (v : List C) → (r : Bool) → veqL v v = some r → r = true := by
  intro v r h
  cases v <;> simp [veqL] at h
  · exact h
  · split at h
    · next h1 h2 =>
      cases h
      rw [veq_self _ _ h1, veqL_self _ _ h2]; rfl
    · cases h
end
mutual
theorem veq_comm : (v w : C) → veq v w = veq w v := by
  intro v w
  cases v <;> cases w <;> simp only [veq] <;> try (congr 1; exact Bool.beq_comm)
  next t ns as u ms bs =>
    by_cases h : t = u
    · subst h
      by_cases h' : ns = ms
      · subst h'; simp [veqL_comm as bs]
      · simp [h', Ne.symm h']
    · simp [h, Ne.symm h]
theorem veqL_comm : (v w : List C) → veqL v w = veqL w v := by
  intro v w
  cases v <;> cases w <;> simp only [veqL]
  next a as b bs =>
    have h1 := veq_comm a b
    have h2 := veqL_comm as bs
    cases h3 : veq b a <;> cases h4 : veqL bs as <;> simp [h1, h2, h3, h4]
end

/-! ### Rules -/

def RulesOK (P : Sem) (ρ : String → C) (rs : Rules) : Prop := ∀ r ∈ rs, Le P (tr [] ρ r.1) (tr [] ρ r.2)
def RulesFree (A : String → Prop) (rs : Rules) : Prop := ∀ r ∈ rs, FreeIn A r.1 ∧ FreeIn A r.2

theorem RulesOK.append {rs qs} (h : RulesOK P ρ rs) (h' : RulesOK P ρ qs) : RulesOK P ρ (rs ++ qs) := by
  intro r hr; rcases List.mem_append.1 hr with h1 | h1
  · exact h r h1
  · exact h' r h1
theorem RulesFree.append {A rs qs} (h : RulesFree A rs) (h' : RulesFree A qs) : RulesFree A (rs ++ qs) := by
  intro r hr; rcases List.mem_append.1 hr with h1 | h1
  · exact h r h1
  · exact h' r h1

theorem find_key {rs : Rules} {t : Term} {r : Term × Term} (h : (rs.find? fun r => keyEq r.1 t) = some r) : r ∈ rs ∧ key r.1 = key t :=
  ⟨List.mem_of_find?_eq_some h, keyEq_iff (List.find?_some (p := fun r : Term × Term => keyEq r.1 t) h)⟩

theorem rule_le (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) (t : Term) : Le P (tr [] ρ t) (tr [] ρ (rule rs t)) := by
  unfold rule
  split
  · next r hr =>
    have h1 := h r (List.mem_of_find?_eq_some hr)
    rwa [tr_of_key ((find_key hr).2) ρ] at h1
  · exact Le.refl (hρ.tr t)

theorem rule_free {A} {rs : Rules} (h : RulesFree A rs) {t : Term} (ht : FreeIn A t) : FreeIn A (rule rs t) := by
  unfold rule
  split
  · next r hr => exact (h r (List.mem_of_find?_eq_some hr)).2
  · exact ht

/-- `t` evaluates to `true`. -/
abbrev Tru (P : Sem) (ρ : String → C) (t : Term) : Prop := Evals P (tr [] ρ t) (.bool true)

theorem conjs_tru : (t : Term) → Tru P ρ t → ∀ c ∈ conjs t, Tru P ρ c
  | .ite c a (.bool false), h => by
    intro d hd
    simp only [Tru, tr, evals_ite] at h
    rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
    · simp only [conjs, List.mem_append] at hd
      rcases hd with hd | hd
      · exact conjs_tru c h1 d hd
      · exact conjs_tru a h2 d hd
    · rw [evals_bool] at h2; cases h2
  | .ite _ _ (.bool true), h | .ite _ _ (.var _), h | .ite _ _ (.ref _), h | .ite _ _ (.int _), h | .ite _ _ (.str _), h | .ite _ _ (.num _), h
  | .ite _ _ (.ctor ..), h | .ite _ _ (.lam ..), h | .ite _ _ (.app ..), h | .ite _ _ (.prim ..), h | .ite _ _ (.ite ..), h
  | .ite _ _ (.mtch ..), h | .ite _ _ (.lett ..), h
  | .var _, h | .ref _, h | .int _, h | .bool _, h | .str _, h | .num _, h | .ctor .., h | .lam .., h | .app .., h | .prim .., h
  | .mtch .., h | .lett .., h => by
    intro d hd; simp [conjs] at hd; subst hd; exact h

theorem conjs_free {A : String → Prop} : (t : Term) → FreeIn A t → ∀ c ∈ conjs t, FreeIn A c
  | .ite c a (.bool false), h => by
    intro d hd
    simp only [conjs, List.mem_append] at hd
    rcases hd with hd | hd
    · exact conjs_free c h.1 d hd
    · exact conjs_free a h.2.1 d hd
  | .ite _ _ (.bool true), h | .ite _ _ (.var _), h | .ite _ _ (.ref _), h | .ite _ _ (.int _), h | .ite _ _ (.str _), h | .ite _ _ (.num _), h
  | .ite _ _ (.ctor ..), h | .ite _ _ (.lam ..), h | .ite _ _ (.app ..), h | .ite _ _ (.prim ..), h | .ite _ _ (.ite ..), h
  | .ite _ _ (.mtch ..), h | .ite _ _ (.lett ..), h
  | .var _, h | .ref _, h | .int _, h | .bool _, h | .str _, h | .num _, h | .ctor .., h | .lam .., h | .app .., h | .prim .., h
  | .mtch .., h | .lett .., h => by
    intro d hd; simp [conjs] at hd; subst hd; exact h

/-- Two terms with the same Boolean value refine each other. -/
theorem Le.same_bool {e e' b} (h : Evals P e (.bool b)) (h' : Evals P e' (.bool b)) : Le P e e' :=
  Le.lits fun v hv => by cases hv.det h; exact ⟨h', .inr (.inl ⟨_, rfl⟩)⟩

theorem eq_tru {a b : Term} (hρ : ClE ρ) (h : Tru P ρ (.prim .eq [a, b])) : Le P (tr [] ρ a) (tr [] ρ b) ∧ Le P (tr [] ρ b) (tr [] ρ a) := by
  simp only [Tru, tr, trL, Op.canon, evals_eq] at h
  obtain ⟨x, y, r, ⟨_, h1⟩, ⟨_, h2⟩, h3, h4⟩ := h
  cases h4
  cases veq_true _ _ h3
  exact ⟨(Le.to_val h1 (hρ.tr a)).trans (Le.from_val h2 (hρ.tr b)), (Le.to_val h2 (hρ.tr b)).trans (Le.from_val h1 (hρ.tr a))⟩

theorem tru_rule {c : Term} (h : Tru P ρ c) : RulesOK P ρ [(c, TRUE)] := by
  intro r hr; simp at hr; subst hr
  exact Le.same_bool h (evals_bool.2 rfl)
theorem fls_rule {c : Term} (h : Evals P (tr [] ρ c) (.bool false)) : RulesOK P ρ [(c, FALSE)] := by
  intro r hr; simp at hr; subst hr
  exact Le.same_bool h (evals_bool.2 rfl)

theorem factRule_ok (hρ : ClE ρ) {c : Term} (h : Tru P ρ c) : RulesOK P ρ (factRule c) := by
  unfold factRule
  split
  · have he := eq_tru hρ h
    split
    · intro r hr; simp at hr; subst hr; exact he.1
    · split
      · intro r hr; simp at hr; subst hr; exact he.2
      · exact tru_rule h
  · simp only [Tru, tr, trL, Op.canon, evals_not] at h
    obtain ⟨b, hb, e⟩ := h
    cases b <;> simp at e
    exact fls_rule hb
  · intro r hr; cases hr
  · exact tru_rule h

theorem factRule_free {A} {c : Term} (h : FreeIn A c) : RulesFree A (factRule c) := by
  unfold factRule
  split
  · have h1 : FreeIn A _ ∧ FreeIn A _ := ⟨h.1, h.2.1⟩
    split
    · intro r hr; simp at hr; subst hr; exact h1
    · split
      · intro r hr; simp at hr; subst hr; exact h1.symm
      · intro r hr; simp at hr; subst hr; exact ⟨h, trivial⟩
  · intro r hr; simp at hr; subst hr; exact ⟨h.1, trivial⟩
  · intro r hr; cases hr
  · intro r hr; simp at hr; subst hr; exact ⟨h, trivial⟩

theorem rulesFromFact_ok (hρ : ClE ρ) {c : Term} (h : Tru P ρ c) : RulesOK P ρ (rulesFromFact c) := by
  intro r hr
  simp only [rulesFromFact, List.mem_reverse, List.mem_flatMap] at hr
  obtain ⟨d, hd, hr⟩ := hr
  exact factRule_ok hρ (conjs_tru c h d hd) r hr
theorem rulesFromFact_free {A} {c : Term} (h : FreeIn A c) : RulesFree A (rulesFromFact c) := by
  intro r hr
  simp only [rulesFromFact, List.mem_reverse, List.mem_flatMap] at hr
  obtain ⟨d, hd, hr⟩ := hr
  exact factRule_free (conjs_free c h d hd) r hr

theorem rulesFromFalse_ok (hρ : ClE ρ) {c : Term} (h : Evals P (tr [] ρ c) (.bool false)) : RulesOK P ρ (rulesFromFalse c) := by
  unfold rulesFromFalse
  split
  · simp only [tr, trL, Op.canon, evals_not] at h
    obtain ⟨b, hb, e⟩ := h
    cases b <;> simp at e
    exact rulesFromFact_ok hρ hb
  · exact fls_rule h
theorem rulesFromFalse_free {A} {c : Term} (h : FreeIn A c) : RulesFree A (rulesFromFalse c) := by
  unfold rulesFromFalse
  split
  · exact rulesFromFact_free h.1
  · intro r hr; simp at hr; subst hr; exact ⟨h, trivial⟩

/-! ### Operators -/

theorem notN_ok (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) {a : Term} {b : Bool} (ha : Evals P (tr [] ρ a) (.bool b)) :
    Evals P (tr [] ρ (notN rs a)) (.bool (!b)) := by
  unfold notN
  split
  · simp only [tr, evals_bool] at ha; cases ha; exact evals_bool.2 rfl
  · simp only [tr, trL, Op.canon, evals_not] at ha
    obtain ⟨c, hc, e⟩ := ha
    cases e; simpa using hc
  · refine (rule_le hρ h _).bool ?_
    simp only [tr, trL, Op.canon, evals_not]
    exact ⟨b, ha, rfl⟩

theorem notN_free {A} {rs : Rules} (h : RulesFree A rs) {a : Term} (ha : FreeIn A a) : FreeIn A (notN rs a) := by
  unfold notN
  split
  · trivial
  · exact ha.1
  · exact rule_free h ⟨ha, trivial⟩

theorem insF_sorted {α} {n : String} {a : α} : {l : List (String × α)} → sorted (n :: l.map (·.1)) = true → insF (n, a) l = (n, a) :: l
  | [], _ => rfl
  | q :: qs, h => by
    simp only [List.map_cons, sorted, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [insF, h.1]

/-- Fields in canonical order stay as they are. -/
theorem sortF_sorted {α} : (l : List (String × α)) → sorted (l.map (·.1)) = true → sortF l = l
  | [], _ => rfl
  | p :: ps, h => by
    have h' : sorted (ps.map (·.1)) = true := by
      cases ps with
      | nil => rfl
      | cons q qs => simp only [List.map_cons, sorted, Bool.and_eq_true] at h; exact h.2
    rw [sortF, sortF_sorted ps h']
    exact insF_sorted h

theorem tr_ctor_sorted {t : String} {ns : List String} {as : List Term} (hs : sorted ns = true) (hl : ns.length = as.length) :
    tr [] ρ (.ctor t ns as) = .ctor t ns (trL [] ρ as) := by
  have h1 : (ns.zip (trL [] ρ as)).map (·.1) = ns := by
    rw [List.map_fst_zip]; simp [trL_eq_map, hl]
  have h2 : (ns.zip (trL [] ρ as)).map (·.2) = trL [] ρ as := by
    rw [List.map_snd_zip]; simp [trL_eq_map, hl]
  simp only [tr]
  rw [sortF_sorted _ (by rw [h1]; exact hs), h1, h2]

theorem evals_ctor {t ns es v} (h : Evals P (.ctor t ns es) v) : ∃ vs, v = .ctor t ns vs ∧ EvalsL P es vs := by
  obtain ⟨_, h⟩ := h
  cases h with | ctor _ _ h => exact ⟨_, rfl, _, h⟩

theorem conjAll_ok : (ps : List Term) → (xs : List Bool) → ps.length = xs.length →
    (∀ i (h : i < ps.length) (h' : i < xs.length), Evals P (tr [] ρ ps[i]) (.bool xs[i])) → Evals P (tr [] ρ (conjAll ps)) (.bool (xs.all id))
  | [], [], _, _ => evals_bool.2 rfl
  | [p], [x], _, h => by simpa [conjAll] using h 0 (by simp) (by simp)
  | p :: q :: ps, x :: y :: xs, hl, h => by
    have ih := conjAll_ok (q :: ps) (y :: xs) (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)
    have hp := h 0 (by simp) (by simp)
    simp only [conjAll, tr, evals_ite]
    cases x with
    | true => exact .inl ⟨by simpa using hp, by simpa using ih⟩
    | false => exact .inr ⟨by simpa using hp, evals_bool.2 (by simp)⟩

theorem keyEq_int {i j : Int} : keyEq (.int i) (.int j) = (i == j) := rfl
theorem keyEq_bool {i j : Bool} : keyEq (.bool i) (.bool j) = (i == j) := rfl
theorem keyEq_num {i j : Num} : keyEq (.num i) (.num j) = (i == j) := rfl
theorem keyEq_str {i j : JStr} : keyEq (.str i) (.str j) = (i == j) := rfl

theorem eqStuck_ok {rs : Rules} (h : RulesOK P ρ rs) {a b : Term} {r : Bool}
    (he : Evals P (.prim .eq [tr [] ρ a, tr [] ρ b]) (.bool r)) : Evals P (tr [] ρ (eqStuck rs a b)) (.bool r) := by
  unfold eqStuck
  split
  · next q hq =>
    have h1 := h q (List.mem_of_find?_eq_some hq)
    rw [tr_of_key ((find_key hq).2) ρ] at h1
    exact h1.bool he
  · split
    · next q hq =>
      have h1 := h q (List.mem_of_find?_eq_some hq)
      rw [tr_of_key ((find_key hq).2) ρ] at h1
      refine h1.bool ?_
      obtain ⟨x, y, s, h2, h3, h4, h5⟩ := evals_eq.1 he
      exact evals_eq.2 ⟨y, x, s, h3, h2, by rw [veq_comm]; exact h4, h5⟩
    · exact he

theorem eqBool_ok (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) {z w : Bool} {b : Term} (hb : Evals P (tr [] ρ b) (.bool w)) :
    Evals P (tr [] ρ (if z then b else notN rs b)) (.bool (z == w)) := by
  cases z
  · have := notN_ok hρ h hb; simpa using this
  · simpa using hb

theorem isB_eq {b : Bool} {p : Term} (h : isB b p = true) : p = .bool b := by
  cases p <;> simp [isB] at h
  rw [h]

mutual
theorem eqCore_ok (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) : (a b : Term) → keyEq a b = false → ∀ r,
    Evals P (.prim .eq [tr [] ρ a, tr [] ρ b]) (.bool r) → Evals P (tr [] ρ (eqCore rs a b)) (.bool r) := by
  intro a b hk r he
  have he' := he
  obtain ⟨x, y, s, h2, h3, h4, h5⟩ := evals_eq.1 he
  cases h5
  unfold eqCore
  split
  · simp only [tr, evals_int] at h2 h3; subst h2; subst h3
    rw [keyEq_int] at hk; simp only [veq, hk] at h4; cases h4; exact evals_bool.2 rfl
  · simp only [tr, evals_bool] at h2 h3; subst h2; subst h3
    rw [keyEq_bool] at hk; simp only [veq, hk] at h4; cases h4; exact evals_bool.2 rfl
  · simp only [tr, evals_str] at h2 h3; subst h2; subst h3
    rw [keyEq_str] at hk; simp only [veq, hk] at h4; cases h4; exact evals_bool.2 rfl
  · simp only [tr, evals_num] at h2 h3; subst h2; subst h3
    rw [keyEq_num] at hk; simp only [veq, hk] at h4; cases h4; exact evals_bool.2 rfl
  · next t ns as u ms bs =>
    split
    · next htu =>
      split
      · next hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        rw [tr_ctor_sorted hg.1.1.1 hg.1.2] at h2
        rw [tr_ctor_sorted hg.1.1.2 hg.2] at h3
        obtain ⟨vs, rfl, hv⟩ := evals_ctor h2
        obtain ⟨ws, rfl, hw⟩ := evals_ctor h3
        simp only [veq, htu, ite_true] at h4
        split at h4
        · next hn =>
          have hl : as.length = bs.length := by rw [← hg.1.2, ← hg.2, hn]
          rw [ite_eq_left hl]
          have := eqNL_ok hρ h as bs hl vs ws r hv hw h4
          split
          · next hx => rw [hx] at this; simp only at this; subst this; exact evals_bool.2 rfl
          · next ps hx =>
            rw [hx] at this
            obtain ⟨xs, e1, e2, e3⟩ := this
            subst e3
            exact conjAll_ok ps xs e1 e2
        · cases h4
      · exact he'
    · next htu =>
      have hc : ∀ (ρ' : String → C) t' (ns' : List String) as', ∃ ms' bs', tr [] ρ' (.ctor t' ns' as') = .ctor t' ms' bs' := fun _ _ _ _ => ⟨_, _, rfl⟩
      obtain ⟨_, _, e1⟩ := hc ρ t ns as
      obtain ⟨_, _, e2⟩ := hc ρ u ms bs
      rw [e1] at h2; rw [e2] at h3
      obtain ⟨vs, rfl, _⟩ := evals_ctor h2
      obtain ⟨ws, rfl, _⟩ := evals_ctor h3
      simp only [veq, htu, ite_false] at h4; cases h4; exact evals_bool.2 rfl
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · exact (rule_le hρ h _).bool (by simpa [tr, trL, Op.canon] using he')
  · simp only [tr, evals_bool] at h2; subst h2
    cases y <;> simp [veq] at h4
    subst h4
    exact eqBool_ok hρ h h3
  · simp only [tr, evals_bool] at h3; subst h3
    cases x <;> simp [veq] at h4
    subst h4
    rw [Bool.beq_comm]
    exact eqBool_ok hρ h h2
  · exact eqStuck_ok h he'
theorem eqNL_ok (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) : (as bs : List Term) → as.length = bs.length → ∀ vs ws r,
    EvalsL P (trL [] ρ as) vs → EvalsL P (trL [] ρ bs) ws → veqL vs ws = some r →
    match eqNL rs as bs with
    | none => r = false
    | some ps => ∃ xs : List Bool, ∃ _ : ps.length = xs.length,
        (∀ i (h : i < ps.length) (h' : i < xs.length), Evals P (tr [] ρ ps[i]) (.bool xs[i])) ∧ r = xs.all id := by
  intro as bs hl vs ws r hv hw hr
  cases as with
  | nil =>
    cases bs with
    | cons => simp at hl
    | nil =>
      simp only [trL, evalsL_nil] at hv hw; subst hv; subst hw
      simp only [veqL] at hr; cases hr
      exact ⟨[], rfl, by simp, rfl⟩
  | cons a as =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [trL, evalsL_cons] at hv hw
      obtain ⟨v, vs, rfl, hv1, hv2⟩ := hv
      obtain ⟨w, ws, rfl, hw1, hw2⟩ := hw
      simp only [veqL] at hr
      split at hr
      · next x y h1 h2 =>
        cases hr
        have ih := eqNL_ok hρ h as bs (by simpa using hl) vs ws y hv2 hw2 h2
        have hp : Evals P (tr [] ρ (if keyEq a b then TRUE else eqCore rs a b)) (.bool x) := by
          have he : Evals P (.prim .eq [tr [] ρ a, tr [] ρ b]) (.bool x) := evals_eq.2 ⟨v, w, x, hv1, hw1, h1, rfl⟩
          split
          · next hk =>
            rw [tr_of_key (keyEq_iff hk) ρ] at hv1
            cases hv1.det hw1
            cases veq_self _ _ h1
            exact evals_bool.2 rfl
          · next hk => exact eqCore_ok hρ h a b (by simpa using hk) x he
        simp only [eqNL]
        generalize (if keyEq a b then TRUE else eqCore rs a b) = p at hp
        generalize eqNL rs as bs = q at ih
        unfold addPart
        cases hf : isB false p with
        | true =>
          rw [isB_eq hf] at hp
          simp only [tr, evals_bool] at hp; cases hp; simp
        | false =>
          cases q with
          | none => simp only at ih; subst ih; simp
          | some ps =>
            obtain ⟨xs, e1, e2, e3⟩ := ih
            cases ht : isB true p with
            | true =>
              rw [isB_eq ht] at hp
              simp only [tr, evals_bool] at hp; cases hp
              exact ⟨xs, e1, e2, by simp [e3]⟩
            | false =>
              refine ⟨x :: xs, by simp [e1], ?_, by simp [e3]⟩
              intro i hi hi'
              cases i with
              | zero => exact hp
              | succ i => exact e2 i (by simpa using hi) (by simpa using hi')
      · cases hr
end

theorem eqN_ok (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) (a b : Term) {r : Bool}
    (he : Evals P (.prim .eq [tr [] ρ a, tr [] ρ b]) (.bool r)) : Evals P (tr [] ρ (eqN rs a b)) (.bool r) := by
  unfold eqN
  split
  · next hk =>
    obtain ⟨x, y, s, h2, h3, h4, h5⟩ := evals_eq.1 he
    cases h5
    rw [tr_of_key (keyEq_iff hk) ρ] at h2
    cases h2.det h3
    cases veq_self _ _ h4
    exact evals_bool.2 rfl
  · next hk => exact eqCore_ok hρ h a b (by simpa using hk) r he

theorem conjAll_free {A} : (ps : List Term) → (∀ p ∈ ps, FreeIn A p) → FreeIn A (conjAll ps)
  | [], _ => trivial
  | [p], h => h p (by simp)
  | p :: q :: ps, h => ⟨h p (by simp), conjAll_free (q :: ps) (fun r hr => h r (List.mem_cons_of_mem _ hr)), trivial⟩

theorem eqStuck_free {A} {rs : Rules} (h : RulesFree A rs) {a b : Term} (ha : FreeIn A a) (hb : FreeIn A b) : FreeIn A (eqStuck rs a b) := by
  unfold eqStuck
  split
  · next q hq => exact (h q (List.mem_of_find?_eq_some hq)).2
  · split
    · next q hq => exact (h q (List.mem_of_find?_eq_some hq)).2
    · exact ⟨ha, hb, trivial⟩

mutual
theorem eqCore_free {A} {rs : Rules} (h : RulesFree A rs) : (a b : Term) → FreeIn A a → FreeIn A b → FreeIn A (eqCore rs a b) := by
  intro a b ha hb
  unfold eqCore
  split
  · trivial
  · trivial
  · trivial
  · trivial
  · next t ns as u ms bs =>
    split
    · split
      · split
        · have := eqNL_free h as bs ha hb
          split
          · trivial
          · next ps hps => exact conjAll_free ps (this ps hps)
        · trivial
      · exact ⟨ha, hb, trivial⟩
    · trivial
  · exact rule_free h ⟨ha, hb, trivial⟩
  · exact rule_free h ⟨ha, hb, trivial⟩
  · exact rule_free h ⟨ha, hb, trivial⟩
  · exact rule_free h ⟨ha, hb, trivial⟩
  · exact rule_free h ⟨ha, hb, trivial⟩
  · exact rule_free h ⟨ha, hb, trivial⟩
  · split
    · exact hb
    · exact notN_free h hb
  · split
    · exact ha
    · exact notN_free h ha
  · exact eqStuck_free h ha hb
theorem eqNL_free {A} {rs : Rules} (h : RulesFree A rs) : (as bs : List Term) → FreeInL A as → FreeInL A bs →
    ∀ ps, eqNL rs as bs = some ps → ∀ p ∈ ps, FreeIn A p := by
  intro as bs ha hb ps hps p hp
  cases as with
  | nil => simp [eqNL] at hps; subst hps; cases hp
  | cons a as =>
    cases bs with
    | nil => simp [eqNL] at hps; subst hps; cases hp
    | cons b bs =>
      have h1 : FreeIn A (if keyEq a b then TRUE else eqCore rs a b) := by
        split
        · trivial
        · exact eqCore_free h a b ha.1 hb.1
      have ih := eqNL_free h as bs ha.2 hb.2
      simp only [eqNL] at hps
      generalize (if keyEq a b then TRUE else eqCore rs a b) = q at h1 hps
      unfold addPart at hps
      split at hps
      · cases hps
      · split at hps
        · cases hps
        · next hn =>
          split at hps
          · cases hps; exact ih _ hn p hp
          · cases hps
            cases hp with
            | head => exact h1
            | tail _ hp => exact ih _ hn p hp
end

theorem eqN_free {A} {rs : Rules} (h : RulesFree A rs) {a b : Term} (ha : FreeIn A a) (hb : FreeIn A b) : FreeIn A (eqN rs a b) := by
  unfold eqN
  split
  · trivial
  · exact eqCore_free h a b ha hb

theorem primN_free {A} {rs : Rules} (h : RulesFree A rs) {o : Op} {as : List Term} (ha : FreeInL A as) : FreeIn A (primN rs o as) := by
  unfold primN
  split <;> first
    | trivial
    | exact notN_free h ha.1
    | exact eqN_free h ha.1 ha.2.1
    | exact rule_free h ha

/-- **Operators.** -/
theorem primN_le (hρ : ClE ρ) {rs : Rules} (h : RulesOK P ρ rs) (o : Op) (as : List Term) :
    Le P (.prim o.canon (trL [] ρ as)) (tr [] ρ (primN rs o as)) := by
  have lit2 : ∀ {o : Op} {a b : C} {v}, Evals P (.prim o [a, b]) v → ∃ x y, Evals P a x ∧ Evals P b y ∧ primSem o [x, y] = some v := by
    intro o a b v hv
    obtain ⟨vs, h1, h2⟩ := evals_prim.1 hv
    obtain ⟨x, _, rfl, h3, h4⟩ := evalsL_cons.1 h1
    obtain ⟨y, _, rfl, h5, h6⟩ := evalsL_cons.1 h4
    rw [evalsL_nil] at h6; subst h6
    exact ⟨x, y, h3, h5, h2⟩
  unfold primN
  split
  case h_4 =>
    refine Le.lits fun v hv => ?_
    obtain ⟨vs, h1, h2⟩ := evals_prim.1 hv
    obtain ⟨x, _, rfl, h3, h4⟩ := evalsL_cons.1 h1
    simp only [trL, evalsL_nil] at h4; subst h4
    simp only [tr, evals_int] at h3; subst h3
    cases h2; exact ⟨evals_int.2 rfl, .inl ⟨_, rfl⟩⟩
  case h_8 =>
    refine Le.lits fun v hv => ?_
    simp only [trL, Op.canon, evals_not] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨notN_ok hρ h hb, .inr (.inl ⟨_, rfl⟩)⟩
  case h_9 | h_10 =>
    refine Le.lits fun v hv => ?_
    obtain ⟨_, _, r, _, _, _, rfl⟩ := evals_eq.1 hv
    exact ⟨eqN_ok hρ h _ _ hv, .inr (.inl ⟨_, rfl⟩)⟩
  case h_14 => exact rule_le hρ h (.prim _ _)
  case h_11 =>
    refine Le.lits fun v hv => ?_
    obtain ⟨vs, h1, h2⟩ := evals_prim.1 hv
    obtain ⟨x, _, rfl, h3, h4⟩ := evalsL_cons.1 h1
    simp only [trL, evalsL_nil] at h4; subst h4
    simp only [tr, evals_num] at h3; subst h3
    cases h2; exact ⟨evals_num.2 rfl, .inr (.inr (.inr ⟨_, rfl⟩))⟩
  all_goals
    refine Le.lits fun v hv => ?_
    obtain ⟨x, y, h1, h2, h3⟩ := lit2 hv
    simp only [tr, evals_int, evals_str, evals_num] at h1 h2; subst h1; subst h2
    cases h3
    first
      | exact ⟨evals_int.2 rfl, .inl ⟨_, rfl⟩⟩
      | exact ⟨evals_bool.2 rfl, .inr (.inl ⟨_, rfl⟩)⟩
      | exact ⟨evals_str.2 rfl, .inr (.inr (.inl ⟨_, rfl⟩))⟩
      | exact ⟨evals_num.2 rfl, .inr (.inr (.inr ⟨_, rfl⟩))⟩

end TsProof
