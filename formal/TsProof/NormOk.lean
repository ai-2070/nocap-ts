/-
**The normalizer is correct.** If `norm` turns `t` into `t'`, then `t ≼ t'`:
whatever `t` evaluates to, `t'` evaluates to as well, in every environment in
which the rules it was given are true.
-/
import TsProof.Binds
namespace TsProof

/-- What the normalizer needs of a program: bodies mention only their parameters, and no constructor repeats a field. -/
structure Prog.Tidy (p : Prog) : Prop where
  body : ∀ {f d}, p.defOf f = some d → FreeIn (fun x => x ∈ (d.params.getD []).map (·.1)) d.body
  fields : ∀ d ∈ p.allDatas, ∀ c ∈ d.ctors, (c.fields.map (·.1)).Nodup

variable {cf : Cfg} {ρ δ : String → C}

/-- The specification of `norm`, as an assumption about the calls below. -/
def Spec (cf : Cfg) (rec : Rec) : Prop :=
  ∀ {rs t env unf st t' st' A}, rec rs t env unf st = .ok t' st' → RulesFree A rs → Old cf.scope A st → FreeIn (EnvF env A) t →
    FreeIn A t' ∧ st.fresh ≤ st'.fresh ∧
    ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeIn (EnvS cf.prog.sem env δ ρ) t → Le cf.prog.sem (tr [] δ t) (tr [] ρ t')

theorem bind_ok {α β} {x : M α} {f : α → M β} {st b st'} (h : (x >>= f) st = .ok b st') : ∃ a st1, x st = .ok a st1 ∧ f a st1 = .ok b st' := by
  simp only [bind] at h
  split at h
  · next a st1 hx => exact ⟨a, st1, hx, h⟩
  · cases h
  · cases h

theorem pure_ok {α} {a b : α} {st st'} (h : (pure a : M α) st = .ok b st') : a = b ∧ st = st' := by
  simp only [pure] at h; cases h; exact ⟨rfl, rfl⟩

theorem RulesFree.mono {A B : String → Prop} (h : ∀ x, A x → B x) {rs} (hr : RulesFree A rs) : RulesFree B rs :=
  fun r hm => ⟨(hr r hm).1.mono h _, (hr r hm).2.mono h _⟩

theorem EnvF.mono {env} {A B : String → Prop} (h : ∀ x, A x → B x) {x} (he : EnvF env A x) : EnvF env B x := by
  unfold EnvF at he ⊢
  split at he
  · exact he.mono h _
  · exact h _ he

/-- Rules stay true when fresh names get values. -/
theorem RulesOK.upd {P : Sem} {A : String → Prop} {rs} (h : RulesOK P ρ rs) (hf : RulesFree A rs) {ns τ} (hn : ∀ y ∈ ns, ¬ A y) : RulesOK P (upd ns τ ρ) rs := by
  intro r hr
  rw [tr_upd (hf r hr).1 hn, tr_upd (hf r hr).2 hn]
  exact h r hr

/-- Numbers for fresh names only go up. -/
def Mono {α} (x : M α) : Prop := ∀ st, match x st with
  | .ok _ st' => st.fresh ≤ st'.fresh
  | .stuck st' => st.fresh ≤ st'.fresh
  | .oof => True

section
variable {rec : Rec} (hrec : Spec cf rec)
include hrec
set_option linter.unusedSectionVars false

theorem mapT_ok : {as : List Term} → {rs : Rules} → {env : Env} → {unf : Bool} → {st st' : St} → {as' : List Term} → {A : String → Prop} →
    mapT (fun a => rec rs a env unf) as st = .ok as' st' → RulesFree A rs → Old cf.scope A st → FreeInL (EnvF env A) as →
    FreeInL A as' ∧ st.fresh ≤ st'.fresh ∧ as'.length = as.length ∧
    ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeInL (EnvS cf.prog.sem env δ ρ) as → All2 (Le cf.prog.sem) (trL [] δ as) (trL [] ρ as')
  | [], _, _, _, _, _, _, _, h, _, _, _ => by
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨trivial, Nat.le_refl _, rfl, fun _ _ _ _ _ _ => trivial⟩
  | a :: as, rs, env, unf, st, st', as', A, h, hrs, ho, hf => by
    obtain ⟨u, st1, h1, h⟩ := bind_ok h
    obtain ⟨us, st2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨a1, a2, a3⟩ := hrec h1 hrs ho hf.1
    obtain ⟨b1, b2, b3, b4⟩ := mapT_ok h2 hrs (ho.mono a2) hf.2
    exact ⟨⟨a1, b1⟩, by omega, by simp [b3], fun ρ δ c1 c2 c3 c4 => ⟨a3 ρ δ c1 c2 c3 c4.1, b4 ρ δ c1 c2 c3 c4.2⟩⟩

/-- Running a body whose parameters stand for the given terms. -/
theorem body_ok {rs : Rules} {b : Term} {xs : List String} {as : List Term} {unf : Bool} {st st' : St} {t' : Term} {A : String → Prop}
    (h : rec rs b (bindEnv xs as []) unf st = .ok t' st') (hl : xs.length = as.length) (hrs : RulesFree A rs) (ho : Old cf.scope A st)
    (has : FreeInL A as) (hb : FreeIn (fun x => x ∈ xs ∨ A x) b) :
    FreeIn A t' ∧ st.fresh ≤ st'.fresh ∧
    ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeIn (fun x => x ∈ xs ∨ Le cf.prog.sem (δ x) (ρ x)) b →
      ∀ vs, EvalsL cf.prog.sem (trL [] ρ as) vs → Le cf.prog.sem (opn vs.reverse (tr xs.reverse δ b)) (tr [] ρ t') := by
  obtain ⟨a1, a2, a3⟩ := hrec h hrs ho (hb.mono (fun x hx => envF_bind hl has (hx.imp id fun h => h)) _)
  refine ⟨a1, a2, fun ρ δ hρ hδ hr hs vs hv => ?_⟩
  have hc := trL_cl hρ as []
  obtain ⟨k, hv'⟩ := hv
  have hvc : ClL 0 vs := hv'.cl hc
  rw [opn_tr hδ]
  have hvr : ClL 0 vs.reverse := (clL_iff _ _).2 fun v hv => (clL_iff _ _).1 hvc v (by simpa using hv)
  exact a3 ρ _ hρ (hδ.upd hvr) hr (hs.mono (fun x hx => envS_bind hl (EvalsL.from ⟨k, hv'⟩ hc) (hx.imp id fun h => h)) _)

theorem applyT_ok (hp : cf.prog.Tidy) (hmono : ∀ rs t env unf, Mono (rec rs t env unf)) {rs : Rules} {f : Term} {as : List Term} {unf : Bool} {st st' : St} {t' : Term} {A : String → Prop}
    (h : applyT cf rec rs f as unf st = .ok t' st') (hrs : RulesFree A rs) (ho : Old cf.scope A st) (hf : FreeIn A f) (has : FreeInL A as) :
    FreeIn A t' ∧ st.fresh ≤ st'.fresh ∧
    ∀ ρ, ClE ρ → RulesOK cf.prog.sem ρ rs → Le cf.prog.sem (.app (tr [] ρ f) (trL [] ρ as)) (tr [] ρ t') := by
  have folded : ∀ {st}, (pure (rule rs (.app f as)) : M Term) st = .ok t' st' → FreeIn A t' ∧ st.fresh ≤ st'.fresh ∧
      ∀ ρ, ClE ρ → RulesOK cf.prog.sem ρ rs → Le cf.prog.sem (.app (tr [] ρ f) (trL [] ρ as)) (tr [] ρ t') := by
    intro st h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rule_free hrs ⟨hf, has⟩, Nat.le_refl _, fun ρ hρ hr => rule_le hρ hr (.app f as)⟩
  unfold applyT at h
  split at h
  · next ps b =>
    split at h
    · next hl =>
      have hl' : (ps.map (·.1)).length = as.length := by simpa using hl
      obtain ⟨a1, a2, a3⟩ := body_ok (rec := rec) (unf := unf) hrec h hl' hrs ho has hf
      refine ⟨a1, a2, fun ρ hρ hr => Le.of_ev fun v k hv => ?_⟩
      cases hv with
      | app h1 h2 h3 h4 =>
        simp only [tr] at h1
        cases h1
        simp only [callee] at h3
        split at h3
        · cases h3
          have := a3 ρ ρ hρ hρ hr (FreeIn.mono (fun x _ => .inr (Le.refl (hρ x))) _ hf) _ ⟨_, h2⟩
          simp only [List.append_nil] at h4
          exact this.ev h4
        · cases h3
    · exact folded h
  · next g =>
    cases hd : cf.prog.defOf g with
    | none => simp only [hd] at h; exact folded h
    | some d =>
      obtain ⟨nm, tps, params, res, b⟩ := d
      cases params with
      | none => simp only [hd] at h; exact folded h
      | some ps =>
        simp only [hd] at h
        split at h
        · next hl =>
          have hl' : (ps.map (·.1)).length = as.length := by simpa using hl
          have hm := hmono rs b (bindEnv (ps.map (·.1)) as []) true st
          unfold M.orElse' at h
          cases hx : rec rs b (bindEnv (ps.map (·.1)) as []) true st with
          | oof => simp only [hx] at h; cases h
          | stuck st1 =>
            simp only [hx] at h hm
            obtain ⟨b1, b2, b3⟩ := folded h
            exact ⟨b1, by omega, b3⟩
          | ok u st1 =>
            simp only [hx] at h
            cases h
            have hb := hp.body hd
            simp only [Option.getD_some] at hb
            obtain ⟨a1, a2, a3⟩ := body_ok (rec := rec) (unf := true) hrec hx hl' hrs ho has (hb.mono (fun _ => .inl) _)
            refine ⟨a1, a2, fun ρ hρ hr => Le.of_ev fun v k hv => ?_⟩
            have hfn : cf.prog.sem.func g = some (ps.length, tr (ps.map (·.1)).reverse C.fv b) := by simp only [Prog.sem, hd]
            cases hv with
            | app h1 h2 h3 h4 =>
              simp only [tr] at h1
              cases h1 with
              | const hn => rw [hfn] at hn; cases hn
              | func =>
                simp only [callee, hfn] at h3
                split at h3
                · cases h3
                  exact (a3 ρ C.fv hρ cl_fv hr (hb.mono (fun _ => .inl) _) _ ⟨_, h2⟩).ev h4
                · cases h3
        · exact folded h
  · exact folded h
end

/-! ### Matches -/

theorem arm_tr {t : String} {δ : String → C} : {hdr : List (String × List (String × String))} → {bs : List Term} → {binds : List (String × String)} → {b : Term} →
    armT t hdr bs = some (binds, b) → arm t (hdr.map fun h => (h.1, h.2.map (·.1))) (trB [] δ hdr bs) = some (binds.map (·.1), tr (binds.map (·.2)).reverse δ b)
  | h :: hs, b :: bs, binds, c, ha => by
    simp only [armT] at ha
    simp only [List.map_cons, trB, arm]
    split at ha
    · next he => cases ha; rw [ite_eq_left he]; simp
    · next he => rw [ite_eq_right he]; exact arm_tr ha
  | [], _, _, _, ha => by simp [armT] at ha
  | _ :: _, [], _, _, ha => by simp [armT] at ha

theorem armT_free {A} {t : String} : {hdr : List (String × List (String × String))} → {bs : List Term} → {binds : List (String × String)} → {b : Term} →
    armT t hdr bs = some (binds, b) → FreeInB A hdr bs → FreeIn (fun x => x ∈ binds.map (·.2) ∨ A x) b
  | h :: hs, b :: bs, binds, c, ha, hf => by
    simp only [armT] at ha
    split at ha
    · cases ha; exact hf.1
    · exact armT_free ha hf.2
  | [], _, _, _, ha, _ => by simp [armT] at ha
  | _ :: _, [], _, _, ha, _ => by simp [armT] at ha

/-- A constructor value has declared fields, in canonical order. -/
theorem ctor_shape {p : Prog} {t ns vs e k} (h : Ev p.sem e (.ctor t ns vs) k) :
    (∃ d ∈ p.allDatas, ∃ c ∈ d.ctors, c.tag = t ∧ ns = sortNames (c.fields.map (·.1))) ∧ ns.length = vs.length := by
  cases h.val with
  | ctor hs hl _ => exact ⟨hs, hl⟩

theorem shapeKnown_spec {p : Prog} {t ns fs} (h : shapeKnown p t fs = true)
    (hs : ∃ d ∈ p.allDatas, ∃ c ∈ d.ctors, c.tag = t ∧ ns = sortNames (c.fields.map (·.1))) (hp : p.Tidy) :
    ns = sortNames fs ∧ ns.Nodup := by
  obtain ⟨d, hd, c, hc, ht, rfl⟩ := hs
  simp only [shapeKnown, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 c (by simp only [List.mem_filter, List.mem_flatMap, beq_iff_eq]; exact ⟨⟨d, hd, hc⟩, ht⟩)
  exact ⟨by simpa using this, nodup_sortNames (hp.fields d hd c hc)⟩

theorem nodup_of_sortNames {fs : List String} (h : (sortNames fs).Nodup) : fs.Nodup := by
  have key : ∀ l : List String, ∀ f, ((insF (f, ()) (l.map fun n => (n, ()))).map (·.1)).Nodup → f ∉ l ∧ l.Nodup := by
    intro l
    induction l with
    | nil => intro f _; exact ⟨by simp, .nil⟩
    | cons g l ih =>
      intro f hn
      simp only [List.map_cons, insF] at hn
      split at hn
      · simp only [List.map_cons, List.nodup_cons] at hn
        simpa [Function.comp_def] using hn
      · simp only [List.map_cons, List.nodup_cons] at hn
        have := ih f hn.2
        have hg : g ≠ f ∧ g ∉ l := by
          constructor
          · rintro rfl; exact hn.1 (List.mem_map_of_mem (mem_insF.2 (.inl rfl)))
          · intro hm
            exact hn.1 (List.mem_map.2 ⟨(g, ()), mem_insF.2 (.inr (List.mem_map_of_mem hm)), rfl⟩)
        exact ⟨by simp [this.1, Ne.symm hg.1], List.nodup_cons.2 ⟨hg.2, this.2⟩⟩
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    have hb : sortF (fs.map fun n => (n, ())) = (sortNames fs).map fun n => (n, ()) := by
      have := sortF_names (fun _ => ()) fs; exact this
    have := key (sortNames fs) f (by rw [← hb]; exact h)
    exact List.nodup_cons.2 ⟨fun hm => this.1 (mem_sortNames.2 hm), ih this.2⟩

/-- What an arm may assume about the scrutinee is true in it. -/
theorem known_ok {p : Prog} (hp : p.Tidy) {t : String} {fs ys : List String} {s : Term} {A : String → Prop} {ns : List String} {ws us : List C}
    (hρ : ClE ρ) (hk : shapeKnown p t fs = true) (hs : FreeIn A s) (hA : ∀ y ∈ ys, ¬ A y) (hn : ys.Nodup) (hl : ys.length = fs.length)
    (he : Evals p.sem (tr [] ρ s) (.ctor t ns ws)) (hu : fieldsOf ns ws fs = some us) :
    RulesOK p.sem (upd ys.reverse (nth us.reverse) ρ)
      [(s, let ps := sortF (fs.zip (ys.map .var)); .ctor t (ps.map (·.1)) (ps.map (·.2)))] := by
  obtain ⟨k, he⟩ := he
  obtain ⟨hsh, hlw⟩ := ctor_shape he
  obtain ⟨hns, hnd⟩ := shapeKnown_spec hk hsh hp
  have hfs : fs.Nodup := nodup_of_sortNames (hns ▸ hnd)
  have hlu := (fieldsOf_mem hu).1
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  simp only
  rw [tr_upd hs (by simpa using hA)]
  have hl2 : (sortF (fs.zip (ys.map Term.var))).length = fs.length := by rw [length_sortF]; simp [hl]
  rw [tr_ctor_sorted (sorted_sortF _) (by simp)]
  have h2 := trL_vars (ρ := ρ) hn (ws := us) (by omega)
  rw [trL_eq_map] at h2
  have h4 : sortF (fs.zip us) = (sortF (fs.zip (ys.map Term.var))).map fun p => (p.1, tr [] (upd ys.reverse (nth us.reverse) ρ) p.2) := by
    conv => lhs; rw [← h2]
    rw [zip_map_right', sortF_map]
  have h1 : trL [] (upd ys.reverse (nth us.reverse) ρ) ((sortF (fs.zip (ys.map Term.var))).map (·.2)) = ((sortF (fs.zip us)).map (·.2)) := by
    rw [trL_eq_map, h4, List.map_map, List.map_map]; rfl
  have h3 : (sortF (fs.zip (ys.map Term.var))).map (·.1) = (sortF (fs.zip us)).map (·.1) := by
    rw [h4, List.map_map]; rfl
  rw [h1, h3, fields_round hfs hns hlw hu, List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
  exact Le.to_val he (hρ.tr s)

theorem fieldsOf_total {R : C → C → Prop} {ns : List String} {as bs : List C} (h : All2 R as bs) : {fs : List String} → {us : List C} →
    fieldsOf ns as fs = some us → ∃ ws, fieldsOf ns bs fs = some ws
  | [], _, _ => ⟨[], rfl⟩
  | f :: fs, us, h1 => by
    have hf : ∀ {ns : List String} {as bs : List C} {a : C}, All2 R as bs → field f ns as = some a → ∃ b, field f ns bs = some b := by
      intro ns
      induction ns with
      | nil => intro as bs a _ h; simp [field] at h
      | cons n ns ih =>
        intro as bs a h h1
        cases as with
        | nil => simp [field] at h1
        | cons x xs =>
          cases bs with
          | nil => exact h.elim
          | cons y ys =>
            simp only [field] at h1 ⊢
            split at h1
            · next hn => exact ⟨y, by rw [ite_eq_left hn]⟩
            · next hn => rw [ite_eq_right hn]; exact ih h.2 h1
    simp only [fieldsOf] at h1
    split at h1
    · next e1 e2 =>
      obtain ⟨b, hb⟩ := hf h e1
      obtain ⟨r, hr⟩ := fieldsOf_total h e2
      exact ⟨b :: r, by simp [fieldsOf, hb, hr]⟩
    · cases h1

section
variable {rec : Rec} (hrec : Spec cf rec)
include hrec

theorem armsN_ok (hp : cf.prog.Tidy) {rs : Rules} {s : Term} {env : Env} {A : String → Prop} (hrs : RulesFree A rs) (hs : FreeIn A s) :
    {hdr : List (String × List (String × String))} → {bs : List Term} → {st st' : St} → {r : List (String × List (String × String)) × List Term} →
    armsN cf rec rs s env hdr bs st = .ok r st' → Old cf.scope A st → FreeInB (EnvF env A) hdr bs →
    FreeInB A r.1 r.2 ∧ st.fresh ≤ st'.fresh ∧
    ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeInB (EnvS cf.prog.sem env δ ρ) hdr bs →
      ∀ t ns vs ws, Evals cf.prog.sem (tr [] ρ s) (.ctor t ns ws) → All2 (VLe cf.prog.sem) vs ws → ClL 0 vs → ClL 0 ws →
      ∀ fs b us, arm t (hdr.map fun h => (h.1, h.2.map (·.1))) (trB [] δ hdr bs) = some (fs, b) → fieldsOf ns vs fs = some us →
      ∃ b' us', arm t (r.1.map fun h => (h.1, h.2.map (·.1))) (trB [] ρ r.1 r.2) = some (fs, b') ∧ fieldsOf ns ws fs = some us' ∧
        Le cf.prog.sem (opn us.reverse b) (opn us'.reverse b')
  | [], bs, st, st', r, h, _, _ => by
    simp only [armsN] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha => by simp [arm] at ha⟩
  | hd :: hs, [], st, st', r, h, _, _ => by
    simp only [armsN] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha => by simp [trB, arm] at ha⟩
  | hd :: hds, c :: cs, st, st', r, h, ho, hf => by
    simp only [armsN] at h
    obtain ⟨ys, st1, h1, h⟩ := bind_ok h
    obtain ⟨c', st2, h2, h⟩ := bind_ok h
    obtain ⟨r', st3, h3, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨f1, f2, f3, f4, f5⟩ := freshAll_spec h1 ho
    simp only [List.length_map] at f1
    have hA : ∀ x, A x → (x ∈ ys ∨ A x) := fun _ => .inr
    have hfv : FreeInL (fun x => x ∈ ys ∨ A x) (ys.map .var) := freeInL_iff.2 fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact .inl hy
    have hbody : FreeIn (EnvF (bindEnv (hd.2.map (·.2)) (ys.map .var) env) fun x => x ∈ ys ∨ A x) c :=
      hf.1.mono (fun x hx => envF_bind (by simp [f1]) hfv (hx.imp id (EnvF.mono hA))) _
    have hkf : RulesFree (fun x => x ∈ ys ∨ A x) ((if (!isVal s && shapeKnown cf.prog hd.1 (hd.2.map (·.1))) = true then
        [(s, .ctor hd.1 ((sortF ((hd.2.map (·.1)).zip (ys.map Term.var))).map (·.1)) ((sortF ((hd.2.map (·.1)).zip (ys.map Term.var))).map (·.2)))]
        else []) ++ rs) := by
      refine RulesFree.append ?_ (hrs.mono hA)
      split
      · intro r hr
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨hs.mono hA _, freeInL_iff.2 ?_⟩
        intro e he
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        exact freeInL_iff.1 hfv _ (List.of_mem_zip (mem_sortF.1 hq)).2
      · intro r hr; cases hr
    obtain ⟨a1, a2, a3⟩ := hrec h2 hkf f5 hbody
    obtain ⟨b1, b2, b3⟩ := armsN_ok hp hrs hs h3 (ho.mono (by omega)) hf.2
    have hnm : ((hd.2.map (·.1)).zip ys).map (·.2) = ys := List.map_snd_zip (by simp [f1])
    have hnm1 : ((hd.2.map (·.1)).zip ys).map (·.1) = hd.2.map (·.1) := List.map_fst_zip (by simp [f1])
    refine ⟨⟨by simpa only [hnm] using a1, b1⟩, by omega, ?_⟩
    intro ρ δ hρ hδ hr hes t ns vs ws hev hvw hcv hcw fs b us ha hu
    simp only [List.map_cons, trB, arm] at ha ⊢
    split at ha
    · next ht =>
      cases ha
      rw [ite_eq_left ht]
      obtain ⟨us', hu'⟩ := fieldsOf_total hvw hu
      have hluu := (fieldsOf_mem hu).1
      have hlu' := (fieldsOf_mem hu').1
      have huw : All2 (Le cf.prog.sem) us us' := (fieldsOf_all2 hvw hu hu').imp fun _ _ => VLe.le
      refine ⟨_, us', by rw [hnm, hnm1], hu', ?_⟩
      simp only [List.append_nil]
      rw [opn_tr hδ, opn_tr hρ]
      have cu : ClL 0 us.reverse := (clL_iff _ _).2 fun u h => (clL_iff _ _).1 hcv _ ((fieldsOf_mem hu).2 u (by simpa using h))
      have cu' : ClL 0 us'.reverse := (clL_iff _ _).2 fun u h => (clL_iff _ _).1 hcw _ ((fieldsOf_mem hu').2 u (by simpa using h))
      refine a3 _ _ (hρ.upd cu') (hδ.upd cu) ?_ ?_
      · refine RulesOK.append ?_ (hr.upd hrs (by simpa using f3))
        split
        · next hk =>
          simp only [Bool.and_eq_true] at hk
          subst ht
          exact known_ok hp hρ hk.2 hs f3 f2 (by simp [f1]) hev hu'
        · intro r hr; cases hr
      · refine (freeIn_and c hf.1 hes.1).mono (fun x hx => ?_) _
        refine envS_fresh (A := A) (by simp [f1]) f2 f3 (by simp at hlu' ⊢; omega) huw ?_
        rcases hx with ⟨h | h, h' | h'⟩
        · exact .inl h
        · exact .inl h
        · exact .inl h'
        · exact .inr ⟨h, h'⟩
    · next ht =>
      rw [ite_eq_right ht]
      exact b3 ρ δ hρ hδ hr hes.2 t ns vs ws hev hvw hcv hcw fs b us ha hu

theorem mtchN_ok (hp : cf.prog.Tidy) {rs : Rules} {s : Term} {env : Env} {unf : Bool} {A : String → Prop} (hrs : RulesFree A rs) (hs : FreeIn A s)
    {hdr : List (String × List (String × String))} {bs : List Term} {st st' : St} {t' : Term}
    (h : mtchN cf rec rs s hdr bs env unf st = .ok t' st') (ho : Old cf.scope A st) (hf : FreeInB (EnvF env A) hdr bs) :
    FreeIn A t' ∧ st.fresh ≤ st'.fresh ∧
    ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeInB (EnvS cf.prog.sem env δ ρ) hdr bs → ∀ s₀, Cl 0 s₀ → Le cf.prog.sem s₀ (tr [] ρ s) →
      Le cf.prog.sem (.mtch s₀ (hdr.map fun h => (h.1, h.2.map (·.1))) (trB [] δ hdr bs)) (tr [] ρ t') := by
  unfold mtchN at h
  split at h
  · cases h
  · obtain ⟨r, st1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨a1, a2, a3⟩ := armsN_ok hrec hp hrs hs h1 ho hf
    refine ⟨rule_free hrs ⟨hs, a1⟩, a2, fun ρ δ hρ hδ hr hes s₀ hc hle => ?_⟩
    refine Le.trans (Le.of_ev fun v k hv => ?_) (rule_le hρ hr _)
    cases hv with
    | mtch e1 e2 e3 e4 =>
      obtain ⟨w, j, e1', hw⟩ := hle.ev e1
      obtain ⟨ws, rfl, hvw⟩ := hw.ctor_inv
      obtain ⟨b', us', g1, g2, g3⟩ := a3 ρ δ hρ hδ hr hes _ _ _ _ ⟨_, e1'⟩ hvw.all2 (e1.cl hc) (e1'.cl (hρ.tr s)) _ _ _ e2 e3
      obtain ⟨w, j', e4', hw⟩ := g3.ev e4
      exact ⟨w, _, .mtch e1' g1 g2 e4', hw⟩
end

/-! ### Counters -/

theorem mono_pure {α} (a : α) : Mono (pure a : M α) := fun _ => Nat.le_refl _
theorem mono_bind {α β} {x : M α} {f : α → M β} (hx : Mono x) (hf : ∀ a, Mono (f a)) : Mono (x >>= f) := by
  intro st
  have h1 := hx st
  simp only [bind]
  cases h : x st with
  | oof => trivial
  | stuck st1 => rw [h] at h1; exact h1
  | ok a st1 =>
    rw [h] at h1
    have h2 := hf a st1
    simp only at h1 ⊢
    cases h' : f a st1 with
    | oof => trivial
    | stuck st2 => rw [h'] at h2; simp only at h2 ⊢; omega
    | ok b st2 => rw [h'] at h2; simp only at h2 ⊢; omega
theorem mono_oof {α} : Mono (M.oof : M α) := fun _ => trivial
theorem mono_stuck {α} : Mono (M.stuck : M α) := fun _ => Nat.le_refl _
theorem mono_tick : Mono tick := by
  intro st; unfold tick; by_cases h : st.fuel = 0 <;> simp [h]
theorem mono_or {α} {x y : M α} (hx : Mono x) (hy : Mono y) : Mono (x.orElse' y) := by
  intro st
  have h1 := hx st
  simp only [M.orElse']
  cases h : x st with
  | oof => trivial
  | ok a st1 => rw [h] at h1; exact h1
  | stuck st1 =>
    rw [h] at h1
    have h2 := hy st1
    simp only at h1 ⊢
    cases h' : y st1 with
    | oof => trivial
    | stuck st2 => rw [h'] at h2; simp only at h2 ⊢; omega
    | ok b st2 => rw [h'] at h2; simp only at h2 ⊢; omega
theorem mono_fresh {scope} : (xs : List String) → Mono (freshAll scope xs)
  | [] => mono_pure _
  | x :: xs => by
    refine mono_bind ?_ fun _ => mono_bind (mono_fresh xs) fun _ => mono_pure _
    intro st
    unfold freshName
    cases h : freshNum scope (base x) (scope.length + 1) st.fresh with
    | none => trivial
    | some n => simp only; exact Nat.le_of_lt (freshNum_spec h).1
theorem mono_mapT {f : Term → M Term} (hf : ∀ t, Mono (f t)) : (ts : List Term) → Mono (mapT f ts)
  | [] => mono_pure _
  | t :: ts => mono_bind (hf t) fun _ => mono_bind (mono_mapT hf ts) fun _ => mono_pure _

section
variable {rec : Rec} (hm : ∀ rs t env unf, Mono (rec rs t env unf))
include hm

theorem mono_arms {rs s env} : (hdr : List (String × List (String × String))) → (bs : List Term) → Mono (armsN cf rec rs s env hdr bs)
  | [], _ => by unfold armsN; exact mono_pure _
  | _ :: _, [] => by unfold armsN; exact mono_pure _
  | h :: hs, b :: bs => by
    unfold armsN
    exact mono_bind (mono_fresh _) fun _ => mono_bind (hm _ _ _ _) fun _ => mono_bind (mono_arms hs bs) fun _ => mono_pure _

theorem mono_mtch {rs s hdr bs env unf} : Mono (mtchN cf rec rs s hdr bs env unf) := by
  unfold mtchN
  split
  · exact mono_stuck
  · exact mono_bind (mono_arms hm _ _) fun _ => mono_pure _

theorem mono_apply {rs f as unf} : Mono (applyT cf rec rs f as unf) := by
  unfold applyT
  split
  · split
    · exact hm _ _ _ _
    · exact mono_pure _
  · split
    · split
      · exact mono_or (hm _ _ _ _) (mono_pure _)
      · exact mono_pure _
    · exact mono_pure _
  · exact mono_pure _

theorem mono_step {rs t env unf} : Mono (step cf rec rs t env unf) := by
  unfold step
  refine mono_bind mono_tick fun _ => ?_
  split
  · exact mono_pure _
  · split
    · exact hm _ _ _ _
    · exact mono_pure _
  · exact mono_pure _
  · exact mono_pure _
  · exact mono_pure _
  · exact mono_pure _
  · exact mono_bind (mono_mapT (fun _ => hm _ _ _ _) _) fun _ => mono_pure _
  · exact mono_bind (mono_fresh _) fun _ => mono_bind (hm _ _ _ _) fun _ => mono_pure _
  · exact mono_bind (hm _ _ _ _) fun _ => hm _ _ _ _
  · refine mono_bind (hm _ _ _ _) fun c => ?_
    split
    · exact hm _ _ _ _
    · exact hm _ _ _ _
    · split
      · exact mono_stuck
      · exact mono_bind (hm _ _ _ _) fun _ => mono_bind (hm _ _ _ _) fun _ => mono_pure _
  · refine mono_bind (hm _ _ _ _) fun s => ?_
    split
    · split
      · split
        · split
          · exact hm _ _ _ _
          · exact mono_oof
        · exact mono_oof
      · exact mono_mtch hm
    · exact mono_mtch hm
  · exact mono_bind (hm _ _ _ _) fun _ => mono_bind (mono_mapT (fun _ => hm _ _ _ _) _) fun _ => mono_apply hm
  · exact mono_bind (mono_mapT (fun _ => hm _ _ _ _) _) fun _ => mono_pure _
end

theorem mono_norm : ∀ g rs t env unf, Mono (norm cf g rs t env unf)
  | 0, _, _, _, _ => mono_oof
  | g + 1, _, _, _, _ => mono_step (mono_norm g)

/-! ### The main theorem -/

/-- Reasoning by the value of a condition. -/
theorem iteLe {P : Sem} {c c' a b r : C} (hc : Le P c c') (ht : Evals P c' (.bool true) → Le P a r) (hf : Evals P c' (.bool false) → Le P b r) :
    Le P (.ite c a b) r := Le.of_ev fun v k hv => by
  cases hv with
  | iteT h1 h2 => exact (ht (hc.bool ⟨_, h1⟩)).ev h2
  | iteF h1 h2 => exact (hf (hc.bool ⟨_, h1⟩)).ev h2

theorem ite_take {P : Sem} {c a b : C} (ha : Cl 0 (.ite c a b)) :
    (Evals P c (.bool true) → Le P a (.ite c a b)) ∧ (Evals P c (.bool false) → Le P b (.ite c a b)) :=
  ⟨fun ⟨_, h⟩ => Le.of_ev fun v _ hv => ⟨v, _, .iteT h hv, hv.refl ha.2.1⟩, fun ⟨_, h⟩ => Le.of_ev fun v _ hv => ⟨v, _, .iteF h hv, hv.refl ha.2.2⟩⟩

section
variable {P : Sem} {rs : Rules} {c a b : Term}
theorem iteN_free {A} (hr : RulesFree A rs) (hc : FreeIn A c) (ha : FreeIn A a) (hb : FreeIn A b) : FreeIn A (iteN rs c a b) := by
  unfold iteN
  split
  · exact ha
  · split
    · split
      · exact hc
      · exact notN_free hr hc
    · exact rule_free hr ⟨hc, ha, hb⟩

theorem iteN_true (hρ : ClE ρ) (hr : RulesOK P ρ rs) (h : Evals P (tr [] ρ c) (.bool true)) : Le P (tr [] ρ a) (tr [] ρ (iteN rs c a b)) := by
  unfold iteN
  split
  · exact Le.refl (hρ.tr _)
  · next hk =>
    split
    · next x y =>
      rw [keyEq_bool] at hk
      cases x with
      | true => exact Le.same_bool (evals_bool.2 rfl) h
      | false => exact Le.same_bool (evals_bool.2 rfl) (by simpa using notN_ok hρ hr h)
    · exact ((ite_take (P := P) (hρ.tr (.ite c a b))).1 h).trans (rule_le hρ hr (.ite c a b))

theorem iteN_false (hρ : ClE ρ) (hr : RulesOK P ρ rs) (h : Evals P (tr [] ρ c) (.bool false)) : Le P (tr [] ρ b) (tr [] ρ (iteN rs c a b)) := by
  unfold iteN
  split
  · next hk => rw [tr_of_key (keyEq_iff hk) ρ]; exact Le.refl (hρ.tr _)
  · next hk =>
    split
    · next x y =>
      rw [keyEq_bool] at hk
      cases x with
      | true =>
        have hy : y = false := by cases y <;> simp_all
        subst hy; exact Le.same_bool (evals_bool.2 rfl) h
      | false =>
        have hy : y = true := by cases y <;> simp_all
        subst hy; exact Le.same_bool (evals_bool.2 rfl) (by simpa using notN_ok hρ hr h)
    · exact ((ite_take (P := P) (hρ.tr (.ite c a b))).2 h).trans (rule_le hρ hr (.ite c a b))
end

theorem tr_ctor_resort {t : String} {ns : List String} {es : List Term} {ρ : String → C} :
    tr [] ρ (.ctor t ((sortF (ns.zip es)).map (·.1)) ((sortF (ns.zip es)).map (·.2))) = tr [] ρ (.ctor t ns es) := by
  rw [tr_ctor_sorted (sorted_sortF _) (by simp)]
  simp only [tr]
  have : sortF (ns.zip (trL [] ρ es)) = (sortF (ns.zip es)).map fun p => (p.1, tr [] ρ p.2) := by
    rw [trL_eq_map, zip_map_right', sortF_map]
  rw [this, trL_eq_map]
  simp [List.map_map, Function.comp_def]

theorem step_ok (hp : cf.prog.Tidy) {rec : Rec} (hrec : Spec cf rec) (hm : ∀ rs t env unf, Mono (rec rs t env unf)) : Spec cf (step cf rec) := by
  intro rs t env unf st t' st' A h hrs ho hf
  unfold step at h
  obtain ⟨⟨⟩, st0, h0, h⟩ := bind_ok h
  have hst : st0.fresh = st.fresh := by
    unfold tick at h0; split at h0 <;> cases h0; rfl
  have ho : Old cf.scope A st0 := ho.mono (by omega)
  rw [← hst]
  clear hst h0
  cases t with
  | var x =>
    obtain ⟨rfl, rfl⟩ := pure_ok h
    unfold FreeIn EnvF at hf
    cases hx : env.get x with
    | some e =>
      simp only [hx] at hf ⊢
      refine ⟨hf, Nat.le_refl _, fun ρ δ _ _ _ he => ?_⟩
      unfold FreeIn EnvS at he; simp only [hx] at he
      exact he
    | none =>
      simp only [hx] at hf ⊢
      refine ⟨rule_free hrs hf, Nat.le_refl _, fun ρ δ hρ _ hr he => ?_⟩
      unfold FreeIn EnvS at he; simp only [hx] at he
      exact Le.trans he (rule_le hρ hr (.var x))
  | ref f =>
    have same : t' = .ref f ∧ st0 = st' → FreeIn A t' ∧ st0.fresh ≤ st'.fresh ∧ ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs →
        FreeIn (EnvS cf.prog.sem env δ ρ) (.ref f) → Le cf.prog.sem (tr [] δ (.ref f)) (tr [] ρ t') := by
      rintro ⟨rfl, rfl⟩
      exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ => Le.refl (by trivial)⟩
    simp only at h
    cases hd : cf.prog.defOf f with
    | none => simp only [hd] at h; obtain ⟨h1, h2⟩ := pure_ok h; exact same ⟨h1.symm, h2⟩
    | some d =>
      obtain ⟨nm, tps, params, res, b⟩ := d
      cases params with
      | some ps => simp only [hd] at h; obtain ⟨h1, h2⟩ := pure_ok h; exact same ⟨h1.symm, h2⟩
      | none =>
        simp only [hd] at h
        have hb := hp.body hd
        simp only [Option.getD_none, List.map_nil] at hb
        obtain ⟨a1, a2, a3⟩ := hrec h hrs ho (hb.mono (fun _ h => by cases h) _)
        refine ⟨a1, a2, fun ρ δ hρ _ hr _ => Le.of_ev fun v k hv => ?_⟩
        have hc : cf.prog.sem.const f = some (tr [] C.fv b) := by simp only [Prog.sem, hd]
        have hn : cf.prog.sem.func f = none := by simp only [Prog.sem, hd]
        simp only [tr] at hv
        cases hv with
        | func h1 => rw [hn] at h1; cases h1
        | const _ h1 h2 =>
          rw [hc] at h1; cases h1
          exact (a3 ρ C.fv hρ cl_fv hr (hb.mono (fun _ h => by cases h) _)).ev h2
  | int i => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ => Le.refl trivial⟩
  | bool i => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ => Le.refl trivial⟩
  | str i => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ => Le.refl trivial⟩
  | num i => obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨trivial, Nat.le_refl _, fun _ _ _ _ _ _ => Le.refl trivial⟩
  | ctor t ns as =>
    simp only at h
    obtain ⟨as', st1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨a1, a2, a3, a4⟩ := mapT_ok (rec := rec) (unf := unf) hrec h1 hrs ho hf
    refine ⟨freeInL_iff.2 fun e he => ?_, a2, fun ρ δ hρ hδ hr he => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      exact freeInL_iff.1 a1 _ (List.of_mem_zip (mem_sortF.1 hq)).2
    · rw [tr_ctor_resort]
      simp only [tr]
      obtain ⟨h1, h2⟩ := (a4 ρ δ hρ hδ hr he).sort ns
      rw [h1]
      exact Le.ctor h2.leL
  | lam ps b =>
    simp only at h
    obtain ⟨ys, st1, h1, h⟩ := bind_ok h
    obtain ⟨b', st2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨f1, f2, f3, f4, f5⟩ := freshAll_spec h1 ho
    simp only [List.length_map] at f1
    have hA : ∀ x, A x → (x ∈ ys ∨ A x) := fun _ => .inr
    have hfv : FreeInL (fun x => x ∈ ys ∨ A x) (ys.map .var) := freeInL_iff.2 fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact .inl hy
    obtain ⟨a1, a2, a3⟩ := hrec h2 (hrs.mono hA) f5 (FreeIn.mono (fun x hx => envF_bind (by simp [f1]) hfv (hx.imp id (EnvF.mono hA))) _ hf)
    have hn1 : (ys.zip (ps.map (·.2))).map (·.1) = ys := List.map_fst_zip (by simp [f1])
    have hn2 : (ys.zip (ps.map (·.2))).map (·.2) = ps.map (·.2) := List.map_snd_zip (by simp [f1])
    refine ⟨?_, by omega, fun ρ δ hρ hδ hr he => ?_⟩
    · simp only [FreeIn, hn1]; exact a1
    · simp only [tr, hn1, hn2, List.append_nil]
      refine Le.lam rfl ?_ ?_ ?_
      · have := tr_cl hδ b (ps.map (·.1)).reverse; simpa using this
      · have := tr_cl hρ b' ys.reverse; simpa [f1] using this
      · intro vs hv hc hl
        simp only [List.length_map] at hl
        rw [opn_tr hδ, opn_tr hρ]
        have hcr : ClL 0 vs.reverse := (clL_iff _ _).2 fun v h => (clL_iff _ _).1 hc v (by simpa using h)
        refine a3 _ _ (hρ.upd hcr) (hδ.upd hcr) (hr.upd hrs (by simpa using f3)) ((freeIn_and b hf he).mono (fun x hx => ?_) _)
        refine envS_fresh (A := A) (by simp [f1]) f2 f3 (by simp [hl]) ((hv.refl hc).all2.imp fun _ _ => VLe.le) ?_
        rcases hx with ⟨h | h, h' | h'⟩
        · exact .inl h
        · exact .inl h
        · exact .inl h'
        · exact .inr ⟨h, h'⟩
  | lett x ty v b =>
    simp only at h
    obtain ⟨v', st1, h1, h⟩ := bind_ok h
    obtain ⟨a1, a2, a3⟩ := hrec h1 hrs ho hf.1
    have hb1 : FreeIn (EnvF ((x, v') :: env) A) b := hf.2.mono (fun y hy => by
      have := envF_bind (env := env) (A := A) (xs := [x]) (es := [v']) rfl ⟨a1, trivial⟩ (x := y) (by simpa using hy)
      exact this) _
    obtain ⟨b1, b2, b3⟩ := hrec h hrs (ho.mono a2) hb1
    refine ⟨b1, by omega, fun ρ δ hρ hδ hr he => Le.of_ev fun w k hw => ?_⟩
    simp only [tr] at hw
    cases hw with
    | lett e1 e2 =>
      obtain ⟨u', j, e1', hu⟩ := (a3 ρ δ hρ hδ hr he.1).ev e1
      rw [opn_tr hδ] at e2
      have hcu := e1.cl (hδ.tr v)
      refine Le.ev (b3 ρ _ hρ (hδ.upd (vs := [_]) ⟨hcu, trivial⟩) hr (he.2.mono (fun y hy => ?_) _)) e2
      have := envS_bind (env := env) (P := cf.prog.sem) (xs := [x]) (es := [v']) (vs := [_]) (δ := δ) (ρ := ρ) rfl
        ⟨hu.le.trans (Le.from_val e1' (hρ.tr v')), trivial⟩ (x := y) (by simpa using hy)
      exact this
  | ite c a b =>
    simp only at h
    obtain ⟨c', st1, h1, h⟩ := bind_ok h
    obtain ⟨a1, a2, a3⟩ := hrec h1 hrs ho hf.1
    have ho1 := ho.mono a2
    split at h
    · obtain ⟨b1, b2, b3⟩ := hrec h hrs ho1 hf.2.1
      refine ⟨b1, by omega, fun ρ δ hρ hδ hr he => ?_⟩
      refine iteLe (a3 ρ δ hρ hδ hr he.1) (fun _ => b3 ρ δ hρ hδ hr he.2.1) fun hx => ?_
      simp only [tr, evals_bool] at hx; cases hx
    · obtain ⟨b1, b2, b3⟩ := hrec h hrs ho1 hf.2.2
      refine ⟨b1, by omega, fun ρ δ hρ hδ hr he => ?_⟩
      refine iteLe (a3 ρ δ hρ hδ hr he.1) (fun hx => ?_) fun _ => b3 ρ δ hρ hδ hr he.2.2
      simp only [tr, evals_bool] at hx; cases hx
    · split at h
      · cases h
      · obtain ⟨u, st2, h2, h⟩ := bind_ok h
        obtain ⟨w, st3, h3, h⟩ := bind_ok h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        obtain ⟨b1, b2, b3⟩ := hrec h2 ((rulesFromFact_free a1).append hrs) ho1 hf.2.1
        obtain ⟨d1, d2, d3⟩ := hrec h3 ((rulesFromFalse_free a1).append hrs) (ho1.mono b2) hf.2.2
        have key : ∀ r, (∀ ρ, ClE ρ → RulesOK cf.prog.sem ρ rs → (Tru cf.prog.sem ρ c' → Le cf.prog.sem (tr [] ρ u) (tr [] ρ r)) ∧
            (Evals cf.prog.sem (tr [] ρ c') (.bool false) → Le cf.prog.sem (tr [] ρ w) (tr [] ρ r))) →
            ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeIn (EnvS cf.prog.sem env δ ρ) (.ite c a b) →
            Le cf.prog.sem (tr [] δ (.ite c a b)) (tr [] ρ r) := by
          intro r hr' ρ δ hρ hδ hr he
          refine iteLe (a3 ρ δ hρ hδ hr he.1) (fun hx => ?_) (fun hx => ?_)
          · exact (b3 ρ δ hρ hδ ((rulesFromFact_ok hρ hx).append hr) he.2.1).trans ((hr' ρ hρ hr).1 hx)
          · exact (d3 ρ δ hρ hδ ((rulesFromFalse_ok hρ hx).append hr) he.2.2).trans ((hr' ρ hρ hr).2 hx)
        refine ⟨iteN_free hrs a1 b1 d1, by omega, key _ fun ρ hρ hr => ⟨fun h => iteN_true hρ hr h, fun h => iteN_false hρ hr h⟩⟩
  | mtch s hdr bs =>
    simp only at h
    obtain ⟨s', st1, h1, h⟩ := bind_ok h
    obtain ⟨a1, a2, a3⟩ := hrec h1 hrs ho hf.1
    have ho1 := ho.mono a2
    have general : mtchN cf rec rs s' hdr bs env unf st1 = .ok t' st' → FreeIn A t' ∧ st0.fresh ≤ st'.fresh ∧
        ∀ ρ δ, ClE ρ → ClE δ → RulesOK cf.prog.sem ρ rs → FreeIn (EnvS cf.prog.sem env δ ρ) (.mtch s hdr bs) →
        Le cf.prog.sem (tr [] δ (.mtch s hdr bs)) (tr [] ρ t') := by
      intro h
      obtain ⟨b1, b2, b3⟩ := mtchN_ok hrec hp hrs a1 h ho1 hf.2
      exact ⟨b1, by omega, fun ρ δ hρ hδ hr he => b3 ρ δ hρ hδ hr he.2 _ (hδ.tr s) (a3 ρ δ hρ hδ hr he.1)⟩
    split at h
    · next t ns as =>
      cases hb : armT t hdr bs with
      | none => simp only [hb] at h; exact general h
      | some q =>
        obtain ⟨binds, b⟩ := q
        simp only [hb] at h
        split at h
        · next hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hg
          cases hes : fieldsT ns as (binds.map (·.1)) with
          | none => simp only [hes] at h; cases h
          | some es =>
            simp only [hes] at h
            have hel := (fieldsT_tr (ρ := C.fv) hes).2
            have hesf : FreeInL A es := freeInL_iff.2 fun e he => freeInL_iff.1 a1 e (fieldsT_mem hes e he)
            have hlb : (binds.map (·.2)).length = es.length := by rw [hel]; simp
            have hbf := armT_free hb hf.2
            obtain ⟨b1, b2, b3⟩ := hrec h hrs ho1 (hbf.mono (fun x hx => envF_bind hlb hesf hx) _)
            refine ⟨b1, by omega, fun ρ δ hρ hδ hr he => Le.of_ev fun v k hv => ?_⟩
            simp only [tr] at hv
            cases hv with
            | mtch e1 e2 e3 e4 =>
              obtain ⟨w, j, e1', hw⟩ := (a3 ρ δ hρ hδ hr he.1).ev e1
              obtain ⟨ws, rfl, hvw⟩ := hw.ctor_inv
              rw [tr_ctor_sorted hg.1 hg.2] at e1'
              obtain ⟨ws', e, hws⟩ := evals_ctor ⟨_, e1'⟩
              cases e
              have hbt := arm_tr (δ := δ) hb
              rw [hbt] at e2; cases e2
              have hcs : ClL 0 (trL [] ρ as) := trL_cl hρ as []
              have hve : All2 (Le cf.prog.sem) _ (trL [] ρ as) :=
                All2.trans (R := VLe cf.prog.sem) (S := Le cf.prog.sem) (T := Le cf.prog.sem) (fun _ _ _ h1 h2 => Le.trans (VLe.le h1) h2) hvw.all2 (hws.from hcs)
              have hue := fieldsOf_all2 hve e3 (fieldsT_tr (ρ := ρ) hes).1
              have hcv : ClL 0 _ := e1.cl (hδ.tr s)
              have hcu := (clL_iff 0 _).2 fun u (h : u ∈ List.reverse _) => (clL_iff _ _).1 hcv _ ((fieldsOf_mem e3).2 u (by simpa using h))
              rw [opn_tr hδ] at e4
              exact Le.ev (b3 ρ _ hρ (hδ.upd hcu) hr ((armT_free hb he.2).mono (fun x hx => envS_bind hlb hue hx) _)) e4
        · cases h
    · exact general h
  | app f as =>
    simp only at h
    obtain ⟨f', st1, h1, h⟩ := bind_ok h
    obtain ⟨as', st2, h2, h⟩ := bind_ok h
    obtain ⟨a1, a2, a3⟩ := hrec h1 hrs ho hf.1
    obtain ⟨b1, b2, _, b4⟩ := mapT_ok (rec := rec) (unf := unf) hrec h2 hrs (ho.mono a2) hf.2
    obtain ⟨c1, c2, c3⟩ := applyT_ok hrec hp hm h hrs (ho.mono (by omega)) a1 b1
    exact ⟨c1, by omega, fun ρ δ hρ hδ hr he => (Le.app (a3 ρ δ hρ hδ hr he.1) (b4 ρ δ hρ hδ hr he.2).leL).trans (c3 ρ hρ hr)⟩
  | prim o as =>
    simp only at h
    obtain ⟨as', st1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨a1, a2, _, a4⟩ := mapT_ok (rec := rec) (unf := unf) hrec h1 hrs ho hf
    exact ⟨primN_free hrs a1, a2, fun ρ δ hρ hδ hr he => (Le.prim (a4 ρ δ hρ hδ hr he).leL).trans (primN_le hρ hr o as')⟩

/-- **Correctness of the normalizer.** -/
theorem norm_ok (hp : cf.prog.Tidy) : ∀ g, Spec cf (norm cf g)
  | 0 => fun h => by cases h
  | g + 1 => step_ok hp (norm_ok hp g) (mono_norm g)

end TsProof
