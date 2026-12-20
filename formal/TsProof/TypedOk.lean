import TsProof.Typed
import TsProof.Replace
namespace TsProof
variable {p : Prog}

/-- Signatures use only their own type parameters, and dataType names are unique. Checked by `checkProg`. -/
structure Prog.Sigs (p : Prog) : Prop where
  params : ∀ {f d}, p.defOf f = some d → ∀ q ∈ d.params.getD [], wfTy p d.tparams q.2 = true
  result : ∀ {f d}, p.defOf f = some d → wfTy p d.tparams d.result = true
  names : (p.allDatas.map (·.name)).Nodup
  consts : ∀ {f d}, p.defOf f = some d → d.params = none → d.tparams = []

/-- What is known about the variables of a term. -/
structure Cx (p : Prog) (N : Nat) (env : TEnv) (θ : String → Option Ty) (δ : String → C) (same small : String → Prop) : Prop where
  prog : env.prog = p
  cl : ClE δ
  ty : TyE p env.vars θ δ
  nofn : env.compares = true → NoFn θ
  same : ∀ x, same x → Ev p.sem (δ x) (δ x) 0 ∧ csize (δ x) ≤ N
  small : ∀ x, small x → Ev p.sem (δ x) (δ x) 0 ∧ csize (δ x) < N

/-- A term evaluates to a member of `T`. -/
def Good' (p : Prog) (δ : String → C) (t : Term) (T : Ty) : Prop := ∃ v, Evals p.sem (tr [] δ t) v ∧ Mem p T v

structure COK (p : Prog) (me : String) (i N : Nat) (c : Chk) : Prop where
  synth : ∀ {env t T}, c.synth env t = some T → ∀ {θ δ same small}, Cx p N env θ δ same small → RecOK (DefOK p) me i same small t → Good' p δ t (substTy θ T)
  check : ∀ {env t T}, c.check env t T = true → ∀ {θ δ same small}, Cx p N env θ δ same small → RecOK (DefOK p) me i same small t → Good' p δ t (substTy θ T)

variable {N i : Nat} {self : String} {env : TEnv} {θ : String → Option Ty} {δ : String → C} {same small : String → Prop}

/-- Entering a binder with members of the bound types. -/
theorem Cx.bind (h : Cx p N env θ δ same small) {ps : TVars} {us : List C} (hu : MemL p (ps.map fun q => substTy θ q.2) us) {same' small' : String → Prop}
    (h1 : ∀ x, same' x → Ev p.sem (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) 0 ∧ csize (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) ≤ N)
    (h2 : ∀ x, small' x → Ev p.sem (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) 0 ∧ csize (upd (ps.map (·.1)).reverse (nth us.reverse) δ x) < N) :
    Cx p N { env with vars := ps.reverse ++ env.vars } θ (upd (ps.map (·.1)).reverse (nth us.reverse) δ) same' small' :=
  ⟨h.prog, h.cl.upd (revCl (MemL.val hu).2), h.ty.bind hu, h.nofn, h1, h2⟩

theorem Cx.lam (h : Cx p N env θ δ same small) {ps : TVars} {us : List C} (hu : MemL p (ps.map fun q => substTy θ q.2) us) :
    Cx p N { env with vars := ps.reverse ++ env.vars } θ (upd (ps.map (·.1)).reverse (nth us.reverse) δ)
      (fun x => x ∉ ps.map (·.1) ∧ same x) (fun x => x ∉ ps.map (·.1) ∧ small x) :=
  h.bind hu (fun x hx => by rw [upd_out (by simpa using hx.1)]; exact h.same x hx.2) (fun x hx => by rw [upd_out (by simpa using hx.1)]; exact h.small x hx.2)

theorem evals_val {P : Sem} {v w : C} (h : Ev P v v 0) (h' : Evals P v w) : w = v := by obtain ⟨_, h'⟩ := h'; exact (h.det h').1.symm

theorem memL_len {ts vs} (h : MemL p ts vs) : ts.length = vs.length := All2.length h

theorem memL_ev : {ts : List Ty} → {us : List C} → MemL p ts us → ∀ u ∈ us, Ev p.sem u u 0
  | _ :: _, u :: us, h, w, hw => by
    cases hw with
    | head => exact h.1.val.1
    | tail _ hw => exact memL_ev h.2 w hw
  | [], [], _, _, hw => by cases hw
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem opn_rev {ps : TVars} {us : List C} (hδ : ClE δ) (b : Term) : opn us.reverse (tr ((ps.map (·.1)).reverse ++ []) δ b) = tr [] (upd (ps.map (·.1)).reverse (nth us.reverse) δ) b := by
  rw [List.append_nil, opn_tr hδ]

/-- A function literal whose body is good is a member of its type. -/
theorem lam_mem (hp : p.Datas) (hδ : ClE δ) {ps : TVars} {b : Term} {es : List Ty} {r : Ty} (hl : es.length = ps.length)
    (h : ∀ us, MemL p es us → Good' p (upd (ps.map (·.1)).reverse (nth us.reverse) δ) b r) : Good' p δ (.lam ps b) (.fn es r) := by
  refine ⟨_, ⟨_, .lam _ _⟩, (mem_fn hp).2 ⟨⟨hδ.tr (.lam ps b), .inl ⟨_, _, rfl⟩⟩, fun us hu => ?_⟩⟩
  obtain ⟨w, h1, h2⟩ := h us hu
  have := memL_len hu
  refine ⟨_, w, ?_, h1, h2⟩
  simp only [callee]
  rw [ite_eq_left (by simp; omega), opn_rev hδ]

section
variable (hp : p.Datas) (hs : p.Sigs) (hself : SelfOK p self i N) {c : Chk} (hc : COK p self i N c)
include hp hs hself hc
set_option linter.unusedSectionVars false

theorem checkAll_ok {pts : List Ty} {args : List Term} (h : checkAll c env pts args = true) (hx : Cx p N env θ δ same small) (hr : RecOKL (DefOK p) self i same small args) :
    ∃ vs, EvalsL p.sem (trL [] δ args) vs ∧ MemL p (pts.map (substTy θ)) vs := by
  induction pts generalizing args with
  | nil => cases args with
    | nil => exact ⟨[], evalsL_nil.2 rfl, trivial⟩
    | cons => simp [checkAll] at h
  | cons t ts ih => cases args with
    | nil => simp [checkAll] at h
    | cons a as =>
      simp only [checkAll, Bool.and_eq_true] at h
      obtain ⟨v, h1, h2⟩ := hc.check h.1 hx hr.1
      obtain ⟨vs, h3, h4⟩ := ih h.2 hr.2
      exact ⟨v :: vs, evalsL_cons.2 ⟨_, _, rfl, h1, h3⟩, h2, h4⟩

/-- **Applying to parameters.** The arguments are members of the parameter types, for some choice of types for the type parameters. -/
theorem applyParams_ok {tps : List String} {pts : List Ty} {result T : Ty} {args : List Term} {callee : Option String}
    (h : applyParams c env tps pts result args callee = some T) (hx : Cx p N env θ δ same small) (hr : RecOKL (DefOK p) self i same small args)
    (hw : callee ≠ none ∨ tps ≠ [] → (∀ t ∈ pts, wfTy p tps t = true) ∧ wfTy p tps result = true) :
    ∃ θ' vs, EvalsL p.sem (trL [] δ args) vs ∧ MemL p (pts.map (substTy θ')) vs ∧ substTy θ T = substTy θ' result ∧
      (∀ f, callee = some f → compares p f = true → NoFn θ') ∧
      (tps ≠ [] → ∃ g : String → Ty, (∀ n ∈ tps, θ' n = some (g n)) ∧ ∀ ts : List String, (∀ n ∈ ts, n ∈ tps) → (ts.map Ty.tvar).map (substTy θ') = ts.map g) := by
  unfold applyParams at h
  split at h
  · next he =>
    have he : tps = [] := by simpa using he
    subst he
    split at h
    · next hca =>
      cases h
      obtain ⟨vs, h1, h2⟩ := checkAll_ok hp hs hself hc hca hx hr
      cases callee with
      | none => exact ⟨θ, vs, h1, h2, rfl, by simp, by simp⟩
      | some f =>
        obtain ⟨w1, w2⟩ := hw (.inl (by simp))
        refine ⟨fun _ => none, vs, h1, ?_, subst_congr (p := p) (tv := []) (by simp) _ w2, fun _ _ _ n t h => by simp at h, by simp⟩
        have : pts.map (substTy θ) = pts.map (substTy fun _ => none) := List.map_congr_left fun t ht => subst_congr (p := p) (tv := []) (by simp) _ (w1 t ht)
        rwa [← this]
    · cases h
  · next he =>
    have he : tps ≠ [] := by simpa using he
    obtain ⟨w1, w2⟩ := hw (.inr he)
    cases hf : argTys c env tps pts args with
    | none => simp [hf] at h
    | some found =>
      simp only [hf] at h
      split at h
      · next hcond =>
        simp only [Option.some.injEq] at h
        subst h
        generalize guess tps pts found [] = b at hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨c1, c2⟩ := hcond
        let full : String → Option Ty := fun n => if tps.contains n then some ((tyOf b n).getD .never) else none
        change argsFit full pts found = true at c1
        have hfull : ∀ n ∈ tps, full n ≠ none := by intro n hn; simp [full, hn]
        have key : ∃ vs, EvalsL p.sem (trL [] δ args) vs ∧ MemL p (pts.map (substTy fun n => (full n).map (substTy θ))) vs := by
          clear c2
          induction pts generalizing args found with
          | nil => cases args with
            | nil => exact ⟨[], evalsL_nil.2 rfl, trivial⟩
            | cons => simp [argTys] at hf
          | cons t ts ih => cases args with
            | nil => simp [argTys] at hf
            | cons a as =>
              simp only [argTys] at hf
              split at hf
              · next o r h1 h2 =>
                cases hf
                simp only [argsFit, Bool.and_eq_true] at c1
                obtain ⟨vs, e1, e2⟩ := ih hr.2 (fun _ => ⟨fun t ht => w1 t (List.mem_cons_of_mem _ ht), w2⟩) (fun t ht => w1 t (List.mem_cons_of_mem _ ht)) r h2 c1.2
                have hwt := w1 t (by simp)
                have hv : Good' p δ a (substTy (fun n => (full n).map (substTy θ)) t) := by
                  rw [← subst_comp hfull t hwt]
                  split at h1
                  · simp only [Option.map_eq_some_iff] at h1
                    obtain ⟨ta, h1, rfl⟩ := h1
                    obtain ⟨v, e3, e4⟩ := hc.synth h1 hx hr.1
                    exact ⟨v, e3, e4.sub hp (assign_inst θ _ _ c1.1)⟩
                  · next hm =>
                    split at h1
                    · next hca =>
                      have : substTy full t = t := by
                        rw [subst_closed (p := p) (b := fun _ => none) t hwt (by simpa using hm)]
                        clear ih c1 h1 hca hm hwt h2 e2
                        have : ∀ t : Ty, substTy (fun _ => none) t = t := by
                          intro t
                          refine Ty.rec (motive_1 := fun t => substTy (fun _ => none) t = t) (motive_2 := fun ts => substTyL (fun _ => none) ts = ts) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t <;> intros <;> simp_all [substTy, substTyL]
                        exact this t
                      rw [this]
                      exact hc.check hca hx hr.1
                    · cases h1
                obtain ⟨v, e3, e4⟩ := hv
                exact ⟨v :: vs, evalsL_cons.2 ⟨_, _, rfl, e3, e1⟩, e4, e2⟩
              · cases hf
        obtain ⟨vs, e1, e2⟩ := key
        refine ⟨fun n => (full n).map (substTy θ), vs, e1, e2, subst_comp hfull _ w2, ?_, fun _ => ?_⟩
        · rintro f rfl hcmp n t ht
          simp only [calleeFits, hx.prog, hcmp, Bool.not_true, Bool.false_or, List.all_eq_true] at c2
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          by_cases hn : n ∈ tps
          · have := c2 n hn
            have hn' : tps.contains n = true := by simpa using hn
            simp only [full, hn', ite_true, Option.some.injEq] at hu
            simp only [hn', ite_true, Option.getD_some, hu, TEnv.comparable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
            rcases this.2 with h | h
            · exact hasFn_subst (hx.nofn h) _ this.1
            · rw [subst_novar _ h]; exact this.1
          · have hn' : tps.contains n = false := by simpa using hn
            simp [full, hn] at hu
        · refine ⟨fun n => substTy θ ((tyOf b n).getD .never), fun n hn => by simp [full, hn], fun ts hts => ?_⟩
          rw [List.map_map]
          exact List.map_congr_left fun n hn => by simp [substTy, full, hts n hn]
      · cases h

theorem checkFields_ok {fs : TVars} {ns : List String} {as : List Term} (h : checkFields c env fs ns as = true) (hx : Cx p N env θ δ same small)
    (hr : RecOKL (DefOK p) self i same small as) : ns.length = as.length ∧ ∀ q ∈ ns.zip as, ∃ T v, (q.1, T) ∈ fs.map (fun f => (f.1, substTy θ f.2)) ∧ Evals p.sem (tr [] δ q.2) v ∧ Mem p T v := by
  induction ns generalizing as with
  | nil => cases as with
    | nil => exact ⟨rfl, by simp⟩
    | cons => simp [checkFields] at h
  | cons n ns ih => cases as with
    | nil => simp [checkFields] at h
    | cons a as =>
      simp only [checkFields, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2 hr.2
      refine ⟨by simp [h1], fun q hq => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · cases hT : tyOf fs n with
        | none => simp [hT] at h
        | some T =>
          simp only [hT] at h
          obtain ⟨v, e1, e2⟩ := hc.check h.1 hx hr.1
          exact ⟨_, v, List.mem_map.2 ⟨(n, T), tyOf_mem hT, rfl⟩, e1, e2⟩
      · exact h2 q hq

theorem viaSynth_ok {t : Term} {T : Ty} (h : viaSynth c env t T = true) (hx : Cx p N env θ δ same small) (hr : RecOK (DefOK p) self i same small t) : Good' p δ t (substTy θ T) := by
  unfold viaSynth at h
  cases ha : c.synth env t with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    obtain ⟨v, h1, h2⟩ := hc.synth ha hx hr
    exact ⟨v, h1, h2.sub hp (assign_inst θ _ _ h)⟩

theorem letTy_ok {ty : Option Ty} {v : Term} {T : Ty} (h : letTy c env ty v = some T) (hx : Cx p N env θ δ same small) (hr : RecOK (DefOK p) self i same small v) :
    Good' p δ v (substTy θ T) := by
  unfold letTy at h
  split at h
  · exact hc.synth h hx hr
  · split at h
    · next hc' => cases h; simp only [Bool.and_eq_true] at hc'; exact hc.check hc'.2 hx hr
    · cases h

/-- A `let` body sees a member of the bound type; naming a variable keeps its size. -/
theorem let_ok {x : String} {ty : Option Ty} {v b : Term} {T R : Ty} (hv : Good' p δ v (substTy θ T)) (hx : Cx p N env θ δ same small)
    (hb : ∀ {δ same small}, Cx p N { env with vars := (x, T) :: env.vars } θ δ same small → RecOK (DefOK p) self i same small b → Good' p δ b R)
    (hr : RecOK (DefOK p) self i same small (.lett x ty v b)) : Good' p δ (.lett x ty v b) R := by
  obtain ⟨u, ⟨k, h1⟩, h2⟩ := hv
  have hm : MemL p ([(x, T)].map fun q => substTy θ q.2) [u] := ⟨h2, trivial⟩
  have al : ∀ S : String → Prop, (∀ y, S y → Ev p.sem (δ y) (δ y) 0) → alias S v → ∃ y, S y ∧ u = δ y := by
    intro S hv hS
    cases v <;> simp only [alias] at hS
    next y => exact ⟨y, hS, evals_val (hv y hS) ⟨k, h1⟩⟩
  have hcx := hx.bind (ps := [(x, T)]) hm
    (same' := fun y => (y = x ∧ alias same v) ∨ (y ≠ x ∧ same y)) (small' := fun y => (y = x ∧ alias small v) ∨ (y ≠ x ∧ small y))
    (fun y hy => by
      rcases hy with ⟨rfl, hy⟩ | ⟨hy, hs⟩
      · obtain ⟨z, hz, rfl⟩ := al _ (fun y h => (hx.same y h).1) hy; simpa [upd, idx, nth] using hx.same z hz
      · rw [upd_out (by simpa using hy)]; exact hx.same y hs)
    (fun y hy => by
      rcases hy with ⟨rfl, hy⟩ | ⟨hy, hs⟩
      · obtain ⟨z, hz, rfl⟩ := al _ (fun y h => (hx.small y h).1) hy; simpa [upd, idx, nth] using hx.small z hz
      · rw [upd_out (by simpa using hy)]; exact hx.small y hs)
  obtain ⟨w, ⟨k', h3⟩, h4⟩ := hb hcx hr.2
  refine ⟨w, ?_, h4⟩
  simp only [tr]
  refine ⟨k + k', .lett h1 ?_⟩
  rw [opn_tr hx.cl]
  exact h3

theorem recOKL_iff {G : String → Prop} {as : List Term} : RecOKL G self i same small as ↔ ∀ a ∈ as, RecOK G self i same small a := by
  clear hp hs hself hc
  induction as with
  | nil => simp [RecOKL]
  | cons a as ih => simp [RecOKL, ih]

omit hs hself hc in
theorem tag_unique {d : Data} (hd : d ∈ p.allDatas) {k k' : Ctor} (hk : k ∈ d.ctors) (hk' : k' ∈ d.ctors) (h : k.tag = k'.tag) : k = k' := by
  have hn := hp.tags d hd
  generalize d.ctors = l at hk hk' hn
  induction l with
  | nil => cases hk
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    cases hk with
    | head => cases hk' with
      | head => rfl
      | tail _ h' => exact absurd (h ▸ List.mem_map_of_mem h') hn.1
    | tail _ h1 => cases hk' with
      | head => exact absurd (h ▸ List.mem_map_of_mem h1) hn.1
      | tail _ h' => exact ih h1 h' hn.2

omit hp hs hself hc in
theorem bindFieldTys_ok {fs : TVars} : {binds : List (String × String)} → {vs0 vars : TVars} → bindFieldTys fs binds vs0 = some vars →
    ∃ ps : TVars, vars = ps.reverse ++ vs0 ∧ ps.map (·.1) = binds.map (·.2) ∧ All2 (fun f T => tyOf fs f = some T) (binds.map (·.1)) (ps.map (·.2))
  | [], vs0, vars, h => by simp only [bindFieldTys] at h; cases h; exact ⟨[], rfl, rfl, trivial⟩
  | (f, x) :: bs, vs0, vars, h => by
    simp only [bindFieldTys] at h
    cases hT : tyOf fs f with
    | none => simp [hT] at h
    | some T =>
      simp only [hT] at h
      obtain ⟨ps, e1, e2, e3⟩ := bindFieldTys_ok h
      exact ⟨(x, T) :: ps, by simp [e1], by simp [e2], hT, e3⟩

omit hs hself hc hp in
theorem field_pick {l : TVars} {vs : List C} (hn : (l.map (·.1)).Nodup) (hm : MemL p (l.map (·.2)) vs) {f : String} {T : Ty} (h : (f, T) ∈ l) :
    ∃ u, field f (l.map (·.1)) vs = some u ∧ Mem p T u := by
  induction l generalizing vs with
  | nil => cases h
  | cons q l ih => cases vs with
    | nil => exact hm.elim
    | cons v vs =>
      have hn := List.nodup_cons.1 (by simpa using hn : (q.1 :: l.map (·.1)).Nodup)
      simp only [List.map_cons, field]
      cases h with
      | head => exact ⟨v, by simp, hm.1⟩
      | tail _ h =>
        have : q.1 ≠ f := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
        simp only [this, ite_false]
        exact ih hn.2 hm.2 h

omit hs hself hc in
theorem arm_pick {d : Data} (hd : d ∈ p.allDatas) {args : List Ty} {k : Ctor} (hk : k ∈ d.ctors) {part : Prop} :
    {hdr : List (String × List (String × String))} → {bs : List Term} → {vss : List TVars} → armEnvs env d args hdr = some vss → hdr.length = bs.length →
    (hdr.filter (·.1 == k.tag)).length = 1 → RecOKB (DefOK p) self i same small part hdr bs →
    ∃ binds b vars, armT k.tag hdr bs = some (binds, b) ∧ bindFieldTys (ctorFields d k args) binds env.vars = some vars ∧ (vars, b) ∈ vss.zip bs ∧
      RecOK (DefOK p) self i (fun x => x ∉ binds.map (·.2) ∧ same x) (fun x => (x ∈ binds.map (·.2) ∧ part) ∨ (x ∉ binds.map (·.2) ∧ small x)) b
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | h :: hs, b :: bs, vss, ha, hl, hf, hr => by
    simp only [armEnvs] at ha
    split at ha
    · cases ha
    · next k' hk' =>
      split at ha
      · next vs r h1 h2 =>
        cases ha
        by_cases ht : h.1 = k.tag
        · have hm := List.mem_of_find?_eq_some hk'
          have hkt := List.find?_some hk'
          simp only [beq_iff_eq] at hkt
          have := tag_unique hp hd hm hk (hkt.trans ht)
          subst this
          exact ⟨h.2, b, vs, by simp [armT, ht], h1, by simp, hr.1⟩
        · have ht' : (h.1 == k.tag) = false := by simpa using ht
          simp only [List.filter_cons, ht', Bool.false_eq_true, ite_false] at hf
          obtain ⟨binds, b', vars, e1, e2, e3, e4⟩ := arm_pick hd hk h2 (by simpa using hl) hf hr.2
          exact ⟨binds, b', vars, by simp [armT, ht, e1], e2, by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ e3, e4⟩
      · cases ha

theorem match_ok {s : Term} {hdr : List (String × List (String × String))} {bs : List Term} {vss : List TVars} {R : Ty}
    (h : matchArms c env s hdr bs = some vss) (hx : Cx p N env θ δ same small) (hr : RecOK (DefOK p) self i same small (.mtch s hdr bs))
    (hb : ∀ q ∈ vss.zip bs, ∀ {δ same small}, Cx p N { env with vars := q.1 } θ δ same small → RecOK (DefOK p) self i same small q.2 → Good' p δ q.2 R) :
    Good' p δ (.mtch s hdr bs) R := by
  unfold matchArms at h
  split at h
  · next n args hst =>
    split at h
    · next d hd =>
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        rw [hx.prog] at hd
        have hdm := dataOf_mem hd
        obtain ⟨v, ⟨j, hv⟩, hm⟩ := hc.synth hst hx hr.1
        simp only [substTy, substTyL_map] at hm
        obtain ⟨d', k, vs, hd', hk, rfl, hvs⟩ := (mem_data hp).1 hm
        rw [hd] at hd'; cases hd'
        obtain ⟨binds, b, vars, e1, e2, e3, e4⟩ := arm_pick (self := self) hp hdm hk h hcond.1 (hcond.2 k hk) hr.2
        obtain ⟨ps, rfl, f2, f3⟩ := bindFieldTys_ok e2
        have hnd : ((sortF (ctorFields d k (args.map (substTy θ)))).map (·.1)).Nodup := by
          rw [← sortNames_eq]
          refine nodup_sortNames ?_
          have := hp.fields d hdm k hk
          simpa [ctorFields, List.map_map, Function.comp_def] using this
        have hfs : ∃ us, fieldsOf ((sortF (ctorFields d k (args.map (substTy θ)))).map (·.1)) vs (binds.map (·.1)) = some us ∧ MemL p (ps.map fun q => substTy θ q.2) us := by
          have e : (ps.map fun q => substTy θ q.2) = (ps.map (·.2)).map (substTy θ) := by simp [List.map_map, Function.comp_def]
          rw [e]
          clear e1 e2 e3 e4 e hb
          generalize binds.map (·.1) = fs at f3
          generalize ps.map (·.2) = Ts at f3
          induction fs generalizing Ts with
          | nil => cases Ts with
            | nil => exact ⟨[], rfl, trivial⟩
            | cons => exact f3.elim
          | cons f fs ih => cases Ts with
            | nil => exact f3.elim
            | cons T Ts =>
              obtain ⟨us, g1, g2⟩ := ih Ts f3.2
              have hmem : (f, substTy θ T) ∈ sortF (ctorFields d k (args.map (substTy θ))) := by
                rw [mem_sortF, ← ctorFields_inst hp hdm hk]
                exact List.mem_map.2 ⟨(f, T), tyOf_mem f3.1, rfl⟩
              obtain ⟨u, g3, g4⟩ := field_pick hnd hvs hmem
              exact ⟨u :: us, by simp [fieldsOf, g1, g3], g4, g2⟩
        obtain ⟨us, g1, g2⟩ := hfs
        have hul := memL_len g2
        simp only [List.length_map] at hul
        have hum := (fieldsOf_mem g1).2
        have huv := memL_ev g2
        rw [← f2] at e4
        have hcx := hx.bind g2 (same' := fun x => x ∉ ps.map (·.1) ∧ same x)
          (small' := fun x => (x ∈ ps.map (·.1) ∧ alias (fun x => same x ∨ small x) s) ∨ (x ∉ ps.map (·.1) ∧ small x))
          (fun x hy => by rw [upd_out (by simpa using hy.1)]; exact hx.same x hy.2)
          (fun x hy => by
            rcases hy with ⟨hy, hpart⟩ | ⟨hy, hsm⟩
            · obtain ⟨j', hj⟩ := idx_some_mem (show x ∈ (ps.map (·.1)).reverse by simpa using hy)
              have hlt := idx_lt hj
              simp only [List.length_reverse, List.length_map] at hlt
              have hmu : nth us.reverse j' ∈ us := by
                have : j' < us.reverse.length := by simp; omega
                simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
                simp
              have e : upd (ps.map (·.1)).reverse (nth us.reverse) δ x = nth us.reverse j' := by simp [upd, hj]
              rw [e]
              refine ⟨huv _ hmu, ?_⟩
              have hsz := csize_mem (hum _ hmu)
              cases s <;> simp only [alias] at hpart
              next y =>
              have hy : Ev p.sem (δ y) (δ y) 0 ∧ csize (δ y) ≤ N := by
                rcases hpart with h | h
                · exact hx.same y h
                · have := hx.small y h; exact ⟨this.1, by omega⟩
              have := evals_val hy.1 ⟨j, hv⟩
              rw [← this] at hy
              simp only [csize] at hy
              omega
            · rw [upd_out (by simpa using hy)]; exact hx.small x hsm)
        obtain ⟨w, ⟨j', h1⟩, h2⟩ := hb _ e3 hcx e4
        refine ⟨w, ?_, h2⟩
        simp only [tr]
        refine ⟨j + j', .mtch hv (arm_tr e1) g1 ?_⟩
        rw [opn_tr hx.cl, ← f2]; exact h1
      · cases h
    · cases h
  · cases h

theorem synthArms_ok {out T : Ty} {vss : List TVars} {bs : List Term} (h : synthArms c env out vss bs = some T) (θ : String → Option Ty) :
    (∀ v, Mem p (substTy θ out) v → Mem p (substTy θ T) v) ∧
    ∀ q ∈ vss.zip bs, ∃ t, c.synth { env with vars := q.1 } q.2 = some t ∧ ∀ v, Mem p (substTy θ t) v → Mem p (substTy θ T) v := by
  induction vss generalizing out bs with
  | nil => simp only [synthArms] at h; cases h; exact ⟨fun _ => id, by simp⟩
  | cons vs vss ih => cases bs with
    | nil => simp only [synthArms] at h; cases h; exact ⟨fun _ => id, by simp⟩
    | cons b bs =>
      simp only [synthArms] at h
      split at h
      · next t ht =>
        split at h
        · next out' ho =>
          obtain ⟨h1, h2⟩ := ih h
          have hj := fun v => join_sound hp ho θ (v := v)
          refine ⟨fun v hv => h1 v ((hj v).1 hv), fun q hq => ?_⟩
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨t, ht, fun v hv => h1 v ((hj v).2 hv)⟩
          · exact h2 q hq
        · cases h
      · cases h

theorem checkArms_ok {T : Ty} {vss : List TVars} {bs : List Term} (h : checkArms c env T vss bs = true) : ∀ q ∈ vss.zip bs, c.check { env with vars := q.1 } q.2 T = true := by
  induction vss generalizing bs with
  | nil => simp
  | cons vs vss ih => cases bs with
    | nil => simp
    | cons b bs =>
      simp only [checkArms, Bool.and_eq_true] at h
      intro q hq
      simp only [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h.1
      · exact ih h.2 q hq

/-! ### One step of the checker -/

theorem fits_val {δ : String → C} {a : Term} {T : Ty} (h : Good' p δ a T) : ∃ v, Evals p.sem (tr [] δ a) v ∧ Mem p T v := h

omit hp hs hself hc in
theorem prim_ok {o : Op} {as : List Term} {vs : List C} {v : C} (h : EvalsL p.sem (trL [] δ as) vs) (ho : primSem o.canon vs = some v) :
    Evals p.sem (tr [] δ (.prim o as)) v := evals_prim.2 ⟨vs, h, ho⟩

theorem app_type {f : Term} {as : List Term} {T : Ty}
    (h : (match c.synth env f with
      | some (.fn ps r) => applyParams c env [] ps r as none
      | _ => none) = some T) (hx : Cx p N env θ δ same small) (hf : RecOK (DefOK p) self i same small f) (hr : RecOKL (DefOK p) self i same small as) :
    Good' p δ (.app f as) (substTy θ T) := by
  split at h
  · next ps r hft =>
    obtain ⟨vf, e1, e2⟩ := hc.synth hft hx hf
    unfold applyParams at h
    simp only [List.isEmpty_nil, ite_true] at h
    split at h
    · next hca =>
      cases h
      obtain ⟨vs, e3, e4⟩ := checkAll_ok hp hs hself hc hca hx hr
      simp only [substTy, substTyL_map] at e2
      obtain ⟨b, w, e5, e6, e7⟩ := ((mem_fn hp).1 e2).2 vs e4
      exact ⟨w, evals_app e1 e3 e5 e6, e7⟩
    · cases h
  · cases h

theorem app_def {g : String} {d : Def} {ps : List (String × Ty)} {as : List Term} {T : Ty} (hd : p.defOf g = some d) (hps : d.params = some ps)
    (h : applyParams c env d.tparams (ps.map (·.2)) d.result as (some g) = some T) (hx : Cx p N env θ δ same small)
    (hr : RecOK (DefOK p) self i same small (.app (.ref g) as)) : Good' p δ (.app (.ref g) as) (substTy θ T) := by
  have w1 : ∀ t ∈ ps.map (·.2), wfTy p d.tparams t = true := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    exact hs.params hd q (by simpa [hps] using hq)
  obtain ⟨θ', vs, e1, e2, e3, e4, _⟩ := applyParams_ok hp hs hself hc h hx hr.2 fun _ => ⟨w1, hs.result hd⟩
  have e2' : MemL p (ps.map fun q => substTy θ' q.2) vs := by simpa [List.map_map, Function.comp_def] using e2
  have hrun : Runs p (.ref g) vs (substTy θ' d.result) := by
    rcases hr.1 with hg | ⟨rfl, x, hax, hsm⟩
    · have := hg d hd θ' (e4 g rfl)
      simp only [hps] at this
      exact this vs e2'
    · rcases hself with rfl | ⟨d', ps', hd', hps', hrun⟩
      · exact absurd (hx.small x hsm).2 (by omega)
      rw [hd] at hd'; cases hd'
      rw [hps] at hps'; cases hps'
      have ha := evalsL_all2.1 e1
      have : (trL [] δ as)[i]? = some (δ x) := by rw [trL_eq_map, List.getElem?_map, hax]; rfl
      obtain ⟨u, hu, hev⟩ := ha.get? this
      have hxv := hx.small x hsm
      have := evals_val hxv.1 hev
      subst this
      have hlt : i < vs.length := by
        rw [List.getElem?_eq_some_iff] at hu; exact hu.1
      exact hrun θ' (e4 _ rfl) vs e2' (by simpa [nth, List.getD_eq_getElem?_getD, hu] using hxv.2) hlt
  obtain ⟨b, w, e5, e6, e7⟩ := hrun
  rw [e3]
  refine ⟨w, evals_app ⟨0, .func (x := (ps.length, tr (ps.map (·.1)).reverse C.fv d.body)) ?_⟩ e1 e5 e6, e7⟩
  obtain ⟨nm, tps, params, res, b⟩ := d
  simp only at hps; subst hps
  simp only [Prog.sem, hd]

omit hp hs hself hc in
theorem fieldT_zip {ns : List String} {as : List Term} (hn : ns.Nodup) {q : String × Term} (h : q ∈ ns.zip as) : fieldT q.1 ns as = some q.2 := by
  induction ns generalizing as with
  | nil => simp at h
  | cons n ns ih => cases as with
    | nil => simp at h
    | cons a as =>
      have hn := List.nodup_cons.1 hn
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp [fieldT]
      · have : n ≠ q.1 := fun e => hn.1 (e ▸ (List.of_mem_zip h).1)
        simp only [fieldT, this, ite_false]; exact ih hn.2 h

omit hp hs hself hc in
theorem fieldsT_pick {fs : TVars} {ns : List String} {as args : List Term} {vs : List C} {θ' : String → Option Ty}
    (h : fieldsT ns as (fs.map (·.1)) = some args) (he : All2 (Evals p.sem) (trL [] δ args) vs) (hm : MemL p ((fs.map (·.2)).map (substTy θ')) vs)
    {n : String} {T : Ty} (hn : (n, T) ∈ fs) : ∃ a v, fieldT n ns as = some a ∧ Evals p.sem (tr [] δ a) v ∧ Mem p (substTy θ' T) v := by
  induction fs generalizing args vs with
  | nil => cases hn
  | cons f fs ih =>
    simp only [List.map_cons, fieldsT] at h
    split at h
    · next a r h1 h2 =>
      cases h
      cases vs with
      | nil => exact he.elim
      | cons v vs =>
        cases hn with
        | head => exact ⟨a, v, h1, he.1, hm.1⟩
        | tail _ hn => exact ih h2 he.2 hm.2 hn
    · cases h

theorem synthStep_ok {t : Term} {T : Ty} (h : synthStep c env t = some T) (hx : Cx p N env θ δ same small) (hr : RecOK (DefOK p) self i same small t) :
    Good' p δ t (substTy θ T) := by
  cases t with
  | var x =>
    have hm := hx.ty x T h
    exact ⟨δ x, ⟨0, hm.val.1⟩, hm⟩
  | int j => simp only [synthStep] at h; cases h; exact ⟨_, ⟨0, .int j⟩, mem_int.2 ⟨_, rfl⟩⟩
  | bool j => simp only [synthStep] at h; cases h; exact ⟨_, ⟨0, .bool j⟩, mem_bool.2 ⟨_, rfl⟩⟩
  | str j => simp only [synthStep] at h; cases h; exact ⟨_, ⟨0, .str j⟩, mem_str.2 ⟨_, rfl⟩⟩
  | ref f =>
    simp only [synthStep, hx.prog] at h
    cases hd : p.defOf f with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      have hg : DefOK p f := hr
      have hg := hg d hd (fun _ => none) (fun _ n t h => by cases h)
      cases hps : d.params with
      | none =>
        simp only [hps] at h hg; cases h
        have e := hs.consts hd hps
        rw [subst_congr (p := p) (tv := []) (a := θ) (b := fun _ => none) (by simp) _ (e ▸ hs.result hd)]
        exact hg
      | some ps =>
        simp only [hps] at h hg
        split at h
        · next he =>
          cases h
          have he : d.tparams = [] := by simpa using he
          have hp1 : ∀ q ∈ ps, substTy θ q.2 = substTy (fun _ => none) q.2 := fun q hq =>
            subst_congr (p := p) (tv := []) (by simp) _ (he ▸ hs.params hd q (by simpa [hps] using hq))
          have hp2 := subst_congr (p := p) (tv := []) (a := θ) (b := fun _ => none) (by simp) _ (he ▸ hs.result hd)
          have hfn : p.sem.func f = some (ps.length, tr (ps.map (·.1)).reverse C.fv d.body) := by
            obtain ⟨nm, tps, params, res, b⟩ := d
            simp only at hps; subst hps
            simp only [Prog.sem, hd]
          refine ⟨.ref f, ⟨0, .func hfn⟩, ?_⟩
          simp only [substTy, substTyL_map, List.map_map, Function.comp_def]
          rw [List.map_congr_left hp1, hp2]
          exact (mem_fn hp).2 ⟨⟨trivial, .inr ⟨_, _, rfl, hfn⟩⟩, hg⟩
        · cases h
  | lam ps b =>
    simp only [synthStep] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, h, rfl⟩ := h
      simp only [substTy, substTyL_map, List.map_map, Function.comp_def]
      exact lam_mem hp hx.cl (by simp) fun us hu => hc.synth h (hx.lam hu) hr
    · cases h
  | ite q a b =>
    simp only [synthStep] at h
    split at h
    · next hq =>
      split at h
      · next s t hs' ht =>
        obtain ⟨v, e1, e2⟩ := hc.check hq hx hr.1
        obtain ⟨b', rfl⟩ := mem_bool.1 e2
        have hj := fun v => join_sound hp h θ (v := v)
        cases b' with
        | true => obtain ⟨w, e3, e4⟩ := hc.synth hs' hx hr.2.1; exact ⟨w, evals_ite.2 (.inl ⟨e1, e3⟩), (hj w).1 e4⟩
        | false => obtain ⟨w, e3, e4⟩ := hc.synth ht hx hr.2.2; exact ⟨w, evals_ite.2 (.inr ⟨e1, e3⟩), (hj w).2 e4⟩
      · cases h
    · cases h
  | mtch s hdr bs =>
    simp only [synthStep] at h
    split at h
    · next vss hv =>
      have ha := (synthArms_ok hp hs hself hc h θ).2
      refine match_ok hp hs hself hc hv hx hr fun q hq => ?_
      obtain ⟨t, h1, h2⟩ := ha q hq
      intro δ same small hcx hrec
      obtain ⟨w, e1, e2⟩ := hc.synth h1 hcx hrec
      exact ⟨w, e1, h2 w e2⟩
    · cases h
  | lett x ty v b =>
    simp only [synthStep] at h
    split at h
    · next t ht => exact let_ok hp hs hself hc (letTy_ok hp hs hself hc ht hx hr.1) hx (fun hcx hrec => hc.synth h hcx hrec) hr
    · cases h
  | app f as =>
    simp only [synthStep] at h
    split at h
    · next g =>
      rw [hx.prog] at h
      have viaT : ∀ {T}, (match c.synth env (.ref g) with
          | some (.fn ps r) => applyParams c env [] ps r as none
          | _ => none) = some T → (∀ d ps, p.defOf g = some d → d.params = some ps → False) → Good' p δ (.app (.ref g) as) (substTy θ T) := by
        intro T h hno
        refine app_type hp hs hself hc h hx ?_ hr.2
        rcases hr.1 with hg | ⟨rfl, h'⟩
        · exact hg
        · next h' =>
          obtain ⟨x, _, hsm⟩ := h'
          rcases hself with rfl | ⟨d, ps, hd, hps, _⟩
          · exact absurd (hx.small x hsm).2 (by omega)
          · exact (hno d ps hd hps).elim
      cases hd : p.defOf g with
      | none => simp only [hd] at h; exact viaT h (by simp [hd])
      | some d =>
        simp only [hd] at h
        cases hps : d.params with
        | none => simp only [hps] at h; exact viaT h fun d' ps' hd' hps' => by rw [hd] at hd'; cases hd'; rw [hps] at hps'; cases hps'
        | some ps => simp only [hps] at h; exact app_def hp hs hself hc hd hps h hx hr
    · next hne =>
      have hr' : RecOK (DefOK p) self i same small f ∧ RecOKL (DefOK p) self i same small as := by
        cases f <;> first | exact hr | exact (hne _ rfl).elim
      exact app_type hp hs hself hc h hx hr'.1 hr'.2
  | ctor t ns as =>
    simp only [synthStep, hx.prog] at h
    split at h
    · next d k hfc =>
      have hmem : (d, k) ∈ findCtors p t ns := by rw [hfc]; simp
      unfold findCtors at hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hmem
      obtain ⟨d', hd', k', ⟨hk, rfl, hsn⟩, rfl, rfl⟩ := hmem
      have hdm : d' ∈ p.allDatas := by
        split at hd'
        · simp only [List.mem_singleton] at hd'; subst hd'; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hd'
      have hd : p.dataOf d'.name = some d' := by
        have hn := hs.names
        unfold Prog.dataOf
        generalize p.allDatas = l at hdm hn
        induction l with
        | nil => cases hdm
        | cons x l ih =>
          simp only [List.map_cons, List.nodup_cons] at hn
          cases hdm with
          | head => simp
          | tail _ hm =>
            have hne : x.name ≠ d'.name := fun e => hn.1 (by rw [e]; exact List.mem_map_of_mem hm)
            have : (x.name == d'.name) = false := by simpa using hne
            simp only [List.find?_cons, this]; exact ih hm hn.2
      split at h
      · next he =>
        have he : d'.tparams = [] := by simpa using he
        split at h
        · next hcf =>
          cases h
          obtain ⟨hl, hq⟩ := checkFields_ok hp hs hself hc hcf hx hr
          have : k'.fields.map (fun f => (f.1, substTy θ f.2)) = ctorFields d' k' [] := by
            unfold ctorFields
            refine List.map_congr_left fun f hf => ?_
            rw [subst_congr (p := p) (tv := []) (a := θ) (by simp) _ (he ▸ hp.wf d' hdm k' hk f hf)]
          rw [this] at hq
          simp only [substTy, substTyL]
          exact ctor_mem hp hd hk hl hsn.symm hq
        · cases h
      · next he =>
        have he : d'.tparams ≠ [] := by simpa using he
        split at h
        · next hl =>
          have hl : ns.length = as.length := by simpa using hl
          split at h
          · next args hargs =>
            have hra : RecOKL (DefOK p) self i same small args := (recOKL_iff hp hs hself hc).2 fun a ha => (recOKL_iff hp hs hself hc).1 hr a (fieldsT_mem hargs a ha)
            have w1 : ∀ t ∈ k'.fields.map (·.2), wfTy p d'.tparams t = true := by
              intro t ht; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht; exact hp.wf d' hdm k' hk f hf
            have w2 : wfTy p d'.tparams (.data d'.name (d'.tparams.map .tvar)) = true := by
              simp only [wfTy, hd, List.length_map, beq_self_eq_true, Bool.true_and]
              have : ∀ l : List String, (∀ n ∈ l, n ∈ d'.tparams) → wfTyL p d'.tparams (l.map .tvar) = true := by
                intro l; induction l with
                | nil => intro _; rfl
                | cons n l ih => intro h; simp only [List.map_cons, wfTyL, wfTy, Bool.and_eq_true]; exact ⟨by simpa using h n (by simp), ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
              exact this _ fun _ h => h
            obtain ⟨θ', vs, e1, e2, e3, _, e5⟩ := applyParams_ok hp hs hself hc h hx hra fun _ => ⟨w1, w2⟩
            obtain ⟨g, e5, e6⟩ := e5 he
            rw [e3]
            simp only [substTy, substTyL_map]
            rw [e6 _ fun _ h => h]
            have hnd : ns.Nodup := nodup_of_sortNames (hsn ▸ nodup_sortNames (hp.fields d' hdm k' hk))
            refine ctor_mem hp hd hk hl hsn.symm fun q hq => ?_
            have hqn : q.1 ∈ k'.fields.map (·.1) := by
              rw [← mem_sortNames, hsn, mem_sortNames]; exact (List.of_mem_zip hq).1
            obtain ⟨f, hf, hfq⟩ := List.mem_map.1 hqn
            obtain ⟨a, v, h1, h2, h3⟩ := fieldsT_pick hargs (evalsL_all2.1 e1) e2 (n := q.1) (T := f.2) (by rw [← hfq]; exact hf)
            rw [fieldT_zip hnd hq] at h1; cases h1
            refine ⟨_, v, ?_, h2, h3⟩
            refine List.mem_map.2 ⟨f, hf, ?_⟩
            rw [Prod.mk.injEq]
            refine ⟨hfq, subst_congr (p := p) (tv := d'.tparams) (fun n hn => ?_) _ (hp.wf d' hdm k' hk f hf)⟩
            obtain ⟨j, hj⟩ := idx_some_mem hn
            rw [e5 n hn]
            have hjl := idx_lt hj
            have : d'.tparams[j]? = some n := by
              have : ∀ (l : List String) j, idx n l = some j → l[j]? = some n := by
                intro l; induction l with
                | nil => intro j h; simp [idx] at h
                | cons y l ih =>
                  intro j h
                  simp only [idx] at h
                  split at h
                  · next hy => cases h; simp [hy]
                  · simp only [Option.map_eq_some_iff] at h
                    obtain ⟨j', h, rfl⟩ := h; simpa using ih j' h
              exact this _ _ hj
            simp [bindOf, hj, this]
          · cases h
        · cases h
    · cases h
  | prim o as =>
    simp only [synthStep] at h
    have two : ∀ {a b : Term} {S U : Ty}, as = [a, b] → (c.check env a S && c.check env b U) = true → ∃ x y, EvalsL p.sem (trL [] δ [a, b]) [x, y] ∧ Mem p (substTy θ S) x ∧ Mem p (substTy θ U) y := by
      rintro a b S U rfl hab
      simp only [Bool.and_eq_true] at hab
      obtain ⟨x, e1, e2⟩ := hc.check hab.1 hx hr.1
      obtain ⟨y, e3, e4⟩ := hc.check hab.2 hx hr.2.1
      exact ⟨x, y, evalsL_cons.2 ⟨_, _, rfl, e1, evalsL_cons.2 ⟨_, _, rfl, e3, evalsL_nil.2 rfl⟩⟩, e2, e4⟩
    have one : ∀ {a : Term} {S : Ty}, as = [a] → c.check env a S = true → ∃ x, EvalsL p.sem (trL [] δ [a]) [x] ∧ Mem p (substTy θ S) x := by
      rintro a S rfl hab
      obtain ⟨x, e1, e2⟩ := hc.check hab hx hr.1
      exact ⟨x, evalsL_cons.2 ⟨_, _, rfl, e1, evalsL_nil.2 rfl⟩, e2⟩
    have eqs : ∀ {a b : Term}, as = [a, b] → o.canon = .eq → (match c.synth env a, c.synth env b with
        | some s, some t => match join s t with
          | some u => if (o == .eqPrim && !(u == .int || u == .bool || u == .str || u == .never)) || !env.comparable u then none else some Ty.bool
          | none => none
        | _, _ => none) = some T → Good' p δ (.prim o as) (substTy θ T) := by
      rintro a b rfl ho h
      split at h
      · next s t hs' ht =>
        split at h
        · next u hu =>
          split at h
          · cases h
          · next hcmp =>
            cases h
            obtain ⟨x, e1, e2⟩ := hc.synth hs' hx hr.1
            obtain ⟨y, e3, e4⟩ := hc.synth ht hx hr.2.1
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, TEnv.comparable, Bool.and_eq_true] at hcmp
            have hnf : hasFn (substTy θ u) = false := by
              rcases hcmp.2.2 with h | h
              · exact hasFn_subst (hx.nofn h) _ hcmp.2.1
              · rw [subst_novar _ h]; exact hcmp.2.1
            obtain ⟨r, hr'⟩ := veq_total hp ((join_sound hp hu θ).1 e2) y ((join_sound hp hu θ).2 e4) hnf
            exact ⟨.bool r, prim_ok (evalsL_cons.2 ⟨_, _, rfl, e1, evalsL_cons.2 ⟨_, _, rfl, e3, evalsL_nil.2 rfl⟩⟩) (by rw [ho]; simp [primSem, hr']), mem_bool.2 ⟨_, rfl⟩⟩
        · cases h
      · cases h
    split at h
    case h_9 | h_10 => exact eqs rfl rfl h
    case h_4 | h_7 =>
      split at h
      · next hab =>
        cases h
        obtain ⟨x, e1, e2⟩ := one rfl hab
        first
          | (obtain ⟨j, rfl⟩ := mem_int.1 e2; exact ⟨_, prim_ok e1 rfl, mem_int.2 ⟨_, rfl⟩⟩)
          | (obtain ⟨j, rfl⟩ := mem_bool.1 e2; exact ⟨_, prim_ok e1 rfl, mem_bool.2 ⟨_, rfl⟩⟩)
      · cases h
    case h_11 => cases h
    all_goals
      split at h
      · next hab =>
        cases h
        obtain ⟨x, y, e1, e2, e3⟩ := two rfl hab
        first
          | (obtain ⟨j, rfl⟩ := mem_int.1 e2; obtain ⟨j', rfl⟩ := mem_int.1 e3
             first
               | exact ⟨_, prim_ok e1 rfl, mem_int.2 ⟨_, rfl⟩⟩
               | exact ⟨_, prim_ok e1 rfl, mem_bool.2 ⟨_, rfl⟩⟩)
          | (obtain ⟨j, rfl⟩ := mem_str.1 e2; obtain ⟨j', rfl⟩ := mem_str.1 e3; exact ⟨_, prim_ok e1 rfl, mem_str.2 ⟨_, rfl⟩⟩)
      · cases h

theorem checkStep_ok {t : Term} {T : Ty} (h : checkStep c env t T = true) (hx : Cx p N env θ δ same small) (hr : RecOK (DefOK p) self i same small t) :
    Good' p δ t (substTy θ T) := by
  cases t with
  | var | int | bool | str | ref | app | prim => exact viaSynth_ok hp hs hself hc h hx hr
  | ite q a b =>
    simp only [checkStep, Bool.and_eq_true] at h
    obtain ⟨v, e1, e2⟩ := hc.check h.1.1 hx hr.1
    obtain ⟨b', rfl⟩ := mem_bool.1 e2
    cases b' with
    | true => obtain ⟨w, e3, e4⟩ := hc.check h.1.2 hx hr.2.1; exact ⟨w, evals_ite.2 (.inl ⟨e1, e3⟩), e4⟩
    | false => obtain ⟨w, e3, e4⟩ := hc.check h.2 hx hr.2.2; exact ⟨w, evals_ite.2 (.inr ⟨e1, e3⟩), e4⟩
  | mtch s hdr bs =>
    simp only [checkStep] at h
    split at h
    · next vss hv => exact match_ok hp hs hself hc hv hx hr fun q hq _ _ _ hcx hrec => hc.check (checkArms_ok hp hs hself hc h q hq) hcx hrec
    · cases h
  | lett x ty v b =>
    simp only [checkStep] at h
    split at h
    · next t ht => exact let_ok hp hs hself hc (letTy_ok hp hs hself hc ht hx hr.1) hx (fun hcx hrec => hc.check h hcx hrec) hr
    · cases h
  | lam ps b =>
    simp only [checkStep] at h
    split at h
    · next es r =>
      split at h
      · next hlb =>
        simp only [Bool.and_eq_true] at h
        have hl : es.length = ps.length := by simpa using hlb
        simp only [substTy, substTyL_map]
        refine lam_mem hp hx.cl (by simpa using hl) fun us hu => ?_
        have hsub : MemL p (ps.map fun q => substTy θ q.2) us := by
          have ha := assignL_iff.1 h.1.2
          have e : (ps.map fun q => substTy θ q.2) = (ps.map (·.2)).map (substTy θ) := by simp [List.map_map, Function.comp_def]
          rw [e]
          generalize ps.map (·.2) = ts at ha
          clear h hl hlb e hr
          induction es generalizing ts us with
          | nil => cases ts with
            | nil => exact hu
            | cons => exact ha.elim
          | cons e es ih => cases ts with
            | nil => exact ha.elim
            | cons t ts => cases us with
              | nil => exact hu.elim
              | cons u us => exact ⟨hu.1.sub hp (assign_inst θ _ _ ha.1), ih us hu.2 ts ha.2⟩
        exact hc.check h.2 (hx.lam hsub) hr
      · exact viaSynth_ok hp hs hself hc h hx hr
    · exact viaSynth_ok hp hs hself hc h hx hr
  | ctor t ns as =>
    simp only [checkStep, hx.prog] at h
    split at h
    · next n args =>
      split at h
      · next d hd =>
        split at h
        · next k hk =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hkm := List.mem_of_find?_eq_some hk
          have hkt := List.find?_some hk
          simp only [beq_iff_eq] at hkt
          subst hkt
          obtain ⟨hl, hq⟩ := checkFields_ok hp hs hself hc h.2 hx hr
          rw [ctorFields_inst hp (dataOf_mem hd) hkm] at hq
          simp only [substTy, substTyL_map]
          refine ctor_mem hp hd hkm hl ?_ hq
          rw [h.1]; simp [ctorFields, List.map_map, Function.comp_def]
        · cases h
      · exact viaSynth_ok hp hs hself hc h hx hr
    · exact viaSynth_ok hp hs hself hc h hx hr
end

/-- **Soundness of the type checker.** -/
theorem tc_ok (hp : p.Datas) (hs : p.Sigs) (hself : SelfOK p self i N) : ∀ g, COK p self i N (tc g)
  | 0 => { synth := by (intro _ _ _ h; cases h), check := by (intro _ _ _ h; cases h) }
  | g + 1 =>
    { synth := by intro _ _ _ h _ _ _ _ hx hr; exact synthStep_ok hp hs hself (tc_ok hp hs hself g) h hx hr
      check := by intro _ _ _ h _ _ _ _ hx hr; exact checkStep_ok hp hs hself (tc_ok hp hs hself g) h hx hr }

end TsProof
