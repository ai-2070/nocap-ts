/-
**Accepted programs are total.** In a program that `checkProg` accepts, every
definition, called with members of its parameter types, ends with a member of
its result type.
-/
import TsProof.TypedOk
namespace TsProof
variable {p : Prog}

/-! ### From the termination check to `RecOK` -/

theorem mem_without {x : String} {s ns : List String} : x ∈ without s ns ↔ x ∈ s ∧ x ∉ ns := by simp [without]

section
variable {G : String → Prop} {self : String} {i : Nat}
mutual
theorem recOK_calls : (t : Term) → ∀ {same small : List String} {S Sm : String → Prop}, callsOK self i same small t = true →
    (∀ x ∈ same, S x) → (∀ x ∈ small, Sm x) → (∀ r ∈ refsOf t, r = self ∨ G r) → RecOK G self i S Sm t := by
  intro t same small S Sm h h1 h2 hg
  cases t with
  | var | int | bool | str => trivial
  | ref f =>
    simp only [callsOK, bne_iff_ne, ne_eq] at h
    exact (hg f (by simp [refsOf])).resolve_left h
  | ctor _ _ as => exact recOKL_calls as h h1 h2 hg
  | prim _ as => exact recOKL_calls as h h1 h2 hg
  | lam ps b =>
    exact recOK_calls b h (fun x hx => by rw [mem_without] at hx; exact ⟨hx.2, h1 x hx.1⟩) (fun x hx => by rw [mem_without] at hx; exact ⟨hx.2, h2 x hx.1⟩) hg
  | ite c a b =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_calls c h.1.1 h1 h2 fun r hr => hg r (.inl (.inl hr)), recOK_calls a h.1.2 h1 h2 fun r hr => hg r (.inl (.inr hr)), recOK_calls b h.2 h1 h2 fun r hr => hg r (.inr hr)⟩
  | app f as =>
    simp only [refsOf, List.mem_append] at hg
    have hgs : ∀ r ∈ refsOfL as, r = self ∨ G r := fun r hr => hg r (.inr hr)
    cases f with
    | ref g =>
      simp only [callsOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      refine ⟨?_, recOKL_calls as h.2 h1 h2 hgs⟩
      rcases hg g (.inl (by simp [refsOf])) with rfl | hG
      · refine .inr ⟨rfl, ?_⟩
        have := h.1.resolve_left (by simp)
        split at this
        · next x hx => exact ⟨x, hx, h2 x (by simpa using this)⟩
        · cases this
      · exact .inl hG
    | _ =>
      simp only [callsOK, Bool.and_eq_true] at h
      exact ⟨recOK_calls _ (by simpa only [callsOK, Bool.and_eq_true] using h.1) h1 h2 fun r hr => hg r (.inl hr), recOKL_calls as h.2 h1 h2 hgs⟩
  | lett x ty v b =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    refine ⟨recOK_calls v h.1 h1 h2 fun r hr => hg r (.inl hr), recOK_calls b h.2 ?_ ?_ fun r hr => hg r (.inr hr)⟩
    · intro y hy
      cases v
      case var z =>
        simp only at hy
        split at hy
        · next hz =>
          cases hy with
          | head => exact .inl ⟨rfl, h1 z (by simpa using hz)⟩
          | tail _ hy => have hy := mem_without.1 hy; exact .inr ⟨by simpa using hy.2, h1 y hy.1⟩
        · rw [mem_without] at hy; exact .inr ⟨by simpa using hy.2, h1 y hy.1⟩
      all_goals (simp only [mem_without] at hy; exact .inr ⟨by simpa using hy.2, h1 y hy.1⟩)
    · intro y hy
      cases v
      case var z =>
        simp only at hy
        split at hy
        · next hz =>
          cases hy with
          | head => exact .inl ⟨rfl, h2 z (by simpa using hz)⟩
          | tail _ hy => have hy := mem_without.1 hy; exact .inr ⟨by simpa using hy.2, h2 y hy.1⟩
        · rw [mem_without] at hy; exact .inr ⟨by simpa using hy.2, h2 y hy.1⟩
      all_goals (simp only [mem_without] at hy; exact .inr ⟨by simpa using hy.2, h2 y hy.1⟩)
  | mtch s hdr bs =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    refine ⟨recOK_calls s h.1 h1 h2 fun r hr => hg r (.inl hr), recOKB_calls hdr bs h.2 h1 h2 ?_ fun r hr => hg r (.inr hr)⟩
    cases s <;> simp only [alias] <;> try (intro h; cases h; done)
    next y =>
    intro h
    simp only [Bool.or_eq_true] at h
    exact h.imp (fun h => h1 y (by simpa using h)) (fun h => h2 y (by simpa using h))
theorem recOKL_calls : (ts : List Term) → ∀ {same small : List String} {S Sm : String → Prop}, callsOKL self i same small ts = true →
    (∀ x ∈ same, S x) → (∀ x ∈ small, Sm x) → (∀ r ∈ refsOfL ts, r = self ∨ G r) → RecOKL G self i S Sm ts := by
  intro ts same small S Sm h h1 h2 hg
  cases ts with
  | nil => trivial
  | cons t ts =>
    simp only [callsOKL, Bool.and_eq_true] at h
    simp only [refsOfL, List.mem_append] at hg
    exact ⟨recOK_calls t h.1 h1 h2 fun r hr => hg r (.inl hr), recOKL_calls ts h.2 h1 h2 fun r hr => hg r (.inr hr)⟩
theorem recOKB_calls : (hs : List (String × List (String × String))) → (ts : List Term) → ∀ {same small : List String} {S Sm : String → Prop} {part : Bool} {Part : Prop},
    callsOKB self i same small part hs ts = true → (∀ x ∈ same, S x) → (∀ x ∈ small, Sm x) → (part = true → Part) → (∀ r ∈ refsOfL ts, r = self ∨ G r) →
    RecOKB G self i S Sm Part hs ts := by
  intro hs ts same small S Sm part Part h h1 h2 hp hg
  cases hs with
  | nil => simp [RecOKB]
  | cons hd hs =>
    cases ts with
    | nil => simp [RecOKB]
    | cons t ts =>
      simp only [callsOKB, Bool.and_eq_true] at h
      simp only [refsOfL, List.mem_append] at hg
      refine ⟨recOK_calls t h.1 (fun x hx => by rw [mem_without] at hx; exact ⟨hx.2, h1 x hx.1⟩) (fun x hx => ?_) fun r hr => hg r (.inl hr),
        recOKB_calls hs ts h.2 h1 h2 hp fun r hr => hg r (.inr hr)⟩
      split at hx
      · next hpt =>
        rcases List.mem_append.1 hx with hx | hx
        · exact .inl ⟨hx, hp hpt⟩
        · rw [mem_without] at hx; exact .inr ⟨hx.2, h2 x hx.1⟩
      · rw [mem_without] at hx; exact .inr ⟨hx.2, h2 x hx.1⟩
end

mutual
/-- Terms that refer only to good definitions need no recursion argument. -/
theorem recOK_refs : (t : Term) → ∀ {S Sm : String → Prop}, (∀ r ∈ refsOf t, G r) → RecOK G self i S Sm t := by
  intro t S Sm hg
  cases t with
  | var | int | bool | str => trivial
  | ref f => exact hg f (by simp [refsOf])
  | ctor _ _ as => exact recOKL_refs as hg
  | prim _ as => exact recOKL_refs as hg
  | lam ps b => exact recOK_refs b hg
  | ite c a b =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs c fun r hr => hg r (.inl (.inl hr)), recOK_refs a fun r hr => hg r (.inl (.inr hr)), recOK_refs b fun r hr => hg r (.inr hr)⟩
  | app f as =>
    simp only [refsOf, List.mem_append] at hg
    have h2 := recOKL_refs as (S := S) (Sm := Sm) fun r hr => hg r (.inr hr)
    have h1 := recOK_refs f (S := S) (Sm := Sm) fun r hr => hg r (.inl hr)
    cases f with
    | ref g => exact ⟨.inl h1, h2⟩
    | _ => exact ⟨h1, h2⟩
  | lett x ty v b =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs v fun r hr => hg r (.inl hr), recOK_refs b fun r hr => hg r (.inr hr)⟩
  | mtch s hdr bs =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs s fun r hr => hg r (.inl hr), recOKB_refs hdr bs fun r hr => hg r (.inr hr)⟩
theorem recOKL_refs : (ts : List Term) → ∀ {S Sm : String → Prop}, (∀ r ∈ refsOfL ts, G r) → RecOKL G self i S Sm ts := by
  intro ts S Sm hg
  cases ts with
  | nil => trivial
  | cons t ts =>
    simp only [refsOfL, List.mem_append] at hg
    exact ⟨recOK_refs t fun r hr => hg r (.inl hr), recOKL_refs ts fun r hr => hg r (.inr hr)⟩
theorem recOKB_refs : (hs : List (String × List (String × String))) → (ts : List Term) → ∀ {S Sm : String → Prop} {Part : Prop}, (∀ r ∈ refsOfL ts, G r) → RecOKB G self i S Sm Part hs ts := by
  intro hs ts S Sm Part hg
  cases hs with
  | nil => simp [RecOKB]
  | cons hd hs =>
    cases ts with
    | nil => simp [RecOKB]
    | cons t ts =>
      simp only [refsOfL, List.mem_append] at hg
      exact ⟨recOK_refs t fun r hr => hg r (.inl hr), recOKB_refs hs ts fun r hr => hg r (.inr hr)⟩
end
end

/-! ### Declarations -/

theorem inScope_free {vs : TVars} {t : Term} (h : inScope vs t = true) : FreeIn (fun x => x ∈ vs.map (·.1)) t :=
  (free_fvs t).mono (fun x hx => by simpa using (List.all_eq_true.1 h) x hx) _

structure ProgOK (p : Prog) : Prop where
  datas : p.Datas
  sigs : p.Sigs
  tidy : p.Tidy
  defs : ∀ f d, p.defOf f = some d → checkDef p d = true ∧ terminates d = true

theorem defOf_spec {f d} (h : p.defOf f = some d) : d ∈ p.defs ∧ d.name = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem progOK_of (h : checkProg p = true) : ProgOK p := by
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hd : ∀ d ∈ p.allDatas, (d.ctors.map (·.tag)).Nodup ∧ (d.ctors.length = 1 ∨ ∀ k ∈ d.ctors, k.tag ≠ "") ∧ ∀ k ∈ d.ctors, (k.fields.map (·.1)).Nodup ∧ ∀ f ∈ k.fields, wfTy p d.tparams f.2 = true ∧ hasFn f.2 = false := by
    intro d hd
    have := h1 d hd
    simp only [checkData, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    exact ⟨nodupB_iff this.1.1.2, by simpa [Bool.or_eq_true, List.all_eq_true] using this.1.2, fun k hk => ⟨nodupB_iff (this.2 k hk).1, (this.2 k hk).2⟩⟩
  have hf : ∀ f d, p.defOf f = some d → checkDef p d = true ∧ terminates d = true := fun f d h => h2 d (defOf_spec h).1
  have hs : ∀ {f d}, p.defOf f = some d → _ := fun {f d} h => (hf f d h).1
  simp only [checkDef, Bool.and_eq_true, List.all_eq_true] at hs
  refine ⟨⟨fun d h k hk f hf => ((hd d h).2.2 k hk).2 f hf |>.2, fun d h k hk f hf => ((hd d h).2.2 k hk).2 f hf |>.1, fun d h => (hd d h).1, fun d h => (hd d h).2.1, fun d h k hk => ((hd d h).2.2 k hk).1⟩,
    ⟨fun h q hq => (hs h).1.1.2 q hq, fun h => (hs h).1.2, nodupB_iff h4, fun h hn => ?_⟩,
    ⟨fun {f d} h => ?_, fun d h k hk => ((hd d h).2.2 k hk).1⟩, hf⟩
  · have := (hs h).1.1.1.1.2
    simpa [hn] using this
  · have := (hs h).2
    simp only [check, Bool.and_eq_true] at this
    refine (inScope_free this.1).mono (fun x hx => ?_) _
    simpa using hx

theorem tyE_nil {θ δ} : TyE p [] θ δ := fun _ _ h => by simp [tyOf] at h

theorem param_val {ps : TVars} {args : List C} {i : Nat} (hn : (ps.map (·.1)).Nodup) (hl : ps.length = args.length) (hi : i < ps.length) {δ : String → C} :
    upd (ps.map (·.1)).reverse (nth args.reverse) δ (((ps.map (·.1))[i]?).getD "") = nth args i := by
  have h := trL_vars (ρ := δ) hn (ws := args) (by simpa using hl)
  have h2 := congrArg (fun l => l[i]?) h
  simp only [trL_eq_map, List.getElem?_map] at h2
  have e : (ps.map (·.1))[i]? = some ((ps.map (·.1))[i]'(by simpa using hi)) := List.getElem?_eq_getElem _
  rw [List.getElem?_map] at e
  simp only [List.getElem?_map]
  cases hp : ps[i]? with
  | none => simp [hp] at e
  | some q =>
    simp only [hp, Option.map_some, tr, idx] at h2
    simp only [Option.map_some, Option.getD_some]
    rw [nth, List.getD_eq_getElem?_getD, ← h2]; rfl

/-- One definition, when those it refers to are good. -/
theorem def_ok (hp : ProgOK p) {f : String} (hg : ∀ d, p.defOf f = some d → ∀ r ∈ refsOf d.body, r = f ∨ DefOK p r) : DefOK p f := by
  intro d hd θ hθ
  obtain ⟨hc, ht⟩ := hp.defs f d hd
  have hname := (defOf_spec hd).2
  simp only [checkDef, check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, _⟩, hnd⟩, _⟩, _⟩, _, hc⟩ := hc
  have hg := hg d hd
  cases hps : d.params with
  | none =>
    simp only
    simp only [hps, Option.getD_none, List.reverse_nil] at hc
    have hr : ∀ r ∈ refsOf d.body, DefOK p r := by
      intro r hr
      refine (hg r hr).resolve_left fun e => ?_
      simp only [terminates, hps, hname, Bool.not_eq_true'] at ht
      rw [← e] at ht
      have : (refsOf d.body).contains r = true := by simpa using hr
      rw [this] at ht; cases ht
    have hx : Cx p 0 ⟨p, [], d.tparams, compares p d.name⟩ θ C.fv (fun _ => False) (fun _ => False) :=
      ⟨rfl, cl_fv, tyE_nil, fun h => hθ (by rw [← hname]; exact h), fun _ h => h.elim, fun _ h => h.elim⟩
    obtain ⟨w, ⟨k, e1⟩, e2⟩ := (tc_ok (self := f) (i := 0) hp.datas hp.sigs (.inl rfl) _).check hc hx (recOK_refs d.body hr)
    refine ⟨w, ⟨k + 1, .const ?_ ?_ e1⟩, e2⟩
    · obtain ⟨nm, tps, params, res, b⟩ := d
      simp only at hps; subst hps; simp only [Prog.sem, hd]
    · obtain ⟨nm, tps, params, res, b⟩ := d
      simp only at hps; subst hps; simp only [Prog.sem, hd]
  | some ps =>
    simp only
    simp only [hps, Option.getD_some] at hc hnd
    have hnd := nodupB_iff hnd
    have hfn : p.sem.func f = some (ps.length, tr (ps.map (·.1)).reverse C.fv d.body) := by
      obtain ⟨nm, tps, params, res, b⟩ := d
      simp only at hps; subst hps; simp only [Prog.sem, hd]
    -- running the body
    have run : ∀ {i N θ args} {same small : String → Prop}, SelfOK p f i N → (compares p f = true → NoFn θ) → MemL p (ps.map fun q => substTy θ q.2) args →
        (∀ x, same x → Ev p.sem (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv x) (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv x) 0 ∧
          csize (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv x) ≤ N) → (∀ x, ¬ small x) → RecOK (DefOK p) f i same small d.body →
        Runs p (.ref f) args (substTy θ d.result) := by
      intro i N θ args same small hself hθ ha h1 h2 hr
      have hx : Cx p N ⟨p, ps.reverse ++ [], d.tparams, compares p d.name⟩ θ (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv) same small :=
        ⟨rfl, (show ClE C.fv from cl_fv).upd (revCl (MemL.val ha).2), tyE_nil.bind ha, fun h => hθ (by rw [← hname]; exact h), h1, fun x h => (h2 x h).elim⟩
      rw [← List.append_nil ps.reverse] at hc
      obtain ⟨w, e1, e2⟩ := (tc_ok hp.datas hp.sigs hself _).check hc hx hr
      have hl := memL_len ha
      simp only [List.length_map] at hl
      refine ⟨_, w, ?_, e1, e2⟩
      simp only [callee, hfn]
      rw [ite_eq_left hl.symm, ← opn_rev (show ClE C.fv from cl_fv), List.append_nil]
    intro args ha
    simp only [terminates, hps, hname, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at ht
    rcases ht with ht | ⟨i, hi, ht⟩
    · have hr : ∀ r ∈ refsOf d.body, DefOK p r := by
        intro r hr
        refine (hg r hr).resolve_left fun e => ?_
        subst e
        have : (refsOf d.body).contains r = true := by simpa using hr
        rw [this] at ht; cases ht
      exact run (i := 0) (N := 0) (same := fun _ => False) (small := fun _ => False) (.inl rfl) hθ ha (fun _ h => h.elim) (fun _ h => h) (recOK_refs d.body hr)
    · have key : ∀ N, ∀ θ, (compares p f = true → NoFn θ) → ∀ args, MemL p (ps.map fun q => substTy θ q.2) args → csize (nth args i) < N → Runs p (.ref f) args (substTy θ d.result) := by
        intro N
        induction N with
        | zero => intro θ _ args _ h; omega
        | succ N ih =>
          intro θ hθ args ha hN
          have hl := memL_len ha
          simp only [List.length_map] at hl
          have hself : SelfOK p f i N := .inr ⟨d, ps, hd, hps, fun θ hθ args ha h _ => ih θ hθ args ha h⟩
          refine run (same := fun x => x ∈ [((ps.map (·.1))[i]?).getD ""]) (small := fun _ => False) hself hθ ha ?_ (fun _ h => h) (recOK_calls d.body ht (fun _ h => h) (by simp) hg)
          intro x hx
          simp only [List.mem_singleton] at hx; subst hx
          rw [param_val hnd hl hi]
          refine ⟨memL_ev ha _ ?_, by omega⟩
          have : i < args.length := by omega
          simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
          exact List.getElem_mem this
      exact key _ θ hθ args ha (Nat.lt_succ_self _)

theorem peel_ok (hp : ProgOK p) : ∀ g done todo, peel p g done todo = true → (∀ f ∈ done, DefOK p f) → ∀ f ∈ todo, DefOK p f
  | _, _, [], _, _ => by simp
  | 0, _, _ :: _, h, _ => by simp [peel] at h
  | g + 1, done, t :: ts, h, hdone => by
    simp only [peel, Bool.and_eq_true] at h
    generalize ht : t :: ts = todo at h
    intro f hf
    have hready : ∀ f ∈ todo.filter (fun f => match p.defOf f with
      | some d => (refsOf d.body).all fun r => r == f || done.contains r
      | none => false), DefOK p f := by
      intro f hf
      refine def_ok hp fun d hd r hr => ?_
      have := (List.mem_filter.1 hf).2
      simp only [hd, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
      exact (this r hr).imp id fun h => hdone r (by simpa using h)
    by_cases hr : f ∈ todo.filter (fun f => match p.defOf f with
      | some d => (refsOf d.body).all fun r => r == f || done.contains r
      | none => false)
    · exact hready f hr
    · refine peel_ok hp g _ _ h.2 (fun x hx => ?_) f (List.mem_filter.2 ⟨hf, by rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hc; exact hr (List.contains_iff_mem.1 hc)⟩)
      rcases List.mem_append.1 hx with hx | hx
      · exact hready x hx
      · exact hdone x hx

/-- **Every definition of an accepted program is total and well typed.** -/
theorem defs_ok (h : checkProg p = true) (f : String) : DefOK p f := by
  have hp := progOK_of h
  intro d hd
  have hf := defOf_spec hd
  simp only [checkProg, Bool.and_eq_true] at h
  exact peel_ok hp _ _ _ h.2 (by simp) f (List.mem_map.2 ⟨d, hf.1, hf.2⟩) d hd

theorem substTy_none (t : Ty) : substTy (fun _ => none) t = t := by
  refine Ty.rec (motive_1 := fun t => substTy (fun _ => none) t = t) (motive_2 := fun ts => substTyL (fun _ => none) ts = ts) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t <;> intros <;> simp_all [substTy, substTyL]

/-- The values of the variables in scope have the types in scope. -/
def Typed (p : Prog) (vs : TVars) (ρ : String → C) : Prop := ClE ρ ∧ ∀ x T, tyOf vs x = some T → Mem p T (ρ x)

theorem typed_cx {vs : TVars} {ρ : String → C} (h : Typed p vs ρ) :
    Cx p 0 ⟨p, vs, [], false⟩ (fun _ => none) ρ (fun _ => False) (fun _ => False) :=
  ⟨rfl, h.1, fun x T hx => by rw [substTy_none]; exact h.2 x T hx, by simp, fun _ h => h.elim, fun _ h => h.elim⟩

/-- A term checked at the top level evaluates to a member of its type. -/
theorem check_ok (hp : checkProg p = true) {vs : TVars} {t : Term} {T : Ty} (h : check ⟨p, vs, [], false⟩ t T = true) {ρ : String → C} (hρ : Typed p vs ρ) :
    ∃ v, Evals p.sem (tr [] ρ t) v ∧ Mem p T v := by
  have hp' := progOK_of hp
  simp only [check, Bool.and_eq_true] at h
  have := (tc_ok (self := "") (i := 0) hp'.datas hp'.sigs (.inl rfl) _).check h.2 (typed_cx hρ) (recOK_refs t fun r _ => defs_ok hp r)
  rwa [substTy_none] at this

theorem synth_ok (hp : checkProg p = true) {vs : TVars} {t : Term} {T : Ty} (h : synth ⟨p, vs, [], false⟩ t = some T) {ρ : String → C} (hρ : Typed p vs ρ) :
    ∃ v, Evals p.sem (tr [] ρ t) v ∧ Mem p T v := by
  have hp' := progOK_of hp
  unfold synth at h
  split at h
  · have := (tc_ok (self := "") (i := 0) hp'.datas hp'.sigs (.inl rfl) _).synth h (typed_cx hρ) (recOK_refs t fun r _ => defs_ok hp r)
    rwa [substTy_none] at this
  · cases h

end TsProof
