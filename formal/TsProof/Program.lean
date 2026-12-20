/-
**Accepted programs are total.** In a program that `checkProg` accepts, every
definition, called with members of its parameter types, ends with a member of
its result type.
-/
import TsProof.TypedOk
namespace TsProof
variable {p : Prog}

/-! ### From the termination check to `RecOK` -/

section
variable {G : String → Prop} {g : Group}
mutual
theorem recOK_calls : (t : Term) → ∀ {k : Known}, callsOK g k t = true → (∀ r ∈ refsOf t, g.pick r ≠ none ∨ G r) → RecOK G g k t := by
  intro t k h hg
  cases t with
  | var | int | bool | str | num => trivial
  | ref f =>
    simp only [callsOK, Option.isNone_iff_eq_none] at h
    exact (hg f (by simp [refsOf])).resolve_left fun hn => hn h
  | ctor _ _ as => exact recOKL_calls as h hg
  | prim _ as => exact recOKL_calls as h hg
  | lam ps b => exact recOK_calls b h hg
  | ite c a b =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_calls c h.1.1 fun r hr => hg r (.inl (.inl hr)), recOK_calls a h.1.2 fun r hr => hg r (.inl (.inr hr)), recOK_calls b h.2 fun r hr => hg r (.inr hr)⟩
  | app f as =>
    simp only [refsOf, List.mem_append] at hg
    have hgs : ∀ r ∈ refsOfL as, g.pick r ≠ none ∨ G r := fun r hr => hg r (.inr hr)
    cases f with
    | ref f =>
      simp only [callsOK, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      refine ⟨?_, recOKL_calls as h.2 hgs⟩
      rcases h.1 with hn | hs
      · exact .inl ((hg f (.inl (by simp [refsOf]))).resolve_left fun h => h hn)
      · exact .inr hs
    | _ =>
      rw [callsOK, Bool.and_eq_true] at h <;> first | exact fun _ h => Term.noConfusion h | skip
      exact ⟨recOK_calls _ h.1 fun r hr => hg r (.inl hr), recOKL_calls as h.2 hgs⟩
  | lett x ty v b =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_calls v h.1 fun r hr => hg r (.inl hr), recOK_calls b h.2 fun r hr => hg r (.inr hr)⟩
  | mtch s hdr bs =>
    simp only [callsOK, Bool.and_eq_true] at h
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_calls s h.1 fun r hr => hg r (.inl hr), recOKB_calls hdr bs h.2 fun r hr => hg r (.inr hr)⟩
theorem recOKL_calls : (ts : List Term) → ∀ {k : Known}, callsOKL g k ts = true → (∀ r ∈ refsOfL ts, g.pick r ≠ none ∨ G r) → RecOKL G g k ts := by
  intro ts k h hg
  cases ts with
  | nil => trivial
  | cons t ts =>
    simp only [callsOKL, Bool.and_eq_true] at h
    simp only [refsOfL, List.mem_append] at hg
    exact ⟨recOK_calls t h.1 fun r hr => hg r (.inl hr), recOKL_calls ts h.2 fun r hr => hg r (.inr hr)⟩
theorem recOKB_calls : (hs : List (String × List (String × String))) → (ts : List Term) → ∀ {k : Known} {s : Term},
    callsOKB g k s hs ts = true → (∀ r ∈ refsOfL ts, g.pick r ≠ none ∨ G r) → RecOKB G g k s hs ts := by
  intro hs ts k s h hg
  cases hs with
  | nil => simp [RecOKB]
  | cons hd hs =>
    cases ts with
    | nil => simp [RecOKB]
    | cons t ts =>
      simp only [callsOKB, Bool.and_eq_true] at h
      simp only [refsOfL, List.mem_append] at hg
      exact ⟨recOK_calls t h.1 fun r hr => hg r (.inl hr), recOKB_calls hs ts h.2 fun r hr => hg r (.inr hr)⟩
end

mutual
/-- Terms that refer only to good definitions need no recursion argument. -/
theorem recOK_refs : (t : Term) → ∀ {k : Known}, (∀ r ∈ refsOf t, G r) → RecOK G g k t := by
  intro t k hg
  cases t with
  | var | int | bool | str | num => trivial
  | ref f => exact hg f (by simp [refsOf])
  | ctor _ _ as => exact recOKL_refs as hg
  | prim _ as => exact recOKL_refs as hg
  | lam ps b => exact recOK_refs b hg
  | ite c a b =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs c fun r hr => hg r (.inl (.inl hr)), recOK_refs a fun r hr => hg r (.inl (.inr hr)), recOK_refs b fun r hr => hg r (.inr hr)⟩
  | app f as =>
    simp only [refsOf, List.mem_append] at hg
    have h2 := recOKL_refs as (k := k) fun r hr => hg r (.inr hr)
    have h1 := recOK_refs f (k := k) fun r hr => hg r (.inl hr)
    cases f with
    | ref g => exact ⟨.inl h1, h2⟩
    | _ => exact ⟨h1, h2⟩
  | lett x ty v b =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs v fun r hr => hg r (.inl hr), recOK_refs b fun r hr => hg r (.inr hr)⟩
  | mtch s hdr bs =>
    simp only [refsOf, List.mem_append] at hg
    exact ⟨recOK_refs s fun r hr => hg r (.inl hr), recOKB_refs hdr bs fun r hr => hg r (.inr hr)⟩
theorem recOKL_refs : (ts : List Term) → ∀ {k : Known}, (∀ r ∈ refsOfL ts, G r) → RecOKL G g k ts := by
  intro ts k hg
  cases ts with
  | nil => trivial
  | cons t ts =>
    simp only [refsOfL, List.mem_append] at hg
    exact ⟨recOK_refs t fun r hr => hg r (.inl hr), recOKL_refs ts fun r hr => hg r (.inr hr)⟩
theorem recOKB_refs : (hs : List (String × List (String × String))) → (ts : List Term) → ∀ {k : Known} {s : Term}, (∀ r ∈ refsOfL ts, G r) → RecOKB G g k s hs ts := by
  intro hs ts k s hg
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

structure ProgOK (p : Prog) (ord : List Lin → List C) : Prop where
  datas : p.Datas
  sigs : p.Sigs
  tidy : p.Tidy
  defs : ∀ f d, p.defOf f = some d → checkDef p d = true ∧ terminates p ord (groupOf p f) = true

theorem defOf_spec {f d} (h : p.defOf f = some d) : d ∈ p.defs ∧ d.name = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem progOK_of {ord} (h : checkProg p ord = true) : ProgOK p ord := by
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hd : ∀ d ∈ p.allDatas, (d.ctors.map (·.tag)).Nodup ∧ (d.ctors.length = 1 ∨ ∀ k ∈ d.ctors, k.tag ≠ "") ∧ ∀ k ∈ d.ctors, (k.fields.map (·.1)).Nodup ∧ ∀ f ∈ k.fields, wfTy p d.tparams f.2 = true ∧ hasFn f.2 = false := by
    intro d hd
    have := h1 d hd
    simp only [checkData, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    exact ⟨nodupB_iff this.1.1.2, by simpa [Bool.or_eq_true, List.all_eq_true] using this.1.2, fun k hk => ⟨nodupB_iff (this.2 k hk).1, (this.2 k hk).2⟩⟩
  have hinc : ∀ d ∈ p.allDatas, ∀ n ∈ d.includes, ∃ e, p.dataOf n = some e ∧ e.tparams = [] ∧ ∀ k ∈ e.ctors, ∃ m ∈ d.ctors, m.tag = k.tag ∧ sortF m.fields = sortF k.fields := by
    intro d hd n hn
    have := h1 d hd
    simp only [checkData, Bool.and_eq_true] at this
    have := (List.all_eq_true.1 this.1.1.1.1) n hn
    split at this
    · next e he =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at this
      refine ⟨e, he, this.1, fun k hk => ?_⟩
      have := this.2 k hk
      split at this
      · next m hm => exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm, by simpa using this⟩
      · cases this
    · cases this
  have hf : ∀ f d, p.defOf f = some d → checkDef p d = true ∧ terminates p ord (groupOf p f) = true := fun f d h => by
    have := h2 d (defOf_spec h).1; rwa [(defOf_spec h).2] at this
  have hs : ∀ {f d}, p.defOf f = some d → _ := fun {f d} h => (hf f d h).1
  simp only [checkDef, Bool.and_eq_true, List.all_eq_true] at hs
  refine ⟨⟨fun d h k hk f hf => ((hd d h).2.2 k hk).2 f hf |>.2, fun d h k hk f hf => ((hd d h).2.2 k hk).2 f hf |>.1, fun d h => (hd d h).1, fun d h => (hd d h).2.1, fun d h k hk => ((hd d h).2.2 k hk).1, hinc⟩,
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

/-- No group: nothing recursive is going on. -/
def noGroup (p : Prog) : Group := ⟨p, fun _ => [], fun _ => none, "", false⟩
def nothing : Known := ⟨[], [], [], []⟩

theorem self_none {N : Nat} : SelfOK p (noGroup p) N := fun _ _ h => by cases h
theorem knows_nothing {g : Group} {V : C} {δ : String → C} : Knows p g V δ nothing := ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Running the body of a function on members of its parameter types. -/
theorem run_ok {ord} (hp : ProgOK p ord) {f : String} {d : Def} {ps : TVars} (hd : p.defOf f = some d) (hps : d.params = some ps) {g : Group} {V : C} {kn : Known}
    (hg : g.prog = p) (hself : SelfOK p g (csize V)) {θ : String → Option Ty} (hθ : compares p f = true → NoFn θ) {args : List C} (ha : MemL p (ps.map fun q => substTy θ q.2) args)
    (hk : Knows p g V (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv) kn) (hr : RecOK (DefOK p) g kn d.body) : Runs p (.ref f) args (substTy θ d.result) := by
  have hc := (hp.defs f d hd).1
  have hname := (defOf_spec hd).2
  simp only [checkDef, check, Bool.and_eq_true, List.all_eq_true, hps, Option.getD_some] at hc
  obtain ⟨_, _, hc⟩ := hc
  have hfn : p.sem.func f = some (ps.length, tr (ps.map (·.1)).reverse C.fv d.body) := by
    obtain ⟨nm, tps, params, res, b⟩ := d
    simp only at hps; subst hps; simp only [Prog.sem, hd]
  have hx : Cx p g V ⟨p, ps.reverse ++ [], d.tparams, compares p d.name⟩ θ (upd (ps.map (·.1)).reverse (nth args.reverse) C.fv) kn :=
    ⟨rfl, hg, (show ClE C.fv from cl_fv).upd (revCl (MemL.val ha).2), tyE_nil.bind ha, fun h => hθ (by rw [← hname]; exact h), hk⟩
  rw [← List.append_nil ps.reverse] at hc
  obtain ⟨w, e1, e2⟩ := (tc_ok hp.datas hp.sigs hself _).check hc hx hr
  have hl := memL_len ha
  simp only [List.length_map] at hl
  refine ⟨_, w, ?_, e1, e2⟩
  simp only [callee, hfn]
  rw [ite_eq_left hl.symm, ← opn_rev (show ClE C.fv from cl_fv), List.append_nil]

/-- A definition that is not recursive, when those it refers to are good. -/
theorem plain_ok {ord} (hp : ProgOK p ord) {f : String} {d : Def} (hd : p.defOf f = some d) (hr : ∀ r ∈ refsOf d.body, DefOK p r) : DefOK p f := by
  intro d' hd' θ hθ
  rw [hd] at hd'; cases hd'
  cases hps : d.params with
  | none =>
    simp only
    have hc := (hp.defs f d hd).1
    have hname := (defOf_spec hd).2
    simp only [checkDef, check, Bool.and_eq_true, List.all_eq_true, hps, Option.getD_none, List.reverse_nil] at hc
    obtain ⟨_, _, hc⟩ := hc
    have hx : Cx p (noGroup p) bot ⟨p, [], d.tparams, compares p d.name⟩ θ C.fv nothing :=
      ⟨rfl, rfl, cl_fv, tyE_nil, fun h => hθ (by rw [← hname]; exact h), knows_nothing⟩
    obtain ⟨w, ⟨k, e1⟩, e2⟩ := (tc_ok hp.datas hp.sigs self_none _).check hc hx (recOK_refs d.body hr)
    refine ⟨w, ⟨k + 1, .const ?_ ?_ e1⟩, e2⟩
    · obtain ⟨nm, tps, params, res, b⟩ := d
      simp only at hps; subst hps; simp only [Prog.sem, hd]
    · obtain ⟨nm, tps, params, res, b⟩ := d
      simp only at hps; subst hps; simp only [Prog.sem, hd]
  | some ps =>
    intro args ha
    exact run_ok hp hd hps (g := noGroup p) (V := bot) (kn := nothing) rfl self_none hθ ha knows_nothing (recOK_refs d.body hr)

/-- **Recursive groups.** When every call inside a group shrinks and all else it refers to is good, its members are good. -/
theorem group_ok {ord} (hp : ProgOK p ord) {group : List String} (hne : group ≠ []) (ht : terminates p ord group = true)
    (hg : ∀ f ∈ group, ∀ d, p.defOf f = some d → ∀ r ∈ refsOf d.body, r ∈ group ∨ DefOK p r) : ∀ f ∈ group, DefOK p f := by
  simp only [terminates, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, List.any_eq_true, List.all_eq_true] at ht
  obtain ⟨c, _, ht⟩ := ht
  let pick : String → Option Nat := fun g => if group.contains g then (c.find? (·.1 == g)).map (·.2) else none
  have hpick : ∀ {f i}, pick f = some i → f ∈ group := by
    intro f i h
    simp only [pick] at h
    split at h
    · next hm => simpa using hm
    · cases h
  have each : ∀ f ∈ group, ∃ i d ps q, pick f = some i ∧ p.defOf f = some d ∧ d.params = some ps ∧ ps[i]? = some q ∧
      callsOK ⟨p, ord, pick, q.1, decide (q.2 = .int)⟩ ⟨[q.1], [], [], []⟩ d.body = true := by
    intro f hf
    have := ht f hf
    unfold shrinksBy at this
    simp only at this
    split at this
    · next i d hi hd =>
      split at this
      · next ps hps =>
        split at this
        · next q hq => exact ⟨i, d, ps, q, hi, hd, hps, hq, this⟩
        · cases this
      · cases this
    · cases this
  have hsome : ∀ f ∈ group, pick f ≠ none := fun f hf h => by
    obtain ⟨i, _, _, _, hi, _⟩ := each f hf; rw [h] at hi; cases hi
  have key : ∀ N f i, pick f = some i → ∃ d ps, p.defOf f = some d ∧ d.params = some ps ∧ ∀ θ, (compares p f = true → NoFn θ) → ∀ args,
      MemL p (ps.map fun q => substTy θ q.2) args → csize (nth args i) < N → i < args.length → Runs p (.ref f) args (substTy θ d.result) := by
    intro N
    induction N with
    | zero =>
      intro f i hi
      obtain ⟨_, d, ps, _, _, hd, hps, _⟩ := each f (hpick hi)
      exact ⟨d, ps, hd, hps, fun _ _ _ _ h => by omega⟩
    | succ N ih =>
      intro f i hi
      obtain ⟨i', d, ps, q, hi', hd, hps, hq, hcalls⟩ := each f (hpick hi)
      rw [hi] at hi'; cases hi'
      refine ⟨d, ps, hd, hps, fun θ hθ args ha hN hil => ?_⟩
      have hl := memL_len ha
      simp only [List.length_map] at hl
      have hnd : (ps.map (·.1)).Nodup := by
        have hc := (hp.defs f d hd).1
        simp only [checkDef, Bool.and_eq_true, hps, Option.getD_some] at hc
        exact nodupB_iff hc.1.1.1.2
      have hself : SelfOK p ⟨p, ord, pick, q.1, decide (q.2 = .int)⟩ (csize (nth args i)) := by
        intro f' j hj
        obtain ⟨d', ps', h1, h2, h3⟩ := ih f' j hj
        exact ⟨d', ps', h1, h2, fun θ hθ args' ha' hs hj' => h3 θ hθ args' ha' (by omega) hj'⟩
      refine run_ok hp hd hps rfl hself hθ ha ⟨fun x hx => ?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        (recOK_calls d.body hcalls fun r hr => (hg f (hpick hi) d hd r hr).imp (hsome r) id)
      simp only [List.mem_singleton] at hx; subst hx
      have hv := param_val (δ := C.fv) hnd hl (by omega : i < ps.length)
      rw [List.getElem?_map, hq] at hv
      simp only [Option.map_some, Option.getD_some] at hv
      refine ⟨hv, memL_ev ha _ ?_, fun hi' => ?_⟩
      · simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
        exact List.getElem_mem hil
      · obtain ⟨u, hu, hm⟩ := All2.get? ha (i := i) (a := substTy θ q.2) (by rw [List.getElem?_map, hq]; rfl)
        have hq2 : q.2 = .int := by simpa using hi'
        rw [hq2] at hm
        obtain ⟨n, rfl⟩ := mem_int.1 hm
        exact ⟨n, by simp [nth, List.getD_eq_getElem?_getD, hu]⟩
  intro f hf d hd θ hθ
  obtain ⟨i, d', ps, q, hi, hd', hps, hq, _⟩ := each f hf
  rw [hd] at hd'; cases hd'
  simp only [hps]
  intro args ha
  obtain ⟨d', ps', hd', hps', hrun⟩ := key (csize (nth args i) + 1) f i hi
  rw [hd] at hd'; cases hd'
  rw [hps] at hps'; cases hps'
  refine hrun θ hθ args ha (Nat.lt_succ_self _) ?_
  have hl := memL_len ha
  rw [List.getElem?_eq_some_iff] at hq
  obtain ⟨hq, _⟩ := hq
  simp only [List.length_map] at hl; omega

theorem mem_groupOf {f : String} (h : groupOf p f ≠ []) : f ∈ groupOf p f := by
  unfold groupOf at h ⊢
  simp only at h ⊢
  split
  · next hc => rw [ite_eq_left hc] at h; exact absurd rfl h
  · simp

theorem ready_ok {ord} (hp : ProgOK p ord) {done : List String} (hdone : ∀ f ∈ done, DefOK p f) {f : String} (h : ready p done f = true) : DefOK p f := by
  unfold ready at h
  simp only [List.all_eq_true] at h
  by_cases he : groupOf p f = []
  · rw [he] at h
    have := h f (by simp)
    split at this
    · next d hd => exact plain_ok hp hd fun r hr => hdone r (by simpa using (List.all_eq_true.1 this) r hr)
    · cases this
  · have hne : (groupOf p f).isEmpty = false := by simpa using he
    simp only [hne, Bool.false_eq_true, ite_false] at h
    have hf := mem_groupOf he
    have hd : ∃ d, p.defOf f = some d := by
      have := h f hf
      split at this
      · next d hd => exact ⟨d, hd⟩
      · cases this
    obtain ⟨d, hd⟩ := hd
    refine group_ok hp he (hp.defs f d hd).2 (fun g hg d hd r hr => ?_) f hf
    have := h g hg
    simp only [hd, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
    exact (this r hr).imp id (hdone r)

theorem peel_ok {ord} (hp : ProgOK p ord) : ∀ g done todo, peel p g done todo = true → (∀ f ∈ done, DefOK p f) → ∀ f ∈ todo, DefOK p f
  | _, _, [], _, _ => by simp
  | 0, _, _ :: _, h, _ => by simp [peel] at h
  | g + 1, done, t :: ts, h, hdone => by
    simp only [peel, Bool.and_eq_true] at h
    generalize ht : t :: ts = todo at h
    intro f hf
    have hready : ∀ f ∈ todo.filter (ready p done), DefOK p f := fun f hf => ready_ok hp hdone (List.mem_filter.1 hf).2
    by_cases hr : f ∈ todo.filter (ready p done)
    · exact hready f hr
    · refine peel_ok hp g _ _ h.2 (fun x hx => ?_) f (List.mem_filter.2 ⟨hf, by rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hc; exact hr (List.contains_iff_mem.1 hc)⟩)
      rcases List.mem_append.1 hx with hx | hx
      · exact hready x hx
      · exact hdone x hx

/-- **Every definition of an accepted program is total and well typed.** -/
theorem defs_ok {ord} (h : checkProg p ord = true) (f : String) : DefOK p f := by
  have hp := progOK_of h
  intro d hd
  have hf := defOf_spec hd
  simp only [checkProg, Bool.and_eq_true] at h
  exact peel_ok hp _ _ _ h.2 (by simp) f (List.mem_map.2 ⟨d, hf.1, hf.2⟩) d hd

theorem substTy_none (t : Ty) : substTy (fun _ => none) t = t := by
  refine Ty.rec (motive_1 := fun t => substTy (fun _ => none) t = t) (motive_2 := fun ts => substTyL (fun _ => none) ts = ts) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t <;> intros <;> simp_all [substTy, substTyL]

/-- The values of the variables in scope have the types in scope. -/
def Typed (p : Prog) (vs : TVars) (ρ : String → C) : Prop := ClE ρ ∧ ∀ x T, tyOf vs x = some T → Mem p T (ρ x)

theorem typed_cx {vs : TVars} {ρ : String → C} (h : Typed p vs ρ) :
    Cx p (noGroup p) bot ⟨p, vs, [], false⟩ (fun _ => none) ρ nothing :=
  ⟨rfl, rfl, h.1, fun x T hx => by rw [substTy_none]; exact h.2 x T hx, by simp, knows_nothing⟩

/-- A term checked at the top level evaluates to a member of its type. -/
theorem check_ok {ord} (hp : checkProg p ord = true) {vs : TVars} {t : Term} {T : Ty} (h : check ⟨p, vs, [], false⟩ t T = true) {ρ : String → C} (hρ : Typed p vs ρ) :
    ∃ v, Evals p.sem (tr [] ρ t) v ∧ Mem p T v := by
  have hp' := progOK_of hp
  simp only [check, Bool.and_eq_true] at h
  have := (tc_ok hp'.datas hp'.sigs self_none _).check h.2 (typed_cx hρ) (recOK_refs t fun r _ => defs_ok hp r)
  rwa [substTy_none] at this

theorem synth_ok {ord} (hp : checkProg p ord = true) {vs : TVars} {t : Term} {T : Ty} (h : synth ⟨p, vs, [], false⟩ t = some T) {ρ : String → C} (hρ : Typed p vs ρ) :
    ∃ v, Evals p.sem (tr [] ρ t) v ∧ Mem p T v := by
  have hp' := progOK_of hp
  unfold synth at h
  split at h
  · have := (tc_ok hp'.datas hp'.sigs self_none _).synth h (typed_cx hρ) (recOK_refs t fun r _ => defs_ok hp r)
    rwa [substTy_none] at this
  · cases h

end TsProof
