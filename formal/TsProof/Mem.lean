/-
What types mean: `Mem p T v` says the value `v` belongs to the closed type `T`.
A function belongs to `(ps) => r` when every call with members of `ps` ends
with a member of `r`. Data types are the finite values built from their
constructors.

Membership in a function type is defined from membership in the types inside
it, so the definition goes by how deeply function types are nested. The
equations `mem_fn` and `mem_data` are all that is used later.
-/
import TsProof.Types
import TsProof.NormOk
namespace TsProof

mutual
/-- How deeply function types are nested. -/
def fnD : Ty → Nat
  | .fn ps r => max (fnDL ps) (fnD r) + 1
  | .data _ as => fnDL as
  | _ => 0
def fnDL : List Ty → Nat
  | [] => 0
  | t :: ts => max (fnD t) (fnDL ts)
end

mutual
/-- Membership, given membership in function types. -/
inductive DMem (p : Prog) (F : Ty → C → Prop) : Ty → C → Prop
  | int (i) : DMem p F .int (.int i)
  | bool (b) : DMem p F .bool (.bool b)
  | str (s) : DMem p F .str (.str s)
  | num (s) : DMem p F .num (.num s)
  | data {n args d k vs} : p.dataOf n = some d → k ∈ d.ctors → DMemL p F ((sortF (ctorFields d k args)).map (·.2)) vs →
      DMem p F (.data n args) (.ctor k.tag ((sortF (ctorFields d k args)).map (·.1)) vs)
  | fn {ps r v} : F (.fn ps r) v → DMem p F (.fn ps r) v
inductive DMemL (p : Prog) (F : Ty → C → Prop) : List Ty → List C → Prop
  | nil : DMemL p F [] []
  | cons {t v ts vs} : DMem p F t v → DMemL p F ts vs → DMemL p F (t :: ts) (v :: vs)
end

/-- Membership in function types nested at most `k` deep. -/
def FM (p : Prog) : Nat → Ty → C → Prop
  | k + 1, .fn ps r, v => FnV p.sem v ∧ ∀ args, DMemL p (FM p k) ps args →
      ∃ b w, callee p.sem v args = some b ∧ Evals p.sem b w ∧ DMem p (FM p k) r w
  | _, _, _ => False

def Mem (p : Prog) (t : Ty) (v : C) : Prop := DMem p (FM p (fnD t)) t v
def MemL (p : Prog) (ts : List Ty) (vs : List C) : Prop := All2 (Mem p) ts vs

/-- What membership needs of a program. All of it is checked by `checkData`. -/
structure Prog.Datas (p : Prog) : Prop where
  plain : ∀ d ∈ p.allDatas, ∀ k ∈ d.ctors, ∀ f ∈ k.fields, hasFn f.2 = false
  wf : ∀ d ∈ p.allDatas, ∀ k ∈ d.ctors, ∀ f ∈ k.fields, wfTy p d.tparams f.2 = true
  tags : ∀ d ∈ p.allDatas, (d.ctors.map (·.tag)).Nodup
  tagged : ∀ d ∈ p.allDatas, d.ctors.length = 1 ∨ ∀ k ∈ d.ctors, k.tag ≠ ""
  fields : ∀ d ∈ p.allDatas, ∀ k ∈ d.ctors, (k.fields.map (·.1)).Nodup
  incl : ∀ d ∈ p.allDatas, ∀ n ∈ d.includes, ∃ e, p.dataOf n = some e ∧ e.tparams = [] ∧
    ∀ k ∈ e.ctors, ∃ m ∈ d.ctors, m.tag = k.tag ∧ sortF m.fields = sortF k.fields

variable {p : Prog}

theorem dataOf_mem {n d} (h : p.dataOf n = some d) : d ∈ p.allDatas := List.mem_of_find?_eq_some h

theorem dmemL_iff {F} {ts vs} : DMemL p F ts vs ↔ All2 (DMem p F) ts vs := by
  induction ts generalizing vs with
  | nil => cases vs with
    | nil => exact ⟨fun _ => trivial, fun _ => .nil⟩
    | cons => exact ⟨fun h => by (cases h), fun h => h.elim⟩
  | cons t ts ih => cases vs with
    | nil => exact ⟨fun h => by (cases h), fun h => h.elim⟩
    | cons v vs => exact ⟨fun h => by cases h with | cons h1 h2 => exact ⟨h1, ih.1 h2⟩, fun h => .cons h.1 (ih.2 h.2)⟩

theorem fnDL_le {ts : List Ty} {k : Nat} : fnDL ts ≤ k ↔ ∀ t ∈ ts, fnD t ≤ k := by
  induction ts with
  | nil => simp [fnDL]
  | cons t ts ih => simp [fnDL, Nat.max_le, ih]

mutual
theorem fnD_subst {b : String → Option Ty} {k : Nat} (hb : ∀ n t, b n = some t → fnD t ≤ k) : (t : Ty) → hasFn t = false → fnD (substTy b t) ≤ k := by
  intro t h
  cases t with
  | int | bool | str | num | never => simp [substTy, fnD]
  | tvar n =>
    simp only [substTy]
    cases hn : b n with
    | none => simp [fnD]
    | some t => simpa using hb n t hn
  | data n as => simp only [substTy, fnD]; exact fnDL_subst hb as (by simpa [hasFn] using h)
  | fn ps r => simp [hasFn] at h
theorem fnDL_subst {b : String → Option Ty} {k : Nat} (hb : ∀ n t, b n = some t → fnD t ≤ k) : (ts : List Ty) → hasFnL ts = false → fnDL (substTyL b ts) ≤ k := by
  intro ts h
  cases ts with
  | nil => simp [substTyL, fnDL]
  | cons t ts =>
    simp only [hasFnL, Bool.or_eq_false_iff] at h
    simp only [substTyL, fnDL, Nat.max_le]
    exact ⟨fnD_subst hb t h.1, fnDL_subst hb ts h.2⟩
end

theorem bindOf_le {tps args n t k} (h : bindOf tps args n = some t) (ha : fnDL args ≤ k) : fnD t ≤ k := by
  unfold bindOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨i, _, rfl⟩ := h
  cases hi : args[i]? with
  | none => simp [fnD]
  | some t => simpa using fnDL_le.1 ha t (List.mem_of_getElem? hi)

/-- The types of a constructor's fields, in canonical order. -/
theorem sorted_fields {d : Data} {k : Ctor} {args : List Ty} : sortF (ctorFields d k args) = (sortF k.fields).map fun f => (f.1, substTy (bindOf d.tparams args) f.2) :=
  sortF_map (substTy (bindOf d.tparams args)) k.fields

theorem sortNames_eq {α} (l : List (String × α)) : sortNames (l.map (·.1)) = (sortF l).map (·.1) := by
  have : (l.map (·.1)).map (fun n => (n, ())) = l.map fun p => (p.1, (fun _ => ()) p.2) := by simp [List.map_map, Function.comp_def]
  unfold sortNames
  rw [this, sortF_map (fun _ => ()) l]
  simp [List.map_map, Function.comp_def]

theorem field_depth (hp : p.Datas) {n d k args m} (hd : p.dataOf n = some d) (hk : k ∈ d.ctors) (ha : fnDL args ≤ m) :
    ∀ t ∈ (sortF (ctorFields d k args)).map (·.2), fnD t ≤ m := by
  intro t ht
  rw [sorted_fields, List.map_map] at ht
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht
  exact fnD_subst (fun n t h => bindOf_le h ha) _ (hp.plain d (dataOf_mem hd) k hk f (mem_sortF.1 hf))

mutual
theorem dmem_congr (hp : p.Datas) {F G : Ty → C → Prop} {m : Nat} (h : ∀ ps r v, fnD (.fn ps r) ≤ m → F (.fn ps r) v → G (.fn ps r) v) : {t : Ty} → {v : C} → DMem p F t v → (fnD t ≤ m → DMem p G t v)
  | _, _, .int i => fun _ => .int i
  | _, _, .bool i => fun _ => .bool i
  | _, _, .str i => fun _ => .str i
  | _, _, .num i => fun _ => .num i
  | _, _, .data hd hk hv => fun ht => .data hd hk (dmemL_congr hp h hv (field_depth hp hd hk (by simpa [fnD] using ht)))
  | _, _, .fn hf => fun ht => .fn (h _ _ _ ht hf)
theorem dmemL_congr (hp : p.Datas) {F G : Ty → C → Prop} {m : Nat} (h : ∀ ps r v, fnD (.fn ps r) ≤ m → F (.fn ps r) v → G (.fn ps r) v) : {ts : List Ty} → {vs : List C} → DMemL p F ts vs → ((∀ t ∈ ts, fnD t ≤ m) → DMemL p G ts vs)
  | _, _, .nil => fun _ => .nil
  | _, _, .cons h1 h2 => fun ht => .cons (dmem_congr hp h h1 (ht _ (by simp))) (dmemL_congr hp h h2 fun t hm => ht t (List.mem_cons_of_mem _ hm))
end

theorem fm_step (hp : p.Datas) : ∀ k, (∀ ps r v, fnD (.fn ps r) ≤ k → (FM p k (.fn ps r) v ↔ FM p (k + 1) (.fn ps r) v))
  | 0 => fun ps r v h => by simp [fnD] at h
  | k + 1 => fun ps r v h => by
    have ih := fm_step hp k
    simp only [fnD, Nat.add_le_add_iff_right, Nat.max_le] at h
    have hps := fnDL_le.1 h.1
    unfold FM
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun args ha => ?_⟩
      obtain ⟨b, w, e1, e2, e3⟩ := h2 args (dmemL_congr hp (fun ps r v h => (ih ps r v h).2) ha hps)
      exact ⟨b, w, e1, e2, dmem_congr hp (fun ps r v h => (ih ps r v h).1) e3 h.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun args ha => ?_⟩
      obtain ⟨b, w, e1, e2, e3⟩ := h2 args (dmemL_congr hp (fun ps r v h => (ih ps r v h).1) ha hps)
      exact ⟨b, w, e1, e2, dmem_congr hp (fun ps r v h => (ih ps r v h).2) e3 h.2⟩

theorem mem_at (hp : p.Datas) {t : Ty} {v : C} {k : Nat} (h : fnD t ≤ k) : DMem p (FM p k) t v ↔ Mem p t v := by
  have : ∀ j, DMem p (FM p (fnD t + j)) t v ↔ Mem p t v := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      constructor
      · exact fun hm => dmem_congr hp (m := fnD t) (fun ps r v h => (fm_step hp (fnD t + j) ps r v (by omega)).2) hm (Nat.le_refl _)
      · exact fun hm => dmem_congr hp (m := fnD t) (fun ps r v h => (fm_step hp (fnD t + j) ps r v (by omega)).1) hm (Nat.le_refl _)
  have e : k = fnD t + (k - fnD t) := by omega
  rw [e]; exact this _

theorem memL_at (hp : p.Datas) {ts : List Ty} {vs : List C} {k : Nat} (h : ∀ t ∈ ts, fnD t ≤ k) : DMemL p (FM p k) ts vs ↔ MemL p ts vs := by
  rw [dmemL_iff]
  induction ts generalizing vs with
  | nil => cases vs <;> exact Iff.rfl
  | cons t ts ih => cases vs with
    | nil => exact Iff.rfl
    | cons v vs =>
      have h1 := mem_at hp (v := v) (h t (by simp))
      have h2 := ih (vs := vs) fun t hm => h t (List.mem_cons_of_mem _ hm)
      exact ⟨fun h => ⟨h1.1 h.1, h2.1 h.2⟩, fun h => ⟨h1.2 h.1, h2.2 h.2⟩⟩

/-- **Functions.** -/
theorem mem_fn (hp : p.Datas) {ps r v} : Mem p (.fn ps r) v ↔ FnV p.sem v ∧ ∀ args, MemL p ps args →
    ∃ b w, callee p.sem v args = some b ∧ Evals p.sem b w ∧ Mem p r w := by
  have h1 : ∀ t ∈ ps, fnD t ≤ max (fnDL ps) (fnD r) := fnDL_le.1 (Nat.le_max_left _ _)
  have h2 : fnD r ≤ max (fnDL ps) (fnD r) := Nat.le_max_right _ _
  have e : Mem p (.fn ps r) v ↔ FM p (max (fnDL ps) (fnD r) + 1) (.fn ps r) v := by
    unfold Mem; simp only [fnD]
    exact ⟨fun h => by cases h; assumption, .fn⟩
  rw [e, FM]
  refine and_congr_right fun _ => ⟨fun h args ha => ?_, fun h args ha => ?_⟩
  · obtain ⟨b, w, e1, e2, e3⟩ := h args ((memL_at hp h1).2 ha)
    exact ⟨b, w, e1, e2, (mem_at hp h2).1 e3⟩
  · obtain ⟨b, w, e1, e2, e3⟩ := h args ((memL_at hp h1).1 ha)
    exact ⟨b, w, e1, e2, (mem_at hp h2).2 e3⟩

/-- **Data.** -/
theorem mem_data (hp : p.Datas) {n args v} : Mem p (.data n args) v ↔ ∃ d k vs, p.dataOf n = some d ∧ k ∈ d.ctors ∧
    v = .ctor k.tag ((sortF (ctorFields d k args)).map (·.1)) vs ∧ MemL p ((sortF (ctorFields d k args)).map (·.2)) vs := by
  constructor
  · intro h
    cases h with
    | data hd hk hv => exact ⟨_, _, _, hd, hk, rfl, (memL_at hp (field_depth hp hd hk (by simp [fnD]))).1 hv⟩
  · rintro ⟨d, k, vs, hd, hk, rfl, hv⟩
    exact .data hd hk ((memL_at hp (field_depth hp hd hk (by simp [fnD]))).2 hv)

theorem mem_int {v} : Mem p .int v ↔ ∃ i, v = .int i := ⟨fun h => by cases h; exact ⟨_, rfl⟩, fun ⟨i, h⟩ => h ▸ .int i⟩
theorem mem_bool {v} : Mem p .bool v ↔ ∃ i, v = .bool i := ⟨fun h => by cases h; exact ⟨_, rfl⟩, fun ⟨i, h⟩ => h ▸ .bool i⟩
theorem mem_str {v} : Mem p .str v ↔ ∃ i, v = .str i := ⟨fun h => by cases h; exact ⟨_, rfl⟩, fun ⟨i, h⟩ => h ▸ .str i⟩
theorem mem_num {v} : Mem p .num v ↔ ∃ i, v = .num i := ⟨fun h => by cases h; exact ⟨_, rfl⟩, fun ⟨i, h⟩ => h ▸ .num i⟩
theorem not_mem_never {v} : ¬ Mem p .never v := fun h => by cases h
theorem not_mem_tvar {v n} : ¬ Mem p (.tvar n) v := fun h => by cases h

mutual
theorem dmem_val {k : Nat} : {t : Ty} → {v : C} → DMem p (FM p k) t v → Ev p.sem v v 0 ∧ Cl 0 v
  | _, _, .int i => ⟨.int i, trivial⟩
  | _, _, .bool i => ⟨.bool i, trivial⟩
  | _, _, .str i => ⟨.str i, trivial⟩
  | _, _, .num i => ⟨.num i, trivial⟩
  | _, _, .data (d := d) (k := c) hd hk hv => by
    have h := dmemL_val hv
    refine ⟨.ctor ⟨d, dataOf_mem hd, c, hk, rfl, ?_⟩ (by simp [h.2.2.symm]) h.1, h.2.1⟩
    rw [sortNames_eq, sorted_fields]; simp [List.map_map, Function.comp_def]
  | _, _, .fn hf => by
    cases k with
    | zero => exact hf.elim
    | succ k => unfold FM at hf; exact ⟨hf.1.ev, hf.1.1⟩
theorem dmemL_val {k : Nat} : {ts : List Ty} → {vs : List C} → DMemL p (FM p k) ts vs → EvL p.sem vs vs 0 ∧ ClL 0 vs ∧ ts.length = vs.length
  | _, _, .nil => ⟨.nil, trivial, rfl⟩
  | _, _, .cons h1 h2 =>
    have a := dmem_val h1
    have b := dmemL_val h2
    ⟨.cons (k₁ := 0) (k₂ := 0) a.1 b.1, ⟨a.2, b.2.1⟩, by simp [b.2.2]⟩
end

theorem Mem.val {t v} (h : Mem p t v) : Ev p.sem v v 0 ∧ Cl 0 v := dmem_val h
theorem MemL.val {ts vs} (h : MemL p ts vs) : EvL p.sem vs vs 0 ∧ ClL 0 vs := by
  induction ts generalizing vs with
  | nil => cases vs with
    | nil => exact ⟨.nil, trivial⟩
    | cons => exact h.elim
  | cons t ts ih => cases vs with
    | nil => exact h.elim
    | cons v vs => exact ⟨.cons (k₁ := 0) (k₂ := 0) h.1.val.1 (ih h.2).1, h.1.val.2, (ih h.2).2⟩

mutual
/-- What refines a member is a member. -/
theorem dmem_up {k : Nat} (ih : ∀ j, j < k → ∀ t v w, DMem p (FM p j) t v → VLe p.sem v w → DMem p (FM p j) t w) :
    {t : Ty} → {v : C} → DMem p (FM p k) t v → ∀ w, VLe p.sem v w → DMem p (FM p k) t w
  | _, _, .int i => fun w h => by rw [h.int]; exact .int i
  | _, _, .bool i => fun w h => by rw [h.bool]; exact .bool i
  | _, _, .str i => fun w h => by
    cases h 0 with
    | str => exact .str i
    | fn h => rcases h.fns.1.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h
  | _, _, .num i => fun w h => by
    cases h 0 with
    | num => exact .num i
    | fn h => rcases h.fns.1.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h
  | _, _, .data hd hk hv => fun w h => by
    obtain ⟨bs, rfl, hb⟩ := h.ctor_inv
    exact .data hd hk (dmemL_up ih hv _ hb)
  | _, _, .fn hf => fun w h => by
    cases k with
    | zero => exact hf.elim
    | succ k =>
      unfold FM at hf
      have hr := fun n => FR_iff.1 (VR.toFR (h n) hf.1)
      refine .fn ?_
      unfold FM
      refine ⟨(hr 0).2.1, fun args ha => ?_⟩
      obtain ⟨b, u, e1, e2, e3⟩ := hf.2 args ha
      have hv := dmemL_val ha
      have hrf := hv.1.refl hv.2.1
      obtain ⟨b', e1', _⟩ := (hr 1).2.2 0 (by omega) args args (hrf 0) b e1
      have hle : Le p.sem b b' := fun n => by
        obtain ⟨b'', e, h'⟩ := (hr (n + 1)).2.2 n (by omega) args args (hrf n) b e1
        rw [e1'] at e; cases e; exact h'
      obtain ⟨_, e2⟩ := e2
      obtain ⟨u', j, e2', hu⟩ := hle.ev e2
      exact ⟨b', u', e1', ⟨j, e2'⟩, ih k (by omega) _ _ _ e3 hu⟩
theorem dmemL_up {k : Nat} (ih : ∀ j, j < k → ∀ t v w, DMem p (FM p j) t v → VLe p.sem v w → DMem p (FM p j) t w) :
    {ts : List Ty} → {vs : List C} → DMemL p (FM p k) ts vs → ∀ ws, VLeL p.sem vs ws → DMemL p (FM p k) ts ws
  | _, _, .nil => fun w h => by cases h 0; exact .nil
  | _, _, .cons h1 h2 => fun w h => by
    obtain ⟨b, bs, rfl, hb, hbs⟩ := h.cons_inv
    exact .cons (dmem_up ih h1 _ hb) (dmemL_up ih h2 _ hbs)
end

theorem Mem.up {t v w} (h : Mem p t v) (hl : VLe p.sem v w) : Mem p t w := by
  have : ∀ k t v w, DMem p (FM p k) t v → VLe p.sem v w → DMem p (FM p k) t w := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih => exact fun t v w h hl => dmem_up ih h w hl
  exact this _ _ _ _ h hl

/-! ### Subtyping -/

mutual
theorem subst_congr {a b : String → Option Ty} {tv : List String} (h : ∀ n ∈ tv, a n = b n) : (t : Ty) → wfTy p tv t = true → substTy a t = substTy b t := by
  intro t ht
  cases t with
  | int | bool | str | num | never => rfl
  | tvar n => simp only [substTy]; rw [h n (by simpa [wfTy] using ht)]
  | data n as => simp only [wfTy, Bool.and_eq_true] at ht; simp only [substTy]; rw [substL_congr h as ht.2]
  | fn ps r => simp only [wfTy, Bool.and_eq_true] at ht; simp only [substTy]; rw [substL_congr h ps ht.1, subst_congr h r ht.2]
theorem substL_congr {a b : String → Option Ty} {tv : List String} (h : ∀ n ∈ tv, a n = b n) : (ts : List Ty) → wfTyL p tv ts = true → substTyL a ts = substTyL b ts := by
  intro ts ht
  cases ts with
  | nil => rfl
  | cons t ts => simp only [wfTyL, Bool.and_eq_true] at ht; simp only [substTyL]; rw [subst_congr h t ht.1, substL_congr h ts ht.2]
end


theorem assignL_iff {as bs : List Ty} : assignL p as bs = true ↔ All2 (fun a b => assignable p a b = true) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [assignL, All2]
  | cons a as ih => cases bs with
    | nil => simp [assignL, All2]
    | cons b bs => simp [assignL, All2, ih]

mutual
theorem assign_refl : (t : Ty) → assignable p t t = true := by
  intro t
  cases t with
  | int | bool | str | num | never | tvar => simp [assignable]
  | data n as => simp [assignable, assignL_refl as]
  | fn ps r => simp [assignable, assignL_refl ps, assign_refl r]
theorem assignL_refl : (ts : List Ty) → assignL p ts ts = true := by
  intro ts
  cases ts with
  | nil => simp [assignL]
  | cons t ts => simp [assignL, assign_refl t, assignL_refl ts]
end

mutual
/-- Subtyping is kept by putting types for parameters, related ones if functions are not involved. -/
theorem assign_mono {b c : String → Option Ty} (h : ∀ n, assignable p ((b n).getD (.tvar n)) ((c n).getD (.tvar n)) = true) :
    (t : Ty) → hasFn t = false → assignable p (substTy b t) (substTy c t) = true := by
  intro t ht
  cases t with
  | int | bool | str | num | never => simp [substTy, assignable]
  | tvar n => exact h n
  | data n as => simp only [substTy, assignable, beq_self_eq_true, ite_true]; exact assignL_mono h as (by simpa [hasFn] using ht)
  | fn ps r => simp [hasFn] at ht
theorem assignL_mono {b c : String → Option Ty} (h : ∀ n, assignable p ((b n).getD (.tvar n)) ((c n).getD (.tvar n)) = true) :
    (ts : List Ty) → hasFnL ts = false → assignL p (substTyL b ts) (substTyL c ts) = true := by
  intro ts ht
  cases ts with
  | nil => simp [substTyL, assignL]
  | cons t ts =>
    simp only [hasFnL, Bool.or_eq_false_iff] at ht
    simp only [substTyL, assignL, Bool.and_eq_true]
    exact ⟨assign_mono h t ht.1, assignL_mono h ts ht.2⟩
end

theorem assign_inst (θ : String → Option Ty) (a b : Ty) (h : assignable p a b = true) : assignable p (substTy θ a) (substTy θ b) = true := by
  refine assignable.induct (motive1 := fun a b => assignable p a b = true → assignable p (substTy θ a) (substTy θ b) = true)
    (motive2 := fun as bs => assignL p as bs = true → assignL p (substTyL θ as) (substTyL θ bs) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b h
  all_goals intros
  all_goals simp_all [assignable, assignL, substTy, substTyL, assign_refl]

theorem bindOf_asg {tps as bs} (h : All2 (fun a b => assignable p a b = true) as bs) (n : String) :
    assignable p ((bindOf tps as n).getD (.tvar n)) ((bindOf tps bs n).getD (.tvar n)) = true := by
  unfold bindOf
  cases idx n tps with
  | none => simp [assignable]
  | some i =>
    simp only [Option.map_some, Option.getD_some]
    induction as generalizing bs i with
    | nil => cases bs with
      | nil => simp [assignable]
      | cons => exact h.elim
    | cons a as ih => cases bs with
      | nil => exact h.elim
      | cons b bs =>
        cases i with
        | zero => simpa using h.1
        | succ i => simpa using ih h.2 i

theorem All2.map2 {α β γ} {R : β → γ → Prop} {f : α → β} {g : α → γ} {l : List α} (h : ∀ a ∈ l, R (f a) (g a)) : All2 R (l.map f) (l.map g) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a (by simp), ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

section
set_option linter.unusedSectionVars false
variable (hp : p.Datas) {k : Nat}
  (ih : ∀ j, j < k → ∀ a b v, assignable p a b = true → fnD a ≤ j → fnD b ≤ j → Mem p a v → Mem p b v)
include hp ih
mutual
theorem sub_step : {a : Ty} → {v : C} → DMem p (FM p k) a v → ∀ b, assignable p a b = true → fnD a ≤ k → fnD b ≤ k → Mem p b v
  | _, _, .int i => fun b h _ _ => by cases b <;> simp [assignable] at h; exact .int i
  | _, _, .bool i => fun b h _ _ => by cases b <;> simp [assignable] at h; exact .bool i
  | _, _, .str i => fun b h _ _ => by cases b <;> simp [assignable] at h; exact .str i
  | _, _, .num i => fun b h _ _ => by cases b <;> simp [assignable] at h; exact .num i
  | _, _, .data (n := n) (args := as) (d := d) (k := c) hd hk hv => fun b h ha hb => by
    cases b <;> simp only [assignable, Bool.false_eq_true] at h
    next m bs =>
    split at h
    case isFalse =>
      -- a union that contains this one
      unfold incl at h
      split at h
      · next d' hd' =>
        have hd'' := dataOf_mem hd'
        obtain ⟨e, he, htp, hcs⟩ := hp.incl d' hd'' n (by simpa using h)
        rw [hd] at he; cases he
        obtain ⟨c', hc', htag, hfs⟩ := hcs c hk
        have hwf := hp.wf d (dataOf_mem hd) c hk
        have e1 : sortF (ctorFields d' c' bs) = sortF (ctorFields d c as) := by
          rw [sorted_fields, sorted_fields, hfs]
          refine List.map_congr_left fun f hf => ?_
          rw [subst_congr (p := p) (tv := []) (b := bindOf d.tparams as) (by simp) f.2 (htp ▸ hwf f (mem_sortF.1 hf))]
        refine (mem_data hp).2 ⟨d', c', _, hd', hc', by rw [htag, e1], ?_⟩
        rw [e1]
        exact (memL_at hp (field_depth hp hd hk (by simpa [fnD] using ha))).1 hv
      · cases h
    next hnm =>
    obtain rfl : n = m := by simpa using hnm
    simp only [fnD] at ha hb
    have hf := dataOf_mem hd
    refine (mem_data hp).2 ⟨d, c, _, hd, hk, by simp [sorted_fields, List.map_map, Function.comp_def]; rfl, ?_⟩
    refine sub_stepL hv _ ?_ (field_depth hp hd hk ha) (field_depth hp hd hk hb)
    simp only [sorted_fields, List.map_map]
    exact All2.map2 fun f hm => assign_mono (bindOf_asg (assignL_iff.1 h)) _ (hp.plain d hf c hk f (mem_sortF.1 hm))
  | _, _, .fn (ps := ps) (r := r) (v := v) hf => fun b h ha hb => by
    have hm : Mem p (.fn ps r) v := (mem_at hp ha).1 (.fn hf)
    cases b <;> simp [assignable] at h
    next qs s =>
    simp only [fnD] at ha hb
    rw [mem_fn hp] at hm ⊢
    refine ⟨hm.1, fun args hargs => ?_⟩
    have hps : MemL p ps args := by
      have h1 := assignL_iff.1 h.1
      have h2 : ∀ t ∈ ps, fnD t ≤ k - 1 := fnDL_le.1 (by omega)
      have h3 : ∀ t ∈ qs, fnD t ≤ k - 1 := fnDL_le.1 (by omega)
      have hk : k - 1 < k := by omega
      clear hm h hf ha hb
      induction qs generalizing ps args with
      | nil => cases ps with
        | nil => exact hargs
        | cons => exact h1.elim
      | cons q qs ih' => cases ps with
        | nil => exact h1.elim
        | cons t ps => cases args with
          | nil => exact hargs.elim
          | cons a args =>
            exact ⟨ih (k - 1) hk _ _ _ h1.1 (h3 q (by simp)) (h2 t (by simp)) hargs.1,
              ih' ps args hargs.2 h1.2 (fun t hm => h2 t (List.mem_cons_of_mem _ hm)) (fun t hm => h3 t (List.mem_cons_of_mem _ hm))⟩
    obtain ⟨b, w, e1, e2, e3⟩ := hm.2 args hps
    exact ⟨b, w, e1, e2, ih (k - 1) (by omega) _ _ _ h.2 (by omega) (by omega) e3⟩
theorem sub_stepL : {as : List Ty} → {vs : List C} → DMemL p (FM p k) as vs → ∀ bs, All2 (fun a b => assignable p a b = true) as bs →
    (∀ t ∈ as, fnD t ≤ k) → (∀ t ∈ bs, fnD t ≤ k) → MemL p bs vs
  | _, _, .nil => fun bs h _ _ => by cases bs with
    | nil => trivial
    | cons => exact h.elim
  | _, _, .cons h1 h2 => fun bs h ha hb => by
    cases bs with
    | nil => exact h.elim
    | cons b bs =>
      exact ⟨sub_step h1 b h.1 (ha _ (by simp)) (hb _ (by simp)),
        sub_stepL h2 bs h.2 (fun t hm => ha t (List.mem_cons_of_mem _ hm)) (fun t hm => hb t (List.mem_cons_of_mem _ hm))⟩
end
end

/-- **Subtyping is inclusion.** -/
theorem Mem.sub (hp : p.Datas) {a b v} (h : assignable p a b = true) (hv : Mem p a v) : Mem p b v := by
  have : ∀ k a b v, assignable p a b = true → fnD a ≤ k → fnD b ≤ k → Mem p a v → Mem p b v := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih => exact fun a b v h ha hb hv => sub_step hp ih ((mem_at hp ha).2 hv) b h ha hb
  exact this _ a b v h (Nat.le_max_left _ (fnD b)) (Nat.le_max_right _ _) hv

/-! ### Equality -/

mutual
theorem hasFn_subst {b : String → Option Ty} (hb : ∀ n t, b n = some t → hasFn t = false) : (t : Ty) → hasFn t = false → hasFn (substTy b t) = false := by
  intro t h
  cases t with
  | int | bool | str | num | never => rfl
  | tvar n =>
    simp only [substTy]
    cases hn : b n with
    | none => rfl
    | some t => exact hb n t hn
  | data n as => simp only [substTy, hasFn]; exact hasFnL_subst hb as (by simpa [hasFn] using h)
  | fn ps r => simp [hasFn] at h
theorem hasFnL_subst {b : String → Option Ty} (hb : ∀ n t, b n = some t → hasFn t = false) : (ts : List Ty) → hasFnL ts = false → hasFnL (substTyL b ts) = false := by
  intro ts h
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [hasFnL, Bool.or_eq_false_iff] at h
    simp only [substTyL, hasFnL, Bool.or_eq_false_iff]
    exact ⟨hasFn_subst hb t h.1, hasFnL_subst hb ts h.2⟩
end


mutual
/-- Values of a type without functions can be compared. -/
theorem veq_total (hp : p.Datas) {F G : Ty → C → Prop} : {t : Ty} → {v : C} → DMem p F t v → ∀ w, DMem p G t w → hasFn t = false → ∃ b, veq v w = some b
  | _, _, .int i => fun w h _ => by cases h; exact ⟨_, rfl⟩
  | _, _, .bool i => fun w h _ => by cases h; exact ⟨_, rfl⟩
  | _, _, .str i => fun w h _ => by cases h; exact ⟨_, rfl⟩
  | _, _, .num i => fun w h _ => by cases h; exact ⟨_, rfl⟩
  | _, _, .fn _ => fun _ _ h => by simp [hasFn] at h
  | _, _, .data (args := args) (d := d) (k := k) hd hk hv => fun w h ht => by
    cases h with
    | data hd' hk' hv' =>
      rw [hd] at hd'; cases hd'
      next k' ws =>
      simp only [veq]
      by_cases hkk : k.tag = k'.tag
      · have : k = k' := by
          have hn := hp.tags d (dataOf_mem hd)
          clear hv hv'
          generalize d.ctors = l at hk hk' hn
          induction l with
          | nil => cases hk
          | cons x l ih =>
            simp only [List.map_cons, List.nodup_cons] at hn
            cases hk with
            | head => cases hk' with
              | head => rfl
              | tail _ h => exact absurd (hkk ▸ List.mem_map_of_mem h) hn.1
            | tail _ h => cases hk' with
              | head => exact absurd (hkk ▸ List.mem_map_of_mem h) hn.1
              | tail _ h' => exact ih h h' hn.2
        subst this
        simp only [ite_true]
        refine veqL_total hp hv _ hv' fun t hm => ?_
        rw [sorted_fields, List.map_map] at hm
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
        refine hasFn_subst (fun n t h => ?_) _ (hp.plain d (dataOf_mem hd) k hk f (mem_sortF.1 hf))
        unfold bindOf at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨i, _, rfl⟩ := h
        cases hi : args[i]? with
        | none => rfl
        | some t =>
          have : ∀ l : List Ty, hasFnL l = false → ∀ t ∈ l, hasFn t = false := by
            intro l; induction l with
            | nil => simp
            | cons a l ih => intro h t hm; simp only [hasFnL, Bool.or_eq_false_iff] at h; cases hm with
              | head => exact h.1
              | tail _ hm => exact ih h.2 t hm
          exact this args (by simpa [hasFn] using ht) t (List.mem_of_getElem? hi)
      · exact ⟨false, by simp [hkk]⟩
theorem veqL_total (hp : p.Datas) {F G : Ty → C → Prop} : {ts : List Ty} → {vs : List C} → DMemL p F ts vs → ∀ ws, DMemL p G ts ws → (∀ t ∈ ts, hasFn t = false) → ∃ b, veqL vs ws = some b
  | _, _, .nil => fun w h _ => by cases h; exact ⟨_, rfl⟩
  | _, _, .cons h1 h2 => fun w h ht => by
    cases h with
    | cons h1' h2' =>
      obtain ⟨a, e1⟩ := veq_total hp h1 _ h1' (ht _ (by simp))
      obtain ⟨b, e2⟩ := veqL_total hp h2 _ h2' fun t hm => ht t (List.mem_cons_of_mem _ hm)
      exact ⟨a && b, by simp [veqL, e1, e2]⟩
end

end TsProof
