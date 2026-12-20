/-
**The type checker is sound.** A term it accepts evaluates to a value of the
type it reports. Together with the termination check this makes every accepted
definition total: there is no stuck term and no infinite run.

Recursion is handled by `RecOK`: every call of the function being checked is
on a smaller value of one fixed parameter, so the claim may be assumed for it.
-/
import TsProof.Mem
namespace TsProof
variable {p : Prog}

/-! ### Sizes and calls -/

mutual
def csize : C → Nat
  | .ctor _ _ as => csizeL as + 1
  | _ => 1
def csizeL : List C → Nat
  | [] => 0
  | a :: as => csize a + csizeL as
end

theorem csize_mem {a : C} {as : List C} (h : a ∈ as) : csize a ≤ csizeL as := by
  induction as with
  | nil => cases h
  | cons b as ih => cases h with
    | head => simp [csizeL]
    | tail _ h => have := ih h; simp only [csizeL]; omega

/-- A call with these values ends in a member of `r`. -/
def Runs (p : Prog) (f : C) (args : List C) (r : Ty) : Prop := ∃ b w, callee p.sem f args = some b ∧ Evals p.sem b w ∧ Mem p r w

def NoFn (θ : String → Option Ty) : Prop := ∀ n t, θ n = some t → hasFn t = false

/-- A definition does what its signature says, for all types put for its type parameters. -/
def DefOK (p : Prog) (f : String) : Prop := ∀ d, p.defOf f = some d → ∀ θ, (compares p f = true → NoFn θ) →
  match d.params with
  | none => ∃ w, Evals p.sem (.ref f) w ∧ Mem p (substTy θ d.result) w
  | some ps => ∀ args, MemL p (ps.map fun q => substTy θ q.2) args → Runs p (.ref f) args (substTy θ d.result)

/-- The same for calls whose argument `i` is smaller than `N`. There are none when `N` is zero. -/
def SelfOK (p : Prog) (f : String) (i N : Nat) : Prop := N = 0 ∨ ∃ d ps, p.defOf f = some d ∧ d.params = some ps ∧
  ∀ θ, (compares p f = true → NoFn θ) → ∀ args, MemL p (ps.map fun q => substTy θ q.2) args → csize (nth args i) < N → i < args.length →
    Runs p (.ref f) args (substTy θ d.result)

def alias (S : String → Prop) : Term → Prop
  | .var y => S y
  | _ => False

mutual
/-- The references of a term are to good definitions, except calls of `self` on something small. -/
def RecOK (G : String → Prop) (self : String) (i : Nat) (same small : String → Prop) : Term → Prop
  | .var _ | .int _ | .bool _ | .str _ => True
  | .ref f => G f
  | .ctor _ _ as => RecOKL G self i same small as
  | .lam ps b => RecOK G self i (fun x => x ∉ ps.map (·.1) ∧ same x) (fun x => x ∉ ps.map (·.1) ∧ small x) b
  | .app (.ref g) as => (G g ∨ (g = self ∧ ∃ x, as[i]? = some (.var x) ∧ small x)) ∧ RecOKL G self i same small as
  | .app f as => RecOK G self i same small f ∧ RecOKL G self i same small as
  | .prim _ as => RecOKL G self i same small as
  | .ite c a b => RecOK G self i same small c ∧ RecOK G self i same small a ∧ RecOK G self i same small b
  | .mtch s hdr bs => RecOK G self i same small s ∧ RecOKB G self i same small (alias (fun x => same x ∨ small x) s) hdr bs
  | .lett x _ v b => RecOK G self i same small v ∧
      RecOK G self i (fun y => (y = x ∧ alias same v) ∨ (y ≠ x ∧ same y)) (fun y => (y = x ∧ alias small v) ∨ (y ≠ x ∧ small y)) b
def RecOKL (G : String → Prop) (self : String) (i : Nat) (same small : String → Prop) : List Term → Prop
  | [] => True
  | t :: ts => RecOK G self i same small t ∧ RecOKL G self i same small ts
def RecOKB (G : String → Prop) (self : String) (i : Nat) (same small : String → Prop) (part : Prop) : List (String × List (String × String)) → List Term → Prop
  | h :: hs, t :: ts => RecOK G self i (fun x => x ∉ h.2.map (·.2) ∧ same x) (fun x => (x ∈ h.2.map (·.2) ∧ part) ∨ (x ∉ h.2.map (·.2) ∧ small x)) t ∧
      RecOKB G self i same small part hs ts
  | _, _ => True
end

/-! ### Lookup -/

theorem find_zip {α} {env : List (String × α)} {x : String} : {xs : List String} → {es : List α} → xs.length = es.length →
    ((xs.zip es ++ env).find? (·.1 == x)).map (·.2) = match idx x xs with
      | some i => es[i]?
      | none => (env.find? (·.1 == x)).map (·.2)
  | [], [], _ => rfl
  | y :: ys, e :: es, h => by
    have ih := find_zip (env := env) (x := x) (xs := ys) (es := es) (by simpa using h)
    simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, idx] at ih ⊢
    by_cases hx : x = y
    · subst hx; simp
    · have : (y == x) = false := by simpa using Ne.symm hx
      simp only [this, hx, ite_false, ih]
      cases idx x ys <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem zip_fst_snd {α} (ps : List (String × α)) : (ps.map (·.1)).zip (ps.map (·.2)) = ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih => simp [ih]

theorem tyOf_bind {vs : TVars} {ps : TVars} {x : String} : tyOf (ps.reverse ++ vs) x = match idx x (ps.map (·.1)).reverse with
    | some i => (ps.map (·.2)).reverse[i]?
    | none => tyOf vs x := by
  unfold tyOf
  have : ps.reverse = (ps.map (·.1)).reverse.zip (ps.map (·.2)).reverse := by
    rw [← zip_rev (by simp), zip_fst_snd]
  rw [this, find_zip (by simp)]

theorem All2.get? {α β} {R : α → β → Prop} : {as : List α} → {bs : List β} → All2 R as bs → ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b
  | a :: as, b :: bs, h, 0, x, e => by simp at e; subst e; exact ⟨b, by simp, h.1⟩
  | a :: as, b :: bs, h, i + 1, x, e => by simpa using All2.get? h.2 (by simpa using e)
  | [], [], _, i, x, e => by simp at e
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem All2.rev {α β} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) : All2 R as.reverse bs.reverse := by
  have app : ∀ {a : List α} {b : List β} {c : List α} {d : List β}, All2 R a b → All2 R c d → All2 R (a ++ c) (b ++ d) := by
    intro a
    induction a with
    | nil => intro b c d h1 h2; cases b with
      | nil => exact h2
      | cons => exact h1.elim
    | cons x xs ih => intro b c d h1 h2; cases b with
      | nil => exact h1.elim
      | cons y ys => exact ⟨h1.1, ih h1.2 h2⟩
  induction as generalizing bs with
  | nil => cases bs with
    | nil => trivial
    | cons => exact h.elim
  | cons a as ih => cases bs with
    | nil => exact h.elim
    | cons b bs => simp only [List.reverse_cons]; exact app (ih h.2) ⟨h.1, trivial⟩

/-- The values of the variables in scope have the types in scope. -/
def TyE (p : Prog) (vs : TVars) (θ : String → Option Ty) (δ : String → C) : Prop := ∀ x U, tyOf vs x = some U → Mem p (substTy θ U) (δ x)

theorem TyE.bind {vs ps : TVars} {θ δ} {us : List C} (h : TyE p vs θ δ) (hu : MemL p (ps.map fun q => substTy θ q.2) us) :
    TyE p (ps.reverse ++ vs) θ (upd (ps.map (·.1)).reverse (nth us.reverse) δ) := by
  intro x U hx
  rw [tyOf_bind] at hx
  unfold upd
  cases hi : idx x (ps.map (·.1)).reverse with
  | none => rw [hi] at hx; exact h x U hx
  | some i =>
    rw [hi] at hx
    have hr := All2.rev hu
    have e : (ps.map fun q => substTy θ q.2).reverse[i]? = some (substTy θ U) := by
      have : (ps.map fun q => substTy θ q.2) = (ps.map (·.2)).map (substTy θ) := by simp [List.map_map, Function.comp_def]
      rw [this, ← List.map_reverse, List.getElem?_map]
      simp only at hx
      rw [hx]; rfl
    obtain ⟨b, hb, hm⟩ := hr.get? e
    simpa [nth, List.getD_eq_getElem?_getD, hb] using hm

theorem upd_out {ns : List String} {τ δ} {x : String} (h : x ∉ ns) : upd ns τ δ x = δ x := by simp [upd, idx_none.2 h]

/-! ### Substituting types -/

mutual
theorem subst_comp {θ b : String → Option Ty} {tv : List String} (hb : ∀ n ∈ tv, b n ≠ none) : (t : Ty) → wfTy p tv t = true →
    substTy θ (substTy b t) = substTy (fun n => (b n).map (substTy θ)) t := by
  intro t h
  cases t with
  | int | bool | str | never => rfl
  | tvar n =>
    have := hb n (by simpa [wfTy] using h)
    simp only [substTy]
    cases hn : b n with
    | none => exact absurd hn this
    | some t => simp
  | data n as => simp only [wfTy, Bool.and_eq_true] at h; simp only [substTy]; rw [substL_comp hb as h.2]
  | fn ps r => simp only [wfTy, Bool.and_eq_true] at h; simp only [substTy]; rw [substL_comp hb ps h.1, subst_comp hb r h.2]
theorem substL_comp {θ b : String → Option Ty} {tv : List String} (hb : ∀ n ∈ tv, b n ≠ none) : (ts : List Ty) → wfTyL p tv ts = true →
    substTyL θ (substTyL b ts) = substTyL (fun n => (b n).map (substTy θ)) ts := by
  intro ts h
  cases ts with
  | nil => rfl
  | cons t ts => simp only [wfTyL, Bool.and_eq_true] at h; simp only [substTyL]; rw [subst_comp hb t h.1, substL_comp hb ts h.2]
end

mutual
theorem subst_congr {a b : String → Option Ty} {tv : List String} (h : ∀ n ∈ tv, a n = b n) : (t : Ty) → wfTy p tv t = true → substTy a t = substTy b t := by
  intro t ht
  cases t with
  | int | bool | str | never => rfl
  | tvar n => simp only [substTy]; rw [h n (by simpa [wfTy] using ht)]
  | data n as => simp only [wfTy, Bool.and_eq_true] at ht; simp only [substTy]; rw [substL_congr h as ht.2]
  | fn ps r => simp only [wfTy, Bool.and_eq_true] at ht; simp only [substTy]; rw [substL_congr h ps ht.1, subst_congr h r ht.2]
theorem substL_congr {a b : String → Option Ty} {tv : List String} (h : ∀ n ∈ tv, a n = b n) : (ts : List Ty) → wfTyL p tv ts = true → substTyL a ts = substTyL b ts := by
  intro ts ht
  cases ts with
  | nil => rfl
  | cons t ts => simp only [wfTyL, Bool.and_eq_true] at ht; simp only [substTyL]; rw [subst_congr h t ht.1, substL_congr h ts ht.2]
end

mutual
/-- A type that mentions no parameter is not changed. -/
theorem subst_closed {a b : String → Option Ty} {tv : List String} : (t : Ty) → wfTy p tv t = true → mentions tv t = false → substTy a t = substTy b t := by
  intro t ht hm
  cases t with
  | int | bool | str | never => rfl
  | tvar n => simp only [wfTy] at ht; simp only [mentions] at hm; rw [ht] at hm; cases hm
  | data n as => simp only [wfTy, Bool.and_eq_true] at ht; simp only [substTy]; rw [substL_closed as ht.2 (by simpa [mentions] using hm)]
  | fn ps r =>
    simp only [wfTy, Bool.and_eq_true] at ht
    simp only [mentions, Bool.or_eq_false_iff] at hm
    simp only [substTy]; rw [substL_closed ps ht.1 hm.1, subst_closed r ht.2 hm.2]
theorem substL_closed {a b : String → Option Ty} {tv : List String} : (ts : List Ty) → wfTyL p tv ts = true → mentionsL tv ts = false → substTyL a ts = substTyL b ts := by
  intro ts ht hm
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [wfTyL, Bool.and_eq_true] at ht
    simp only [mentionsL, Bool.or_eq_false_iff] at hm
    simp only [substTyL]; rw [subst_closed t ht.1 hm.1, substL_closed ts ht.2 hm.2]
end

mutual
theorem subst_novar {a : String → Option Ty} : (t : Ty) → hasTvar t = false → substTy a t = t := by
  intro t h
  cases t with
  | int | bool | str | never => rfl
  | tvar n => simp [hasTvar] at h
  | data n as => simp only [substTy]; rw [substL_novar as (by simpa [hasTvar] using h)]
  | fn ps r => simp only [hasTvar, Bool.or_eq_false_iff] at h; simp only [substTy]; rw [substL_novar ps h.1, subst_novar r h.2]
theorem substL_novar {a : String → Option Ty} : (ts : List Ty) → hasTvarL ts = false → substTyL a ts = ts := by
  intro ts h
  cases ts with
  | nil => rfl
  | cons t ts => simp only [hasTvarL, Bool.or_eq_false_iff] at h; simp only [substTyL]; rw [subst_novar t h.1, substL_novar ts h.2]
end

theorem substTyL_map (b) (ts : List Ty) : substTyL b ts = ts.map (substTy b) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [substTyL, ih]

/-- Fields of an instance. -/
theorem ctorFields_inst (hp : p.Datas) {d : Data} (hd : d ∈ p.allDatas) {k : Ctor} (hk : k ∈ d.ctors) (θ : String → Option Ty) (args : List Ty) :
    (ctorFields d k args).map (fun f => (f.1, substTy θ f.2)) = ctorFields d k (args.map (substTy θ)) := by
  unfold ctorFields
  rw [List.map_map]
  apply List.map_congr_left
  intro f hf
  simp only [Function.comp, Prod.mk.injEq, true_and]
  rw [subst_comp (p := p) (tv := d.tparams) ?_ _ (hp.wf d hd k hk f hf)]
  · congr 1
    funext n
    unfold bindOf
    cases idx n d.tparams with
    | none => rfl
    | some i =>
      simp only [Option.map_some, List.getElem?_map]
      cases args[i]? <;> rfl
  · intro n hn
    obtain ⟨i, hi⟩ := idx_some_mem hn
    simp [bindOf, hi]

/-! ### Evaluation helpers -/

theorem evalsL_all2 {P : Sem} {es vs : List C} : EvalsL P es vs ↔ All2 (Evals P) es vs := by
  induction es generalizing vs with
  | nil => rw [evalsL_nil]; cases vs <;> simp [All2]
  | cons e es ih =>
    rw [evalsL_cons]
    constructor
    · rintro ⟨u, us, rfl, h1, h2⟩; exact ⟨h1, ih.1 h2⟩
    · intro h; cases vs with
      | nil => exact h.elim
      | cons v vs => exact ⟨v, vs, rfl, h.1, ih.2 h.2⟩

theorem evals_app {P : Sem} {f g b w : C} {es vs : List C} (h1 : Evals P f g) (h2 : EvalsL P es vs) (h3 : callee P g vs = some b) (h4 : Evals P b w) :
    Evals P (.app f es) w := by
  obtain ⟨_, h1⟩ := h1; obtain ⟨_, h2⟩ := h2; obtain ⟨_, h4⟩ := h4
  exact ⟨_, .app h1 h2 h3 h4⟩

theorem join_sound (hp : p.Datas) {a b c : Ty} (h : join a b = some c) (θ : String → Option Ty) {v : C} :
    (Mem p (substTy θ a) v → Mem p (substTy θ c) v) ∧ (Mem p (substTy θ b) v → Mem p (substTy θ c) v) := by
  unfold join at h
  split at h
  · next hab => cases h; exact ⟨fun hv => hv.sub hp (assign_inst θ _ _ hab), id⟩
  · split at h
    · next hba => cases h; exact ⟨id, fun hv => hv.sub hp (assign_inst θ _ _ hba)⟩
    · cases h

theorem nodupB_iff {l : List String} : nodupB l = true → l.Nodup := by
  induction l with
  | nil => intro _; exact .nil
  | cons x l ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, ih h.2⟩

theorem tyOf_nodup {l : TVars} (hn : (l.map (·.1)).Nodup) {n T} (h : (n, T) ∈ l) : tyOf l n = some T := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    have hn := List.nodup_cons.1 (by simpa using hn : (q.1 :: l.map (·.1)).Nodup)
    cases h with
    | head => simp [tyOf]
    | tail _ h =>
      have : q.1 ≠ n := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      have := ih hn.2 h
      unfold tyOf at this ⊢
      simp only [List.find?_cons]
      have hq : (q.1 == n) = false := by simpa using ‹q.1 ≠ n›
      rw [hq]; exact this

theorem tyOf_mem {l : TVars} {n T} (h : tyOf l n = some T) : (n, T) ∈ l := by
  unfold tyOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  have := List.mem_of_find?_eq_some hq
  have e := List.find?_some hq
  simp only [beq_iff_eq] at e
  subst e; exact this

/-- **Constructors.** Fields with the right names and types make a member of the data type. -/
theorem ctor_mem (hp : p.Datas) {n : String} {d : Data} {k : Ctor} {args : List Ty} {ns : List String} {as : List Term} {δ : String → C}
    (hd : p.dataOf n = some d) (hk : k ∈ d.ctors) (hl : ns.length = as.length) (hs : sortNames ns = sortNames (k.fields.map (·.1)))
    (h : ∀ q ∈ ns.zip as, ∃ T v, (q.1, T) ∈ ctorFields d k args ∧ Evals p.sem (tr [] δ q.2) v ∧ Mem p T v) :
    ∃ v, Evals p.sem (tr [] δ (.ctor k.tag ns as)) v ∧ Mem p (.data n args) v := by
  have hvs : ∀ (ns : List String) (as : List Term), ns.length = as.length → (∀ q ∈ ns.zip as, ∃ T v, (q.1, T) ∈ ctorFields d k args ∧ Evals p.sem (tr [] δ q.2) v ∧ Mem p T v) →
      ∃ vs : List C, All2 (Evals p.sem) (trL [] δ as) vs ∧ ns.length = vs.length ∧ ∀ q ∈ ns.zip vs, ∃ T, (q.1, T) ∈ ctorFields d k args ∧ Mem p T q.2 := by
    intro ns
    induction ns with
    | nil => intro as hl _; cases as with
      | nil => exact ⟨[], trivial, rfl, by simp⟩
      | cons => simp at hl
    | cons x ns ih => intro as hl h; cases as with
      | nil => simp at hl
      | cons a as =>
        obtain ⟨T, v, h1, h2, h3⟩ := h (x, a) (by simp)
        obtain ⟨vs, e1, e2, e3⟩ := ih as (by simpa using hl) fun q hq => h q (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hq)
        refine ⟨v :: vs, ⟨h2, e1⟩, by simp [e2], ?_⟩
        intro q hq
        simp only [List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨T, h1, h3⟩
        · exact e3 q hq
  obtain ⟨vs, e1, e2, e3⟩ := hvs ns as hl h
  obtain ⟨s1, s2⟩ := e1.sort ns
  have hnames : (sortF (ns.zip (trL [] δ as))).map (·.1) = (sortF (ctorFields d k args)).map (·.1) := by
    rw [← sortNames_eq, List.map_fst_zip (by simp [trL_eq_map, hl]), hs, ← sortNames_eq]
    congr 1
    simp [ctorFields, List.map_map, Function.comp_def]
  refine ⟨.ctor k.tag ((sortF (ctorFields d k args)).map (·.1)) ((sortF (ns.zip vs)).map (·.2)), ?_, (mem_data hp).2 ⟨d, k, _, hd, hk, rfl, ?_⟩⟩
  · simp only [tr]
    rw [hnames]
    obtain ⟨_, hev⟩ := evalsL_all2.2 s2
    refine ⟨_, .ctor ⟨d, dataOf_mem hd, k, hk, rfl, ?_⟩ ?_ hev⟩
    · rw [← sortNames_eq]; simp [ctorFields, List.map_map, Function.comp_def]
    · rw [← hnames]; simp
  · have hn : ((ctorFields d k args).map (·.1)).Nodup := by
      have := hp.fields d (dataOf_mem hd) k hk
      simpa [ctorFields, List.map_map, Function.comp_def] using this
    have hnn : (sortF (ctorFields d k args)).map (·.1) = (sortF (ns.zip vs)).map (·.1) := by rw [← hnames, s1]
    have m1 : ∀ q ∈ sortF (ctorFields d k args), q ∈ ctorFields d k args := fun q hq => mem_sortF.1 hq
    have m2 : ∀ q ∈ sortF (ns.zip vs), q ∈ ns.zip vs := fun q hq => mem_sortF.1 hq
    generalize sortF (ctorFields d k args) = l1 at hnn m1
    generalize sortF (ns.zip vs) = l2 at hnn m2
    clear hnames s1 s2
    induction l1 generalizing l2 with
    | nil => cases l2 with
      | nil => trivial
      | cons => simp at hnn
    | cons a l1 ih => cases l2 with
      | nil => simp at hnn
      | cons b l2 =>
        simp only [List.map_cons, List.cons.injEq] at hnn
        refine ⟨?_, ih (fun q hq => m1 q (List.mem_cons_of_mem _ hq)) l2 hnn.2 fun q hq => m2 q (List.mem_cons_of_mem _ hq)⟩
        obtain ⟨T, hT, hm⟩ := e3 b (m2 b (by simp))
        have h1 := tyOf_nodup hn (m1 a (by simp))
        have h2 := tyOf_nodup hn hT
        rw [hnn.1, h2] at h1
        cases h1; exact hm

end TsProof
