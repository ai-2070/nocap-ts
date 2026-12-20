/-
Binding: fresh names, environments, and fields. These are the facts behind the
normalizer's treatment of functions, calls and matches.
-/
import TsProof.Ops
import Std.Data.String.ToNat
namespace TsProof
variable {P : Sem} {ρ δ : String → C}

/-! ### Lists related element by element -/

def All2 {α β} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ All2 R as bs
  | _, _ => False

theorem All2.length {α β} {R : α → β → Prop} : {as : List α} → {bs : List β} → All2 R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [All2.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem All2.imp {α β} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : {as : List α} → {bs : List β} → All2 R as bs → All2 S as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h' => ⟨h _ _ h'.1, All2.imp h h'.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem All2.trans {α β γ} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T a c) :
    {as : List α} → {bs : List β} → {cs : List γ} → All2 R as bs → All2 S bs cs → All2 T as cs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨h _ _ _ h1.1 h2.1, All2.trans h h1.2 h2.2⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim

theorem All2.get {R : C → C → Prop} : {as bs : List C} → All2 R as bs → ∀ i, i < as.length → R (nth as i) (nth bs i)
  | _ :: _, _ :: _, h, 0, _ => by simpa [nth] using h.1
  | _ :: _, _ :: _, h, i + 1, hi => by simpa [nth] using All2.get h.2 i (by simpa using hi)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem VLeL.all2 {vs ws : List C} (h : VLeL P vs ws) : All2 (VLe P) vs ws := by
  induction vs generalizing ws with
  | nil => cases h 0; trivial
  | cons v vs ih => obtain ⟨b, bs, rfl, h1, h2⟩ := h.cons_inv; exact ⟨h1, ih h2⟩
theorem All2.vleL {vs ws : List C} (h : All2 (VLe P) vs ws) : VLeL P vs ws := by
  induction vs generalizing ws with
  | nil => cases ws with
    | nil => exact fun _ => .nil
    | cons => exact h.elim
  | cons v vs ih => cases ws with
    | nil => exact h.elim
    | cons w ws => exact fun n => .cons (h.1 n) (ih h.2 n)

/-- Values refine the terms they come from. -/
theorem EvalsL.from {es vs : List C} (h : EvalsL P es vs) (hc : ClL 0 es) : All2 (Le P) vs es := by
  induction es generalizing vs with
  | nil => rw [evalsL_nil] at h; subst h; trivial
  | cons e es ih =>
    obtain ⟨u, us, rfl, ⟨_, h1⟩, h2⟩ := evalsL_cons.1 h
    exact ⟨Le.from_val h1 hc.1, ih h2 hc.2⟩

theorem All2.leL {as bs : List C} (h : All2 (Le P) as bs) : LeL P as bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact LeL.nil
    | cons => exact h.elim
  | cons a as ih => cases bs with
    | nil => exact h.elim
    | cons b bs => exact LeL.cons h.1 (ih h.2)

/-- Sorting two related lists by the same names keeps them related. -/
theorem All2.sort {R : C → C → Prop} {as bs : List C} (h : All2 R as bs) (ns : List String) :
    (sortF (ns.zip as)).map (·.1) = (sortF (ns.zip bs)).map (·.1) ∧ All2 R ((sortF (ns.zip as)).map (·.2)) ((sortF (ns.zip bs)).map (·.2)) := by
  let S : String × C → String × C → Prop := fun p q => p.1 = q.1 ∧ R p.2 q.2
  have hi : ∀ {p q : String × C} {l m : List (String × C)}, S p q → All2 S l m → All2 S (insF p l) (insF q m) := by
    intro p q l
    induction l with
    | nil => intro m h1 h2; cases m with
      | nil => exact ⟨h1, trivial⟩
      | cons => exact h2.elim
    | cons x l ih => intro m h1 h2; cases m with
      | nil => exact h2.elim
      | cons y m =>
        simp only [insF, ← h1.1, ← h2.1.1]
        split
        · exact ⟨h1, h2⟩
        · exact ⟨h2.1, ih h1 h2.2⟩
  have hz : ∀ {as bs : List C}, All2 R as bs → All2 S (sortF (ns.zip as)) (sortF (ns.zip bs)) := by
    induction ns with
    | nil => intros; trivial
    | cons n ns ih =>
      intro as bs h
      cases as with
      | nil => cases bs with
        | nil => trivial
        | cons => exact h.elim
      | cons a as => cases bs with
        | nil => exact h.elim
        | cons b bs => exact hi ⟨rfl, h.1⟩ (ih h.2)
  have hm : ∀ {l m : List (String × C)}, All2 S l m → l.map (·.1) = m.map (·.1) ∧ All2 R (l.map (·.2)) (m.map (·.2)) := by
    intro l
    induction l with
    | nil => intro m h; cases m with
      | nil => exact ⟨rfl, trivial⟩
      | cons => exact h.elim
    | cons x l ih => intro m h; cases m with
      | nil => exact h.elim
      | cons y m => have := ih h.2; exact ⟨by simp [h.1.1, this.1], h.1.2, this.2⟩
  exact hm (hz h)

/-! ### Fresh names -/

theorem quote_split : {b c : List Char} → {r s : List Char} → '\'' ∉ b → '\'' ∉ c → b ++ '\'' :: r = c ++ '\'' :: s → r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], d :: ds, _, _, _, hc, h => by simp at h; exact absurd h.1 fun e => hc (List.mem_cons.2 (.inl e))
  | d :: ds, [], _, _, hb, _, h => by simp at h; exact absurd h.1 fun e => hb (List.mem_cons.2 (.inl e.symm))
  | d :: ds, e :: es, _, _, hb, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact quote_split (fun hm => hb (List.mem_cons_of_mem _ hm)) (fun hm => hc (List.mem_cons_of_mem _ hm)) h.2

theorem mkName_inj {b c : List Char} {n m : Nat} (hb : '\'' ∉ b) (hc : '\'' ∉ c) (h : mkName b n = mkName c m) : n = m := by
  have := quote_split hb hc (String.ofList_injective h)
  exact Nat.repr_injective (String.toList_inj.1 this)

theorem base_quote (x : String) : '\'' ∉ base x := by
  unfold base
  intro h
  have : ∀ l : List Char, '\'' ∈ l.takeWhile (· != '\'') → False := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.takeWhile_cons]
      split
      · next hc =>
        intro hm
        cases hm with
        | head => simp at hc
        | tail _ hm => exact ih hm
      · simp
  exact this _ h

/-- Every name in use is in scope, or was made earlier. -/
def Old (scope : List String) (A : String → Prop) (st : St) : Prop :=
  ∀ x, A x → x ∈ scope ∨ ∃ b n, x = mkName b n ∧ n ≤ st.fresh ∧ '\'' ∉ b

theorem Old.mono {scope A st st'} (h : Old scope A st) (hs : st.fresh ≤ st'.fresh) : Old scope A st' := by
  intro x hx
  rcases h x hx with h | ⟨b, n, h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨b, n, h1, by omega, h3⟩

theorem freshNum_spec {scope b} : {g n k : Nat} → freshNum scope b g n = some k → n < k ∧ mkName b k ∉ scope
  | 0, _, _, h => by simp [freshNum] at h
  | g + 1, n, k, h => by
    simp only [freshNum] at h
    split at h
    · have := freshNum_spec h; exact ⟨by omega, this.2⟩
    · next hc => cases h; exact ⟨by omega, by simpa using hc⟩

theorem freshAll_spec {scope} : {xs : List String} → {st st' : St} → {ys : List String} → {A : String → Prop} →
    freshAll scope xs st = .ok ys st' → Old scope A st →
    ys.length = xs.length ∧ ys.Nodup ∧ (∀ y ∈ ys, ¬ A y) ∧ st.fresh ≤ st'.fresh ∧ Old scope (fun x => x ∈ ys ∨ A x) st'
  | [], st, st', ys, A, h, ho => by
    simp only [freshAll, pure] at h
    cases h
    exact ⟨rfl, .nil, by simp, Nat.le_refl _, by simpa using ho⟩
  | x :: xs, st, st', ys, A, h, ho => by
    simp only [freshAll, bind, freshName] at h
    cases hn : freshNum scope (base x) (scope.length + 1) st.fresh with
    | none => simp [hn] at h
    | some n =>
      simp only [hn] at h
      obtain ⟨h1, h2⟩ := freshNum_spec hn
      have hA : ¬ A (mkName (base x) n) := by
        intro ha
        rcases ho _ ha with h3 | ⟨b, m, h3, h4, h5⟩
        · exact h2 h3
        · have := mkName_inj (base_quote x) h5 h3; omega
      have ho' : Old scope (fun y => y = mkName (base x) n ∨ A y) { st with fresh := n } := by
        rintro y (rfl | hy)
        · exact .inr ⟨_, _, rfl, Nat.le_refl _, base_quote x⟩
        · exact (ho.mono (st' := { st with fresh := n }) (by simp; omega)) y hy
      cases hr : freshAll scope xs { st with fresh := n } with
      | stuck => simp [hr] at h
      | oof => simp [hr] at h
      | ok zs st2 =>
        simp only [hr, pure] at h
        cases h
        obtain ⟨i1, i2, i3, i4, i5⟩ := freshAll_spec hr ho'
        refine ⟨by simp [i1], List.nodup_cons.2 ⟨fun hm => (i3 _ hm) (.inl rfl), i2⟩, ?_, by simp at i4; omega, ?_⟩
        · intro y hy
          cases hy with
          | head => exact hA
          | tail _ hy => exact fun ha => i3 y hy (.inr ha)
        · intro y hy
          apply i5 y
          rcases hy with hy | hy
          · cases hy with
            | head => exact .inr (.inl rfl)
            | tail _ hy => exact .inl hy
          · exact .inr (.inr hy)

/-! ### Environments -/

theorem get_zip {env : Env} {x : String} : {xs : List String} → {es : List Term} → xs.length = es.length →
    Env.get (xs.zip es ++ env) x = match idx x xs with
      | some i => es[i]?
      | none => env.get x
  | [], [], _ => rfl
  | y :: ys, e :: es, h => by
    have ih := get_zip (env := env) (x := x) (xs := ys) (es := es) (by simpa using h)
    simp only [Env.get, List.zip_cons_cons, List.cons_append, List.find?_cons, idx] at ih ⊢
    by_cases hx : x = y
    · subst hx; simp
    · have : (y == x) = false := by simpa using Ne.symm hx
      simp only [this, hx, ite_false, ih]
      cases idx x ys <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem zip_rev {α β} : {xs : List α} → {es : List β} → xs.length = es.length → (xs.zip es).reverse = xs.reverse.zip es.reverse
  | [], [], _ => rfl
  | x :: xs, e :: es, h => by
    have ih := zip_rev (xs := xs) (es := es) (by simpa using h)
    simp only [List.zip_cons_cons, List.reverse_cons, ih]
    rw [List.zip_append (by simpa using h)]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem get_bindEnv {env : Env} {x : String} {xs : List String} {es : List Term} (h : xs.length = es.length) :
    Env.get (bindEnv xs es env) x = match idx x xs.reverse with
      | some i => es.reverse[i]?
      | none => env.get x := by
  unfold bindEnv
  rw [zip_rev h, get_zip (by simpa using h)]

/-- What the normalizer's environment may mention. -/
def EnvF (env : Env) (A : String → Prop) (x : String) : Prop :=
  match env.get x with
  | some e => FreeIn A e
  | none => A x

/-- What the environment says about `x` refines what `x` stood for. -/
def EnvS (P : Sem) (env : Env) (δ ρ : String → C) (x : String) : Prop :=
  match env.get x with
  | some e => Le P (δ x) (tr [] ρ e)
  | none => Le P (δ x) (ρ x)

theorem idx_some_mem {x : String} {xs : List String} (h : x ∈ xs) : ∃ i, idx x xs = some i := by
  cases hi : idx x xs with
  | some i => exact ⟨i, rfl⟩
  | none => exact absurd h (idx_none.1 hi)

theorem envF_bind {env : Env} {A : String → Prop} {xs es} (hl : xs.length = es.length) (he : FreeInL A es) {x : String}
    (h : x ∈ xs ∨ EnvF env A x) : EnvF (bindEnv xs es env) A x := by
  unfold EnvF
  rw [get_bindEnv hl]
  cases hi : idx x xs.reverse with
  | some i =>
    have := idx_lt hi
    have hlt : i < es.reverse.length := by simpa [hl] using this
    simp only [List.getElem?_eq_getElem hlt]
    exact (freeInL_iff.1 he) _ (by simp)
  | none =>
    rcases h with h | h
    · exact absurd (by simpa using h) (idx_none.1 hi)
    · exact h

theorem nth_rev {vs : List C} {i : Nat} (h : i < vs.length) : nth vs.reverse i = nth vs (vs.length - 1 - i) := by
  unfold nth
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse h]

theorem nth_trL {es : List Term} {i : Nat} (h : i < es.length) : nth (trL [] ρ es) i = tr [] ρ es[i] := by
  simp [nth, trL_eq_map, List.getD_eq_getElem?_getD, h]

theorem envS_bind {env : Env} {xs : List String} {es : List Term} {vs : List C} (hl : xs.length = es.length)
    (hv : All2 (Le P) vs (trL [] ρ es)) {x : String} (h : x ∈ xs ∨ EnvS P env δ ρ x) :
    EnvS P (bindEnv xs es env) (upd xs.reverse (nth vs.reverse) δ) ρ x := by
  have hlv : vs.length = es.length := by have := hv.length; simpa [trL_eq_map] using this
  unfold EnvS upd
  rw [get_bindEnv hl]
  cases hi : idx x xs.reverse with
  | some i =>
    have hlt : i < es.length := by have := idx_lt hi; simpa [hl] using this
    have h2 : i < es.reverse.length := by simpa using hlt
    simp only [List.getElem?_eq_getElem h2, List.getElem_reverse]
    rw [nth_rev (by omega)]
    have := hv.get (vs.length - 1 - i) (by omega)
    rw [nth_trL (by omega)] at this
    simpa [hlv] using this
  | none =>
    rcases h with h | h
    · exact absurd (by simpa using h) (idx_none.1 hi)
    · exact h

theorem idx_nodup : {ys : List String} → ys.Nodup → ∀ i (h : i < ys.length), idx ys[i] ys = some i
  | y :: ys, _, 0, _ => by simp [idx]
  | y :: ys, hn, i + 1, h => by
    have hn' := List.nodup_cons.1 hn
    have hi : i < ys.length := by simpa using h
    have : ys[i] ≠ y := fun e => hn'.1 (e ▸ List.getElem_mem hi)
    simp [idx, this, idx_nodup hn'.2 i hi]

theorem trL_vars {ys : List String} (hn : ys.Nodup) {ws : List C} (hl : ys.length = ws.length) :
    trL [] (upd ys.reverse (nth ws.reverse) ρ) (ys.map .var) = ws := by
  rw [trL_eq_map, List.map_map]
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  have hi : i < ys.length := by simpa using h1
  simp only [List.getElem_map, Function.comp, tr, idx, upd]
  have hr : ys.reverse.Nodup := List.pairwise_reverse.2 (hn.imp Ne.symm)
  have hj : ys.length - 1 - i < ys.reverse.length := by simp; omega
  have h3 := idx_nodup hr (ys.length - 1 - i) hj
  have h4 : ys.reverse[ys.length - 1 - i] = ys[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [h4] at h3
  rw [h3]
  simp only
  rw [nth_rev (by omega)]
  have h5 : ws.length - 1 - (ys.length - 1 - i) = i := by omega
  rw [h5]
  simp [nth, List.getD_eq_getElem?_getD, h2]

/-- Renaming binders to fresh names, for related values. -/
theorem envS_fresh {env : Env} {A : String → Prop} {xs ys : List String} {vs ws : List C}
    (hl : xs.length = ys.length) (hn : ys.Nodup) (hA : ∀ y ∈ ys, ¬ A y) (hws : xs.length = ws.length) (hv : All2 (Le P) vs ws) {x : String}
    (h : x ∈ xs ∨ (EnvF env A x ∧ EnvS P env δ ρ x)) :
    EnvS P (bindEnv xs (ys.map .var) env) (upd xs.reverse (nth vs.reverse) δ) (upd ys.reverse (nth ws.reverse) ρ) x := by
  apply envS_bind (by simpa using hl)
  · rw [trL_vars hn (by omega)]; exact hv
  · refine h.imp id fun ⟨h1, h2⟩ => ?_
    unfold EnvF at h1
    unfold EnvS at h2 ⊢
    split
    · next e he =>
      rw [he] at h1 h2
      simp only at h1 h2
      rwa [tr_upd h1 (by simpa using hA)]
    · next he =>
      rw [he] at h1 h2
      simp only at h1 h2
      have : idx x ys.reverse = none := idx_none.2 fun hm => hA x (by simpa using hm) h1
      simpa [upd, this] using h2

mutual
theorem freeIn_and {A B : String → Prop} : (t : Term) → FreeIn A t → FreeIn B t → FreeIn (fun x => A x ∧ B x) t := by
  intro t h1 h2
  cases t with
  | var => exact ⟨h1, h2⟩
  | ref | int | bool | str | num => trivial
  | ctor _ _ as => exact freeInL_and as h1 h2
  | lam ps b => exact FreeIn.mono (fun x hx => by rcases hx with ⟨h | h, h' | h'⟩ <;> first | exact .inl h | exact .inl h' | exact .inr ⟨h, h'⟩) b (freeIn_and b h1 h2)
  | app f as => exact ⟨freeIn_and f h1.1 h2.1, freeInL_and as h1.2 h2.2⟩
  | prim _ as => exact freeInL_and as h1 h2
  | ite c a b => exact ⟨freeIn_and c h1.1 h2.1, freeIn_and a h1.2.1 h2.2.1, freeIn_and b h1.2.2 h2.2.2⟩
  | mtch s hdr bs => exact ⟨freeIn_and s h1.1 h2.1, freeInB_and hdr bs h1.2 h2.2⟩
  | lett x ty v b => exact ⟨freeIn_and v h1.1 h2.1, FreeIn.mono (fun x hx => by rcases hx with ⟨h | h, h' | h'⟩ <;> first | exact .inl h | exact .inl h' | exact .inr ⟨h, h'⟩) b (freeIn_and b h1.2 h2.2)⟩
theorem freeInL_and {A B : String → Prop} : (ts : List Term) → FreeInL A ts → FreeInL B ts → FreeInL (fun x => A x ∧ B x) ts := by
  intro ts h1 h2
  cases ts with
  | nil => trivial
  | cons t ts => exact ⟨freeIn_and t h1.1 h2.1, freeInL_and ts h1.2 h2.2⟩
theorem freeInB_and {A B : String → Prop} : (hs : List (String × List (String × String))) → (ts : List Term) → FreeInB A hs ts → FreeInB B hs ts → FreeInB (fun x => A x ∧ B x) hs ts := by
  intro hs ts h1 h2
  cases hs with
  | nil => simp [FreeInB]
  | cons h hs =>
    cases ts with
    | nil => simp [FreeInB]
    | cons t ts =>
      exact ⟨FreeIn.mono (fun x hx => by rcases hx with ⟨h | h, h' | h'⟩ <;> first | exact .inl h | exact .inl h' | exact .inr ⟨h, h'⟩) t (freeIn_and t h1.1 h2.1), freeInB_and hs ts h1.2 h2.2⟩
end

/-! ### Fields -/

theorem field_all2 {R : C → C → Prop} {f : String} : {ns : List String} → {as bs : List C} → {a b : C} → All2 R as bs →
    field f ns as = some a → field f ns bs = some b → R a b
  | n :: ns, a :: as, b :: bs, x, y, h, h1, h2 => by
    simp only [field] at h1 h2
    split at h1
    · next hn => rw [ite_eq_left hn] at h2; cases h1; cases h2; exact h.1
    · next hn => rw [ite_eq_right hn] at h2; exact field_all2 h.2 h1 h2
  | [], _, _, _, _, _, h1, _ => by simp [field] at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp [field] at h1
  | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim

theorem fieldsOf_all2 {R : C → C → Prop} {ns : List String} {as bs : List C} (h : All2 R as bs) : {fs : List String} → {us ws : List C} →
    fieldsOf ns as fs = some us → fieldsOf ns bs fs = some ws → All2 R us ws
  | [], us, ws, h1, h2 => by simp [fieldsOf] at h1 h2; subst h1; subst h2; trivial
  | f :: fs, us, ws, h1, h2 => by
    simp only [fieldsOf] at h1 h2
    split at h1
    · next a r e1 e2 =>
      split at h2
      · next b r' e3 e4 => cases h1; cases h2; exact ⟨field_all2 h e1 e3, fieldsOf_all2 h e2 e4⟩
      · cases h2
    · cases h1

theorem fieldT_tr {f : String} : {ns : List String} → {as : List Term} → {e : Term} → fieldT f ns as = some e → field f ns (trL [] ρ as) = some (tr [] ρ e)
  | n :: ns, a :: as, e, h => by
    simp only [fieldT] at h
    simp only [trL, field]
    split at h
    · next hn => cases h; rw [ite_eq_left hn]
    · next hn => rw [ite_eq_right hn]; exact fieldT_tr h
  | [], _, _, h => by simp [fieldT] at h
  | _ :: _, [], _, h => by simp [fieldT] at h

theorem fieldsT_tr {ns : List String} {as : List Term} : {fs : List String} → {es : List Term} → fieldsT ns as fs = some es →
    fieldsOf ns (trL [] ρ as) fs = some (trL [] ρ es) ∧ es.length = fs.length
  | [], es, h => by simp [fieldsT] at h; subst h; exact ⟨rfl, rfl⟩
  | f :: fs, es, h => by
    simp only [fieldsT] at h
    split at h
    · next e1 e2 =>
      cases h
      have := fieldsT_tr e2
      exact ⟨by simp [fieldsOf, fieldT_tr e1, this.1, trL], by simp [this.2]⟩
    · cases h

theorem fieldT_mem {f : String} : {ns : List String} → {as : List Term} → {e : Term} → fieldT f ns as = some e → e ∈ as
  | n :: ns, a :: as, e, h => by
    simp only [fieldT] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (fieldT_mem h)
  | [], _, _, h => by simp [fieldT] at h
  | _ :: _, [], _, h => by simp [fieldT] at h

theorem fieldsT_mem {ns : List String} {as : List Term} : {fs : List String} → {es : List Term} → fieldsT ns as fs = some es → ∀ e ∈ es, e ∈ as
  | [], es, h => by simp [fieldsT] at h; subst h; simp
  | f :: fs, es, h => by
    simp only [fieldsT] at h
    split at h
    · next e1 e2 =>
      cases h
      intro e he
      cases he with
      | head => exact fieldT_mem e1
      | tail _ he => exact fieldsT_mem e2 e he
    · cases h

/-! ### Canonical order -/

theorem str_total (a b : String) : a ≤ b ∨ b ≤ a := Std.le_total

theorem insF_hd {α} {p q : String × α} {l : List (String × α)} (hq : sorted (q.1 :: l.map (·.1)) = true) (hpq : ¬ p.1 ≤ q.1) :
    sorted (q.1 :: (insF p l).map (·.1)) = true := by
  have hqp := (str_total p.1 q.1).resolve_left hpq
  induction l generalizing q with
  | nil => simp [insF, sorted, hqp]
  | cons r l ih =>
    simp only [List.map_cons, sorted, Bool.and_eq_true, decide_eq_true_eq] at hq
    simp only [insF]
    split
    · next h => simp only [List.map_cons, sorted, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hqp, h, hq.2⟩
    · next h =>
      simp only [List.map_cons, sorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hq.1, ih hq.2 h ((str_total p.1 r.1).resolve_left h)⟩

theorem sorted_sortF {α} : (l : List (String × α)) → sorted ((sortF l).map (·.1)) = true
  | [] => rfl
  | p :: ps => by
    have ih := sorted_sortF ps
    simp only [sortF]
    cases h : sortF ps with
    | nil => rfl
    | cons q l =>
      rw [h] at ih
      simp only [insF]
      split
      · next hpq => simp only [List.map_cons, sorted, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hpq, ih⟩
      · next hpq => exact insF_hd ih hpq

theorem sortF_names {α} (h : String → α) (fs : List String) :
    sortF (fs.map fun n => (n, h n)) = (sortNames fs).map fun n => (n, h n) := by
  have hi : ∀ (f : String) (qs : List String), insF (f, h f) (qs.map fun n => (n, h n)) = ((insF (f, ()) (qs.map fun n => (n, ()))).map (·.1)).map fun n => (n, h n) := by
    intro f qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, insF]
      split
      · simp [Function.comp_def]
      · simp [ih]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hb : sortF (fs.map fun n => (n, ())) = (sortNames fs).map fun n => (n, ()) := by
      have : ∀ l : List (String × Unit), l = (l.map (·.1)).map fun n => (n, ()) := by
        intro l
        induction l with
        | nil => rfl
        | cons p l ih => rw [List.map_cons, List.map_cons, ← ih]
      exact this _
    rw [List.map_cons, sortF, ih, hi, ← hb]
    rfl

theorem mem_insF {α} {p q : String × α} {l : List (String × α)} : p ∈ insF q l ↔ p = q ∨ p ∈ l := by
  induction l with
  | nil => simp [insF]
  | cons r l ih =>
    simp only [insF]
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

theorem mem_sortF {α} {p : String × α} {l : List (String × α)} : p ∈ sortF l ↔ p ∈ l := by
  induction l with
  | nil => simp [sortF]
  | cons q l ih => simp [sortF, mem_insF, ih]

theorem length_insF {α} {q : String × α} {l : List (String × α)} : (insF q l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [insF]; split <;> simp [ih]
theorem length_sortF {α} {l : List (String × α)} : (sortF l).length = l.length := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [sortF, length_insF, ih]

theorem nodup_insF {α} {q : String × α} {l : List (String × α)} (h : (l.map (·.1)).Nodup) (hq : q.1 ∉ l.map (·.1)) : ((insF q l).map (·.1)).Nodup := by
  induction l with
  | nil => simp [insF]
  | cons r l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    simp only [insF]
    split
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]; exact ⟨hq, h⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2 hq.2⟩
      intro hm
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
      rcases mem_insF.1 hp with rfl | hp
      · exact hq.1 e
      · exact h.1 (e ▸ List.mem_map_of_mem hp)

theorem mem_sortNames {x : String} {fs : List String} : x ∈ sortNames fs ↔ x ∈ fs := by
  simp [sortNames, mem_sortF]

theorem nodup_sortNames {fs : List String} (h : fs.Nodup) : (sortNames fs).Nodup := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    have h' := List.nodup_cons.1 h
    simp only [sortNames, List.map_cons, sortF]
    refine nodup_insF (ih h'.2) ?_
    intro hm
    exact h'.1 (mem_sortNames.1 hm)

theorem field_self : {ns : List String} → {ws : List C} → ns.Nodup → ns.length = ws.length → ns.map (fun n => (field n ns ws).getD bot) = ws
  | [], [], _, _ => rfl
  | n :: ns, w :: ws, hn, hl => by
    have h' := List.nodup_cons.1 hn
    simp only [List.map_cons, field, ite_true, Option.getD_some]
    congr 1
    refine Eq.trans (List.map_congr_left fun m hm => ?_) (field_self h'.2 (by simpa using hl))
    have : n ≠ m := fun e => h'.1 (e ▸ hm)
    simp only [this, ite_false]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem fieldsOf_map {ns : List String} {ws : List C} : {fs : List String} → {us : List C} → fieldsOf ns ws fs = some us →
    us = fs.map fun f => (field f ns ws).getD bot
  | [], us, h => by simp [fieldsOf] at h; exact h
  | f :: fs, us, h => by
    simp only [fieldsOf] at h
    split at h
    · next e1 e2 => cases h; simp [e1, ← fieldsOf_map e2]
    · cases h

theorem zip_map_self {α β} (g : α → β) (l : List α) : l.zip (l.map g) = l.map fun a => (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Reading all fields of a value, in any order, and putting them back in canonical order gives the value's fields. -/
theorem fields_round {ns fs : List String} {ws us : List C} (hn : fs.Nodup) (hs : ns = sortNames fs) (hl : ns.length = ws.length)
    (h : fieldsOf ns ws fs = some us) : sortF (fs.zip us) = ns.zip ws := by
  rw [fieldsOf_map h]
  have h1 := zip_map_self (fun f => (field f ns ws).getD bot) fs
  rw [h1, sortF_names (fun f => (field f ns ws).getD bot), ← hs]
  have hnd : ns.Nodup := hs ▸ nodup_sortNames hn
  have h2 := field_self hnd hl
  have h3 := (zip_map_self (fun n => (field n ns ws).getD bot) ns).symm
  rw [h3, h2]

end TsProof
