/-
`≼` is a preorder and a congruence. These are the only facts about the
step-indexed relation that the rest of the development uses.
-/
import TsProof.Refine
namespace TsProof
variable {P : Sem}

/-- **Fundamental theorem.** Substituting related terms gives related terms. -/
theorem fund (n : Nat) : ∀ (t : C) σ σ', SR P n σ σ' → ER P n (sub 0 σ t) (sub 0 σ' t) := by
  induction n using Nat.strongRecOn with
  | _ n ih => exact fun t σ σ' h => fund_step n ih t n (Nat.le_refl _) σ σ' h

theorem ER.refl {n e} (h : Cl 0 e) : ER P n e e := by
  have := fund (P := P) n e (fun _ => bot) (fun _ => bot) (fun i => ⟨trivial, trivial, ER.fv⟩)
  rwa [sub_cl _ h] at this

/-- `e ≼ e'`: every value of `e` is a value of `e'`, up to what functions do. -/
def Le (P : Sem) (e e' : C) : Prop := ∀ n, ER P n e e'
/-- The same for values. -/
def VLe (P : Sem) (v w : C) : Prop := ∀ n, VR P n v w
def VLeL (P : Sem) (vs ws : List C) : Prop := ∀ n, VRL P n vs ws

theorem Le.refl {e} (h : Cl 0 e) : Le P e e := fun _ => ER.refl h

theorem VLe.ctor_inv {t ns as w} (h : VLe P (.ctor t ns as) w) :
    ∃ bs, w = .ctor t ns bs ∧ VLeL P as bs := by
  obtain ⟨bs, rfl, _⟩ := VS.ctor_inv (fun _ _ => FR.fns) (h 0)
  refine ⟨bs, rfl, fun n => ?_⟩
  obtain ⟨_, hb, h'⟩ := VS.ctor_inv (fun _ _ => FR.fns) (h n)
  cases hb; exact h'

theorem VLeL.cons_inv {a as ws} (h : VLeL P (a :: as) ws) : ∃ b bs, ws = b :: bs ∧ VLe P a b ∧ VLeL P as bs := by
  cases ws with
  | nil => cases h 0
  | cons b bs => exact ⟨b, bs, rfl, fun n => by cases h n; assumption, fun n => by cases h n; assumption⟩

theorem VLe.length {as bs : List C} (h : VLeL P as bs) : as.length = bs.length := (h 0).length

theorem Le.ev {e e' v k} (h : Le P e e') (hv : Ev P e v k) : ∃ w j, Ev P e' w j ∧ VLe P v w := by
  obtain ⟨w, j, e1, _⟩ := h k k v (Nat.le_refl _) hv
  refine ⟨w, j, e1, fun n => ?_⟩
  obtain ⟨w', j', e2, r⟩ := h (n + k) k v (by omega) hv
  obtain ⟨rfl, rfl⟩ := e1.det e2
  exact VR.mono (by omega) r

theorem Le.of_ev {e e'} (h : ∀ v k, Ev P e v k → ∃ w j, Ev P e' w j ∧ VLe P v w) : Le P e e' := by
  intro n k v _ hv
  obtain ⟨w, j, e1, r⟩ := h v k hv
  exact ⟨w, j, e1, r _⟩

section
variable (n : Nat) (IH : ∀ m, m < n → ∀ a b c, ER P m a b → Le P b c → ER P m a c)
include IH
set_option linter.unusedSectionVars false
mutual
theorem trans_step : {u v : C} → VS P (FR P n) u v → ∀ w, VLe P v w → VS P (FR P n) u w
  | _, _, .int i => fun w h => VR.mono (Nat.le_refl _) (h n)
  | _, _, .bool i => fun w h => VR.mono (Nat.le_refl _) (h n)
  | _, _, .str i => fun w h => VR.mono (Nat.le_refl _) (h n)
  | _, _, .num i => fun w h => VR.mono (Nat.le_refl _) (h n)
  | _, _, .ctor hs hl ha => fun w h => by
    obtain ⟨bs, rfl, hb⟩ := h.ctor_inv
    exact .ctor hs hl (trans_stepL ha _ hb)
  | _, _, .fn hr => fun w h => by
    have hv := (FR_iff.1 hr).2.1
    have hw := fun j => FR_iff.1 (VR.toFR (h j) hv)
    rw [FR_iff] at hr
    refine .fn (FR_iff.2 ⟨hr.1, (hw 0).2.1, ?_⟩)
    intro m hm as bs hab b hb
    obtain ⟨b', hb', r⟩ := hr.2.2 m hm as bs hab b hb
    have hbv := (VRL.vals hab).2
    -- `bs` is related to itself, at every index
    have rfl' : ∀ j (cs : List C), EvL P cs cs 0 → ClL 0 cs → VRL P j cs cs := by
      intro j cs
      induction cs with
      | nil => intros; exact .nil
      | cons c cs ih =>
        intro he hc
        generalize hz : (0 : Nat) = z at he
        cases he with
        | @cons _ _ _ _ k₁ k₂ h1 h2 =>
          have e1 : k₁ = 0 := by omega
          have e2 : k₂ = 0 := by omega
          subst e1; subst e2
          obtain ⟨w, j', e, r⟩ := ER.refl (P := P) (n := j) hc.1 0 c (by omega) h1
          obtain ⟨rfl, rfl⟩ := e.det h1
          exact .cons r (ih h2 hc.2)
    obtain ⟨b'', hb'', _⟩ := (hw 1).2.2 0 (by omega) bs bs (rfl' 0 bs hbv.1 hbv.2) b' hb'
    refine ⟨b'', hb'', IH m hm _ _ _ r ?_⟩
    intro j
    obtain ⟨c, hc, r'⟩ := (hw (j + 1)).2.2 j (by omega) bs bs (rfl' j bs hbv.1 hbv.2) b' hb'
    rw [hb''] at hc; cases hc; exact r'
theorem trans_stepL : {u v : List C} → VSL P (FR P n) u v → ∀ w, VLeL P v w → VSL P (FR P n) u w
  | _, _, .nil => fun w h => by cases h 0; exact .nil
  | _, _, .cons ha has => fun w h => by
    obtain ⟨b, bs, rfl, h1, h2⟩ := h.cons_inv
    exact .cons (trans_step ha _ h1) (trans_stepL has _ h2)
end
end

theorem ER.trans {n a b c} (h : ER P n a b) (h' : Le P b c) : ER P n a c := by
  induction n using Nat.strongRecOn generalizing a b c with
  | _ n ih =>
    intro k u hk hu
    obtain ⟨v, j, e, r⟩ := h k u hk hu
    obtain ⟨w, j', e', r'⟩ := h'.ev e
    exact ⟨w, j', e', trans_step (n - k) (fun m hm a b c h1 h2 => ih m (by omega) h1 h2) r w r'⟩

theorem Le.trans {a b c} (h : Le P a b) (h' : Le P b c) : Le P a c := fun n => (h n).trans h'

theorem VLe.trans {a b c} (h : VLe P a b) (h' : VLe P b c) : VLe P a c := fun n =>
  trans_step n (fun _ _ _ _ _ h1 h2 => h1.trans h2) (h n) _ h'

/-! ### Evaluation and refinement -/

theorem Ev.refl {e v k} (h : Ev P e v k) (hc : Cl 0 e) : VLe P v v := fun n => by
  obtain ⟨w, j, e, r⟩ := ER.refl (P := P) (n := n) (h.cl hc) 0 v (by omega) h.val
  obtain ⟨rfl, rfl⟩ := e.det h.val
  exact r

/-- A term and its value refine each other. -/
theorem Le.to_val {e v k} (h : Ev P e v k) (hc : Cl 0 e) : Le P e v := Le.of_ev fun _ _ h' => by
  obtain ⟨rfl, _⟩ := h.det h'
  exact ⟨_, _, h.val, h.refl hc⟩
theorem Le.from_val {e v k} (h : Ev P e v k) (hc : Cl 0 e) : Le P v e := Le.of_ev fun _ _ h' => by
  obtain ⟨rfl, _⟩ := h.val.det h'
  exact ⟨_, _, h, h.refl hc⟩

theorem VLe.le {v w} (h : VLe P v w) : Le P v w := fun n => VR.er (h n)

theorem VLe.bool {b w} (h : VLe P (.bool b) w) : w = .bool b := VS.bool_inv (fun _ _ => FR.fns) (h 0)
theorem VLe.int {b w} (h : VLe P (.int b) w) : w = .int b := by
  cases h 0 with
  | int => rfl
  | fn h => rcases h.fns.1.2 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h

/-- Refinement keeps a Boolean result. -/
theorem Le.bool {e e' b} (h : Le P e e') (hv : Evals P e (.bool b)) : Evals P e' (.bool b) := by
  obtain ⟨_, hv⟩ := hv
  obtain ⟨w, j, e1, r⟩ := h.ev hv
  cases r.bool; exact ⟨j, e1⟩

theorem Evals.det {e v w} (h : Evals P e v) (h' : Evals P e w) : v = w := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'; exact (h.det h').1

theorem Le.fv {x e} : Le P (.fv x) e := fun _ => ER.fv

/-! ### Congruence -/

/-- Refinement of lists of terms. -/
def LeL (P : Sem) (es es' : List C) : Prop := ∀ n, ERL P n es es'

theorem LeL.nil : LeL P [] [] := fun _ => ERL.nil
theorem LeL.cons {a b as bs} (h : Le P a b) (hs : LeL P as bs) : LeL P (a :: as) (b :: bs) := fun n => ERL.cons (h n) (hs n)

theorem Le.app {f g as bs} (h : Le P f g) (hs : LeL P as bs) : Le P (.app f as) (.app g bs) := fun n => ER.app (h n) (hs n)
theorem Le.prim {o as bs} (hs : LeL P as bs) : Le P (.prim o as) (.prim o bs) := fun n => ER.prim (hs n)
theorem Le.ctor {t ns as bs} (hs : LeL P as bs) : Le P (.ctor t ns as) (.ctor t ns bs) := fun n => ER.ctor (hs n)

theorem Le.sub {σ σ' : Nat → C} (h : ∀ i, Cl 0 (σ i) ∧ Cl 0 (σ' i) ∧ Le P (σ i) (σ' i)) (t : C) :
    Le P (sub 0 σ t) (sub 0 σ' t) := fun n => fund n t σ σ' fun i => ⟨(h i).1, (h i).2.1, (h i).2.2 n⟩

theorem nth_le {vs ws : List C} (h : VLeL P vs ws) (i : Nat) : Cl 0 (nth vs i) ∧ Cl 0 (nth ws i) ∧ Le P (nth vs i) (nth ws i) :=
  ⟨(SR.nth (h 0) i).1, (SR.nth (h 0) i).2.1, fun n => (SR.nth (h n) i).2.2⟩

theorem VLeL.rev {vs ws : List C} (h : VLeL P vs ws) : VLeL P vs.reverse ws.reverse := fun n => (h n).rev

/-- Opening with related values. -/
theorem Le.opn {vs ws : List C} (h : VLeL P vs ws) (b : C) : Le P (opn vs b) (opn ws b) := Le.sub (nth_le h) b

theorem EvL.refl {es vs k} (h : EvL P es vs k) (hc : ClL 0 es) : VLeL P vs vs := by
  induction es generalizing vs k with
  | nil => cases h; exact fun _ => .nil
  | cons e es ih => cases h with | cons h1 h2 => exact fun n => .cons (h1.refl hc.1 n) (ih h2 hc.2 n)

/-- **Extensionality.** Functions that agree on every closed value refine each other. -/
theorem Le.lam {ts us : List Ty} {b b' : C} (hl : ts.length = us.length) (hb : Cl ts.length b) (hb' : Cl us.length b')
    (h : ∀ vs, EvL P vs vs 0 → ClL 0 vs → vs.length = ts.length → Le P (TsProof.opn vs.reverse b) (TsProof.opn vs.reverse b')) :
    Le P (.lam ts b) (.lam us b') := by
  intro n k u hk hu
  cases hu
  have c1 : Cl 0 (.lam ts b) := by simpa [Cl] using hb
  have c2 : Cl 0 (.lam us b') := by simpa [Cl] using hb'
  refine ⟨_, _, .lam _ _, .fn (FR_iff.2 ⟨⟨c1, .inl ⟨_, _, rfl⟩⟩, ⟨c2, .inl ⟨_, _, rfl⟩⟩, ?_⟩)⟩
  intro m _ as bs hab c hc
  simp only [callee] at hc ⊢
  split at hc
  · next hla =>
    cases hc
    have hlb : bs.length = us.length := by rw [← hab.length, hla, hl]
    refine ⟨_, by rw [ite_eq_left hlb], ?_⟩
    have hv := (VRL.vals hab).2
    exact ER.trans (fund m b _ _ (SR.nth hab.rev)) (h bs hv.1 hv.2 (by rw [hlb, hl]))
  · cases hc

end TsProof
