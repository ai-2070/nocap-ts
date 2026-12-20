/-
Linear integer arithmetic, transcribed from `src/kernel/arith.ts`, and the
proof that a "yes" is always right.

`ord` picks the order in which atoms are eliminated. The TypeScript sorts them
by their printed keys; here it is any function, so the theorem covers every
order.
-/
import TsProof.Ops
namespace TsProof

/-- `c + sum (coefficient * atom)`, read as the constraint that it is not negative. -/
structure Lin where
  c : Int
  m : List (C × Int)
  deriving Repr, Inhabited

def addT (k : C) (x : Int) : List (C × Int) → List (C × Int)
  | [] => [(k, x)]
  | p :: r => if k.beq p.1 then (p.1, p.2 + x) :: r else p :: addT k x r

def combine (a : Lin) (sa : Int) (b : Lin) (sb : Int) : Lin :=
  { c := a.c * sa + b.c * sb
    m := (b.m.foldl (fun m p => addT p.1 (p.2 * sb) m) (a.m.map fun p => (p.1, p.2 * sa))).filter (·.2 != 0) }

def constant (c : Int) : Lin := ⟨c, []⟩
def atom (t : Term) : Lin := ⟨0, [(key t, 1)]⟩

def linOf : Term → Lin
  | .int i => constant i
  | .prim .add [a, b] => combine (linOf a) 1 (linOf b) 1
  | .prim .sub [a, b] => combine (linOf a) 1 (linOf b) (-1)
  | .prim .neg [a] => combine (linOf a) (-1) (constant 0) 1
  | .prim .mul [a, b] =>
    let la := linOf a
    let lb := linOf b
    if la.m.isEmpty then combine lb la.c (constant 0) 1
    else if lb.m.isEmpty then combine la lb.c (constant 0) 1
    else atom (.prim .mul [a, b])
  | t => atom t

def diff (a b : Term) (extra : Int) : Lin := combine (combine (linOf a) 1 (linOf b) (-1)) 1 (constant extra) 1

def conOf : Term → List Lin
  | .prim .le [a, b] => [diff b a 0]
  | .prim .lt [a, b] => [diff b a (-1)]
  | .prim .eq [a, b] => [diff a b 0, diff b a 0]
  | .prim .eqPrim [a, b] => [diff a b 0, diff b a 0]
  | .prim .not [.prim .le [x, y]] => [diff x y (-1)]
  | .prim .not [.prim .lt [x, y]] => [diff x y 0]
  | _ => []

/-- `constraintsOf` -/
def consOf (fact : Term) : List Lin := (conjs fact).flatMap conOf

def gcdOf (m : List (C × Int)) : Nat := m.foldr (fun p g => Nat.gcd p.2.natAbs g) 0

def tighten (l : Lin) : Lin :=
  let g := gcdOf l.m
  if g ≤ 1 then l else ⟨l.c.fdiv g, l.m.map fun p => (p.1, p.2.ediv g)⟩

def Lin.coef (l : Lin) (k : C) : Int := ((l.m.find? fun p => p.1.beq k).map (·.2)).getD 0

/-- The same constraint, up to the order of its atoms. -/
def Lin.same (a b : Lin) : Bool := a.c == b.c && a.m.length == b.m.length && a.m.all fun p => b.coef p.1 == p.2

def insL (l : Lin) (w : List Lin) : List Lin := if w.any l.same then w else l :: w

def MAX_CONSTRAINTS := 4000

def Lin.bad (l : Lin) : Bool := l.m.isEmpty && decide (l.c < 0)

inductive Out where
  | yes | no
  | more (w : List Lin)

def elimPair (k : C) (o : Out) (pn : Lin × Lin) : Out :=
  match o with
  | .more w =>
    let l := tighten (combine pn.1 (-(pn.2.coef k)) pn.2 (pn.1.coef k))
    if l.bad then .yes else
    let w' := insL l w
    if w'.length > MAX_CONSTRAINTS then .no else .more w'
  | o => o

/-- Eliminates one atom: every upper bound is combined with every lower bound. -/
def elimAtom (k : C) (work : List Lin) : Out :=
  let pos := work.filter fun l => decide (l.coef k > 0)
  let neg := work.filter fun l => decide (l.coef k < 0)
  let rest := (work.filter fun l => l.coef k == 0).foldl (fun w l => insL l w) []
  (pos.flatMap fun p => neg.map fun n => (p, n)).foldl (elimPair k) (.more rest)

def elimAll : List C → List Lin → Bool
  | [], work => work.any Lin.bad
  | k :: ks, work => match elimAtom k work with
    | .yes => true
    | .no => false
    | .more w => elimAll ks w

def infeasible (ord : List Lin → List C) (cs : List Lin) : Bool :=
  let work := cs.map tighten
  elimAll (ord work) work

def prove (ord : List Lin → List C) (hyps : List Lin) : Term → Bool
  | .bool b => b || infeasible ord hyps
  | .ite c a (.bool false) => prove ord hyps c && prove ord (hyps ++ consOf c) a
  | .ite c a (.bool true) => prove ord (hyps ++ consOf c) a
  | .prim .le [a, b] => infeasible ord (hyps ++ [diff a b (-1)])
  | .prim .lt [a, b] => infeasible ord (hyps ++ [diff a b 0])
  | .prim .eq [a, b] => infeasible ord (hyps ++ [diff a b (-1)]) && infeasible ord (hyps ++ [diff b a (-1)])
  | .prim .eqPrim [a, b] => infeasible ord (hyps ++ [diff a b (-1)]) && infeasible ord (hyps ++ [diff b a (-1)])
  | .prim .not [.prim .le [x, y]] => infeasible ord (hyps ++ [diff y x 0])
  | .prim .not [.prim .lt [x, y]] => infeasible ord (hyps ++ [diff y x (-1)])
  | .prim .not [.prim .eq [x, y]] => infeasible ord (hyps ++ [diff y x 0]) || infeasible ord (hyps ++ [diff x y 0])
  | .prim .not [.prim .eqPrim [x, y]] => infeasible ord (hyps ++ [diff y x 0]) || infeasible ord (hyps ++ [diff x y 0])
  | _ => infeasible ord hyps

def decideArith (ord : List Lin → List C) (facts : List Term) (goal : Term) : Bool :=
  prove ord (facts.flatMap consOf) goal

/-! ### Linear forms have the values they should -/

def sumOf (φ : C → Int) : List (C × Int) → Int
  | [] => 0
  | p :: r => p.2 * φ p.1 + sumOf φ r
def Lin.val (φ : C → Int) (l : Lin) : Int := l.c + sumOf φ l.m

variable {φ : C → Int}

theorem sumOf_addT (k x) : (m : List (C × Int)) → sumOf φ (addT k x m) = sumOf φ m + x * φ k
  | [] => by simp [addT, sumOf]
  | p :: r => by
    simp only [addT]
    split
    · next h => simp only [sumOf, C.eq_of_beq _ _ h, Int.add_mul]; omega
    · simp only [sumOf, sumOf_addT k x r]; omega

theorem sumOf_filter : (m : List (C × Int)) → sumOf φ (m.filter (·.2 != 0)) = sumOf φ m
  | [] => rfl
  | p :: r => by
    simp only [List.filter_cons]
    split
    · simp [sumOf, sumOf_filter r]
    · next h => have : p.2 = 0 := by simpa using h
                simp [sumOf, sumOf_filter r, this]

theorem sumOf_scale (s : Int) : (m : List (C × Int)) → sumOf φ (m.map fun p => (p.1, p.2 * s)) = sumOf φ m * s
  | [] => by simp [sumOf]
  | p :: r => by simp only [List.map_cons, sumOf, sumOf_scale s r, Int.add_mul]; rw [Int.mul_right_comm]

theorem val_combine (a b : Lin) (sa sb : Int) : (combine a sa b sb).val φ = a.val φ * sa + b.val φ * sb := by
  have h : ∀ (l m : List (C × Int)), sumOf φ (l.foldl (fun m p => addT p.1 (p.2 * sb) m) m) = sumOf φ m + sumOf φ l * sb := by
    intro l
    induction l with
    | nil => intro m; simp [sumOf]
    | cons p l ih =>
      intro m
      simp only [List.foldl_cons, ih, sumOf_addT, sumOf, Int.add_mul]
      rw [Int.mul_right_comm]; omega
  simp only [Lin.val, combine, sumOf_filter, h, sumOf_scale, Int.add_mul]
  omega

theorem val_constant (c : Int) : (constant c).val φ = c := by simp [constant, Lin.val, sumOf]
theorem val_atom (t : Term) : (atom t).val φ = φ (key t) := by simp [atom, Lin.val, sumOf]

/-! ### Elimination keeps every solution -/

def Nonneg (φ : C → Int) (l : Lin) : Prop := 0 ≤ l.val φ

theorem gcdOf_dvd : (m : List (C × Int)) → ∀ p ∈ m, (gcdOf m : Int) ∣ p.2
  | q :: r, p, h => by
    simp only [gcdOf, List.foldr_cons]
    cases h with
    | head => exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
    | tail _ h => exact Int.dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right _ _)) (gcdOf_dvd r p h)

theorem holds_tighten {l : Lin} (h : Nonneg φ l) : Nonneg φ (tighten l) := by
  unfold tighten
  simp only
  split
  · exact h
  · next hg =>
    have hd := gcdOf_dvd l.m
    generalize gcdOf l.m = g at hd hg
    have hg : (0 : Int) < g := by omega
    have hs : ∀ m : List (C × Int), (∀ p ∈ m, (g : Int) ∣ p.2) → sumOf φ m = g * sumOf φ (m.map fun p => (p.1, p.2.ediv g)) := by
      intro m
      induction m with
      | nil => intro _; simp [sumOf]
      | cons p r ih =>
        intro hm
        simp only [List.map_cons, sumOf, Int.mul_add]
        rw [← ih fun q hq => hm q (List.mem_cons_of_mem _ hq), ← Int.mul_assoc]
        have : (g : Int) * (p.2 / g) = p.2 := Int.mul_ediv_cancel' (hm p (by simp))
        have h2 : p.2.ediv g = p.2 / g := rfl
        rw [h2, this]
    unfold Nonneg Lin.val at h ⊢
    rw [hs l.m hd] at h
    simp only
    generalize sumOf φ (l.m.map fun p => (p.1, p.2.ediv g)) = s at h ⊢
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    have : 0 ≤ (l.c + g * s) / g := Int.ediv_nonneg h (by omega)
    rwa [Int.add_mul_ediv_left _ _ (by omega)] at this

theorem not_bad {l : Lin} (h : Nonneg φ l) : l.bad = false := by
  cases hb : l.bad with
  | false => rfl
  | true =>
    simp only [Lin.bad, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hb
    unfold Nonneg Lin.val at h
    rw [hb.1] at h
    simp only [sumOf] at h
    omega

def AllH (φ : C → Int) (w : List Lin) : Prop := ∀ l ∈ w, Nonneg φ l

theorem allH_ins {l w} (h : Nonneg φ l) (hw : AllH φ w) : AllH φ (insL l w) := by
  unfold insL; split
  · exact hw
  · intro x hx; cases hx with
    | head => exact h
    | tail _ hx => exact hw x hx

/-- Never "yes" when there is a solution, and what is left still has it. -/
def OutOK (φ : C → Int) : Out → Prop
  | .yes => False
  | .no => True
  | .more w => AllH φ w

theorem elimPair_ok {k o pn} (ho : OutOK φ o) (h1 : Nonneg φ pn.1) (h2 : Nonneg φ pn.2) (hp : pn.1.coef k > 0) (hn : pn.2.coef k < 0) :
    OutOK φ (elimPair k o pn) := by
  unfold elimPair
  cases o with
  | yes => exact ho
  | no => trivial
  | more w =>
    simp only
    have hl : Nonneg φ (tighten (combine pn.1 (-(pn.2.coef k)) pn.2 (pn.1.coef k))) := by
      apply holds_tighten
      unfold Nonneg
      rw [val_combine]
      have := Int.mul_nonneg h1 (show 0 ≤ -(pn.2.coef k) by omega)
      have := Int.mul_nonneg h2 (show 0 ≤ pn.1.coef k by omega)
      omega
    rw [not_bad hl]
    simp only [Bool.false_eq_true, ite_false]
    split
    · trivial
    · exact allH_ins hl ho

theorem elimAtom_ok {k w} (hw : AllH φ w) : OutOK φ (elimAtom k w) := by
  unfold elimAtom
  simp only
  have hr : ∀ (l acc : List Lin), AllH φ l → AllH φ acc → AllH φ (l.foldl (fun w l => insL l w) acc) := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons x l ih => intro acc h1 h2; exact ih _ (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) (allH_ins (h1 x (by simp)) h2)
  have hf : ∀ (l : List (Lin × Lin)) (o : Out), OutOK φ o → (∀ p ∈ l, Nonneg φ p.1 ∧ Nonneg φ p.2 ∧ p.1.coef k > 0 ∧ p.2.coef k < 0) →
      OutOK φ (l.foldl (elimPair k) o) := by
    intro l
    induction l with
    | nil => intro _ h _; exact h
    | cons x l ih =>
      intro o ho h
      have hx := h x (by simp)
      exact ih _ (elimPair_ok ho hx.1 hx.2.1 hx.2.2.1 hx.2.2.2) fun p hp => h p (List.mem_cons_of_mem _ hp)
  refine hf _ _ (hr _ _ (fun l hl => hw l (List.mem_filter.1 hl).1) (by intro l hl; cases hl)) ?_
  intro p hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨a, ⟨ha, hap⟩, b, ⟨hb, hbn⟩, rfl⟩ := hp
  exact ⟨hw a ha, hw b hb, hap, hbn⟩

theorem elimAll_ok : (ks : List C) → (w : List Lin) → AllH φ w → elimAll ks w = false
  | [], w, h => by
    simp only [elimAll, List.any_eq_false]
    intro l hl; rw [not_bad (h l hl)]; simp
  | k :: ks, w, h => by
    have := elimAtom_ok (k := k) h
    simp only [elimAll]
    cases hk : elimAtom k w with
    | yes => rw [hk] at this; exact this.elim
    | no => rfl
    | more w' => rw [hk] at this; exact elimAll_ok ks w' this

/-- **A "yes" means no solution.** -/
theorem infeasible_ok {ord cs} (h : infeasible ord cs = true) : ¬ AllH φ cs := by
  intro hc
  have : AllH φ (cs.map tighten) := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact holds_tighten (hc x hx)
  unfold infeasible at h
  simp only at h
  rw [elimAll_ok _ _ this] at h
  cases h

/-! ### From terms to constraints -/

variable {P : Sem} {ρ : String → C}

/-- A number for a value. Integers stand for themselves; `h` numbers the rest. -/
def hval (h : C → Int) : C → Int
  | .int i => i
  | v => h v

open Classical in
/-- The number an atom stands for: that of its value. -/
noncomputable def atomVal (P : Sem) (ρ : String → C) (h : C → Int) (k : C) : Int :=
  if e : ∃ v, Evals P (inst ρ k) v then hval h (choose e) else 0

theorem atomVal_key {h : C → Int} {t : Term} {v : C} (hv : Evals P (tr [] ρ t) v) : atomVal P ρ h (key t) = hval h v := by
  have e : inst ρ (key t) = tr [] ρ t := inst_tr ρ t []
  have e' : ∃ v, Evals P (inst ρ (key t)) v := ⟨v, by rw [e]; exact hv⟩
  unfold atomVal
  rw [dite_eq_left e']
  have spec : ∀ w, Evals P (inst ρ (key t)) w → w = v := fun w hw => by rw [e] at hw; exact hw.det hv
  rw [spec _ (Classical.choose_spec e')]

theorem evals_prim2 {o : Op} {a b v : C} (h : Evals P (.prim o [a, b]) v) : ∃ x y, Evals P a x ∧ Evals P b y ∧ primSem o [x, y] = some v := by
  obtain ⟨vs, h1, h2⟩ := evals_prim.1 h
  obtain ⟨x, _, rfl, h3, h4⟩ := evalsL_cons.1 h1
  obtain ⟨y, _, rfl, h5, h6⟩ := evalsL_cons.1 h4
  rw [evalsL_nil] at h6; subst h6
  exact ⟨x, y, h3, h5, h2⟩

theorem int2 {o : Op} (ho : o = .add ∨ o = .sub ∨ o = .mul ∨ o = .lt ∨ o = .le) {a b : Term} {v : C} (h : Evals P (tr [] ρ (.prim o [a, b])) v) :
    ∃ i j, Evals P (tr [] ρ a) (.int i) ∧ Evals P (tr [] ρ b) (.int j) ∧ primSem o [.int i, .int j] = some v := by
  have hc : o.canon = o := by rcases ho with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [tr, trL, hc] at h
  obtain ⟨x, y, h1, h2, h3⟩ := evals_prim2 h
  have : (∃ i, x = .int i) ∧ ∃ j, y = .int j := by
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> cases x <;> simp [primSem] at h3 <;> cases y <;> simp at h3 <;> simp
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := this
  exact ⟨i, j, h1, h2, h3⟩

theorem lin_ok {h : C → Int} : (t : Term) → (v : C) → Evals P (tr [] ρ t) v → (linOf t).val (atomVal P ρ h) = hval h v := by
  intro t
  fun_induction linOf t with
  | case1 i => intro v hv; simp only [tr, evals_int] at hv; subst hv; exact val_constant i
  | case2 a b iha ihb =>
    intro v hv
    obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) hv
    cases h3
    rw [val_combine, iha _ h1, ihb _ h2]; simp [hval]
  | case3 a b iha ihb =>
    intro v hv
    obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) hv
    cases h3
    rw [val_combine, iha _ h1, ihb _ h2]; simp [hval]; omega
  | case4 a iha =>
    intro v hv
    simp only [tr, trL, Op.canon] at hv
    obtain ⟨vs, h1, h2⟩ := evals_prim.1 hv
    obtain ⟨x, _, rfl, h3, h4⟩ := evalsL_cons.1 h1
    rw [evalsL_nil] at h4; subst h4
    cases x <;> simp [primSem] at h2
    subst h2
    rw [val_combine, iha _ h3, val_constant]; simp [hval]
  | case5 a b la lb he iha ihb =>
    intro v hv
    obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) hv
    cases h3
    have hi := iha _ h1
    have he' : (linOf a).m = [] := by simpa using he
    simp only [Lin.val, he', sumOf, hval] at hi
    rw [val_combine, ihb _ h2, val_constant]
    simp only [hval]
    have : la.c = i := by simpa using hi
    rw [this, Int.mul_comm]; simp
  | case6 a b la lb he he2 iha ihb =>
    intro v hv
    obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) hv
    cases h3
    have hj := ihb _ h2
    have he' : (linOf b).m = [] := by simpa using he2
    simp only [Lin.val, he', sumOf, hval] at hj
    rw [val_combine, iha _ h1, val_constant]
    simp only [hval]
    have : lb.c = j := by simpa using hj
    rw [this]; simp
  | case7 a b la lb he he2 iha ihb => intro v hv; rw [val_atom]; exact atomVal_key hv
  | case8 t => intro v hv; rw [val_atom]; exact atomVal_key hv

theorem val_diff {h : C → Int} {a b : Term} {x y : C} (ha : Evals P (tr [] ρ a) x) (hb : Evals P (tr [] ρ b) y) (e : Int) :
    (diff a b e).val (atomVal P ρ h) = hval h x - hval h y + e := by
  unfold diff
  rw [val_combine, val_combine, lin_ok a _ ha, lin_ok b _ hb, val_constant]; omega

theorem evals_not_tr {a : Term} {b : Bool} (h : Evals P (tr [] ρ (.prim .not [a])) (.bool b)) : Evals P (tr [] ρ a) (.bool (!b)) := by
  simp only [tr, trL, Op.canon, evals_not] at h
  obtain ⟨c, hc, e⟩ := h
  cases e; simpa using hc

theorem cmp_tr {a b : Term} {r : Bool} : (Evals P (tr [] ρ (.prim .le [a, b])) (.bool r) → ∃ i j, Evals P (tr [] ρ a) (.int i) ∧ Evals P (tr [] ρ b) (.int j) ∧ r = decide (i ≤ j)) ∧
    (Evals P (tr [] ρ (.prim .lt [a, b])) (.bool r) → ∃ i j, Evals P (tr [] ρ a) (.int i) ∧ Evals P (tr [] ρ b) (.int j) ∧ r = decide (i < j)) := by
  constructor <;> intro h <;> obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) h <;> exact ⟨i, j, h1, h2, by simpa [primSem] using h3.symm⟩

theorem con_ok {h : C → Int} {t : Term} (ht : Tru P ρ t) : AllH (atomVal P ρ h) (conOf t) := by
  unfold conOf
  split
  · obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 ht
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    unfold Nonneg; rw [val_diff h2 h1]; simp [hval] at h3 ⊢; omega
  · obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 ht
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    unfold Nonneg; rw [val_diff h2 h1]; simp [hval] at h3 ⊢; omega
  · simp only [Tru, tr, trL, Op.canon, evals_eq] at ht
    obtain ⟨x, y, r, h1, h2, h3, h4⟩ := ht
    cases h4
    cases veq_true _ _ h3
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · unfold Nonneg; rw [val_diff h1 h2]; omega
    · unfold Nonneg; rw [val_diff h2 h1]; omega
  · simp only [Tru, tr, trL, Op.canon, evals_eq] at ht
    obtain ⟨x, y, r, h1, h2, h3, h4⟩ := ht
    cases h4
    cases veq_true _ _ h3
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · unfold Nonneg; rw [val_diff h1 h2]; omega
    · unfold Nonneg; rw [val_diff h2 h1]; omega
  · obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 (evals_not_tr ht)
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    unfold Nonneg; rw [val_diff h1 h2]; simp [hval] at h3 ⊢; omega
  · obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 (evals_not_tr ht)
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    unfold Nonneg; rw [val_diff h1 h2]; simp [hval] at h3 ⊢; omega
  · intro l hl; cases hl

theorem cons_ok {h : C → Int} {t : Term} (ht : Tru P ρ t) : AllH (atomVal P ρ h) (consOf t) := by
  intro l hl
  obtain ⟨c, hc, hl⟩ := List.mem_flatMap.1 hl
  exact con_ok (conjs_tru t ht c hc) l hl

theorem allH_app {a b : List Lin} (h1 : AllH φ a) (h2 : AllH φ b) : AllH φ (a ++ b) := by
  intro l hl; rcases List.mem_append.1 hl with h | h
  · exact h1 l h
  · exact h2 l h
theorem allH_one {l : Lin} (h : 0 ≤ l.val φ) : AllH φ [l] := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h

theorem prove_ok {ord} (hyps : List Lin) (g : Term) : (∀ h, AllH (atomVal P ρ h) hyps) → prove ord hyps g = true →
    ∀ b, Evals P (tr [] ρ g) (.bool b) → b = true := by
  -- With the negated goal added, a "yes" says the negated goal is false.
  have no : ∀ {hyps : List Lin} {l : Lin} {h}, AllH (atomVal P ρ h) hyps → infeasible ord (hyps ++ [l]) = true → ¬ 0 ≤ l.val (atomVal P ρ h) :=
    fun h1 h2 h3 => infeasible_ok h2 (allH_app h1 (allH_one h3))
  fun_induction prove ord hyps g with
  | case1 hyps b =>
    intro hh hp r hr
    simp only [tr, evals_bool] at hr; cases hr
    cases b with
    | true => rfl
    | false => simp at hp; exact absurd (hh fun _ => 0) (infeasible_ok hp)
  | case2 hyps c a ih1 ih2 =>
    intro hh hp b hb
    simp only [Bool.and_eq_true] at hp
    simp only [tr, evals_ite] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih2 (fun h => allH_app (hh h) (cons_ok h1)) hp.2 b h2
    · exact absurd (ih1 hh hp.1 false h1) (by simp)
  | case3 hyps c a ih =>
    intro hh hp b hb
    simp only [tr, evals_ite] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih (fun h => allH_app (hh h) (cons_ok h1)) hp b h2
    · simp only [evals_bool] at h2; cases h2; rfl
  | case4 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 hb
    have := no (hh fun _ => 0) hp
    rw [val_diff h1 h2] at this; simp [hval] at this h3 ⊢; rw [h3]; simp; omega
  | case5 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 hb
    have := no (hh fun _ => 0) hp
    rw [val_diff h1 h2] at this; simp [hval] at this h3 ⊢; rw [h3]; simp; omega
  | case6 hyps x y =>
    intro hh hp b hb
    simp only [Bool.and_eq_true] at hp
    simp only [tr, trL, Op.canon, evals_eq] at hb
    obtain ⟨u, v, r, h1, h2, h3, h4⟩ := hb
    cases h4
    cases b with
    | true => rfl
    | false =>
      exfalso
      -- Number the values so that `u` and `v` get different numbers.
      have huv : u ≠ v := by rintro rfl; have := veq_self _ _ h3; cases this
      classical
      have hs : ∃ h : C → Int, hval h u ≠ hval h v := by
        refine ⟨fun w => if w = u then 0 else 1, ?_⟩
        have other : ∀ (f : C → Int) w, (∀ i, w ≠ .int i) → hval f w = f w := by
          intro f w hw; cases w <;> first | rfl | exact absurd rfl (hw _)
        by_cases hu : ∃ i, u = .int i
        · obtain ⟨i, rfl⟩ := hu
          cases v <;> simp [veq] at h3
          simpa [hval] using h3
        · have hv : ∀ i, v ≠ .int i := by
            rintro i rfl; cases u <;> simp [veq] at h3
            exact hu ⟨_, rfl⟩
          rw [other _ u fun i e => hu ⟨i, e⟩, other _ v hv]
          simp [Ne.symm huv]
      obtain ⟨h, hs⟩ := hs
      have e1 := no (hh h) hp.1
      have e2 := no (hh h) hp.2
      rw [val_diff h1 h2] at e1
      rw [val_diff h2 h1] at e2
      omega
  | case7 hyps x y =>
    intro hh hp b hb
    simp only [Bool.and_eq_true] at hp
    simp only [tr, trL, Op.canon, evals_eq] at hb
    obtain ⟨u, v, r, h1, h2, h3, h4⟩ := hb
    cases h4
    cases b with
    | true => rfl
    | false =>
      exfalso
      -- Number the values so that `u` and `v` get different numbers.
      have huv : u ≠ v := by rintro rfl; have := veq_self _ _ h3; cases this
      classical
      have hs : ∃ h : C → Int, hval h u ≠ hval h v := by
        refine ⟨fun w => if w = u then 0 else 1, ?_⟩
        have other : ∀ (f : C → Int) w, (∀ i, w ≠ .int i) → hval f w = f w := by
          intro f w hw; cases w <;> first | rfl | exact absurd rfl (hw _)
        by_cases hu : ∃ i, u = .int i
        · obtain ⟨i, rfl⟩ := hu
          cases v <;> simp [veq] at h3
          simpa [hval] using h3
        · have hv : ∀ i, v ≠ .int i := by
            rintro i rfl; cases u <;> simp [veq] at h3
            exact hu ⟨_, rfl⟩
          rw [other _ u fun i e => hu ⟨i, e⟩, other _ v hv]
          simp [Ne.symm huv]
      obtain ⟨h, hs⟩ := hs
      have e1 := no (hh h) hp.1
      have e2 := no (hh h) hp.2
      rw [val_diff h1 h2] at e1
      rw [val_diff h2 h1] at e2
      omega
  | case8 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 (evals_not_tr hb)
    have := no (hh fun _ => 0) hp
    rw [val_diff h2 h1] at this; simp [hval] at this h3
    cases b <;> simp at h3 ⊢; omega
  | case9 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 (evals_not_tr hb)
    have := no (hh fun _ => 0) hp
    rw [val_diff h2 h1] at this; simp [hval] at this h3
    cases b <;> simp at h3 ⊢; omega
  | case10 hyps x y =>
    intro hh hp b hb
    have hb := evals_not_tr hb
    simp only [tr, trL, Op.canon, evals_eq] at hb
    obtain ⟨u, v, r, h1, h2, h3, h4⟩ := hb
    cases b with
    | true => rfl
    | false =>
      cases h4
      cases veq_true _ _ h3
      simp only [Bool.or_eq_true] at hp
      rcases hp with hp | hp
      · have := no (hh fun _ => 0) hp; rw [val_diff h2 h1] at this; omega
      · have := no (hh fun _ => 0) hp; rw [val_diff h1 h2] at this; omega
  | case11 hyps x y =>
    intro hh hp b hb
    have hb := evals_not_tr hb
    simp only [tr, trL, Op.canon, evals_eq] at hb
    obtain ⟨u, v, r, h1, h2, h3, h4⟩ := hb
    cases b with
    | true => rfl
    | false =>
      cases h4
      cases veq_true _ _ h3
      simp only [Bool.or_eq_true] at hp
      rcases hp with hp | hp
      · have := no (hh fun _ => 0) hp; rw [val_diff h2 h1] at this; omega
      · have := no (hh fun _ => 0) hp; rw [val_diff h1 h2] at this; omega
  | case12 hyps t =>
    intro hh hp
    exact absurd (hh fun _ => 0) (infeasible_ok hp)

/-- **`arith` is sound.** If the facts are true and it says yes, the goal is true. -/
theorem decideArith_ok {ord} {facts : List Term} {g : Term} (hf : ∀ t ∈ facts, Tru P ρ t) (h : decideArith ord facts g = true)
    {b : Bool} (hb : Evals P (tr [] ρ g) (.bool b)) : b = true := by
  refine prove_ok _ g (fun h' => ?_) h b hb
  intro l hl
  obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
  exact cons_ok (hf t ht) l hl

end TsProof
