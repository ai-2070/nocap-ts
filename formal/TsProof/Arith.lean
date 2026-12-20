/-
Linear integer arithmetic, transcribed from `src/kernel/arith.ts`, and the
proof that a "yes" is always right. Numbers that are known to be whole are read
too, and sums of them where the facts show that a float holds the result.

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

/-- What the facts come to: the constraints, and the number terms that are known to be whole. -/
structure Learned where
  whole : List C
  lins : List Lin

/-- `0` and `-0` are the same quantity and not the same value, so a number term
is not the atom here that it is in `linOf`. No atom of `linOf` looks like this. -/
def numKey (t : Term) : C := .prim .neg [key t]
def numAtom (t : Term) : Lin := ⟨0, [(numKey t, 1)]⟩

def within (ord : List Lin → List C) (cs : List Lin) (l : Lin) (limit : Int) : Bool :=
  infeasible ord (cs ++ [combine l 1 (constant (-limit - 1)) 1]) && infeasible ord (cs ++ [combine l (-1) (constant (-limit - 1)) 1])

def atomOf (k : Learned) (t : Term) : Option Lin := if k.whole.any (numKey t).beq then some (numAtom t) else none

/-- A sum, if it is computed exactly, and else the term as it stands. -/
def exact (ord : List Lin → List C) (k : Learned) (t : Term) (sign : Int) : Option Lin → Option Lin → Option Lin
  | some a, some b => let l := combine a 1 b sign
    if within ord k.lins l (2 ^ 53) then some l else atomOf k t
  | _, _ => atomOf k t

def numLinOf (ord : List Lin → List C) (k : Learned) : Term → Option Lin
  | .num n => n.whole.map constant
  | .prim (.f2 .add) [a, b] => exact ord k (.prim (.f2 .add) [a, b]) 1 (numLinOf ord k a) (numLinOf ord k b)
  | .prim (.f2 .sub) [a, b] => exact ord k (.prim (.f2 .sub) [a, b]) (-1) (numLinOf ord k a) (numLinOf ord k b)
  | t => atomOf k t

def numPair (ord : List Lin → List C) (k : Learned) (a b : Term) : Option (Lin × Lin) :=
  match numLinOf ord k a, numLinOf ord k b with
  | some x, some y => some (x, y)
  | _, _ => none

/-- `a - b + extra` -/
def apart (a b : Lin) (extra : Int) : Lin := combine (combine a 1 b (-1)) 1 (constant extra) 1

/-- `numConstraints` -/
def numCon (ord : List Lin → List C) (k : Learned) : Term → List Lin
  | .prim (.fc .lt) [a, b] => match numPair ord k a b with | some (x, y) => [apart y x (-1)] | none => []
  | .prim (.fc .le) [a, b] => match numPair ord k a b with | some (x, y) => [apart y x 0] | none => []
  | .prim (.fc .eq) [a, b] => match numPair ord k a b with | some (x, y) => [apart x y 0, apart y x 0] | none => []
  | .prim .not [.prim (.fc .lt) [a, b]] => match numPair ord k a b with | some (x, y) => [apart x y 0] | none => []
  | .prim .not [.prim (.fc .le) [a, b]] => match numPair ord k a b with | some (x, y) => [apart x y (-1)] | none => []
  | _ => []

def safeOf : Term → List Term
  | .prim (.fc .safe) as => as
  | _ => []
def boundsOf (t : Term) : List Lin := [⟨2 ^ 53 - 1, [(numKey t, 1)]⟩, ⟨2 ^ 53 - 1, [(numKey t, -1)]⟩]

def grow (ord : List Lin → List C) (k : Learned) (facts : List Term) : Learned :=
  let parts := facts.flatMap conjs
  let safe := parts.flatMap safeOf
  let whole := k.whole ++ safe.map numKey
  ⟨whole, parts.foldl (fun ls c => ls ++ numCon ord ⟨whole, ls⟩ c) (k.lins ++ facts.flatMap consOf ++ safe.flatMap boundsOf)⟩

def prove (ord : List Lin → List C) (k : Learned) : Term → Bool
  | .bool b => b || infeasible ord k.lins
  | .ite c a (.bool false) => prove ord k c && prove ord (grow ord k [c]) a
  | .ite c a (.bool true) => prove ord (grow ord k [c]) a
  | .prim .le [a, b] => infeasible ord (k.lins ++ [diff a b (-1)])
  | .prim .lt [a, b] => infeasible ord (k.lins ++ [diff a b 0])
  | .prim .eq [a, b] => infeasible ord (k.lins ++ [diff a b (-1)]) && infeasible ord (k.lins ++ [diff b a (-1)])
  | .prim .eqPrim [a, b] => infeasible ord (k.lins ++ [diff a b (-1)]) && infeasible ord (k.lins ++ [diff b a (-1)])
  | .prim .not [.prim .le [x, y]] => infeasible ord (k.lins ++ [diff y x 0])
  | .prim .not [.prim .lt [x, y]] => infeasible ord (k.lins ++ [diff y x (-1)])
  | .prim .not [.prim .eq [x, y]] => infeasible ord (k.lins ++ [diff y x 0]) || infeasible ord (k.lins ++ [diff x y 0])
  | .prim .not [.prim .eqPrim [x, y]] => infeasible ord (k.lins ++ [diff y x 0]) || infeasible ord (k.lins ++ [diff x y 0])
  | .prim (.fc .lt) [a, b] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart x y 0])
    | none => infeasible ord k.lins
  | .prim (.fc .le) [a, b] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart x y (-1)])
    | none => infeasible ord k.lins
  | .prim (.fc .eq) [a, b] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart x y (-1)]) && infeasible ord (k.lins ++ [apart y x (-1)])
    | none => infeasible ord k.lins
  | .prim (.fc .safe) [a, b] => match numPair ord k a b with
    | some (x, y) => within ord k.lins x (2 ^ 53 - 1) && within ord k.lins y (2 ^ 53 - 1)
    | none => infeasible ord k.lins
  | .prim .not [.prim (.fc .lt) [a, b]] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart y x (-1)])
    | none => infeasible ord k.lins
  | .prim .not [.prim (.fc .le) [a, b]] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart y x 0])
    | none => infeasible ord k.lins
  | .prim .not [.prim (.fc .eq) [a, b]] => match numPair ord k a b with
    | some (x, y) => infeasible ord (k.lins ++ [apart y x 0]) || infeasible ord (k.lins ++ [apart x y 0])
    | none => infeasible ord k.lins
  | _ => infeasible ord k.lins

def decideArith (ord : List Lin → List C) (facts : List Term) (goal : Term) : Bool :=
  prove ord (grow ord ⟨[], []⟩ facts) goal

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

open Classical in
/-- The whole number that the value of a term is, if it is a number that is one. -/
noncomputable def numVal (P : Sem) (ρ : String → C) (k : C) : Int :=
  if e : ∃ n i, Evals P (inst ρ k) (.num n) ∧ n.whole = some i then choose (choose_spec e) else 0

theorem numVal_key {t : Term} {n : Num} {i : Int} (hv : Evals P (tr [] ρ t) (.num n)) (hi : n.whole = some i) : numVal P ρ (key t) = i := by
  have e : inst ρ (key t) = tr [] ρ t := inst_tr ρ t []
  have e' : ∃ n i, Evals P (inst ρ (key t)) (.num n) ∧ n.whole = some i := ⟨n, i, by rw [e]; exact hv, hi⟩
  unfold numVal
  rw [dite_eq_left e']
  have spec := Classical.choose_spec (Classical.choose_spec e')
  have to : ∀ m, Evals P (inst ρ (key t)) m → Evals P (tr [] ρ t) m := fun m hm => by rwa [e] at hm
  have same := (to _ spec.1).det hv
  injection same with same
  have h2 := spec.2
  have h3 : ∀ m j, m = n → m.whole = some j → j = i := by rintro m j rfl hj; rw [hi] at hj; exact (Option.some.inj hj).symm
  exact h3 _ _ same h2

/-- What an atom stands for: the whole number that a number is, or the number of its value. -/
noncomputable def val (P : Sem) (ρ : String → C) (h : C → Int) : C → Int
  | .prim .neg [k] => numVal P ρ k
  | k => atomVal P ρ h k

theorem key_neg : (t : Term) → (k : C) → key t = .prim .neg [k] → ∃ a, t = .prim .neg [a]
  | .prim o as, k, h => by
    simp only [key, tr] at h
    injection h with ho has
    have ho : o = .neg := by cases o <;> simp_all [Op.canon]
    subst ho
    match as, has with
    | [a], _ => exact ⟨a, rfl⟩
    | [], has => simp [trL] at has
    | _ :: _ :: _, has => simp [trL] at has
  | .var _, _, h | .ref _, _, h | .int _, _, h | .bool _, _, h | .str _, _, h | .num _, _, h | .ctor .., _, h | .lam .., _, h | .app .., _, h
  | .ite .., _, h | .mtch .., _, h | .lett .., _, h => by simp [key, tr, idx] at h

theorem val_key {h : C → Int} {t : Term} {v : C} (hn : ∀ a, t ≠ .prim .neg [a]) (hv : Evals P (tr [] ρ t) v) : val P ρ h (key t) = hval h v := by
  rw [← atomVal_key hv]
  unfold val
  split
  · next k hk => obtain ⟨a, ha⟩ := key_neg t _ hk; exact absurd ha (hn a)
  · rfl

theorem val_num {h : C → Int} {t : Term} {n : Num} {i : Int} (hv : Evals P (tr [] ρ t) (.num n)) (hi : n.whole = some i) : val P ρ h (numKey t) = i :=
  numVal_key hv hi

theorem lin_ok {h : C → Int} : (t : Term) → (v : C) → Evals P (tr [] ρ t) v → (linOf t).val (val P ρ h) = hval h v := by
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
  | case7 a b la lb he he2 iha ihb => intro v hv; rw [val_atom]; exact val_key (by simp) hv
  | case8 t => intro v hv; rw [val_atom]; exact val_key (by intro a e; simp_all) hv

theorem val_diff {h : C → Int} {a b : Term} {x y : C} (ha : Evals P (tr [] ρ a) x) (hb : Evals P (tr [] ρ b) y) (e : Int) :
    (diff a b e).val (val P ρ h) = hval h x - hval h y + e := by
  unfold diff
  rw [val_combine, val_combine, lin_ok a _ ha, lin_ok b _ hb, val_constant]; omega

theorem evals_not_tr {a : Term} {b : Bool} (h : Evals P (tr [] ρ (.prim .not [a])) (.bool b)) : Evals P (tr [] ρ a) (.bool (!b)) := by
  simp only [tr, trL, Op.canon, evals_not] at h
  obtain ⟨c, hc, e⟩ := h
  cases e; simpa using hc

theorem cmp_tr {a b : Term} {r : Bool} : (Evals P (tr [] ρ (.prim .le [a, b])) (.bool r) → ∃ i j, Evals P (tr [] ρ a) (.int i) ∧ Evals P (tr [] ρ b) (.int j) ∧ r = decide (i ≤ j)) ∧
    (Evals P (tr [] ρ (.prim .lt [a, b])) (.bool r) → ∃ i j, Evals P (tr [] ρ a) (.int i) ∧ Evals P (tr [] ρ b) (.int j) ∧ r = decide (i < j)) := by
  constructor <;> intro h <;> obtain ⟨i, j, h1, h2, h3⟩ := int2 (by simp) h <;> exact ⟨i, j, h1, h2, by simpa [primSem] using h3.symm⟩

theorem con_ok {h : C → Int} {t : Term} (ht : Tru P ρ t) : AllH (val P ρ h) (conOf t) := by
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

theorem cons_ok {h : C → Int} {t : Term} (ht : Tru P ρ t) : AllH (val P ρ h) (consOf t) := by
  intro l hl
  obtain ⟨c, hc, hl⟩ := List.mem_flatMap.1 hl
  exact con_ok (conjs_tru t ht c hc) l hl

theorem allH_app {a b : List Lin} (h1 : AllH φ a) (h2 : AllH φ b) : AllH φ (a ++ b) := by
  intro l hl; rcases List.mem_append.1 hl with h | h
  · exact h1 l h
  · exact h2 l h
theorem allH_one {l : Lin} (h : 0 ≤ l.val φ) : AllH φ [l] := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h

/-! ### Numbers -/

/-- The constraints hold, and what is said to be whole is. -/
structure LearnedOk (P : Sem) (ρ : String → C) (k : Learned) : Prop where
  lins : ∀ h, AllH (val P ρ h) k.lins
  whole : ∀ c ∈ k.whole, ∃ t n i, c = numKey t ∧ Evals P (tr [] ρ t) (.num n) ∧ n.whole = some i

theorem no_sol {ord} {cs : List Lin} {l : Lin} {h} (h1 : AllH (val P ρ h) cs) (h2 : infeasible ord (cs ++ [l]) = true) : ¬ 0 ≤ l.val (val P ρ h) :=
  fun h3 => infeasible_ok h2 (allH_app h1 (allH_one h3))

theorem within_ok {ord} {cs : List Lin} {l : Lin} {n : Nat} {h} (h1 : AllH (val P ρ h) cs) (h2 : within ord cs l n = true) :
    (l.val (val P ρ h)).natAbs ≤ n := by
  unfold within at h2
  simp only [Bool.and_eq_true] at h2
  have a := no_sol h1 h2.1
  have b := no_sol h1 h2.2
  rw [val_combine, val_constant] at a b
  omega

/-- The term is a number, and the form is the whole number that it is. -/
def Reads (P : Sem) (ρ : String → C) (l : Lin) (v : C) : Prop := ∃ n : Num, v = .num n ∧ ∀ h, n.whole = some (l.val (val P ρ h))

theorem atomOf_ok {k : Learned} (hk : LearnedOk P ρ k) {t : Term} {l : Lin} {v : C} (h : atomOf k t = some l) (hv : Evals P (tr [] ρ t) v) : Reads P ρ l v := by
  unfold atomOf at h
  split at h
  · next ha =>
    cases h
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.1 ha
    obtain ⟨u, n, i, rfl, hu, hi⟩ := hk.whole c hc
    have he := C.eq_of_beq _ _ hb
    unfold numKey at he
    injection he with _ he
    injection he with he _
    rw [← tr_of_key he ρ] at hu
    cases hv.det hu
    refine ⟨n, rfl, fun h => ?_⟩
    rw [hi]
    simp only [numAtom, Lin.val, sumOf, val_num hv hi]
    simp
  · cases h

theorem num2 {o : F2} {a b : Term} {v : C} (h : Evals P (tr [] ρ (.prim (.f2 o) [a, b])) v) :
    ∃ m n, Evals P (tr [] ρ a) (.num m) ∧ Evals P (tr [] ρ b) (.num n) ∧ v = .num (o.run m n) := by
  simp only [tr, trL, Op.canon] at h
  obtain ⟨x, y, h1, h2, h3⟩ := evals_prim2 h
  cases x <;> simp [primSem] at h3 <;> cases y <;> simp at h3
  exact ⟨_, _, h1, h2, h3.symm⟩

theorem cmp2 {o : FC} {a b : Term} {r : Bool} (h : Evals P (tr [] ρ (.prim (.fc o) [a, b])) (.bool r)) :
    ∃ m n, Evals P (tr [] ρ a) (.num m) ∧ Evals P (tr [] ρ b) (.num n) ∧ r = o.run m n := by
  simp only [tr, trL, Op.canon] at h
  obtain ⟨x, y, h1, h2, h3⟩ := evals_prim2 h
  cases x <;> simp [primSem] at h3 <;> cases y <;> simp at h3
  exact ⟨_, _, h1, h2, h3.symm⟩

theorem numLin_ok {ord} {k : Learned} (hk : LearnedOk P ρ k) : (t : Term) → (l : Lin) → (v : C) → numLinOf ord k t = some l → Evals P (tr [] ρ t) v → Reads P ρ l v := by
  intro t
  fun_induction numLinOf ord k t with
  | case1 n =>
    intro l v h hv
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [tr, evals_num] at hv; subst hv
    exact ⟨n, rfl, fun h => by rw [hi, val_constant]⟩
  | case2 a b iha ihb =>
    intro l v h hv
    unfold exact at h
    split at h
    · next la lb ha hb =>
      simp only at h
      split at h
      · next hw =>
        cases h
        obtain ⟨m, n, h1, h2, rfl⟩ := num2 hv
        obtain ⟨m', e1, hm⟩ := iha la _ ha h1
        obtain ⟨n', e2, hn⟩ := ihb lb _ hb h2
        cases e1; cases e2
        refine ⟨_, rfl, fun h => ?_⟩
        have hb := within_ok (n := 2 ^ 53) (hk.lins h) hw
        rw [val_combine] at hb ⊢
        rw [Int.mul_one, Int.mul_one] at hb ⊢
        exact add_whole (hm h) (hn h) hb
      · exact atomOf_ok hk h hv
    · exact atomOf_ok hk h hv
  | case3 a b iha ihb =>
    intro l v h hv
    unfold exact at h
    split at h
    · next la lb ha hb =>
      simp only at h
      split at h
      · next hw =>
        cases h
        obtain ⟨m, n, h1, h2, rfl⟩ := num2 hv
        obtain ⟨m', e1, hm⟩ := iha la _ ha h1
        obtain ⟨n', e2, hn⟩ := ihb lb _ hb h2
        cases e1; cases e2
        refine ⟨_, rfl, fun h => ?_⟩
        have hb := within_ok (n := 2 ^ 53) (hk.lins h) hw
        rw [val_combine] at hb ⊢
        rw [Int.mul_one, show ∀ x : Int, x * -1 = -x by omega, ← Int.sub_eq_add_neg] at hb ⊢
        exact sub_whole (hm h) (hn h) hb
      · exact atomOf_ok hk h hv
    · exact atomOf_ok hk h hv
  | case4 t => intro l v h hv; exact atomOf_ok hk h hv

theorem numPair_ok {ord} {k : Learned} (hk : LearnedOk P ρ k) {a b : Term} {x y : Lin} (h : numPair ord k a b = some (x, y)) {m n : Num}
    (ha : Evals P (tr [] ρ a) (.num m)) (hb : Evals P (tr [] ρ b) (.num n)) :
    ∀ h, m.whole = some (x.val (val P ρ h)) ∧ n.whole = some (y.val (val P ρ h)) := by
  unfold numPair at h
  split at h
  · next hx hy =>
    cases h
    obtain ⟨m', e1, hm⟩ := numLin_ok hk a _ _ hx ha
    obtain ⟨n', e2, hn⟩ := numLin_ok hk b _ _ hy hb
    cases e1; cases e2
    exact fun h => ⟨hm h, hn h⟩
  · cases h

theorem val_apart {h : C → Int} (x y : Lin) (e : Int) : (apart x y e).val (val P ρ h) = x.val (val P ρ h) - y.val (val P ρ h) + e := by
  unfold apart; rw [val_combine, val_combine, val_constant]; omega

/-- What a comparison of two numbers that can be read comes to. -/
theorem cmp_reads {ord} {k : Learned} (hk : LearnedOk P ρ k) {o : FC} {a b : Term} {x y : Lin} {r : Bool} (hp : numPair ord k a b = some (x, y))
    (h : Evals P (tr [] ρ (.prim (.fc o) [a, b])) (.bool r)) (g : C → Int) :
    (o = .lt → r = decide (x.val (val P ρ g) < y.val (val P ρ g))) ∧ (o = .le → r = decide (x.val (val P ρ g) ≤ y.val (val P ρ g))) ∧
    (o = .eq → r = decide (x.val (val P ρ g) = y.val (val P ρ g))) := by
  obtain ⟨m, n, h1, h2, rfl⟩ := cmp2 h
  obtain ⟨hm, hn⟩ := numPair_ok hk hp h1 h2 g
  obtain ⟨c1, c2, c3⟩ := cmp_whole hm hn
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> assumption

theorem numCon_ok {ord} {k : Learned} (hk : LearnedOk P ρ k) {c : Term} (hc : Tru P ρ c) (g : C → Int) : AllH (val P ρ g) (numCon ord k c) := by
  unfold numCon
  split
  · split
    · next hp =>
      have := (cmp_reads hk hp hc g).1 rfl
      apply allH_one; rw [val_apart]; simp at this; omega
    · intro l hl; cases hl
  · split
    · next hp =>
      have := (cmp_reads hk hp hc g).2.1 rfl
      apply allH_one; rw [val_apart]; simp at this; omega
    · intro l hl; cases hl
  · split
    · next hp =>
      have := (cmp_reads hk hp hc g).2.2 rfl
      simp at this
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> unfold Nonneg <;> rw [val_apart] <;> omega
    · intro l hl; cases hl
  · split
    · next hp =>
      have := (cmp_reads hk hp (evals_not_tr hc) g).1 rfl
      apply allH_one; rw [val_apart]; simp at this; omega
    · intro l hl; cases hl
  · split
    · next hp =>
      have := (cmp_reads hk hp (evals_not_tr hc) g).2.1 rfl
      apply allH_one; rw [val_apart]; simp at this; omega
    · intro l hl; cases hl
  · intro l hl; cases hl

/-- A fact `Number.isSafeInteger` says that its terms are whole, and how large they are. -/
theorem safeOf_ok {c t : Term} (hc : Tru P ρ c) (ht : t ∈ safeOf c) : ∃ n i, Evals P (tr [] ρ t) (.num n) ∧ n.whole = some i ∧ i.natAbs ≤ 2 ^ 53 - 1 := by
  unfold safeOf at ht
  split at ht
  · next as =>
    -- Only two arguments have a value.
    have two : ∃ a b, as = [a, b] := by
      simp only [Tru, tr, Op.canon] at hc
      obtain ⟨vs, h1, h2⟩ := evals_prim.1 hc
      match as, vs, h1, h2 with
      | [a, b], _, _, _ => exact ⟨a, b, rfl⟩
      | [], _, h1, h2 => simp only [trL, evalsL_nil] at h1; subst h1; simp [primSem] at h2
      | [a], _, h1, h2 =>
        obtain ⟨x, _, rfl, _, h4⟩ := evalsL_cons.1 h1
        simp only [trL, evalsL_nil] at h4; subst h4
        cases x <;> simp [primSem] at h2
      | a :: b :: c :: r, _, h1, h2 =>
        obtain ⟨x, _, rfl, _, h4⟩ := evalsL_cons.1 h1
        obtain ⟨y, _, rfl, _, h4⟩ := evalsL_cons.1 h4
        obtain ⟨z, _, rfl, _, h4⟩ := evalsL_cons.1 h4
        cases x <;> simp [primSem] at h2
    obtain ⟨a, b, rfl⟩ := two
    obtain ⟨m, n, h1, h2, h3⟩ := cmp2 hc
    have h3 : (m.safe && n.safe) = true := by
      rw [h3]; unfold FC.run; cases m.whole <;> cases n.whole <;> rfl
    simp only [Bool.and_eq_true] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨i, hi, hl⟩ := safe_whole h3.1; exact ⟨m, i, h1, hi, hl⟩
    · obtain ⟨i, hi, hl⟩ := safe_whole h3.2; exact ⟨n, i, h2, hi, hl⟩
  · cases ht

theorem bounds_ok {t : Term} {n : Num} {i : Int} (hv : Evals P (tr [] ρ t) (.num n)) (hi : n.whole = some i) (hl : i.natAbs ≤ 2 ^ 53 - 1) (g : C → Int) :
    AllH (val P ρ g) (boundsOf t) := by
  intro l h
  simp only [boundsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp only [Nonneg, Lin.val, sumOf, val_num hv hi] <;> omega

theorem grow_ok {ord} {k : Learned} (hk : LearnedOk P ρ k) {facts : List Term} (hf : ∀ t ∈ facts, Tru P ρ t) : LearnedOk P ρ (grow ord k facts) := by
  have hparts : ∀ c ∈ facts.flatMap conjs, Tru P ρ c := by
    intro c hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 hc
    exact conjs_tru t (hf t ht) c hc
  have hsafe : ∀ t ∈ (facts.flatMap conjs).flatMap safeOf, ∃ n i, Evals P (tr [] ρ t) (.num n) ∧ n.whole = some i ∧ i.natAbs ≤ 2 ^ 53 - 1 := by
    intro t ht
    obtain ⟨c, hc, ht⟩ := List.mem_flatMap.1 ht
    exact safeOf_ok (hparts c hc) ht
  have hwhole : ∀ c ∈ k.whole ++ ((facts.flatMap conjs).flatMap safeOf).map numKey, ∃ t n i, c = numKey t ∧ Evals P (tr [] ρ t) (.num n) ∧ n.whole = some i := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hk.whole c hc
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      obtain ⟨n, i, h1, h2, _⟩ := hsafe t ht
      exact ⟨t, n, i, rfl, h1, h2⟩
  unfold grow
  simp only
  generalize k.whole ++ ((facts.flatMap conjs).flatMap safeOf).map numKey = whole at hwhole
  have hstart : ∀ g, AllH (val P ρ g) (k.lins ++ facts.flatMap consOf ++ ((facts.flatMap conjs).flatMap safeOf).flatMap boundsOf) := by
    intro g
    refine allH_app (allH_app (hk.lins g) ?_) ?_
    · intro l hl
      obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
      exact cons_ok (hf t ht) l hl
    · intro l hl
      obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
      obtain ⟨n, i, h1, h2, h3⟩ := hsafe t ht
      exact bounds_ok h1 h2 h3 g l hl
  generalize k.lins ++ facts.flatMap consOf ++ ((facts.flatMap conjs).flatMap safeOf).flatMap boundsOf = start at hstart
  refine ⟨?_, hwhole⟩
  have go : ∀ (parts : List Term) (ls : List Lin), (∀ c ∈ parts, Tru P ρ c) → (∀ g, AllH (val P ρ g) ls) →
      ∀ g, AllH (val P ρ g) (parts.foldl (fun ls c => ls ++ numCon ord ⟨whole, ls⟩ c) ls) := by
    intro parts
    induction parts with
    | nil => intro ls _ h; exact h
    | cons c r ih =>
      intro ls hc hls
      exact ih _ (fun x hx => hc x (List.mem_cons_of_mem _ hx)) fun g => allH_app (hls g) (numCon_ok ⟨hls, hwhole⟩ (hc c (by simp)) g)
  exact go _ _ hparts hstart

theorem prove_ok {ord} (k : Learned) (g : Term) : LearnedOk P ρ k → prove ord k g = true →
    ∀ b, Evals P (tr [] ρ g) (.bool b) → b = true := by
  -- With the negated goal added, a "yes" says the negated goal is false.
  have no : ∀ {hyps : List Lin} {l : Lin} {h}, AllH (val P ρ h) hyps → infeasible ord (hyps ++ [l]) = true → ¬ 0 ≤ l.val (val P ρ h) := no_sol
  fun_induction prove ord k g with
  | case1 hyps b =>
    intro hh hp r hr
    simp only [tr, evals_bool] at hr; cases hr
    cases b with
    | true => rfl
    | false => simp at hp; exact absurd (hh.lins fun _ => 0) (infeasible_ok hp)
  | case2 hyps c a ih1 ih2 =>
    intro hh hp b hb
    simp only [Bool.and_eq_true] at hp
    simp only [tr, evals_ite] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih2 (grow_ok hh (by simpa using h1)) hp.2 b h2
    · exact absurd (ih1 hh hp.1 false h1) (by simp)
  | case3 hyps c a ih =>
    intro hh hp b hb
    simp only [tr, evals_ite] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih (grow_ok hh (by simpa using h1)) hp b h2
    · simp only [evals_bool] at h2; cases h2; rfl
  | case4 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 hb
    have := no (hh.lins fun _ => 0) hp
    rw [val_diff h1 h2] at this; simp [hval] at this h3 ⊢; rw [h3]; simp; omega
  | case5 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 hb
    have := no (hh.lins fun _ => 0) hp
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
      have e1 := no (hh.lins h) hp.1
      have e2 := no (hh.lins h) hp.2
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
      have e1 := no (hh.lins h) hp.1
      have e2 := no (hh.lins h) hp.2
      rw [val_diff h1 h2] at e1
      rw [val_diff h2 h1] at e2
      omega
  | case8 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.1 (evals_not_tr hb)
    have := no (hh.lins fun _ => 0) hp
    rw [val_diff h2 h1] at this; simp [hval] at this h3
    cases b <;> simp at h3 ⊢; omega
  | case9 hyps x y =>
    intro hh hp b hb
    obtain ⟨i, j, h1, h2, h3⟩ := cmp_tr.2 (evals_not_tr hb)
    have := no (hh.lins fun _ => 0) hp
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
      · have := no (hh.lins fun _ => 0) hp; rw [val_diff h2 h1] at this; omega
      · have := no (hh.lins fun _ => 0) hp; rw [val_diff h1 h2] at this; omega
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
      · have := no (hh.lins fun _ => 0) hp; rw [val_diff h2 h1] at this; omega
      · have := no (hh.lins fun _ => 0) hp; rw [val_diff h1 h2] at this; omega
  | case12 hyps x y lx ly hp =>
    intro hh h b hb
    have := no (hh.lins fun _ => 0) h
    rw [(cmp_reads hh hp hb fun _ => 0).1 rfl]
    rw [val_apart] at this; simp; omega
  | case13 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case14 hyps x y lx ly hp =>
    intro hh h b hb
    have := no (hh.lins fun _ => 0) h
    rw [(cmp_reads hh hp hb fun _ => 0).2.1 rfl]
    rw [val_apart] at this; simp; omega
  | case15 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case16 hyps x y lx ly hp =>
    intro hh h b hb
    simp only [Bool.and_eq_true] at h
    have h1 := no (hh.lins fun _ => 0) h.1
    have h2 := no (hh.lins fun _ => 0) h.2
    rw [(cmp_reads hh hp hb fun _ => 0).2.2 rfl]
    rw [val_apart] at h1 h2; simp; omega
  | case17 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case18 hyps x y lx ly hp =>
    intro hh h b hb
    simp only [Bool.and_eq_true] at h
    obtain ⟨m, n, h1, h2, rfl⟩ := cmp2 hb
    obtain ⟨hm, hn⟩ := numPair_ok hh hp h1 h2 fun _ => 0
    have b1 := within_ok (n := 2 ^ 53 - 1) (hh.lins fun _ => 0) h.1
    have b2 := within_ok (n := 2 ^ 53 - 1) (hh.lins fun _ => 0) h.2
    have s1 : m.safe = true := by unfold Num.safe; rw [hm]; simpa using b1
    have s2 : n.safe = true := by unfold Num.safe; rw [hn]; simpa using b2
    simp [FC.run, s1, s2]
  | case19 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case20 hyps x y lx ly hp =>
    intro hh h b hb
    have := no (hh.lins fun _ => 0) h
    have hb := (cmp_reads hh hp (evals_not_tr hb) fun _ => 0).1 rfl
    rw [val_apart] at this; cases b <;> simp at hb ⊢; omega
  | case21 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case22 hyps x y lx ly hp =>
    intro hh h b hb
    have := no (hh.lins fun _ => 0) h
    have hb := (cmp_reads hh hp (evals_not_tr hb) fun _ => 0).2.1 rfl
    rw [val_apart] at this; cases b <;> simp at hb ⊢; omega
  | case23 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case24 hyps x y lx ly hp =>
    intro hh h b hb
    have hb := (cmp_reads hh hp (evals_not_tr hb) fun _ => 0).2.2 rfl
    cases b with
    | true => rfl
    | false =>
      simp at hb
      simp only [Bool.or_eq_true] at h
      rcases h with h | h <;> have := no (hh.lins fun _ => 0) h <;> rw [val_apart] at this <;> omega
  | case25 hyps x y hp =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)
  | case26 hyps t =>
    intro hh h
    exact absurd (hh.lins fun _ => 0) (infeasible_ok h)

/-- **`arith` is sound.** If the facts are true and it says yes, the goal is true. -/
theorem decideArith_ok {ord} {facts : List Term} {g : Term} (hf : ∀ t ∈ facts, Tru P ρ t) (h : decideArith ord facts g = true)
    {b : Bool} (hb : Evals P (tr [] ρ g) (.bool b)) : b = true := by
  exact prove_ok _ g (grow_ok (k := ⟨[], []⟩) ⟨fun _ _ hl => (nomatch hl), fun _ hc => (nomatch hc)⟩ hf) h b hb

end TsProof
