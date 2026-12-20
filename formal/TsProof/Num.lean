/-
JavaScript numbers. A number is the 64 bits of a float, with one pattern for
`NaN`, so equality of `Num` is JavaScript's "same value".

The kernel computes number operations with the host's own arithmetic. Here
they are Lean's, about which nothing can be proved: evaluation and the normalizer
use the same function, and for most of them that is all that is needed.

`arith` reads sums and comparisons of whole numbers, so those have to be what
they are on integers. Here they are computed on integers, from the bits, as long
as the result is one that a float holds exactly. `conformance.ts` compares all of
it with JavaScript's.
-/
namespace TsProof

abbrev Num := UInt64

def Num.of (x : Float) : Num := if x.isNaN then 0x7ff8000000000000 else x.toBits
def Num.float (n : Num) : Float := Float.ofBits n

/-- Operations on one number. -/
inductive F1 where
  | neg | floor | ceil | trunc | round | abs | sign | sqrt
  deriving Repr, DecidableEq, Inhabited
/-- Operations on two numbers. -/
inductive F2 where
  | add | sub | mul | div | mod | min | max
  deriving Repr, DecidableEq, Inhabited
/-- Comparisons, as IEEE 754 has them: `NaN` equals nothing and `0` equals `-0`. -/
inductive FC where
  | lt | le | eq
  /-- Both are whole numbers of at most `2 ^ 53 - 1` either way: `Number.isSafeInteger`. -/
  | safe
  deriving Repr, DecidableEq, Inhabited

/-- Sign, mantissa and exponent of a finite float: `± m * 2 ^ e`. -/
def split (n : Num) : Bool × Nat × Int :=
  let e := ((n >>> 52) &&& 0x7ff).toNat
  let m := (n &&& 0xfffffffffffff).toNat
  (n >>> 63 == 1, if e == 0 then m else m + 2 ^ 52, if e == 0 then -1074 else (e : Int) - 1075)

/-- `x % y`: exact, with the sign of `x`. -/
def fmod (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then Float.nan
  else if y.isInf || x == 0 then x
  else
    let (s, ma, ea) := split (Num.of x)
    let (_, mb, eb) := split (Num.of y)
    let e := min ea eb
    let r := (ma * 2 ^ (ea - e).toNat) % (mb * 2 ^ (eb - e).toNat)
    let k := if r == 0 then 0 else r.log2 - 52
    let v := Float.scaleB (Float.ofNat (r >>> k)) (e + k)
    if s then -v else v

/-! ### Whole numbers -/

/-- The whole number that 63 bits without the sign are, up to `2 ^ 53`. -/
def natOf (u : Nat) : Option Nat :=
  let e := u / 2 ^ 52
  let m := u % 2 ^ 52
  if e = 0 then (if m = 0 then some 0 else none)
  else if e < 1023 then none
  else if e ≤ 1075 then (if (2 ^ 52 + m) % 2 ^ (1075 - e) = 0 then some ((2 ^ 52 + m) / 2 ^ (1075 - e)) else none)
  else if e = 1076 ∧ m = 0 then some (2 ^ 53)
  else none

/-- The bits of a whole number of at most `2 ^ 53`. -/
def bitsOf (a : Nat) : Nat :=
  if a = 0 then 0
  else if a.log2 ≤ 52 then (a.log2 + 1023) * 2 ^ 52 + (a * 2 ^ (52 - a.log2) - 2 ^ 52)
  else 1076 * 2 ^ 52

def Num.neg0 : Num := 0x8000000000000000
/-- Is the sign bit set? -/
def Num.signed (n : Num) : Bool := decide (2 ^ 63 ≤ n.toNat)

/-- The whole number that a number is, if it is one of at most `2 ^ 53` either way. Both zeros are 0. -/
def Num.whole (n : Num) : Option Int :=
  (natOf (n.toNat % 2 ^ 63)).map fun a => if n.signed then -(a : Int) else a

def Num.ofInt (i : Int) : Num :=
  UInt64.ofNat (if i < 0 then 2 ^ 63 + bitsOf i.natAbs else bitsOf i.natAbs)

theorem bitsOf_lt {a : Nat} : bitsOf a < 2 ^ 63 := by
  unfold bitsOf
  split
  · omega
  · next h0 =>
    split
    · next hk =>
      have h1 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
      have h2 : a * 2 ^ (52 - a.log2) < 2 ^ (a.log2 + 1) * 2 ^ (52 - a.log2) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      rw [← Nat.pow_add, show a.log2 + 1 + (52 - a.log2) = 53 by omega] at h2
      have : (a.log2 + 1023) * 2 ^ 52 ≤ 1075 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

theorem natOf_bitsOf {a : Nat} (h : a ≤ 2 ^ 53) : natOf (bitsOf a) = some a := by
  by_cases h0 : a = 0
  · subst h0; simp [bitsOf, natOf]
  have hlo : 2 ^ a.log2 ≤ a := Nat.log2_self_le h0
  have hhi : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  by_cases hk : a.log2 ≤ 52
  · have h1 : 2 ^ a.log2 * 2 ^ (52 - a.log2) ≤ a * 2 ^ (52 - a.log2) := Nat.mul_le_mul_right _ hlo
    have h2 : a * 2 ^ (52 - a.log2) < 2 ^ (a.log2 + 1) * 2 ^ (52 - a.log2) := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show a.log2 + (52 - a.log2) = 52 by omega] at h1
    rw [← Nat.pow_add, show a.log2 + 1 + (52 - a.log2) = 53 by omega] at h2
    have hb : bitsOf a = (a.log2 + 1023) * 2 ^ 52 + (a * 2 ^ (52 - a.log2) - 2 ^ 52) := by simp [bitsOf, h0, hk]
    have he : bitsOf a / 2 ^ 52 = a.log2 + 1023 := by omega
    have hm : bitsOf a % 2 ^ 52 = a * 2 ^ (52 - a.log2) - 2 ^ 52 := by omega
    have hs : 2 ^ 52 + (a * 2 ^ (52 - a.log2) - 2 ^ 52) = a * 2 ^ (1075 - (a.log2 + 1023)) := by
      rw [show 1075 - (a.log2 + 1023) = 52 - a.log2 by omega]; omega
    unfold natOf
    simp only [he, hm]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hs, Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    simp
  · have : a.log2 = 53 := by
      have : a.log2 ≤ 53 := by
        have := (Nat.log2_lt h0 (k := 54)).2 (by omega)
        omega
      omega
    rw [this] at hlo
    have ha : a = 2 ^ 53 := by omega
    subst ha
    have hb : bitsOf (2 ^ 53) = 1076 * 2 ^ 52 := by simp only [bitsOf, hk]; simp
    rw [hb]; unfold natOf; simp

theorem whole_ofInt {i : Int} (h : i.natAbs ≤ 2 ^ 53) : (Num.ofInt i).whole = some i := by
  have hb := @bitsOf_lt i.natAbs
  unfold Num.whole Num.signed Num.ofInt
  by_cases hi : i < 0
  · have hn : (UInt64.ofNat (2 ^ 63 + bitsOf i.natAbs)).toNat = 2 ^ 63 + bitsOf i.natAbs := by
      rw [UInt64.toNat_ofNat']; omega
    simp only [hi, ite_true, hn]
    rw [show (2 ^ 63 + bitsOf i.natAbs) % 2 ^ 63 = bitsOf i.natAbs by omega, natOf_bitsOf h]
    simp; omega
  · have hn : (UInt64.ofNat (bitsOf i.natAbs)).toNat = bitsOf i.natAbs := by
      rw [UInt64.toNat_ofNat']; omega
    simp only [hi, ite_false, hn]
    rw [Nat.mod_eq_of_lt hb, natOf_bitsOf h]
    have : ¬ 2 ^ 63 ≤ bitsOf i.natAbs := by omega
    simp [this]; omega

theorem whole_neg0 : Num.neg0.whole = some 0 := by decide

/-- A sum of whole numbers, if a float holds it exactly. Two negative zeros make one. -/
def addWhole (a b : Num) : Option Num :=
  match a.whole, b.whole with
  | some i, some j => if (i + j).natAbs ≤ 2 ^ 53 then some (if i + j = 0 ∧ a.signed ∧ b.signed then Num.neg0 else Num.ofInt (i + j)) else none
  | _, _ => none
/-- The same for a difference: `-0 - 0` is `-0`. -/
def subWhole (a b : Num) : Option Num :=
  match a.whole, b.whole with
  | some i, some j => if (i - j).natAbs ≤ 2 ^ 53 then some (if i - j = 0 ∧ a.signed ∧ ¬ b.signed then Num.neg0 else Num.ofInt (i - j)) else none
  | _, _ => none

def F1.run (o : F1) (a : Num) : Num :=
  let x := a.float
  .of (match o with
    | .neg => -x
    | .floor => x.floor
    | .ceil => x.ceil
    | .trunc => if x < 0 then x.ceil else x.floor
    | .round => if x - x.floor >= 0.5 then x.ceil else x.floor
    | .abs => x.abs
    | .sign => if x > 0 then 1 else if x < 0 then -1 else x
    | .sqrt => x.sqrt)

def F2.run (o : F2) (a b : Num) : Num :=
  let x := a.float
  let y := b.float
  let whole := match o with
    | .add => addWhole a b
    | .sub => subWhole a b
    | _ => none
  whole.getD <| .of (match o with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .div => x / y
    | .mod => fmod x y
    | .min => if x.isNaN || y.isNaN then Float.nan else if x < y then x else if y < x then y else if a >>> 63 == 1 then x else y
    | .max => if x.isNaN || y.isNaN then Float.nan else if x < y then y else if y < x then x else if a >>> 63 == 1 then y else x)

/-- Is this a whole number whose neighbours are floats too? -/
def Num.safe (a : Num) : Bool :=
  match a.whole with
  | some i => decide (i.natAbs ≤ 2 ^ 53 - 1)
  | none => false

def FC.run (o : FC) (a b : Num) : Bool :=
  match o, a.whole, b.whole with
  | .lt, some i, some j => decide (i < j)
  | .le, some i, some j => decide (i ≤ j)
  | .eq, some i, some j => decide (i = j)
  | .lt, _, _ => a.float < b.float
  | .le, _, _ => a.float <= b.float
  | .eq, _, _ => a.float == b.float
  | .safe, _, _ => a.safe && b.safe

/-! ### What `arith` needs to know of them -/

theorem add_whole {a b : Num} {i j : Int} (ha : a.whole = some i) (hb : b.whole = some j) (h : (i + j).natAbs ≤ 2 ^ 53) :
    (F2.run .add a b).whole = some (i + j) := by
  simp only [F2.run, addWhole, ha, hb, h, ite_true, Option.getD_some]
  split
  · next hz => rw [whole_neg0, hz.1]
  · exact whole_ofInt h

theorem sub_whole {a b : Num} {i j : Int} (ha : a.whole = some i) (hb : b.whole = some j) (h : (i - j).natAbs ≤ 2 ^ 53) :
    (F2.run .sub a b).whole = some (i - j) := by
  simp only [F2.run, subWhole, ha, hb, h, ite_true, Option.getD_some]
  split
  · next hz => rw [whole_neg0, hz.1]
  · exact whole_ofInt h

theorem cmp_whole {a b : Num} {i j : Int} (ha : a.whole = some i) (hb : b.whole = some j) :
    FC.run .lt a b = decide (i < j) ∧ FC.run .le a b = decide (i ≤ j) ∧ FC.run .eq a b = decide (i = j) := by
  simp [FC.run, ha, hb]

theorem safe_whole {a : Num} (h : a.safe = true) : ∃ i, a.whole = some i ∧ i.natAbs ≤ 2 ^ 53 - 1 := by
  unfold Num.safe at h
  split at h
  · next i hi => exact ⟨i, hi, by simpa using h⟩
  · cases h

end TsProof
