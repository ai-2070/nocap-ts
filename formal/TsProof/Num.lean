/-
JavaScript numbers. A number is the 64 bits of a float, with one pattern for
`NaN`, so equality of `Num` is JavaScript's "same value".

The kernel computes number operations with the host's own arithmetic. Here
they are Lean's. No theorem looks inside them: evaluation and the normalizer
use the same function, and that is all that is needed.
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
  .of (match o with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .div => x / y
    | .mod => fmod x y
    | .min => if x.isNaN || y.isNaN then Float.nan else if x < y then x else if y < x then y else if a >>> 63 == 1 then x else y
    | .max => if x.isNaN || y.isNaN then Float.nan else if x < y then y else if y < x then x else if a >>> 63 == 1 then y else x)

def FC.run (o : FC) (a b : Num) : Bool :=
  match o with
  | .lt => a.float < b.float
  | .le => a.float <= b.float
  | .eq => a.float == b.float

end TsProof
