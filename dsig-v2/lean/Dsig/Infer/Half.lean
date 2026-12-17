/-! # `Dsig.Infer.Half`: the number formats and tables of the reference forward pass

The reference computation (`Dsig.Infer.Reference`) holds every activation as an IEEE
`binary16` code and computes every operation exactly on the dyadic values it reads, rounding
once, to nearest with ties to even, where the operation's output is stored. This module fixes
those formats and the tables:

* `Half` codes (`UInt16`). `toQ24` is a code's value times `2^24`, an integer (`binary16`'s
  smallest subnormal is `2^-24`). `ofRatio a d sh` is the code nearest `a / (d * 2^sh)`, ties to
  even, saturating at `±65504`; the codes with exponent field 31 are never produced, and read as
  the integers the normal formula gives them.
* `rneShr`, `rneDiv`: an integer quotient rounded to nearest, ties to even, sign-symmetric for
  `Int`.
* `F32`: a `binary32` weight as an integer at a scale shared by its tensor (`F32.tensor`).
* `HP`: real constants and functions at scale `2^128` (`ln 2`, `π`, `exp`, `log`, `cos`,
  `sin`), computed by series in integer arithmetic until the next term is zero. These define
  the table entries and the rotary angles: an entry is `ofRatio` of the series value, which is
  within `2^-120` relative of the real function, so it is the correctly rounded value except
  where the real value lies within that distance of a rounding boundary.
* `Tables`: SiLU, the sigmoid, softplus and `exp` as 65,536-entry tables from a `binary16` code
  to a `binary16` code, and `expQ24` (`exp` of a non-positive input, times `2^24`, rounded to an
  integer) for the delta-net decay. Inputs above 64 or below -64 take the value their rounding
  has for every such input (`silu x = softplus x = x`, `sigmoid x = 1`, `silu = softplus =
  sigmoid = exp = 0` below -64; `exp` saturates above 12), so the series runs only on
  `[-64, 64]`.
-/
namespace Dsig.Infer.Half

set_option autoImplicit false

/-! ## Rounding -/

/-- `a / 2^s`, rounded to nearest, ties to even. -/
def rneShr (a : Nat) (s : Nat) : Nat :=
  if s = 0 then a else
  let q := a >>> s
  let r := a - (q <<< s)
  let h := 1 <<< (s - 1)
  if r > h ∨ (r = h ∧ q % 2 = 1) then q + 1 else q

/-- `a / d`, rounded to nearest, ties to even (`d > 0`). -/
def rneDiv (a d : Nat) : Nat :=
  let q := a / d
  let r := a % d
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

/-- `v / 2^s`, rounded to nearest, ties to even, symmetric in the sign. -/
def rneShrInt (v : Int) (s : Nat) : Int :=
  if v < 0 then -((rneShr v.natAbs s : Nat) : Int) else (rneShr v.natAbs s : Int)

/-- `v * 2^-s` for an integer shift of either sign, rounded as `rneShrInt`. -/
def rneScale (v : Int) (s : Int) : Int :=
  if s ≥ 0 then rneShrInt v s.toNat else v * (2 ^ (-s).toNat : Nat)

/-- `a ≥ d * 2^k` for an integer `k`. -/
def geScaled (a d : Nat) (k : Int) : Bool :=
  if k ≥ 0 then a ≥ d <<< k.toNat else a <<< (-k).toNat ≥ d

/-- `a / d` rounded to nearest, ties to even, for an integer `t` folded into the denominator:
`a / (d * 2^t)`. -/
def rneRatio (a d : Nat) (t : Int) : Nat :=
  if t ≥ 0 then rneDiv a (d <<< t.toNat) else rneDiv (a <<< (-t).toNat) d

/-! ## `binary16` -/

/-- The largest finite `binary16` magnitude code (`65504`). -/
def maxCode : UInt16 := 0x7BFF

/-- The magnitude code nearest `a / (d * 2^sh)` (`d > 0`), ties to even, saturating at 65504. -/
def magCode (a d : Nat) (sh : Int) : UInt16 :=
  if a = 0 then 0 else
  let L : Int := (Nat.log2 a : Int) - (Nat.log2 d : Int) - sh
  -- `⌊log2 (a / (d 2^sh))⌋` is `L` or `L - 1`.
  let E := if geScaled a d (sh + L) then L else L - 1
  let E' := max E (-14)
  if E' > 15 then maxCode else
  let r := rneRatio a d (sh + E' - 10)
  if r < 1024 then r.toUInt16 else
  let (r, E') := if r = 2048 then (1024, E' + 1) else (r, E')
  if E' > 15 then maxCode else ((((E' + 15).toNat) <<< 10) ||| (r - 1024)).toUInt16

/-- The code nearest `v / (d * 2^sh)`, ties to even, saturating; zero is `+0`. -/
def ofRatio (v : Int) (d : Nat) (sh : Int) : UInt16 :=
  let m := magCode v.natAbs d sh
  if v < 0 ∧ m ≠ 0 then m ||| 0x8000 else m

/-- The code nearest `v * 2^-sh`. -/
def ofScaled (v : Int) (sh : Int) : UInt16 := ofRatio v 1 sh

/-- The magnitude of a code times `2^24`. -/
def magQ24 (c : UInt16) : Nat :=
  let m := (c &&& 0x3FF).toNat
  let e := ((c >>> 10) &&& 0x1F).toNat
  if e = 0 then m else (1024 + m) <<< (e - 1)

/-- A code's value times `2^24`. -/
def toQ24 (c : UInt16) : Int :=
  if c &&& 0x8000 ≠ 0 then -(magQ24 c : Int) else (magQ24 c : Int)

/-! ## `binary32` weights -/

/-- A `binary32` value as `(m, e)` with value `m * 2^e` (finite inputs). -/
def f32Parts (b : UInt32) : Int × Int :=
  let e8 := ((b >>> 23) &&& 0xFF).toNat
  let m := (b &&& 0x7FFFFF).toNat
  let (mm, ee) : Nat × Int := if e8 = 0 then (m, -149) else (m + 0x800000, (e8 : Int) - 150)
  ((if b &&& 0x80000000 ≠ 0 then -(mm : Int) else mm), ee)

/-- A `binary32` tensor as integers at one scale: entry `i` is `w[i] / 2^scale`. -/
structure F32 where
  w : Array Int
  scale : Nat
  deriving Inhabited

/-- The integers of `binary32` bits at the smallest scale that holds every entry exactly. -/
def F32.tensor (bits : Array UInt32) : F32 :=
  let parts := bits.map f32Parts
  let s : Nat := parts.foldl (fun acc (m, e) => if m = 0 then acc else max acc (-e).toNat) 0
  { w := parts.map (fun (m, e) => m * (2 ^ (e + s).toNat : Nat)), scale := s }

/-! ## Real functions at scale `2^128` -/

namespace HP

def P : Nat := 128
def one : Int := 2 ^ 128

/-- `atanh (1 / n)` at scale `2^P`. -/
def atanhInv (n : Nat) : Int := Id.run do
  let mut pw : Nat := (2 ^ 128 : Nat) / n
  let mut sum : Nat := 0
  let mut j := 0
  for _ in [0:200] do
    if pw = 0 then break
    sum := sum + pw / (2 * j + 1)
    pw := pw / (n * n)
    j := j + 1
  return sum

/-- `atan (1 / n)` at scale `2^P`. -/
def atanInv (n : Nat) : Int := Id.run do
  let mut pw : Nat := (2 ^ 128 : Nat) / n
  let mut sum : Int := 0
  let mut j := 0
  for _ in [0:200] do
    if pw = 0 then break
    let t : Int := (pw / (2 * j + 1) : Nat)
    sum := if j % 2 = 0 then sum + t else sum - t
    pw := pw / (n * n)
    j := j + 1
  return sum

/-- `ln 2`. -/
def ln2 : Int := 2 * atanhInv 3

/-- `π` (Machin). -/
def pi : Int := 16 * atanInv 5 - 4 * atanInv 239

/-- `exp (X / 2^P)` as `(E, k)`: the value is `E * 2^(k - P)` with `E` within a factor `√2` of
`2^P`. -/
def exp (X : Int) : Int × Int := Id.run do
  let l := ln2
  let k := (X + l / 2) / l
  let r := X - k * l
  let mut term : Int := one
  let mut sum : Int := one
  for n in [1:120] do
    term := (term * r) / ((n : Int) * one)
    if term = 0 then break
    sum := sum + term
  return (sum, k)

/-- `log (Y * 2^-s)` at scale `2^P` (`Y > 0`). -/
def log (Y : Nat) (s : Int) : Int := Id.run do
  let lg := Nat.log2 Y
  let n : Int := (lg : Int) - s
  let M : Int := if lg ≤ 128 then (Y <<< (128 - lg) : Nat) else (Y >>> (lg - 128) : Nat)
  let t := ((M - one) * one) / (M + one)
  let t2 := (t * t) / one
  let mut pw := t
  let mut sum : Int := 0
  let mut j : Nat := 0
  for _ in [0:200] do
    if pw = 0 then break
    sum := sum + pw / ((2 * j + 1 : Nat) : Int)
    pw := (pw * t2) / one
    j := j + 1
  return n * ln2 + 2 * sum

/-- `(cos (A / 2^P), sin (A / 2^P))` at scale `2^P`. -/
def cosSin (A : Int) : Int × Int := Id.run do
  let twoPi := 2 * pi
  let k := (A + pi) / twoPi
  let r := A - k * twoPi
  let mut c : Int := one
  let mut s : Int := r
  let mut tc : Int := one
  let mut ts : Int := r
  let r2 := (r * r) / one
  for j in [1:120] do
    tc := -(tc * r2) / (((2 * j - 1) * (2 * j) : Nat) * one)
    ts := -(ts * r2) / (((2 * j) * (2 * j + 1) : Nat) * one)
    if tc = 0 ∧ ts = 0 then break
    c := c + tc
    s := s + ts
  return (c, s)

end HP

/-! ## Tables -/

/-- A code's value at scale `2^P`. -/
def toHP (c : UInt16) : Int := toQ24 c * (2 ^ (HP.P - 24) : Nat)

/-- `1 + exp (X / 2^P)` as an exact ratio `num / den` of the series value. -/
def onePlusExp (X : Int) : Nat × Nat :=
  let (E, k) := HP.exp X
  let E := E.toNat
  let one := (2 ^ HP.P : Nat)
  if k ≥ 0 then (one + (E <<< k.toNat), one) else ((one <<< (-k).toNat) + E, one <<< (-k).toNat)

/-- The sigmoid, `1 / (1 + exp (-x))`. -/
def sigmoidEntry (c : UInt16) : UInt16 :=
  let x := toQ24 c
  if x > 64 * 2 ^ 24 then ofRatio 1 1 0
  else if x < -64 * 2 ^ 24 then 0
  else let (n, d) := onePlusExp (-toHP c); ofRatio d n 0

/-- SiLU, `x / (1 + exp (-x))`. -/
def siluEntry (c : UInt16) : UInt16 :=
  let x := toQ24 c
  if x > 64 * 2 ^ 24 then c
  else if x < -64 * 2 ^ 24 then 0
  else let (n, d) := onePlusExp (-toHP c); ofRatio (x * d) n 24

/-- Softplus, `log (1 + exp x)`. -/
def softplusEntry (c : UInt16) : UInt16 :=
  let x := toQ24 c
  if x > 64 * 2 ^ 24 then c
  else if x < -64 * 2 ^ 24 then 0
  else
    let (n, d) := onePlusExp (toHP c)
    -- `log (n / d)` with `d` a power of two.
    ofScaled (HP.log n (Nat.log2 d)) HP.P

/-- `exp x`, saturating above 12. -/
def expEntry (c : UInt16) : UInt16 :=
  let x := toQ24 c
  if x > 12 * 2 ^ 24 then maxCode
  else if x < -64 * 2 ^ 24 then 0
  else let (E, k) := HP.exp (toHP c); ofScaled E ((HP.P : Int) - k)

/-- `exp (min x 0) * 2^24`, rounded to an integer: the delta-net decay, at most `2^24`. -/
def expQ24Entry (c : UInt16) : Int :=
  let x := toQ24 c
  if x ≥ 0 then 2 ^ 24
  else if x < -64 * 2 ^ 24 then 0
  else let (E, k) := HP.exp (toHP c); rneScale E ((HP.P : Int) - k - 24)

/-- The tables of one reference computation. -/
structure Tables where
  silu : Array UInt16
  sigmoid : Array UInt16
  softplus : Array UInt16
  exp : Array UInt16
  expQ24 : Array Int

/-- Tabulate over every code. -/
def tabulate {α : Type} (f : UInt16 → α) : Array α := Id.run do
  let mut out := Array.mkEmpty 65536
  for i in [0:65536] do
    out := out.push (f i.toUInt16)
  return out

/-- Build every table (about a second each, compiled). -/
def Tables.build (_ : Unit) : Tables :=
  let t1 := Task.spawn fun _ => tabulate siluEntry
  let t2 := Task.spawn fun _ => tabulate sigmoidEntry
  let t3 := Task.spawn fun _ => tabulate softplusEntry
  let t4 := Task.spawn fun _ => tabulate expEntry
  let t5 := Task.spawn fun _ => tabulate expQ24Entry
  { silu := t1.get, sigmoid := t2.get, softplus := t3.get, exp := t4.get, expQ24 := t5.get }

/-! ## Checks -/

#guard ofScaled (2 ^ 24) 24 = 0x3C00
#guard ofScaled (65504 * 2 ^ 24) 24 = 0x7BFF
#guard ofScaled (70000 * 2 ^ 24) 24 = 0x7BFF
#guard ofScaled 1 24 = 0x0001
#guard ofScaled (-(2 ^ 24)) 24 = 0xBC00
-- `1 + 2^-11` is a tie between `1` and `1 + 2^-10`: even is `1`.
#guard ofScaled (2 ^ 24 + 2 ^ 13) 24 = 0x3C00
#guard ofScaled (2 ^ 24 + 3 * 2 ^ 13) 24 = 0x3C02
#guard toQ24 0x3C00 = 2 ^ 24
#guard toQ24 0x0001 = 1
#guard toQ24 0x7BFF = 65504 * 2 ^ 24
#guard (List.range 2048).all fun i =>
  let c := (i * 31).toUInt16 &&& 0x7BFF
  ofScaled (toQ24 c) 24 = c
#guard rneShrInt (-3) 1 = -2
#guard rneShrInt 5 1 = 2
#guard rneShrInt 7 1 = 4
#guard expEntry 0 = 0x3C00
#guard sigmoidEntry 0 = 0x3800
#guard siluEntry 0x3C00 = ofRatio 7311 10000 0
-- `ln 2 = 0.693147180559945309417232121458176568…`
#guard HP.ln2 / 2 ^ 64 = 12786308645202655659
-- `π = 3.14159265358979323846264338327950288…`
#guard HP.pi / 2 ^ 64 = 57952155664616982739

end Dsig.Infer.Half
