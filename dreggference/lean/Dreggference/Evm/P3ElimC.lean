/-! # Elimination as scalar code

Forward elimination of `n` vectors on their coordinates `0 .. R`, and the
check that the vectors it leaves are triangular: vector `k` reads one at
coordinate `k` and zero below it, for every `k < R`. Written so that
`lean -c` turns it into C that needs no Lean runtime: every value is a
`UInt64`, every loop a tail call, and the vectors live behind a token whose
operations `Ops` supplies. The hiding screen of the S03 and ExitP packets
(`P3HidingScreen`) runs it over `GF(2^64)` for the high and low sides and
over `GF(2)` for the wire bits, with the operations in Rust, the field
multiply being the carry-less multiply instruction.

`P3ElimModel` states what it computes at the model instance, whose token is
a table of vectors over a commutative ring and whose operations are the
ring's: every vector the elimination leaves is in each set of vectors that
contains the inputs and is closed under adding a multiple of one vector to
another and under scaling (`elim_closed`), and when the check accepts, every
unit vector on the coordinates `0 .. R` is in each such set (`units_of_tri`).
The pivot it chooses, the scaling and the inverse it scales by are never
assumed to be right: a wrong one leaves the check refusing.

An elimination reads whether an entry is zero, so unlike the key evaluator
(`Dsig.Sheetpan.KeyWeightC`) its operations are not straight-line. Every
read returns the token with the answer in it (`flag`) and the next operation
takes that token, so the compiled code keeps the reads and the writes in the
order written: no operation can move past one whose token it consumes.

The module imports nothing beyond the prelude. The operations are a type
class specialised at each use and `never_extract`.

## The operations

* `test m i j`: whether entry `j` of vector `i` is nonzero, as `flag`.
* `testOne m i j`: whether that entry is one, as `flag`.
* `swap m a b`: exchange vectors `a` and `b`.
* `norm m i j`: scale vector `i` by the inverse of its entry `j`.
* `clear m t j k`: subtract from vector `t` its entry `j` times vector `k`.
-/

namespace Dreggference.Evm.P3ElimC

set_option autoImplicit false

/-- The operations the elimination is written over. -/
class Ops (M : Type) where
  test : M → UInt64 → UInt64 → M
  testOne : M → UInt64 → UInt64 → M
  flag : M → Bool
  swap : M → UInt64 → UInt64 → M
  norm : M → UInt64 → UInt64 → M
  clear : M → UInt64 → UInt64 → UInt64 → M

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

section ops

variable {M : Type} [Ops M]

/-- The first vector from `i` on whose entry `j` is nonzero, or `n`. -/
@[specialize] def search (m : M) (n j i : UInt64) : UInt64 :=
  if h : i < n then
    let m1 := Ops.test m i j
    if Ops.flag m1 then i else search m1 n j (i + 1)
  else n
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- Clear entry `j` of the vectors from `t` to `n` by vector `k`. -/
@[specialize] def clearFrom (n j k : UInt64) (m : M) (t : UInt64) : M :=
  if h : t < n then
    let m1 := Ops.test m t j
    clearFrom n j k (if Ops.flag m1 then Ops.clear m1 t j k else m1) (t + 1)
  else m
termination_by (n - t).toNat
decreasing_by exact sub_succ_lt h

/-- Forward elimination on the coordinates `j .. R`, the vectors below `k`
    being the pivots already taken. -/
@[specialize] def elimFrom (n R : UInt64) (m : M) (j k : UInt64) : M :=
  if h : j < R then
    let s := search m n j k
    if s < n then
      elimFrom n R (clearFrom n j k (Ops.norm (Ops.swap m k s) k j) (k + 1)) (j + 1) (k + 1)
    else elimFrom n R m (j + 1) k
  else m
termination_by (R - j).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- Entries `j .. k` of vector `k` are zero. -/
@[specialize] def zeroBelow (m : M) (k j : UInt64) : Bool :=
  if h : j < k then
    let m1 := Ops.test m k j
    !Ops.flag m1 && zeroBelow m1 k (j + 1)
  else true
termination_by (k - j).toNat
decreasing_by exact sub_succ_lt h

/-- Vectors `k .. R` read one at their own index and zero below it. -/
@[specialize] def triFrom (m : M) (R k : UInt64) : Bool :=
  if h : k < R then
    let m1 := Ops.testOne m k k
    Ops.flag m1 && zeroBelow m1 k 0 && triFrom m1 R (k + 1)
  else true
termination_by (R - k).toNat
decreasing_by exact sub_succ_lt h

/-- Eliminate `n` vectors on the coordinates `0 .. R` and check that the
    result is triangular there. -/
@[specialize] def full (m : M) (n R : UInt64) : Bool :=
  R ≤ n && triFrom (elimFrom n R m 0 0) R 0

end ops

end Dreggference.Evm.P3ElimC
