import Dsig.Cost.Opening

/-!
# Sizing a plan row: the proximity witness and the least query count

A plan row (`BinPcsPlan.Row`) carries its proximity witness `(agreement, mcaM, mcaD)` and its query
count; `Row.meets` checks them and `Row.tight` that one query fewer fails. This module finds them
for any shape, so that a row can be proposed rather than only checked:

* `leastProximity w r f`: the least agreement at which `BinPcsAffine.proximity` holds, with the
  least feasible multiplicity `m` and its least `D` at the smallest level (`accounting.rs`,
  `least_proximity`, `interpolation`, `smallest_big_d`). A `Float` ratio steers the search for `D`
  exactly as the Rust's `f64` one does; every acceptance is the exact `interpolationHolds`.
* `leastQueries r`: the least count in `1..4096` at which `Row.levelOk` holds (`least_affine_queries`).
* `sizeRow`: the row of a shape at a target, both found; `Row.meets` and `Row.tight` remain the
  check, and a sized row is used only after they hold.
-/

namespace Dsig.Cost

open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan Dsig.ConcreteSecurity.BinPcsAffine

/-- The ratio of the two sides of (4.5), to steer the search for `D` (`interpolation_ratio`). -/
def interpolationRatio (n d a m bigD : Float) : Float :=
  let bigM := min bigD ((m * a - bigD - 1) / d).floor
  if bigM < 1 then 0 else
  let c := m * a - bigD
  let e := bigD + 1
  let sums := fun (j : Float) => (j + 1, j * (j + 1) / 2, j * (j + 1) * (2 * j + 1) / 6)
  let (s0, s1, s2) := sums bigM
  let (t0, t1, t2) := sums (min (m - 1) bigM)
  (c * e * s0 + d * s2 - (c + d * e) * s1) / (n * (m * e * t0 + t2 - (m + e) * t1))

/-- The least `n` in `[lo, hi]` with `p n`, by bisection, when `p hi` holds and `p` is monotone. -/
def bisect (p : Nat → Bool) (lo hi : Nat) : Nat := Id.run do
  let mut x := lo
  let mut y := hi
  for _ in [0:128] do
    if x < y then
      let mid := x + (y - x) / 2
      if p mid then y := mid else x := mid + 1
    else break
  return x

/-- For multiplicity `m`, the least `D` satisfying (4.5) (`smallest_big_d`). -/
def smallestBigD (n d a m : Nat) : Option Nat := Id.run do
  if m * a < 1 then return none
  let lo := max ((m * a - 1) / d) 1
  let hi := m * a / 2
  if hi ≤ lo then return none
  let ratio := fun (x : Nat) => interpolationRatio n.toFloat d.toFloat a.toFloat m.toFloat x.toFloat
  let mut x := lo
  let mut y := hi
  for _ in [0:256] do
    if y - x > 3 then
      let x1 := x + (y - x) / 3
      let y1 := y - (y - x) / 3
      if ratio x1 < ratio y1 then x := x1 + 1 else y := y1
    else break
  let holds := fun D => (interpolationHolds n d a m D).isSome
  match (List.range (y + 1 - x)).find? (fun i => holds (x + i)) with
  | none => return none
  | some i => return some (bisect holds lo (x + i))

/-- The most multiplicity the search tries (`MAX_MULTIPLICITY`). -/
def maxMultiplicity : Nat := 2 ^ 20

/-- The pair `(m, D)` with the least feasible `m` and its least `D` at `(n, d, A)` (`interpolation`). -/
def interpolation (n d a : Nat) : Option (Nat × Nat) := Id.run do
  if a * a ≤ n * d then return none
  let gap := a * a - n * d
  let mut lo := max (n * d / gap) 1
  let mut hi := lo
  for _ in [0:64] do
    if hi ≤ maxMultiplicity && (smallestBigD n d a hi).isNone then
      lo := hi + 1
      hi := hi * 2
    else break
  if hi > maxMultiplicity || (smallestBigD n d a hi).isNone then return none
  let m := bisect (fun m => (smallestBigD n d a m).isSome) lo hi
  return (smallestBigD n d a m).map (m, ·)

/-- The witness at agreement `c`: `(m, D)` from the smallest level, checked at every level
(`proximity_at`). -/
def proximityAt (w r f c : Nat) : Option (Nat × Nat) := do
  let (n, d, a) ← level w r f c (w - f)
  let (m, bigD) ← interpolation n d a
  let _ ← proximity w r f c m bigD
  return (m, bigD)

/-- The least agreement at which the analysis holds, with its pair (`least_proximity`). -/
def leastProximity (w r f : Nat) : Option (Nat × Nat × Nat) := do
  let top := 2 ^ agreementBits
  let _ ← proximityAt w r f top
  let lo := ceilSqrt (2 ^ (2 * agreementBits - r)) - 1
  let c := bisect (fun c => (proximityAt w r f c).isSome) lo top
  let (m, bigD) ← proximityAt w r f c
  return (c, m, bigD)

/-- The least query count in `1..4096` at which the row's level holds (`least_affine_queries`). -/
def leastQueries (r : Row) : Option Nat :=
  let ok := fun t => ({ r with queries := t } : Row).levelOk
  if ok 4096 then some (bisect ok 1 4096) else none

/-- The row of a shape at a target: its witness and least query count. -/
def sizeRow (bitVars : Nat) (target : Target) (logInvRate : Nat) (folds : List Nat)
    (finalVars powBits : Nat) : Option Row := do
  let (c, m, bigD) ← leastProximity (bitVars - 6) logInvRate finalVars
  let r : Row := ⟨bitVars, target, logInvRate, folds, finalVars, powBits, c, m, bigD, 0⟩
  let q ← leastQueries r
  return { r with queries := q }

end Dsig.Cost

namespace Dsig.Cost

open Dsig.ConcreteSecurity.BinPcsPlan

-- The sizer finds every small-table row's witness and query count as pinned.
#guard (semTurnRows ++ semCompactRows).all fun r =>
  sizeRow r.bitVars r.target r.logInvRate r.folds r.finalVars r.powBits == some r

end Dsig.Cost
