-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PanZk.Authmesh.Pool5PayWordSlabEmit

/-!
From panzk/lean with Pool5PayWordSlabEmit built, run
LEAN_PATH=.lake/build/lib/lean:../../dsig-v2/lean/.lake/build/lib/lean lean ../../docs/notes/LeasePartition.lean

The funded_pool5.rs experiment partitions the buyer's quote at funding.
Each Pool5 channel consumes one distinct note, shared by its collection and
expiry branches. We compare economic effects per nullifier. Output leaf
positions, append roots and event order can differ. Assume both proofs have
been checked for the live pool, their common root remains accepted, the host
has space, and nullifier consumption and credit are atomic.
-/
namespace LeasePartition
open PanZk.Authmesh.Pool5PayWord
set_option autoImplicit false

/-- A dyadic block of ticks [index * 2^level, (index + 1) * 2^level). -/
structure Block where
  level : Nat
  index : Nat
  deriving DecidableEq

def Block.size (b : Block) := 2 ^ b.level
def Block.lo (b : Block) := b.index * b.size
def Block.hi (b : Block) := b.lo + b.size

/-- Even perfectly injective interval keys let distinct overlapping blocks
pass an exact-key check. Ten ticks at price two can be charged 24 this way.
This concerns arbitrary claim-time blocks, not the funded Pool5 experiment. -/
theorem distinct_keys_overcommit :
    ∃ a b : Block, a ≠ b ∧ a.hi ≤ 10 ∧ b.hi ≤ 10 ∧
      a.lo ≤ b.lo ∧ b.hi ≤ a.hi ∧ 20 < a.size * 2 + b.size * 2 := by
  exact ⟨⟨3, 0⟩, ⟨2, 0⟩, by decide⟩

abbrev Key := List (BitVec 64)
structure Split where
  paid : Nat
  refund : Nat
  deriving DecidableEq

/-- The consumed set augmented with the amounts on the two output notes. -/
abbrev Book := Key → Option Split

def put (s : Book) (key : Key) (p : Split) : Book :=
  fun i => if i = key then some p else s i

/-- After checking the terms, proof and discovery envelope, apply the
slot rule in pool5_payword.rs. A live worker voucher also works at expiry. -/
def applyOnce (s : Book) (key : Key) (now expiry : Nat) (p : Split) : Option Book :=
  if s key = none ∧ (p.paid ≠ 0 ∨ expiry ≤ now) then some (put s key p) else none

theorem exclusive {s s' : Book} {key : Key} {now expiry : Nat} {p : Split}
    (ok : applyOnce s key now expiry p = some s') (later : Nat) (other : Split) :
    applyOnce s' key later expiry other = none := by
  unfold applyOnce at ok
  split at ok
  · cases ok
    simp [applyOnce, put]
  · contradiction

theorem commute {s : Book} {a b : Key} (diff : a ≠ b) (ha : s a = none)
    (hb : s b = none) {x y : Split} {na nb ea eb : Nat}
    (ax : x.paid ≠ 0 ∨ ea ≤ na) (by' : y.paid ≠ 0 ∨ eb ≤ nb) :
    ∃ out,
      ((applyOnce s a na ea x).bind fun t => applyOnce t b nb eb y) = some out ∧
      ((applyOnce s b nb eb y).bind fun t => applyOnce t a na ea x) = some out ∧
      out a = some x ∧ out b = some y := by
  refine ⟨put (put s a x) b y, ?_, ?_, ?_, ?_⟩
  · simp [applyOnce, ha, hb, ax, by', put, Ne.symm diff]
  · simp [applyOnce, ha, hb, ax, by', put, diff]
    funext i
    by_cases h : i = a
    · simp [put, h, diff]
    · simp [put, h]
  · simp [put, diff]
  · simp [put]

variable {d steps : Nat} {root scope a b pa pb ra rb : Key}
  {ea eb ma mb : BitVec 64}

def amounts (v : ValidPayWordSettle d steps root scope a pa ra ea ma) : Split :=
  ⟨v.paid.toNat, v.refund.toNat⟩

/-- A decoded positive tick always makes a positive payment. Tick zero
routes the full deposit back to the buyer, subject to the host slot gate. -/
theorem slot (v : ValidPayWordSettle d steps root scope a pa ra ea ma)
    (now : Nat) (gate : ma = 0#64 ∨ ea.toNat ≤ now) :
    (amounts v).paid ≠ 0 ∨ ea.toNat ≤ now := by
  rcases gate with h | h
  · left
    have hk : v.k ≠ 0#64 := by
      intro eq
      have hm := v.hmode
      simp [eq, h] at hm
    change v.paid.toNat ≠ 0
    rw [v.hpaidMul]
    exact Nat.mul_ne_zero (fun hz => hk (BitVec.eq_of_toNat_eq hz)) (Nat.ne_of_gt v.hpricePos)
  · exact Or.inr h

theorem full_refund (v : ValidPayWordSettle d steps root scope a pa ra ea ma)
    (zero : v.k = 0#64) : amounts v = ⟨0, v.depositAmt.toNat⟩ := by
  have h := v.hconserve
  simp [v.hpaidMul, zero] at h
  simp [amounts, v.hpaidMul, zero, h]

/-- The funding equality must come from a single spend in the same asset.
Distinct keys alone cannot replace it. Each branch can collect or expire. -/
theorem either_order (x : ValidPayWordSettle d steps root scope a pa ra ea ma)
    (y : ValidPayWordSettle d steps root scope b pb rb eb mb)
    {s : Book} (diff : a ≠ b) (ha : s a = none) (hb : s b = none)
    {now input change : Nat} (gx : ma = 0#64 ∨ ea.toNat ≤ now)
    (gy : mb = 0#64 ∨ eb.toNat ≤ now)
    (sameAsset : x.asset = y.asset)
    (fund : x.depositAmt.toNat + y.depositAmt.toNat + change = input) :
    ∃ out,
      ((applyOnce s a now ea.toNat (amounts x)).bind fun t =>
        applyOnce t b now eb.toNat (amounts y)) = some out ∧
      ((applyOnce s b now eb.toNat (amounts y)).bind fun t =>
        applyOnce t a now ea.toNat (amounts x)) = some out ∧
      out a = some (amounts x) ∧ out b = some (amounts y) ∧
      x.asset = y.asset ∧
      (amounts x).paid + (amounts y).paid + (amounts x).refund +
        (amounts y).refund + change = input := by
  obtain ⟨out, ab, ba, left, right⟩ := commute diff ha hb (slot x now gx) (slot y now gy)
  refine ⟨out, ab, ba, left, right, sameAsset, ?_⟩
  have hx := x.hconserve
  have hy := y.hconserve
  simp only [amounts]
  omega

-- Rust fixture. Two five-tick leases at two quote per tick.
example : (2 * 2 + 4 * 2) + ((10 - 2 * 2) + (10 - 4 * 2)) + 120 = 140 := by decide
-- Unequal allocation. The same twenty quote can fund six and four ticks.
example : 6 * 2 + 4 * 2 + 120 = 140 := by decide

end LeasePartition
