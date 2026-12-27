-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformBatchCorrection

/-! # Bank-row pad-kernel coupling and whole-batch cancellation

In `dsig-slab/src/zk.rs`, the mask bank occupies whole rows `u < B` before
data pieces, and the last `J = 2^jBits` uniform rows form a single aligned
top block. `UniformPlan::open_hidden_batch_encoded` (`pcs_uniform.rs`)
checks three public conditions on the table-order batch point `r` and
opened fiber indices `queries`:

1. `pad_row_rank(r, queries) == E::BITS`: the 64 binary scalings of one
   row's pad-null basis span all bits of the challenge field under `padEval`
   at `r[0 .. 6 + padBits]`.
2. High word coordinates `r[6 + padBits .. 6 + rowBits]` avoid `1`, so
   the common pad-block factor `∏ (1 - r)` is invertible.
3. Top row coordinates `r[6 + rowBits + jBits .. bitVars]` avoid `0`, so
   the single aligned uniform block's selector `∏ r` is invertible.

This module proves that conditions (1) and (2) yield `PadKernelReachesCoupling`
on the `words * B` limbs of the bank rows' folded scalars (independently of table
height), and that cancelling those bank-row folds together with (3) and a
preserved final evaluation forces every claim-batch round message `(c0, c2)`
in all `2 * bitVars` rounds to zero. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk.BankRow
open Dsig.BinField Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.HonestRounds
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.OpeningMask (Supp)
open Dsig.Crypto.ZkSumcheckChar2 (psum)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch
set_option autoImplicit false

local instance : Lean.Grind.Field GF2 := PadsInterpolation.fieldOfLawfulField GF2

/-- `log2` of a row's words (`UniformPlan::row_bits`). -/
def rowBits (p : Row) : Nat := p.bitVars - 6 - PadRows.f0 p

/-- Place a single row vector `p` in row `u`, zero elsewhere. -/
def rowTable (u : Nat) (p : Nat → GF2_64) : Table :=
  fun idx => if idx.1 = u then p idx.2 else 0

/-- Binary-scaled pad-null columns: `GF2_64(1 << (j % 64)) * ν(j / 64)`. -/
def scaledPad (ν : Nat → Nat → GF2_64) (j y : Nat) : GF2_64 :=
  CosetZkBaseFold.gf64StdBasis (j % 64) * ν (j / 64) y

/-- Binary combination of `d` scaled pad-null vectors. -/
def combinePad (ν : Nat → Nat → GF2_64) (a : Nat → GF2) : Nat → Nat → GF2_64
  | 0, _ => 0
  | d + 1, y =>
    if GF2.toBool (a d) then combinePad ν a d y + scaledPad ν d y else combinePad ν a d y

theorem combinePad_support (ν : Nat → Nat → GF2_64) (a : Nat → GF2) (w : Nat)
    (hν : ∀ j y, w ≤ y → ν j y = 0) :
    ∀ d y, w ≤ y → combinePad ν a d y = 0
  | 0, _, _ => rfl
  | d + 1, y, hy => by
    simp only [combinePad]
    split
    · rw [combinePad_support ν a w hν d y hy, scaledPad, hν _ y hy]
      grind
    · exact combinePad_support ν a w hν d y hy

namespace AtWidth

variable {tier : ExtWidth}

/-- The single `tier.E` scalar obtained by folding all `6 + rowBits` bit
and word variables of row `u` at `B.point`. -/
def rowFold (B : Batch.InputsAt tier) (x : Table) (u : Nat) : tier.E :=
  foldAll (tableBitsAt tier B.plan x) (B.point.toList.take (6 + rowBits B.plan)) u

/-- The bit-level MLE of one row's pad block on `B.point[0 .. 6 + padBits]`
(`crate::poly::mle_eval_bits(&scaled, &point[..6 + s])`). -/
def padEval (B : Batch.InputsAt tier) (p : Nat → GF2_64) : tier.E :=
  mle (fun i => bitVal ((p (i / 64)).val.testBit (i % 64)))
    (B.point.toList.take (6 + PadRows.width B.plan))

/-- Product `∏_{r ∈ rs} (1 - r)`, the high-word factor of a pad block (`y < 2^s`). -/
def highWordFactor : List tier.E → tier.E
  | [] => one
  | r :: rs => mul (sub one r) (highWordFactor rs)

/-- Product `∏_{r ∈ rs} r`, the top-row selector of the last aligned `J`-row uniform block. -/
def topRowFactor : List tier.E → tier.E
  | [] => one
  | r :: rs => mul r (topRowFactor rs)

private theorem twice (a : tier.E) : add a a = zero := by
  apply extBit_inj
  intro k _
  rw [extBit_add, extBit_zero, Bool.xor_self]

private theorem sub_one_ne_zero {r : tier.E} (h : r ≠ one) : sub one r ≠ zero := by
  intro hz
  apply h
  have e := congrArg (fun x => add x r) hz
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero, zero_add] at e
  exact e.symm

theorem highWordFactor_ne_zero : ∀ (rs : List tier.E),
    (∀ r ∈ rs, r ≠ one) → highWordFactor rs ≠ zero
  | [], _ => fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | r :: rs, h =>
    LawfulIntegralDomain.mul_ne_zero
      (sub_one_ne_zero (h r List.mem_cons_self))
      (highWordFactor_ne_zero rs fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem topRowFactor_ne_zero : ∀ (rs : List tier.E),
    (∀ r ∈ rs, r ≠ zero) → topRowFactor rs ≠ zero
  | [], _ => fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | r :: rs, h =>
    LawfulIntegralDomain.mul_ne_zero
      (h r List.mem_cons_self)
      (topRowFactor_ne_zero rs fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem folded_add (x y : Nat → tier.E) : ∀ rs : List tier.E,
    foldAll (fun j => add (x j) (y j)) rs = fun j => add (foldAll x rs j) (foldAll y rs j)
  | [] => rfl
  | r :: rs => by
    simp only [foldAll, foldLow_add]
    exact folded_add (foldLow x r) (foldLow y r) rs

theorem rowFold_add (B : Batch.InputsAt tier) (x y : Table) (u : Nat) :
    rowFold B (OpeningMask.add x y) u = add (rowFold B x u) (rowFold B y u) := by
  unfold rowFold
  rw [tableBits_add]
  exact congrFun (folded_add _ _ _) u

theorem rowFold_zero (B : Batch.InputsAt tier) (u : Nat) :
    rowFold B OpeningMask.zero u = zero := by
  have h := rowFold_add B OpeningMask.zero OpeningMask.zero u
  rw [OpeningMask.add_zero_zero, twice] at h
  exact h

/-- `rowFold B x u` reads only row `u` of `x`. -/
theorem rowFold_congr_row (B : Batch.InputsAt tier) {x y : Table} {u : Nat}
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (h : ∀ w, w < 2 ^ rowBits B.plan → x (u, w) = y (u, w)) :
    rowFold B x u = rowFold B y u := by
  unfold rowFold
  rw [foldAll_eq_mle_low, foldAll_eq_mle_low]
  apply mle_congr
  intro lo hlo
  have hlen : (B.point.toList.take (6 + rowBits B.plan)).length = 6 + rowBits B.plan := by
    simp [Nat.min_eq_left fit]
  rw [hlen] at hlo ⊢
  unfold tableBitsAt OpeningShipped.flat
  change bitVal ((x (((lo + 2 ^ (6 + rowBits B.plan) * u) / 64) / 2 ^ rowBits B.plan,
      ((lo + 2 ^ (6 + rowBits B.plan) * u) / 64) % 2 ^ rowBits B.plan)).val.testBit _) =
    bitVal ((y (((lo + 2 ^ (6 + rowBits B.plan) * u) / 64) / 2 ^ rowBits B.plan,
      ((lo + 2 ^ (6 + rowBits B.plan) * u) / 64) % 2 ^ rowBits B.plan)).val.testBit _)
  have hpow : 2 ^ (6 + rowBits B.plan) = 64 * 2 ^ rowBits B.plan := by
    rw [Nat.pow_add]
  have hdiv64 : (lo + 2 ^ (6 + rowBits B.plan) * u) / 64 = lo / 64 + 2 ^ rowBits B.plan * u := by
    rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 64)]
  have hlo64 : lo / 64 < 2 ^ rowBits B.plan := by
    rw [hpow] at hlo
    exact Nat.div_lt_of_lt_mul hlo
  rw [hdiv64, Nat.mul_comm (2 ^ rowBits B.plan) u,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo64, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo64, h _ hlo64]

private theorem mle_at_zero_only : ∀ (rs : List tier.E) (f : Nat → tier.E),
    (∀ i, 0 < i → i < 2 ^ rs.length → f i = zero) →
    mle f rs = mul (highWordFactor rs) (f 0)
  | [], f, _ => by
    simp [mle, foldAll, highWordFactor, one_mul]
  | r :: rs, f, hz => by
    simp only [List.length_cons, Nat.pow_succ] at hz
    change mle (foldLow f r) rs = mul (mul (sub one r) (highWordFactor rs)) (f 0)
    rw [mle_at_zero_only rs (foldLow f r)]
    · unfold foldLow
      have h1 : f 1 = zero := hz 1 (by decide) (by have := Nat.two_pow_pos rs.length; omega)
      rw [Nat.mul_zero, Nat.zero_add, h1]
      have hstep : add (f 0) (mul r (sub zero (f 0))) = mul (sub one r) (f 0) := by
        rw [sub_eq_add_neg, zero_add, sub_eq_add_neg, right_distrib, one_mul,
          mul_neg, neg_mul]
      rw [hstep, ← mul_assoc, mul_comm (highWordFactor rs) (sub one r)]
    · intro i hi hlt
      unfold foldLow
      have h0 : f (2 * i) = zero := hz (2 * i) (by omega) (by omega)
      have h1 : f (2 * i + 1) = zero := hz (2 * i + 1) (by omega) (by omega)
      rw [h0, h1, sub_self, mul_zero, add_zero]

private theorem mle_at_last_only : ∀ (rs : List tier.E) (f : Nat → tier.E),
    (∀ i, i + 1 < 2 ^ rs.length → f i = zero) →
    mle f rs = mul (topRowFactor rs) (f (2 ^ rs.length - 1))
  | [], f, _ => by
    simp [mle, foldAll, topRowFactor, one_mul]
  | r :: rs, f, hz => by
    simp only [List.length_cons, Nat.pow_succ] at hz ⊢
    change mle (foldLow f r) rs = mul (mul r (topRowFactor rs)) (f (2 ^ rs.length * 2 - 1))
    rw [mle_at_last_only rs (foldLow f r)]
    · unfold foldLow
      have hpos : 0 < 2 ^ rs.length := Nat.two_pow_pos _
      have heven : 2 * (2 ^ rs.length - 1) + 1 < 2 ^ rs.length * 2 := by omega
      have h0 : f (2 * (2 ^ rs.length - 1)) = zero := hz _ heven
      have hodd : 2 * (2 ^ rs.length - 1) + 1 = 2 ^ rs.length * 2 - 1 := by omega
      rw [h0, hodd, sub_zero, zero_add, ← mul_assoc, mul_comm (topRowFactor rs) r]
    · intro i hlt
      unfold foldLow
      have h0 : f (2 * i) = zero := hz (2 * i) (by omega)
      have h1 : f (2 * i + 1) = zero := hz (2 * i + 1) (by omega)
      rw [h0, h1, sub_self, mul_zero, add_zero]

/-- Folding a pad-block vector in row `u` factors into the common high-word
product times the low-point `padEval`. -/
theorem rowFold_padBlock (B : Batch.InputsAt tier) (u v : Nat) (p : Nat → GF2_64)
    (hp : ∀ y, 2 ^ PadRows.width B.plan ≤ y → p y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars) :
    rowFold B (rowTable u p) v =
      if v = u then
        mul (highWordFactor ((B.point.toList.drop (6 + PadRows.width B.plan)).take
          (rowBits B.plan - PadRows.width B.plan))) (padEval B p)
      else zero := by
  by_cases hvu : v = u
  · subst v
    rw [ite_eq_left rfl]
    let rsLo := B.point.toList.take (6 + PadRows.width B.plan)
    let rsHi := (B.point.toList.drop (6 + PadRows.width B.plan)).take
      (rowBits B.plan - PadRows.width B.plan)
    have hsplit : B.point.toList.take (6 + rowBits B.plan) = rsLo ++ rsHi := by
      dsimp only [rsLo, rsHi]
      rw [← List.take_add, show 6 + PadRows.width B.plan + (rowBits B.plan - PadRows.width B.plan) =
        6 + rowBits B.plan by omega]
    have hlenLo : rsLo.length = 6 + PadRows.width B.plan := by
      simp [rsLo, Nat.min_eq_left (show 6 + PadRows.width B.plan ≤ B.plan.bitVars by omega)]
    have hlenHi : rsHi.length = rowBits B.plan - PadRows.width B.plan := by
      simp only [rsHi, List.length_take, List.length_drop, Vector.length_toList]
      omega
    unfold rowFold
    rw [foldAll_eq_mle_low, hsplit, mle_append]
    rw [mle_at_zero_only rsHi]
    · congr 1
      unfold padEval
      apply mle_congr
      intro lo hlo
      rw [hlenLo] at hlo ⊢
      rw [Nat.mul_zero, Nat.add_zero]
      have hpow : 2 ^ (6 + rowBits B.plan) = 64 * 2 ^ rowBits B.plan := by
        rw [Nat.pow_add]
      have hpowS : 2 ^ (6 + PadRows.width B.plan) = 64 * 2 ^ PadRows.width B.plan := by
        rw [Nat.pow_add]
      have hlo_lt : lo < 2 ^ (6 + rowBits B.plan) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 + PadRows.width B.plan ≤ 6 + rowBits B.plan by omega)
        omega
      have hdiv64 : (lo + 2 ^ (rsLo ++ rsHi).length * u) / 64 = lo / 64 + 2 ^ rowBits B.plan * u := by
        rw [List.length_append, hlenLo, hlenHi,
          show 6 + PadRows.width B.plan + (rowBits B.plan - PadRows.width B.plan) =
            6 + rowBits B.plan by omega, hpow, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by decide : 0 < 64)]
      have hmod64 : (lo + 2 ^ (rsLo ++ rsHi).length * u) % 64 = lo % 64 := by
        rw [List.length_append, hlenLo, hlenHi,
          show 6 + PadRows.width B.plan + (rowBits B.plan - PadRows.width B.plan) =
            6 + rowBits B.plan by omega, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have hlo64 : lo / 64 < 2 ^ rowBits B.plan := by
        rw [hpow] at hlo_lt
        exact Nat.div_lt_of_lt_mul hlo_lt
      unfold tableBitsAt OpeningShipped.flat
      change bitVal ((rowTable u p (((lo + 2 ^ (rsLo ++ rsHi).length * u) / 64) / 2 ^ rowBits B.plan,
          ((lo + 2 ^ (rsLo ++ rsHi).length * u) / 64) % 2 ^ rowBits B.plan)).val.testBit
            ((lo + 2 ^ (rsLo ++ rsHi).length * u) % 64)) = _
      rw [hdiv64, hmod64, Nat.mul_comm (2 ^ rowBits B.plan) u,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo64, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo64]
      simp [rowTable]
    · intro hi hhi hhi_lt
      rw [← mle_const (zero : tier.E) rsLo]
      apply mle_congr
      intro lo hlo
      rw [hlenLo] at hlo ⊢
      have hpowS : 2 ^ (6 + PadRows.width B.plan) = 64 * 2 ^ PadRows.width B.plan := by
        rw [Nat.pow_add]
      have hpowR : 2 ^ (6 + rowBits B.plan) = 64 * 2 ^ rowBits B.plan := by
        rw [Nat.pow_add]
      have hlenAll : (rsLo ++ rsHi).length = 6 + rowBits B.plan := by
        rw [List.length_append, hlenLo, hlenHi]; omega
      have hsub : lo + 2 ^ (6 + PadRows.width B.plan) * hi < 2 ^ (6 + rowBits B.plan) := by
        rw [hlenHi] at hhi_lt
        have h1 : 2 ^ (6 + PadRows.width B.plan) * (hi + 1) ≤ 2 ^ (6 + rowBits B.plan) := by
          have := Nat.mul_le_mul_left (2 ^ (6 + PadRows.width B.plan)) (Nat.succ_le_of_lt hhi_lt)
          rw [← Nat.pow_add, show 6 + PadRows.width B.plan + (rowBits B.plan - PadRows.width B.plan) =
            6 + rowBits B.plan by omega] at this
          exact this
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have hdiv64 : (lo + 2 ^ (6 + PadRows.width B.plan) * hi + 2 ^ (rsLo ++ rsHi).length * u) / 64 =
          (lo + 2 ^ (6 + PadRows.width B.plan) * hi) / 64 + 2 ^ rowBits B.plan * u := by
        rw [hlenAll, hpowR, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 64)]
      have hsub64 : (lo + 2 ^ (6 + PadRows.width B.plan) * hi) / 64 < 2 ^ rowBits B.plan := by
        rw [hpowR] at hsub
        exact Nat.div_lt_of_lt_mul hsub
      have hge : 2 ^ PadRows.width B.plan ≤ (lo + 2 ^ (6 + PadRows.width B.plan) * hi) / 64 := by
        rw [hpowS, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 64)]
        have := Nat.le_mul_of_pos_right (2 ^ PadRows.width B.plan) hhi
        omega
      unfold tableBitsAt OpeningShipped.flat
      change bitVal ((rowTable u p (((lo + 2 ^ (6 + PadRows.width B.plan) * hi + 2 ^ (rsLo ++ rsHi).length * u) / 64) / 2 ^ rowBits B.plan,
          ((lo + 2 ^ (6 + PadRows.width B.plan) * hi + 2 ^ (rsLo ++ rsHi).length * u) / 64) % 2 ^ rowBits B.plan)).val.testBit _) = zero
      rw [hdiv64, Nat.mul_comm (2 ^ rowBits B.plan) u,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hsub64, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub64]
      simp only [rowTable, ↓reduceIte, hp _ hge]
      rw [show (0 : GF2_64).val = 0 from rfl, Nat.zero_testBit]
      rfl
  · rw [ite_eq_right hvu]
    rw [rowFold_congr_row B (y := OpeningMask.zero) fit]
    · exact rowFold_zero B v
    · intro w _
      simp [rowTable, hvu, OpeningMask.zero]

/-- The `tier.bits × d` binary matrix checked by `UniformPlan::pad_row_rank`. -/
def padRowMatrix (B : Batch.InputsAt tier) (ν : Nat → Nat → GF2_64) (i j : Nat) : GF2 :=
  GF2.ofBool (extBit (padEval B (scaledPad ν j)) i)

private theorem padEval_add (B : Batch.InputsAt tier) (p q : Nat → GF2_64) :
    padEval B (fun y => p y + q y) = add (padEval B p) (padEval B q) := by
  unfold padEval
  rw [← mle_add]
  apply mle_congr
  intro i _
  change bitVal (((p (i / 64)).val ^^^ (q (i / 64)).val).testBit (i % 64)) =
    add (bitVal ((p (i / 64)).val.testBit (i % 64))) (bitVal ((q (i / 64)).val.testBit (i % 64)))
  rw [Nat.testBit_xor]
  cases (p (i / 64)).val.testBit (i % 64) <;> cases (q (i / 64)).val.testBit (i % 64) <;>
    simp [bitVal, twice, LawfulCommRing.zero_add (R := tier.E), LawfulCommRing.add_zero (R := tier.E)]

private theorem padEval_zero (B : Batch.InputsAt tier) :
    padEval B (fun _ => (0 : GF2_64)) = zero := by
  have h := padEval_add B (fun _ => 0) (fun _ => 0)
  have hz : (fun y : Nat => (0 : GF2_64) + 0) = fun _ => 0 := funext fun _ => by grind
  rw [hz, twice] at h
  exact h

theorem padEval_combine (B : Batch.InputsAt tier) (ν : Nat → Nat → GF2_64) (a : Nat → GF2) (i : Nat) :
    ∀ d, GF2.ofBool (extBit (padEval B (combinePad ν a d)) i) =
      psum d (fun j => padRowMatrix B ν i j * a j)
  | 0 => by
    simp only [combinePad, padEval_zero, extBit_zero, psum]
    rfl
  | d + 1 => by
    rw [psum, ← padEval_combine B ν a i d]
    change _ = GF2.ofBool (Bool.xor (GF2.toBool (GF2.ofBool (extBit (padEval B (combinePad ν a d)) i)))
      (GF2.toBool (padRowMatrix B ν i d) && GF2.toBool (a d)))
    cases h : GF2.toBool (a d)
    · have hfn : combinePad ν a (d + 1) = combinePad ν a d := by
        funext y; simp [combinePad, h]
      rw [hfn]
      simp only [Bool.and_false, Bool.xor_false]
      cases extBit (padEval B (combinePad ν a d)) i <;> rfl
    · have hfn : combinePad ν a (d + 1) = fun y => combinePad ν a d y + scaledPad ν d y := by
        funext y; simp [combinePad, h]
      rw [hfn, padEval_add, extBit_add]
      simp only [Bool.and_true, padRowMatrix]
      cases extBit (padEval B (combinePad ν a d)) i <;>
        cases extBit (padEval B (scaledPad ν d)) i <;> rfl

/-- Full binary rank (`tier.bits` pivots) on `padRowMatrix` plus invertible high-word
factors means one row's pad kernel hits any `tier.E` value under `rowFold`. -/
theorem padRow_surjective_of_pivots (B : Batch.InputsAt tier) (ν : Nat → Nat → GF2_64) (d : Nat)
    (hν : ∀ j y, 2 ^ PadRows.width B.plan ≤ y → ν j y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + PadRows.width B.plan)).take
      (rowBits B.plan - PadRows.width B.plan), r ≠ one)
    (pivot : (RowRank.eliminate tier.bits d (padRowMatrix B ν)).2.length = tier.bits)
    (u : Nat) (target : tier.E) :
    ∃ a : Nat → GF2,
      ∀ v, rowFold B (rowTable u (combinePad ν a d)) v = if v = u then target else zero := by
  let rsHi := (B.point.toList.drop (6 + PadRows.width B.plan)).take
    (rowBits B.plan - PadRows.width B.plan)
  have hfac : highWordFactor rsHi ≠ zero := highWordFactor_ne_zero rsHi hiNe
  let pre : tier.E := mul (LawfulField.inv (highWordFactor rsHi)) target
  let y (i : Fin tier.bits) : GF2 := GF2.ofBool (extBit pre i.val)
  obtain ⟨a, ha⟩ := coupling_solve (by decide : (2 : GF2) = 0) tier.bits d (padRowMatrix B ν) pivot y
  let b (j : Nat) : GF2 := if h : j < d then a ⟨j, h⟩ else 0
  refine ⟨b, fun v => ?_⟩
  rw [rowFold_padBlock B u v _ (combinePad_support ν b _ hν d) hw fit]
  by_cases hvu : v = u
  · subst v
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpe : padEval B (combinePad ν b d) = pre := by
      apply extBit_inj
      intro k hk
      change k < tier.bits at hk
      have h1 := padEval_combine B ν b k d
      have h2 := ha ⟨k, hk⟩
      have hsum : rsum d (fun j => padRowMatrix B ν k j.val * a j) =
          psum d (fun j => padRowMatrix B ν k j * b j) := by
        rw [← coupling_rsum_nat]
        apply rsum_congr
        intro j
        simp only [b, dite_eq_left j.isLt, Fin.eta]
      rw [hsum] at h2
      exact GF2.ofBool_inj.mp (h1.trans h2)
    rw [hpe]
    dsimp only [pre]
    rw [← mul_assoc, LawfulField.mul_inv_cancel _ hfac, one_mul]
  · rw [ite_eq_right hvu, ite_eq_right hvu]

/-- The `tier.words * B_rows` `GF2_64` limbs of the row-folded scalars of bank rows `0 .. B_rows - 1`. -/
def bankRowLimbs (B : Batch.InputsAt tier) (B_rows : Nat) (x : Table) (i : Fin (tier.words * B_rows)) : GF2_64 :=
  coeff (rowFold B x (i.val / tier.words)).val (i.val % tier.words)

/-- Reconstruct an extension element in the same limb order as Rust. -/
def ofLimbs (tier : ExtWidth) (f : Fin tier.words → GF2_64) : tier.E :=
  ⟨List.ofFn f, List.length_ofFn⟩

theorem coeff_ofLimbs (tier : ExtWidth) (f : Fin tier.words → GF2_64) (k : Fin tier.words) :
    coeff (ofLimbs tier f).val k.val = f k := by
  rw [GF64.coeff_eq_getD, List.getD_eq_getElem?_getD]
  simp [ofLimbs, k.isLt]

theorem limb_lt {n i : Nat} (hi : i < n) (l : Fin tier.words) :
    tier.words * i + l.val < tier.words * n := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left tier.words hi)
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left l.isLt _

private def sumTables : Nat → (Nat → Table) → Table
  | 0, _ => OpeningMask.zero
  | n + 1, f => OpeningMask.add (sumTables n f) (f n)

private theorem sumTables_supp (unif : Nat × Nat → Bool) (f : Nat → Table) :
    ∀ n, (∀ u, u < n → Supp unif (f u)) → Supp unif (sumTables n f)
  | 0, _ => OpeningMask.supp_zero _
  | n + 1, hs => by
    intro i hi
    simp only [sumTables, OpeningMask.add, sumTables_supp unif f n (fun u hu => hs u (by omega)) i hi,
      hs n (by omega) i hi]
    grind

private theorem sumTables_quiet {I : Type} {read : Table → I → GF2_64}
    (lin : FLinear read) (f : Nat → Table) :
    ∀ n, (∀ u, u < n → read (f u) = OpeningMask.zero) → read (sumTables n f) = OpeningMask.zero
  | 0, _ => lin.1.map_zero
  | n + 1, hq => by
    rw [sumTables, lin.1, sumTables_quiet lin f n (fun u hu => hq u (by omega)), hq n (by omega)]
    exact OpeningMask.add_zero_zero

private theorem rowFold_sumTables (B : Batch.InputsAt tier) (f : Nat → Table) (v : Nat) :
    ∀ n, rowFold B (sumTables n f) v =
      sumTo (fun u => rowFold B (f u) v) n
  | 0 => by simp [sumTables, rowFold_zero, sumTo]
  | n + 1 => by
    rw [sumTables, rowFold_add, rowFold_sumTables B f v n, sumTo]

private theorem sumTo_single (g : Nat → tier.E) (u : Nat) (val : tier.E) :
    ∀ n, u < n → (∀ i, i < n → g i = if i = u then val else zero) → sumTo g n = val
  | 0, hu, _ => by omega
  | n + 1, hu, hg => by
    rw [sumTo]
    by_cases heq : n = u
    · subst n
      rw [hg u (by omega), ite_eq_left rfl, sumTo_eq_zero _ (fun i hi => by
        rw [hg i (by omega), ite_eq_right (by omega)]), zero_add]
    · rw [hg n (by omega), ite_eq_right heq, add_zero]
      exact sumTo_single g u val n (by omega) (fun i hi => hg i (by omega))

/-- **Main H4 bridge for `open_hidden_batch_encoded` (`bankRow_h4_of_pad_rank`):**
When the single shared `padRowMatrix` has tier.bits binary pivots and the high word
coordinates avoid `1`, lifted quiet pad-kernel shifts on bank rows `0 .. B_rows - 1`
establish `PadKernelReachesCoupling` onto all `tier.words * B_rows` bank-row limbs. -/
theorem bankRow_h4_of_pad_rank {KF KS KL : Type} (B : Batch.InputsAt tier) (B_rows d : Nat)
    (ν : Nat → Nat → GF2_64) (κ : Nat → Nat → Table)
    (hν : ∀ j y, 2 ^ PadRows.width B.plan ≤ y → ν j y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + PadRows.width B.plan)).take
      (rowBits B.plan - PadRows.width B.plan), r ≠ one)
    (pivot : (RowRank.eliminate tier.bits d (padRowMatrix B ν)).2.length = tier.bits)
    (unif : Nat × Nat → Bool)
    {Fib : Table → KF → GF2_64} {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64}
    (hf : FLinear Fib) (hs : FLinear S) (hl : FLinear LR)
    (quiet : ∀ u, u < B_rows → ∀ j, j < d →
      Supp unif (κ u (j / 64)) ∧ Fib (κ u (j / 64)) = OpeningMask.zero ∧
      S (κ u (j / 64)) = OpeningMask.zero ∧ LR (κ u (j / 64)) = OpeningMask.zero)
    (onBank : ∀ u, u < B_rows → ∀ j, j < d → ∀ v, v < B_rows → ∀ y, y < 2 ^ rowBits B.plan →
      κ u (j / 64) (v, y) = rowTable u (ν (j / 64)) (v, y)) :
    PadKernelReachesCoupling unif Fib S LR (bankRowLimbs B B_rows) := by
  intro target
  have rowSol (u : Nat) (hu : u < B_rows) :=
    padRow_surjective_of_pivots B ν d hν hw fit hiNe pivot u
      (ofLimbs tier fun l => target ⟨tier.words * u + l.val, limb_lt hu l⟩)
  let a (u : Nat) : Nat → GF2 :=
    if hu : u < B_rows then Classical.choose (rowSol u hu) else fun _ => 0
  let rowShift (u : Nat) : Table := combine (κ u) (a u) d
  have rowShift_eq (u : Nat) (hu : u < B_rows) (v : Nat) (hv : v < B_rows) (y : Nat)
      (hy : y < 2 ^ rowBits B.plan) :
      ∀ k, k ≤ d → combine (κ u) (a u) k (v, y) = rowTable u (combinePad ν (a u) k) (v, y) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [combine, combinePad, rowTable, OpeningMask.zero]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      simp only [combine, combinePad]
      split
      · simp only [OpeningMask.add, scaled, smul, prev,
          onBank u hu k (by omega) v hv y hy, rowTable, scaledPad]
        split
        · rfl
        · grind
      · exact prev
  refine ⟨sumTables B_rows rowShift,
    sumTables_supp unif rowShift B_rows (fun u hu =>
      combine_support unif (κ u) (a u) d (fun j hj => (quiet u hu j hj).1)),
    sumTables_quiet hf rowShift B_rows (fun u hu =>
      combine_quiet hf (κ u) (a u) d (fun j hj => (quiet u hu j hj).2.1)),
    sumTables_quiet hs rowShift B_rows (fun u hu =>
      combine_quiet hs (κ u) (a u) d (fun j hj => (quiet u hu j hj).2.2.1)),
    sumTables_quiet hl rowShift B_rows (fun u hu =>
      combine_quiet hl (κ u) (a u) d (fun j hj => (quiet u hu j hj).2.2.2)), ?_⟩
  funext i
  let v := i.val / tier.words
  have hv : v < B_rows := Nat.div_lt_of_lt_mul i.isLt
  have hrf : rowFold B (sumTables B_rows rowShift) v =
      ofLimbs tier fun l => target ⟨tier.words * v + l.val, limb_lt hv l⟩ := by
    rw [rowFold_sumTables]
    refine sumTo_single _ v _ B_rows hv fun u hu => ?_
    rw [rowFold_congr_row B (y := rowTable u (combinePad ν (a u) d)) fit
      (fun y hy => rowShift_eq u hu v hv y hy d (Nat.le_refl d))]
    have hspec := Classical.choose_spec (rowSol u hu) v
    simp only [a, dite_eq_left hu]
    by_cases hvu : v = u
    · subst u; simpa using hspec
    · simpa [hvu, Ne.symm hvu] using hspec
  unfold bankRowLimbs
  change coeff (rowFold B (sumTables B_rows rowShift) v).val (i.val % tier.words) = target i
  rw [hrf]
  have hc := coeff_ofLimbs tier (fun l => target ⟨tier.words * v + l.val, limb_lt hv l⟩) ⟨i.val % tier.words, Nat.mod_lt _ tier.field.m.pos⟩
  dsimp only at hc
  rw [hc]
  congr 1
  apply Fin.ext
  exact Nat.div_add_mod i.val tier.words

/-! ## All claim-batch rounds vanish once bank rows are cancelled and top factors are nonzero -/

private theorem fold_blank (f : Nat → tier.E) : ∀ (rs : List tier.E) (j : Nat),
    (∀ i, i < 2 ^ rs.length → f (j * 2 ^ rs.length + i) = zero) → foldAll f rs j = zero
  | [], j, hz => by simpa [foldAll] using hz 0 (Nat.two_pow_pos _)
  | r :: rs, j, hz => by
    simp only [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc] at hz
    rw [foldAll]
    apply fold_blank (foldLow f r) rs
    intro i hi
    unfold foldLow
    rw [show 2 * (j * 2 ^ rs.length + i) = j * 2 ^ rs.length * 2 + 2 * i by omega,
      Nat.add_assoc, hz _ (by omega), hz _ (by omega), sub_self, mul_zero, add_zero]

private theorem pair_zero_of_block (f : Nat → tier.E) (rs : List tier.E) (j w : Nat)
    (hw : rs.length + 1 ≤ w)
    (hz : ∀ i, i < 2 ^ w → f ((j / 2 ^ (w - (rs.length + 1))) * 2 ^ w + i) = zero) :
    foldAll f rs (2 * j) = zero ∧ slope (foldAll f rs) j = zero := by
  let l := rs.length + 1
  let m := 2 ^ (w - l)
  have hpow : 2 ^ w = m * 2 ^ l := by
    dsimp only [m, l]; rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  have sub (i : Nat) (hi : i < 2 ^ l) : f (j * 2 ^ l + i) = zero := by
    have off : j % m * 2 ^ l + i < 2 ^ w := by
      have hh := Nat.mul_le_mul_right (2 ^ l) (Nat.succ_le_of_lt
        (Nat.mod_lt j (show 0 < m from Nat.two_pow_pos _)))
      rw [Nat.succ_mul] at hh
      omega
    have eq : j * 2 ^ l + i = j / m * 2 ^ w + (j % m * 2 ^ l + i) := by
      rw [hpow, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul,
        Nat.mul_comm (j / m) m, Nat.div_add_mod]
    rw [eq]
    exact hz _ off
  have h2l : 2 ^ l = 2 ^ rs.length * 2 := by dsimp only [l]; rw [Nat.pow_succ]
  rw [h2l, ← Nat.mul_assoc] at sub
  have lo : foldAll f rs (2 * j) = zero := by
    apply fold_blank
    intro i hi
    rw [Nat.mul_assoc, Nat.mul_comm 2]
    exact sub i (by omega)
  have up : foldAll f rs (2 * j + 1) = zero := by
    apply fold_blank
    intro i hi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2, Nat.add_assoc]
    exact sub _ (by omega)
  exact ⟨lo, by rw [slope, lo, up, sub_self]⟩

/-- **Whole-batch cancellation from the runtime bank-row check (`bankRow_all_rounds_zero`):**
If `z` vanishes on all data-piece rows (where `weight B` lives), has `rowFold B z u = 0`
on all bank rows `u < B_rows`, preserves the final evaluation `mle (tableBitsAt tier B.plan z) point = 0`,
and the aligned top uniform block's selector `point[6 + rowBits + jBits ..]` has no `0`,
then every round message `(c0, c2)` across all `2 * bitVars` rounds vanishes identically. -/
theorem bankRow_all_rounds_zero (B : Batch.InputsAt tier) (B_rows jBits : Nat) (z : Table)
    (hbit : B.plan.bitVars = 6 + rowBits B.plan + PadRows.f0 B.plan)
    (hj : jBits < PadRows.f0 B.plan)
    (wDisj : ∀ u, u < 2 ^ PadRows.f0 B.plan →
      (u < B_rows ∨ 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ u) →
      ∀ i, i < 2 ^ (6 + rowBits B.plan) → weight B (u * 2 ^ (6 + rowBits B.plan) + i) = zero)
    (zData : ∀ u, B_rows ≤ u → u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits →
      ∀ y, y < 2 ^ rowBits B.plan → z (u, y) = 0)
    (zBank : ∀ u, u < B_rows → rowFold B z u = zero)
    (topNe : ∀ r ∈ B.point.toList.drop (6 + rowBits B.plan + jBits), r ≠ zero)
    (finalZero : mle (tableBitsAt tier B.plan z) B.point.toList = zero) :
    ∀ i, i < 2 * B.plan.bitVars → clear B z i = zero := by
  let rb := rowBits B.plan
  let wRow := 6 + rb
  let top := wRow + jBits
  have hfitRow : wRow ≤ B.plan.bitVars := by omega
  have hfitTop : top ≤ B.plan.bitVars := by omega
  have hpowRow : 2 ^ wRow = 64 * 2 ^ rb := by dsimp only [wRow]; rw [Nat.pow_add]
  have zRowZero (u : Nat) (hlo : B_rows ≤ u) (hhi : u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits)
      (k : Nat) (hk : k < 2 ^ wRow) : tableBitsAt tier B.plan z (u * 2 ^ wRow + k) = zero := by
    unfold tableBitsAt OpeningShipped.flat
    have hdiv64 : (u * 2 ^ wRow + k) / 64 = u * 2 ^ rb + k / 64 := by
      rw [hpowRow, ← Nat.mul_assoc, Nat.mul_comm u 64, Nat.mul_assoc,
        Nat.mul_add_div (by decide : 0 < 64)]
    have hk64 : k / 64 < 2 ^ rb := by
      rw [hpowRow] at hk; exact Nat.div_lt_of_lt_mul hk
    change bitVal ((z (((u * 2 ^ wRow + k) / 64) / 2 ^ rb,
      ((u * 2 ^ wRow + k) / 64) % 2 ^ rb)).val.testBit _) = zero
    rw [hdiv64, Nat.mul_comm u (2 ^ rb), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hk64,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk64, zData u hlo hhi _ hk64]
    rw [show (0 : GF2_64).val = 0 from rfl, Nat.zero_testBit]
    rfl
  have zFoldNonUni (u : Nat) (hu : u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits) : rowFold B z u = zero := by
    by_cases hb : u < B_rows
    · exact zBank u hb
    · rw [rowFold_congr_row B (y := OpeningMask.zero) hfitRow
        (fun y hy => zData u (by omega) hu y hy)]
      exact rowFold_zero B u
  -- Fold at level `top = wRow + jBits`: every non-uniform block vanishes, and
  -- `finalZero` + `topNe` forces the single aligned uniform block to vanish too.
  let rsRow := B.point.toList.take wRow
  let rsJ := (B.point.toList.drop wRow).take jBits
  let rsTop := B.point.toList.drop top
  have hlenRow : rsRow.length = wRow := by simp [rsRow, Nat.min_eq_left hfitRow]
  have hlenJ : rsJ.length = jBits := by simp [rsJ]; omega
  have hlenTop : rsTop.length = PadRows.f0 B.plan - jBits := by
    simp only [rsTop, List.length_drop, Vector.length_toList]; omega
  have htakeTop : B.point.toList.take top = rsRow ++ rsJ := by
    dsimp only [rsRow, rsJ, top]; rw [← List.take_add]
  have hpowF0 : 2 ^ PadRows.f0 B.plan = 2 ^ (PadRows.f0 B.plan - jBits) * 2 ^ jBits := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
  have zAtTopLo (k : Nat) (hk : k + 1 < 2 ^ (PadRows.f0 B.plan - jBits)) :
      foldAll (tableBitsAt tier B.plan z) (B.point.toList.take top) k = zero := by
    rw [htakeTop, foldAll_append]
    apply fold_blank
    rw [hlenJ]
    intro i hi
    have hu : k * 2 ^ jBits + i < 2 ^ PadRows.f0 B.plan - 2 ^ jBits := by
      have h1 : (k + 1) * 2 ^ jBits + 2 ^ jBits ≤ 2 ^ PadRows.f0 B.plan := by
        rw [hpowF0, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right (2 ^ jBits) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    exact zFoldNonUni _ hu
  have zAtTopAll (k : Nat) (hk : k < 2 ^ (PadRows.f0 B.plan - jBits)) :
      foldAll (tableBitsAt tier B.plan z) (B.point.toList.take top) k = zero := by
    by_cases hlt : k + 1 < 2 ^ (PadRows.f0 B.plan - jBits)
    · exact zAtTopLo k hlt
    · have heq : k = 2 ^ (PadRows.f0 B.plan - jBits) - 1 := by omega
      subst k
      have hfin : mle (foldAll (tableBitsAt tier B.plan z) (B.point.toList.take top)) rsTop = zero := by
        have hfull : B.point.toList = B.point.toList.take top ++ rsTop :=
          (List.take_append_drop top B.point.toList).symm
        have hm : mle (tableBitsAt tier B.plan z) (B.point.toList.take top ++ rsTop) =
            mle (foldAll (tableBitsAt tier B.plan z) (B.point.toList.take top)) rsTop := by
          unfold mle
          rw [foldAll_append]
        rw [← hm, ← hfull]
        exact finalZero
      rw [mle_at_last_only rsTop _ (fun i hi => zAtTopLo i (by rw [hlenTop] at hi; exact hi)),
        hlenTop] at hfin
      rcases LawfulIntegralDomain.mul_eq_zero _ _ hfin with hfac | hval
      · exact absurd hfac (topRowFactor_ne_zero rsTop topNe)
      · exact hval
  intro i hi
  let r := i / 2
  have hr : r < B.plan.bitVars := by dsimp only [r]; omega
  let rs := B.point.toList.take r
  have hrs_def : B.point.toList.take (i / 2) = rs := rfl
  have hlenR : rs.length = r := by simp [rs, Nat.min_eq_left (Nat.le_of_lt hr)]
  unfold clear
  by_cases h1 : r < wRow
  · -- Range 1: within a row (`r < 6 + rowBits`). Every row is either weight-0 or z-0.
    split <;> simp only [honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] <;>
      refine sumTo_eq_zero _ fun j hj => ?_
    · let u := j / 2 ^ (wRow - (rs.length + 1))
      by_cases hu : B_rows ≤ u ∧ u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits
      · exact (congrArg (mul _ ·) (pair_zero_of_block (tableBitsAt tier B.plan z) rs j wRow
          (by rw [hlenR]; omega) (zRowZero u hu.1 hu.2)).1).trans (mul_zero _)
      · have huLt : u < 2 ^ PadRows.f0 B.plan := by
          dsimp only [u]
          change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          rw [hlenR] at hj ⊢
          rwa [show PadRows.f0 B.plan + (wRow - (r + 1)) = B.plan.bitVars - r - 1 by omega]
        have hdisj : u < B_rows ∨ 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ u := by omega
        exact (congrArg (mul · _) (pair_zero_of_block (weight B) rs j wRow
          (by rw [hlenR]; omega) (wDisj u huLt hdisj)).1).trans (zero_mul _)
    · let u := j / 2 ^ (wRow - (rs.length + 1))
      by_cases hu : B_rows ≤ u ∧ u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits
      · exact (congrArg (mul _ ·) (pair_zero_of_block (tableBitsAt tier B.plan z) rs j wRow
          (by rw [hlenR]; omega) (zRowZero u hu.1 hu.2)).2).trans (mul_zero _)
      · have huLt : u < 2 ^ PadRows.f0 B.plan := by
          dsimp only [u]
          change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          rw [hlenR] at hj ⊢
          rwa [show PadRows.f0 B.plan + (wRow - (r + 1)) = B.plan.bitVars - r - 1 by omega]
        have hdisj : u < B_rows ∨ 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ u := by omega
        exact (congrArg (mul · _) (pair_zero_of_block (weight B) rs j wRow
          (by rw [hlenR]; omega) (wDisj u huLt hdisj)).2).trans (zero_mul _)
  · by_cases h2 : r < top
    · -- Range 2: inside the aligned `2^jBits`-row blocks (`wRow ≤ r < wRow + jBits`).
      let rsMid := (B.point.toList.drop wRow).take (r - wRow)
      have hlenMid : rsMid.length = r - wRow := by simp [rsMid]; omega
      have hrsSplit : rs = rsRow ++ rsMid := by
        dsimp only [rs, rsRow, rsMid]
        rw [← List.take_add, show wRow + (r - wRow) = r by omega]
      have wRowFoldZero (u : Nat) (huLt : u < 2 ^ PadRows.f0 B.plan)
          (hu : 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ u) :
          foldAll (weight B) rsRow u = zero := by
        apply fold_blank
        rw [hlenRow]
        exact wDisj u huLt (Or.inr hu)
      split <;> simp only [honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] <;>
        refine sumTo_eq_zero _ fun j hj => ?_
      · change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
        let blk := j / 2 ^ (jBits - (rsMid.length + 1))
        have hblk : blk < 2 ^ (PadRows.f0 B.plan - jBits) := by
          dsimp only [blk]
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          rw [hlenR] at hj
          rwa [show PadRows.f0 B.plan - jBits + (jBits - (rsMid.length + 1)) =
            B.plan.bitVars - r - 1 by rw [hlenMid]; omega]
        rw [hrs_def, hrsSplit, foldAll_append, foldAll_append]
        by_cases hlast : blk + 1 < 2 ^ (PadRows.f0 B.plan - jBits)
        · have hz : ∀ k, k < 2 ^ jBits → rowFold B z (blk * 2 ^ jBits + k) = zero := by
            intro k hk
            have h1 : (blk + 1) * 2 ^ jBits + 2 ^ jBits ≤ 2 ^ PadRows.f0 B.plan := by
              rw [hpowF0, ← Nat.succ_mul]
              exact Nat.mul_le_mul_right (2 ^ jBits) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact zFoldNonUni _ (by omega)
          exact (congrArg (mul _ ·) (pair_zero_of_block (rowFold B z) rsMid j jBits
            (by rw [hlenMid]; omega) hz).1).trans (mul_zero _)
        · have hw0 : ∀ k, k < 2 ^ jBits → foldAll (weight B) rsRow (blk * 2 ^ jBits + k) = zero := by
            intro k hk
            have hblk_eq : blk = 2 ^ (PadRows.f0 B.plan - jBits) - 1 :=
              Nat.le_antisymm (Nat.le_sub_one_of_lt hblk) (Nat.sub_le_of_le_add (Nat.le_of_not_lt hlast))
            have hge : 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ blk * 2 ^ jBits := by
              rw [hblk_eq, Nat.sub_mul, Nat.one_mul, ← hpowF0]
              exact Nat.le_refl _
            have hltU : blk * 2 ^ jBits + k < 2 ^ PadRows.f0 B.plan := by
              have hle : (blk + 1) * 2 ^ jBits ≤ 2 ^ PadRows.f0 B.plan := by
                rw [hpowF0]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hblk)
              rw [Nat.add_mul, Nat.one_mul] at hle; omega
            exact wRowFoldZero _ hltU (Nat.le_trans hge (Nat.le_add_right _ _))
          exact (congrArg (mul · _) (pair_zero_of_block (foldAll (weight B) rsRow) rsMid j jBits
            (by rw [hlenMid]; omega) hw0).1).trans (zero_mul _)
      · change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
        let blk := j / 2 ^ (jBits - (rsMid.length + 1))
        have hblk : blk < 2 ^ (PadRows.f0 B.plan - jBits) := by
          dsimp only [blk]
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          rw [hlenR] at hj
          rwa [show PadRows.f0 B.plan - jBits + (jBits - (rsMid.length + 1)) =
            B.plan.bitVars - r - 1 by rw [hlenMid]; omega]
        rw [hrs_def, hrsSplit, foldAll_append, foldAll_append]
        by_cases hlast : blk + 1 < 2 ^ (PadRows.f0 B.plan - jBits)
        · have hz : ∀ k, k < 2 ^ jBits → rowFold B z (blk * 2 ^ jBits + k) = zero := by
            intro k hk
            have h1 : (blk + 1) * 2 ^ jBits + 2 ^ jBits ≤ 2 ^ PadRows.f0 B.plan := by
              rw [hpowF0, ← Nat.succ_mul]
              exact Nat.mul_le_mul_right (2 ^ jBits) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact zFoldNonUni _ (by omega)
          exact (congrArg (mul _ ·) (pair_zero_of_block (rowFold B z) rsMid j jBits
            (by rw [hlenMid]; omega) hz).2).trans (mul_zero _)
        · have hw0 : ∀ k, k < 2 ^ jBits → foldAll (weight B) rsRow (blk * 2 ^ jBits + k) = zero := by
            intro k hk
            have hblk_eq : blk = 2 ^ (PadRows.f0 B.plan - jBits) - 1 :=
              Nat.le_antisymm (Nat.le_sub_one_of_lt hblk) (Nat.sub_le_of_le_add (Nat.le_of_not_lt hlast))
            have hge : 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ blk * 2 ^ jBits := by
              rw [hblk_eq, Nat.sub_mul, Nat.one_mul, ← hpowF0]
              exact Nat.le_refl _
            have hltU : blk * 2 ^ jBits + k < 2 ^ PadRows.f0 B.plan := by
              have hle : (blk + 1) * 2 ^ jBits ≤ 2 ^ PadRows.f0 B.plan := by
                rw [hpowF0]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hblk)
              rw [Nat.add_mul, Nat.one_mul] at hle; omega
            exact wRowFoldZero _ hltU (Nat.le_trans hge (Nat.le_add_right _ _))
          exact (congrArg (mul · _) (pair_zero_of_block (foldAll (weight B) rsRow) rsMid j jBits
            (by rw [hlenMid]; omega) hw0).2).trans (zero_mul _)
    · -- Range 3: above `top = wRow + jBits`. Every top block of `z` is zero!
      let rsHi := (B.point.toList.drop top).take (r - top)
      have hlenHi : rsHi.length = r - top := by simp [rsHi]; omega
      have hrsSplit : rs = B.point.toList.take top ++ rsHi := by
        dsimp only [rs, rsHi]
        rw [← List.take_add, show top + (r - top) = r by omega]
      have zAbove (k : Nat) (hk : k < 2 ^ (B.plan.bitVars - r)) :
          foldAll (tableBitsAt tier B.plan z) rs k = zero := by
        rw [hrsSplit, foldAll_append]
        apply fold_blank
        rw [hlenHi]
        intro t ht
        apply zAtTopAll
        have h1 : (k + 1) * 2 ^ (r - top) ≤ 2 ^ (PadRows.f0 B.plan - jBits) := by
          have := Nat.mul_le_mul_right (2 ^ (r - top)) (Nat.succ_le_of_lt hk)
          rw [← Nat.pow_add] at this
          rwa [show B.plan.bitVars - r + (r - top) = PadRows.f0 B.plan - jBits by omega] at this
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      split <;> simp only [honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] <;>
        refine sumTo_eq_zero _ fun j hj => ?_
      · change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
        rw [hlenR] at hj
        have hp : 2 ^ (B.plan.bitVars - r) = 2 ^ (B.plan.bitVars - r - 1) * 2 :=
          (congrArg (2 ^ ·) (by omega : B.plan.bitVars - r = (B.plan.bitVars - r - 1) + 1)).trans
            (Nat.pow_succ _ _)
        rw [hrs_def, zAbove (2 * j) (by omega), mul_zero]
      · change j < 2 ^ (B.plan.bitVars - rs.length - 1) at hj
        rw [hlenR] at hj
        have hp : 2 ^ (B.plan.bitVars - r) = 2 ^ (B.plan.bitVars - r - 1) * 2 :=
          (congrArg (2 ^ ·) (by omega : B.plan.bitVars - r = (B.plan.bitVars - r - 1) + 1)).trans
            (Nat.pow_succ _ _)
        rw [hrs_def]
        unfold slope
        rw [zAbove (2 * j) (by omega), zAbove (2 * j + 1) (by omega), sub_self, mul_zero]

#assert_std_axioms highWordFactor_ne_zero topRowFactor_ne_zero rowFold_add rowFold_zero
  rowFold_congr_row rowFold_padBlock padEval_combine coeff_ofLimbs
  padRow_surjective_of_pivots bankRow_h4_of_pad_rank bankRow_all_rounds_zero

end AtWidth

/-! Five-word API. All rank, folding and cancellation proofs above are shared. -/

abbrev rowFold := @AtWidth.rowFold .five
abbrev padEval := @AtWidth.padEval .five
abbrev highWordFactor := @AtWidth.highWordFactor .five
abbrev topRowFactor := @AtWidth.topRowFactor .five
abbrev padRowMatrix := @AtWidth.padRowMatrix .five
abbrev bankRowLimbs (B : Batch.Inputs) (B_rows : Nat) (x : Table) : Fin (5 * B_rows) → GF2_64 :=
  AtWidth.bankRowLimbs B B_rows x

theorem highWordFactor_ne_zero : ∀ (rs : List BinExt320),
    (∀ r ∈ rs, r ≠ one) → highWordFactor rs ≠ zero :=
  @AtWidth.highWordFactor_ne_zero .five

theorem topRowFactor_ne_zero : ∀ (rs : List BinExt320),
    (∀ r ∈ rs, r ≠ zero) → topRowFactor rs ≠ zero :=
  @AtWidth.topRowFactor_ne_zero .five

theorem rowFold_add (B : Batch.Inputs) (x y : Table) (u : Nat) : rowFold B (OpeningMask.add x y) u = add (rowFold B x u) (rowFold B y u) :=
  @AtWidth.rowFold_add .five B x y u

theorem rowFold_zero (B : Batch.Inputs) (u : Nat) : rowFold B OpeningMask.zero u = zero :=
  @AtWidth.rowFold_zero .five B u

theorem rowFold_congr_row (B : Batch.Inputs) {x y : Table} {u : Nat}
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (h : ∀ w, w < 2 ^ rowBits B.plan → x (u, w) = y (u, w)) : rowFold B x u = rowFold B y u :=
  @AtWidth.rowFold_congr_row .five B x y u fit h

theorem rowFold_padBlock (B : Batch.Inputs) (u v : Nat) (p : Nat → GF2_64)
    (hp : ∀ y, 2 ^ PadRows.width B.plan ≤ y → p y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars) : rowFold B (rowTable u p) v =
      if v = u then
        mul (highWordFactor ((B.point.toList.drop (6 + PadRows.width B.plan)).take
          (rowBits B.plan - PadRows.width B.plan))) (padEval B p)
      else zero :=
  @AtWidth.rowFold_padBlock .five B u v p hp hw fit

theorem padEval_combine (B : Batch.Inputs) (ν : Nat → Nat → GF2_64) (a : Nat → GF2) (i : Nat) : ∀ d, GF2.ofBool (extBit (padEval B (combinePad ν a d)) i) =
      psum d (fun j => padRowMatrix B ν i j * a j) :=
  @AtWidth.padEval_combine .five B ν a i

theorem padRow_surjective_of_pivots (B : Batch.Inputs) (ν : Nat → Nat → GF2_64) (d : Nat)
    (hν : ∀ j y, 2 ^ PadRows.width B.plan ≤ y → ν j y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + PadRows.width B.plan)).take
      (rowBits B.plan - PadRows.width B.plan), r ≠ one)
    (pivot : (RowRank.eliminate 320 d (padRowMatrix B ν)).2.length = 320)
    (u : Nat) (target : BinExt320) : ∃ a : Nat → GF2,
      ∀ v, rowFold B (rowTable u (combinePad ν a d)) v = if v = u then target else zero :=
  @AtWidth.padRow_surjective_of_pivots .five B ν d hν hw fit hiNe pivot u target

theorem bankRow_h4_of_pad_rank {KF KS KL : Type} (B : Batch.Inputs) (B_rows d : Nat)
    (ν : Nat → Nat → GF2_64) (κ : Nat → Nat → Table)
    (hν : ∀ j y, 2 ^ PadRows.width B.plan ≤ y → ν j y = 0)
    (hw : PadRows.width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + PadRows.width B.plan)).take
      (rowBits B.plan - PadRows.width B.plan), r ≠ one)
    (pivot : (RowRank.eliminate 320 d (padRowMatrix B ν)).2.length = 320)
    (unif : Nat × Nat → Bool)
    {Fib : Table → KF → GF2_64} {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64}
    (hf : FLinear Fib) (hs : FLinear S) (hl : FLinear LR)
    (quiet : ∀ u, u < B_rows → ∀ j, j < d →
      Supp unif (κ u (j / 64)) ∧ Fib (κ u (j / 64)) = OpeningMask.zero ∧
      S (κ u (j / 64)) = OpeningMask.zero ∧ LR (κ u (j / 64)) = OpeningMask.zero)
    (onBank : ∀ u, u < B_rows → ∀ j, j < d → ∀ v, v < B_rows → ∀ y, y < 2 ^ rowBits B.plan →
      κ u (j / 64) (v, y) = rowTable u (ν (j / 64)) (v, y)) : PadKernelReachesCoupling unif Fib S LR (bankRowLimbs B B_rows) :=
  @AtWidth.bankRow_h4_of_pad_rank .five KF KS KL B B_rows d ν κ hν hw fit hiNe pivot unif Fib S LR hf hs hl quiet onBank

theorem bankRow_all_rounds_zero (B : Batch.Inputs) (B_rows jBits : Nat) (z : Table)
    (hbit : B.plan.bitVars = 6 + rowBits B.plan + PadRows.f0 B.plan)
    (hj : jBits < PadRows.f0 B.plan)
    (wDisj : ∀ u, u < 2 ^ PadRows.f0 B.plan →
      (u < B_rows ∨ 2 ^ PadRows.f0 B.plan - 2 ^ jBits ≤ u) →
      ∀ i, i < 2 ^ (6 + rowBits B.plan) → weight B (u * 2 ^ (6 + rowBits B.plan) + i) = zero)
    (zData : ∀ u, B_rows ≤ u → u < 2 ^ PadRows.f0 B.plan - 2 ^ jBits →
      ∀ y, y < 2 ^ rowBits B.plan → z (u, y) = 0)
    (zBank : ∀ u, u < B_rows → rowFold B z u = zero)
    (topNe : ∀ r ∈ B.point.toList.drop (6 + rowBits B.plan + jBits), r ≠ zero)
    (finalZero : mle (tableBits B.plan z) B.point.toList = zero) : ∀ i, i < 2 * B.plan.bitVars → clear B z i = zero :=
  @AtWidth.bankRow_all_rounds_zero .five B B_rows jBits z hbit hj wDisj zData zBank topNe finalZero

#assert_std_axioms highWordFactor_ne_zero topRowFactor_ne_zero rowFold_add rowFold_zero
  rowFold_congr_row rowFold_padBlock padEval_combine combinePad_support
  padRow_surjective_of_pivots bankRow_h4_of_pad_rank bankRow_all_rounds_zero
end Dsig.Crypto.UniformZkWholeProofHvzk.BankRow
