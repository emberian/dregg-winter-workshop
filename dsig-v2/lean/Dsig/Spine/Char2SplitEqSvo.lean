-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.Batch
import Dsig.Spine.HonestRounds
import Dsig.Piop.TwistChar2
import Dsig.Piop.TwistOneBit
import Dsig.Piop.PiopSoundEval
import Dsig.Tactics.StdAxioms

/-!
# The packed prefix of the slab claim batch

The two indices of `claim_batch::gamma_fold` are different low word indices in
the same block. Folding just the diagonal would give the wrong quadratic.
The proof compares the two coefficients actually sent with `honestPoly` for
every prefix, including adaptively chosen challenges. The suffix starts with
exactly the two dense folds. All indices are little endian.

The statement is about the ordinary multilinear claim batch. The PCS affine
combiner also has cross-block terms and is a different algorithm.
-/
namespace Dsig.Spine.Char2SplitEqSvo

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.HonestRounds (honestPoly slope)
set_option autoImplicit false

variable {R : Type} [LawfulField R]

theorem split_eq (lo hi : List R) (x y : List Bool) (hx : x.length = lo.length) :
    eqCube (lo ++ hi) (x ++ y) = mul (eqCube lo x) (eqCube hi y) := by
  induction lo generalizing x with
  | nil => simp_all [eqCube, one_mul]
  | cons z zs ih =>
    cases x with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases b <;> simp only [List.cons_append, eqCube, ih bs hx, mul_assoc]

/-- An entry of the high-weight histogram for a fixed low position. -/
def hist (rows : Nat) (w v : Nat → R) : R :=
  sumTo (fun h => mul (w h) (v h)) rows

/-- The packed word contributes its weight once per set lane. -/
theorem packed_lane (rows : Nat) (w : Nat → R) (words : Nat → UInt64) (u : Fin 64) :
    sumTo (fun h => if (words h).toNat.testBit u.val then w h else zero) rows =
      hist rows w (fun h => bitVal ((words h).toNat.testBit u.val)) := by
  apply sumTo_congr
  intro h _
  dsimp only
  cases (words h).toNat.testBit u.val <;> simp [bitVal, mul_one, LawfulCommRing.mul_zero]

/-- Transposing the packed words before accumulating commutes with applying
the 64 lane weights. This also covers the word view with weights X^u. -/
theorem project (rows : Nat) (w a : Nat → R) (bits : Nat → Nat → R) :
    sumTo (fun u => mul (a u) (hist rows w (fun h => bits h u))) 64 =
      hist rows w (fun h => sumTo (fun u => mul (a u) (bits h u)) 64) := by
  unfold hist
  simp only [← sumTo_mul_left]
  rw [Dsig.Piop.Verifier.sumTo_comm]
  exact sumTo_congr _ fun h _ => sumTo_congr _ fun u _ => by field_alg

/-- A bilinear histogram, stride `d` words per row. -/
def gamma (d rows : Nat) (w v : Nat → R) (x y : Nat) : R :=
  hist rows (fun h => w (x + d * h)) (fun h => v (y + d * h))

/-- For one split term, scale the histogram by the low equality weight.
The statement is linear in `w`, so the same aggregate handles a batch. -/
theorem outer (d rows : Nat) (w v : Nat → R) (x y : Nat) (l : R) (hi : Nat → R)
    (hw : ∀ h, h < rows → w (x + d * h) = mul l (hi h)) :
    gamma d rows w v x y = mul l (hist rows hi (fun h => v (y + d * h))) := by
  unfold gamma hist
  rw [← sumTo_mul_left]
  exact sumTo_congr _ fun h hh => by dsimp only; rw [hw h hh, mul_assoc]

/-- In the multiplier, contract all the single-row operands into a 64×64
histogram. Feeding the unit vectors against its rows back to the unchanged
round code reconstructs that histogram entry for entry. The bound on x is
the public lane count, independent of the values of all the input words. -/
theorem unit_histogram (g : Nat → Nat → R) (x y : Nat) (hx : x < 64) :
    hist 64 (fun i => bitVal (decide (i = x))) (fun i => g i y) = g x y :=
  sumTo_ind_mul (fun i => g i y) x 64 hx

/-- Histogram entry from a packed word stream, including the high bits
of words whose *weight* is truncated. -/
theorem word_histogram (rows : Nat) (w : Nat → R) (words : Nat → UInt64) (x y : Fin 64)
    (v : Nat → R) (hv : ∀ h, h < rows →
      v (y.val + 64*h) = bitVal ((words h).toNat.testBit y.val)) :
    sumTo (fun h => if (words h).toNat.testBit y.val then w (x.val + 64*h) else zero) rows =
      gamma 64 rows w v x.val y.val := by
  rw [packed_lane rows (fun h => w (x.val + 64*h)) words y]
  apply sumTo_congr
  intro h hh
  dsimp only
  rw [hv h hh]

def cross (g : Nat → Nat → R) (x y : Nat) : R :=
  add (g (2*x) (2*y+1)) (g (2*x+1) (2*y))

def allFour (g : Nat → Nat → R) (x y : Nat) : R :=
  add (add (g (2*x) (2*y)) (cross g x y)) (g (2*x+1) (2*y+1))

def step (g : Nat → Nat → R) (r : R) (x y : Nat) : R :=
  add (g (2*x) (2*y)) (mul r (add (cross g x y) (mul r (allFour g x y))))

def folds (g : Nat → Nat → R) : List R → Nat → Nat → R
  | [] => g
  | r :: rs => folds (step g r) rs

theorem step_eq (h2 : Char2 R) (d rows : Nat) (w v : Nat → R) (r : R) :
    step (gamma (2*d) rows w v) r = gamma d rows (foldLow w r) (foldLow v r) := by
  funext x y
  simp only [step, allFour, cross, gamma, hist, ← sumTo_add, ← sumTo_mul_left]
  apply sumTo_congr
  intro h _
  simp only [foldLow, sub_char2 h2, Nat.mul_add, Nat.mul_assoc, Nat.add_right_comm _ 1 (2 * _)]
  have vanish : add (mul r (mul (w (2*x + 2*(d*h))) (v (2*y + 2*(d*h)))))
      (mul r (mul (w (2*x + 2*(d*h))) (v (2*y + 2*(d*h))))) = zero := add_self_char2 h2 _
  refine Eq.trans (add_zero _).symm ?_
  rw [← vanish]
  field_alg

theorem folds_eq (h2 : Char2 R) (k rows : Nat) (w v : Nat → R) (rs : List R)
    (hk : rs.length ≤ k) :
    folds (gamma (2^k) rows w v) rs =
      gamma (2^(k-rs.length)) rows (foldAll w rs) (foldAll v rs) := by
  induction rs generalizing k w v with
  | nil => rfl
  | cons r rs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
      rw [folds, Nat.pow_succ', step_eq h2, ih _ _ _ hk]
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, foldAll]

/-- The two transmitted coefficients `c0,c2`, summed over the low pairs. -/
def msg (pairs : Nat) (g : Nat → Nat → R) : R × R :=
  (sumTo (fun i => g (2*i) (2*i)) pairs, sumTo (fun i => allFour g i i) pairs)

theorem msg_eq (h2 : Char2 R) (p rows : Nat) (w v : Nat → R) :
    msg p (gamma (2*p) rows w v) =
      (sumTo (fun i => mul (w (2*i)) (v (2*i))) (p*rows),
       sumTo (fun i => mul (slope w i) (slope v i)) (p*rows)) := by
  apply Prod.ext
  · simp only [msg, gamma, hist, sumTo_mul_split _ p rows]
    rw [Dsig.Piop.Verifier.sumTo_comm]
    simp only [Nat.mul_add, Nat.mul_assoc]
  · simp only [msg, allFour, cross, gamma, hist, ← sumTo_add, sumTo_mul_split _ p rows]
    rw [Dsig.Piop.Verifier.sumTo_comm]
    apply sumTo_congr
    intro h _
    apply sumTo_congr
    intro i _
    simp only [slope, sub_char2 h2, Nat.mul_add, Nat.mul_assoc, Nat.add_right_comm _ 1 (2 * _)]
    field_alg

/-- Every round before the cut agrees with the unsplit reference, at either
field width and for any mixture of terms. `k = 4,5` gives 16,32 low positions. -/
theorem rounds (F : ChallengeField) (k n : Nat) (w v : Nat → F.E) (rs : List F.E)
    (hk : rs.length < k) :
    msg (2^(k-rs.length-1)) (folds (gamma (2^k) (2^n) w v) rs) =
      ((honestPoly (k+n) w v rs).coeffs.getD 0 zero,
       (honestPoly (k+n) w v rs).coeffs.getD 2 zero) := by
  rw [folds_eq F.char2 _ _ _ _ _ (Nat.le_of_lt hk),
      show 2^(k-rs.length) = 2 * 2^(k-rs.length-1) by
        rw [← Nat.pow_succ', show (k-rs.length-1).succ = k-rs.length by omega],
      msg_eq F.char2, ← Nat.pow_add, show k-rs.length-1+n = k+n-rs.length-1 by omega]
  rfl

/-- The first materialized table has one entry per block. Binding any
suffix to it gives exactly the unsplit table, including the final value. -/
theorem materialize (v : Nat → R) (rs tail : List R) :
    foldAll (fun h => Twist.mle (fun b => v (b + 2^rs.length * h)) rs) tail =
      foldAll v (rs ++ tail) := by
  rw [foldAll_append]
  exact congrArg (fun f => foldAll f tail) (funext fun h => (foldAll_eq_mle_low rs v h).symm)

theorem base_words (F : ChallengeField) (v : Nat → GF2_64) (rs tail : List F.E) :
    foldAll (fun h => Twist.mle (fun b => ofLimb0 (v (b + 2^rs.length * h))) rs) tail =
      foldAll (fun i => ofLimb0 (v i)) (rs ++ tail) :=
  materialize (R := F.E) (fun i => ofLimb0 (v i)) rs tail

#assert_std_axioms unit_histogram word_histogram split_eq packed_lane project outer step_eq folds_eq msg_eq rounds materialize base_words
end Dsig.Spine.Char2SplitEqSvo
