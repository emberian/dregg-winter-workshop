import Hfhss.StreamReinsPire

/-!
# Exact quadratic attention over a commutative ring

The dual features in the retention simulator (nonlinear-confidential.md) store the
factor two on the query alone. Group the strict upper triangle by column j
so its row indices are exactly i < j. No square roots or division are needed.

The identities hold before rescaling, including over a CRT ring. They do
not account for intermediate truncations, integer wraparound or MAC checks.
-/

namespace Hfhss.QuadraticAttention

open Lean.Grind Hfhss.StreamReinsPire

variable {R : Type} [CommRing R]

/-- Pair the query's diagonal and doubled cross terms with the key's
unscaled upper triangle. -/
theorem dual_exact (D : Nat) (q k : Nat → R) :
    sumTo (fun i => q i ^ 2 * k i ^ 2) D +
      sumTo (fun j => sumTo (fun i => (2 * q i * q j) * (k i * k j)) j) D =
    (sumTo (fun i => q i * k i) D) ^ 2 := by
  induction D with
  | zero => simp only [sumTo]; grind
  | succ n ih =>
    have cross : sumTo (fun i => (2 * q i * q n) * (k i * k n)) n =
        sumTo (fun i => q i * k i) n * (2 * q n * k n) := by
      rw [← sumTo_mul_right]
      exact sumTo_congr _ _ _ (fun _ _ => by grind)
    simp only [sumTo, cross]
    grind

/-- One value coordinate of the dense retention state, indexed by i ≤ j.
The weights can be arbitrary, including quantized decay coefficients. -/
def state (T : Nat) (k : Nat → Nat → R) (weight value : Nat → R) (i j : Nat) : R :=
  sumTo (fun t => k t i * k t j * (weight t * value t)) T

/-- Reading the dense state equals scoring each key by a squared dot
product and then accumulating the weighted values. -/
theorem retention_exact (D T : Nat) (q : Nat → R) (k : Nat → Nat → R)
    (weight value : Nat → R) :
    sumTo (fun i => q i ^ 2 * state T k weight value i i) D +
      sumTo (fun j => sumTo (fun i => (2 * q i * q j) * state T k weight value i j) j) D =
    sumTo (fun t => (sumTo (fun i => q i * k t i) D) ^ 2 * weight t * value t) T := by
  unfold state
  simp only [mul_sumTo']
  rw [sumTo_comm D T]
  have swap (j : Nat) := sumTo_comm j T
    (fun i t => (2 * q i * q j) * (k t i * k t j * (weight t * value t)))
  simp only [swap]
  rw [sumTo_comm D T, ← sumTo_add]
  apply sumTo_congr
  intro t _
  rw [← dual_exact, Semiring.mul_assoc _ (weight t), Semiring.right_distrib]
  simp only [← sumTo_mul_right]
  congr 1
  · exact sumTo_congr _ _ _ (fun _ _ => by grind)
  · exact sumTo_congr _ _ _ (fun _ _ => sumTo_congr _ _ _ (fun _ _ => by grind))

/-- Both diagonals have scale s. The off-diagonal scales a and b may differ. -/
def scaledScore (D : Nat) (q k : Nat → R) (s a b : R) : R :=
  sumTo (fun i => (s * q i ^ 2) * (s * k i ^ 2)) D +
    sumTo (fun j => sumTo (fun i => (a * q i * q j) * (b * k i * k j)) j) D

/-- Choosing a = 2s and b = s cancels the entire correction at any
fixed-point scale, even when s is not invertible. -/
theorem scaled_residual (D : Nat) (q k : Nat → R) (s a b : R) :
    scaledScore D q k s a b - s ^ 2 * (sumTo (fun i => q i * k i) D) ^ 2 =
    (a * b - 2 * s ^ 2) *
      sumTo (fun j => sumTo (fun i => q i * q j * (k i * k j)) j) D := by
  unfold scaledScore
  rw [← dual_exact, Semiring.left_distrib]
  have diag : sumTo (fun i => (s * q i ^ 2) * (s * k i ^ 2)) D =
      s ^ 2 * sumTo (fun i => q i ^ 2 * k i ^ 2) D := by
    rw [mul_sumTo']
    exact sumTo_congr _ _ _ (fun _ _ => by grind)
  rw [diag]
  have cancel (x y z w : R) : y = z + w → x + y - (x + z) = w := by grind
  apply cancel
  simp only [mul_sumTo', ← sumTo_add]
  exact sumTo_congr _ _ _ (fun _ _ => sumTo_congr _ _ _ (fun _ _ => by grind))

/-- For q = (1,1) and k = (1,-1), scaling both off-diagonals by
round(4096 √2) = 5793 as in the symmetric Q12 mixer in
`bonsai-model/src/algebraic_mpc.rs` gives a nonzero score numerator. -/
theorem symmetric_q12_residual :
    let q := fun _ : Nat => (1 : Int)
    let k := fun i : Nat => if i = 0 then (1 : Int) else -1
    (sumTo (fun i => q i * k i) 2) ^ 2 = 0 ∧
      scaledScore 2 q k 4096 5793 5793 = -4417 ∧
      scaledScore 2 q k 4096 8192 4096 = 0 := by decide

end Hfhss.QuadraticAttention

#assert_std_axioms
  Hfhss.QuadraticAttention.dual_exact
  Hfhss.QuadraticAttention.retention_exact
  Hfhss.QuadraticAttention.scaled_residual
  Hfhss.QuadraticAttention.symmetric_q12_residual
