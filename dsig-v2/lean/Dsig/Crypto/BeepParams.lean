-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.BinPcsAffine
import Dsig.Tooth

/-!
# Exact BEEP error terms (ePrint 2026/2930)

The field size is `q`, the allowed number of disagreements is `r`, and
`degree / q` bounds the error of one check. All examples without a separate
MCA estimate charge `M = q`. The arithmetic certificates for §4 use the
Johnson list formula for every interleaving, all three terms of each binary
reduction, and, when switching codes, the three additional terms of Theorem
4.6. They assume the stated distance and evader bounds and the paper's
composition theorem. They make no claim about a deployed protocol.

The field size matters even with arbitrarily many samples. At `q = 2^128`
the affine post-sample bound is exactly `2^-127`. The scalar bound also
exceeds `2^-128` at every positive radius.
-/

namespace Dsig.Crypto.Beep.Params

open Dsig.ConcreteSecurity

set_option autoImplicit false

/-- Theorem 3.4 with threshold `r + 2`, using the weaker denominator
`(r+1)²` as in the three-round reduction of Theorem 4.3. -/
def scalarDeep (q M L r degree m : Nat) : Frac :=
  Frac.ofDiv ((M * L) ^ 3 * degree ^ m) ((r + 1) ^ 2 * q ^ m)

def scalarFold (q r : Nat) : Frac := Frac.ofDiv (r + 1) q

/-- Theorem 5.3 at threshold `2q`. The list bound applies to the
dimension-`dim+1` code. Use the trivial bound if the side condition fails. -/
def affineDeep (q L dim r m : Nat) : Frac :=
  if 2 ≤ q ∧ (r + 2) * (r + 1) ≤ 2 * q then
    Frac.ofDiv ((q * L) ^ 3 * (dim + 1) ^ m) (3 * q ^ m)
  else 1

def affineFold (q : Nat) : Frac := Frac.ofDiv 2 q

private theorem count_to_frac {bad den scale num : Nat} (hd : 0 < den)
    (hs : 0 < scale) (h : bad * scale ≤ num) :
    Frac.ofDiv bad den ≤ Frac.ofDiv num (scale * den) := by
  rw [Frac.le_def, Frac.ofDiv, dif_pos hd, Frac.ofDiv, dif_pos (Nat.mul_pos hs hd)]
  change bad * (scale * den) ≤ num * den
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem scalarDeep_of_count {badCount q M L r degree m : Nat} (hq : 0 < q)
    (h : badCount * (r + 1) ^ 2 ≤ (M * L) ^ 3 * degree ^ m) :
    Frac.ofDiv badCount (q ^ m) ≤ scalarDeep q M L r degree m :=
  count_to_frac (Nat.pow_pos hq) (Nat.pow_pos (Nat.succ_pos _)) h

theorem scalarFold_of_count {badCount q r : Nat} (hq : 0 < q) (h : badCount ≤ r + 1) :
    Frac.ofDiv badCount q ≤ scalarFold q r := by
  unfold scalarFold Frac.ofDiv
  rw [dif_pos hq, dif_pos hq, Frac.le_def]
  exact Nat.mul_le_mul_right q h

/-- At `t = 2q` the denominator in (10) is at least `3q³`, allowing
three powers of `q` to cancel from the affine challenge count. -/
theorem affine_count {badCount q L dim m : Nat}
    (h : badCount * (2*q * (2*q - 1) * (2*q - q)) ≤ (q^2*L)^3 * (dim+1)^m)
    (hq : 2 ≤ q) : badCount * 3 ≤ (q * L) ^ 3 * (dim + 1) ^ m := by
  have den : 3 * q^3 ≤ 2*q * (2*q - 1) * (2*q - q) := by
    calc
      _ = q * (3 * q) * q := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      _ ≤ q * (2 * (2*q - 1)) * q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [show 2*q - q = q by omega]; ac_rfl
  have num : (q^2 * L)^3 = (q * L)^3 * q^3 := by
    simp only [Nat.pow_succ _ 2, Nat.pow_two]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < q by omega) : 0 < q ^ 3)
  rw [Nat.mul_assoc badCount]
  rw [num, Nat.mul_right_comm _ (q^3)] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ den) h

theorem affineDeep_of_count {badCount q L dim r m : Nat} (hq : 2 ≤ q)
    (hN : (r + 2) * (r + 1) ≤ 2 * q)
    (h : badCount * 3 ≤ (q * L) ^ 3 * (dim + 1) ^ m) :
    Frac.ofDiv badCount (q ^ m) ≤ affineDeep q L dim r m := by
  rw [affineDeep, if_pos ⟨hq, hN⟩]
  exact count_to_frac (Nat.pow_pos (by omega)) (by decide) h

theorem affineFold_of_count {badCount q : Nat} (hq : 0 < q) (h : badCount ≤ 2 * q) :
    Frac.ofDiv badCount (q ^ 2) ≤ affineFold q := by
  unfold affineFold Frac.ofDiv
  rw [dif_pos (Nat.pow_pos hq), dif_pos hq, Frac.le_def]
  change badCount * q ≤ 2 * q ^ 2
  rw [Nat.pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- At a fixed number of bits `b`, a field of size `2^b` cannot certify
`b` bits from this scalar folding estimate at positive radius. -/
theorem scalarFold_shortfall (b r : Nat) (hr : 0 < r) :
    Frac.twoNeg b < scalarFold (2 ^ b) r := by
  rw [scalarFold, Frac.ofDiv, dif_pos (Nat.two_pow_pos b), Frac.lt_def]
  change 1 * 2 ^ b < (r + 1) * 2 ^ b
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)

#tooth affineFold_128 :
    affineFold (2 ^ 128) ≤ Frac.twoNeg 127 ∧
    Frac.twoNeg 127 ≤ affineFold (2 ^ 128) ∧
    Frac.twoNeg 128 < affineFold (2 ^ 128) := by decide +kernel

#assert_std_axioms scalarDeep_of_count scalarFold_of_count affine_count affineDeep_of_count affineFold_of_count
  scalarFold_shortfall affineFold_128

/-- `inter` bounds the agreement of distinct codewords. For RS this is
`dim - 1`. Every interleaving inherits the same bound, since distinct
interleaved words differ in at least one row. -/
structure Row where
  n : Nat
  dim : Nat
  inter : Nat
  r : Nat
  L : Nat

/-- At the last integral radius strictly inside the Johnson region.
Increasing the radius by even one position loses the list certificate. -/
def Row.lastJohnson (x : Row) : Bool :=
  decide (0 < x.dim ∧ x.dim ≤ x.inter + 1 ∧ 0 < x.r ∧ x.r + x.inter < x.n ∧
    0 < x.L ∧ BinPcsAffine.johnsonList x.n (x.n - x.r) x.inter = some x.L ∧
    BinPcsAffine.johnsonList x.n (x.n - (x.r + 1)) x.inter = none)

inductive Check where
  | univariate
  | multilinear

/-- Lemmas 2.5 and 2.8. A sample of a multilinear extension consumes a
tuple of field elements. We use the conservative univariate numerator
`size` from Table 1. -/
def Check.degree (c : Check) (size : Nat) : Nat :=
  match c with
  | .univariate => size
  | .multilinear => Nat.log2 (size - 1) + 1

/-- The three errors in Theorem 4.3, including the sumcheck and the
batching challenge. The two interleavings use the same Johnson bound. -/
def Row.binary (x : Row) (q M degree m : Nat) : List Frac :=
  [scalarDeep q M x.L x.r degree m, Frac.ofDiv (x.r + 1 + 2 * x.L) q,
    Frac.ofDiv x.L q]

/-- Step 1 of Construction 4.5. Reduce `2^depth` interleaved rows by
pair folds. Count every round with no MCA savings. At the first check
the message has `dim * 2^(depth-1)` symbols. -/
def Row.folding (x : Row) (q depth m : Nat) (c : Check) : List Frac :=
  (List.range depth).flatMap fun i =>
    x.binary q q (c.degree (x.dim * 2 ^ (depth - (i + 1)))) m

/-- The last three errors in Theorem 4.6. The new code `y` carries the
same message. Its list size controls both the collision and batching
terms. The queries use the old code's relative agreement. -/
def Row.switching (x y : Row) (q m queries : Nat) : List Frac :=
  [Frac.ofDiv (y.L ^ 2 * x.dim ^ m) (2 * q ^ m),
   Frac.ofDiv ((x.n - x.r) ^ queries) (x.n ^ queries),
   Frac.ofDiv y.L q]

def meets (bits : Nat) (terms : List Frac) : Bool :=
  terms.all (fun a => decide (a ≤ Frac.twoNeg bits))

theorem meets_iff {bits : Nat} {terms : List Frac} :
    meets bits terms = true ↔ ∀ a ∈ terms, a ≤ Frac.twoNeg bits := by
  simp [meets, List.all_eq_true]

/-- Arithmetic of a WHIR-style 4-to-1 fold followed by a switch in
rate from 1/8 to 1/2. Four samples per fold and two on the new word. -/
def beforeSwitch : Row := ⟨16384, 2048, 2047, 10592, 6657⟩
def afterSwitch : Row := ⟨4096, 2048, 2047, 1200, 1509⟩

theorem whir_192 :
    beforeSwitch.lastJohnson = true ∧ afterSwitch.lastJohnson = true ∧
    beforeSwitch.dim = afterSwitch.dim ∧
    meets 128 (beforeSwitch.folding (2^192) 2 4 .univariate ++
      beforeSwitch.switching afterSwitch (2^192) 2 86) = true := by decide +kernel

#tooth whir_one_less_query :
    meets 128 (beforeSwitch.switching afterSwitch (2^192) 2 85) = false := by
  decide +kernel

/-- BaseFold-style binary reduction, assuming relative distance at
least 3/4. This prices the three reduction rounds before any spot checks. -/
def binaryRow : Row := ⟨262144, 32768, 65536, 131071, 65536⟩

theorem binary_192 :
    binaryRow.lastJohnson = true ∧
    meets 128 (binaryRow.folding (2^192) 1 4 .multilinear) = true := by decide +kernel

/-- A 32-to-1 fold as five binary reductions, assuming distance at
least 15/16. Four independent MLE checks at each reduction. -/
def wideRow : Row := ⟨33554432, 1048576, 2097152, 25165823, 12582913⟩

theorem wide_192 :
    wideRow.lastJohnson = true ∧
    (wideRow.folding (2^192) 5 4 .multilinear).length = 15 ∧
    meets 128 (wideRow.folding (2^192) 5 4 .multilinear) = true := by decide +kernel

/-- Direct ternary fold, Theorem 6.8. For the row `(1, a, a²)`, a
proper plane contains at most two rows, a line at most one, and the
zero space none. The strict disagreement cutoff `r + 1/2` gives
`β = 2(r+1)`. Bound the falling factorial by `q^4`. -/
def Row.ternary (x : Row) (q m t : Nat) : List Frac :=
  if 2 * (x.r + 1) < t ∧ t ≤ q then
    [Frac.ofDiv ((q * x.L) ^ 4 * x.dim ^ m)
      ((t - 2 * (x.r + 1)) * t * (t - 1) * (t - 2) * q ^ m),
     Frac.ofDiv (t - 1) q]
  else [1]

theorem ternary_192 :
    meets 128 (beforeSwitch.ternary (2^192) 4 (2^64 + 1)) = true ∧
    meets 128 (beforeSwitch.ternary (2^192) 4 (2^64 + 2)) = false := by decide +kernel

/-- Theorem 5.3 uses the list for dimension 1025 when folding two
dimension-1024 words. This is a proximity bound before other IOR terms. -/
theorem affine_192 :
    Row.lastJohnson ⟨2048, 1025, 1024, 599, 355⟩ = true ∧
    affineDeep (2^192) 355 1024 599 4 ≤ Frac.twoNeg 128 ∧
    affineFold (2^192) ≤ Frac.twoNeg 128 := by decide +kernel

/-- Fewer samples in Table 1 require a separate estimate for `M`.
These are conditional calculations, including the threshold at which
charging every possible challenge loses the 128-bit comparison. -/
theorem sample_tradeoff :
    meets 128 (beforeSwitch.binary (2^192) (2^48) 2048 2) = true ∧
    meets 128 (beforeSwitch.binary (2^192) (2^192) 2048 2) = false ∧
    meets 128 (beforeSwitch.binary (2^192) (2^192) 2048 3) = false ∧
    meets 128 (beforeSwitch.binary (2^192) (2^192) 2048 4) = true := by decide +kernel

/-- For this code over a 128-bit field a fifth sample suffices for the
DEEP step alone. The complete reduction still only certifies 113 bits. -/
theorem binary_128 :
    Frac.twoNeg 128 < scalarDeep (2^128) (2^128) 6657 10592 2048 4 ∧
    scalarDeep (2^128) (2^128) 6657 10592 2048 5 ≤ Frac.twoNeg 128 ∧
    meets 113 (beforeSwitch.folding (2^128) 1 5 .univariate) = true ∧
    meets 114 (beforeSwitch.folding (2^128) 1 5 .univariate) = false := by decide +kernel

/-- The two comparisons pin the largest whole number of bits certified
by the supplied bounds. -/
def exactBits (bits : Nat) (terms : List Frac) : Bool :=
  meets bits terms && !meets (bits + 1) terms

/-- Keep the 192-bit examples' shapes, four samples and `M = q`.
The bounds lose more than the post-sample term alone predicts. -/
#tooth four_samples_128 :
    exactBits 68 (beforeSwitch.folding (2^128) 2 4 .univariate ++
      beforeSwitch.switching afterSwitch (2^128) 2 86) = true ∧
    exactBits 98 (binaryRow.folding (2^128) 1 4 .multilinear) = true ∧
    exactBits 88 (wideRow.folding (2^128) 5 4 .multilinear) = true := by decide +kernel

#assert_std_axioms meets_iff whir_192 whir_one_less_query binary_192 wide_192 affine_192
  ternary_192 sample_tradeoff binary_128 four_samples_128

end Dsig.Crypto.Beep.Params
