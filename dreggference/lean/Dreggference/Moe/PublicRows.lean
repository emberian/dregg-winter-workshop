-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Receipts in the clear are for public weights

A mixture-of-experts receipt carries the exact products `Y = X Wᵀ`, and its verifier knows `X`. `rows_determine_weights`: rows of `X`
that span determine `W`, whatever the proof hides. So hiding the block scales of a private `MXFP4` model (the leak that ePrint 2026/3228
exploits, where a service publishes them as metadata) would not make such a receipt private: the products give away the weights, scales
included (`tooth_scale_from_one_product`). A private model needs activations that stay committed, with every step on them proved: `Private`
does it for a small network, and `Dsig.Infer.SingleHop.hiddenScale_requant_sound` is a requantization under hidden scales.
-/

namespace Dreggference.Moe.PublicRows
set_option autoImplicit false

/-- `∑ i < n, f i`. -/
def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Int) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem mul_sum (n : Nat) (c : Int) (f : Nat → Int) : c * sum n f = sum n fun i => c * f i := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ n ih => simp only [sum, Int.mul_add, ih]

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; rfl

theorem sum_swap (m n : Nat) (f : Nat → Nat → Int) :
    sum m (fun i => sum n fun j => f i j) = sum n fun j => sum m fun i => f i j := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih => simp only [sum, ih, sum_add]

theorem sum_only (n j : Nat) (hj : j < n) (f : Nat → Int) : sum n (fun k => if k = j then f k else 0) = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases h : j = n
    · subst h
      rw [sum_congr (g := fun _ => 0) fun i hi => ite_eq_right (by omega), sum_zero, ite_eq_left rfl]
      omega
    · rw [ih (by omega), ite_eq_right (show ¬n = j by omega)]
      omega

/-- `A X = δ I` for some `δ ≠ 0`: the `m` rows of `X` span the `d` columns over the rationals. -/
def Spans (m d : Nat) (X : Nat → Nat → Int) : Prop :=
  ∃ (A : Nat → Nat → Int) (δ : Int), δ ≠ 0 ∧ ∀ j < d, ∀ k < d, (sum m fun i => A j i * X i k) = if k = j then δ else 0

theorem rows_determine_weights {m d : Nat} {X : Nat → Nat → Int} (spans : Spans m d X) (w w' : Nat → Int)
    (same : ∀ i < m, (sum d fun k => X i k * w k) = sum d fun k => X i k * w' k) : ∀ j < d, w j = w' j := by
  obtain ⟨A, δ, nz, inv⟩ := spans
  have solve : ∀ v : Nat → Int, ∀ j < d, (sum m fun i => A j i * sum d fun k => X i k * v k) = δ * v j := by
    intro v j hj
    calc (sum m fun i => A j i * sum d fun k => X i k * v k)
        = sum m fun i => sum d fun k => v k * (A j i * X i k) :=
          sum_congr fun i _ => by
            rw [mul_sum]
            exact sum_congr fun k _ => by rw [← Int.mul_assoc, Int.mul_comm]
      _ = sum d fun k => v k * sum m fun i => A j i * X i k := by
          rw [sum_swap]
          exact sum_congr fun k _ => (mul_sum ..).symm
      _ = sum d fun k => if k = j then δ * v k else 0 :=
          sum_congr fun k hk => by
            rw [inv j hj k hk]
            split
            · exact Int.mul_comm ..
            · exact Int.mul_zero _
      _ = δ * v j := sum_only d j hj _
  intro j hj
  have e := (solve w j hj).symm.trans ((sum_congr fun i hi => by rw [same i hi]).trans (solve w' j hj))
  exact Int.eq_of_mul_eq_mul_left nz e

/-- One known code and one product give a block's scale: `12 · 2^s` for `x = 1` is not the same for any two of the shifts. -/
#tooth tooth_scale_from_one_product : ∀ s < 29, ∀ t < 29, (1 : Int) * (12 * 2 ^ s) = 1 * (12 * 2 ^ t) → s = t := by decide

#assert_std_axioms rows_determine_weights tooth_scale_from_one_product

end Dreggference.Moe.PublicRows
