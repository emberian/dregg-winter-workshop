-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.Tiling

/-!
# `Dsig.Piop.BatchWeights` — the verifier's weight of a batch port's run at an offset

A batch of the memory table (`MemBatch`) is a channel port whose rows `i < 2^k` read the words
`A (s + i)` of a committed run `A` at a public offset `s`, which need not be aligned. The port's
leaf sum-check ends at a row point `z` with the claim `Σ_i eq(z, i) · A(s + i)`; a sum-check over
the run's `2^m` positions reduces it to one point `w` of the run, where the verifier needs the
weight `W(w) = Σ_{i < 2^k} eq(z, i) · eq(w, s + i)`.

`shiftEqP z w s` computes it with one pass over the bits, least significant first, carrying the
two values for carry `0` and `1` (the addition `s + i` has one carry per bit): `O(|z| + |w|)`
products. `mle_shiftEq` proves it is the extension, at `z`, of `x ↦ eq(w, s + x + c)`, so the
verifier's number is the claim's weight for every `s` and every point. Positions past `2^|w|`
weigh zero (`eqAt`), so rows running past the run's end read nothing.
-/

namespace Dsig.Piop.BatchWeights

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-- `eq(z, b)` for the bit `b % 2`. -/
def eqBit [CommRingOps R] (z : R) (b : Nat) : R := if b % 2 = 1 then z else sub one z

/-- `(W₀, W₁)` with `W_c = Σ_{i < 2^|z|} eq(z, i) · eq(w, s + i + c)`: one pass over the bits of
`z`, carrying both carries. -/
def shiftEqP [CommRingOps R] : List R → List R → Nat → R × R
  | [], w, s => (eqAt w s, eqAt w (s + 1))
  | z₀ :: z, w, s =>
    let g := shiftEqP z w.tail (s / 2)
    let w₀ := w.headD zero
    let pick (c : Nat) := if c = 0 then g.1 else g.2
    let atC (c : Nat) :=
      add (mul (sub one z₀) (mul (eqBit w₀ (s % 2 + c)) (pick ((s % 2 + c) / 2))))
        (mul z₀ (mul (eqBit w₀ (s % 2 + 1 + c)) (pick ((s % 2 + 1 + c) / 2))))
    (atC 0, atC 1)

/-- The value for carry `c`. -/
def shiftEq [CommRingOps R] (z w : List R) (s c : Nat) : R :=
  if c = 0 then (shiftEqP z w s).1 else (shiftEqP z w s).2

section Lawful

variable [LawfulIntegralDomain R]

/-- `eqAt` peels its lowest bit, also on the empty point (where only `0` weighs one). -/
theorem eqAt_peel (w : List R) (k : Nat) :
    eqAt w k = mul (eqBit (w.headD zero) k) (eqAt w.tail (k / 2)) := by
  cases w with
  | cons w₀ w => rfl
  | nil =>
    simp only [eqAt, eqBit, List.headD_nil, List.tail_nil]
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte]
      rw [ite_eq_right (by omega)]
      field_alg
    · by_cases h2 : k % 2 = 1
      · rw [ite_eq_right hk, ite_eq_left h2]; field_alg
      · have : k / 2 ≠ 0 := by omega
        rw [ite_eq_right hk, ite_eq_right this]; field_alg

theorem eqBit_mod (z : R) (a b : Nat) (h : a % 2 = b % 2) : eqBit z a = eqBit z b := by
  simp only [eqBit, h]

/-- **The weight is the extension**: `shiftEq z w s c` is the extension at `z` of
`x ↦ eq(w, s + x + c)`, for carry `c ≤ 1`. -/
theorem mle_shiftEq : ∀ (z w : List R) (s c : Nat), c ≤ 1 →
    mle z (fun x => eqAt w (s + bitsNat x + c)) = shiftEq z w s c
  | [], w, s, c, hc => by
    show eqAt w (s + bitsNat [] + c) = shiftEq [] w s c
    simp only [bitsNat, Nat.add_zero, shiftEq, shiftEqP]
    by_cases h : c = 0
    · subst h; simp
    · have : c = 1 := by omega
      subst this; simp
  | z₀ :: z, w, s, c, hc => by
    show add (mle z (fun x => eqAt w (s + bitsNat (false :: x) + c)))
      (mul z₀ (sub (mle z (fun x => eqAt w (s + bitsNat (true :: x) + c)))
        (mle z (fun x => eqAt w (s + bitsNat (false :: x) + c))))) = shiftEq (z₀ :: z) w s c
    have hside : ∀ b : Nat, b ≤ 1 → (fun x => eqAt w (s + (b + 2 * bitsNat x) + c)) =
        fun x => mul (eqBit (w.headD zero) (s % 2 + b + c))
          (eqAt w.tail (s / 2 + bitsNat x + (s % 2 + b + c) / 2)) := by
      intro b hb
      funext x
      rw [eqAt_peel, eqBit_mod _ _ (s % 2 + b + c) (by omega),
        show (s + (b + 2 * bitsNat x) + c) / 2 = s / 2 + bitsNat x + (s % 2 + b + c) / 2 by omega]
    have h0 := hside 0 (by omega)
    have h1 := hside 1 (by omega)
    have e0 : (fun x => eqAt w (s + bitsNat (false :: x) + c)) =
        fun x => eqAt w (s + (0 + 2 * bitsNat x) + c) := by funext x; simp [bitsNat]
    have e1 : (fun x => eqAt w (s + bitsNat (true :: x) + c)) =
        fun x => eqAt w (s + (1 + 2 * bitsNat x) + c) := by funext x; simp [bitsNat]
    rw [e0, e1, h0, h1, mle_mul_left_fn, mle_mul_left_fn,
      mle_shiftEq z w.tail (s / 2) _ (by omega), mle_shiftEq z w.tail (s / 2) _ (by omega)]
    have hp : ∀ c', c' ≤ 1 → shiftEq z w.tail (s / 2) c' =
        (if c' = 0 then (shiftEqP z w.tail (s / 2)).1 else (shiftEqP z w.tail (s / 2)).2) := fun _ _ => rfl
    rw [hp _ (by omega), hp _ (by omega)]
    unfold shiftEq
    rw [shiftEqP]
    by_cases h : c = 0
    · subst h
      simp only [Nat.add_zero, ↓reduceIte]
      field_alg
    · have : c = 1 := by omega
      subst this
      simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      field_alg

/-- **The batch port's run weight**: `Σ_{i < 2^|z|} eq(z, i) · eq(w, s + i)`, the extension at `z`
of the row-to-position map `i ↦ s + i` read at the run point `w`. -/
theorem mle_shift (z w : List R) (s : Nat) :
    mle z (fun x => eqAt w (s + bitsNat x)) = (shiftEqP z w s).1 := by
  have := mle_shiftEq z w s 0 (by omega)
  simpa [shiftEq] using this

end Lawful

end Dsig.Piop.BatchWeights
