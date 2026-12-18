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

The port's key field is public too: rows carry the keys `s + i`, a field element through the bit
weights `β` (`bitDot`). `keyDotP z β s` is the key field's weight at the row point, one pass over
the bits with both carries, and `mle_keys` proves it is the extension (`Σ_i eq(z, i) = 1` makes
each bit's contribution a constant plus the higher bits' pass).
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

/-! ## The key weight -/

/-- `Σ_j β_j · bit_j(n)`: a word's bits read by the weights `β` (least significant first); with
`β_j` the basis element of bit `j` it is the word as a field element. -/
def bitDot [CommRingOps R] : List R → Nat → R
  | [], _ => zero
  | β₀ :: β, n => add (if n % 2 = 1 then β₀ else zero) (bitDot β (n / 2))

/-- `(K₀, K₁)` with `K_c = Σ_{i < 2^|z|} eq(z, i) · bitDot β (s + i + c)`: the weight of a port
whose rows carry the public keys `s + i`, one pass over the bits with both carries. -/
def keyDotP [CommRingOps R] : List R → List R → Nat → R × R
  | [], β, s => (bitDot β s, bitDot β (s + 1))
  | _ :: _, [], _ => (zero, zero)
  | z₀ :: z, β₀ :: β, s =>
    let g := keyDotP z β (s / 2)
    let pick (c : Nat) := if c = 0 then g.1 else g.2
    let bit (t : Nat) := add (if t % 2 = 1 then β₀ else zero) (pick (t / 2))
    let atC (c : Nat) := add (mul (sub one z₀) (bit (s % 2 + c))) (mul z₀ (bit (s % 2 + 1 + c)))
    (atC 0, atC 1)

def keyDot [CommRingOps R] (z β : List R) (s c : Nat) : R :=
  if c = 0 then (keyDotP z β s).1 else (keyDotP z β s).2

theorem mle_zero_fn : ∀ (z : List R), mle z (fun _ => (zero : R)) = zero
  | [] => rfl
  | _ :: z => by
    show add (mle z fun _ => zero) (mul _ (sub (mle z fun _ => zero) (mle z fun _ => zero))) = zero
    rw [mle_zero_fn z]; field_alg

theorem mle_const_fn (a : R) (z : List R) : mle z (fun _ => a) = a := by
  have := mle_mul_left_fn a z (fun _ => one)
  rw [show (fun _ : List Bool => mul a one) = fun _ => a by funext; field_alg, mle_one_fn] at this
  rw [this]; field_alg

/-- **The key weight is the extension**: `keyDot z β s c` is the extension at `z` of
`x ↦ bitDot β (s + x + c)`, for carry `c ≤ 1`. -/
theorem mle_keyDot : ∀ (z β : List R) (s c : Nat), c ≤ 1 →
    mle z (fun x => bitDot β (s + bitsNat x + c)) = keyDot z β s c
  | [], β, s, c, hc => by
    show bitDot β (s + bitsNat [] + c) = keyDot [] β s c
    simp only [bitsNat, Nat.add_zero, keyDot, keyDotP]
    by_cases h : c = 0
    · subst h; simp
    · have : c = 1 := by omega
      subst this; simp
  | _ :: z, [], s, c, hc => by
    simp only [keyDot, keyDotP, bitDot]
    rw [mle_zero_fn]
    split <;> rfl
  | z₀ :: z, β₀ :: β, s, c, hc => by
    show add (mle z (fun x => bitDot (β₀ :: β) (s + bitsNat (false :: x) + c)))
      (mul z₀ (sub (mle z (fun x => bitDot (β₀ :: β) (s + bitsNat (true :: x) + c)))
        (mle z (fun x => bitDot (β₀ :: β) (s + bitsNat (false :: x) + c))))) = keyDot (z₀ :: z) (β₀ :: β) s c
    have hside : ∀ b : Nat, b ≤ 1 → (fun x => bitDot (β₀ :: β) (s + (b + 2 * bitsNat x) + c)) =
        fun x => add (if (s % 2 + b + c) % 2 = 1 then β₀ else zero)
          (bitDot β (s / 2 + bitsNat x + (s % 2 + b + c) / 2)) := by
      intro b hb
      funext x
      rw [bitDot, show (s + (b + 2 * bitsNat x) + c) % 2 = (s % 2 + b + c) % 2 by omega,
        show (s + (b + 2 * bitsNat x) + c) / 2 = s / 2 + bitsNat x + (s % 2 + b + c) / 2 by omega]
    have e0 : (fun x => bitDot (β₀ :: β) (s + bitsNat (false :: x) + c)) =
        fun x => bitDot (β₀ :: β) (s + (0 + 2 * bitsNat x) + c) := by funext x; simp [bitsNat]
    have e1 : (fun x => bitDot (β₀ :: β) (s + bitsNat (true :: x) + c)) =
        fun x => bitDot (β₀ :: β) (s + (1 + 2 * bitsNat x) + c) := by funext x; simp [bitsNat]
    have h0 := hside 0 (by omega)
    have h1 := hside 1 (by omega)
    rw [e0, e1]
    rw [h0, h1, mle_add_fn, mle_add_fn, mle_const_fn, mle_const_fn,
      mle_keyDot z β (s / 2) _ (by omega), mle_keyDot z β (s / 2) _ (by omega)]
    unfold keyDot
    rw [keyDotP]
    by_cases h : c = 0
    · subst h
      simp only [Nat.add_zero, ↓reduceIte]
      field_alg
    · have : c = 1 := by omega
      subst this
      simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      field_alg

/-- **The key weight of a batch port**: rows `i` carrying the public keys `s + i` (as field
elements through the bit weights `β`) weigh `(keyDotP z β s).1` at the row point `z`. A key
`base + 8 i` is `base % 8 + 8 (base / 8 + i)`: the weights `β` from bit `3` on, plus the constant
`bitDot β (base % 8)` (mass one). -/
theorem mle_keys (z β : List R) (s : Nat) :
    mle z (fun x => bitDot β (s + bitsNat x)) = (keyDotP z β s).1 := by
  have := mle_keyDot z β s 0 (by omega)
  simpa [keyDot] using this

end Lawful

end Dsig.Piop.BatchWeights
