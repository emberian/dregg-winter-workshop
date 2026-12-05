/-
# `Dsig.Piop.TwistDigits` — the one-hot check of a digit column at a random point

A digit column is `A : Nat → Nat → R`, entry `A k j` for digit value `k < 2^c` and cycle
`j < 2^tau`, with entries in `{0, 1}`.

1. `bit_pair_unitVector`: for a bit `b`, the pair `(1 - b, b)` is a unit vector, so a one-bit
   digit needs no check.
2. `sDefect` and `oDefect` are the defect tables of the sum-is-one identity (S) and of the
   Boolean-point form of the orthogonality identity (O); `digit_defect_of_not_unit` shows that a
   cycle whose digit vector is not a unit vector makes one of them non-zero.
3. `twist_digit_zero_check`: in that case `g₁ · S~(r') + g₂ · O~(rho, sigma, r')` vanishes for
   at most `(2c + tau + 2) · |S|^(2c + tau + 1)` of the challenges `(rho, sigma, r', g₁, g₂)`.
-/
import Dsig.Piop.TwistZeroCheck

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. One-bit digits -/

/-- **A one-bit digit is always one-hot.**  For `b ∈ {0, 1}` the vector `(1 - b, b)` is a unit
vector of length 2, over any ring with `1 ≠ 0`. -/
theorem bit_pair_unitVector {R : Type} [LawfulCommRing R] (b : R) (hb : b = zero ∨ b = one) :
    IsUnitVector (fun k => if k = 0 then sub one b else b) 2 := by
  rcases hb with rfl | rfl
  · refine ⟨0, by decide, fun k hk => ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · show sub one zero = one
      exact LawfulCommRing.sub_zero one
    · rfl
  · refine ⟨1, by decide, fun k hk => ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · show sub one one = zero
      exact LawfulCommRing.sub_self one
    · rfl

/-! ## 2. Defect tables -/

section Defects

variable {R : Type} [LawfulCommRing R]

/-- Defect of (S) at cycle `j`: `Σ_k A k j - 1`. -/
def sDefect (A : Nat → Nat → R) (c : Nat) (j : Nat) : R :=
  sub (sumTo (fun k => A k j) (2 ^ c)) one

/-- Defect of the Boolean-point form of (O) at `(x, y, j)`, as a table on `c + (c + tau)`
variables with `x` in the low `c` bits, then `y`, then `j`:
`A x j · A y j - [x = y] · A x j`. -/
def oDefect (A : Nat → Nat → R) (c : Nat) (idx : Nat) : R :=
  let x := idx % 2 ^ c
  let y := (idx / 2 ^ c) % 2 ^ c
  let j := idx / 2 ^ c / 2 ^ c
  sub (mul (A x j) (A y j)) (if x = y then A x j else zero)

/-- A table on `tau` variables as a table on `m + tau` variables that ignores the low `m`. -/
def padLow (v : Nat → R) (m : Nat) : Nat → R := fun idx => v (idx / 2 ^ m)

theorem foldLow_padLow (v : Nat → R) (m : Nat) (r : R) :
    foldLow (padLow v (m + 1)) r = padLow v m := by
  funext j
  have h0 : (2 * j) / 2 ^ (m + 1) = j / 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    exact Nat.mul_div_mul_left j (2 ^ m) (by decide)
  have h1 : (2 * j + 1) / 2 ^ (m + 1) = j / 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  show add (v ((2 * j) / 2 ^ (m + 1)))
      (mul r (sub (v ((2 * j + 1) / 2 ^ (m + 1))) (v ((2 * j) / 2 ^ (m + 1))))) = v (j / 2 ^ m)
  rw [h0, h1, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]

/-- The extension of a padded table ignores the coordinates of the padding. -/
theorem mle_padLow (v : Nat → R) : ∀ (lo hi : List R),
    mle (padLow v lo.length) (lo ++ hi) = mle v hi
  | [], hi => by
    show mle (fun idx => v (idx / 2 ^ 0)) hi = mle v hi
    simp only [Nat.pow_zero, Nat.div_one]
  | r :: lo, hi => by
    show mle (foldLow (padLow v (lo.length + 1)) r) (lo ++ hi) = mle v hi
    rw [foldLow_padLow, mle_padLow v lo hi]

theorem lt_mul_of_lt {a P q Q : Nat} (ha : a < P) (hq : q < Q) : a + P * q < P * Q := by
  have h := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at h
  omega

end Defects

section DigitCheck

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
/-- **A digit vector that is not a unit vector has a non-zero defect.** -/
theorem digit_defect_of_not_unit (A : Nat → Nat → R) (c tau : Nat)
    (h01 : ∀ k j, k < 2 ^ c → j < 2 ^ tau → A k j = zero ∨ A k j = one)
    (hbad : ∃ j, j < 2 ^ tau ∧ ¬ IsUnitVector (fun k => A k j) (2 ^ c)) :
    (∃ j, j < 2 ^ tau ∧ sDefect A c j ≠ zero)
      ∨ ∃ idx, idx < 2 ^ (c + (c + tau)) ∧ oDefect A c idx ≠ zero := by
  obtain ⟨j, hj, hnot⟩ := hbad
  apply Classical.byContradiction
  intro hno
  apply hnot
  have hne : (one : R) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm
  rw [unitVector_iff_orth_sum hne _ _ (fun k hk => h01 k j hk hj)]
  constructor
  · intro x y hx hy hxy
    apply Classical.byContradiction
    intro hm
    apply hno
    right
    refine ⟨x + 2 ^ c * (y + 2 ^ c * j), ?_, ?_⟩
    · rw [Nat.pow_add, Nat.pow_add]
      exact lt_mul_of_lt hx (lt_mul_of_lt hy hj)
    · have hpos : 0 < 2 ^ c := Nat.pow_pos (by decide)
      have e1 : (x + 2 ^ c * (y + 2 ^ c * j)) % 2 ^ c = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have e2 : (x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c = y + 2 ^ c * j := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
      have e3 : (y + 2 ^ c * j) % 2 ^ c = y := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      have e4 : (y + 2 ^ c * j) / 2 ^ c = j := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
      show sub (mul (A ((x + 2 ^ c * (y + 2 ^ c * j)) % 2 ^ c)
            ((x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c / 2 ^ c))
          (A ((x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c % 2 ^ c)
            ((x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c / 2 ^ c)))
          (if (x + 2 ^ c * (y + 2 ^ c * j)) % 2 ^ c
              = (x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c % 2 ^ c
            then A ((x + 2 ^ c * (y + 2 ^ c * j)) % 2 ^ c)
              ((x + 2 ^ c * (y + 2 ^ c * j)) / 2 ^ c / 2 ^ c)
            else zero) ≠ zero
      rw [e1, e2, e3, e4, ite_eq_right hxy, LawfulCommRing.sub_zero]
      exact hm
  · apply Classical.byContradiction
    intro hs
    apply hno
    left
    exact ⟨j, hj, fun hz => hs (LawfulCommRing.eq_of_sub_eq_zero hz)⟩

/-- **The one-hot check at a random point.**  If the digit vector of some cycle is not a unit
vector, then over the challenges `(rho, sigma, r', g₁, g₂)` (the point `pt = rho ++ sigma ++ r'`
of `c + (c + tau)` coordinates, then two scalars) the batched defect
`g₁ · S~(r') + g₂ · O~(pt)` vanishes on at most a `(2c + tau + 2) / |S|` fraction. -/
theorem twist_digit_zero_check (S : List R) (hS : S.Nodup) (A : Nat → Nat → R) (c tau : Nat)
    (h01 : ∀ k j, k < 2 ^ c → j < 2 ^ tau → A k j = zero ∨ A k j = one)
    (hbad : ∃ j, j < 2 ^ tau ∧ ¬ IsUnitVector (fun k => A k j) (2 ^ c)) :
    ((tuples S (c + (c + tau) + 2)).filter (fun rs => decide
        (linComb zero
          [mle (sDefect A c) ((rs.take (c + (c + tau))).drop (c + c)),
            mle (oDefect A c) (rs.take (c + (c + tau)))]
          (rs.drop (c + (c + tau))) = zero))).length * S.length
      ≤ (c + (c + tau) + 2) * S.length ^ (c + (c + tau) + 2) := by
  have hne : ∃ v, v ∈ [(fun _ => (zero : R)), padLow (sDefect A c) (c + c), oDefect A c] ∧
      ∃ x, x < 2 ^ (c + (c + tau)) ∧ v x ≠ zero := by
    rcases digit_defect_of_not_unit A c tau h01 hbad with ⟨j, hj, hjne⟩ | ⟨idx, hidx, hne⟩
    · refine ⟨padLow (sDefect A c) (c + c), by simp, 2 ^ (c + c) * j, ?_, ?_⟩
      · rw [← Nat.add_assoc, Nat.pow_add 2 (c + c) tau]
        exact (Nat.mul_lt_mul_left (Nat.pow_pos (n := c + c) (show 0 < 2 by decide))).mpr hj
      · show sDefect A c (2 ^ (c + c) * j / 2 ^ (c + c)) ≠ zero
        rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
        exact hjne
    · exact ⟨oDefect A c, by simp, idx, hidx, hne⟩
  have h := batched_zero_count S hS (fun _ => (zero : R))
    [padLow (sDefect A c) (c + c), oDefect A c] (c + (c + tau)) hne
  have hcongr : (tuples S (c + (c + tau) + 2)).filter (fun rs => decide
        (linComb (mle (fun _ => (zero : R)) (rs.take (c + (c + tau))))
          ([padLow (sDefect A c) (c + c), oDefect A c].map
            (fun v => mle v (rs.take (c + (c + tau)))))
          (rs.drop (c + (c + tau))) = zero))
      = (tuples S (c + (c + tau) + 2)).filter (fun rs => decide
        (linComb zero
          [mle (sDefect A c) ((rs.take (c + (c + tau))).drop (c + c)),
            mle (oDefect A c) (rs.take (c + (c + tau)))]
          (rs.drop (c + (c + tau))) = zero)) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S _ rs hrs
    have hzero : ∀ pt : List R, mle (fun _ => (zero : R)) pt = zero := by
      intro pt
      induction pt with
      | nil => rfl
      | cons r pt ih =>
        have : foldLow (fun _ => (zero : R)) r = fun _ => zero := by
          funext j
          show add zero (mul r (sub zero zero)) = zero
          rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
        show mle (foldLow (fun _ => (zero : R)) r) pt = zero
        rw [this, ih]
    have hpad : mle (padLow (sDefect A c) (c + c)) (rs.take (c + (c + tau)))
        = mle (sDefect A c) ((rs.take (c + (c + tau))).drop (c + c)) := by
      have hlen : ((rs.take (c + (c + tau))).take (c + c)).length = c + c := by
        simp only [List.length_take]; omega
      have := mle_padLow (sDefect A c) ((rs.take (c + (c + tau))).take (c + c))
        ((rs.take (c + (c + tau))).drop (c + c))
      rw [hlen, List.take_append_drop] at this
      exact this
    simp only [List.map_cons, List.map_nil, hzero, hpad]
  rw [show [padLow (sDefect A c) (c + c), oDefect A c].length = 2 from rfl] at h
  rw [hcongr] at h
  exact h

end DigitCheck

end Dsig.Piop.Twist
