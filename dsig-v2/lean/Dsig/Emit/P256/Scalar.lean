import Dsig.Emit.P256.ModMul

/-! # Scalars fed bit by bit from the top

The ladder of `ecdsaDescriptor` handles scalar bit `K - 1 - s` at step `s`, and accumulates the
scalar into limbs of `U` bits. `topVal K β t = Σ_{s < t} β s · 2^(K-1-s)` is what the first `t`
steps have accumulated. `digit_step` says that adding the next bit changes exactly one limb, by
the power the circuit's weight column holds; `testBit_topVal` reads the bits back.
-/

namespace Dsig.Emit.P256

set_option autoImplicit false

/-- `Σ_{s < t} β s · 2^(K-1-s)`. -/
def topVal (K : Nat) (β : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => topVal K β t + β t * 2 ^ (K - 1 - t)

/-- Limb `j` of `x` in base `2^U`. -/
def digit (U j x : Nat) : Nat := x / 2 ^ (U * j) % 2 ^ U

theorem topVal_dvd (K : Nat) (β : Nat → Nat) : ∀ t, t ≤ K → 2 ^ (K - t) ∣ topVal K β t
  | 0, _ => Nat.dvd_zero _
  | t + 1, h => by
    simp only [topVal]
    refine Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (topVal_dvd K β t (by omega))) ?_
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)

theorem topVal_tail (K : Nat) (β : Nat → Nat) (hβ : ∀ s < K, β s ≤ 1) (t : Nat) :
    ∀ d, t + d ≤ K → topVal K β (t + d) + 2 ^ (K - t - d) ≤ topVal K β t + 2 ^ (K - t)
  | 0, _ => by simp
  | d + 1, h => by
    have ih := topVal_tail K β hβ t d (by omega)
    have e : t + (d + 1) = (t + d) + 1 := by omega
    rw [e]
    simp only [topVal]
    have hb := hβ (t + d) (by omega)
    have hp : 2 ^ (K - t - d) = 2 * 2 ^ (K - t - (d + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hp2 : K - 1 - (t + d) = K - t - (d + 1) := by omega
    rw [hp2]
    have : β (t + d) * 2 ^ (K - t - (d + 1)) ≤ 2 ^ (K - t - (d + 1)) := by
      have := Nat.mul_le_mul_right (2 ^ (K - t - (d + 1))) hb
      omega
    omega

theorem topVal_mono (K : Nat) (β : Nat → Nat) : ∀ t d, topVal K β t ≤ topVal K β (t + d)
  | _, 0 => Nat.le_refl _
  | t, d + 1 => by
    have := topVal_mono K β t d
    show topVal K β t ≤ topVal K β (t + d) + _
    omega

theorem topVal_lt (K : Nat) (β : Nat → Nat) (hβ : ∀ s < K, β s ≤ 1) : topVal K β K < 2 ^ K := by
  have := topVal_tail K β hβ 0 K (by omega)
  simp only [Nat.zero_add, topVal, Nat.sub_self, Nat.pow_zero, Nat.sub_zero] at this
  omega

/-- `x = 2^(b+1) M + β 2^b + R` with `R < 2^b` has bit `b` equal to `β`. -/
theorem testBit_split {x M β R b : Nat} (hβ : β ≤ 1) (hR : R < 2 ^ b) (hx : x = 2 ^ (b + 1) * M + β * 2 ^ b + R) :
    x.testBit b = decide (β = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have e : x = R + 2 ^ b * (2 * M + β) := by
    subst hx; rw [Nat.pow_succ]; grind
  rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hR, Nat.zero_add]
  have : (2 * M + β) % 2 = β := by omega
  rw [this]

theorem testBit_topVal (K : Nat) (β : Nat → Nat) (hβ : ∀ s < K, β s ≤ 1) (s : Nat) (hs : s < K) :
    (topVal K β K).testBit (K - 1 - s) = decide (β s = 1) := by
  obtain ⟨M, hM⟩ := topVal_dvd K β s (by omega)
  have ht := topVal_tail K β hβ (s + 1) (K - (s + 1)) (by omega)
  have hm := topVal_mono K β (s + 1) (K - (s + 1))
  have e : s + 1 + (K - (s + 1)) = K := by omega
  rw [e] at ht hm
  have e2 : K - (s + 1) - (K - (s + 1)) = 0 := by omega
  rw [e2, Nat.pow_zero] at ht
  have e3 : K - s = (K - 1 - s) + 1 := by omega
  rw [e3] at hM
  refine testBit_split (M := M) (R := topVal K β K - topVal K β (s + 1)) (hβ s hs) ?_ ?_
  · have e4 : K - (s + 1) = K - 1 - s := by omega
    rw [e4] at ht
    omega
  · have : topVal K β (s + 1) = topVal K β s + β s * 2 ^ (K - 1 - s) := rfl
    omega

/-- Adding bit `b` (`β ≤ 1`) to a multiple of `2^(b+1)` changes limb `b / U` by `β · 2^(b % U)`. -/
theorem digit_step {U b β x : Nat} (hU : 0 < U) (hβ : β ≤ 1) (hx : 2 ^ (b + 1) ∣ x) (j : Nat) :
    digit U j (x + β * 2 ^ b) = digit U j x + (if b / U = j then β * 2 ^ (b % U) else 0) := by
  obtain ⟨M, rfl⟩ := hx
  unfold digit
  have hD : 0 < 2 ^ (U * j) := Nat.two_pow_pos _
  rcases Nat.lt_trichotomy j (b / U) with hj | hj | hj
  · -- `U (j + 1) ≤ b`: both limbs are `0`.
    have hle : U * j + U ≤ b := by
      have := Nat.div_add_mod b U
      have : U * (j + 1) ≤ U * (b / U) := Nat.mul_le_mul_left U hj
      rw [Nat.mul_succ] at this; omega
    simp only [show ¬ (b / U = j) by omega, ↓reduceIte]
    have h1 : ∀ y, 2 ^ (U * j + U) ∣ y → y / 2 ^ (U * j) % 2 ^ U = 0 := by
      intro y ⟨z, hz⟩
      rw [hz, Nat.pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ hD, Nat.mul_mod_right]
    rw [h1 _ (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)),
      h1 _ (Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)))]
  · -- the limb of bit `b`
    subst hj
    simp only [↓reduceIte]
    have hk := Nat.mod_lt b hU
    have hb : b = U * (b / U) + b % U := (Nat.div_add_mod b U).symm
    generalize b / U = q at hb hD ⊢
    generalize b % U = k at hb hk ⊢
    subst hb
    have e1 : 2 ^ (U * q + k + 1) * M = 2 ^ (U * q) * (2 ^ (k + 1) * M) := by
      rw [Nat.add_assoc, Nat.pow_add, Nat.mul_assoc]
    have e2 : 2 ^ (U * q + k + 1) * M + β * 2 ^ (U * q + k) =
        2 ^ (U * q) * (2 ^ k * (2 * M + β)) := by
      rw [e1, Nat.pow_add (2) (U * q) k, Nat.pow_succ]
      grind
    rw [e2, e1, Nat.mul_div_cancel_left _ hD, Nat.mul_div_cancel_left _ hD]
    have hU' : 2 ^ U = 2 ^ k * (2 * 2 ^ (U - k - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hE : 0 < 2 ^ (U - k - 1) := Nat.two_pow_pos _
    have hm : ∀ γ, γ ≤ 1 → (2 * M + γ) % (2 * 2 ^ (U - k - 1)) = 2 * (M % 2 ^ (U - k - 1)) + γ := by
      intro γ hγ
      have hd := Nat.mod_add_div M (2 ^ (U - k - 1))
      have hl := Nat.mod_lt M hE
      have e : 2 * M + γ = (2 * (M % 2 ^ (U - k - 1)) + γ) + (2 * 2 ^ (U - k - 1)) * (M / 2 ^ (U - k - 1)) := by
        rw [Nat.mul_assoc]; omega
      rw [e, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : 2 ^ (k + 1) * M = 2 ^ k * (2 * M + 0) := by rw [Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]
    rw [h0, hU', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hm β hβ, hm 0 (Nat.zero_le _)]
    simp only [Nat.mul_add, Nat.add_zero, Nat.mul_comm β]
  · -- `U j > b`: the bit stays below limb `j`.
    have hle : b + 1 ≤ U * j := by
      have := Nat.div_add_mod b U
      have := Nat.mod_lt b hU
      have : U * (b / U + 1) ≤ U * j := Nat.mul_le_mul_left U hj
      rw [Nat.mul_succ] at this; omega
    simp only [show ¬ (b / U = j) by omega, ↓reduceIte, Nat.add_zero]
    congr 1
    have hdx : 2 ^ (b + 1) ∣ (2 ^ (b + 1) * M) % 2 ^ (U * j) :=
      (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hle)).mpr (Nat.dvd_mul_right _ _)
    generalize 2 ^ (b + 1) * M = x at hdx ⊢
    obtain ⟨T, hT⟩ := hdx
    have hlt := Nat.mod_lt x hD
    have hDe : 2 ^ (U * j) = 2 ^ (b + 1) * 2 ^ (U * j - (b + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hT' : T < 2 ^ (U * j - (b + 1)) := by
      rw [hT, hDe] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    have hsmall : x % 2 ^ (U * j) + β * 2 ^ b < 2 ^ (U * j) := by
      have h1 : 2 ^ (b + 1) * T + 2 ^ (b + 1) ≤ 2 ^ (U * j) := by
        rw [hDe, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hT'
      have h2 : β * 2 ^ b < 2 ^ (b + 1) := by
        rw [Nat.pow_succ]
        have := Nat.mul_le_mul_right (2 ^ b) hβ
        have := Nat.two_pow_pos b
        omega
      omega
    have e : x + β * 2 ^ b = (x % 2 ^ (U * j) + β * 2 ^ b) + 2 ^ (U * j) * (x / 2 ^ (U * j)) := by
      have := Nat.mod_add_div x (2 ^ (U * j)); omega
    rw [e, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hsmall, Nat.zero_add]

/-- The low `L` base-`2^U` digits of `x` are its limbs `digit U j x`. -/
theorem digits_eq_digit (U : Nat) : ∀ (L x : Nat), digits (2 ^ U) L x = (List.range L).map fun j => digit U j x
  | 0, _ => rfl
  | L + 1, x => by
    rw [digits, digits_eq_digit U L (x / 2 ^ U), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [digit]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, digit, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3
      rw [Nat.mul_succ, Nat.add_comm]

end Dsig.Emit.P256
