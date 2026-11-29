import Hfhss.ScalarOneHot

/-!
# Binding a DPF spline key to its authenticated mask position (`MaskBinding.lean`)

Models the mask-binding check of `crates/dark-nonlin/src/spline3pc.rs` (`mask_binding_target`,
`scalar_mask_binding_z`) and `crates/dark-nonlin/src/vec_spline3pc.rs` (`vspline_binding_targets`,
`mask_binding_share`). The one-hot check (`ScalarOneHot.lean`, `VectorSplineAndOneHot.lean`) shows that the
reconstructed key output `u = DPF_a + DPF_b` is a unit vector `e_α`; it says nothing about `α`. A key dealer that
puts the point at `α ≠ -r_top (mod K)` passes it and shifts the lookup.

The check: `K = 2^(n+1)`, `ω` with `ω^K = 1` and `ω^(K/2) ≠ 1`. The trusted preprocessor deals shares of
`W = (ω^(K-1))^r_top = ω^{-r_top}` (`bindTarget`); the pair computes `A = ∑_i ω^i u_i` on its output shares and
checks `A - β W = 0` (`bindResidual`; `β = 1` for scalar gates, `β = r_low^m` for payload component `m`).

1. `pow_inj_of_primitive`: `i ↦ ω^i` is injective on `[0, K)`; `pow_eq_one_iff`: `ω^m = 1 ↔ K ∣ m`.
2. `mask_binding_sound`: for a unit vector `u = e_α`, the residual is zero iff `(α + r_top) % K = 0`;
   `mask_binding_sound_alpha`: for `α, r_top < K`, iff `α = (K - r_top) % K` (the code's `alpha`).
3. `vector_mask_binding_sound`: for component 0 equal to `e_α` and component `m` equal to `β e_α`, both residuals
   are zero iff `α` is the honest index and `β = w` (the dealt `r_low^m`).
4. `mask_binding_batch_sound`: a non-zero gate term survives the random `σ` weighting for at most one `σ`.
5. Over `Fp61`: `omega4096 = 3^((p61 - 1) / 4096)` (`OMEGA_4096` in `field61.rs`), checked by square-and-multiply
   (`powModFuel`) in the kernel; `omegaK k = omega4096^(2^(12-k))` (`fp61_root_of_unity`) is primitive of order
   `2^k` for `1 ≤ k ≤ 12` (`omegaK_primitive`), and `mask_binding_sound_fp61` instantiates item 2.
6. `tooth_shifted_alpha_passes_one_hot_fails_binding`: at `K = 4`, `r_top = 3`, the shifted key `e_2` has one-hot
   residual zero at every challenge pair but binding residual non-zero; the honest `e_1` gives zero.
   `tooth_vector_payload_wrong_power`: the right index with payload `5` where `6` was dealt is rejected.
-/

namespace Hfhss

namespace FinFieldSpec

section MaskBinding
variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

theorem pow_add_eq (x : E) (a : Nat) : ∀ b : Nat, pow F x (a + b) = F.mul (pow F x a) (pow F x b)
  | 0 => by simp only [Nat.add_zero, pow]; rw [F.mul_one]
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [pow]
    rw [pow_add_eq x a b, ← F.mul_assoc, F.mul_comm x (pow F x a), F.mul_assoc]

theorem one_pow : ∀ n : Nat, pow F F.one n = F.one
  | 0 => rfl
  | n + 1 => by simp only [pow]; rw [one_pow n, F.mul_one]

theorem pow_mul_eq (x : E) (a : Nat) : ∀ b : Nat, pow F x (a * b) = pow F (pow F x a) b
  | 0 => by simp only [Nat.mul_zero, pow]
  | b + 1 => by
    rw [Nat.mul_succ, pow_add_eq, pow_mul_eq x a b]
    simp only [pow]
    rw [F.mul_comm]

theorem pow_ne_zero {x : E} (hx : x ≠ F.zero) : ∀ n : Nat, pow F x n ≠ F.zero
  | 0 => F.one_ne_zero
  | n + 1 => mul_ne_zero F hx (pow_ne_zero hx n)

theorem ne_zero_of_pow_succ_eq_one {x : E} {m : Nat} (h : pow F x (m + 1) = F.one) : x ≠ F.zero := by
  intro h0
  rw [h0] at h
  simp only [pow] at h
  rw [zero_mul F] at h
  exact F.one_ne_zero h.symm

/-- Every positive `d` is `2^v (2t + 1)`. -/
theorem two_adic_split (d : Nat) (hd : 0 < d) : ∃ v t, d = 2 ^ v * (2 * t + 1) := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · obtain ⟨v, t, ht⟩ := two_adic_split (d / 2) (by omega)
    exact ⟨v + 1, t, by rw [Nat.pow_succ, Nat.mul_right_comm, ← ht]; omega⟩
  · exact ⟨0, d / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
termination_by d
decreasing_by omega

/-- If `ω^(2^(n+1)) = 1` and `ω^d = 1` for some `0 < d < 2^(n+1)`, then `ω^(2^n) = 1`. -/
theorem pow_half_eq_one_of (ω : E) (n : Nat) (hK : pow F ω (2 ^ (n + 1)) = F.one) {d : Nat}
    (hd0 : 0 < d) (hdK : d < 2 ^ (n + 1)) (hd : pow F ω d = F.one) : pow F ω (2 ^ n) = F.one := by
  obtain ⟨v, t, rfl⟩ := two_adic_split d hd0
  have hv : v ≤ n := by
    apply Nat.le_of_not_lt
    intro hv
    have h1 : 2 ^ (n + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    have h2 : 2 ^ v ≤ 2 ^ v * (2 * t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have key : 2 ^ v * (2 * t + 1) * 2 ^ (n - v) = 2 ^ (n + 1) * t + 2 ^ n := by
    rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le hv, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc]
  have h : pow F (pow F ω (2 ^ v * (2 * t + 1))) (2 ^ (n - v)) = pow F F.one (2 ^ (n - v)) := by rw [hd]
  rw [← pow_mul_eq, one_pow, key, pow_add_eq, pow_mul_eq, hK, one_pow, one_mul] at h
  exact h

/-- `ω^m = ω^(m mod K)` when `ω^K = 1`. -/
theorem pow_mod_period {ω : E} {K : Nat} (hK : pow F ω K = F.one) (m : Nat) : pow F ω m = pow F ω (m % K) := by
  conv => lhs; rw [← Nat.div_add_mod m K]
  rw [pow_add_eq, pow_mul_eq, hK, one_pow, one_mul]

/-- **Injectivity**: for a primitive `2^(n+1)`-th root of unity `ω`, `i ↦ ω^i` is injective on `[0, 2^(n+1))`. -/
theorem pow_inj_of_primitive {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) {i j : Nat} (hi : i < 2 ^ (n + 1)) (hj : j < 2 ^ (n + 1))
    (h : pow F ω i = pow F ω j) : i = j := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hω : ω ≠ F.zero := by
    apply ne_zero_of_pow_succ_eq_one F (m := 2 ^ (n + 1) - 1)
    rw [Nat.sub_add_cancel hpos]; exact hK
  have key : ∀ a b, a < b → b < 2 ^ (n + 1) → pow F ω a = pow F ω b → False := by
    intro a b hab hb hpow
    rw [← Nat.add_sub_of_le (Nat.le_of_lt hab), pow_add_eq] at hpow
    have hc : F.mul (pow F ω a) F.one = F.mul (pow F ω a) (pow F ω (b - a)) := by rw [F.mul_one]; exact hpow
    have h1 := mul_left_cancel F (pow_ne_zero F hω a) hc
    exact hprim (pow_half_eq_one_of F ω n hK (by omega) (by omega) h1.symm)
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 hj h).elim
  · exact h1
  · exact (key j i h1 hi h.symm).elim

/-- `ω^m = 1 ↔ 2^(n+1) ∣ m` for a primitive `2^(n+1)`-th root of unity. -/
theorem pow_eq_one_iff {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) (m : Nat) : pow F ω m = F.one ↔ m % 2 ^ (n + 1) = 0 := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  constructor
  · intro h
    rw [pow_mod_period F hK] at h
    exact pow_inj_of_primitive F hK hprim (Nat.mod_lt _ hpos) hpos h
  · intro h
    rw [pow_mod_period F hK, h]
    rfl

theorem evalPoly_eq_zero_of (x : E) : ∀ u : List E, (∀ i, u.getD i F.zero = F.zero) → evalPoly F u x = F.zero
  | [], _ => rfl
  | a :: rest, hz => by
    have ha : a = F.zero := hz 0
    simp only [evalPoly]
    rw [evalPoly_eq_zero_of x rest (fun i => hz (i + 1)), ha, mul_zero F, F.add_zero]

/-- A list supported on index `α` evaluates to `x^α u_α`. -/
theorem evalPoly_eq_of_single (x : E) : ∀ (u : List E) (α : Nat), (∀ i, i ≠ α → u.getD i F.zero = F.zero) →
    evalPoly F u x = F.mul (pow F x α) (u.getD α F.zero)
  | [], _, _ => by simp only [evalPoly, List.getD_nil]; rw [mul_zero F]
  | a :: rest, 0, hz => by
    have hrest := evalPoly_eq_zero_of F x rest (fun i => hz (i + 1) (by omega))
    simp only [evalPoly, pow, List.getD_cons_zero]
    rw [hrest, mul_zero F, F.add_zero, one_mul F]
  | a :: rest, α + 1, hz => by
    have ha : a = F.zero := hz 0 (by omega)
    have ih := evalPoly_eq_of_single x rest α (fun i hi => hz (i + 1) (by omega))
    simp only [evalPoly, pow, List.getD_cons_succ]
    rw [ih, ha, zero_add F, F.mul_assoc]

/-- The trusted preprocessor's `ω^{-r_top}`, computed as `(ω^(K-1))^r_top` (`mask_binding_target`). -/
def bindTarget (ω : E) (K rTop : Nat) : E := pow F (pow F ω (K - 1)) rTop

/-- The pair's binding residual of one payload component: `∑_i ω^i u_i - β ω^{-r_top}`. -/
def bindResidual (u : List E) (ω : E) (K rTop : Nat) (β : E) : E :=
  F.sub (evalPoly F u ω) (F.mul β (bindTarget F ω K rTop))

/-- `ω^{r_top} ω^{-r_top} = 1`. -/
theorem bindTarget_mul {ω : E} {K : Nat} (hK0 : 0 < K) (hK : pow F ω K = F.one) (rTop : Nat) :
    F.mul (bindTarget F ω K rTop) (pow F ω rTop) = F.one := by
  unfold bindTarget
  rw [← pow_mul_eq, ← pow_add_eq, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK0, pow_mul_eq, hK,
    one_pow]

/-- `ω^α = ω^{-r_top} ↔ (α + r_top) % K = 0`. -/
theorem pow_eq_bindTarget_iff {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) (α rTop : Nat) :
    pow F ω α = bindTarget F ω (2 ^ (n + 1)) rTop ↔ (α + rTop) % 2 ^ (n + 1) = 0 := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hω : ω ≠ F.zero := by
    apply ne_zero_of_pow_succ_eq_one F (m := 2 ^ (n + 1) - 1)
    rw [Nat.sub_add_cancel hpos]; exact hK
  have hT := bindTarget_mul F hpos hK rTop
  rw [← pow_eq_one_iff F hK hprim, pow_add_eq]
  constructor
  · intro h; rw [h]; exact hT
  · intro h
    apply mul_left_cancel F (pow_ne_zero F hω rTop)
    rw [F.mul_comm, h, F.mul_comm, hT]

/-- **Mask-binding soundness (scalar)**: for a unit vector `u = e_α`, the binding residual against
    `ω^{-r_top}` is zero iff `α ≡ -r_top (mod K)`. -/
theorem mask_binding_sound {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) (u : List E) (α rTop : Nat) (h1 : u.getD α F.zero = F.one)
    (hz : ∀ i, i ≠ α → u.getD i F.zero = F.zero) :
    bindResidual F u ω (2 ^ (n + 1)) rTop F.one = F.zero ↔ (α + rTop) % 2 ^ (n + 1) = 0 := by
  unfold bindResidual
  rw [evalPoly_eq_of_single F ω u α hz, h1, F.mul_one, one_mul F, ← pow_eq_bindTarget_iff F hK hprim]
  constructor
  · exact eq_of_sub_eq_zero F
  · intro h; rw [h, sub_self F]

/-- For `α, r < K`: `(α + r) % K = 0 ↔ α = (K - r) % K`. -/
theorem honest_alpha_iff {K α r : Nat} (hα : α < K) (hr : r < K) : (α + r) % K = 0 ↔ α = (K - r) % K := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [Nat.add_zero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hα]
  · rw [Nat.mod_eq_of_lt (by omega : K - r < K)]
    by_cases hs : α + r < K
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Mask-binding soundness, the code's index**: for `α, r_top < K`, the residual of `e_α` is zero iff
    `α = (K - r_top) % K`, the `alpha = (K - r_top) & (K - 1)` of the honest key dealer. -/
theorem mask_binding_sound_alpha {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) (u : List E) (α rTop : Nat) (hα : α < 2 ^ (n + 1))
    (hr : rTop < 2 ^ (n + 1)) (h1 : u.getD α F.zero = F.one) (hz : ∀ i, i ≠ α → u.getD i F.zero = F.zero) :
    bindResidual F u ω (2 ^ (n + 1)) rTop F.one = F.zero ↔ α = (2 ^ (n + 1) - rTop) % 2 ^ (n + 1) := by
  rw [mask_binding_sound F hK hprim u α rTop h1 hz, honest_alpha_iff hα hr]

/-- **Mask-binding soundness (vector payload)**: component 0 is `e_α`, component `m` is `β e_α` (what the one-hot
    check leaves). Both residuals vanish iff `α` is the honest index and `β = w`, the dealt `r_low^m`. -/
theorem vector_mask_binding_sound {ω : E} {n : Nat} (hK : pow F ω (2 ^ (n + 1)) = F.one)
    (hprim : pow F ω (2 ^ n) ≠ F.one) (u v : List E) (α rTop : Nat) (β w : E)
    (hu1 : u.getD α F.zero = F.one) (huz : ∀ i, i ≠ α → u.getD i F.zero = F.zero)
    (hv1 : v.getD α F.zero = β) (hvz : ∀ i, i ≠ α → v.getD i F.zero = F.zero) :
    (bindResidual F u ω (2 ^ (n + 1)) rTop F.one = F.zero ∧ bindResidual F v ω (2 ^ (n + 1)) rTop w = F.zero) ↔
      ((α + rTop) % 2 ^ (n + 1) = 0 ∧ β = w) := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hω : ω ≠ F.zero := by
    apply ne_zero_of_pow_succ_eq_one F (m := 2 ^ (n + 1) - 1)
    rw [Nat.sub_add_cancel hpos]; exact hK
  rw [mask_binding_sound F hK hprim u α rTop hu1 huz]
  constructor
  · rintro ⟨hα, hv⟩
    refine ⟨hα, ?_⟩
    have hT := (pow_eq_bindTarget_iff F hK hprim α rTop).mpr hα
    unfold bindResidual at hv
    rw [evalPoly_eq_of_single F ω v α hvz, hv1, ← hT] at hv
    have := eq_of_sub_eq_zero F hv
    rw [F.mul_comm w] at this
    exact mul_left_cancel F (pow_ne_zero F hω α) this
  · rintro ⟨hα, hβ⟩
    refine ⟨hα, ?_⟩
    have hT := (pow_eq_bindTarget_iff F hK hprim α rTop).mpr hα
    unfold bindResidual
    rw [evalPoly_eq_of_single F ω v α hvz, hv1, ← hT, hβ, F.mul_comm w, sub_self F]

/-- **Batching**: if one gate's term `D` is non-zero, at most one value of its weight `σ` makes
    `σ D + c = 0` for the sum `c` of the other terms (fixed before `σ`): error `1 / |F|`. -/
theorem mask_binding_batch_sound {D : E} (hD : D ≠ F.zero) (c : E) :
    finCount F.card (fun q => F.add (F.mul (F.ofFin q) D) c == F.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro q r hq hr
  have hq' : F.add (F.mul D (F.ofFin q)) c = F.zero := by rw [F.mul_comm]; exact beq_iff_eq.mp hq
  have hr' : F.add (F.mul D (F.ofFin r)) c = F.zero := by rw [F.mul_comm]; exact beq_iff_eq.mp hr
  exact ofFin_inj F (linear_unique F hD hq' hr')

end MaskBinding

end FinFieldSpec

namespace MaskBinding

open FinFieldSpec

/-- `(fp61Field.pow x k).val` by square-and-multiply. -/
theorem fp61_pow_val (x : Fp61) (k : Nat) (hk : k < 2 ^ 64) :
    (fp61Field.pow x k).val = powModFuel 64 x.val k p61 := by
  rw [powModFuel_eq_of_lt_pow2 64 x.val k p61 hk]
  unfold fp61Field
  exact pow_finPrime_eq (by rw [p61_eq_dec]; omega) p61_is_prime x k

/-- `OMEGA_4096` of `field61.rs`. -/
def omega4096 : Fp61 := ⟨549255990970919638, by decide⟩

/-- `omega4096 = 3^((p61 - 1) / 4096) mod p61`. -/
theorem omega4096_eq_gen_pow : omega4096.val = powModFuel 64 3 ((p61 - 1) / 4096) p61 := by decide

theorem omega4096_pow_4096 : fp61Field.pow omega4096 (2 ^ 12) = fp61Field.one := by
  apply Fin.ext
  rw [fp61_pow_val omega4096 _ (by decide)]
  decide

/-- `omega4096^2048 = -1`, so `omega4096` has order exactly `4096`. -/
theorem omega4096_pow_2048 : (fp61Field.pow omega4096 (2 ^ 11)).val = p61 - 1 := by
  rw [fp61_pow_val omega4096 _ (by decide)]
  decide

theorem omega4096_pow_2048_ne_one : fp61Field.pow omega4096 (2 ^ 11) ≠ fp61Field.one := by
  intro h
  have := congrArg Fin.val h
  rw [omega4096_pow_2048] at this
  exact absurd this (by decide)

/-- `fp61_root_of_unity(k) = OMEGA_4096^(2^(12 - k))`. -/
def omegaK (k : Nat) : Fp61 := fp61Field.pow omega4096 (2 ^ (12 - k))

/-- **Primitive roots of unity**: for `1 ≤ k ≤ 12`, `omegaK k` has `ω^(2^k) = 1` and `ω^(2^(k-1)) ≠ 1`. -/
theorem omegaK_primitive (n : Nat) (hn : n + 1 ≤ 12) :
    fp61Field.pow (omegaK (n + 1)) (2 ^ (n + 1)) = fp61Field.one ∧
      fp61Field.pow (omegaK (n + 1)) (2 ^ n) ≠ fp61Field.one := by
  unfold omegaK
  rw [← pow_mul_eq, ← pow_mul_eq, ← Nat.pow_add, ← Nat.pow_add]
  have h12 : 12 - (n + 1) + (n + 1) = 12 := by omega
  have h11 : 12 - (n + 1) + n = 11 := by omega
  rw [h12, h11]
  exact ⟨omega4096_pow_4096, omega4096_pow_2048_ne_one⟩

theorem omegaK_injective (n : Nat) (hn : n + 1 ≤ 12) {i j : Nat} (hi : i < 2 ^ (n + 1)) (hj : j < 2 ^ (n + 1))
    (h : fp61Field.pow (omegaK (n + 1)) i = fp61Field.pow (omegaK (n + 1)) j) : i = j :=
  pow_inj_of_primitive fp61Field (omegaK_primitive n hn).1 (omegaK_primitive n hn).2 hi hj h

/-- **`Fp61`**: for `K = 2^k` (`1 ≤ k ≤ 12`; the code uses `k = 12, 8, 6`) and a unit vector `u = e_α`, the
    binding residual against `omegaK k` is zero iff `α = (K - r_top) % K`. -/
theorem mask_binding_sound_fp61 (n : Nat) (hn : n + 1 ≤ 12) (u : List Fp61) (α rTop : Nat)
    (hα : α < 2 ^ (n + 1)) (hr : rTop < 2 ^ (n + 1)) (h1 : u.getD α fp61Field.zero = fp61Field.one)
    (hz : ∀ i, i ≠ α → u.getD i fp61Field.zero = fp61Field.zero) :
    bindResidual fp61Field u (omegaK (n + 1)) (2 ^ (n + 1)) rTop fp61Field.one = fp61Field.zero ↔
      α = (2 ^ (n + 1) - rTop) % 2 ^ (n + 1) :=
  mask_binding_sound_alpha fp61Field (omegaK_primitive n hn).1 (omegaK_primitive n hn).2 u α rTop hα hr h1 hz

/-- `omegaK 2`, a square root of `-1`. -/
theorem omegaK_two : omegaK 2 = ⟨2250837852622143842, by decide⟩ := by
  apply Fin.ext
  show (fp61Field.pow omega4096 (2 ^ 10)).val = 2250837852622143842
  rw [fp61_pow_val omega4096 _ (by decide)]
  decide

/-- **#tooth (shifted `α`)**: `K = 4`, `r_top = 3`, honest index `1`. The key dealer's `e_2` is a unit vector:
    its one-hot residual is zero at every challenge pair, so the one-hot check accepts it; its binding residual is
    non-zero. The honest `e_1` has binding residual zero. -/
theorem tooth_shifted_alpha_passes_one_hot_fails_binding :
    (∀ χ ν : Fp61, scalarResidual fp61Field (oneHot fp61Field 4 2 fp61Field.one) χ ν = fp61Field.zero) ∧
    bindResidual fp61Field (oneHot fp61Field 4 2 fp61Field.one) (omegaK 2) 4 3 fp61Field.one ≠ fp61Field.zero ∧
    bindResidual fp61Field (oneHot fp61Field 4 1 fp61Field.one) (omegaK 2) 4 3 fp61Field.one = fp61Field.zero := by
  refine ⟨fun χ ν => scalar_one_hot_complete fp61Field 4 2 (by decide) χ ν, ?_, ?_⟩ <;> rw [omegaK_two] <;> decide

/-- **#tooth (payload)**: right index (`1` for `r_top = 3`), payload `5 e_1` where `r_low^m = 6` was dealt:
    rejected; `6 e_1` accepted. -/
theorem tooth_vector_payload_wrong_power :
    bindResidual fp61Field (oneHot fp61Field 4 1 ⟨5, by decide⟩) (omegaK 2) 4 3 ⟨6, by decide⟩ ≠ fp61Field.zero ∧
    bindResidual fp61Field (oneHot fp61Field 4 1 ⟨6, by decide⟩) (omegaK 2) 4 3 ⟨6, by decide⟩ = fp61Field.zero := by
  refine ⟨?_, ?_⟩ <;> rw [omegaK_two] <;> decide

end MaskBinding

/-! Axiom audit: only `propext`, `Quot.sound`, `Classical.choice`. -/

/-- info: 'Hfhss.FinFieldSpec.pow_inj_of_primitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.pow_inj_of_primitive

/-- info: 'Hfhss.FinFieldSpec.pow_eq_one_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.pow_eq_one_iff

/-- info: 'Hfhss.FinFieldSpec.mask_binding_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.mask_binding_sound

/-- info: 'Hfhss.FinFieldSpec.mask_binding_sound_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.mask_binding_sound_alpha

/-- info: 'Hfhss.FinFieldSpec.vector_mask_binding_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.vector_mask_binding_sound

/-- info: 'Hfhss.FinFieldSpec.mask_binding_batch_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.mask_binding_batch_sound

/-- info: 'Hfhss.MaskBinding.omega4096_eq_gen_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.omega4096_eq_gen_pow

/-- info: 'Hfhss.MaskBinding.omega4096_pow_4096' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.omega4096_pow_4096

/-- info: 'Hfhss.MaskBinding.omega4096_pow_2048' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.omega4096_pow_2048

/-- info: 'Hfhss.MaskBinding.omegaK_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.omegaK_primitive

/-- info: 'Hfhss.MaskBinding.omegaK_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.omegaK_injective

/-- info: 'Hfhss.MaskBinding.mask_binding_sound_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.mask_binding_sound_fp61

/-- info: 'Hfhss.MaskBinding.tooth_shifted_alpha_passes_one_hot_fails_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.tooth_shifted_alpha_passes_one_hot_fails_binding

/-- info: 'Hfhss.MaskBinding.tooth_vector_payload_wrong_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.tooth_vector_payload_wrong_power

end Hfhss
