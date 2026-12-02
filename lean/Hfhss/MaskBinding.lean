import Hfhss.ScalarOneHot

/-!
# Binding a DPF spline key to its authenticated mask position (`MaskBinding.lean`)

Models `crates/dark-nonlin/src/mask_bind.rs`. The one-hot check (`ScalarOneHot.lean`,
`VectorSplineAndOneHot.lean`) shows that the reconstructed key output `u = DPF_a + DPF_b` is a unit vector `e_α`;
it says nothing about `α`. The key dealer chooses the mask parts and the keys, so `W = ω^{-r_top}` must not come
from it: the dealer inputs bits of `S = r_a + r_b + r_c` (its authenticated mask), the MPC square-checks them, ties
them to `S`, and computes `W` from them. The evaluators check `∑_i ω^i u_i = W`.

1. `pow_inj_of_primitive`, `pow_eq_one_iff`: `i ↦ ω^i` is injective on `[0, K)` for a primitive `K`-th root.
2. `mask_binding_sound` (`_alpha`): for `u = e_α`, `∑_i ω^i u_i = ω^{-r_top}` iff `α = (K - r_top) % K`;
   `vector_mask_binding_sound`: payload component `β e_α` matches `w ω^{-r_top}` iff `β = w`.
3. `bits_tie_top_eq`, `bits_tie_low_eq`: bits in `{0, 1}` with `∑_{i < R+2} 2^i b_i = S` have top bits
   `(S mod 2^R) / 2^F` and low bits `S mod 2^F`. `rejects_nonbit_breaks_uniqueness`: not without the square check.
4. `wProd_eq`: the product `∏_t (1 + b_{F+t} (ν^{2^t} - 1))`, `ν = ω^{K-1}`, is `ω^{-r_top}` for bits.
5. `vector_support_sound`, `lambda_keeps_entry`: the vector one-hot check's `μ` term. With component 0 equal to
   `e_α`, a payload part `w` with an entry off `α` gives residual `0` for at most `K |F|` of the pairs `(χ, μ)`,
   and `w = w' + λ v` keeps `v`'s off-`α` entry for all but one `λ`.
6. `mask_bound_key`: composition over everything the key dealer chooses (`u`, the bits). If the square checks, the
   tie and the binding check hold, then `u = e_{(K - r_top) % K}` for `r_top` from the authenticated `S`, or
   the one-hot check accepts `u` for at most `(2K - 1) p61` of the `p61^2` challenge pairs
   (`scalar_one_hot_sound`). The zero checks themselves are exact equalities here; that the opened values are the
   shares' values is the SPDZ MAC check, modelled elsewhere.
   `mask_bound_payload` is the vector counterpart for a payload component: either it is `(S mod 2^F)^m`, or it
   has an entry off `α` that the `μ` term catches as in item 5.
7. Over `Fp61`: `omega4096 = 3^((p61 - 1) / 4096)` (`OMEGA_4096`), `omegaK k = omega4096^(2^(12-k))`
   primitive of order `2^k` (`omegaK_primitive`); concrete controls at `K = 4`.

What is not modelled: why `S mod 2^R` is the mask the honest evaluators used (the wire zero-checks, the bit-checked
carries and the assumption that `x_c` is fixed; see the module docs of `mask_bind.rs`).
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

end MaskBinding

section VectorSupport
variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- The vector gate's one-hot residual before the `ρ` weighting (`check_z_share` in `vec_spline3pc.rs`):
    `(A_0^2 - B_0) + μ (A_w - C_w A_0) + ν (C_0 - 1)`, with `A, B, C` the sums `∑ x_i χ^i`, `∑ x_i χ^{2i}`, `∑ x_i`
    of component 0 (`u`) and of `w = ∑_{m ≥ 1} λ_m v^{(m)}`. -/
def vecResidual (u w : List E) (χ μ ν : E) : E :=
  F.add (F.add (F.sub (F.mul (evalPoly F u χ) (evalPoly F u χ)) (evalPoly F u (F.mul χ χ)))
      (F.mul μ (F.sub (evalPoly F w χ) (F.mul (w.foldr F.add F.zero) (evalPoly F u χ)))))
    (F.mul ν (F.sub (u.foldr F.add F.zero) F.one))

theorem coef_replicate_zero : ∀ (m j : Nat), coef F (List.replicate m F.zero) j = F.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => coef_replicate_zero m j

theorem coef_single_ne (c : E) (m : Nat) : ∀ (n i : Nat), i ≠ n →
    coef F (List.replicate n F.zero ++ [c] ++ List.replicate m F.zero) i = F.zero
  | 0, 0, h => absurd rfl h
  | 0, j + 1, _ => coef_replicate_zero F m j
  | _ + 1, 0, _ => rfl
  | n + 1, j + 1, h => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, coef_cons_succ]
    exact coef_single_ne c m n j (by omega)

theorem coef_oneHot_ne (K α : Nat) (c : E) (i : Nat) (h : i ≠ α) : coef F (oneHot F K α c) i = F.zero :=
  coef_single_ne F c (K - α - 1) α i h

/-- For `u = e_α` the residual is `μ (A_w(χ) - C_w χ^α)`. -/
theorem vecResidual_oneHot (K α : Nat) (hα : α < K) (w : List E) (χ μ ν : E) :
    vecResidual F (oneHot F K α F.one) w χ μ ν =
      F.mul μ (evalPoly F (polyAdd F w (polyScale F (F.neg (w.foldr F.add F.zero)) (oneHot F K α F.one))) χ) := by
  have hc := (one_hot_sketch_complete F K α hα F.one χ).2
  rw [foldr_add_oneHot, one_mul F] at hc
  unfold vecResidual
  rw [hc, foldr_add_oneHot, sub_self F, mul_zero F, F.add_zero, zero_add F, evalPoly_polyAdd, evalPoly_polyScale,
    F.sub_eq_add_neg, ← neg_mul F, F.mul_comm (F.neg _) (evalPoly F _ χ)]

/-- **Vector support soundness**: component 0 is `e_α` and `w` (length `≤ K`) has a non-zero entry at some `i ≠ α`.
    Then for every `ν`, at most `K |F|` of the `|F|^2` pairs `(χ, μ)` give residual `0`: probability `≤ K / |F|`. -/
theorem vector_support_sound (K α : Nat) (hα : α < K) (w : List E) (hw : w.length ≤ K) (i : Nat) (hi : i ≠ α)
    (hwi : w.getD i F.zero ≠ F.zero) (ν : E) :
    pairCount F (fun q r => vecResidual F (oneHot F K α F.one) w (F.ofFin q) (F.ofFin r) ν == F.zero) ≤ K * F.card := by
  let P := polyAdd F w (polyScale F (F.neg (w.foldr F.add F.zero)) (oneHot F K α F.one))
  have hroots : finCount F.card (fun q => evalPoly F P (F.ofFin q) == F.zero) ≤ K - 1 := by
    apply poly_roots_count_le_deg F (K - 1) P
    · show (polyAdd F w (polyScale F _ (oneHot F K α F.one))).length ≤ K - 1 + 1
      rw [length_polyAdd]
      have : (polyScale F (F.neg (w.foldr F.add F.zero)) (oneHot F K α F.one)).length = K := by
        unfold polyScale; rw [List.length_map, length_oneHot F K α F.one hα]
      omega
    · apply mem_of_coef_ne_zero F (k := i)
      show coef F (polyAdd F w (polyScale F _ (oneHot F K α F.one))) i ≠ F.zero
      rw [coef_polyAdd, coef_polyScale, coef_oneHot_ne F K α F.one i hi, mul_zero F, F.add_zero]
      exact hwi
  have hfib : ∀ q : Fin F.card,
      finCount F.card (fun r => vecResidual F (oneHot F K α F.one) w (F.ofFin q) (F.ofFin r) ν == F.zero) ≤
        (if (evalPoly F P (F.ofFin q) == F.zero) then F.card else 1) := by
    intro q
    by_cases hq : evalPoly F P (F.ofFin q) = F.zero
    · have hb : (evalPoly F P (F.ofFin q) == F.zero) = true := beq_iff_eq.mpr hq
      rw [hb]; simp only [↓reduceIte]; exact finCount_le_card F _
    · have hne : (evalPoly F P (F.ofFin q) == F.zero) = false := by simpa using hq
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply finCount_le_one_of_unique
      intro r1 r2 h1 h2
      rw [vecResidual_oneHot F K α hα] at h1 h2
      have e1 := beq_iff_eq.mp h1
      have e2 := beq_iff_eq.mp h2
      apply ofFin_inj F
      have z1 : F.mul (evalPoly F P (F.ofFin q)) (F.ofFin r1) = F.mul (evalPoly F P (F.ofFin q)) F.zero := by
        rw [mul_zero F, F.mul_comm]; exact e1
      have z2 : F.mul (evalPoly F P (F.ofFin q)) (F.ofFin r2) = F.mul (evalPoly F P (F.ofFin q)) F.zero := by
        rw [mul_zero F, F.mul_comm]; exact e2
      exact (mul_left_cancel F hq z1).trans (mul_left_cancel F hq z2).symm
  unfold pairCount
  calc sumFin F.card (fun q => finCount F.card (fun r => vecResidual F (oneHot F K α F.one) w (F.ofFin q) (F.ofFin r) ν == F.zero))
      ≤ sumFin F.card (fun q => if (evalPoly F P (F.ofFin q) == F.zero) then F.card else 1) := sumFin_le _ _ _ hfib
    _ ≤ F.card * finCount F.card (fun q => evalPoly F P (F.ofFin q) == F.zero) + F.card := sumFin_ite_le _ _ _
    _ ≤ F.card * (K - 1) + F.card := Nat.add_le_add_right (Nat.mul_le_mul_left _ hroots) _
    _ = K * F.card := by
      rw [Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ K)]

/-- **The `λ` combination keeps an off-support entry**: with `w = w' + λ v` (the other components' part `w'` fixed)
    and `v_i ≠ 0`, at most one `λ` makes `w_i = 0`. -/
theorem lambda_keeps_entry (w' v : List E) (i : Nat) (hvi : v.getD i F.zero ≠ F.zero) :
    finCount F.card (fun q => coef F (polyAdd F w' (polyScale F (F.ofFin q) v)) i == F.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro q r hq hr
  rw [coef_polyAdd, coef_polyScale] at hq hr
  have hq' : F.add (F.mul (coef F v i) (F.ofFin q)) (coef F w' i) = F.zero := by
    rw [F.add_comm, F.mul_comm]; exact beq_iff_eq.mp hq
  have hr' : F.add (F.mul (coef F v i) (F.ofFin r)) (coef F w' i) = F.zero := by
    rw [F.add_comm, F.mul_comm]; exact beq_iff_eq.mp hr
  exact ofFin_inj F (linear_unique F hvi hq' hr')

end VectorSupport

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


/-! ### `W` computed from the key dealer's committed mask

`crates/dark-nonlin/src/mask_bind.rs`: the key dealer inputs bits `b_0..b_{R+1}` (`b_R, b_{R+1}` are the wrap
bits), each square-checked, tied to the field value `S` of `[r_a] + [r_b] + [r_c]` by
`∑_{i < R+2} 2^i b_i = S`, and `W = ∏_{t < k} (1 + b_{F+t} (ν^{2^t} - 1))` with `ν = ω^{K-1}`. No party supplies
`W`. -/

/-- `∑_{i < m} 2^i v_i` over `Nat`. -/
def natSum (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => natSum v m + 2 ^ m * v m

theorem natSum_lt (v : Nat → Nat) : ∀ m, (∀ i, i < m → v i ≤ 1) → natSum v m < 2 ^ m
  | 0, _ => by simp [natSum]
  | m + 1, h => by
    have ih := natSum_lt v m (fun i hi => h i (by omega))
    have hv : 2 ^ m * v m ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ (h m (by omega))
    simp only [natSum]; rw [Nat.pow_succ]; omega

theorem natSum_add (v : Nat → Nat) (a : Nat) : ∀ c, natSum v (a + c) = natSum v a + 2 ^ a * natSum (fun i => v (a + i)) c
  | 0 => by simp [natSum]
  | c + 1 => by
    rw [← Nat.add_assoc]
    simp only [natSum]
    rw [natSum_add v a c, Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- **Bit-decomposition uniqueness**: bits `v_i ∈ {0, 1}` (`i < R + 2`) with `∑_{i < R+2} 2^i v_i = S` have
    `∑_{t < k} 2^t v_{F+t} = (S mod 2^R) / 2^F` for `R = F + k`: the top bits are those of `S mod 2^R`. -/
theorem bits_tie_top_eq (v : Nat → Nat) (F k S : Nat) (hb : ∀ i, i < F + k + 2 → v i ≤ 1)
    (htie : natSum v (F + k + 2) = S) :
    natSum (fun t => v (F + t)) k = (S % 2 ^ (F + k)) / 2 ^ F := by
  have hR := natSum_lt v (F + k) (fun i hi => hb i (by omega))
  have hF := natSum_lt v F (fun i hi => hb i (by omega))
  rw [natSum_add v (F + k) 2] at htie
  have hmod : S % 2 ^ (F + k) = natSum v (F + k) := by
    rw [← htie, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  rw [hmod, natSum_add v F k, Nat.add_mul_div_left _ _ (Nat.two_pow_pos F), Nat.div_eq_of_lt hF, Nat.zero_add]

/-- The low bits are those of `S mod 2^F` (the vector gate's `[r_low] = ∑_{i < F} 2^i [b_i]`). -/
theorem bits_tie_low_eq (v : Nat → Nat) (F k S : Nat) (hb : ∀ i, i < F + k + 2 → v i ≤ 1)
    (htie : natSum v (F + k + 2) = S) : natSum v F = S % 2 ^ F := by
  have hR := natSum_lt v (F + k) (fun i hi => hb i (by omega))
  have hF := natSum_lt v F (fun i hi => hb i (by omega))
  rw [natSum_add v (F + k) 2, natSum_add v F k] at htie
  rw [← htie, Nat.pow_add, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hF]

/-- `2^m` in `Fp61`. -/
def pow2F (m : Nat) : Fp61 := ⟨2 ^ m % p61, Nat.mod_lt _ (by decide)⟩

/-- The tie's left side `∑_{i < m} 2^i b_i` with `Fp61` operations, as `mask_bind.rs` forms it. -/
def tieSum (b : Nat → Fp61) : Nat → Fp61
  | 0 => fp61Field.zero
  | m + 1 => fp61Field.add (tieSum b m) (fp61Field.mul (pow2F m) (b m))

theorem tieSum_val (b : Nat → Fp61) : ∀ m, (tieSum b m).val = natSum (fun i => (b i).val) m % p61
  | 0 => rfl
  | m + 1 => by
    show ((tieSum b m).val + ((2 ^ m % p61) * (b m).val) % p61) % p61 = (natSum (fun i => (b i).val) m + 2 ^ m * (b m).val) % p61
    have h2 : (2 ^ m % p61 * (b m).val) % p61 = (2 ^ m * (b m).val) % p61 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [tieSum_val b m, h2, ← Nat.add_mod]

/-- The square check: `b^2 = b` forces `b ∈ {0, 1}`. -/
theorem sq_eq_self_val (x : Fp61) (h : fp61Field.mul x x = x) : x.val ≤ 1 := by
  by_cases h0 : x = fp61Field.zero
  · rw [h0]; decide
  · have : fp61Field.mul x x = fp61Field.mul x fp61Field.one := by rw [fp61Field.mul_one]; exact h
    have h1 := mul_left_cancel fp61Field h0 this
    rw [h1]; decide

/-- `W = ∏_{t < k} (1 + b_{F+t} (ν^{2^t} - 1))`, `ν = ω^{K-1}`, with `Fp61` operations. -/
def wProd (ω : Fp61) (K F : Nat) (b : Nat → Fp61) : Nat → Fp61
  | 0 => fp61Field.one
  | t + 1 => fp61Field.mul (wProd ω K F b t)
      (fp61Field.add fp61Field.one (fp61Field.mul (b (F + t))
        (fp61Field.sub (fp61Field.pow (fp61Field.pow ω (K - 1)) (2 ^ t)) fp61Field.one)))

theorem factor_of_bit (x β : Fp61) (hβ : β.val ≤ 1) :
    fp61Field.add fp61Field.one (fp61Field.mul β (fp61Field.sub x fp61Field.one)) = fp61Field.pow x β.val := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with h | h
  · have : β = fp61Field.zero := Fin.ext h
    rw [this]
    show _ = fp61Field.pow x 0
    rw [zero_mul fp61Field, fp61Field.add_zero]; rfl
  · have : β = fp61Field.one := Fin.ext h
    rw [this]
    show _ = fp61Field.pow x 1
    rw [one_mul fp61Field, fp61Field.sub_eq_add_neg, ← fp61Field.add_assoc, fp61Field.add_comm fp61Field.one x,
      fp61Field.add_assoc, fp61Field.add_neg, fp61Field.add_zero]
    show x = fp61Field.mul x fp61Field.one
    rw [fp61Field.mul_one]

/-- **Product formula**: for bits, `W = ν^{∑_t 2^t b_{F+t}}`, i.e. `(ω^{K-1})^{r_top} = ω^{-r_top}`. -/
theorem wProd_eq (ω : Fp61) (K F : Nat) (b : Nat → Fp61) :
    ∀ k, (∀ t, t < k → (b (F + t)).val ≤ 1) →
      wProd ω K F b k = bindTarget fp61Field ω K (natSum (fun t => (b (F + t)).val) k)
  | 0, _ => rfl
  | k + 1, h => by
    have ih := wProd_eq ω K F b k (fun t ht => h t (by omega))
    simp only [wProd, natSum]
    rw [ih, factor_of_bit _ _ (h k (by omega))]
    unfold bindTarget
    rw [← pow_mul_eq fp61Field (fp61Field.pow ω (K - 1)) (2 ^ k), ← pow_add_eq]

/-- **The key is bound to the authenticated mask.** Fix everything the key dealer chooses: the reconstructed
    key output `u` (length `K = 2^(n+1)`), the bits `b_0..b_{R+1}` (`R = F + n + 1`). Let `S` be the field value of
    `[r_a] + [r_b] + [r_c]` and `r_top = (S mod 2^R) / 2^F`. If every square check passes (`b_i^2 = b_i`), the tie
    holds (`∑ 2^i b_i = S` in `Fp61`) and the binding check passes (`∑_i ω^i u_i = W` for the `W` computed from the
    bits), then either `u = e_{(K - r_top) % K}` or the one-hot check accepts `u` for at most `(2K - 1) p61` of the
    `p61^2` challenge pairs. No party supplies `W`. The code opens `∑_g ρ_g Z_g` rather than each `Z_g`, which adds
    `1 / p61` (one non-zero `Z_g`, uniform `ρ_g`); that step and the SPDZ MAC check of the zero checks are not part
    of this statement. The one-hot tuples are dealt by the trusted preprocessor, so `Z` is the exact residual. -/
theorem mask_bound_key (n : Nat) (hn : n + 1 ≤ 12) (F : Nat) (hR : F + (n + 1) + 2 ≤ 60)
    (u : List Fp61) (hlen : u.length = 2 ^ (n + 1)) (b : Nat → Fp61) (S : Fp61)
    (hsq : ∀ i, i < F + (n + 1) + 2 → fp61Field.mul (b i) (b i) = b i)
    (htie : tieSum b (F + (n + 1) + 2) = S)
    (hbind : evalPoly fp61Field u (omegaK (n + 1)) = wProd (omegaK (n + 1)) (2 ^ (n + 1)) F b (n + 1)) :
    (∀ i, u.getD i fp61Field.zero =
        if i = (2 ^ (n + 1) - (S.val % 2 ^ (F + (n + 1))) / 2 ^ F) % 2 ^ (n + 1) then fp61Field.one else fp61Field.zero) ∨
    pairCount fp61Field (fun q r => scalarResidual fp61Field u (fp61Field.ofFin q) (fp61Field.ofFin r) == fp61Field.zero)
      ≤ (2 * 2 ^ (n + 1) - 1) * p61 := by
  have hb : ∀ i, i < F + (n + 1) + 2 → (b i).val ≤ 1 := fun i hi => sq_eq_self_val (b i) (hsq i hi)
  have hlt := natSum_lt (fun i => (b i).val) (F + (n + 1) + 2) hb
  have hp : 2 ^ (F + (n + 1) + 2) ≤ p61 := by
    calc 2 ^ (F + (n + 1) + 2) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hR
      _ ≤ p61 := by rw [p61_eq_dec]; decide
  have hS : natSum (fun i => (b i).val) (F + (n + 1) + 2) = S.val := by
    have := congrArg Fin.val htie
    rw [tieSum_val, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have htop := bits_tie_top_eq (fun i => (b i).val) F (n + 1) S.val hb hS
  have hw := wProd_eq (omegaK (n + 1)) (2 ^ (n + 1)) F b (n + 1) (fun t ht => hb (F + t) (by omega))
  rw [htop] at hw
  rw [hw] at hbind
  have hrlt : (S.val % 2 ^ (F + (n + 1))) / 2 ^ F < 2 ^ (n + 1) := by
    rw [← htop]; exact natSum_lt _ _ (fun t ht => hb (F + t) (by omega))
  have hprim := omegaK_primitive n hn
  by_cases hunit : IsUnitVec fp61Field u (2 ^ (n + 1))
  · left
    obtain ⟨α, hα, h1, hz⟩ := hunit
    rw [evalPoly_eq_of_single fp61Field _ u α hz, h1, fp61Field.mul_one] at hbind
    have hmod := (pow_eq_bindTarget_iff fp61Field hprim.1 hprim.2 α _).mp hbind
    have heq := (honest_alpha_iff hα hrlt).mp hmod
    intro i
    split
    · rename_i hc
      rw [hc, ← heq, h1]
    · rename_i hc
      exact hz i (fun h => hc (h.trans heq))
  · right
    exact scalar_one_hot_sound fp61Field VectorSpline.fp61_two_ne_zero _ u hlen (Nat.two_pow_pos _) hunit

/-- **The vector payload, given its support.** Same bits, square checks and tie as `mask_bound_key`, `α` the honest
    index it yields, and a payload component `v` supported on `α` (a hypothesis here; `mask_bound_payload` discharges
    it with the one-hot check). If the binding
    check for component `m` holds against `W_m = W · [r_low]^m`, with `[r_low] = ∑_{i < F} 2^i b_i` computed from
    the same bits (as `mask_bind.rs` does), then `v_α = (S mod 2^F)^m`: the dealer's payload is the `r_low` of the
    authenticated mask. -/
theorem mask_bound_payload_of_support (n : Nat) (hn : n + 1 ≤ 12) (F : Nat) (hR : F + (n + 1) + 2 ≤ 60)
    (b : Nat → Fp61) (S : Fp61)
    (hsq : ∀ i, i < F + (n + 1) + 2 → fp61Field.mul (b i) (b i) = b i)
    (htie : tieSum b (F + (n + 1) + 2) = S)
    (α : Nat) (hα : α = (2 ^ (n + 1) - (S.val % 2 ^ (F + (n + 1))) / 2 ^ F) % 2 ^ (n + 1))
    (v : List Fp61) (hvz : ∀ i, i ≠ α → v.getD i fp61Field.zero = fp61Field.zero) (m : Nat)
    (hbind : evalPoly fp61Field v (omegaK (n + 1)) =
      fp61Field.mul (wProd (omegaK (n + 1)) (2 ^ (n + 1)) F b (n + 1)) (fp61Field.pow (tieSum b F) m)) :
    v.getD α fp61Field.zero = fp61Field.pow ⟨S.val % 2 ^ F, Nat.lt_of_le_of_lt (Nat.mod_le _ _) S.isLt⟩ m := by
  have hb : ∀ i, i < F + (n + 1) + 2 → (b i).val ≤ 1 := fun i hi => sq_eq_self_val (b i) (hsq i hi)
  have hlt := natSum_lt (fun i => (b i).val) (F + (n + 1) + 2) hb
  have hp : 2 ^ (F + (n + 1) + 2) ≤ p61 := by
    calc 2 ^ (F + (n + 1) + 2) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hR
      _ ≤ p61 := by rw [p61_eq_dec]; decide
  have hS : natSum (fun i => (b i).val) (F + (n + 1) + 2) = S.val := by
    have := congrArg Fin.val htie
    rw [tieSum_val, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have htop := bits_tie_top_eq (fun i => (b i).val) F (n + 1) S.val hb hS
  have hlow := bits_tie_low_eq (fun i => (b i).val) F (n + 1) S.val hb hS
  have hrl : tieSum b F = ⟨S.val % 2 ^ F, Nat.lt_of_le_of_lt (Nat.mod_le _ _) S.isLt⟩ := by
    apply Fin.ext
    show (tieSum b F).val = S.val % 2 ^ F
    rw [tieSum_val, hlow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) S.isLt)]
  have hw := wProd_eq (omegaK (n + 1)) (2 ^ (n + 1)) F b (n + 1) (fun t ht => hb (F + t) (by omega))
  rw [htop] at hw
  have hrlt : (S.val % 2 ^ (F + (n + 1))) / 2 ^ F < 2 ^ (n + 1) := by
    rw [← htop]; exact natSum_lt _ _ (fun t ht => hb (F + t) (by omega))
  have hαlt : α < 2 ^ (n + 1) := by rw [hα]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hprim := omegaK_primitive n hn
  have hT := (pow_eq_bindTarget_iff fp61Field hprim.1 hprim.2 α _).mpr ((honest_alpha_iff hαlt hrlt).mpr hα)
  rw [hw, ← hT, hrl, evalPoly_eq_of_single fp61Field _ v α hvz] at hbind
  have hω : omegaK (n + 1) ≠ fp61Field.zero := by
    apply ne_zero_of_pow_succ_eq_one fp61Field (m := 2 ^ (n + 1) - 1)
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]; exact hprim.1
  exact mul_left_cancel fp61Field (pow_ne_zero fp61Field hω α) hbind

/-- **The vector payload is bound to the authenticated mask**, composed with the vector one-hot check. Same bits,
    square checks and tie as `mask_bound_key`, `α` the index given by those bits (the one `mask_bound_key` forces
    component 0 to, outside its error event), the residual taken with component 0 equal to `e_α`, a payload
    component `v` (length `≤ K`) and `w'`, the other components' part of `w = w' + λ v`. If the binding check for
    component `m` holds, then either `v_α = (S mod 2^F)^m`, or `v` has an entry off `α` at some `i`, in which case
    at most one `λ` hides it, and for every other `λ` the one-hot residual vanishes for at most `K p61` of the
    `p61^2` pairs `(χ, μ)`. As for `mask_bound_key`, the code opens `∑_g ρ_g Z_g`, which adds `1 / p61`, and the
    MAC check of the zero checks is outside this statement. -/
theorem mask_bound_payload (n : Nat) (hn : n + 1 ≤ 12) (F : Nat) (hR : F + (n + 1) + 2 ≤ 60)
    (b : Nat → Fp61) (S : Fp61)
    (hsq : ∀ i, i < F + (n + 1) + 2 → fp61Field.mul (b i) (b i) = b i)
    (htie : tieSum b (F + (n + 1) + 2) = S)
    (α : Nat) (hα : α = (2 ^ (n + 1) - (S.val % 2 ^ (F + (n + 1))) / 2 ^ F) % 2 ^ (n + 1))
    (v w' : List Fp61) (hv : v.length ≤ 2 ^ (n + 1)) (hw' : w'.length ≤ 2 ^ (n + 1)) (m : Nat)
    (hbind : evalPoly fp61Field v (omegaK (n + 1)) =
      fp61Field.mul (wProd (omegaK (n + 1)) (2 ^ (n + 1)) F b (n + 1)) (fp61Field.pow (tieSum b F) m)) (ν : Fp61) :
    v.getD α fp61Field.zero = fp61Field.pow ⟨S.val % 2 ^ F, Nat.lt_of_le_of_lt (Nat.mod_le _ _) S.isLt⟩ m ∨
    ∃ i, i ≠ α ∧ v.getD i fp61Field.zero ≠ fp61Field.zero ∧
      finCount p61 (fun q => coef fp61Field (polyAdd fp61Field w' (polyScale fp61Field (fp61Field.ofFin q) v)) i == fp61Field.zero) ≤ 1 ∧
      ∀ q : Fin p61, coef fp61Field (polyAdd fp61Field w' (polyScale fp61Field (fp61Field.ofFin q) v)) i ≠ fp61Field.zero →
        pairCount fp61Field (fun x r => vecResidual fp61Field (oneHot fp61Field (2 ^ (n + 1)) α fp61Field.one)
          (polyAdd fp61Field w' (polyScale fp61Field (fp61Field.ofFin q) v)) (fp61Field.ofFin x) (fp61Field.ofFin r) ν == fp61Field.zero)
          ≤ 2 ^ (n + 1) * p61 := by
  by_cases hsupp : ∀ i, i ≠ α → v.getD i fp61Field.zero = fp61Field.zero
  · exact Or.inl (mask_bound_payload_of_support n hn F hR b S hsq htie α hα v hsupp m hbind)
  · right
    have hαlt : α < 2 ^ (n + 1) := by rw [hα]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have ⟨i, hi⟩ : ∃ i, ¬ (i ≠ α → v.getD i fp61Field.zero = fp61Field.zero) := Classical.not_forall.mp hsupp
    have hiα : i ≠ α := fun h => hi (fun h' => absurd h h')
    have hvi : v.getD i fp61Field.zero ≠ fp61Field.zero := fun h => hi (fun _ => h)
    refine ⟨i, hiα, hvi, lambda_keeps_entry fp61Field w' v i hvi, fun q hq => ?_⟩
    have hlen : (polyAdd fp61Field w' (polyScale fp61Field (fp61Field.ofFin q) v)).length ≤ 2 ^ (n + 1) := by
      rw [length_polyAdd]; unfold polyScale; rw [List.length_map]; omega
    exact vector_support_sound fp61Field _ α hαlt _ hlen i hiα hq ν

/-- **Counterexample (square check)**: without `b_i ∈ {0, 1}` the decomposition is not unique. With `F = 1`, `k = 1`,
    `(b_0, b_1) = (2, 0)` and `(0, 1)` both sum to `2` (wrap bits `0`), but their top bits are `0` and `1`. -/
theorem rejects_nonbit_breaks_uniqueness :
    natSum (fun i => if i = 0 then 2 else 0) 4 = natSum (fun i => if i = 1 then 1 else 0) 4 ∧
    natSum (fun t => (fun i => if i = 0 then 2 else 0) (1 + t)) 1 ≠ natSum (fun t => (fun i => if i = 1 then 1 else 0) (1 + t)) 1 := by
  decide

/-- `omegaK 2`, a square root of `-1`. -/
theorem omegaK_two : omegaK 2 = ⟨2250837852622143842, by decide⟩ := by
  apply Fin.ext
  show (fp61Field.pow omega4096 (2 ^ 10)).val = 2250837852622143842
  rw [fp61_pow_val omega4096 _ (by decide)]
  decide

/-- **Counterexample (shifted `α`)**: `K = 4`, `r_top = 3`, honest index `1`. The key dealer's `e_2` is a unit vector:
    its one-hot residual is zero at every challenge pair, so the one-hot check accepts it; its binding residual is
    non-zero. The honest `e_1` has binding residual zero. -/
theorem rejects_shifted_alpha_passes_one_hot_fails_binding :
    (∀ χ ν : Fp61, scalarResidual fp61Field (oneHot fp61Field 4 2 fp61Field.one) χ ν = fp61Field.zero) ∧
    bindResidual fp61Field (oneHot fp61Field 4 2 fp61Field.one) (omegaK 2) 4 3 fp61Field.one ≠ fp61Field.zero ∧
    bindResidual fp61Field (oneHot fp61Field 4 1 fp61Field.one) (omegaK 2) 4 3 fp61Field.one = fp61Field.zero := by
  refine ⟨fun χ ν => scalar_one_hot_complete fp61Field 4 2 (by decide) χ ν, ?_, ?_⟩ <;> rw [omegaK_two] <;> decide

/-- **Counterexample (payload)**: right index (`1` for `r_top = 3`), payload `5 e_1` where `r_low^m = 6` was dealt:
    rejected; `6 e_1` accepted. -/
theorem rejects_vector_payload_wrong_power :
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

/-- info: 'Hfhss.MaskBinding.rejects_shifted_alpha_passes_one_hot_fails_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.rejects_shifted_alpha_passes_one_hot_fails_binding

/-- info: 'Hfhss.MaskBinding.rejects_vector_payload_wrong_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.rejects_vector_payload_wrong_power


/-- info: 'Hfhss.MaskBinding.bits_tie_top_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.bits_tie_top_eq

/-- info: 'Hfhss.MaskBinding.bits_tie_low_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.bits_tie_low_eq

/-- info: 'Hfhss.MaskBinding.wProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.wProd_eq

/-- info: 'Hfhss.MaskBinding.mask_bound_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.mask_bound_key

/-- info: 'Hfhss.MaskBinding.rejects_nonbit_breaks_uniqueness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.rejects_nonbit_breaks_uniqueness

/-- info: 'Hfhss.MaskBinding.mask_bound_payload_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.mask_bound_payload_of_support


/-- info: 'Hfhss.MaskBinding.mask_bound_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.MaskBinding.mask_bound_payload

/-- info: 'Hfhss.FinFieldSpec.vector_support_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.vector_support_sound

/-- info: 'Hfhss.FinFieldSpec.lambda_keeps_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hfhss.FinFieldSpec.lambda_keeps_entry

end Hfhss
