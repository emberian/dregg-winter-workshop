import Lean
import Hfhss.VectorSplineAndOneHot

/-!
# Authenticated shares of the 3-custodian Bonsai path (`AuthenticatedShares.lean`)

Models `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/mpc.rs`. The MAC key is
`Δ = Δ_0 + Δ_1 + Δ_2`; custodian `p` knows every `Δ_i` except `Δ_p`. An opening of `w` between the
evaluators `a`, `b` of dealer `d` is checked with the pair split `k_a = Δ_d + Δ_b`, `k_b = Δ_a`.

1. **MAC algebra.** The formulas the Rust code computes produce MAC shares summing to `Δ` times the
   value: dealt correlations (`dealt_mac_sum`), pair re-authentication (`auth_pair_mac_sum`), 3-way
   input authentication (`auth3_mac_sum`), the Beaver output (`beaver_mac_sum`), and the honest pair
   check residual vanishes (`pair_check_honest`).
2. **MAC forgery.** A corrupt custodian that shifts an opened value by `ε` and the MAC sum by `ε'`
   leaves the residual `ε' - (K + D) ε`, where `K` is the part of `Δ` it knows and `D` the part it
   does not. If `ε ≠ 0`, at most one `D` makes it vanish (`mac_forgery_le_one`); if `ε = 0` and
   `ε' ≠ 0`, none does (`mac_only_error_rejected`). For the batched stream check, which accepts only
   if every residual vanishes, one bad entry already bounds the accepting keys by one
   (`mac_stream_forgery_le_one`). Over `Fp61` this is probability `≤ 1 / p61` per check
   (`mac_stream_forgery_fp61`).
3. **The secret key part is load-bearing** (`forgery_with_known_key`): if the custodian knew `D`,
   the residual vanishes for every key, with any `ε`.
4. **Sacrifice.** With `γ = αβ + δ`, `γ' = α'β + δ'`, `ρ = tα - α'`, the residual
   `tγ - γ' - ρβ` equals `tδ - δ'` (`sacrifice_residual_eq`). For `δ ≠ 0` at most one `t` zeroes
   it (`sacrifice_t_le_one`), and for a nonzero coordinate residual, at most one weight `τ_i` (with
   the other weights fixed) zeroes the weighted sum (`sacrifice_tau_le_one`). Hence a bad triple
   passes with probability `≤ 2 / |F|`.
-/

namespace Hfhss

elab "#falsifier_as " id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let env ← Lean.getEnv
  let some ci := env.find? declName
    | throwError "unknown declaration '{declName}'"
  let axioms ← Lean.collectAxioms declName
  for ax in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "#falsifier_as audit failed: '{declName}' depends on disallowed axiom '{ax}'"
  if ci.type.isConstOf ``True then
    throwError "#falsifier_as audit failed: '{declName}' has trivial type True"
  if let some (a, b) := ci.type.eqOrIff? then
    if a == b then
      throwError "#falsifier_as audit failed: '{declName}' has reflexive type"

namespace AuthShares

/-! ## 1. MAC algebra over `Fp61` (the formulas of `mpc.rs`) -/

/-- Dealt correlation `α = α_a + α_b` (`Party::mac_corr` / `Party::mac_of`): `a` holds
    `μ + Δ_d α_a`, `b` holds `(Δ_a + Δ_b)(α_a + α_b) - μ + Δ_d α_b`. -/
theorem dealt_mac_sum (Δa Δb Δd αa αb μ : Fp61) :
    (μ + Δd * αa) + ((Δa + Δb) * (αa + αb) - μ + Δd * αb) = (Δa + Δb + Δd) * (αa + αb) := by
  grind

/-- Pair re-authentication (`Party::auth_open_pair`) of `y = y_a + y_b`: `a` sends `y_a - ρ_a`, `b` sends
    `y_b - ρ_b`; the dealer reshares `Δ_a ρ_a - ν_b` to `a` and `Δ_b ρ_b - ν_a` to `b`. -/
theorem auth_pair_mac_sum (Δa Δb Δd ya yb ρa ρb νa νb : Fp61) :
    ((Δb + Δd) * ya + Δb * (yb - ρb) + (Δa * ρa - νb) + νa)
      + ((Δd + Δa) * yb + Δa * (ya - ρa) + νb + (Δb * ρb - νa))
      = (Δa + Δb + Δd) * (ya + yb) := by
  grind

/-- 3-way authentication (`Party::auth3`): custodian `j` holds `x_j`, sends `x_j - ρ_j` to `j + 1`, and
    computes `(Δ_{j+1} + Δ_{j+2}) x_j + Δ_{j+2} (x_{j-1} - ρ_{j-1}) + Δ_{j+1} ρ_{j+1}`. -/
theorem auth3_mac_sum (Δ0 Δ1 Δ2 x0 x1 x2 ρ0 ρ1 ρ2 : Fp61) :
    ((Δ1 + Δ2) * x0 + Δ2 * (x2 - ρ2) + Δ1 * ρ1)
      + ((Δ2 + Δ0) * x1 + Δ0 * (x0 - ρ0) + Δ2 * ρ2)
      + ((Δ0 + Δ1) * x2 + Δ1 * (x1 - ρ1) + Δ0 * ρ0)
      = (Δ0 + Δ1 + Δ2) * (x0 + x1 + x2) := by
  grind

/-- Beaver output (`Party::mul_map`): with opened `e = x - α`, `f = y - β` and MAC shares summing to
    `Δα`, `Δβ`, `Δαβ`, the output MAC `mγ + e mβ + f mα + k e f` (pair key `k_a + k_b = Δ`) sums to
    `Δ x y`. -/
theorem beaver_mac_sum (Δ x y α β mαa mαb mβa mβb mγa mγb ka kb : Fp61)
    (hα : mαa + mαb = Δ * α) (hβ : mβa + mβb = Δ * β) (hγ : mγa + mγb = Δ * (α * β))
    (hk : ka + kb = Δ) :
    (mγa + (x - α) * mβa + (y - β) * mαa + ka * ((x - α) * (y - β)))
      + (mγb + (x - α) * mβb + (y - β) * mαb + kb * ((x - α) * (y - β)))
      = Δ * (x * y) := by
  grind

/-- Honest pair check: if the MAC shares sum to `Δ w`, then `σ_a = m_a - k_a w` and `σ_b = m_b - k_b w`
    cancel, so `a`'s stream entry `σ_a` equals `b`'s entry `-σ_b`. -/
theorem pair_check_honest (Δa Δb Δd w ma mb : Fp61) (h : ma + mb = (Δa + Δb + Δd) * w) :
    ma - (Δd + Δb) * w = -(mb - Δa * w) := by
  grind

end AuthShares

/-! ## 2–4. Forgery and sacrifice bounds over any finite field -/

namespace FinFieldSpec

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- Residual of the pair check after a deviation: opened value `w + ε`, MAC sum `Δ w + ε'`,
    `Δ = K + D` (`K` known to the corrupt custodian, `D` not). -/
def macResidual (K ε ε' D : E) : E :=
  F.sub ε' (F.mul (F.add K D) ε)

theorem macResidual_affine (K ε ε' D : E) :
    macResidual F K ε ε' D = F.add (F.mul (F.neg ε) D) (F.sub ε' (F.mul K ε)) := by
  unfold macResidual
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.mul_comm (F.add K D) ε, F.left_distrib, neg_add_distrib F,
    neg_mul F, F.mul_comm ε D, F.mul_comm ε K]
  rw [← F.add_assoc ε' (F.neg (F.mul K ε)) (F.neg (F.mul D ε))]
  exact F.add_comm _ _

theorem neg_ne_zero {a : E} (ha : a ≠ F.zero) : F.neg a ≠ F.zero := by
  intro h
  apply ha
  have : F.add a (F.neg a) = F.add a F.zero := by rw [h]
  rw [F.add_neg, F.add_zero] at this
  exact this.symm

theorem ofFin_injective {i j : Fin F.card} (h : F.ofFin i = F.ofFin j) : i = j := by
  have := congrArg F.toFin h
  rwa [F.toFin_ofFin, F.toFin_ofFin] at this

/-- At most one value of an affine function with nonzero slope vanishes. -/
theorem affine_roots_le_one (a b : E) (ha : a ≠ F.zero) :
    finCount F.card (fun x => F.add (F.mul a (F.ofFin x)) b == F.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i j hi hj
  have hi' : F.add (F.mul a (F.ofFin i)) b = F.zero := by simpa using hi
  have hj' : F.add (F.mul a (F.ofFin j)) b = F.zero := by simpa using hj
  exact ofFin_injective F (linear_unique F ha hi' hj')

/-- **MAC forgery, value error.** For `ε ≠ 0`, at most one unknown key part `D` accepts. -/
theorem mac_forgery_le_one (K ε ε' : E) (hε : ε ≠ F.zero) :
    finCount F.card (fun x => macResidual F K ε ε' (F.ofFin x) == F.zero) ≤ 1 := by
  have h := affine_roots_le_one F (F.neg ε) (F.sub ε' (F.mul K ε)) (neg_ne_zero F hε)
  have hfun : (fun x : Fin F.card => macResidual F K ε ε' (F.ofFin x) == F.zero)
      = (fun x => F.add (F.mul (F.neg ε) (F.ofFin x)) (F.sub ε' (F.mul K ε)) == F.zero) := by
    funext x; rw [macResidual_affine]
  rw [hfun]; exact h

/-- **MAC forgery, MAC-only error.** With the value unchanged and the MAC shifted, no key accepts. -/
theorem mac_only_error_rejected (K ε' D : E) (hε' : ε' ≠ F.zero) :
    macResidual F K F.zero ε' D ≠ F.zero := by
  unfold macResidual
  rw [mul_zero F, F.sub_eq_add_neg]
  have hn : F.neg F.zero = F.zero := by
    have := F.add_neg F.zero
    rwa [zero_add F] at this
  rw [hn, F.add_zero]
  exact hε'

/-- The batched stream check (`Party::flush`) accepts iff every residual vanishes. -/
def streamAccepts (K D : E) : List (E × E) → Bool
  | [] => true
  | (ε, ε') :: rest => (macResidual F K ε ε' D == F.zero) && streamAccepts K D rest

/-- **Batched MAC check.** If any entry of the stream carries an error (`(ε, ε') ≠ (0, 0)`), at most one
    unknown key part accepts the whole stream. -/
theorem mac_stream_forgery_le_one (K : E) (errs : List (E × E)) (p : E × E) (hp : p ∈ errs)
    (hbad : p.1 ≠ F.zero ∨ p.2 ≠ F.zero) :
    finCount F.card (fun x => streamAccepts F K (F.ofFin x) errs) ≤ 1 := by
  have hmem : ∀ D, streamAccepts F K D errs = true → macResidual F K p.1 p.2 D = F.zero := by
    intro D
    induction errs with
    | nil => cases hp
    | cons q rest ih =>
      intro h
      simp only [streamAccepts, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hp with hq | hr
      · subst hq; exact h.1
      · exact ih hr h.2
  by_cases h1 : p.1 = F.zero
  · have h2 : p.2 ≠ F.zero := hbad.resolve_left (fun h => h h1)
    have h0 : finCount F.card (fun x => streamAccepts F K (F.ofFin x) errs) ≤ finCount F.card (fun _ => false) := by
      apply finCount_mono
      intro i hi
      have := hmem _ hi
      rw [h1] at this
      exact absurd this (mac_only_error_rejected F K p.2 _ h2)
    have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [finCount, ihm]
    rw [hf0] at h0
    omega
  · calc finCount F.card (fun x => streamAccepts F K (F.ofFin x) errs)
        ≤ finCount F.card (fun x => macResidual F K p.1 p.2 (F.ofFin x) == F.zero) := by
          apply finCount_mono
          intro i hi
          simpa using hmem _ hi
      _ ≤ 1 := mac_forgery_le_one F K p.1 p.2 h1

/-- **Counterexample: the unknown key part is load-bearing.** A custodian that knows `D` sets `ε' = (K + D) ε` and
    passes for every `ε`. -/
theorem forgery_with_known_key (K ε D : E) :
    macResidual F K ε (F.mul (F.add K D) ε) D = F.zero := by
  unfold macResidual; exact sub_self F _

/-- **Sacrifice, challenge `t`.** For a bad product `δ ≠ 0`, at most one `t` makes `t δ - δ'` vanish. -/
theorem sacrifice_t_le_one (δ δ' : E) (hδ : δ ≠ F.zero) :
    finCount F.card (fun x => F.sub (F.mul (F.ofFin x) δ) δ' == F.zero) ≤ 1 := by
  have h := affine_roots_le_one F δ (F.neg δ') hδ
  have hfun : (fun x : Fin F.card => F.sub (F.mul (F.ofFin x) δ) δ' == F.zero)
      = (fun x => F.add (F.mul δ (F.ofFin x)) (F.neg δ') == F.zero) := by
    funext x; rw [F.sub_eq_add_neg, F.mul_comm]
  rw [hfun]; exact h

/-- **Sacrifice, weights `τ`.** For a nonzero coordinate residual `v` and the other weighted terms fixed
    (`rest`), at most one weight `τ_i` makes the weighted sum vanish. -/
theorem sacrifice_tau_le_one (v rest : E) (hv : v ≠ F.zero) :
    finCount F.card (fun x => F.add (F.mul (F.ofFin x) v) rest == F.zero) ≤ 1 := by
  have h := affine_roots_le_one F v rest hv
  have hfun : (fun x : Fin F.card => F.add (F.mul (F.ofFin x) v) rest == F.zero)
      = (fun x => F.add (F.mul v (F.ofFin x)) rest == F.zero) := by
    funext x; rw [F.mul_comm]
  rw [hfun]; exact h

end FinFieldSpec

namespace AuthShares

/-- Sacrifice residual identity over `Fp61` (`Party::mul_map`, `Party::square` use `β = α` and
    `γ' = α α'`, `Party::matmul_pair` the matrix version). -/
theorem sacrifice_residual_eq (t α β α' δ δ' : Fp61) :
    t * (α * β + δ) - (α' * β + δ') - (t * α - α') * β = t * δ - δ' := by
  grind

/-- **Batched MAC check over `Fp61`**: probability `≤ 1 / p61` over the unknown key part. -/
theorem mac_stream_forgery_fp61 (K : Fp61) (errs : List (Fp61 × Fp61)) (p : Fp61 × Fp61) (hp : p ∈ errs)
    (hbad : p.1 ≠ fp61Field.zero ∨ p.2 ≠ fp61Field.zero) :
    finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs) ≤ 1 ∧
    RatProb.le (finUniformProb p61 p61_pos (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs))
      ⟨1, p61, p61_pos⟩ := by
  have hc := FinFieldSpec.mac_stream_forgery_le_one fp61Field K errs p hp hbad
  have hc' : finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs) ≤ 1 := hc
  refine ⟨hc', ?_⟩
  show _ * p61 ≤ 1 * p61
  exact Nat.mul_le_mul_right _ hc'

/-- **Counterexample over `Fp61`**: the check is not vacuous: with `K = 0`, `ε = 1`, `ε' = 5`, the key part `D = 5`
    is the forgery and `D = 0` is rejected. -/
theorem rejects_mac_check_discriminates :
    FinFieldSpec.macResidual fp61Field 0 1 5 5 = fp61Field.zero ∧
    FinFieldSpec.macResidual fp61Field 0 1 5 0 ≠ fp61Field.zero := by
  decide

end AuthShares

#falsifier_as AuthShares.dealt_mac_sum
#falsifier_as AuthShares.auth_pair_mac_sum
#falsifier_as AuthShares.auth3_mac_sum
#falsifier_as AuthShares.beaver_mac_sum
#falsifier_as AuthShares.pair_check_honest
#falsifier_as FinFieldSpec.mac_forgery_le_one
#falsifier_as FinFieldSpec.mac_only_error_rejected
#falsifier_as FinFieldSpec.mac_stream_forgery_le_one
#falsifier_as FinFieldSpec.forgery_with_known_key
#falsifier_as FinFieldSpec.sacrifice_t_le_one
#falsifier_as FinFieldSpec.sacrifice_tau_le_one
#falsifier_as AuthShares.sacrifice_residual_eq
#falsifier_as AuthShares.mac_stream_forgery_fp61
#falsifier_as AuthShares.rejects_mac_check_discriminates

end Hfhss

/-- info: 'Hfhss.FinFieldSpec.mac_stream_forgery_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.mac_stream_forgery_le_one

/-- info: 'Hfhss.AuthShares.mac_stream_forgery_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.AuthShares.mac_stream_forgery_fp61

/-- info: 'Hfhss.AuthShares.auth_pair_mac_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.AuthShares.auth_pair_mac_sum

/-- info: 'Hfhss.AuthShares.rejects_mac_check_discriminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.AuthShares.rejects_mac_check_discriminates
