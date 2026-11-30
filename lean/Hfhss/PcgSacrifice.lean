import Lean
import Hfhss.ActiveFhe

/-!
# The post-commitment sacrifice of PCG products

`pcg_corr` (`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/pcgcorr.rs`) hands the two evaluators a main
product `Z = X Y` and a sacrifice product `Z₂ = X₂ Y`, both MAC'd. A corrupt custodian can make the shares sum to
`Z + δ` and `Z₂ + δ'` with consistent MACs (through its MAC re-share). `pcg_sacrifice` draws a coin `t`, opens
`ρ = t X - X₂` and zero-tests `t Z - Z₂ - ρ Y` per entry.

* `sacResidual_errors`: the tested residual is exactly `t δ - δ'`; the honest parts cancel.
* `sacrifice_coin_accepts_le_one`: if `δ ≠ 0` and `(δ, δ')` is fixed before the coin, at most one coin accepts.
* `sacrifice_value_only_error_residual_nonzero`: for `δ = 0`, `δ' ≠ 0` the value residual is nonzero for every coin.
* `sacrifice_accepts_error_chosen_after_coin`: an error chosen after seeing the coin (`δ' = t δ`) passes for every
  `t` and every `δ`. This is the attack the release order of `pcg_sacrifice` excludes (`pcg_oracle`, `pcg_rush`):
  the coin must be fixed only after every share is bound.

* `sacResidual_errors_linear`: the same at one entry of any product, given its linearity in `X` at that entry as the
  hypothesis `hlin` (`F(ρ,Y)_e = t F(X,Y)_e - F(X₂,Y)_e`; true for every product bilinear in `(X, Y)`, which the
  matrix, Gram and forward-substitution products are; not proved here for them).
* `weighted_residual_zero_le`: the per-entry residuals are combined with weights `τ_e`; over the coin and the
  weight of a coordinate with `δ_j ≠ 0`, at most `2 N` of `N²` pairs zero the weighted residual
  (`ActiveFhe.fingerprint_forgery_le_one` per coin).
* `sacrifice_mac_test_accepts_le_entrywise`: the same with the residual vector built entrywise from `sacResidual`
  (`residualVec`), discharging the coordinate hypothesis; `sacrifice_mac_accepts_error_chosen_after_coin` is the
  attack at the MAC level.
* `sacrifice_mac_test_accepts_le`: the test is MAC-only (`record_test`); adding the MAC key part the cheater does
  not hold, at most `3 N²` of `N³` (coin, weight, key part) triples accept, for any MAC error the cheater derives
  from the coin and the weights.

The model's boundary: the coin and weights are uniform and independent of the committed errors. In the Rust that is
the release order (`b` reveals its coin contribution only after `d` has `a`'s re-share) plus the random-oracle model
for the hash of the two contributions; neither is proved here.
-/

namespace Hfhss
namespace PcgSacrifice

open FinFieldSpec

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- The residual `t z - z₂ - ρY` of one entry, with `ρY` the opened `ρ` times `Y`. -/
def sacResidual (t z z₂ ρY : E) : E := F.sub (F.sub (F.mul t z) z₂) ρY

theorem neg_neg' (a : E) : F.neg (F.neg a) = a := by
  have h1 : F.add (F.neg a) (F.neg (F.neg a)) = F.zero := F.add_neg _
  have h2 : F.add (F.neg a) a = F.zero := FinFieldSpec.neg_add F a
  exact FinFieldSpec.add_left_cancel F (h1.trans h2.symm)

theorem add_add_add_comm' (a b c d : E) : F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b c, F.add_assoc c, ← F.add_assoc a]

theorem add_right_comm' (x y z : E) : F.add (F.add x y) z = F.add (F.add x z) y := by
  rw [F.add_assoc, F.add_comm y z, ← F.add_assoc]

theorem neg_zero' : F.neg F.zero = F.zero := by
  have h0 : F.add F.zero (F.neg F.zero) = F.zero := F.add_neg _
  rwa [FinFieldSpec.zero_add] at h0

/-- `((A + C) - (B + D)) - (A - B) = C - D`. -/
theorem sub_cancel4 (A B C D : E) :
    F.sub (F.sub (F.add A C) (F.add B D)) (F.sub A B) = F.sub C D := by
  simp only [F.sub_eq_add_neg, FinFieldSpec.neg_add_distrib, neg_neg']
  rw [add_add_add_comm' F A C (F.neg B) (F.neg D), add_right_comm',
    add_add_add_comm' F A (F.neg B) (F.neg A) B, F.add_neg, FinFieldSpec.neg_add, F.add_zero,
    FinFieldSpec.zero_add]

/-- Honest parts cancel: with `Z + δ = XY + δ`, `Z₂ + δ' = X₂Y + δ'`, `ρ = tX - X₂`, the residual is `tδ - δ'`. -/
theorem sacResidual_errors (t x x₂ y δ δ' : E) :
    sacResidual F t (F.add (F.mul x y) δ) (F.add (F.mul x₂ y) δ') (F.mul (F.sub (F.mul t x) x₂) y)
      = F.sub (F.mul t δ) δ' := by
  unfold sacResidual
  rw [F.left_distrib, ← F.mul_assoc, FinFieldSpec.sub_mul]
  exact sub_cancel4 F _ _ _ _

/-- The same at one entry of a product `F(X, Y)`: `fx = F(X,Y)_e`, `fx₂ = F(X₂,Y)_e`, and `hlin` is its linearity in
    `X` at that entry, `F(ρ,Y)_e = t fx - fx₂` for `ρ = t X - X₂`. -/
theorem sacResidual_errors_linear (t fx fx₂ fρ δ δ' : E) (hlin : fρ = F.sub (F.mul t fx) fx₂) :
    sacResidual F t (F.add fx δ) (F.add fx₂ δ') fρ = F.sub (F.mul t δ) δ' := by
  unfold sacResidual
  rw [hlin, F.left_distrib]
  exact sub_cancel4 F _ _ _ _

theorem sub_as_affine (t δ δ' : E) : F.sub (F.mul t δ) δ' = F.add (F.mul δ t) (F.neg δ') := by
  rw [F.sub_eq_add_neg, F.mul_comm]

/-- **Soundness for a committed error.** `δ ≠ 0` fixed before the coin: at most one coin `t` accepts. -/
theorem sacrifice_coin_accepts_le_one (x x₂ y δ δ' : E) (hδ : δ ≠ F.zero) :
    finCount F.card (fun i =>
      sacResidual F (F.ofFin i) (F.add (F.mul x y) δ) (F.add (F.mul x₂ y) δ')
        (F.mul (F.sub (F.mul (F.ofFin i) x) x₂) y) == F.zero) ≤ 1 := by
  have hfun : (fun i : Fin F.card =>
      sacResidual F (F.ofFin i) (F.add (F.mul x y) δ) (F.add (F.mul x₂ y) δ')
        (F.mul (F.sub (F.mul (F.ofFin i) x) x₂) y) == F.zero)
      = (fun i => F.add (F.mul δ (F.ofFin i)) (F.neg δ') == F.zero) := by
    funext i; rw [sacResidual_errors, sub_as_affine]
  rw [hfun]
  exact FinFieldSpec.affine_roots_le_one F δ (F.neg δ') hδ

/-- An error only in the sacrifice product leaves a nonzero value residual for every coin (the MAC-level count for
    it is `sacrifice_mac_test_accepts_le` with `δ = 0`, `δ' ≠ 0`). -/
theorem sacrifice_value_only_error_residual_nonzero (t x x₂ y δ' : E) (hδ' : δ' ≠ F.zero) :
    sacResidual F t (F.add (F.mul x y) F.zero) (F.add (F.mul x₂ y) δ') (F.mul (F.sub (F.mul t x) x₂) y)
      ≠ F.zero := by
  rw [sacResidual_errors, F.mul_comm, FinFieldSpec.zero_mul, F.sub_eq_add_neg, FinFieldSpec.zero_add]
  intro h
  apply hδ'
  have := congrArg F.neg h
  rw [neg_neg'] at this
  rw [this]
  have h0 : F.add F.zero (F.neg F.zero) = F.zero := F.add_neg _
  rwa [FinFieldSpec.zero_add] at h0

/-- **Necessity of the order.** An error pair chosen after the coin, `δ' = t δ`, passes for every coin and every
    `δ`, in particular `δ ≠ 0`, which changes the product. -/
theorem sacrifice_accepts_error_chosen_after_coin (t x x₂ y δ : E) :
    sacResidual F t (F.add (F.mul x y) δ) (F.add (F.mul x₂ y) (F.mul t δ)) (F.mul (F.sub (F.mul t x) x₂) y)
      = F.zero := by
  rw [sacResidual_errors, FinFieldSpec.sub_self]

/-! ## Joint bound over the coin, the weights and the missing MAC key part

Model: the coin `t` and the weight `τ_j` of a coordinate `j` with `δ_j ≠ 0` are uniform and independent of the
committed errors (the coin is a hash of both evaluators' contributions, revealed only after every share is bound:
the release order of `pcg_sacrifice`, plus the random-oracle model for the hash); the other weights are arbitrary.
The test is MAC-only (`record_test`): it accepts iff the pair's MAC residual `(K + D) R + err` is zero, where `R` is
the weighted value residual, `K` the key parts the cheater knows, `D` the one it does not (uniform), and `err` its
MAC error, which may depend on the coin and the weights. Indices of `Fin N` count field elements (`N = F.card`);
`eltOf` reads an index as an element. -/

/-- The field element with index `k` (`0` past the end; only indices `< F.card` are used). -/
def eltOf (k : Nat) : E := if h : k < F.card then F.ofFin ⟨k, h⟩ else F.zero

theorem eltOf_fin (q : Fin F.card) : eltOf F q.val = F.ofFin q := by
  simp [eltOf, q.isLt]

theorem div_mod_fiber {N : Nat} (hN : 0 < N) (q r : Nat) (hr : r < N) : (q * N + r) / N = q ∧ (q * N + r) % N = r := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Weighted value residual at coin `t` and weight `τ` on coordinate `j`. -/
def weightedResidual (rvec : E → List E) (ξ : List E) (j : Nat) (t τ : E) : E :=
  ActiveFhe.dot F (rvec t) (ξ.set j τ)

/-- **Coin and weight.** If coordinate `j` of the per-entry residual vector is `t δ - δ'` with `δ ≠ 0`
    (`sacResidual_errors_linear`), at most `2 N` of the `N²` pairs `(t, τ_j)` make the weighted residual zero. -/
theorem weighted_residual_zero_le (rvec : E → List E) (ξ : List E) (j : Nat) (δ δ' : E)
    (hδ : δ ≠ F.zero ∨ δ' ≠ F.zero)
    (hr : ∀ t, (rvec t).getD j F.zero = F.sub (F.mul t δ) δ') (hj : j < ξ.length) :
    finCount (F.card * F.card) (fun i =>
      weightedResidual F rvec ξ j (eltOf F (i.val / F.card)) (eltOf F (i.val % F.card)) == F.zero)
      ≤ 2 * F.card := by
  have hN : 0 < F.card := by have := F.card_gt_one; omega
  let bad : Nat → Bool := fun q => F.sub (F.mul (eltOf F q) δ) δ' == F.zero
  let P : Fin (F.card * F.card) → Bool := fun i =>
    weightedResidual F rvec ξ j (eltOf F (i.val / F.card)) (eltOf F (i.val % F.card)) == F.zero
  show finCount (F.card * F.card) P ≤ 2 * F.card
  have hsplit : finCount _ P ≤ finCount (F.card * F.card) (fun i => bad (i.val / F.card) && (fun _ => true) (i.val % F.card))
      + finCount (F.card * F.card) (fun i => !bad (i.val / F.card) && P i) := by
    refine Nat.le_trans (finCount_mono (Q := fun i => (bad (i.val / F.card) && (fun _ => true) (i.val % F.card))
      || (!bad (i.val / F.card) && P i)) ?_) (finCount_or_le _ _ _)
    intro i hi
    cases hb : bad (i.val / F.card) <;> simp [hi]
  have hbad : finCount F.card (fun q => bad q.val) ≤ 1 := by
    have hfun : (fun q : Fin F.card => bad q.val) = (fun x => F.add (F.mul δ (F.ofFin x)) (F.neg δ') == F.zero) := by
      funext q
      simp only [bad, eltOf_fin, sub_as_affine]
    rw [hfun]
    rcases hδ with hδ | hδ'
    · exact FinFieldSpec.affine_roots_le_one F δ (F.neg δ') hδ
    · -- `δ = 0`: the coordinate is `-δ' ≠ 0` for every coin.
      by_cases h0 : δ = F.zero
      · refine Nat.le_trans (finCount_mono (Q := fun _ => false) ?_) (by rw [ActiveFhe.finCount_false_const]; exact Nat.zero_le _)
        intro x hx
        simp only [h0, FinFieldSpec.zero_mul, FinFieldSpec.zero_add, beq_iff_eq] at hx
        exact absurd (by rw [← neg_neg' F δ', hx]; exact neg_zero' F) hδ'
      · exact FinFieldSpec.affine_roots_le_one F δ (F.neg δ') h0
  have c1 : finCount (F.card * F.card) (fun i => bad (i.val / F.card) && (fun _ => true) (i.val % F.card)) ≤ F.card := by
    rw [ActiveFhe.finCount_div_mod_mul F.card hN bad (fun _ => true) F.card, finCount_const_true]
    calc finCount F.card (fun q => bad q.val) * F.card ≤ 1 * F.card := Nat.mul_le_mul_right _ hbad
      _ = F.card := Nat.one_mul _
  have c2 : finCount (F.card * F.card) (fun i => !bad (i.val / F.card) && P i) ≤ F.card * 1 := by
    apply finCount_mul_fiber_bound F.card F.card 1 hN
    intro q
    by_cases hq : bad q.val = true
    · refine Nat.le_trans (finCount_mono (Q := fun _ => false) ?_) (by rw [ActiveFhe.finCount_false_const]; exact Nat.zero_le _)
      intro r hr'
      have := (div_mod_fiber hN q.val r.val r.isLt).1
      simp [this, hq] at hr'
    · have hne : (rvec (eltOf F q.val)).getD j F.zero ≠ F.zero := by
        rw [hr]; intro h; exact hq (by simp [bad, h])
      have hb := ActiveFhe.fingerprint_forgery_le_one F (rvec (eltOf F q.val)) ξ j F.zero hne hj
      refine Nat.le_trans (finCount_mono ?_) hb
      intro r hr'
      obtain ⟨h1, h2⟩ := div_mod_fiber hN q.val r.val r.isLt
      simp only [P, weightedResidual, h1, h2, eltOf_fin, Bool.and_eq_true] at hr'
      rw [eltOf_fin]
      exact hr'.2
  omega

/-- The MAC-only zero test of the pair: MAC residual `(K + D) R + err`. -/
def macTest (K D R err : E) : E := F.add (F.mul (F.add K D) R) err

theorem macTest_affine (K D R e : E) : macTest F K D R e = F.add (F.mul R D) (F.add (F.mul K R) e) := by
  unfold macTest
  rw [FinFieldSpec.right_distrib, F.mul_comm D R, F.add_comm (F.mul K R) (F.mul R D), F.add_assoc]

/-- **End to end.** With the coin, the weight `τ_j` and the missing MAC key part `D` uniform and independent of the
    committed errors (`δ_j ≠ 0`), at most `3 N²` of the `N³` triples pass the MAC-only test, for any MAC error
    `err` the cheater derives from the coin and the weights: acceptance probability `≤ 3 / |F|`. -/
theorem sacrifice_mac_test_accepts_le (rvec : E → List E) (ξ : List E) (j : Nat) (δ δ' K : E)
    (hδ : δ ≠ F.zero ∨ δ' ≠ F.zero) (hr : ∀ t, (rvec t).getD j F.zero = F.sub (F.mul t δ) δ') (hj : j < ξ.length)
    (err : Nat → E) :
    finCount (F.card * F.card * F.card) (fun i =>
      macTest F K (eltOf F (i.val % F.card))
        (weightedResidual F rvec ξ j (eltOf F (i.val / F.card / F.card)) (eltOf F (i.val / F.card % F.card)))
        (err (i.val / F.card)) == F.zero)
      ≤ 3 * (F.card * F.card) := by
  have hN : 0 < F.card := by have := F.card_gt_one; omega
  let Rz : Nat → Bool := fun p => weightedResidual F rvec ξ j (eltOf F (p / F.card)) (eltOf F (p % F.card)) == F.zero
  let A : Fin (F.card * F.card * F.card) → Bool := fun i =>
    macTest F K (eltOf F (i.val % F.card))
      (weightedResidual F rvec ξ j (eltOf F (i.val / F.card / F.card)) (eltOf F (i.val / F.card % F.card)))
      (err (i.val / F.card)) == F.zero
  show finCount (F.card * F.card * F.card) A ≤ 3 * (F.card * F.card)
  have hsplit : finCount _ A ≤ finCount (F.card * F.card * F.card) (fun i => Rz (i.val / F.card) && (fun _ => true) (i.val % F.card))
      + finCount (F.card * F.card * F.card) (fun i => !Rz (i.val / F.card) && A i) := by
    refine Nat.le_trans (finCount_mono (Q := fun i => (Rz (i.val / F.card) && (fun _ => true) (i.val % F.card))
      || (!Rz (i.val / F.card) && A i)) ?_) (finCount_or_le _ _ _)
    intro i hi
    cases hb : Rz (i.val / F.card) <;> simp [hi]
  have c1 : finCount (F.card * F.card * F.card) (fun i => Rz (i.val / F.card) && (fun _ => true) (i.val % F.card))
      ≤ 2 * F.card * F.card := by
    rw [ActiveFhe.finCount_div_mod_mul F.card hN Rz (fun _ => true) (F.card * F.card), finCount_const_true]
    exact Nat.mul_le_mul_right _ (weighted_residual_zero_le F rvec ξ j δ δ' hδ hr hj)
  have c2 : finCount (F.card * F.card * F.card) (fun i => !Rz (i.val / F.card) && A i) ≤ (F.card * F.card) * 1 := by
    apply finCount_mul_fiber_bound (F.card * F.card) F.card 1 hN
    intro q
    by_cases hq : Rz q.val = true
    · refine Nat.le_trans (finCount_mono (Q := fun _ => false) ?_) (by rw [ActiveFhe.finCount_false_const]; exact Nat.zero_le _)
      intro r hr'
      have := (div_mod_fiber hN q.val r.val r.isLt).1
      simp [this, hq] at hr'
    · let R := weightedResidual F rvec ξ j (eltOf F (q.val / F.card)) (eltOf F (q.val % F.card))
      have hR : R ≠ F.zero := by intro h; exact hq (by simp [Rz, R, h])
      have hb := FinFieldSpec.affine_roots_le_one F R (F.add (F.mul K R) (err q.val)) hR
      refine Nat.le_trans (finCount_mono ?_) hb
      intro r hr'
      obtain ⟨h1, h2⟩ := div_mod_fiber hN q.val r.val r.isLt
      simp only [A, h1, h2, Bool.and_eq_true] at hr'
      have h := hr'.2
      rw [eltOf_fin, macTest_affine] at h
      exact h
  have hm : 2 * F.card * F.card = 2 * (F.card * F.card) := Nat.mul_assoc 2 _ _
  have hm1 : F.card * F.card * 1 = F.card * F.card := Nat.mul_one _
  omega


/-- The per-entry residual vector the Rust test weights, built from `sacResidual`: entry `e` has the main product
    `fx e + δs e`, the sacrifice product `fx₂ e + δs' e` and `F(ρ, Y)_e = fρ t e`. -/
def residualVec {n : Nat} (fx fx₂ δs δs' : Fin n → E) (fρ : E → Fin n → E) (t : E) : List E :=
  List.ofFn (fun e => sacResidual F t (F.add (fx e) (δs e)) (F.add (fx₂ e) (δs' e)) (fρ t e))

theorem residualVec_getD {n : Nat} (fx fx₂ δs δs' : Fin n → E) (fρ : E → Fin n → E)
    (hlin : ∀ t e, fρ t e = F.sub (F.mul t (fx e)) (fx₂ e)) (t : E) (j : Fin n) :
    (residualVec F fx fx₂ δs δs' fρ t).getD j.val F.zero = F.sub (F.mul t (δs j)) (δs' j) := by
  unfold residualVec
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt]
  exact sacResidual_errors_linear F t (fx j) (fx₂ j) (fρ t j) (δs j) (δs' j) (hlin t j)

/-- **End to end, entrywise.** `sacrifice_mac_test_accepts_le` for the residual vector of an `n`-entry product with
    committed errors `δs`, `δs'` that are not both zero at entry `j`: at most `3 N²` of the `N³` (coin, weight of
    entry `j`, missing key part) triples pass the MAC-only test. -/
theorem sacrifice_mac_test_accepts_le_entrywise {n : Nat} (fx fx₂ δs δs' : Fin n → E) (fρ : E → Fin n → E)
    (hlin : ∀ t e, fρ t e = F.sub (F.mul t (fx e)) (fx₂ e)) (ξ : List E) (j : Fin n) (hj : j.val < ξ.length)
    (hδ : δs j ≠ F.zero ∨ δs' j ≠ F.zero) (K : E) (err : Nat → E) :
    finCount (F.card * F.card * F.card) (fun i =>
      macTest F K (eltOf F (i.val % F.card))
        (weightedResidual F (residualVec F fx fx₂ δs δs' fρ) ξ j.val (eltOf F (i.val / F.card / F.card))
          (eltOf F (i.val / F.card % F.card)))
        (err (i.val / F.card)) == F.zero)
      ≤ 3 * (F.card * F.card) :=
  sacrifice_mac_test_accepts_le F (residualVec F fx fx₂ δs δs' fρ) ξ j.val (δs j) (δs' j) K hδ
    (residualVec_getD F fx fx₂ δs δs' fρ hlin · j) hj err

/-- The post-coin attack at the MAC level: with `δ' = t δ` the value residual is `0`, so a cheater with no MAC error
    passes the MAC-only test for every missing key part. -/
theorem sacrifice_mac_accepts_error_chosen_after_coin (t x x₂ y δ K D : E) :
    macTest F K D (sacResidual F t (F.add (F.mul x y) δ) (F.add (F.mul x₂ y) (F.mul t δ))
      (F.mul (F.sub (F.mul t x) x₂) y)) F.zero = F.zero := by
  rw [sacrifice_accepts_error_chosen_after_coin, macTest, F.mul_comm, FinFieldSpec.zero_mul, F.add_zero]

end PcgSacrifice
end Hfhss
