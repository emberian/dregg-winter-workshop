import Lean
import Hfhss.AuthenticatedShares

/-!
# The post-commitment sacrifice of PCG products

`pcg_corr` (`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/pcgcorr.rs`) hands the two evaluators a main
product `Z = X Y` and a sacrifice product `Z₂ = X₂ Y`, both MAC'd. A corrupt custodian can make the shares sum to
`Z + δ` and `Z₂ + δ'` with consistent MACs (through its MAC re-share). `pcg_sacrifice` draws a coin `t`, opens
`ρ = t X - X₂` and zero-tests `t Z - Z₂ - ρ Y` per entry.

* `sacResidual_errors`: the tested residual is exactly `t δ - δ'`; the honest parts cancel.
* `sacrifice_coin_accepts_le_one`: if `δ ≠ 0` and `(δ, δ')` is fixed before the coin, at most one coin accepts.
* `sacrifice_value_only_error_never_accepted`: `δ = 0`, `δ' ≠ 0` is rejected by every coin.
* `sacrifice_accepts_error_chosen_after_coin`: an error chosen after seeing the coin (`δ' = t δ`) passes for every
  `t` and every `δ`. This is the attack the release order of `pcg_sacrifice` excludes (`pcg_oracle`, `pcg_rush`):
  the coin must be fixed only after every share is bound.

The per-entry residuals are combined with independent weights `τ_e`; that step is
`ActiveFhe.fingerprint_forgery_le_one` (residual vector `e`, weights `ξ`, target `0`).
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

/-- An error only in the sacrifice product is rejected by every coin. -/
theorem sacrifice_value_only_error_never_accepted (t x x₂ y δ' : E) (hδ' : δ' ≠ F.zero) :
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

end PcgSacrifice
end Hfhss
