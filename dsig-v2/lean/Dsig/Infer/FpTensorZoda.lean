import Dsig.Crypto.TensorZoda
import Dsig.Crypto.CoOuterLab71

/-! The rate-1/4 plan of `dsig_whir::fp_zoda`. These are bounds on
`zodaTotalErr` for uniform samples, including both axes and the field term.
They do not model the hash, Fiat-Shamir, or a complete QROM reduction. -/
namespace Dsig.Infer.FpTensorZoda

open Dsig.Category Dsig.Piop Dsig.ConcreteSecurity Dsig.Crypto.TensorZoda Dsig.Spine
open Dsig.Spine.ClaimBatch Dsig.Spine.Tiling Dsig.Crypto.RingSwitchSubfield
open Dsig.Crypto.CoOuterLab71 (ext5Card finToExt5 ext5ToFin finToExt5_ext5ToFin ext5ToFin_finToExt5)

set_option autoImplicit false
set_option exponentiation.threshold 1024

theorem challenge_space :
    (∀ e : Ext5, finToExt5 (ext5ToFin e) = e) ∧
    (∀ i : Fin ext5Card, ext5ToFin (finToExt5 i) = i) ∧
    ext5Card = p61 ^ 5 ∧ 2 ^ 304 < ext5Card :=
  ⟨finToExt5_ext5ToFin, ext5ToFin_finToExt5, rfl, by decide⟩

/-- Effective weights embed in the constant coefficient. Columns are the low bits. -/
def liftWeights (W : List Bool → List Bool → Fp61) (i j : List Bool) : Ext5 :=
  ⟨W i j, Fp61.zero, Fp61.zero, Fp61.zero, Fp61.zero⟩

theorem weight_check (W : List Bool → List Bool → Fp61) (rn rk : List Ext5) :
    zodaCheckLhs rn.length rk.length (liftWeights W) rn rk =
      zodaCheckRhs rn.length rk.length (liftWeights W) rn rk ∧
    zodaCheckLhs rn.length rk.length (liftWeights W) rn rk =
      mle (rk ++ rn) (flatMatrix rk.length (liftWeights W)) :=
  zoda_tensor_check_equals_mle_eval _ rn rk rfl rfl

/-- A message of length n has distance 3n + 1, and the radius is n. -/
theorem distance (n : Nat) : 3 * n < 4 * n - n + 1 := by omega

def error (r c s : Nat) : Frac :=
  zodaTotalErr (4 * 2^r) (2^r) s (4 * 2^c) (2^c) s r c ext5Card

private theorem axis (r s : Nat) :
    dasMissFrac (4 * 2^r) (2^r) s ≤ (⟨3, 4, by decide⟩ : Frac) ^ s := by
  simpa only [show 4 - 3 = 1 by decide, Nat.one_mul] using
    (dasMissFrac_scale (a := 3) (c := 4) (unit := 2^r) (s := s)
      (by decide) (Nat.pow_pos (by decide)) (by decide))

private theorem bound {r c : Nat} (hr : r ≤ 24) (hc : c ≤ 24) (s : Nat) :
    error r c s ≤
      (⟨3, 4, by decide⟩ : Frac) ^ s + (⟨3, 4, by decide⟩ : Frac) ^ s +
      Frac.ofDiv (2 ^ 30) ext5Card := by
  refine Frac.add_le_add (Frac.add_le_add (axis r s) (axis c s)) ?_
  have term {i j : Nat} (hi : i ≤ 24) (hj : j ≤ 24) :
      i * (2^j + 1) ≤ 24 * (2^24 + 1) :=
    Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hj) 1)
  simp only [Frac.ofDiv, show 0 < ext5Card by decide, ↓reduceDIte, Frac.le_def]
  exact Nat.mul_le_mul_right _ (by have := term hr hc; have := term hc hr; omega)

theorem das80 {r c : Nat} (hr : r ≤ 24) (hc : c ≤ 24) :
    error r c 196 ≤ Frac.twoNeg 80 := Frac.le_trans (bound hr hc _) (by decide)

theorem das128 {r c : Nat} (hr : r ≤ 24) (hc : c ≤ 24) :
    error r c 312 ≤ Frac.twoNeg 128 := Frac.le_trans (bound hr hc _) (by decide)

theorem qrom128_rbr {r c : Nat} (hr : r ≤ 24) (hc : c ≤ 24) :
    error r c 644 ≤ Frac.twoNeg 265 := Frac.le_trans (bound hr hc _) (by decide)

#assert_std_axioms challenge_space weight_check distance das80 das128 qrom128_rbr

end Dsig.Infer.FpTensorZoda
