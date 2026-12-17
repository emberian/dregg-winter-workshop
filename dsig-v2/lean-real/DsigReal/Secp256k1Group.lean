import DsigReal.Weierstrass
import Dsig.Curves.Secp256k1
import Dsig.Curves.Secp256k1Order

/-!
# `DsigReal.Secp256k1Group` — secp256k1's group-law step, reduced to the complete formulas

As `DsigReal.P256Group` for secp256k1: `Dsig.Curves.Secp256k1.GroupLaw` (signature verification
and key recovery) follows from `MsmSound curve formulas` (`groupLaw`), with every point killed by
`n` (`nsmul_n`) from `Dsig.Curves.Secp256k1Order` and `2 p + 1 < 3 n`.
-/

namespace DsigReal.Secp256k1Group

open Dsig.Emit.P256 DsigReal.Weierstrass WeierstrassCurve.Affine Dsig.Curves.Secp256k1

set_option exponentiation.threshold 512

instance : Fact (Nat.Prime curve.p) := ⟨Nat.prime_def.2 ⟨p_prime.1, p_prime.2⟩⟩

instance : (W curve).IsElliptic := ⟨isUnit_iff_ne_zero.2 (Δ_ne_zero curve (by decide +kernel))⟩

theorem n_natPrime : Nat.Prime n :=
  Nat.prime_def.2 ⟨Dsig.Curves.Secp256k1Order.n_prime.1, Dsig.Curves.Secp256k1Order.n_prime.2⟩

theorem g_onCurve : curve.onCurve gx gy = true := by decide +kernel

/-- The base point `G`. -/
def PG : (W curve).Point := ofAff gx gy g_onCurve

theorem toPt_PG : toPt curve PG = some (gx, gy) := toPt_ofAff _ _ _

theorem nsmul_PG : n • PG = 0 := by
  have h := shamir_eq 256 PG 0 (u1 := n) (u2 := 0) (by decide) (by decide)
  have hb : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
  rw [add_zero, toPt_PG, toPt_zero, hb, Dsig.Curves.Secp256k1Order.nG, zero_nsmul, add_zero] at h
  exact toPt_injective curve h.symm

/-- **Every point of secp256k1 is killed by `n`.** -/
theorem nsmul_n (X : (W curve).Point) : n • X = 0 :=
  nsmul_eq_zero (by decide) n_natPrime nsmul_PG (Point.some_ne_zero _) (by decide)
    (no_root (by decide) Dsig.Curves.Secp256k1Order.noRoot) X

/-- **The group-law step from the complete formulas**: verification's `R` and the recovered key. -/
theorem groupLaw (hM : MsmSound (C := curve) formulas) : GroupLaw := by
  intro ⟨q1, q2⟩ e r s yR he hQ hR hr1 hrn hs1 hsn hz
  obtain ⟨PQ, hPQ⟩ := exists_toPt hQ
  obtain ⟨PR, hPR⟩ := exists_toPt hR
  have hn256 : n < 2 ^ 256 := by decide
  have hrel := hM PG PQ PR _ _ _ e r s he (by omega) (by omega) toPt_PG hPQ hPR hz
  have hlt : ∀ k, k % n < 2 ^ 256 := fun k => Nat.lt_trans (Nat.mod_lt _ (by decide)) hn256
  refine ⟨?_, ?_⟩
  · rw [← toPt_PG, ← hPQ, pointAdd_toPt, shamir_eq 256 PG PQ (hlt _) (hlt _),
      sig_eq n_natPrime nsmul_n hs1 hsn hrel, hPR]
  · rw [← toPt_PG, ← hPR, pointAdd_toPt, shamir_eq 256 PG PR (hlt _) (hlt _),
      recover_eq n_natPrime nsmul_n hr1 hrn hrel, hPQ]

end DsigReal.Secp256k1Group
