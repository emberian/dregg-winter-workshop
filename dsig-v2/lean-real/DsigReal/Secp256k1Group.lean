import DsigReal.WeierstrassMsm
import DsigReal.CompleteA0
import Dsig.Curves.Secp256k1
import Dsig.Curves.Secp256k1Order

/-!
# `DsigReal.Secp256k1Group` — secp256k1's group-law step

As `DsigReal.P256Group` for secp256k1: `Dsig.Curves.Secp256k1.GroupLaw` (signature verification
and key recovery) is proved (`groupLaw`). `Dsig.Curves.Secp256k1.add`, `dbl` read over `ZMod p`
are Renes–Costello–Batina's Algorithms 7 and 9 with `b3 = 3 · 7` (`add_eq`, `dbl_eq`), which satisfy
`DsigReal.Complete.Law` for `a = 0` (`law0`), so their 3-MSM is sound (`msmSound`); every point is
killed by `n` (`nsmul_n`) from `Dsig.Curves.Secp256k1Order` and `2 p + 1 < 3 n`.
-/

namespace DsigReal.Secp256k1Group

open Dsig.Emit.P256 DsigReal.Weierstrass DsigReal.Complete WeierstrassCurve.Affine
  Dsig.Curves.Secp256k1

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

theorem hq : p = curve.p := rfl

theorem noRoot (x : ZMod curve.p) : x ^ 3 + curve.a * x + curve.b ≠ 0 :=
  no_root (by decide) Dsig.Curves.Secp256k1Order.noRoot x

theorem a₄_eq : (W curve).a₄ = 0 := Nat.cast_zero

theorem fc_b3 : fc curve b3 = 3 * (W curve).a₆ := by
  rw [b3, fc_ofNat hq]
  show ((21 : ℕ) : ZMod curve.p) = 3 * ((7 : ℕ) : ZMod curve.p)
  push_cast
  norm_num

/-- `Dsig.Curves.Secp256k1.add` read over `ZMod p` is RCB16 Algorithm 7 with `b3 = 3 · 7`. -/
theorem add_eq (A B : P3) :
    pt curve (add A B) = DsigReal.Complete.add0 (3 * (W curve).a₆) (pt curve A) (pt curve B) := by
  ext <;> simp only [add, DsigReal.Complete.add0, pt, fc_add hq, fc_mul hq, fc_sub hq, fc_b3]

/-- `Dsig.Curves.Secp256k1.dbl` read over `ZMod p` is RCB16 Algorithm 9 with `b3 = 3 · 7`. -/
theorem dbl_eq (A : P3) :
    pt curve (dbl A) = DsigReal.Complete.dbl0 (3 * (W curve).a₆) (pt curve A) := by
  ext <;> simp only [dbl, DsigReal.Complete.dbl0, pt, fc_add hq, fc_mul hq, fc_sub hq, fc_b3]

/-- **secp256k1's complete-formula 3-MSM is sound**: for curve points `G`, `Q`, `R` and scalars
below `2^256`, `Z = 0` at the end of `msm3 formulas` gives `e G + r Q = s R` in Mathlib's group. -/
theorem msmSound : MsmSound (C := curve) formulas :=
  msmSound_of_law hq (by decide) noRoot formulas
    (by rw [a₄_eq]; exact DsigReal.Complete.law0 _) add_eq dbl_eq

/-- **The group-law step**: `Z = 0` at the end of the complete formulas' `e G + r Q - s R` gives
verification's `R` and the recovered key by the affine double-and-add. -/
theorem groupLaw : GroupLaw := by
  have hM := msmSound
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
