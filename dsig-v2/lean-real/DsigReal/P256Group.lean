import DsigReal.WeierstrassMsm
import DsigReal.CompleteM3
import Dsig.Curves.P256
import Dsig.Curves.P256Order

/-!
# `DsigReal.P256Group` — P-256's group-law step

`Dsig.Curves.P256.GroupLaw` is the hypothesis under which the P-256 sidecar circuit's conclusion
(`Rel`) gives FIPS 186-5 verification. Here it is proved (`groupLaw`). The complete formulas
`Dsig.Curves.P256.add`, `dbl`, read over `ZMod p`, are Renes–Costello–Batina's Algorithms 4 and 6
(`add_eq`, `dbl_eq`), which satisfy `DsigReal.Complete.Law` for `a = -3` (`lawM3`); with no root
of `x³ - 3 x + b` that makes their 3-MSM sound (`msmSound`, by `msmSound_of_law`). The affine model
is Mathlib's group (`DsigReal.Weierstrass`), and every point is killed by `n` (`nsmul_n`), from
`n` prime, `n G = O` and no root of `x³ - 3 x + b` (`Dsig.Curves.P256Order`, by the kernel) and
`2 p + 1 < 3 n`.
-/

namespace DsigReal.P256Group

open Dsig.Emit.P256 DsigReal.Weierstrass DsigReal.Complete WeierstrassCurve.Affine

set_option exponentiation.threshold 512

theorem p_isPrime : Dsig.Sidecar.Prime.IsPrime p256.p := Dsig.Curves.P256.p_eq ▸ Dsig.Curves.P256.p_prime

instance : Fact (Nat.Prime p256.p) := ⟨Nat.prime_def.2 ⟨p_isPrime.1, p_isPrime.2⟩⟩

instance : (W p256).IsElliptic := ⟨isUnit_iff_ne_zero.2 (Δ_ne_zero p256 (by decide +kernel))⟩

theorem n_prime : Nat.Prime p256N :=
  Nat.prime_def.2 ⟨Dsig.Curves.P256Order.n_prime.1, Dsig.Curves.P256Order.n_prime.2⟩

theorem g_onCurve : p256.onCurve p256.gx p256.gy = true := by decide +kernel

/-- The base point `G`. -/
def PG : (W p256).Point := ofAff p256.gx p256.gy g_onCurve

theorem toPt_PG : toPt p256 PG = some (p256.gx, p256.gy) := toPt_ofAff _ _ _

theorem nsmul_PG : p256N • PG = 0 := by
  have h := shamir_eq 256 PG 0 (u1 := p256N) (u2 := 0) (by decide) (by decide)
  have hb : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
  rw [add_zero, toPt_PG, toPt_zero, hb, Dsig.Curves.P256Order.nG, zero_nsmul, add_zero] at h
  exact toPt_injective p256 h.symm

/-- **Every point of P-256 is killed by `n`.** -/
theorem nsmul_n (X : (W p256).Point) : p256N • X = 0 :=
  nsmul_eq_zero (by decide) n_prime nsmul_PG (Point.some_ne_zero _) (by decide)
    (no_root (by decide) Dsig.Curves.P256Order.noRoot) X

theorem hq : Dsig.Curves.P256.p = p256.p := Dsig.Curves.P256.p_eq.symm

theorem noRoot (x : ZMod p256.p) : x ^ 3 + p256.a * x + p256.b ≠ 0 :=
  no_root (by decide) Dsig.Curves.P256Order.noRoot x

theorem a₄_eq : (W p256).a₄ = -3 := by
  show ((p256P - 3 : ℕ) : ZMod p256P) = -3
  rw [Nat.cast_sub (by decide : 3 ≤ p256P), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]

theorem fc_bK : fc p256 Dsig.Curves.P256.bK = (W p256).a₆ := fc_ofNat hq _

/-- `Dsig.Curves.P256.add` read over `ZMod p` is RCB16 Algorithm 4 with P-256's `b`. -/
theorem add_eq (A B : Dsig.Curves.P256.P3) :
    pt p256 (Dsig.Curves.P256.add A B) = DsigReal.Complete.addM3 (W p256).a₆ (pt p256 A) (pt p256 B) := by
  ext <;> simp only [Dsig.Curves.P256.add, DsigReal.Complete.addM3, pt, fc_add hq, fc_mul hq,
    fc_sub hq, fc_bK]

/-- `Dsig.Curves.P256.dbl` read over `ZMod p` is RCB16 Algorithm 6 with P-256's `b`. -/
theorem dbl_eq (A : Dsig.Curves.P256.P3) :
    pt p256 (Dsig.Curves.P256.dbl A) = DsigReal.Complete.dblM3 (W p256).a₆ (pt p256 A) := by
  ext <;> simp only [Dsig.Curves.P256.dbl, DsigReal.Complete.dblM3, pt, fc_add hq, fc_mul hq,
    fc_sub hq, fc_bK]

/-- **P-256's complete-formula 3-MSM is sound**: for curve points `G`, `Q`, `R` and scalars below
`2^256`, `Z = 0` at the end of `msm3 formulas` gives `e G + r Q = s R` in Mathlib's group. -/
theorem msmSound : MsmSound (C := p256) Dsig.Curves.P256.formulas :=
  msmSound_of_law hq (by decide) noRoot Dsig.Curves.P256.formulas
    (by rw [a₄_eq]; exact DsigReal.Complete.lawM3 _) add_eq dbl_eq

/-- **The group-law step**: `Z = 0` at the end of the complete formulas' `e G + r Q - s R` gives
`s⁻¹ (e G + r Q) = R` by the affine double-and-add. -/
theorem groupLaw : Dsig.Curves.P256.GroupLaw := by
  have hM := msmSound
  intro ⟨q1, q2⟩ e r s yR he hQ hR hr1 hrn hs1 hsn hz
  obtain ⟨PQ, hPQ⟩ := exists_toPt hQ
  obtain ⟨PR, hPR⟩ := exists_toPt hR
  have hn256 : p256N < 2 ^ 256 := by decide
  have hnn : Dsig.Curves.P256.n = p256N := rfl
  have hrel := hM PG PQ PR _ _ _ e r s he (by omega) (by omega) toPt_PG hPQ hPR hz
  have hS := sig_eq n_prime nsmul_n hs1 hsn hrel
  rw [← toPt_PG, ← hPQ, pointAdd_toPt, shamir_eq 256 PG PQ (Nat.lt_trans (Nat.mod_lt _ (by decide))
    hn256) (Nat.lt_trans (Nat.mod_lt _ (by decide)) hn256), hS, hPR]

end DsigReal.P256Group
