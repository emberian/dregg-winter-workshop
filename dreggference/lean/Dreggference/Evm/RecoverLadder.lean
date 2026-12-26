-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RecoverJacobian
import Dreggference.Evm.RecoverJacobianLaw
import Dsig.Curves.ChordAffine

/-! # The two selectors in public key recovery

Jaune scans the same bits as the affine specification, with R first
and G second. The only table entry whose order matters in the proof
is the precomputed sum. -/
namespace Dreggference.Evm.TxSig.Coordinates
open Jaune Jaune.EllipticCurve Dsig.Curves.Chord Dsig.Curves.Secp256k1
open Dsig.Bls12381 (Pt)
open Dsig.Bls12381.Pt (aff inf)
open Dsig.Emit.P256 (Curve)
attribute [local instance] Dsig.Curves.Chord.finInv
local instance : NeZero curve.p := inferInstanceAs (NeZero p)
set_option autoImplicit false

abbrev XY := EllipticCurve K 0 7

def xy (P : XY) : Pt K := aff P.x P.y

private theorem low_bit (n j : Nat) :
    n.testBit j = !decide (n / 2^j % 2 = 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : n / 2^j % 2 = 0
  · simp [h]
  · simp [show n / 2^j % 2 = 1 by omega]

theorem joint_steps (E : Model K) (ha : E.a = 0) (R G : XY)
    (hr : E.On (xy R)) (hg : E.On (xy G)) (u v k : Nat) (hk : k ≤ 256) :
    ∃ (A : JacobianPoint K) (P : Pt K), E.On P ∧ Represents A P ∧
      secp256k1.jointMulLoop (putA R) (putA G)
        (Jacobian.add (Jacobian.ofAffine (putA R)) (Jacobian.ofAffine (putA G)))
        k (v / 2^(256-k)) (u / 2^(256-k)) = putJ A ∧
      curve.shamir 256 (toPt (xy G)) (toPt (xy R)) (curve.pointAdd (toPt (xy G)) (toPt (xy R)))
        u.testBit v.testBit k = toPt P := by
  have hc : E.a = Fin.ofNat curve.p curve.a := ha
  induction k with
  | zero =>
    exact ⟨Jacobian.infinity, inf, E.on_inf, represents_inf, put_infinity (m := p), rfl⟩
  | succ k ih =>
    obtain ⟨A, P, hP, hA, step, affStep⟩ := ih (by omega)
    have d := represents_double E ha hP hA
    have hd := E.plus_on hP hP
    have shift (n : Nat) : n / 2^(256-(k+1)) / 2 = n / 2^(256-k) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (256-(k+1)).succ = 256-k by omega]
    simp only [secp256k1.jointMulLoop, shift, step, Curve.shamir, affStep,
      show 256 - 1 - k = 256 - (k+1) by omega, low_bit]
    by_cases hv : v / 2^(256-(k+1)) % 2 = 0 <;>
      by_cases hu : u / 2^(256-(k+1)) % 2 = 0 <;>
      simp only [hv, hu, decide_true, decide_false, Bool.not_true, Bool.not_false,
        ↓reduceIte, Curve.shamirSel]
    · refine ⟨_, _, hd, d, put_double A, ?_⟩
      erw [pointAdd curve E hc P P]
      have nil (x : Dsig.Emit.P256.Point) : curve.pointAdd x none = x := by cases x <;> rfl
      exact nil (toPt (E.plus P P))
    · refine ⟨_, _, E.plus_on hd hg, represents_mixed E ha hd (q := G) hg d, ?_, ?_⟩
      · erw [put_double A]; exact put_mixedAdd _ G
      · erw [pointAdd curve E hc P P]
        exact pointAdd curve E hc (E.plus P P) (xy G)
    · refine ⟨_, _, E.plus_on hd hr, represents_mixed E ha hd (q := R) hr d, ?_, ?_⟩
      · erw [put_double A]; exact put_mixedAdd _ R
      · erw [pointAdd curve E hc P P]
        exact pointAdd curve E hc (E.plus P P) (xy R)
    · have both := represents_add E ha hr hg (represents_ofAffine E (q := R) hr)
        (represents_ofAffine E (q := G) hg)
      refine ⟨_, _, E.plus_on hd (E.plus_on hr hg),
        represents_add E ha hd (E.plus_on hr hg) d both, ?_, ?_⟩
      · erw [put_double A, put_ofAffine R, put_ofAffine G, put_jadd, put_jadd]
      · erw [pointAdd curve E hc P P, pointAdd curve E hc (xy G) (xy R), E.plus_comm hg hr, pointAdd curve E hc]
        rfl

#assert_std_axioms joint_steps
end Dreggference.Evm.TxSig.Coordinates
