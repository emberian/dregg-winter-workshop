import Dsig.Curves.ChordOrder
import Dsig.Curves.ChordShamir
import Dsig.Curves.ChordMsm

/-!
# From the projective relation to the two affine ECDSA evaluations

Shamir's ladder at the certified generator order supplies the group-order
argument. The two scalar equations then follow by inverting s and r.
-/
namespace Dsig.Curves.Chord
open Dsig.Emit.P256 Dsig.Curves.Weierstrass Dsig.Sidecar.Prime Model Projective
set_option autoImplicit false
attribute [local instance] finInv

section
variable {p : Nat} [NeZero p] {E : Model (Fin p)} {n : Nat}

theorem verify_eq (hn : IsPrime n) (all : ∀ X : E.Point, mul n X = 0)
    {G Q R : E.Point} {e r s : Nat} (hs : 1 ≤ s) (hsn : s < n)
    (h : mul e G + mul r Q = mul s R) :
    mul (e * invMod s n % n) G + mul (r * invMod s n % n) Q = R := by
  rw [mul_mod (all G), mul_mod (all Q), Nat.mul_comm e, Nat.mul_comm r, prod_mul, prod_mul,
    ← mul_sum, h, ← prod_mul, Nat.mul_comm, ← mul_mod (all R), inv_mul hn hs hsn, mul_one]

theorem recover_eq (hn : IsPrime n) (all : ∀ X : E.Point, mul n X = 0)
    {G Q R : E.Point} {e r s : Nat} (hr : 1 ≤ r) (hrn : r < n)
    (h : mul e G + mul r Q = mul s R) :
    mul ((n - e * invMod r n % n) % n) G + mul (s * invMod r n % n) R = Q := by
  have he := congrArg (mul (invMod r n)) h
  rw [mul_sum, ← prod_mul, ← prod_mul, ← prod_mul, Nat.mul_comm _ e, Nat.mul_comm _ r,
    Nat.mul_comm _ s, ← mul_mod (all Q), inv_mul hn hr hrn, mul_one, ← mul_mod (all G)] at he
  rw [mul_mod (all G), mul_mod (all R), ← he, ← assoc, ← sum_mul,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hn.two_le))),
    all G, zero_add]

end

theorem both (C : Curve) [NeZero C.p] (E : Model (Fin C.p))
    (ha : E.a = Fin.ofNat C.p C.a) (hb : E.b = Fin.ofNat C.p C.b)
    (F : Formulas C.p) (hl : Law E F)
    (hn : IsPrime C.n) (hlt : C.n < 2^256) (bound : 2*C.p+1 < 3*C.n)
    (gen : C.onCurve C.gx C.gy = true)
    (cert : C.shamir 256 (some (C.gx,C.gy)) none (some (C.gx,C.gy))
      C.n.testBit (fun _ => false) 256 = none)
    (q : Nat × Nat) (e r s y : Nat) (he : e < 2^256)
    (hq : C.onCurve q.1 q.2 = true) (ht : C.onCurve r y = true)
    (hr : 1 ≤ r) (hrn : r < C.n) (hs : 1 ≤ s) (hsn : s < C.n)
    (hz : (msm3 F (C.gx,C.gy) q (r,y) e r s).Z = 0) :
    C.shamir 256 (some (C.gx,C.gy)) (some q) (C.pointAdd (some (C.gx,C.gy)) (some q))
      (e*invMod s C.n % C.n).testBit (r*invMod s C.n % C.n).testBit 256 = some (r,y) ∧
    C.shamir 256 (some (C.gx,C.gy)) (some (r,y)) (C.pointAdd (some (C.gx,C.gy)) (some (r,y)))
      ((C.n-e*invMod r C.n % C.n)%C.n).testBit (s*invMod r C.n % C.n).testBit 256 = some q := by
  obtain ⟨G,hG⟩ := of_onCurve C E ha hb gen
  obtain ⟨Q,hQ⟩ := of_onCurve C E ha hb hq
  obtain ⟨R,hR⟩ := of_onCurve C E ha hb ht
  have h0 : G ≠ 0 := by intro heq; rw [heq] at hG; cases hG
  have hg : mul C.n G = 0 := by
    have h := shamir C E ha 256 G 0 hlt (v := 0) (by decide)
    have hbit : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
    have ho : toPt (0 : E.Point).val = none := rfl
    rw [add_zero, hG, ho, hbit, cert, mul_zero, add_zero] at h
    exact Model.ext (toPt_inj (h.symm.trans ho.symm))
  have hall := order hn h0 hg bound
  have hrel := msm_sound hl G Q R hG hQ hR he (Nat.lt_trans hrn hlt) (Nat.lt_trans hsn hlt) hz
  have hmod : ∀ k, k % C.n < 2^256 :=
    fun k => Nat.lt_trans (Nat.mod_lt k (Nat.lt_of_lt_of_le (by decide) hn.two_le)) hlt
  constructor
  · rw [← hG, ← hQ, add_toPt C E ha, shamir C E ha 256 G Q (hmod _) (hmod _),
      verify_eq hn hall hs hsn hrel, hR]
  · rw [← hG, ← hR, add_toPt C E ha, shamir C E ha 256 G R (hmod _) (hmod _),
      recover_eq hn hall hr hrn hrel, hQ]

end Dsig.Curves.Chord
