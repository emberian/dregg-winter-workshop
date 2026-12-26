import Dsig.Curves.ChordScalar
import Dsig.Curves.OrderCert

/-! # Reading the affine specification over Fin p -/

namespace Dsig.Curves.Chord

open Lean.Grind Dsig.Bls12381 Dsig.Emit.P256 Dsig.Sidecar.Prime
set_option autoImplicit false

theorem inv_mul {p x : Nat} (hp : IsPrime p) (h1 : 0 < x) (hx : x < p) :
    x * invMod x p % p = 1 := by
  have h2 := hp.two_le
  apply invMod_spec (i := x^(p-2)) h2
  rw [← Nat.pow_succ', show (p-2).succ = p-1 by omega]
  exact hp.fermat (fun h => Nat.not_le_of_lt hx (Nat.le_of_dvd h1 h))

@[instance_reducible] def finInv (p : Nat) [NeZero p] : FieldInv (Fin p) :=
  ⟨fun x => Fin.ofNat p (invMod x.val p)⟩
attribute [local instance] finInv

theorem field {p : Nat} [NeZero p] (hp : IsPrime p) : InvLaw (Fin p) := by
  have one : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp.two_le
  constructor
  · intro e
    rw [← e] at one
    exact Nat.zero_ne_one one
  · intro x hx
    have hn : 0 < x.val := Nat.pos_of_ne_zero fun e => hx (Fin.ext e)
    apply Fin.ext
    rw [one, Fin.val_mul]
    change x.val * (invMod x.val p % p) % p = 1
    rw [Nat.mul_mod_mod, inv_mul hp hn x.isLt]

def toPt {p : Nat} : Pt (Fin p) → Dsig.Emit.P256.Point
  | .inf => none
  | .aff x y => some (x.val, y.val)

theorem toPt_inj {p : Nat} {P Q : Pt (Fin p)} (h : toPt P = toPt Q) : P = Q := by
  cases P <;> cases Q <;> simp only [toPt, Option.some.injEq, Prod.mk.injEq] at h
  · rfl
  · contradiction
  · contradiction
  · rw [Fin.ext h.1, Fin.ext h.2]

section
variable (C : Curve) [NeZero C.p]

omit [NeZero C.p] in
theorem val_sub (x y : Fin C.p) : C.subP x.val y.val = (x-y).val := by
  unfold Curve.subP
  rw [Nat.mod_eq_of_lt y.isLt, Fin.sub_def]
  dsimp
  congr 1
  omega

omit [NeZero C.p] in
theorem val_mul (x y : Fin C.p) : C.mulP x.val y.val = (x*y).val := rfl

theorem val_inv (x : Fin C.p) (y : Nat) :
    C.mulP y (invMod x.val C.p) = (Fin.ofNat C.p y * FieldInv.inv x).val :=
  Nat.mul_mod _ _ _

theorem val_third (x y u m : Fin C.p) :
    some (C.lineThird m.val x.val y.val u.val) = toPt (Model.third x y u m) := by
  simp only [Curve.lineThird, val_mul, val_sub, Model.third, toPt]

theorem pointAdd (E : Model (Fin C.p)) (ha : E.a = Fin.ofNat C.p C.a)
    (P Q : Pt (Fin C.p)) : C.pointAdd (toPt P) (toPt Q) = toPt (E.plus P Q) := by
  cases P with
  | inf => rfl
  | aff x y =>
    cases Q with
    | inf => rfl
    | aff u v =>
      rw [toPt, toPt, Curve.pointAdd, Model.plus]
      dsimp only
      have ex : (x.val = u.val) = (x = u) :=
        propext ⟨Fin.ext, congrArg Fin.val⟩
      have ey : ((y.val+v.val)%C.p = 0) = (y+v = 0) :=
        propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [ex, ey]
      split
      · split
        · rfl
        · have e2 : C.mulP 2 y.val = (2*y).val := by
            change 2 * y.val % C.p = (2 % C.p) * y.val % C.p
            rw [Nat.mod_mul_mod]
          have e3 : Fin.ofNat C.p ((3 * C.mulP x.val x.val + C.a) % C.p) =
              3*(x*x)+E.a := by
            rw [ha]
            apply Fin.ext
            have h3 : (3 : Fin C.p).val = 3 % C.p := rfl
            simp [Fin.ofNat, Curve.mulP, Fin.val_mul, Fin.val_add, h3, Nat.add_mod, Nat.mul_mod]
          rw [e2, val_inv, e3, val_third]
      · rw [val_sub, val_sub, val_inv, Fin.ofNat_val_eq_self, val_third]

theorem of_onCurve (E : Model (Fin C.p)) (ha : E.a = Fin.ofNat C.p C.a)
    (hb : E.b = Fin.ofNat C.p C.b) {x y : Nat} (h : C.onCurve x y = true) :
    ∃ P : E.Point, toPt P.val = some (x,y) := by
  simp only [Curve.onCurve, decide_eq_true_eq] at h
  obtain ⟨hx, hy, he⟩ := h
  refine ⟨⟨.aff ⟨x,hx⟩ ⟨y,hy⟩, ?_⟩, rfl⟩
  rw [Model.On, ha, hb]
  apply Fin.ext
  simp only [Curve.mulP] at he
  simp only [Fin.val_mul, Fin.val_add, Fin.ofNat]
  rw [he]
  simp [Nat.add_mod, Nat.mul_mod]

end
end Dsig.Curves.Chord
