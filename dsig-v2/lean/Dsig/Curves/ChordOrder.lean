import Dsig.Curves.ChordAffine
import Dsig.Prelude.CountingGame

/-!
# Bounding the group by three translates of the generator

If nP is nonzero then 0, nP and -nP are distinct, since the cubic has no
root. Consequently the n multiples of G translated by 0, P and -P give
3n distinct points. The abscissa and one bit suffice to encode an affine
point, so this would exceed the bound 2p+1.
-/

namespace Dsig.Curves.Chord
open Dsig.Emit.P256 (invMod)
open Dsig.Bls12381 Dsig.Sidecar.Prime Model
set_option autoImplicit false
attribute [local instance] finInv

variable {p : Nat} [NeZero p] {E : Model (Fin p)}

def key : Pt (Fin p) → Fin (2*p+1)
  | .inf => ⟨2*p, by omega⟩
  | .aff x y => ⟨2*x.val + if y.val < (-y).val then 1 else 0, by split <;> omega⟩

theorem key_inj {P Q : E.Point} (h : key P.val = key Q.val) : P = Q := by
  apply Model.ext
  have hp := P.onCurve
  have hq := Q.onCurve
  have hh := congrArg Fin.val h
  cases he : P.val <;> cases hf : Q.val <;> rw [he, hf] at hh
  · simp only [key] at hh; split at hh <;> omega
  · simp only [key] at hh; split at hh <;> omega
  · rename_i x y u v
    rw [he] at hp
    rw [hf] at hq
    simp only [key] at hh
    have ex : x = u := Fin.ext (by split at hh <;> split at hh <;> omega)
    subst u
    by_cases e : y+v = 0
    · have ey : y = -v := by grind
      subst y
      have hn : - -v = v := by grind
      rw [hn] at hh
      have ev : (-v).val = v.val := by split at hh <;> split at hh <;> omega
      rw [Fin.ext ev]
    · rw [E.same_x hp hq e]

theorem distinct_neg {X : E.Point} (h : X ≠ 0) : X ≠ -X := by
  intro he
  have hs : X.val = Pt.neg X.val := congrArg Point.val he
  have hc := X.onCurve
  cases hx : X.val with
  | inf => exact h (Model.ext hx)
  | aff x y =>
    rw [hx, Pt.neg, Pt.aff.injEq] at hs
    rw [hx] at hc
    exact E.y_ne hc (E.cancel E.two (by grind))

theorem small_multiple {G : E.Point} {n : Nat} (hn : IsPrime n)
    (g : G ≠ 0) (hg : mul n G = 0) {i : Nat} (hi : i < n) (h : mul i G = 0) :
    i = 0 := by
  by_cases e : i = 0
  · exact e
  apply False.elim
  apply g
  have hi' := inv_mul hn (Nat.pos_of_ne_zero e) hi
  have he := mul_mod hg (i * invMod i n)
  rw [hi', mul_one, Nat.mul_comm, prod_mul, h, zero_mul] at he
  exact he

theorem distinct_multiples {G : E.Point} {n : Nat} (hn : IsPrime n)
    (g : G ≠ 0) (hg : mul n G = 0) {i j : Nat} (hi : i < n) (hj : j < n)
    (h : mul i G = mul j G) : i = j := by
  have aux : ∀ a b, a ≤ b → b < n → mul a G = mul b G → a = b := by
    intro a b hab hb he
    have hz : mul (b-a) G = 0 := by
      apply cancel_right (R := mul a G)
      rw [← sum_mul, Nat.sub_add_cancel hab, zero_add, he]
    have := small_multiple hn g hg (by omega) hz
    omega
  rcases Nat.le_total i j with hle|hle
  · exact aux _ _ hle hj h
  · exact (aux _ _ hle hi h.symm).symm

def offset (X : E.Point) (j : Nat) : E.Point :=
  if j = 0 then 0 else if j = 1 then X else -X

theorem offset_inj {n : Nat} {X : E.Point} (hx : mul n X ≠ 0)
    {i j : Nat} (hi : i < 3) (hj : j < 3) (h : mul n (offset X i) = mul n (offset X j)) :
    i = j := by
  have he := distinct_neg hx
  have hz : -mul n X ≠ 0 := fun e => hx (by rw [← neg_neg (mul n X), e, neg_zero])
  unfold offset at h
  split at h <;> split at h <;> try split at h
  all_goals try split at h
  all_goals simp only [zero_mul, mul_neg] at h
  all_goals first | omega | exact False.elim (hx h) | exact False.elim (hx h.symm)
                  | exact False.elim (hz h) | exact False.elim (hz h.symm)
                  | exact False.elim (he h) | exact False.elim (he h.symm)

theorem order {G : E.Point} {n : Nat} (hn : IsPrime n)
    (g : G ≠ 0) (hg : mul n G = 0) (bound : 2*p+1 < 3*n) (X : E.Point) :
    mul n X = 0 := by
  apply Classical.byContradiction
  intro hx
  let f := fun i : Fin (2*p+1+1) => mul (i.val/3) G + offset X (i.val%3)
  apply Dsig.Prelude.CountingGame.fin_not_injective (2*p+1) (fun i => key (f i).val)
  intro i j h
  have h' : f i = f j := key_inj h
  have hs := congrArg (mul n) h'
  have h0 : ∀ a, mul n (mul a G) = 0 := by
    intro a
    rw [← prod_mul, Nat.mul_comm, prod_mul, hg, zero_mul]
  simp only [f, mul_sum, h0, zero_add] at hs
  have hm := offset_inj hx (by omega) (by omega) hs
  unfold f at h'
  rw [hm] at h'
  have hd := distinct_multiples hn g hg (by omega) (by omega) (cancel_right h')
  apply Fin.ext
  omega

end Dsig.Curves.Chord
