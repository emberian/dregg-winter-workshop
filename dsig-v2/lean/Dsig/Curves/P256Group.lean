import Dsig.Curves.ChordEcdsa
import Dsig.Curves.ChordRoots
import Dsig.Curves.P256
import Dsig.Curves.P256Order

/-! # P-256 complete formulas and the affine group-law step -/
namespace Dsig.Curves.P256Group

open Dsig.Emit.P256 Dsig.Curves.P256 Dsig.Curves.Chord
open Dsig.Curves.Chord.Projective (Law eq3 scale xy rcb)
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000
attribute [local instance] finInv
local instance : NeZero p256.p := inferInstanceAs (NeZero p)

def model : Model K where
  a := -3
  b := bK
  field := field p_prime
  two := by decide
  noRoot := by
    have ha : (-3 : K) = Fin.ofNat p p256.a := by decide
    rw [ha]
    exact noRoot (C := p256) p_prime (by decide) P256Order.noRoot

/-- The actual addition and doubling programs realize the complete law. -/
theorem complete : Law model formulas where
  add_eq P Q := by
    apply eq3 <;> simp only [formulas, add, model, rcb] <;> grind
  dbl_scale k P := by
    apply eq3 <;> simp only [formulas, dbl, scale] <;> grind
  dbl_inf := by decide +kernel
  dbl_xy x y h := by
    simp only [model] at h
    apply eq3 <;> simp only [formulas, dbl, xy, model, rcb] <;> grind

theorem groupLaw : GroupLaw := by
  intro Q e r s yR he hQ hR hr hrn hs hsn hz
  exact (both p256 model (by decide +kernel) rfl formulas complete P256Order.n_prime
    (by decide) (by decide) (by decide +kernel) P256Order.nG Q e r s yR he hQ hR hr hrn hs hsn hz).1

/-- With e = 1, Q = R = G, r = x(G) and s = r + 1, the actual 3-MSM ends at infinity.
Both input points are finite and both scalars are in range. -/
theorem generator_relation :
    Weierstrass.RelY p256 formulas (p256.gx,p256.gy) 1 p256.gx (p256.gx+1) p256.gy := by
  unfold Weierstrass.RelY
  exact ⟨by decide, by decide +kernel, by decide +kernel, by decide, by decide, by decide,
    by decide, by decide +kernel⟩

/-- Both ordinates are on the curve. Only the chosen one gives a zero Z. -/
theorem reflected_rejected : p256.onCurve p256.gx (p-p256.gy) = true ∧
    (msm3 (p256.gx,p256.gy) (p256.gx,p-p256.gy) 1 p256.gx (p256.gx+1)).Z ≠ 0 := by
  have ht : p256.onCurve p256.gx (p-p256.gy) = true := by decide +kernel
  refine ⟨ht, fun hz => ?_⟩
  obtain ⟨he,hq,hr,hr1,hrn,hs1,hsn,hz'⟩ := generator_relation
  have h1 := groupLaw (p256.gx,p256.gy) 1 p256.gx (p256.gx+1) p256.gy he hq hr hr1 hrn hs1 hsn hz'
  have h2 := groupLaw (p256.gx,p256.gy) 1 p256.gx (p256.gx+1) (p-p256.gy) he hq ht hr1 hrn hs1 hsn hz
  exact (by decide : p256.gy ≠ p-p256.gy) (congrArg Prod.snd (Option.some.inj (h1.symm.trans h2)))

end Dsig.Curves.P256Group
