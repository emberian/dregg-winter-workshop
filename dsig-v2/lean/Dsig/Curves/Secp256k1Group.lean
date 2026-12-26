import Dsig.Curves.ChordEcdsa
import Dsig.Curves.ChordSecp

/-! # secp256k1 complete formulas and the affine group-law step -/
namespace Dsig.Curves.Secp256k1Group

open Dsig.Emit.P256 Dsig.Curves.Secp256k1 Dsig.Curves.Chord
open Dsig.Curves.Chord.Projective (Law eq3 scale xy rcb)
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000
attribute [local instance] finInv
local instance : NeZero curve.p := inferInstanceAs (NeZero p)

theorem b3_eq : b3 = 3*(7 : K) := by decide

/-- The actual addition and doubling programs realize the complete law. -/
theorem complete : Law secp formulas where
  add_eq P Q := by
    apply eq3 <;> simp only [formulas, add, secp, rcb, b3_eq] <;> grind
  dbl_scale k P := by
    apply eq3 <;> simp only [formulas, dbl, scale] <;> grind
  dbl_inf := by decide +kernel
  dbl_xy x y h := by
    simp only [secp] at h
    apply eq3 <;> simp only [formulas, dbl, xy, secp, rcb, b3_eq] <;> grind

theorem groupLaw : GroupLaw := by
  intro Q e r s yR he hQ hR hr hrn hs hsn hz
  exact both curve secp (by rfl) rfl formulas complete Secp256k1Order.n_prime
    (by decide) (by decide) (by decide +kernel) Secp256k1Order.nG Q e r s yR he hQ hR hr hrn hs hsn hz

/-- With e = 1, Q = R = G, r = x(G) and s = r + 1, the actual 3-MSM ends at infinity.
Both input points are finite and both scalars are in range. -/
theorem generator_relation :
    Weierstrass.RelY curve formulas (gx,gy) 1 gx (gx+1) gy := by
  unfold Weierstrass.RelY
  exact ⟨by decide, by decide +kernel, by decide +kernel, by decide, by decide, by decide,
    by decide, by decide +kernel⟩

/-- Both ordinates are on the curve. Only the chosen one gives a zero Z. -/
theorem reflected_rejected : curve.onCurve gx (p-gy) = true ∧
    (msm3 (gx,gy) (gx,p-gy) 1 gx (gx+1)).Z ≠ 0 := by
  have ht : curve.onCurve gx (p-gy) = true := by decide +kernel
  refine ⟨ht, fun hz => ?_⟩
  obtain ⟨he,hq,hr,hr1,hrn,hs1,hsn,hz'⟩ := generator_relation
  have h1 := (groupLaw (gx,gy) 1 gx (gx+1) gy he hq hr hr1 hrn hs1 hsn hz').1
  have h2 := (groupLaw (gx,gy) 1 gx (gx+1) (p-gy) he hq ht hr1 hrn hs1 hsn hz).1
  exact (by decide : gy ≠ p-gy) (congrArg Prod.snd (Option.some.inj (h1.symm.trans h2)))

end Dsig.Curves.Secp256k1Group
