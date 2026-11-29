import Hfhss.DarkPouw

/-!
# Receiver re-randomisation of dealt product correlations (`ReceiverRerandomisation.lean`)

Models `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rerand.rs`. The dealer `d` deals 2-of-2 shares
(between `a` and `b`) of `X`, `Y`, `Z = F X Y + δ` (an honest dealer has `δ = 0`) and of their MACs. The pair
shifts by offsets `S`, `T` from its own seed:

`X' = X + S`, `Y' = Y + T`, `Z'_a = Z_a + F X_a T + F S Y_a + F S T`, `Z'_b = Z_b + F X_b T + F S Y_b`.

For any `F` that is additive in each argument (elementwise, matrix, Gram and triangular products are, entry by
entry):

- `rerand_product`: the shifted shares reconstruct `F X' Y' + δ`, with the **same** `δ`. A correct correlation
  stays correct, and a dealer's error survives unchanged, so the sacrifice that caught it still catches it.
- `rerand_mac`: with MAC shares `M_X`, `M_Y`, `M_Z` of `Δ X`, `Δ Y`, `Δ Z` and pair key shares `k_a + k_b = Δ`,
  the shifted MAC shares (`+ F M_X T + F S M_Y + k_p F S T`) reconstruct `Δ Z'` when `F` is homogeneous in its
  arguments (`Bihom`; elementwise and matrix products are).
- `rerand_sacrifice`: the sacrifice pair `(X_2, Z_2 = F X_2 Y + δ')`, shifted by `S_2` and the **same** `T` as the
  main triple (as `shift_sacrifice` does), reconstructs `F X_2' Y' + δ'`: its error is preserved too.
- `rerand_uniform`: `X ↦ X + S` is a bijection. That `X'` is then uniform given `d`'s view (because `S` is uniform
  and comes from a seed `d` does not hold) is the standard consequence; the probability statement is not formalised.
- `tooth_rerand_without_cross_constant`: dropping the constant `F S T` breaks the product relation.
-/

namespace Hfhss.ReceiverRerandomisation

open Lean.Grind

variable {R : Type} [CommRing R]

/-- Additivity of `F` in each argument. -/
structure Biadd (F : R → R → R) : Prop where
  left : ∀ x x' y, F (x + x') y = F x y + F x' y
  right : ∀ x y y', F x (y + y') = F x y + F x y'

theorem rerand_product (F : R → R → R) (hF : Biadd F) (xa xb ya yb za zb s t δ : R)
    (hz : za + zb = F (xa + xb) (ya + yb) + δ) :
    (za + F xa t + F s ya + F s t) + (zb + F xb t + F s yb)
      = F (xa + xb + s) (ya + yb + t) + δ := by
  have e1 : F (xa + xb + s) (ya + yb + t)
      = F (xa + xb) (ya + yb) + F (xa + xb) t + F s (ya + yb) + F s t := by
    rw [hF.left (xa + xb) s, hF.right (xa + xb) (ya + yb) t, hF.right s (ya + yb) t]; grind
  rw [e1, hF.left xa xb t, hF.right s ya yb]
  grind

/-- The sacrifice pair is shifted like the main triple, with offset `S_2` for `X_2` and the main triple's `T` for
    `Y` (`shift_sacrifice` in `rerand.rs` uses the pre-shift `X_2` and `Y`, then adds `S_2` to `X_2`). Its error `δ'`
    survives unchanged, so the sacrifice residual `t Z' - Z_2' - (t X' - X_2') Y'` keeps its value `t δ - δ'`. -/
theorem rerand_sacrifice (F : R → R → R) (hF : Biadd F) (x2a x2b ya yb z2a z2b s2 t δ' : R)
    (hz : z2a + z2b = F (x2a + x2b) (ya + yb) + δ') :
    (z2a + F x2a t + F s2 ya + F s2 t) + (z2b + F x2b t + F s2 yb)
      = F (x2a + x2b + s2) (ya + yb + t) + δ' :=
  rerand_product F hF x2a x2b ya yb z2a z2b s2 t δ' hz

/-- Homogeneity of `F` in each argument (scalars commute through elementwise and matrix products). -/
structure Bihom (F : R → R → R) : Prop where
  left : ∀ c x y, F (c * x) y = c * F x y
  right : ∀ c x y, F x (c * y) = c * F x y

theorem rerand_mac (F : R → R → R) (hF : Biadd F) (hh : Bihom F)
    (Δ ka kb xa xb ya yb za zb mxa mxb mya myb mza mzb s t : R)
    (hk : ka + kb = Δ)
    (hmx : mxa + mxb = Δ * (xa + xb)) (hmy : mya + myb = Δ * (ya + yb))
    (hmz : mza + mzb = Δ * (za + zb)) :
    (mza + F mxa t + F s mya + ka * F s t) + (mzb + F mxb t + F s myb + kb * F s t)
      = Δ * ((za + F xa t + F s ya + F s t) + (zb + F xb t + F s yb)) := by
  have hx : F mxa t + F mxb t = Δ * (F xa t + F xb t) := by
    rw [← hF.left, hmx, hh.left, hF.left]
  have hy : F s mya + F s myb = Δ * (F s ya + F s yb) := by
    rw [← hF.right, hmy, hh.right, hF.right]
  have hst : ka * F s t + kb * F s t = Δ * F s t := by rw [← hk]; grind
  grind

/-- The shift is a bijection with inverse `X' ↦ X' - S`. -/
theorem rerand_uniform (s : R) :
    Function.LeftInverse (fun x : R => x - s) (fun x => x + s) ∧
    Function.RightInverse (fun x : R => x - s) (fun x => x + s) := by
  constructor <;> intro x <;> grind

/-- **#tooth**: without the constant `F S T` (here `F = (·*·)` over `Int`, `X = Y = 0`, `S = T = 1`) the shifted
    shares reconstruct `0`, not `F X' Y' = 1`. -/
theorem tooth_rerand_without_cross_constant :
    let F : Int → Int → Int := (· * ·)
    let (xa, xb, ya, yb, s, t) : Int × Int × Int × Int × Int × Int := (0, 0, 0, 0, 1, 1)
    let za : Int := 0
    let zb : Int := 0
    (za + F xa t + F s ya) + (zb + F xb t + F s yb) ≠ F (xa + xb + s) (ya + yb + t) := by decide

/-- Elementwise products satisfy both hypotheses. -/
theorem mul_biadd_bihom : Biadd (R := R) (· * ·) ∧ Bihom (R := R) (· * ·) :=
  ⟨⟨fun _ _ _ => by grind, fun _ _ _ => by grind⟩, ⟨fun _ _ _ => by grind, fun _ _ _ => by grind⟩⟩

end Hfhss.ReceiverRerandomisation
