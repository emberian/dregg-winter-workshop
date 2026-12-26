import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms

/-!
# The symbols an opening leaves out

The native-field opening (`crates/dsig-sidecar/src/basefold.rs`, `verify`) does not carry two kinds of
symbols that its checks determine:

* the mask symbol of a queried leaf of the first tree. The fold check says `fold i + β R i = g i` at each
  query `i`, with `fold i` the fold of the leaf's opened fiber and `g i` the folded codeword there, which the
  clear coefficients or the next round's opened fiber give;
* from the second later round on, the symbols of an opened fiber at the positions the queries reach, which
  the previous round's folds must equal.

A verifier that is sent them checks the equations and the Merkle paths of the leaves. One that is not
computes them and checks the paths. Both accept the same openings: `masks_iff` for the first, when `β ≠ 0`
(the verifier refuses `β = 0`), and `fibers_iff` for the second. `paths` stands for the check of all the
leaves of a tree against its root, of which nothing is assumed.
-/

namespace Dsig.Sidecar.DerivedSymbols

open Dsig.Piop CommRingOps

variable {F ι : Type}

/-- The mask symbol that the fold check leaves for a leaf whose fiber folds to `fold`. -/
def maskOf [LawfulField F] (β fold g : F) : F := mul (sub g fold) (LawfulField.inv β)

/-- The fold check has one solution in the mask symbol. -/
theorem maskOf_iff [LawfulField F] {β : F} (hβ : β ≠ zero) (fold g R : F) :
    add fold (mul β R) = g ↔ R = maskOf β fold g := by
  have key : mul β (maskOf β fold g) = sub g fold := by
    rw [maskOf, LawfulCommRing.mul_comm (sub g fold), ← LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel β hβ,
      LawfulCommRing.one_mul]
  constructor
  · intro h
    refine LawfulIntegralDomain.mul_left_cancel hβ (LawfulCommRing.add_left_cancel (a := fold) ?_)
    rw [h, key, LawfulCommRing.add_sub_cancel_left]
  · rintro rfl
    rw [key, LawfulCommRing.add_sub_cancel_left]

/-- Some mask symbols meet the fold check at every query and the first tree's paths, exactly when the
derived ones meet the paths. -/
theorem masks_iff [LawfulField F] {β : F} (hβ : β ≠ zero) (fold g : ι → F) (paths : (ι → F) → Prop) :
    (∃ R, (∀ i, add (fold i) (mul β (R i)) = g i) ∧ paths R) ↔ paths fun i => maskOf β (fold i) (g i) := by
  constructor
  · rintro ⟨R, h, hp⟩
    have : R = fun i => maskOf β (fold i) (g i) := funext fun i => (maskOf_iff hβ _ _ _).mp (h i)
    exact this ▸ hp
  · exact fun hp => ⟨_, fun i => (maskOf_iff hβ _ _ _).mpr rfl, hp⟩

/-- A round's fibers in full, with the previous round's folds `v` where the queries reach and the symbols
`sent` elsewhere. -/
def placed (reached : ι → Bool) (v sent : ι → F) (p : ι) : F := if reached p then v p else sent p

/-- Some fibers with the symbols `sent` where no query reaches hold the previous folds where one does and
meet the round's paths, exactly when the fibers put together from both meet the paths. -/
theorem fibers_iff (reached : ι → Bool) (v sent : ι → F) (paths : (ι → F) → Prop) :
    (∃ fibers : ι → F, (∀ p, reached p = false → fibers p = sent p) ∧ (∀ p, reached p = true → fibers p = v p) ∧ paths fibers)
      ↔ paths (placed reached v sent) := by
  constructor
  · rintro ⟨fibers, hs, hv, hp⟩
    have : fibers = placed reached v sent := by
      funext p
      cases h : reached p
      · simp [placed, h, hs p h]
      · simp [placed, h, hv p h]
    exact this ▸ hp
  · exact fun hp => ⟨_, fun p h => by simp [placed, h], fun p h => by simp [placed, h], hp⟩


#assert_std_axioms maskOf_iff masks_iff fibers_iff

end Dsig.Sidecar.DerivedSymbols
