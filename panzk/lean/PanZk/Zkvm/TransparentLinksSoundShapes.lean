import PanZk.Zkvm.TransparentLinksSound
import PanZk.Zkvm.TransparentSheetpanEmit

/-! # The emitted pointer-link shapes are of the consumers' shape

The three shapes `TransparentSheetpanEmit` lowers to Sheetpan rows (the cycle's two codeword lookups
and the step's canopy lookup) have one indexed part, one host and separate batches, `Link.ok` accepts
them, and their chunk widths are non-increasing: they satisfy the hypotheses of
`TransparentLinksSound.verify_refines` and `TransparentLinksSound.shapeOf_valid`. -/

namespace PanZk.Zkvm.TransparentLinksSoundShapes

open PanZk.Zkvm.TransparentLinks PanZk.Zkvm.TransparentLinksSound PanZk.Zkvm.TransparentSheetpanEmit

theorem tuple_13_7_one : OneShape (tupleLink 27 13 7 [5, 4, 4])
    ((tupleLink 27 13 7 [5, 4, 4]).parts.headD default) ((tupleLink 27 13 7 [5, 4, 4]).hosts.headD default) :=
  ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

theorem tuple_13_7_desc : (tupleLink 27 13 7 [5, 4, 4]).widths.Pairwise fun a b => b ≤ a := by decide

theorem tuple_14_8_one : OneShape (tupleLink 28 14 8 [4, 4, 3, 3])
    ((tupleLink 28 14 8 [4, 4, 3, 3]).parts.headD default) ((tupleLink 28 14 8 [4, 4, 3, 3]).hosts.headD default) :=
  ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

theorem tuple_14_8_desc : (tupleLink 28 14 8 [4, 4, 3, 3]).widths.Pairwise fun a b => b ≤ a := by decide

theorem canopy_one : OneShape canopyLink (canopyLink.parts.headD default) (canopyLink.hosts.headD default) :=
  ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

theorem canopy_desc : canopyLink.widths.Pairwise fun a b => b ≤ a := by decide

/-- Every emitted shape is of the consumers' shape with non-increasing chunk widths. -/
theorem shapes_one : ∀ x ∈ shapes, OneShape x.2 (x.2.parts.headD default) (x.2.hosts.headD default) ∧
    x.2.widths.Pairwise fun a b => b ≤ a := by
  intro x hx
  simp only [shapes, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨tuple_13_7_one, tuple_13_7_desc⟩
  · exact ⟨tuple_14_8_one, tuple_14_8_desc⟩
  · exact ⟨canopy_one, canopy_desc⟩

#assert_std_axioms shapes_one

end PanZk.Zkvm.TransparentLinksSoundShapes
