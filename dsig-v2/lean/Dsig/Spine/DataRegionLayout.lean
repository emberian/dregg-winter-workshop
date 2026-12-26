import Dsig.Spine.UniformZkVerifySound

/-!
# `Dsig.Spine.DataRegionLayout` — where a plan's witness words may sit in a hiding table

`UniformZkVerifySound.DataRegionPlan u P numWords` says every bit of every witness word of the plan
`P` lies in a table word of the unmasked data region of `u`: not in the `uniformRows` masking rows,
not in a row's pad block. It is a finite fact about a plan:

* `dataRegionPlanB` decides it (`dataRegionPlan_iff`), so a shipped plan is checked by evaluation;
* `dataTableIndex u i` packs words into the data region row by row, after each row's pad block, and
  a plan that puts word `i` there has the property for every word the region holds
  (`dataRegionPlan_of_packed`).
-/

namespace Dsig.Spine.UniformZkVerifySound

set_option autoImplicit false

open Dsig.Compiler.SlabPiopSound (SlabPlan)

/-- The check of `DataRegionPlan`, bit by bit. -/
def dataRegionPlanB (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat) : Bool :=
  (List.range numWords).all fun i => (List.range 64).all fun b => u.isDataWord (P.wordPos i b / 64)

theorem dataRegionPlan_iff (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat) :
    DataRegionPlan u P numWords ↔ dataRegionPlanB u P numWords = true := by
  simp only [DataRegionPlan, dataRegionPlanB, List.all_eq_true, List.mem_range]

instance (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat) : Decidable (DataRegionPlan u P numWords) :=
  decidable_of_iff _ (dataRegionPlan_iff u P numWords).symm

namespace UniformPlanSpec

/-- The data words of a row: those after its pad block. -/
def dataWordsPerRow (u : UniformPlanSpec) : Nat := 2 ^ u.rowBits - 2 ^ u.padBits

/-- Word `i` of the data region, row by row from the first, each row's after its pad block. -/
def dataTableIndex (u : UniformPlanSpec) (i : Nat) : Nat :=
  i / u.dataWordsPerRow * 2 ^ u.rowBits + (2 ^ u.padBits + i % u.dataWordsPerRow)

/-- Every word the data region holds is packed into it. -/
theorem isDataWord_dataTableIndex (u : UniformPlanSpec) (hpad : u.padBits < u.rowBits) (i : Nat)
    (hi : i < u.dataRows * u.dataWordsPerRow) : u.isDataWord (u.dataTableIndex i) = true := by
  have hlt : 2 ^ u.padBits < 2 ^ u.rowBits := Nat.pow_lt_pow_right (by decide) hpad
  have hw' : u.dataWordsPerRow + 2 ^ u.padBits = 2 ^ u.rowBits := by unfold dataWordsPerRow; omega
  have hw : 0 < u.dataWordsPerRow := by omega
  have hm : i % u.dataWordsPerRow < u.dataWordsPerRow := Nat.mod_lt _ hw
  have hoff : 2 ^ u.padBits + i % u.dataWordsPerRow < 2 ^ u.rowBits := by omega
  have hR : 0 < 2 ^ u.rowBits := Nat.two_pow_pos _
  have hdiv : u.dataTableIndex i / 2 ^ u.rowBits = i / u.dataWordsPerRow := by
    unfold dataTableIndex
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hoff, Nat.zero_add]
  have hmod : u.dataTableIndex i % 2 ^ u.rowBits = 2 ^ u.padBits + i % u.dataWordsPerRow := by
    unfold dataTableIndex
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  have hrow : i / u.dataWordsPerRow < u.dataRows := (Nat.div_lt_iff_lt_mul hw).2 hi
  have hno : ¬ (u.dataRows ≤ i / u.dataWordsPerRow ∨ 2 ^ u.padBits + i % u.dataWordsPerRow < 2 ^ u.padBits) := by
    omega
  simp only [isDataWord, isUniform, hdiv, hmod, decide_eq_false hno, Bool.not_false]

end UniformPlanSpec

/-- **A plan that packs its words into the data region has them there**: when word `i`, bit `b` sits at
bit `b` of table word `dataTableIndex u i`, every word the region holds is data. -/
theorem dataRegionPlan_of_packed (u : UniformPlanSpec) (hpad : u.padBits < u.rowBits) (P : SlabPlan)
    (numWords : Nat) (hn : numWords ≤ u.dataRows * u.dataWordsPerRow)
    (hP : ∀ i b, b < 64 → P.wordPos i b = 64 * u.dataTableIndex i + b) : DataRegionPlan u P numWords := by
  intro i hi b hb
  rw [hP i b hb, show (64 * u.dataTableIndex i + b) / 64 = u.dataTableIndex i by omega]
  exact u.isDataWord_dataTableIndex hpad i (Nat.lt_of_lt_of_le hi hn)

#assert_std_axioms dataRegionPlan_iff UniformPlanSpec.isDataWord_dataTableIndex dataRegionPlan_of_packed

end Dsig.Spine.UniformZkVerifySound
