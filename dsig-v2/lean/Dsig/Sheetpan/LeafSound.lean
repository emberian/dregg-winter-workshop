import Dsig.Sheetpan.Leaf
import Dsig.Sheetpan.WorkSound

/-!
# `Dsig.Sheetpan.LeafSound`: what a leaf key's satisfying table publishes

`leaf_holds`: on every table whose word rows and statement words satisfy
`Leaf.template` at parameter words `ps`, the statement holds a zero kind,
five zero size words and `5 width` zero carry words at the positions the
template names.
-/

namespace Dsig.Sheetpan.LeafSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Leaf Dsig.Sheetpan.WorkSound

set_option autoImplicit false

variable (ops : Nat → UInt64 → UInt64)

theorem P_eval (ps env : List Nat) (i : Nat) : (P i).eval ps env = ps.getD i 0 := by
  simp [P, Ex.eval]

theorem items_eq (ps : List Nat) : (template.piece ps).items =
    [TItem.inst ps [] (.word counterT), TItem.inst ps [] (.word lineT),
     TItem.inst ps [] (.publish counterPublishT), TItem.inst ps [] (.publish linePublishT)] := rfl

/-- **The leaf statement.** For every parameter list `ps` and every table
    whose word rows and statement words satisfy `Leaf.template` at `ps`:
    the statement's kind word (position `p0`), its five size words (from
    `sizeAt`) and its `5 width` carry words (from `carryAt`, five per line
    slot) are zero. `hid` holds for the reading of shift codes (code 0 is
    the identity: `WorkSound.ops_zero` for `CycleWork.ops`); `hW` and `hX`
    are the checks of `StructuredWordCo` and the statement binding on the
    key `cycle::base_bind` registers. -/
theorem leaf_holds (ps : List Nat) (seg : Nat → Seg) (x : Nat → UInt64)
    (hid : ∀ v, ops 0 v = v)
    (hW : (template.piece ps).WordsHold ops seg) (hX : (template.piece ps).Published seg x) :
    x (ps.getD 5 0) = 0 ∧
    (∀ j < 5, x (ps.getD 5 0 + 8 + 14 * ps.getD 6 0 + j) = 0) ∧
    (∀ i < ps.getD 4 0, ∀ j < 5, x (ps.getD 5 0 + 8 + 14 * ps.getD 6 0 + 5 + 5 * i + j) = 0) := by
  have hc := hW (counterT.inst ps []) (word_mem (p := template.piece ps) (by rw [items_eq]; simp [TItem.inst]))
  have hl := hW (lineT.inst ps []) (word_mem (p := template.piece ps) (by rw [items_eq]; simp [TItem.inst]))
  have pc := hX (counterPublishT.inst ps []) (publish_mem (p := template.piece ps)
    (by rw [items_eq]; simp [TItem.inst]))
  have pl := hX (linePublishT.inst ps []) (publish_mem (p := template.piece ps)
    (by rw [items_eq]; simp [TItem.inst]))
  simp only [counterT, lineT, TWRegion.inst, WRegion.Holds] at hc hl
  simp only [counterPublishT, linePublishT, TPublish.inst, Publish.Holds] at pc pl
  -- A zero row on lane 0 of the counter segment.
  have zero_at : ∀ (e : Ex) (env : List Nat),
      (∀ row ∈ (Many.one (zero e)).eval TWRow.inst ps env, row.Holds ops (counterVars.eval ps []) seg 0) →
      seg 0 (e.eval ps env) = 0 := by
    intro e env h
    have := h _ (mem_one _ _ _ _) 0 (by simp [zero, TWRow.inst]) (by simp [zero, TWRow.inst])
    simp only [zero, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, Ex.eval,
      UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, Nat.zero_mul, Nat.zero_add] at this
    simpa using this
  have hkind : seg 0 (kind.eval ps []) = 0 :=
    zero_at kind [] fun y hy => hc y (by simp only [Many.eval, List.mem_append]; exact .inl hy)
  have hsize : ∀ j < 5, seg 0 ((size + .var 0).eval ps [j]) = 0 := fun j hj =>
    zero_at _ [j] fun y hy => hc y (by
      simp only [Many.eval, List.mem_append]; exact .inr (mem_range _ _ _ _ _ j (by simpa [Ex.eval] using hj) hy))
  have hline : ∀ l < 8 * ps.getD 4 0, seg 1 l = 0 := by
    intro l hlt
    have := hl _ (mem_one _ _ _ _) l (by simp [TWRow.inst, Ex.eval])
      (by simpa [TWRow.inst, Ex.eval, width, P_eval] using hlt)
    simp only [TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, Ex.eval,
      UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at this
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · have := pc (pairInst ps [] (p0, kind)) (by
      simp only [Many.eval, List.mem_append]; exact .inl (.inl (.inl (mem_one _ _ _ _))))
    simp only [pairInst] at this
    rw [show p0.eval ps [] = ps.getD 5 0 by simp [p0, P_eval]] at this
    rw [this]; exact hkind
  · intro j hj
    have := pc (pairInst ps [j] (sizeAt + .var 0, size + .var 0)) (by
      simp only [Many.eval, List.mem_append]
      exact .inr (mem_range _ _ _ _ _ j (by simpa [Ex.eval] using hj) (mem_one _ _ _ _)))
    simp only [pairInst] at this
    rw [show (sizeAt + .var 0).eval ps [j] = ps.getD 5 0 + 8 + 14 * ps.getD 6 0 + j by
      simp [sizeAt, p0, tree, P_eval, Ex.eval]] at this
    rw [this]; exact hsize j hj
  · intro i hi j hj
    have := pl (pairInst ps [j, i] (carryAt + 5 * .var 1 + .var 0, 8 * .var 1 + .var 0)) (by
      exact mem_range _ _ _ _ _ i (by simpa [width, P_eval] using hi)
        (mem_range _ _ _ _ _ j (by simpa [Ex.eval] using hj) (mem_one _ _ _ _)))
    simp only [pairInst] at this
    rw [show (carryAt + 5 * .var 1 + .var 0).eval ps [j, i] =
        ps.getD 5 0 + 8 + 14 * ps.getD 6 0 + 5 + 5 * i + j by
      simp [carryAt, sizeAt, p0, tree, P_eval, Ex.eval]] at this
    rw [this]
    have e1 : [j, i].getD 1 0 = i := rfl
    have e0 : [j, i].getD 0 0 = j := rfl
    exact hline _ (by simp only [Ex.eval, e0, e1]; omega)

end Dsig.Sheetpan.LeafSound
