-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPlan

/-!
# The table of an opening's code halves at every step, at a shape

`TransparentOpeningPoints.TwReg` (each step's first basis element is neither `0` nor `1`, so `x ↦ x^2 + x` halves the step's domain) is
what `TransparentOpeningFoldTrue`, `TransparentOpeningFinalTrue` and `TransparentOpeningQueryTrue` ask of the code's table. It is a
property of the table alone, decided here by the kernel at the shape of 28 variables (`wordVars = 22`), folds `5 4 4 3`, six last
variables and rate `1/4`, and at the room's (`roomShape`: folds `6 5 5`, rate `2^-8`), with the room's other side conditions: 23 steps
each, each an inverse in `GF(2^64)`. The recorded rooms below also cover shorter fold schedules.
-/

namespace PanZk.Zkvm.TransparentOpeningTwRegShape

open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningPlan

theorem twReg_large : TwReg (Shape.tws ⟨[5, 4, 4, 3], 6, 2, 38, 20, 6, 2⟩) (16 + 6) := by decide +kernel

/-- **The earlier room opening** (`LastOpening::ROOM` of `panzk-zkvm`'s `last_wire.rs`, the `shape.txt` it writes for the room `large`): 28
variables (`wordVars = 22`), folds `6 5 5`, six last variables, rate `2^-8`, 29 queries, 20 bits of grinding, canopies of depth 5 (32
digests), a digest two values. `TransparentOpeningPlan.Shape` is the value `LastProofHashing.openingShape` reads from those lines. -/
def roomShape : Shape := ⟨[6, 5, 5], 6, 8, 29, 20, 5, 2⟩

/-- The room's table halves at every step: 23 steps of `twBases 30 23`. -/
theorem twReg_room : TwReg roomShape.tws (roomShape.folds.sum + roomShape.final) := by decide +kernel

/-- The room's other side conditions of `TransparentOpeningAcceptedQueries.accepted_verifier`: every fold of at least one variable, a stage,
`d0 = 30 < 64`, `placeBits = 24 ≤ 56`, three trees, a digest of two values, and canopies of depth 5, no deeper than any tree (heights 24,
19 and 14). -/
theorem room_conditions :
    (∀ k ∈ roomShape.folds, 1 ≤ k) ∧ roomShape.folds ≠ [] ∧ roomShape.d0 < 64 ∧ roomShape.placeBits ≤ 56 ∧
      roomShape.folds.length < 256 ∧ roomShape.dig = 2 ∧ 1 ≤ roomShape.canopy ∧
      (∀ s, s < roomShape.folds.length → roomShape.canopy ≤ roomShape.height s) := by decide

example : roomShape.d0 = 30 ∧ roomShape.placeBits = 24 ∧ roomShape.height 1 = 19 ∧ roomShape.height 2 = 14 := by decide

/-- The recorded one-batch custody opening has 26 committed variables. Its
first fold consumes the six column coordinates. The two later folds each
consume four, leaving six for the final polynomial. -/
def custodyShape : Shape := ⟨[6, 4, 4], 6, 8, 29, 20, 5, 2⟩

theorem twReg_custody : TwReg custodyShape.tws (custodyShape.folds.sum + custodyShape.final) := by decide +kernel

theorem custody_conditions :
    (∀ k ∈ custodyShape.folds, 1 ≤ k) ∧ custodyShape.folds ≠ [] ∧ custodyShape.d0 < 64 ∧ custodyShape.placeBits ≤ 56 ∧
      custodyShape.folds.length < 256 ∧ custodyShape.dig = 2 ∧ 1 ≤ custodyShape.canopy ∧
      (∀ s, s < custodyShape.folds.length → custodyShape.canopy ≤ custodyShape.height s) := by decide +kernel

example : custodyShape.d0 = 28 ∧ custodyShape.placeBits = 22 ∧ custodyShape.height 1 = 18 ∧
    custodyShape.height 2 = 14 := by decide +kernel

/-- The two other schedules recorded with the native opening on 2026-12-26.
The small room has 23 committed variables, and large and open have 27. -/
def smallShape : Shape := ⟨[6, 5], 6, 8, 29, 20, 5, 2⟩
def largeOpenShape : Shape := ⟨[6, 5, 4], 6, 8, 29, 20, 5, 2⟩

theorem twReg_small : TwReg smallShape.tws (smallShape.folds.sum + smallShape.final) := by decide +kernel
theorem twReg_largeOpen : TwReg largeOpenShape.tws (largeOpenShape.folds.sum + largeOpenShape.final) := by decide +kernel

theorem other_room_conditions (sh : Shape) (h : sh = smallShape ∨ sh = largeOpenShape) :
    (∀ k ∈ sh.folds, 1 ≤ k) ∧ sh.folds ≠ [] ∧ sh.d0 < 64 ∧ sh.placeBits ≤ 56 ∧
      sh.folds.length < 256 ∧ sh.dig = 2 ∧ 1 ≤ sh.canopy ∧
      (∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) := by
  rcases h with rfl | rfl <;> decide +kernel

#assert_std_axioms twReg_large twReg_room room_conditions twReg_custody custody_conditions
  twReg_small twReg_largeOpen other_room_conditions

end PanZk.Zkvm.TransparentOpeningTwRegShape
