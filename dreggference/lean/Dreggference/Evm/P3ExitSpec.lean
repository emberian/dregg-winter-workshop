-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitTape
import Dreggference.Evm.P3ExitProgram
import Dreggference.Evm.P3OrdinarySums
import Dreggference.Evm.P3OrdinaryDag

/-!
# The ExitP ordinary tape's shape

`P3ExitTape.exitp` is the `P3OrdinaryTape.Shape` the ExitP ordinary tape is
compiled from. This file proves the two facts about it that the compiler's
theorems take:

* `exitp_ok`: the layout of its inputs (`Shape.Ok`), by `decide`;
* `exitp_bounded`: every side is below three, every row below 2^10 and every
  word below 2^14 (`Shape.Bounded`). The rows are the 724 of
  `P3ExitGraph.ordinary` (`length_ordinary`, proved from the definition);
  the words come from `P3ExitProgram.Layout`, since row `i` of `ordinary` is
  gate `ordinaryAt + i` of `P3ExitGraph.gates` (`mem_gates`).
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph Dreggference.Evm.P3ExitProgram

/-- The ExitP shape meets the facts the compiler's proof reads. -/
theorem exitp_ok : exitp.Ok :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Row `i` of `ordinary k` is gate `ordinaryAt + i`. -/
theorem mem_gates (k : Nat → BitVec 64) {i : Nat} (hi : i < (ordinary k).length) :
    (ordinaryAt + i, (ordinary k)[i]) ∈ gates k := by
  have h := List.getElem_mem (l := (ordinary k).zipIdx) (n := i) (by simpa using hi)
  rw [List.getElem_zipIdx] at h
  refine List.mem_append_right _ (List.mem_map.2 ⟨_, h, ?_⟩)
  simp

theorem length_rows : rows.length = 724 := length_ordinary _

/-- The three sides of a row that fits the table read words below 2^14. -/
theorem side_lt {r : SlabAndRow} (h : RowFits r) {side : Nat} (hs : side < (sides r).length) :
    ∀ x ∈ ((sides r)[side]'hs).terms, x.1 < 16384 := by
  match side, hs with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2

/-- **The ExitP shape's sides, rows and words fit its tables**, by
`P3ExitProgram.Layout`, which `P3ExitGraph.fits` evaluates on every build. -/
theorem exitp_bounded (lay : Layout) : exitp.Bounded := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · change e ∈ termEntries at he
    unfold termEntries at he
    obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨w, op⟩, hw, rfl⟩ := List.mem_map.1 he
    obtain ⟨hi, hrow⟩ := List.mem_zipIdx' hri
    obtain ⟨hs, hl'⟩ := List.mem_zipIdx' hls
    rw [hl'] at hw
    have hl : (sides row).length = 3 := rfl
    have fit : RowFits row := hrow ▸ (lay.fits (mem_gates _ hi)).2
    refine ⟨show side < 3 by omega, ?_, side_lt fit hs _ hw⟩
    show i < 1024
    have := length_rows
    omega
  · change e ∈ litEntries at he
    unfold litEntries at he
    obtain ⟨⟨row, i⟩, hri, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨l, side⟩, hls, he⟩ := List.mem_filterMap.1 he
    obtain ⟨hi, -⟩ := List.mem_zipIdx' hri
    obtain ⟨hs, -⟩ := List.mem_zipIdx' hls
    have hl : (sides row).length = 3 := rfl
    have := length_rows
    by_cases z : l.constWord = 0#64
    · simp [z] at he
    · simp only [z, ite_false, Option.some.injEq] at he
      subst he
      exact ⟨by omega, show i < 1024 by omega⟩

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms exitp_ok exitp_bounded mem_gates
