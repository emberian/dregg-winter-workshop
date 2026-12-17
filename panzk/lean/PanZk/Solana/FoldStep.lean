import PanZk.Solana.FoldStepRows
import PanZk.Zkvm.CycleSound
import Dsig.Tactics.StdAxioms

/-!
# The fold's fixed Step program performs `Fold.Acts`

`FoldStepRows.stepCircuit` is the Step program; this module gives the ports the cycle registers it
under and what it proves.

`stepCircuit_acts`: every satisfying trace of the emitted circuit performs a sequence of
`Fold.Act`s (`Fold.Acts`) from the decoded input state to the decoded output state. It has no
hypothesis beyond satisfaction of the registered relation.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit
open PanZk.Zkvm.WordCompile (WordCircuit slabRowToWord slabRowToWord_sat_iff)
open PanZk.Solana.Fold
open PanZk.Solana.LatticeSlab (constRows consts_of constWords)

set_option autoImplicit false

/-- The ports `Program::from_lean_wprg` gives this header: state in, state out, no public words. -/
def stepPorts : PanZk.Zkvm.CycleSound.Ports :=
  ⟨List.range stateWords, (List.range stateWords).map (· + outB), [], []⟩

/-! ## What it proves -/

theorem stateIn_view (w : Nat → Word) : stepPorts.stateIn.map w = stv (view w 0) := by
  simp only [stepPorts, stv]
  apply congrArg (List.map · (List.range stateWords))
  funext i
  simp [view]

theorem stateOut_view' (w : Nat → Word) : stepPorts.stateOut.map w = stv (view w outB) := by
  unfold stepPorts stv view
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show w (i + outB) = w (outB + i)
  rw [Nat.add_comm]

/-- **The Step program performs `Fold.Acts`.** Every application of the registered Step program
from state `s` to state `t` performs a sequence of the fold's actions on the registers `Fold.dec`
reads: begin a chain of banks, open a change, absorb a chunk, merge two subtrees, finish an image,
close the change, each at most once and in that order. -/
theorem stepCircuit_acts {s x t : List Word}
    (h : PanZk.Zkvm.CycleSound.Relation stepCircuit stepPorts s x t) : Acts (dec s) (dec t) := by
  obtain ⟨w, sat, _, hin, _, hout⟩ := h
  rw [← hin, ← hout, stateIn_view, stateOut_view', dec_stv, dec_stv]
  have rows : ∀ r ∈ stepRows, r.Sat w := fun r hr =>
    (slabRowToWord_sat_iff r w).1 (sat.1 _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  simp only [stepRows, List.mem_append] at rows
  have k := consts_of constB w fun r hr => rows r (.inl (.inl (.inl (.inl (.inl (.inl hr))))))
  have a1 := begin_acts fun r hr => rows r (.inl (.inl (.inl (.inl (.inl (.inr hr))))))
  have a2 := open_acts fun r hr => rows r (.inl (.inl (.inl (.inl (.inr hr)))))
  have a3 := absorb_acts k fun r hr => rows r (.inl (.inl (.inl (.inr hr))))
  have a4 := merge_acts k fun r hr => rows r (.inl (.inl (.inr hr)))
  have a5 := finish_acts k fun r hr => rows r (.inl (.inr hr))
  have a6 := close_acts fun r hr => rows r (.inr hr)
  exact Acts.trans a1 (Acts.trans a2 (Acts.trans a3 (Acts.trans a4 (Acts.trans a5 a6))))

#assert_std_axioms stepCircuit_acts begin_acts open_acts absorb_acts merge_acts finish_acts close_acts

end PanZk.Solana.FoldStep
