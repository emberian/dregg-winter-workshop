import Dsig.Logic.WfsCompleteBlock
import Dsig.Logic.WfsCompleteRules
import Dsig.Tactics.StdAxioms

/-!
# Exactness of the emitted well-founded model circuit

Fill the atom and rule tables first, including a legal address for every
inactive lookup. Extend this prefix through each rule's temporary words.
The same argument works for any two valid orders, including identical ones.
-/

namespace Dsig.Logic.WfsDualRank
open Dsig.Compiler.SlabGadgets CircuitProof
set_option autoImplicit false

/-- Every dual certificate extends to a satisfying assignment which keeps
the supplied ranks. This is an existence result for the emitted rows. -/
theorem emitWfsDualRankCircuit_complete {P : GroundProgram} (hWf : P.WF)
    (hRLt : P.rules.length < 2 ^ 32) {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hc : DualRankCert P t f sigma ellS) :
    ∃ w, (emitWfsDualRankCircuit P).Sat (wfsPubIo P) w ∧
      ∀ a, a < P.numAtoms → w (atomSigma a) = sigma a ∧ w (atomEllS a) = ellS a := by
  obtain ⟨w, hp, hrows⟩ := rules_complete hWf hRLt hc (initial_spec P t f sigma ellS)
  change Preserves P t f sigma ellS w at hp
  refine ⟨w, (sat_iff_blocks _ _ _).2 ⟨hp.public hWf hc, ?_, hp.pad hrows, ?_, ?_⟩, hp.ranks⟩
  · intro b hb
    have he : b = atomUniformBlock P := List.mem_singleton.mp hb
    exact he.symm ▸ hp.block hWf hRLt hc
  · intro _ h; exact absurd h (List.not_mem_nil)
  · intro _ h; exact absurd h (List.not_mem_nil)

/-- The public vectors admitted by the circuit are exactly the two status
bits per atom of the well-founded model, in atom order. -/
theorem emitWfsDualRankCircuit_sat_iff {P : GroundProgram} (hWf : P.WF)
    (hRLt : P.rules.length < 2 ^ 32) (pubIo : List (BitVec 64)) :
    (∃ w, (emitWfsDualRankCircuit P).Sat pubIo w) ↔ pubIo = wfsPubIo P := by
  constructor
  · rintro ⟨w, h⟩
    exact emitWfsDualRankCircuit_sound hWf hRLt h
  · rintro rfl
    obtain ⟨w, hs, _⟩ := emitWfsDualRankCircuit_complete hWf hRLt (dualRank_complete hWf)
    exact ⟨w, hs⟩

#assert_std_axioms emitWfsDualRankCircuit_complete emitWfsDualRankCircuit_sat_iff

end Dsig.Logic.WfsDualRank
