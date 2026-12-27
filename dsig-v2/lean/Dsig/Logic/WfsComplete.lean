import Dsig.Logic.WfsCompleteBlock
import Dsig.Logic.WfsCompleteRules
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Exactness of the emitted well-founded model circuit

Fill the atom and rule tables first, including a legal address for every
inactive lookup. Extend this prefix through each rule's temporary words.
The same argument works for any two valid orders, including identical ones.
-/

namespace Dsig.Logic.WfsDualRank
open Dsig.Compiler.SlabGadgets CircuitProof
set_option autoImplicit false

/-- Satisfy every emitted row while keeping the entire canonical prefix
constructed by `initial`, including support addresses and rule summaries. -/
def fillDual {P : GroundProgram} (hWf : P.WF)
    (hRLt : P.rules.length < 2 ^ 32) {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hc : DualRankCert P t f sigma ellS) :
    { w : Nat → BitVec 64 // (emitWfsDualRankCircuit P).Sat (wfsPubIo P) w ∧
      Preserves P t f sigma ellS w } := by
  let filled := fillRules hWf hRLt hc (initial_spec P t f sigma ellS)
  let w := filled.val
  have hp := filled.property.1
  have hrows := filled.property.2
  change Preserves P t f sigma ellS w at hp
  refine ⟨w, (sat_iff_blocks _ _ _).2 ⟨hp.public hWf hc, ?_, hp.pad hrows, ?_, ?_⟩, hp⟩
  · intro b hb
    have he : b = atomUniformBlock P := List.mem_singleton.mp hb
    exact he.symm ▸ hp.block hWf hRLt hc
  · intro _ h; exact absurd h (List.not_mem_nil)
  · intro _ h; exact absurd h (List.not_mem_nil)

/-- Satisfy every emitted row while keeping the entire canonical prefix
constructed by `initial`, including support addresses and rule summaries. -/
theorem emitWfsDualRankCircuit_preserving {P : GroundProgram} (hWf : P.WF)
    (hRLt : P.rules.length < 2 ^ 32) {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hc : DualRankCert P t f sigma ellS) :
    ∃ w, (emitWfsDualRankCircuit P).Sat (wfsPubIo P) w ∧
      Preserves P t f sigma ellS w := by
  exact ⟨_, (fillDual hWf hRLt hc).property⟩

/-- A write into a supplied rank cell cannot count as a temporary word. -/
#tooth overwrite_sigma_breaks_preservation :
    ∀ {P : GroundProgram} {t f : AtomSet} {sigma ellS w : Nat → BitVec 64}
      {a : Nat} {x : BitVec 64}, a < P.numAtoms → x ≠ sigma a →
      ¬ Preserves P t f sigma ellS (fun i => if i = atomSigma a then x else w i) := by
  intro P t f sigma ellS w a x ha hx hp
  exact hx (by simpa using (hp.ranks a ha).1)

/-- Two identical facts give the same rule summary. Substituting the
second address for the first still changes the canonical atom table. -/
#tooth duplicate_support_changes_prefix :
    let P : GroundProgram := ⟨1, [⟨0, [], []⟩, ⟨0, [], []⟩]⟩
    let t : AtomSet := fun a => decide (a = 0)
    let f : AtomSet := fun _ => false
    let z : Nat → BitVec 64 := fun _ => 0
    let w := initial P t f z z
    w (ruleArenaOff P) = w (ruleArenaOff P + 1) ∧ w (atomRT 0) = 0 ∧
      ¬ Preserves P t f z z (fun i => if i = atomRT 0 then 1 else w i) := by
  intro P t f z w
  refine ⟨rfl, rfl, ?_⟩
  intro hp
  have h : (1 : BitVec 64) = 0 := hp (atomRT 0) (by change 6 < 12; decide)
  exact absurd h (by decide)

/-- Every dual certificate extends to a satisfying assignment which keeps
the supplied ranks. This is an existence result for the emitted rows. -/
theorem emitWfsDualRankCircuit_complete {P : GroundProgram} (hWf : P.WF)
    (hRLt : P.rules.length < 2 ^ 32) {t f : AtomSet} {sigma ellS : Nat → BitVec 64}
    (hc : DualRankCert P t f sigma ellS) :
    ∃ w, (emitWfsDualRankCircuit P).Sat (wfsPubIo P) w ∧
      ∀ a, a < P.numAtoms → w (atomSigma a) = sigma a ∧ w (atomEllS a) = ellS a := by
  obtain ⟨w, hs, hp⟩ := emitWfsDualRankCircuit_preserving hWf hRLt hc
  exact ⟨w, hs, hp.ranks⟩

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

#assert_std_axioms emitWfsDualRankCircuit_preserving overwrite_sigma_breaks_preservation
#assert_std_axioms duplicate_support_changes_prefix
#assert_std_axioms emitWfsDualRankCircuit_complete emitWfsDualRankCircuit_sat_iff

end Dsig.Logic.WfsDualRank
