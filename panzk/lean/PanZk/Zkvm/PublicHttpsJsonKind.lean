-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonBranches

/-! # Scalar DFA steps carried to the next call without consuming delimiters -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


theorem Wiring.dfa (w : Wiring cell m sp x y V) :
    (V 577).toNat = (advance (cur x 21).toNat (currentByte m x)).2 ∧
    (bit V 439 = true → (advance (cur x 21).toNat (currentByte m x)).1 = true) := by
  obtain ⟨_, _, o, t, a, f, g, h, i, _⟩ := w.literals
  let p := jsonScalarDfa ⟨439⟩ ⟨23⟩ ⟨135⟩ ⟨26⟩ ⟨27⟩ ⟨28⟩ ⟨29⟩ ⟨30⟩ ⟨31⟩ ⟨32⟩ flags
  have s : Slice m sp V 443 (runSem p ⟨24⟩ 443).2.2 := (w.source.drop 424).take 136
  have kind : V 23 = cur x 21 := w.carry 21 (by decide)
  rw [← kind, ← w.here]
  refine (s.read (f := p) (g := ⟨24⟩) (P := fun u n => 443 ≤ n ∧ u.id < n ∧
    (V u.id).toNat = (advance (V 23).toNat (V 135).toNat).2 ∧
    (bit V 439 = true → (advance (V 23).toNat (V 135).toNat).1 = true)) (by decide) ?_).2.2
  intro es
  change SemBWP _ _ _ _ _ (bit V 24) _ _ _ _
  rw [w.guard]
  exact scalarDfa_bwp (c := ⟨439⟩) (k := ⟨23⟩) (b := ⟨135⟩) (one := ⟨26⟩)
    (two := ⟨27⟩) (three := ⟨28⟩) (four := ⟨29⟩) (five := ⟨30⟩)
    (six := ⟨31⟩) (seven := ⟨32⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) o t a f g h i w.classify (by decide)

theorem Wiring.kind (w : Wiring cell m sp x y V) :
    (cur y 21).toNat = if bit V 310 then initial (currentByte m x)
      else if bit V 439 then (advance (cur x 21).toNat (currentByte m x)).2 else 0 := by
  have out : cur y 21 = V 744 := by unfold cur; rw [w.out]; rfl
  have start : (V 224).toNat = initial (V 135).toNat := w.classify.skStart.2
  have h743 :
      V 743 = (if bit V 439 then V 577 else V 25) ∧
      V 744 = (if bit V 310 then V 224 else V 743) ∧ True :=
    ((w.source.drop 725).take 2).equations
  obtain ⟨e743, e744, _⟩ := h743
  rw [out, e744, e743, w.literals.2.1]
  split
  · exact start.trans (congrArg initial w.here)
  · split
    · exact w.dfa.1
    · rfl

#assert_std_axioms Wiring.dfa Wiring.kind
#print axioms Wiring.dfa
#print axioms Wiring.kind
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
