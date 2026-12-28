-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonLayout
import PanZk.Zkvm.PublicHttpsJsonEquations
import PanZk.Zkvm.PublicHttpsJsonRun

/-! # The byte that feeds the installed scanner's tests -/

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

theorem Wiring.literals (w : Wiring cell m sp x y V) :
    V 24 = BitVec.allOnes 64 ∧ V 25 = 0#64 ∧ V 26 = 1#64 ∧ V 27 = 2#64 ∧
    V 28 = 3#64 ∧ V 29 = 4#64 ∧ V 30 = 5#64 ∧ V 31 = 6#64 ∧ V 32 = 7#64 ∧
    V 33 = V 0 ^^^ V 1 ∧ bit V 34 = decide (V 33 = 0#64) ∧
    bit V 35 = !bit V 34 ∧ True := (w.source.take 12).equations

theorem Wiring.live (w : Wiring cell m sp x y V) : bit V 35 = true := by
  have guard : bit V 746 = (bit V 24 && bit V 35) ∧ True :=
    ((w.source.drop 728).take 1).equations
  have t : bit V 746 = true := w.active
  rw [guard.1, Bool.and_eq_true] at t
  exact t.2

theorem Wiring.nonend (w : Wiring cell m sp x y V) : x.arg0 ≠ x.arg1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cross,eq,ne,_⟩ := w.literals
  intro e
  have h := w.live
  simp [ne, eq, cross, w.pos, w.lim, e] at h

theorem Wiring.guard (w : Wiring cell m sp x y V) : bit V 24 = true := by
  unfold bit; rw [w.literals.1]; rfl

theorem Wiring.byte (w : Wiring cell m sp x y V) :
    (V 135).toNat = streamByte m (V 2) (V 0).toNat := by
  have mask : bit V 115 = (bit V 24 && bit V 35) ∧ True :=
    ((w.source.drop 91).take 1).equations
  have live : bit V 115 = true := by rw [mask.1, w.guard, w.live]; rfl
  let f := readStreamByte ⟨2⟩ ⟨0⟩
  have s : Slice m sp V 116 (runSem f ⟨115⟩ 116).2.2 := (w.source.drop 92).take 19
  exact (s.read (f := f) (g := ⟨115⟩) (P := fun o n =>
    116 ≤ n ∧ o.id < n ∧ (bit V 115 = true →
      (V o.id).toNat = streamByte m (V 2) (V 0).toNat)) (by decide)
    (fun _ => readStreamByte_bwp (rbase := ⟨2⟩) (pos := ⟨0⟩) (by decide) (by decide))).2.2 live

def flags := (runSem (jsonByteClass ⟨135⟩ ⟨26⟩ ⟨30⟩) ⟨24⟩ 137).1

theorem Wiring.classify (w : Wiring cell m sp x y V) :
    Classified V 228 flags (V 135).toNat := by
  obtain ⟨_, _, one, _, _, _, five, _⟩ := w.literals
  let f := jsonByteClass ⟨135⟩ ⟨26⟩ ⟨30⟩
  have s : Slice m sp V 137 (runSem f ⟨24⟩ 137).2.2 := (w.source.drop 112).take 91
  refine (s.read (f := f) (g := ⟨24⟩)
    (P := fun t n => 137 ≤ n ∧ Classified V n t (V 135).toNat) (by decide) ?_).2
  intro es
  change SemBWP _ _ _ _ _ (bit V 24) _ _ _ _
  rw [w.guard]
  exact byteClass_bwp (b := ⟨135⟩) (one := ⟨26⟩) (five := ⟨30⟩)
    (by decide) (by decide) (by decide) one five

#assert_std_axioms Wiring.nonend Wiring.byte Wiring.classify
#print axioms Wiring.nonend
#print axioms Wiring.byte
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
