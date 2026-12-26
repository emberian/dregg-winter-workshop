-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabGadgets
import Dsig.Tooth
import PanZk.ZkLean.AutonomousBountyLoop

/-! A bounty for an access policy. A request gets exactly the permissions shared
by the owner, the requester and the static policy. Word 2, the intermediate
intersection, is private to the circuit. The answer in word 3 is public. -/

namespace PanZk.ZkLean.AutonomousBountyLoop

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile
open Dsig.Compiler.SlabGadgets (sat_iff_pubIo eval_word eval_const)
open Dsig.Compiler.FutamuraWordMembrane (BushelMembraneSpec evalMembraneOutputs
  buildResidualVk futamuraMembrane_eval_eq)
open PanZk.Zkvm.SolanaSquared.Sovereign

set_option autoImplicit false

def accessPolicy : BushelMembraneSpec :=
  ⟨1, 1, 1, [.binOp .and64 (.binOp .and64 (.hiddenState 0) (.hole 0)) (.pubStatic 0)]⟩

def accessBrain (mask : Word) : Brain :=
  ⟨{ numWords := 4, pubIoWords := [0, 1, 3]
     andRows := [⟨.word 0, .word 1, .word 2⟩, ⟨.word 2, .const mask, .word 3⟩] },
    [0, 1], [.row 2 0, .row 3 1]⟩

/-- The prompt gives only the two input words. Both rows are runnable in order
without taking the answer as an input. -/
theorem access_runs (mask : Word) : (accessBrain mask).runs 2 = true := by
  have reach : List.range 4 = [0, 1, 2, 3] := rfl
  simp [Brain.runs, accessBrain, Brain.whole, Circuit.runOkFast, Circuit.Ix.check,
    Circuit.ix_step, Circuit.step, Step.wf, Step.reads, Step.dsts, rowDefines, rowReads,
    rowWords, linWords, SlabLin.word, SlabLin.const, insAll, Std.HashSet.contains_insert, reach]

private theorem access_sat (mask : Word) (pub : List Word) (w : Nat → Word) :
    (accessBrain mask).whole.Sat pub w ↔
      pub = [w 0, w 1, w 3] ∧ (w 0 &&& w 1) = w 2 ∧ (w 2 &&& mask) = w 3 := by
  simp [accessBrain, Brain.whole, Circuit.Sat, sat_iff_pubIo, SlabCircuit.allAndRows,
    SlabCircuit.allShoutReads, SlabAndRow.Sat, eval_word, eval_const, BitVec.xor_eq_zero_iff]

theorem access_accepts (mask owner request : Word) :
    (accessBrain mask).Accepts [owner, request, owner &&& request &&& mask] := by
  let w : Nat → Word
    | 0 => owner
    | 1 => request
    | 2 => owner &&& request
    | _ => owner &&& request &&& mask
  exact ⟨w, (access_sat mask _ w).2 ⟨rfl, rfl, rfl⟩⟩

private theorem access_residual (mask owner request : Word) :
    evalMembraneOutputs [] [] [owner] [request]
      (buildResidualVk [] accessPolicy [mask]).residualOutputs =
      [owner &&& request &&& mask] :=
  futamuraMembrane_eval_eq (fun _ => 0#400) [] accessPolicy [mask] [owner] [request]
    (Vector.replicate 4 0#64)

theorem access_is_membrane (mask : Word) : IsMembrane [] accessPolicy [mask] (accessBrain mask) := by
  intro pub
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨rfl, both, out⟩ := (access_sat mask pub w).1 hw
    refine ⟨[w 0], [w 1], rfl, rfl, ?_⟩
    rw [access_residual, both, out]
    rfl
  · rintro ⟨hid, holes, hh, hr, rfl⟩
    obtain ⟨owner, rfl⟩ := List.length_eq_one_iff.mp hh
    obtain ⟨request, rfl⟩ := List.length_eq_one_iff.mp hr
    rw [access_residual]
    exact access_accepts mask owner request

variable {M P : Type}

def installBrain (S : Setting M P) (a : Agent M) (b : Brain) : World M :=
  { agent := { a with mind := .vk (S.key b) }, brain := b }

theorem installed_thinks (S : Setting M P) (a : Agent M) (b : Brain) :
    Thinks S (installBrain S a b) :=
  ⟨b, rfl, Same.refl _, Nat.le_refl _⟩

/-- Permission checks survive every accepted rewrite and every intervening turn. -/
theorem access_after_turns {S : Setting M P} {a : Agent M} {v : World M} {mask : Word}
    (run : Turns S (installBrain S a (accessBrain mask)) v) (owner request answer : Word) :
    Thinks S v ∧ (v.brain.Accepts [owner, request, answer] ↔ answer = owner &&& request &&& mask) := by
  refine ⟨run.thinks (installed_thinks S a _), ?_⟩
  have same : (accessBrain mask).Accepts [owner, request, answer] ↔
      v.brain.Accepts [owner, request, answer] := run.kept.same _
  rw [← same]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨pub, both, out⟩ := (access_sat mask _ w).1 hw
    simp only [List.cons.injEq] at pub
    rw [pub.1, pub.2.1, pub.2.2.1, both, out]
  · rintro rfl
    exact access_accepts mask owner request

/-- Both peers ask for two bits, but only the first survives the static mask. -/
#tooth mask_cannot_be_skipped :
    (accessBrain 1).Accepts [3, 3, 1] ∧ ¬ (accessBrain 1).Accepts [3, 3, 3] := by
  refine ⟨access_accepts 1 3 3, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨pub, both, out⟩ := (access_sat 1 _ w).1 hw
  simp only [List.cons.injEq] at pub
  rw [← both, ← pub.1, ← pub.2.1, ← pub.2.2.1] at out
  exact absurd out (by decide)

#assert_std_axioms access_runs access_accepts access_is_membrane installed_thinks access_after_turns mask_cannot_be_skipped

end PanZk.ZkLean.AutonomousBountyLoop
