-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Meaning
import Dreggference.Evm.SlabSolve
import Dsig.Tooth

/-!
# ERC-8551 policy circuits with disclosed traces

`KeccakSlabSound.backed_of_traceCheck` concerns the Solana records circuit.
Here the receiver can check the actual screen, batch and refutation step.
It checks public indices as well as their values. The statements in
`Erc8551Meaning` for a proof alone still need that proof's witness.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open PanZk.Zkvm.WithdrawalScreen (screenCircuit stepCircuit batchCircuit policy verdict)
open Dsig.Compiler.SlabCircuit
set_option autoImplicit false

def replay (c : SlabCircuit) (pub : List (Nat × BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  pub.map Prod.fst == c.pubIoWords && SlabSolve.checkB c (pub.map Prod.snd) w

theorem replay_sound {c pub w} (h : replay c pub w = true) :
    pub.map Prod.fst = c.pubIoWords ∧ Backed c pub := by
  simp only [replay, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, w, SlabSolve.checkB_sat _ _ _ h.2⟩

theorem replay_screen {p : Params} {d w} {o : Opening} (ok : o.Ok)
    (h : replay (screenCircuit policy) (publicPairs p d o) w = true) :
    o.verdict = verdict policy o.withdrawal :=
  screened_means ok (replay_sound h).2

theorem replay_batch {p : Params} {w} {os : Nat → Opening} (ok : ∀ k, k < 2 ^ batchLog → (os k).Ok)
    (h : replay (batchCircuit policy batchLog) (batchPairs p os) w = true) :
    ∀ k, k < 2 ^ batchLog → (os k).verdict = verdict policy (os k).withdrawal :=
  batch_means ok (replay_sound h).2

theorem replay_step {p : Params} {d w} {o : StepOpening} (ok : o.Ok)
    (h : replay (stepCircuit policy) (stepPairs p d o) w = true) (layer : Nat) :
    o.after layer = o.trueAfter layer :=
  step_means ok (replay_sound h).2 layer

#tooth reject_retargeted_word :
    let c : SlabCircuit := {numWords := 2, pubIoWords := [1], andRows := []}
    let w := fun _ : Nat => 7#64
    replay c [(1, 7)] w = true ∧ replay c [(0, 7)] w = false ∧ replay c [(1, 8)] w = false :=
  by decide

#assert_std_axioms replay_sound replay_screen replay_batch replay_step reject_retargeted_word
end Dreggference.Evm.Erc8551.Verifier
