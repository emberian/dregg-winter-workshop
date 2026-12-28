-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonActions
import PanZk.Zkvm.PublicHttpsJsonFirst
import PanZk.Zkvm.PublicHttpsJsonKind

/-! # Normalized effects of the installed JSON control actions -/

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


def Action.pc (s top : Word) : Action → Word
  | .space => s
  | .obj => 1#64
  | .arr => 2#64
  | .str | .key | .char => 3#64
  | .scalar | .continueScalar => 4#64
  | .endKey => 6#64
  | .elem | .colon => 0#64
  | .comma => if top = 1#64 then 7#64 else 2#64
  | .emptyObj | .emptyArr | .endValue | .finishScalar | .endObj | .endArr => 5#64

def Action.push (a : Action) := decide (a = .obj) || decide (a = .arr)
def Action.pop (a : Action) := (decide (a = .emptyObj) || decide (a = .emptyArr)) ||
  (decide (a = .endObj) || decide (a = .endArr))
def Action.retry (a : Action) := decide (a = .elem) || decide (a = .finishScalar)
def Action.beginValue (a : Action) := a.push || decide (a = .str) || decide (a = .scalar)

structure Move (m : Heap) (x y : SRec) (V : Val) (a : Action) : Prop where
  enabled : Enabled m x V a
  state : cur y 1 = a.pc (cur x 1) (V 283)
  bytes : consumed m x = if a.retry then [] else [currentByte m x]
  push : bit V 326 = a.push
  pop : bit V 659 = a.pop
  bump : bit V 600 = (decide (a = .comma) && decide (V 283 = 2#64))
  depth : cur y 3 = if a.push then cur x 3 + 1#64 else if a.pop then cur x 3 - 1#64 else cur x 3
  ptr : cur y 2 = if a.push then V 328 else if a.pop then V 281
    else if a = .comma ∧ V 283 = 2#64 then V 607 else cur x 2
  matched : cur y 4 = if a = .elem then (if bit V 370 then cur x 4 + 1#64 else cur x 4)
    else if a = .endKey then (if bit V 435 then cur x 4 + 1#64 else cur x 4)
    else if a.pop || decide (a = .comma) then V 286 else cur x 4
  mode : cur y 9 = if a = .str then 0#64 else if a = .key then 1#64
    else if a = .char then
      if bit V 374 then (if bit V 372 then 1#64 else 0#64)
      else if bit V 413 then (if bit V 372 then 3#64 else 2#64) else cur x 9
    else cur x 9
  keyInit : a = .key → cur y 7 = 0#64 ∧ cur y 8 = 1#64
  kind : (cur y 21).toNat = if a = .scalar then initial (currentByte m x)
    else if a = .continueScalar then (advance (cur x 21).toNat (currentByte m x)).2 else 0
  object : bit V 307 = decide (a = .obj)
  endValue : bit V 411 = decide (a = .endValue)
  finishScalar : bit V 437 = decide (a = .finishScalar)
  flags : signals V = a.signals

theorem Wiring.move (w : Wiring cell m sp x y V) (small : (cur x 1).toNat < 8) :
    ∃ a, Move m x y V a := by
  obtain ⟨a, act, flags⟩ := w.action small
  have eq := flags
  simp only [signals, Action.signals, List.cons.injEq, and_true] at eq
  obtain ⟨b293, b307, b308, b309, b310, b332, b333, b350, b352, b409, b411, b415, b437, b439, b582, b583, b584, b608⟩ := eq
  have t := w.stack
  have push : bit V 326 = a.push := by rw [t.push, b307, b308]; rfl
  have pop : bit V 659 = a.pop := by rw [t.pop, b332, b350, b583, b584]; rfl
  have bump := t.bump
  rw [b582] at bump
  refine ⟨a, act, ?_, ?_, push, pop, bump, ?_, ?_, ?_, ?_, ?_, ?_, b307, b411, b437, flags⟩
  · rw [w.state]
    unfold nextState
    rw [b293, b307, b308, b309, b310, b332, b333, b350, b352, b409, b411, b415, b437, b439, b582, b583, b584]
    cases a <;> rfl
  · unfold Json.consumed
    have r : replay (cur x 1) (currentByte m x) = a.retry := by
      obtain ⟨first, second, _⟩ := w.repeatBit
      have pc : V 3 = cur x 1 := w.carry 1 (by decide)
      rw [pc, w.here] at first second
      unfold replay Action.retry
      rw [← first, ← second, b352, b437]
    rw [r]
  · rw [t.depth, push, pop]
  · simp only [t.ptr, push, pop, bump, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [t.matched, b352, b409, b582, pop, decide_eq_true_eq]
  · simp only [w.mode, nextMode, b309, b333, b415, decide_eq_true_eq]
  · intro h; exact w.keyStart (by rw [b333, h]; rfl)
  · simp only [w.kind, b310, b439, decide_eq_true_eq]

theorem Move.small {a : Action} (mv : Move m x y V a) (sm : (cur x 1).toNat < 8) :
    (cur y 1).toNat < 8 := by
  rw [mv.state]
  cases a <;> simp [Action.pc, sm]
  split <;> decide

#assert_std_axioms Wiring.move Move.small
#print axioms Wiring.move
#print axioms Move.small
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
