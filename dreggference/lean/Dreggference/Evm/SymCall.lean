-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune
import Dreggference.Evm.MemoryBytes
import Dreggference.Evm.FastRun

/-!
# A message call on a bare machine

The lifter's `call` node runs Jaune's own message call on a machine that holds only what the
instruction reads: its operands on the stack, and a memory of the frame's size holding the input
bytes. This module proves the facts about Jaune that make this the instruction on the real frame.

* `step_rel`: `MessageOp.step` of `CALL`, `CALLCODE`, `DELEGATECALL` and `STATICCALL`, on every
  fork (with and without state gas), reads neither the stack below its operands nor the memory
  outside its input range. On a real frame state and a bare one related by `CallRel` (same world,
  substate, trail, gas, state-gas meter, return data and memory size; the operands alone on the
  bare stack; the same input bytes) both halt, or both go on with related states, or both spawn
  the same message with related checkpoints (`OutRel`).
* `settled_congr`: entering and settling a child read only its message and its checkpoint's
  world, substate and trail, so a child spawned from the bare state has the real child's settled
  result (`settled`, the driver's own: a precompile settles at entry, any other child is
  `Frame.run` of its entered frame, then `settle`).
* `resume_room`, `resumedState_rel`: resuming the real caller and the bare one gives the same
  world, substate, trail, gas and return data; the real caller's stack is the status word on its
  rest, and its memory is its own with the child's output written to the output range.
* Compiled code that evaluates `settled` (a `call` node's run in a `#guard` or an executable) runs
  the table-driven driver: `FastRun`'s `@[csimp]` lemma `Frame.run_eq_runFast` replaces
  `Frame.run` in every module compiled after this import; the logic is unchanged.
* `run_spawn`: the caller's `Frame.run` across a spawn is its run from the resumed state, or the
  driver's own end, through `Frame.Run.callRan` and `callDone`; nothing about fuel.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- What a caller's settlement reads of a frame that halts exceptionally (`settle`, `resume`): its
state-gas meter, its trail, and whether RIPEMD-160's address is among its touched accounts. A
halted frame's gas is forfeit and its world and other substate are discarded. -/
structure HaltView where
  stateGas : StateGasMeter
  trail : Trail
  ripemd : Bool

/-- The halt view of a frame state. -/
def HaltView.of (s : Frame.State) : HaltView :=
  ⟨s.machine.stateGas, s.trail, s.substate.touchedAccounts.contains ripemd160Address⟩

/-- A memory of `msize` bytes holding `bs` from `off` (cut at `msize`), zero elsewhere: the
memory the lifter's `call` node gives the instruction. -/
def callMem (msize off : Nat) (bs : Bytes) : Memory :=
  ⟨((List.replicate off 0 ++ bs).take msize).toArray, msize, by simpa using Nat.min_le_left _ _⟩

theorem mb_callMem (msize off : Nat) (bs : Bytes) (j : Nat) :
    mb (callMem msize off bs) j =
      if j < msize ∧ off ≤ j ∧ j < off + bs.length then bs.getD (j - off) 0 else 0 := by
  simp only [mb, callMem, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take]
  by_cases h1 : j < msize
  · by_cases h2 : j < off
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [h1, h2, show ¬ off ≤ j by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      by_cases h3 : j < off + bs.length
      · simp [h1, h3, show off ≤ j by omega]
      · rw [List.getElem?_eq_none (by omega)]
        simp [h1, h3]
  · simp [h1]

/-- The bare state of a call: the stripped state `e` with exactly the operands `args` on the stack
and the memory `callMem msize off bs`. -/
def bareCall (e : Frame.State) (args : List U256) (msize off : Nat) (bs : Bytes) : Frame.State :=
  e.withMachine { e.machine with stack := args, memory := callMem msize off bs }

/-- A real frame state `t` and the bare state `b` of a message call: the same world, substate,
trail, gas, state-gas meter, return data and memory size; `b`'s stack is the top of `t`'s, `rest`
below it; `t`'s memory bytes are those of `M0` and `b`'s those of `B0`. -/
structure CallRel (rest : List U256) (M0 B0 : Memory) (t b : Frame.State) : Prop where
  world : t.world = b.world
  substate : t.substate = b.substate
  trail : t.trail = b.trail
  stack : t.machine.stack = b.machine.stack ++ rest
  gas : t.machine.gasLeft = b.machine.gasLeft
  stateGas : t.machine.stateGas = b.machine.stateGas
  returnData : t.machine.returnData = b.machine.returnData
  size : t.machine.memory.size = b.machine.memory.size
  mem : mb t.machine.memory = mb M0
  bmem : mb b.machine.memory = mb B0

/-- How a message operation ends on the real and the bare state: both halt, with the same halt
view (`HaltView`); or both go on with
related states, the bare one with memory of `N` bytes and no return data; or both spawn the same
message under the same pending target, returning into the window `[wo, wo + wl)`, with related
checkpoints, the bare one with an empty stack and memory of `N` bytes. -/
def OutRel (rest : List U256) (M0 B0 : Memory) (N wo wl : Nat) :
    MessageOp.Outcome → MessageOp.Outcome → Prop
  | .done (.error (_, t)), .done (.error (_, b)) => HaltView.of t = HaltView.of b
  | .done (.ok t), .done (.ok b) =>
    CallRel rest M0 B0 t b ∧ b.machine.memory.size = N ∧ b.machine.returnData = []
  | .spawn c p, .spawn c' p' =>
    c.message = c'.message ∧ p = p' ∧ CallRel rest M0 B0 c.checkpoint c'.checkpoint ∧
      c'.checkpoint.machine.stack = [] ∧ c'.checkpoint.machine.memory.size = N ∧
      p'.target = .call wo wl
  | _, _ => False

/-- Two computations that can halt: both halt with the same halt view, or both give related
values. -/
def RelE {α : Type} (P : α → α → Prop) :
    Except (ExceptionalHalt × Frame.State) α → Except (ExceptionalHalt × Frame.State) α → Prop
  | .error (_, t), .error (_, b) => HaltView.of t = HaltView.of b
  | .ok a, .ok b => P a b
  | _, _ => False

theorem CallRel.view {rest : List U256} {M0 B0 : Memory} {t b : Frame.State}
    (h : CallRel rest M0 B0 t b) : HaltView.of t = HaltView.of b := by
  simp only [HaltView.of, h.stateGas, h.trail, h.substate]

variable {rest : List U256} {M0 B0 : Memory} {N wo wl : Nat}

theorem ofExcept_bind {α : Type} {P : α → α → Prop} {x y : Except (ExceptionalHalt × Frame.State) α}
    {f g : α → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : RelE P x y) (hk : ∀ a b, P a b → OutRel rest M0 B0 N wo wl (.ofExcept (f a)) (.ofExcept (g b))) :
    OutRel rest M0 B0 N wo wl (.ofExcept (x >>= f)) (.ofExcept (y >>= g)) := by
  cases x with
  | error e => cases y with
    | error e' => obtain ⟨_, _⟩ := e; obtain ⟨_, _⟩ := e'; exact h
    | ok b => cases h
  | ok a => cases y with
    | error e' => cases h
    | ok b => exact hk a b h

theorem ofExcept_pure {o o' : MessageOp.Outcome} (h : OutRel rest M0 B0 N wo wl o o') :
    OutRel rest M0 B0 N wo wl (.ofExcept (pure o)) (.ofExcept (pure o')) := h

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

namespace CallRel
variable {t b : Frame.State}

theorem chargeGas (h : CallRel rest M0 B0 t b) (c : Nat) :
    RelE (fun t' b' => CallRel rest M0 B0 t' b' ∧ b'.machine.stack = b.machine.stack ∧
        b'.machine.memory = b.machine.memory)
      (t.chargeGas c) (b.chargeGas c) := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas safeSub
  rw [h.gas]
  by_cases hc : c ≤ b.machine.gasLeft
  · simp only [hc, ite_true, RelE, Frame.State.withMachine]
    exact ⟨⟨h.world, h.substate, h.trail, h.stack, rfl, h.stateGas, h.returnData, h.size, h.mem, h.bmem⟩,
      by first | trivial | rfl, by first | trivial | rfl⟩
  · simp only [hc, ite_false, RelE]
    exact h.view

theorem addAccessedAddress (h : CallRel rest M0 B0 t b) (a : Address) :
    CallRel rest M0 B0 (t.addAccessedAddress a) (b.addAccessedAddress a) :=
  ⟨h.world, by simp [Frame.State.addAccessedAddress, h.substate], h.trail, h.stack, h.gas, h.stateGas,
    h.returnData, h.size, h.mem, h.bmem⟩

theorem extend (h : CallRel rest M0 B0 t b) (p : List (Nat × Nat)) :
    CallRel rest M0 B0 (t.extendMemoryForAccesses p) (b.extendMemoryForAccesses p) :=
  ⟨h.world, h.substate, h.trail, h.stack, h.gas, h.stateGas, h.returnData,
    by simp [Frame.State.extendMemoryForAccesses, Machine.extendMemoryForAccesses, Memory.extends, h.size],
    h.mem, h.bmem⟩

theorem accessDelegation (h : CallRel rest M0 B0 t b) (rules : ForkRules) (a : Address) :
    (ForkRules.accessDelegation rules t a).1 = (ForkRules.accessDelegation rules b a).1 ∧
    (ForkRules.accessDelegation rules t a).2.1 = (ForkRules.accessDelegation rules b a).2.1 ∧
    (ForkRules.accessDelegation rules t a).2.2.1 = (ForkRules.accessDelegation rules b a).2.2.1 ∧
    (ForkRules.accessDelegation rules t a).2.2.2.1 = (ForkRules.accessDelegation rules b a).2.2.2.1 ∧
    CallRel rest M0 B0 (ForkRules.accessDelegation rules t a).2.2.2.2
      (ForkRules.accessDelegation rules b a).2.2.2.2 := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  simp only [Frame.State.code, Frame.State.account, Frame.State.state, Frame.State.accessedAddresses, h.world, h.substate]
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, h.addAccessedAddress _⟩
    · exact ⟨rfl, rfl, rfl, rfl, h⟩
  · exact ⟨rfl, rfl, rfl, rfl, h⟩

theorem withReturnData (h : CallRel rest M0 B0 t b) (rd : Bytes) :
    CallRel rest M0 B0 (t.withReturnData rd) (b.withReturnData rd) :=
  ⟨h.world, h.substate, h.trail, h.stack, h.gas, h.stateGas, rfl, h.size, h.mem, h.bmem⟩

theorem withGasLeft (h : CallRel rest M0 B0 t b) {g g' : Nat} (e : g = g') :
    CallRel rest M0 B0 (t.withGasLeft g) (b.withGasLeft g') := e ▸
  ⟨h.world, h.substate, h.trail, h.stack, rfl, h.stateGas, h.returnData, h.size, h.mem, h.bmem⟩

theorem push (h : CallRel rest M0 B0 t b) (x : U256) (hl : t.machine.stack.length < 1024)
    (hb : b.machine.stack.length < 1024) :
    RelE (fun t' b' => CallRel rest M0 B0 t' b' ∧ b'.machine.memory = b.machine.memory ∧
        b'.machine.returnData = b.machine.returnData)
      (t.push x) (b.push x) := by
  simp only [Frame.State.push, Frame.State.liftMachine, Machine.push, hl, hb, ite_true, RelE]
  exact ⟨⟨h.world, h.substate, h.trail, by simp [h.stack], h.gas, h.stateGas, h.returnData, h.size,
    h.mem, h.bmem⟩, rfl, rfl⟩

end CallRel

theorem sliceD_eq_of_mb {m m' : Memory} {i n : Nat}
    (h : ∀ k, k < n → mb m (i + k) = mb m' (i + k)) :
    m.data.sliceD i n 0 = m'.data.sliceD i n 0 := by
  have e1 := read_eq m i n
  have e2 := read_eq m' i n
  simp only [Memory.read] at e1 e2
  rw [e1, e2]
  exact List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

theorem prepareCall_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (ctx : CallContext)
    (gas : Nat) (value : U256) (caller target codeAddress : Address) (tv st : Bool)
    (ii is oi os : Nat) (code : ByteArray) (dp : Bool)
    (hin : ∀ k, k < is → mb M0 (ii + k) = mb B0 (ii + k)) (hroom : rest.length < 1024)
    (hb : b.machine.stack = []) (hsz : b.machine.memory.size = N) :
    OutRel rest M0 B0 N oi os
      (prepareCall.step ctx t gas value caller target codeAddress tv st ii is oi os code dp)
      (prepareCall.step ctx b gas value caller target codeAddress tv st ii is oi os code dp) := by
  unfold prepareCall.step
  split
  · refine ofExcept_bind (((h.withReturnData []).withGasLeft (by show t.machine.gasLeft + gas = b.machine.gasLeft + gas; rw [h.gas])).push 0 ?_ ?_) fun a b' ⟨hab, hm, hr⟩ => ⟨hab, by rw [hm]; exact hsz, hr⟩
    · show t.machine.stack.length < 1024
      rw [h.stack, hb]; exact hroom
    · show b.machine.stack.length < 1024
      rw [hb]; decide
  · refine ⟨?_, rfl, h.withReturnData [], hb, hsz, rfl⟩
    show callMessage _ _ _ _ _ _ _ _ (t.machine.memory.data.sliceD ii is 0) _ _ =
      callMessage _ _ _ _ _ _ _ _ (b.machine.memory.data.sliceD ii is 0) _ _
    rw [sliceD_eq_of_mb (m := t.machine.memory) (m' := b.machine.memory) (fun k hk => by
      rw [h.mem, h.bmem]; exact hin k hk)]


theorem CallRel.assert (p : Prop) [Decidable p] (x y : ExceptionalHalt × Frame.State)
    (hv : HaltView.of x.2 = HaltView.of y.2) :
    RelE (fun _ _ => True) (Except.assert p x) (Except.assert p y) := by
  obtain ⟨_, _⟩ := x; obtain ⟨_, _⟩ := y
  unfold Except.assert; split
  · trivial
  · exact hv

/-- The halt view of the state an instruction's check halts with, from whichever relation in
context relates it. -/
local macro "relview" : tactic => `(tactic| first
  | exact CallRel.view ‹_›
  | (rename_i hh; exact CallRel.view hh)
  | assumption)

theorem ite_rel {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} (e : c ↔ c')
    (h1 : c → OutRel rest M0 B0 N wo wl (.ofExcept x) (.ofExcept x'))
    (h2 : ¬ c → OutRel rest M0 B0 N wo wl (.ofExcept y) (.ofExcept y')) :
    OutRel rest M0 B0 N wo wl (.ofExcept (if c then x else y)) (.ofExcept (if c' then x' else y')) := by
  by_cases hc : c
  · have hc' := e.mp hc
    simp only [hc, hc', ↓reduceIte]
    exact h1 hc
  · have hc' : ¬ c' := fun h => hc (e.mpr h)
    simp only [hc, hc', ↓reduceIte]
    exact h2 hc

/-- The bare state after the pops, and the real one. -/
theorem CallRel.popped {t b : Frame.State} (h : CallRel rest M0 B0 t b) :
    CallRel rest M0 B0
      ⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩
      ⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ :=
  ⟨h.world, h.substate, h.trail, rfl, h.gas, h.stateGas, h.returnData, h.size, h.mem, h.bmem⟩

local macro "pops" : tactic => `(tactic| simp only [MessageOp.step, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress,
    Machine.pop, ok_bind, Frame.State.withMachine, List.cons_append, List.nil_append, *])

theorem staticcall_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a3.toNat → mb M0 (a2.toNat + k) = mb B0 (a2.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)])
      a4.toNat a5.toNat (MessageOp.step ctx t .staticcall) (MessageOp.step ctx b .staticcall) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  rcases hacc : ctx.block.rules.access with g | _ <;> simp only []
  · obtain ⟨e1, e2, e3, e4, h2⟩ := h1.accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation b1 a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine, hb1s]
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, 
      Machine.memoryExpansionCost, h2.gas, h1.size]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
    · show bv.machine.stack = []
      rw [hbv, hs2]
    · show memorySizeAfterAccesses bv.machine.memory.size _ = _
      rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
  · obtain ⟨e1, e2, e3, e4, h2⟩ := (h1.addAccessedAddress a1.toAddress).accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine]; exact hb1s
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
      Machine.memoryExpansionCost, h2.gas, h1.size, h1.substate]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
    · show bv.machine.stack = []
      rw [hbv, hs2]
    · show memorySizeAfterAccesses bv.machine.memory.size _ = _
      rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl

theorem delegatecall_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a3.toNat → mb M0 (a2.toNat + k) = mb B0 (a2.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)])
      a4.toNat a5.toNat (MessageOp.step ctx t .delegatecall) (MessageOp.step ctx b .delegatecall) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  rcases hacc : ctx.block.rules.access with g | _ <;> simp only []
  · obtain ⟨e1, e2, e3, e4, h2⟩ := h1.accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation b1 a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine, hb1s]
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost,
      Machine.memoryExpansionCost, h2.gas, h1.size]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
    · show bv.machine.stack = []
      rw [hbv, hs2]
    · show memorySizeAfterAccesses bv.machine.memory.size _ = _
      rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
  · obtain ⟨e1, e2, e3, e4, h2⟩ := (h1.addAccessedAddress a1.toAddress).accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine]; exact hb1s
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
      Machine.memoryExpansionCost, h2.gas, h1.size, h1.substate]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
    · show bv.machine.stack = []
      rw [hbv, hs2]
    · show memorySizeAfterAccesses bv.machine.memory.size _ = _
      rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl

theorem call_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 a6 : U256) (h : CallRel rest M0 B0 t b)
    (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5, a6])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a4.toNat → mb M0 (a3.toNat + k) = mb B0 (a3.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a3.toNat, a4.toNat), (a5.toNat, a6.toNat)])
      a5.toNat a6.toNat (MessageOp.step ctx t .call) (MessageOp.step ctx b .call) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  rcases hacc : ctx.block.rules.access with g | _ <;> simp only []
  · obtain ⟨e1, e2, e3, e4, h2⟩ := h1.accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation b1 a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine, hb1s]
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.account, Frame.State.state,
      Machine.memoryExpansionCost, h2.gas, h1.size, h2.world]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
    refine ite_rel (by simp only [
      
      hv.world]) (fun _ => ?_) (fun _ => ?_)
    · refine ofExcept_bind ((hv.extend _).push 0 ?_ ?_) fun a b' ⟨hab, hm, _⟩ => ?_
      · show tv.machine.stack.length < 1024
        rw [hv.stack, hbv, hs2]; exact hroom
      · show bv.machine.stack.length < 1024
        rw [hbv, hs2]; decide
      · refine ⟨(hab.withReturnData []).withGasLeft (by show a.machine.gasLeft + _ = b'.machine.gasLeft + _; rw [hab.gas]), ?_, rfl⟩
        show b'.machine.memory.size = _
        rw [hm]; show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
    · refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
      · show bv.machine.stack = []
        rw [hbv, hs2]
      · show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
  · obtain ⟨e1, e2, e3, e4, h2⟩ := (h1.addAccessedAddress a1.toAddress).accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine]; exact hb1s
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.account, Frame.State.state,
      Machine.memoryExpansionCost, Frame.State.accessedAddresses, h2.gas, h1.size, h2.world, h1.substate]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
    refine ite_rel (by simp only [
      
      hv.world]) (fun _ => ?_) (fun _ => ?_)
    · refine ofExcept_bind ((hv.extend _).push 0 ?_ ?_) fun a b' ⟨hab, hm, _⟩ => ?_
      · show tv.machine.stack.length < 1024
        rw [hv.stack, hbv, hs2]; exact hroom
      · show bv.machine.stack.length < 1024
        rw [hbv, hs2]; decide
      · refine ⟨(hab.withReturnData []).withGasLeft (by show a.machine.gasLeft + _ = b'.machine.gasLeft + _; rw [hab.gas]), ?_, rfl⟩
        show b'.machine.memory.size = _
        rw [hm]; show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
    · refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
      · show bv.machine.stack = []
        rw [hbv, hs2]
      · show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl

theorem callcode_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 a6 : U256) (h : CallRel rest M0 B0 t b)
    (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5, a6])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a4.toNat → mb M0 (a3.toNat + k) = mb B0 (a3.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a3.toNat, a4.toNat), (a5.toNat, a6.toNat)])
      a5.toNat a6.toNat (MessageOp.step ctx t .callcode) (MessageOp.step ctx b .callcode) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  rcases hacc : ctx.block.rules.access with g | _ <;> simp only []
  · obtain ⟨e1, e2, e3, e4, h2⟩ := h1.accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation b1 a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine, hb1s]
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.account, Frame.State.state,
      Machine.memoryExpansionCost, h2.gas, h1.size]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine ite_rel (by simp only [
      
      hv.world]) (fun _ => ?_) (fun _ => ?_)
    · refine ofExcept_bind ((hv.extend _).push 0 ?_ ?_) fun a b' ⟨hab, hm, _⟩ => ?_
      · show tv.machine.stack.length < 1024
        rw [hv.stack, hbv, hs2]; exact hroom
      · show bv.machine.stack.length < 1024
        rw [hbv, hs2]; decide
      · refine ⟨⟨hab.world, hab.substate, hab.trail, hab.stack,
          by show a.machine.gasLeft + _ = b'.machine.gasLeft + _; rw [hab.gas], hab.stateGas, rfl,
          hab.size, hab.mem, hab.bmem⟩, ?_, rfl⟩
        show b'.machine.memory.size = _
        rw [hm]; show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
    · refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
      · show bv.machine.stack = []
        rw [hbv, hs2]
      · show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
  · obtain ⟨e1, e2, e3, e4, h2⟩ := (h1.addAccessedAddress a1.toAddress).accessDelegation ctx.block.rules a1.toAddress
    have hs2 : (ctx.block.rules.accessDelegation (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.2.2.2.machine.stack = [] := by
      rw [ForkRules.accessDelegation_machine]; exact hb1s
    rw [e1, e2, e3, e4]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.account, Frame.State.state,
      Machine.memoryExpansionCost, Frame.State.accessedAddresses, h2.gas, h1.size, h1.substate]
    refine ofExcept_bind (h2.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine ite_rel (by simp only [
      
      hv.world]) (fun _ => ?_) (fun _ => ?_)
    · refine ofExcept_bind ((hv.extend _).push 0 ?_ ?_) fun a b' ⟨hab, hm, _⟩ => ?_
      · show tv.machine.stack.length < 1024
        rw [hv.stack, hbv, hs2]; exact hroom
      · show bv.machine.stack.length < 1024
        rw [hbv, hs2]; decide
      · refine ⟨⟨hab.world, hab.substate, hab.trail, hab.stack,
          by show a.machine.gasLeft + _ = b'.machine.gasLeft + _; rw [hab.gas], hab.stateGas, rfl,
          hab.size, hab.mem, hab.bmem⟩, ?_, rfl⟩
        show b'.machine.memory.size = _
        rw [hm]; show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl
    · refine prepareCall_rel (hv.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_
      · show bv.machine.stack = []
        rw [hbv, hs2]
      · show memorySizeAfterAccesses bv.machine.memory.size _ = _
        rw [hbvm, ForkRules.accessDelegation_machine]; subst hb1; rfl

namespace CallRel
variable {t b : Frame.State}

theorem recordAccountRead (h : CallRel rest M0 B0 t b) (rules : ForkRules) (a : Address) :
    CallRel rest M0 B0 (t.recordAccountRead rules a) (b.recordAccountRead rules a) :=
  ⟨h.world, h.substate, by simp [Frame.State.recordAccountRead, h.trail], h.stack, h.gas, h.stateGas,
    h.returnData, h.size, h.mem, h.bmem⟩

theorem delegationCost (h : CallRel rest M0 B0 t b) (rules : ForkRules) (a : Address) :
    ForkRules.delegationCost rules t a = ForkRules.delegationCost rules b a := by
  simp only [ForkRules.delegationCost, GasSchedule.delegationCost, Frame.State.code,
    Frame.State.account, Frame.State.state, Frame.State.accessedAddresses, h.world, h.substate]

theorem completeDelegationAccess (h : CallRel rest M0 B0 t b) (d : Bool) (a : Address) :
    (Jaune.completeDelegationAccess t d a).1 = (Jaune.completeDelegationAccess b d a).1 ∧
    CallRel rest M0 B0 (Jaune.completeDelegationAccess t d a).2 (Jaune.completeDelegationAccess b d a).2 := by
  unfold Jaune.completeDelegationAccess
  cases d
  · exact ⟨by simp [Frame.State.code, Frame.State.account, Frame.State.state, h.world], h⟩
  · exact ⟨by simp [Frame.State.code, Frame.State.account, Frame.State.state, h.world],
      h.addAccessedAddress a⟩

theorem drain (h : CallRel rest M0 B0 t b) :
    t.drainStateGasReservoir.1 = b.drainStateGasReservoir.1 ∧
    CallRel rest M0 B0 t.drainStateGasReservoir.2 b.drainStateGasReservoir.2 :=
  ⟨by simp [Machine.drainStateGasReservoir, h.stateGas],
    ⟨h.world, h.substate, h.trail, h.stack, h.gas,
      by simp [Machine.drainStateGasReservoir, h.stateGas],
      h.returnData, h.size, h.mem, h.bmem⟩⟩

theorem chargeStateGas (h : CallRel rest M0 B0 t b) (c : Nat) :
    RelE (fun t' b' => CallRel rest M0 B0 t' b' ∧ b'.machine.stack = b.machine.stack ∧
        b'.machine.memory = b.machine.memory)
      (t.chargeStateGas c) (b.chargeStateGas c) := by
  unfold Frame.State.chargeStateGas Frame.State.liftMachine Machine.chargeStateGas
  rw [h.gas, h.stateGas]
  by_cases h1 : c ≤ b.machine.stateGas.left
  · simp only [h1, ite_true, RelE, Frame.State.withMachine]
    exact ⟨⟨h.world, h.substate, h.trail, h.stack, rfl, rfl, h.returnData, h.size, h.mem, h.bmem⟩,
      by first | trivial | rfl, by first | trivial | rfl⟩
  · by_cases h2 : c - b.machine.stateGas.left ≤ b.machine.gasLeft
    · simp only [h1, h2, ite_true, ite_false, RelE, Frame.State.withMachine]
      exact ⟨⟨h.world, h.substate, h.trail, h.stack, rfl, rfl, h.returnData, h.size, h.mem, h.bmem⟩,
        by first | trivial | rfl, by first | trivial | rfl⟩
    · simp only [h1, h2, ite_false, RelE]
      exact h.view

theorem restoreChildGas (h : CallRel rest M0 B0 t b) (g r : Nat) :
    CallRel rest M0 B0 (t.restoreChildGas g r) (b.restoreChildGas g r) :=
  ⟨h.world, h.substate, h.trail, h.stack, by simp [Machine.restoreChildGas, h.gas],
    by simp [Machine.restoreChildGas, h.stateGas], h.returnData, h.size, h.mem, h.bmem⟩

theorem creditStateGasRefund (h : CallRel rest M0 B0 t b) (a : Nat) :
    CallRel rest M0 B0 (t.creditStateGasRefund a) (b.creditStateGasRefund a) :=
  ⟨h.world, h.substate, h.trail, h.stack, by simp [Machine.creditStateGasRefund, h.gas, h.stateGas],
    by simp [Machine.creditStateGasRefund, h.stateGas], h.returnData, h.size, h.mem, h.bmem⟩

end CallRel

theorem completeDelegationAccess_machine (s : Frame.State) (d : Bool) (a : Address) :
    (completeDelegationAccess s d a).2.machine = s.machine := by
  unfold completeDelegationAccess; cases d <;> rfl

theorem RelE.ite {α : Type} {P : α → α → Prop} {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : Except (ExceptionalHalt × Frame.State) α} (e : c ↔ c')
    (h1 : c → RelE P x x') (h2 : ¬ c → RelE P y y') :
    RelE P (if c then x else y) (if c' then x' else y') := by
  by_cases hc : c
  · have hc' := e.mp hc
    simp only [hc, hc', ↓reduceIte]
    exact h1 hc
  · have hc' : ¬ c' := fun h => hc (e.mpr h)
    simp only [hc, hc', ↓reduceIte]
    exact h2 hc

theorem prepareCallAmsterdam_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (ctx : CallContext)
    (state : StateGasRules) {gas gas' reservoir reservoir' : Nat} (value : U256) (caller target codeAddress : Address)
    (tv st : Bool) (ii is oi os : Nat) (code : ByteArray) (dp : Bool) {nac nac' ins ins' : Bool}
    (hin : ∀ k, k < is → mb M0 (ii + k) = mb B0 (ii + k)) (hroom : rest.length < 1024)
    (hb : b.machine.stack = []) (hsz : b.machine.memory.size = N) (eg : gas = gas')
    (er : reservoir = reservoir') (en : nac = nac') (ei : ins = ins') :
    OutRel rest M0 B0 N oi os
      (prepareCallAmsterdam.step ctx state t gas reservoir value caller target codeAddress tv st ii is oi os code dp nac ins)
      (prepareCallAmsterdam.step ctx state b gas' reservoir' value caller target codeAddress tv st ii is oi os code dp nac' ins') := by
  subst eg er en ei
  unfold prepareCallAmsterdam.step
  split
  · have h1 := (h.withReturnData []).restoreChildGas gas reservoir
    have h2 : CallRel rest M0 B0
        (if nac = true then ((t.withReturnData []).restoreChildGas gas reservoir).creditStateGasRefund state.newAccount
          else (t.withReturnData []).restoreChildGas gas reservoir)
        (if nac = true then ((b.withReturnData []).restoreChildGas gas reservoir).creditStateGasRefund state.newAccount
          else (b.withReturnData []).restoreChildGas gas reservoir) := by
      split
      · exact h1.creditStateGasRefund _
      · exact h1
    have hB : (if nac = true then ((b.withReturnData []).restoreChildGas gas reservoir).creditStateGasRefund state.newAccount
          else (b.withReturnData []).restoreChildGas gas reservoir).machine.stack = [] ∧
        (if nac = true then ((b.withReturnData []).restoreChildGas gas reservoir).creditStateGasRefund state.newAccount
          else (b.withReturnData []).restoreChildGas gas reservoir).machine.memory = b.machine.memory ∧
        (if nac = true then ((b.withReturnData []).restoreChildGas gas reservoir).creditStateGasRefund state.newAccount
          else (b.withReturnData []).restoreChildGas gas reservoir).machine.returnData = [] := by
      split <;> exact ⟨hb, rfl, rfl⟩
    refine ofExcept_bind (h2.push 0 ?_ ?_) fun a b' ⟨hab, hm, hr⟩ =>
      ⟨hab, by rw [hm, hB.2.1]; exact hsz, by rw [hr, hB.2.2]⟩
    · rw [h2.stack, hB.1]; exact hroom
    · rw [hB.1]; decide
  · refine ⟨?_, rfl, h.withReturnData [], hb, hsz, rfl⟩
    have e : (t.withReturnData []).memory.data.sliceD ii is 0 = (b.withReturnData []).memory.data.sliceD ii is 0 :=
      sliceD_eq_of_mb (m := t.machine.memory) (m' := b.machine.memory) (fun k hk => by
        rw [h.mem, h.bmem]; exact hin k hk)
    simp only [e]

theorem staticcallA_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a3.toNat → mb M0 (a2.toNat + k) = mb B0 (a2.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)])
      a4.toNat a5.toNat (MessageOp.step ctx t .staticcall) (MessageOp.step ctx b .staticcall) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hA := h1.addAccessedAddress a1.toAddress
  have hB := hA.recordAccountRead ctx.block.rules a1.toAddress
  rw [hA.delegationCost]
  have hC := hB.recordAccountRead ctx.block.rules (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  obtain ⟨e5, h5⟩ := hC.completeDelegationAccess
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).1
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  rw [e5]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Machine.memoryExpansionCost, h1.gas, h1.size, h1.substate, hB.gas, h5.gas]
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (h5.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine prepareCallAmsterdam_rel (hv.drain.2.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_ rfl
    (by simp [Machine.drainStateGasReservoir, hv.stateGas]) rfl rfl
  · show bv.machine.stack = []
    rw [hbv, completeDelegationAccess_machine]
    exact hb1s
  · show memorySizeAfterAccesses bv.machine.memory.size _ = _
    rw [hbvm, completeDelegationAccess_machine]; subst hb1; rfl

theorem delegatecallA_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a3.toNat → mb M0 (a2.toNat + k) = mb B0 (a2.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)])
      a4.toNat a5.toNat (MessageOp.step ctx t .delegatecall) (MessageOp.step ctx b .delegatecall) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hA := h1.addAccessedAddress a1.toAddress
  have hB := hA.recordAccountRead ctx.block.rules a1.toAddress
  rw [hA.delegationCost]
  have hC := hB.recordAccountRead ctx.block.rules (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  obtain ⟨e5, h5⟩ := hC.completeDelegationAccess
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).1
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  rw [e5]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Machine.memoryExpansionCost, h1.gas, h1.size, h1.substate, hB.gas, h5.gas]
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (h5.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine prepareCallAmsterdam_rel (hv.drain.2.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_ rfl
    (by simp [Machine.drainStateGasReservoir, hv.stateGas]) rfl rfl
  · show bv.machine.stack = []
    rw [hbv, completeDelegationAccess_machine]
    exact hb1s
  · show memorySizeAfterAccesses bv.machine.memory.size _ = _
    rw [hbvm, completeDelegationAccess_machine]; subst hb1; rfl

theorem callA_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 a6 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5, a6])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a4.toNat → mb M0 (a3.toNat + k) = mb B0 (a3.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a3.toNat, a4.toNat), (a5.toNat, a6.toNat)])
      a5.toNat a6.toNat (MessageOp.step ctx t .call) (MessageOp.step ctx b .call) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hA := h1.addAccessedAddress a1.toAddress
  have hB := hA.recordAccountRead ctx.block.rules a1.toAddress
  rw [hA.delegationCost]
  have hC := hB.recordAccountRead ctx.block.rules (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  obtain ⟨e5, h5⟩ := hC.completeDelegationAccess
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).1
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  rw [e5]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Machine.memoryExpansionCost, h1.gas, h1.size, h1.substate, hB.gas]
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (h5.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine ite_rel (by simp only [Frame.State.account, Frame.State.state, hv.world]) (fun _ => ?_) (fun _ => ?_)
  · refine ofExcept_bind (hv.chargeStateGas _) fun tw bw ⟨hw, hbw, hbwm⟩ => ?_
    simp only [hw.gas]
    refine ofExcept_bind (hw.chargeGas _) fun tx bx ⟨hx, hbx, hbxm⟩ => ?_
    refine prepareCallAmsterdam_rel (hx.drain.2.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_ rfl
      (by simp [Machine.drainStateGasReservoir, hx.stateGas])
      (by simp only [Frame.State.account, Frame.State.state, hv.world])
      (by simp only [Frame.State.account, Frame.State.state, 
        hx.world])
    · show bx.machine.stack = []
      rw [hbx, hbw, hbv, completeDelegationAccess_machine]
      exact hb1s
    · show memorySizeAfterAccesses bx.machine.memory.size _ = _
      rw [hbxm, hbwm, hbvm, completeDelegationAccess_machine]; subst hb1; rfl
  · simp only [hv.gas]
    refine ofExcept_bind (hv.chargeGas _) fun tx bx ⟨hx, hbx, hbxm⟩ => ?_
    refine prepareCallAmsterdam_rel (hx.drain.2.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_ rfl
      (by simp [Machine.drainStateGasReservoir, hx.stateGas])
      (by simp only [Frame.State.account, Frame.State.state, hv.world])
      (by simp only [Frame.State.account, Frame.State.state, 
        hx.world])
    · show bx.machine.stack = []
      rw [hbx, hbv, completeDelegationAccess_machine]
      exact hb1s
    · show memorySizeAfterAccesses bx.machine.memory.size _ = _
      rw [hbxm, hbvm, completeDelegationAccess_machine]; subst hb1; rfl

theorem callcodeA_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state) {t b : Frame.State}
    (a0 a1 a2 a3 a4 a5 a6 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3, a4, a5, a6])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a4.toNat → mb M0 (a3.toNat + k) = mb B0 (a3.toNat + k)) :
    OutRel rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a3.toNat, a4.toNat), (a5.toNat, a6.toNat)])
      a5.toNat a6.toNat (MessageOp.step ctx t .callcode) (MessageOp.step ctx b .callcode) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hA := h1.addAccessedAddress a1.toAddress
  have hB := hA.recordAccountRead ctx.block.rules a1.toAddress
  rw [hA.delegationCost]
  have hC := hB.recordAccountRead ctx.block.rules (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  obtain ⟨e5, h5⟩ := hC.completeDelegationAccess
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).1
    (ctx.block.rules.delegationCost (b1.addAccessedAddress a1.toAddress) a1.toAddress).2.1
  rw [e5]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Frame.State.account, Frame.State.state,
    Machine.memoryExpansionCost, h1.gas, h1.size, h1.substate, h1.world, hB.gas, h5.gas]
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine ofExcept_bind (h5.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine prepareCallAmsterdam_rel (hv.drain.2.extend _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin hroom ?_ ?_ rfl
    (by simp [Machine.drainStateGasReservoir, hv.stateGas]) rfl rfl
  · show bv.machine.stack = []
    rw [hbv, completeDelegationAccess_machine]
    exact hb1s
  · show memorySizeAfterAccesses bv.machine.memory.size _ = _
    rw [hbvm, completeDelegationAccess_machine]; subst hb1; rfl

/-! ## Entering and settling a child do not read the caller's machine -/

/-- The child's settled result, as Jaune's driver computes it: a precompile or a failed transfer
settles at entry, any other child runs its code with `Frame.run` and is settled. -/
def settled (child : Frame) : Except Fault Frame.Result :=
  match enter child with
  | .done r => r
  | .run cr => Frame.run cr >>= settle child

theorem enter_congr (m : Message) {c c' : Frame.State} (hw : c.world = c'.world)
    (hs : c.substate = c'.substate) (ht : c.trail = c'.trail) : enter ⟨m, c⟩ = enter ⟨m, c'⟩ := by
  obtain ⟨mc, w, s, t⟩ := c
  obtain ⟨mc', w', s', t'⟩ := c'
  simp only at hw hs ht
  subst hw hs ht
  rfl

theorem settle_congr (m : Message) {c c' : Frame.State} (hw : c.world = c'.world) :
    settle ⟨m, c⟩ = settle ⟨m, c'⟩ := by
  obtain ⟨mc, w, s, t⟩ := c
  obtain ⟨mc', w', s', t'⟩ := c'
  simp only at hw
  subst hw
  rfl

theorem settled_congr (m : Message) {c c' : Frame.State} (hw : c.world = c'.world)
    (hs : c.substate = c'.substate) (ht : c.trail = c'.trail) :
    settled ⟨m, c⟩ = settled ⟨m, c'⟩ := by
  unfold settled
  rw [enter_congr m hw hs ht, settle_congr m hw]

/-! ## Resuming -/

theorem resume_room (rules : ForkRules) (p : Pending) {s s' : Frame.State} (r : Frame.Result)
    (hs : s.machine.stack.length < 1024) (hs' : s'.machine.stack.length < 1024) :
    resume rules p s r = (resume rules p s' r).map (fun _ => .ok (resumedState rules p s r)) := by
  have h1 : (absorbMeters rules p s.machine r).stack.length < 1024 := by rw [absorbMeters_stack]; exact hs
  have h2 : (absorbMeters rules p s'.machine r).stack.length < 1024 := by rw [absorbMeters_stack]; exact hs'
  revert h1 h2
  cases r <;> intro h1 h2 <;> unfold resume <;> simp only [h1, h2, ite_true] <;> (repeat' split) <;>
    simp_all [Except.map, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      resumedState, returnedMachine]

/-- The caller after its child returns, from the bare caller: the same world, substate, trail,
gas and return data; the status word on top of the rest of its stack; and the child's output
written into its own memory. -/
theorem resumedState_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (rules : ForkRules)
    (oi os : Nat) (nac : Bool) (r : Frame.Result) :
    let pt := resumedState rules ⟨.call oi os, nac⟩ t r
    let pb := resumedState rules ⟨.call oi os, nac⟩ b r
    pt.world = pb.world ∧ pt.substate = pb.substate ∧ pt.trail = pb.trail ∧
      pt.machine.gasLeft = pb.machine.gasLeft ∧ pt.machine.stateGas = pb.machine.stateGas ∧
      pt.machine.returnData = pb.machine.returnData ∧
      pt.machine.stack = pb.machine.stack ++ rest ∧
      pt.machine.memory = t.machine.memory.write oi (r.output.take os) := by
  simp only [resumedState, returnedMachine, finishTarget, ReturnTarget.status]
  refine ⟨by rw [h.world], by rw [h.substate], by rw [h.trail], ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold absorbMeters <;> cases rules.stateGas <;>
    (try simp [h.gas, h.stateGas, h.stack, Machine.creditStateGasRefund, Machine.repayStateGasSpill]) <;>
    (repeat' split) <;> (try simp [])

theorem run_spawn {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child pending pc)) :
    Frame.run r = match resumeCaller r.context.block.rules child pending (settled child) with
      | .ok st => Frame.run ⟨pc, r.context, st⟩
      | .error out => out := by
  unfold settled
  cases he : enter child with
  | done res =>
    simp only []
    cases hr : resumeCaller r.context.block.rules child pending res with
    | ok st => exact Frame.Run.run_eq_of_prefix (.callDone hs he hr (.stop _))
    | error out => exact (Frame.run_iff _ _).mp ⟨.callDoneEnd hs he hr⟩
  | run cr =>
    simp only []
    cases hr : resumeCaller r.context.block.rules child pending (Frame.run cr >>= settle child) with
    | ok st => exact Frame.Run.run_eq_of_prefix (.callRan hs he (Frame.Run.canonical cr) hr (.stop _))
    | error out => exact (Frame.run_iff _ _).mp ⟨.callRanEnd hs he (Frame.Run.canonical cr) hr⟩

/-! ## The four call instructions -/

/-- How many operands a call-family instruction pops: `CALL` and `CALLCODE` seven, `DELEGATECALL`
and `STATICCALL` six; `none` for the two creations. -/
def callArity : MessageOp → Option Nat
  | .call | .callcode => some 7
  | .delegatecall | .staticcall => some 6
  | .create | .create2 => none

/-- How many operands a creation pops: `CREATE` three (value, offset, size), `CREATE2` four (and
the salt); `none` for the four calls. -/
def createArity : MessageOp → Option Nat
  | .create => some 3
  | .create2 => some 4
  | _ => none

/-- The position of the input offset among the operands; the input size, the output offset and
the output size follow it. A creation's input is its init code; it has no output range, and the
operands it reads past the size are past its own (`callArg` reads them as zero) or the salt. -/
def callInPos : MessageOp → Nat
  | .call | .callcode => 3
  | .delegatecall | .staticcall => 2
  | .create | .create2 => 1

/-- The operand at `callInPos op + k`, as a number. -/
def callArg (op : MessageOp) (args : List U256) (k : Nat) : Nat := (args.getD (callInPos op + k) 0).toNat

/-- **A call instruction does not read the stack below its operands, nor the memory outside its
input range.** On a real frame state `t` and a bare one `b` with the same world, substate, trail,
gas and return data, the same memory size, the operands alone on `b`'s stack and the same input
bytes, `MessageOp.step` ends both the same way: both halt, or both go on with related states, or
both spawn the same message with related checkpoints. -/
theorem step_rel {ctx : CallContext} {op : MessageOp} {n : Nat} (hop : callArity op = some n)
    {t b : Frame.State} {args : List U256} (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = args)
    (hn : args.length = n) (hroom : rest.length < 1024)
    (hin : ∀ k, k < callArg op args 1 → mb M0 (callArg op args 0 + k) = mb B0 (callArg op args 0 + k)) :
    OutRel rest M0 B0
      (memorySizeAfterAccesses b.machine.memory.size
        [(callArg op args 0, callArg op args 1), (callArg op args 2, callArg op args 3)])
      (callArg op args 2) (callArg op args 3) (MessageOp.step ctx t op) (MessageOp.step ctx b op) := by
  cases op <;> simp only [callArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;>
    rcases args with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨a5,_|⟨a6,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hn) <;>
    simp only [callArg, callInPos, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at hin ⊢ <;>
    rcases hsg : ctx.block.rules.stateGas with _ | state
  · exact call_rel ctx hsg _ _ _ _ _ _ _ h hb hroom hin
  · exact callA_rel ctx state hsg _ _ _ _ _ _ _ h hb hroom hin
  · exact callcode_rel ctx hsg _ _ _ _ _ _ _ h hb hroom hin
  · exact callcodeA_rel ctx state hsg _ _ _ _ _ _ _ h hb hroom hin
  · exact delegatecall_rel ctx hsg _ _ _ _ _ _ h hb hroom hin
  · exact delegatecallA_rel ctx state hsg _ _ _ _ _ _ h hb hroom hin
  · exact staticcall_rel ctx hsg _ _ _ _ _ _ h hb hroom hin
  · exact staticcallA_rel ctx state hsg _ _ _ _ _ _ h hb hroom hin

/-! ## The child's entry -/

/-- A child that runs code starts at its first instruction, in its message's context, with an
empty stack, an empty memory and no return data. This is what the callee's own statement
(`run_entry`, `trace_entry`) needs of the state it starts in. -/
theorem enter_run {child : Frame} {cr : Frame.Running} (h : enter child = .run cr) :
    cr.pc = 0 ∧ cr.context = child.message.context ∧ cr.state.machine.stack = [] ∧
      cr.state.machine.memory = .empty ∧ cr.state.machine.returnData = [] ∧
      cr.state.machine.gasLeft = child.message.gas := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Precompiles -/

/-- What a precompile is given: the call data, the gas and the fork of its message. -/
def precompileInput (m : Message) : PrecompileInput :=
  { calldata := m.context.calldata, gasLeft := m.gas, fork := m.context.block.fork }

/-- **A call to a precompile settles at entry, as the precompile's own function.** For a call
whose code address is a precompile at the fork (and precompiles are not disabled for it) and
whose value transfer succeeds, the settled result is `Precompile.run` on the call data and the
gas, then settled as Jaune settles any frame. Who discharges the hypotheses: `hk` and `ha` by
`MessageOp.step_spawn_cases` for a child a call instruction spawned; `hp` and `ht` are the facts
of the call (the target and the caller's balance). -/
theorem settled_precompile {child : Frame} {a : Address} {w : World}
    (ha : child.message.codeAddress = some a)
    (hp : (!child.message.disablePrecompiles && child.message.context.block.rules.isPrecompile a) = true)
    (ht : child.message.transfer child.enteredWorld = .ok w) :
    settled child =
      Frame.Exit.ofPrecompileResult (Frame.entered child child.startState w).state
        (Precompile.run (precompileInput child.message) a) >>= settle child := by
  unfold settled enter enterWith
  simp only [ht, ha, hp, ite_true]
  rfl

/-- **The record of a precompile call in closed form.** Whether it failed, the bytes it returns
and the gas it hands back are functions of `Precompile.run` on the call data and the gas alone:
the record a coprocessor or a native-field circuit supplies per precompile. A fault of the
precompile is a fault of the run. -/
theorem precompile_record {child : Frame} {a : Address} {w : World}
    (hk : child.message.kind = .call) (ha : child.message.codeAddress = some a)
    (hp : (!child.message.disablePrecompiles && child.message.context.block.rules.isPrecompile a) = true)
    (ht : child.message.transfer child.enteredWorld = .ok w) :
    (settled child).map (fun r => (r.failed, r.output, r.gasLeft)) =
      match Precompile.run (precompileInput child.message) a with
      | .ok cost out => .ok (false, out, child.message.gas - cost)
      | .error (.halt _) _ => .ok (true, [], 0)
      | .error .revert cost => .ok (true, [], child.message.gas - cost)
      | .error (.crypto r) _ => .error (.crypto r)
      | .error (.internal r) _ => .error (.internal r) := by
  rw [settled_precompile ha hp ht]
  cases Precompile.run (precompileInput child.message) a with
  | ok cost out =>
    simp [Frame.Exit.ofPrecompileResult, settle, hk, bind, Except.bind, Except.map,
      Frame.Result.ofSuccess, Frame.Result.failed, Frame.Result.output, Frame.Result.gasLeft,
      Frame.entered, Frame.startState]
  | error reason cost =>
    cases reason <;>
    simp [Frame.Exit.ofPrecompileResult, settle, bind, Except.bind, Except.map,
      Frame.Result.failed, Frame.Result.output, Frame.Result.gasLeft, Frame.entered, Frame.startState] <;>
    split <;> simp [Machine.restoreStateGas]
