-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymCallStep

/-!
# A creation on a bare machine

`CREATE` and `CREATE2` lift as the lifter's `call` node (`Tree.call` with a creation as its
operation): Jaune's own `MessageOp.step` on a machine that holds only the operands and a memory of
the frame's size with the init code at its offset, the child's settled result from Jaune
(`settled`: the init code's `Frame.run`, then `settle`, which charges and deposits the returned
code), and Jaune's resumption. This module proves the facts about Jaune that make that node the
instruction on the real frame, as `SymCall.lean` does for the four calls.

* `createStep_rel`: `MessageOp.step` of `CREATE` and `CREATE2`, on every fork (with and without
  state gas), reads neither the stack below its operands nor the memory outside the init code's
  range. On a real state and a bare one related by `CallRel` both halt, or both go on with related
  states, or both spawn the same message (the init code, the new address, the endowment, the
  gas) with related checkpoints and a creation's return target (`CreateOut`). The new address is
  Jaune's: `computeContractAddress` of the creator and its nonce, or `create2NewAddress` of the
  creator, the salt and the Keccak hash of the init code, read from the bare state, whose world
  and init code bytes are the real one's.
* `resumedState_create_rel`: resuming after a creation gives the real and the bare caller the same
  world, substate, trail, gas and return data; the real caller's stack is the status word (the
  new address, or zero) on its rest, and its memory is its own.
* `create_cont` (with `createStep_cont` for the lifter's `createStep`): the instruction is its node.
* `settle_create_deposit`: the record of a creation whose settlement succeeds has the init code's
  output as the new account's code in the settled world.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- How a creation ends on the real and the bare state: both halt, with the same halt view; or
both go on with related
states, the bare one with memory of `N` bytes and no return data; or both spawn the same message
under the same pending creation target, with related checkpoints, the bare one with an empty stack
and memory of `N` bytes. -/
def CreateOut (rest : List U256) (M0 B0 : Memory) (N : Nat) :
    MessageOp.Outcome → MessageOp.Outcome → Prop
  | .done (.error (_, t)), .done (.error (_, b)) => HaltView.of t = HaltView.of b
  | .done (.ok t), .done (.ok b) =>
    CallRel rest M0 B0 t b ∧ b.machine.memory.size = N ∧ b.machine.returnData = []
  | .spawn c p, .spawn c' p' =>
    c.message = c'.message ∧ p = p' ∧ CallRel rest M0 B0 c.checkpoint c'.checkpoint ∧
      c'.checkpoint.machine.stack = [] ∧ c'.checkpoint.machine.memory.size = N ∧
      ∃ a, p'.target = .create a
  | _, _ => False

variable {rest : List U256} {M0 B0 : Memory} {N : Nat}

/-- The halt view of the state a check halts with, from whichever relation in context relates
it. -/
local macro "relview" : tactic => `(tactic| first
  | exact CallRel.view ‹_›
  | (rename_i hh; exact CallRel.view hh)
  | assumption)

theorem CreateOut.bind {α : Type} {P : α → α → Prop} {x y : Except (ExceptionalHalt × Frame.State) α}
    {f g : α → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : RelE P x y) (hk : ∀ a b, P a b → CreateOut rest M0 B0 N (.ofExcept (f a)) (.ofExcept (g b))) :
    CreateOut rest M0 B0 N (.ofExcept (x >>= f)) (.ofExcept (y >>= g)) := by
  cases x with
  | error e => cases y with
    | error e' => obtain ⟨_, _⟩ := e; obtain ⟨_, _⟩ := e'; exact h
    | ok b => cases h
  | ok a => cases y with
    | error e' => cases h
    | ok b => exact hk a b h

theorem CreateOut.ite {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} (e : c ↔ c')
    (h1 : c → CreateOut rest M0 B0 N (.ofExcept x) (.ofExcept x'))
    (h2 : ¬ c → CreateOut rest M0 B0 N (.ofExcept y) (.ofExcept y')) :
    CreateOut rest M0 B0 N (.ofExcept (if c then x else y)) (.ofExcept (if c' then x' else y')) := by
  by_cases hc : c
  · have hc' := e.mp hc
    simp only [hc, hc', ↓reduceIte]
    exact h1 hc
  · have hc' : ¬ c' := fun h => hc (e.mpr h)
    simp only [hc, hc', ↓reduceIte]
    exact h2 hc

namespace CallRel
variable {t b : Frame.State}

theorem incrementNonce (h : CallRel rest M0 B0 t b) (a : Address) :
    CallRel rest M0 B0 (t.incrementNonce a) (b.incrementNonce a) :=
  ⟨by simp only [Frame.State.incrementNonce, Frame.State.clearStorageWritesIfEmpty, Frame.State.withWorld,
      Frame.State.withState, h.world], h.substate, h.trail, h.stack, h.gas, h.stateGas,
    h.returnData, h.size, h.mem, h.bmem⟩

theorem withhold (h : CallRel rest M0 B0 t b) :
    t.machine.withholdCreateGas.1 = b.machine.withholdCreateGas.1 ∧
      CallRel rest M0 B0 (t.withMachine t.machine.withholdCreateGas.2)
        (b.withMachine b.machine.withholdCreateGas.2) :=
  ⟨by simp [Machine.withholdCreateGas, h.gas],
    ⟨h.world, h.substate, h.trail, h.stack, by simp [Machine.withholdCreateGas, h.gas], h.stateGas,
      h.returnData, h.size, h.mem, h.bmem⟩⟩

theorem drainFst (h : CallRel rest M0 B0 t b) :
    t.machine.drainStateGasReservoir.1 = b.machine.drainStateGasReservoir.1 := by
  simp [Machine.drainStateGasReservoir, h.stateGas]

theorem chargeStateGas' (h : CallRel rest M0 B0 t b) (c : Nat) :
    RelE (fun t' b' => CallRel rest M0 B0 t' b' ∧ b'.machine.stack = b.machine.stack ∧
        b'.machine.memory = b.machine.memory ∧ b'.machine.returnData = b.machine.returnData)
      (t.chargeStateGas c) (b.chargeStateGas c) := by
  unfold Frame.State.chargeStateGas Frame.State.liftMachine Machine.chargeStateGas
  rw [h.gas, h.stateGas]
  by_cases h1 : c ≤ b.machine.stateGas.left
  · simp only [h1, ite_true, RelE, Frame.State.withMachine]
    exact ⟨⟨h.world, h.substate, h.trail, h.stack, rfl, rfl, h.returnData, h.size, h.mem, h.bmem⟩,
      by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl⟩
  · by_cases h2 : c - b.machine.stateGas.left ≤ b.machine.gasLeft
    · simp only [h1, h2, ite_true, ite_false, RelE, Frame.State.withMachine]
      exact ⟨⟨h.world, h.substate, h.trail, h.stack, rfl, rfl, h.returnData, h.size, h.mem, h.bmem⟩,
        by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl⟩
    · simp only [h1, h2, ite_false, RelE]
      exact h.view

/-- Pushing the failure status: the bare state's memory and return data are kept. -/
theorem pushZero (h : CallRel rest M0 B0 t b) (hroom : rest.length < 1024) (hb : b.machine.stack = [])
    (hrd : b.machine.returnData = []) (hsz : b.machine.memory.size = N) :
    CreateOut rest M0 B0 N (.ofExcept (t.push 0 >>= fun s => pure (.done (.ok s))))
      (.ofExcept (b.push 0 >>= fun s => pure (.done (.ok s)))) :=
  CreateOut.bind (h.push 0 (by rw [h.stack, hb]; exact hroom) (by rw [hb]; decide))
    fun _ _ ⟨hab, hm, hr⟩ => ⟨hab, by rw [hm]; exact hsz, by rw [hr]; exact hrd⟩

end CallRel

theorem sliceD_of_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) {ii is : Nat}
    (hin : ∀ k, k < is → mb M0 (ii + k) = mb B0 (ii + k)) :
    t.machine.memory.data.sliceD ii is 0 = b.machine.memory.data.sliceD ii is 0 :=
  sliceD_eq_of_mb (fun k hk => by rw [h.mem, h.bmem]; exact hin k hk)

/-- `generic_create` before state gas, on related states. -/
theorem prepareCreate_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (ctx : CallContext)
    (endowment : U256) {a a' : Address} (ha : a = a') (ii is : Nat)
    (hin : ∀ k, k < is → mb M0 (ii + k) = mb B0 (ii + k)) (hroom : rest.length < 1024)
    (hb : b.machine.stack = []) (hsz : b.machine.memory.size = N) :
    CreateOut rest M0 B0 N (prepareCreate.step ctx t endowment a ii is)
      (prepareCreate.step ctx b endowment a' ii is) := by
  subst ha
  unfold prepareCreate.step
  simp only [Frame.State.memory, sliceD_of_rel h hin, Frame.State.gasLeft, h.gas]
  refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  have h1 := (h.withGasLeft (g := b.machine.gasLeft - except64th b.machine.gasLeft)
    (g' := b.machine.gasLeft - except64th b.machine.gasLeft) rfl)
  refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  have h2 := h1.withReturnData []
  refine CreateOut.ite (by simp only [Frame.State.account, Frame.State.state, h2.world]) (fun _ => ?_) (fun _ => ?_)
  · exact (h2.withGasLeft (by simp only [h2.gas])).pushZero hroom hb rfl hsz
  · have h3 := (h2.incrementNonce ctx.recipient).addAccessedAddress a
    refine CreateOut.ite (by simp only [Frame.State.account, Frame.State.state, h3.world]) (fun _ => ?_) (fun _ => ?_)
    · exact h3.pushZero hroom hb rfl hsz
    · exact ⟨rfl, rfl, h3, hb, hsz, a, rfl⟩

/-- `generic_create` under state gas, on related states. -/
theorem prepareCreateAmsterdam_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (ctx : CallContext)
    (state : StateGasRules) (endowment : U256) {a a' : Address} (ha : a = a') (ii is : Nat)
    (hin : ∀ k, k < is → mb M0 (ii + k) = mb B0 (ii + k)) (hroom : rest.length < 1024)
    (hb : b.machine.stack = []) (hsz : b.machine.memory.size = N) :
    CreateOut rest M0 B0 N (prepareCreateAmsterdam.step ctx state t endowment a ii is)
      (prepareCreateAmsterdam.step ctx state b endowment a' ii is) := by
  subst ha
  unfold prepareCreateAmsterdam.step
  simp only [Frame.State.memory, sliceD_of_rel h hin]
  have h2 := (h.withReturnData []).recordAccountRead ctx.block.rules ctx.recipient
  refine CreateOut.ite (by simp only [Frame.State.account, Frame.State.state, h2.world]) (fun _ => ?_) (fun _ => ?_)
  · exact h2.pushZero hroom hb rfl hsz
  · have h3 := (h2.addAccessedAddress a).recordAccountRead ctx.block.rules a
    generalize ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient (t.withReturnData [])).addAccessedAddress
      a).recordAccountRead ctx.block.rules a = T3 at h3 ⊢
    generalize hB3e : ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient (b.withReturnData [])).addAccessedAddress
      a).recordAccountRead ctx.block.rules a = B3 at h3 ⊢
    have hB3 : B3.machine.stack = [] ∧ B3.machine.memory.size = N ∧ B3.machine.returnData = [] := by
      rw [← hB3e]; exact ⟨hb, hsz, rfl⟩
    have e3 : (T3.account a).isEmpty = (B3.account a).isEmpty := by
      simp only [Frame.State.account, Frame.State.state, h3.world]
    simp only [e3]
    by_cases hc : (B3.account a).isEmpty
    · simp only [hc, ↓reduceIte]
      refine CreateOut.bind (h3.chargeStateGas' _) fun tv bv ⟨hv, hbv, hbvm, hbvr⟩ => ?_
      obtain ⟨e4, h4⟩ := hv.withhold
      refine CreateOut.ite (by simp only [Frame.State.account, Frame.State.state, h4.world]) (fun _ => ?_) (fun _ => ?_)
      · exact (h4.incrementNonce ctx.recipient).pushZero hroom
          (by show bv.machine.stack = []; rw [hbv]; exact hB3.1)
          (by show bv.machine.returnData = []; rw [hbvr]; exact hB3.2.2)
          (by show bv.machine.memory.size = N; rw [hbvm]; exact hB3.2.1)
      · have e5 := h4.drainFst
        exact ⟨by simp only [e4, e5], rfl, h4.drain.2.incrementNonce ctx.recipient,
          by show bv.machine.stack = []; rw [hbv]; exact hB3.1,
          by show bv.machine.memory.size = N; rw [hbvm]; exact hB3.2.1, a, rfl⟩
    · simp only [hc, ↓reduceIte]
      obtain ⟨e4, h4⟩ := h3.withhold
      refine CreateOut.ite (by simp only [Frame.State.account, Frame.State.state, h4.world]) (fun _ => ?_) (fun _ => ?_)
      · exact (h4.incrementNonce ctx.recipient).pushZero hroom hB3.1 hB3.2.2 hB3.2.1
      · have e5 := h4.drainFst
        exact ⟨by simp only [e4, e5], rfl, h4.drain.2.incrementNonce ctx.recipient, hB3.1, hB3.2.1, a, rfl⟩

local macro "pops" : tactic => `(tactic| simp only [MessageOp.step, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress,
    Machine.pop, ok_bind, Frame.State.withMachine, List.cons_append, List.nil_append, *])

theorem create_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a2.toNat → mb M0 (a1.toNat + k) = mb B0 (a1.toNat + k)) :
    CreateOut rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a1.toNat, a2.toNat)])
      (MessageOp.step ctx t .create) (MessageOp.step ctx b .create) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: rest := by rw [h.stack, hb]; rfl
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hb1z : b1.machine.memory.size = b.machine.memory.size := by rw [← hb1]
  simp only [Frame.State.memoryExpansionCost, Machine.memoryExpansionCost, h1.size]
  refine CreateOut.bind (h1.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine prepareCreate_rel (hv.extend _) _ _
    (by simp only [Frame.State.account, Frame.State.state, hv.world]) _ _ hin hroom (by show bv.machine.stack = []; rw [hbv, hb1s]) ?_
  show memorySizeAfterAccesses bv.machine.memory.size _ = _
  rw [hbvm, hb1z]

theorem createA_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state)
    {t b : Frame.State} (a0 a1 a2 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a2.toNat → mb M0 (a1.toNat + k) = mb B0 (a1.toNat + k)) :
    CreateOut rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a1.toNat, a2.toNat)])
      (MessageOp.step ctx t .create) (MessageOp.step ctx b .create) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: rest := by rw [h.stack, hb]; rfl
  simp only [MessageOp.step, hn]
  refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  have h1 := h.popped
  pops
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have hb1s : b1.machine.stack = [] := by rw [← hb1]
  have hb1z : b1.machine.memory.size = b.machine.memory.size := by rw [← hb1]
  simp only [Frame.State.memoryExpansionCost, Machine.memoryExpansionCost, h1.size]
  refine CreateOut.bind (h1.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
  refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
  refine prepareCreateAmsterdam_rel (hv.extend _) _ _ _
    (by simp only [Frame.State.account, Frame.State.state, hv.world]) _ _ hin hroom (by show bv.machine.stack = []; rw [hbv, hb1s]) ?_
  show memorySizeAfterAccesses bv.machine.memory.size _ = _
  rw [hbvm, hb1z]

theorem create2_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 a1 a2 a3 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a2.toNat → mb M0 (a1.toNat + k) = mb B0 (a1.toNat + k)) :
    CreateOut rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a1.toNat, a2.toNat)])
      (MessageOp.step ctx t .create2) (MessageOp.step ctx b .create2) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: rest := by rw [h.stack, hb]; rfl
  simp only [MessageOp.step]
  by_cases hc2 : ctx.block.rules.opcodes.create2 = true
  · simp only [hc2, ite_true]
    have h1 := h.popped
    pops
    generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
    generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
    have hb1s : b1.machine.stack = [] := by rw [← hb1]
    have hb1z : b1.machine.memory.size = b.machine.memory.size := by rw [← hb1]
    simp only [Frame.State.memoryExpansionCost, Machine.memoryExpansionCost, h1.size]
    refine CreateOut.bind (h1.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine prepareCreate_rel (hv.extend _) _ _
      (congrArg (create2NewAddress _ _) (sliceD_of_rel (hv.extend _) hin)) _ _ hin hroom
      (by show bv.machine.stack = []; rw [hbv, hb1s]) ?_
    show memorySizeAfterAccesses bv.machine.memory.size _ = _
    rw [hbvm, hb1z]
  · simp only [hc2, Bool.false_eq_true, ite_false]
    exact h.view

theorem create2A_rel (ctx : CallContext) (state : StateGasRules) (hn : ctx.block.rules.stateGas = some state)
    {t b : Frame.State} (a0 a1 a2 a3 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0, a1, a2, a3])
    (hroom : rest.length < 1024) (hin : ∀ k, k < a2.toNat → mb M0 (a1.toNat + k) = mb B0 (a1.toNat + k)) :
    CreateOut rest M0 B0 (memorySizeAfterAccesses b.machine.memory.size [(a1.toNat, a2.toNat)])
      (MessageOp.step ctx t .create2) (MessageOp.step ctx b .create2) := by
  have ht : t.machine.stack = a0 :: a1 :: a2 :: a3 :: rest := by rw [h.stack, hb]; rfl
  simp only [MessageOp.step]
  by_cases hc2 : ctx.block.rules.opcodes.create2 = true
  · simp only [hc2, ite_true, hn]
    refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
    have h1 := h.popped
    pops
    generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
    generalize hb1 : (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
    have hb1s : b1.machine.stack = [] := by rw [← hb1]
    have hb1z : b1.machine.memory.size = b.machine.memory.size := by rw [← hb1]
    simp only [Frame.State.memoryExpansionCost, Machine.memoryExpansionCost, h1.size]
    refine CreateOut.bind (h1.chargeGas _) fun tv bv ⟨hv, hbv, hbvm⟩ => ?_
    refine CreateOut.bind (CallRel.assert _ _ _ (by relview)) fun _ _ _ => ?_
    refine prepareCreateAmsterdam_rel (hv.extend _) _ _ _
      (congrArg (create2NewAddress _ _) (sliceD_of_rel (hv.extend _) hin)) _ _ hin hroom
      (by show bv.machine.stack = []; rw [hbv, hb1s]) ?_
    show memorySizeAfterAccesses bv.machine.memory.size _ = _
    rw [hbvm, hb1z]
  · simp only [hc2, Bool.false_eq_true, ite_false]
    exact h.view

/-- **A creation does not read the stack below its operands, nor the memory outside its init
code.** On a real frame state `t` and a bare one `b` with the same world, substate, trail, gas and
return data, the same memory size, the operands alone on `b`'s stack and the same init code bytes,
`MessageOp.step` of `CREATE` or `CREATE2` ends both the same way, at every fork: both halt, or both
go on with related states, or both spawn the same message with related checkpoints. -/
theorem createStep_rel {ctx : CallContext} {op : MessageOp} {n : Nat} (hop : createArity op = some n)
    {t b : Frame.State} {args : List U256} (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = args)
    (hn : args.length = n) (hroom : rest.length < 1024)
    (hin : ∀ k, k < callArg op args 1 → mb M0 (callArg op args 0 + k) = mb B0 (callArg op args 0 + k)) :
    CreateOut rest M0 B0
      (memorySizeAfterAccesses b.machine.memory.size [(callArg op args 0, callArg op args 1)])
      (MessageOp.step ctx t op) (MessageOp.step ctx b op) := by
  cases op <;> simp only [createArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;>
    rcases args with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨_,_⟩⟩⟩⟩⟩ <;>
    (try simp at hn) <;>
    simp only [callArg, callInPos, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at hin ⊢ <;>
    rcases hsg : ctx.block.rules.stateGas with _ | state
  · exact create_rel ctx hsg _ _ _ h hb hroom hin
  · exact createA_rel ctx state hsg _ _ _ h hb hroom hin
  · exact create2_rel ctx hsg _ _ _ _ h hb hroom hin
  · exact create2A_rel ctx state hsg _ _ _ _ h hb hroom hin

/-! ## Resuming after a creation -/

/-- The creator after its child returns, from the bare creator: the same world, substate, trail,
gas and return data; the status word on top of the rest of its stack; its memory its own. -/
theorem resumedState_create_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (rules : ForkRules)
    (a : Address) (nac : Bool) (r : Frame.Result) :
    let pt := resumedState rules ⟨.create a, nac⟩ t r
    let pb := resumedState rules ⟨.create a, nac⟩ b r
    pt.world = pb.world ∧ pt.substate = pb.substate ∧ pt.trail = pb.trail ∧
      pt.machine.gasLeft = pb.machine.gasLeft ∧ pt.machine.stateGas = pb.machine.stateGas ∧
      pt.machine.returnData = pb.machine.returnData ∧
      pt.machine.stack = pb.machine.stack ++ rest ∧
      pt.machine.memory = t.machine.memory := by
  simp only [resumedState, returnedMachine, finishTarget, ReturnTarget.status]
  refine ⟨by rw [h.world], by rw [h.substate], by rw [h.trail], ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold absorbMeters <;> cases rules.stateGas <;>
    (try simp [h.gas, h.stateGas, h.stack, Machine.creditStateGasRefund, Machine.repayStateGasSpill]) <;>
    (repeat' split) <;> (try simp [])

/-! ## A creation is its node -/

/-- The symbolic state after a creation. -/
def createPost (σ : SymState) (rest : List Expr) (io : Expr) (is i : Nat) : SymState :=
  { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
           msize := σ.msize.grows [(io, is % W)] }

/-- A creation's operands as the instruction reads them: the init code's offset and size, and no
output range. -/
theorem createArg_lits {env : Env} {op : MessageOp} {m : Nat} (hop : createArity op = some m)
    {v io : Expr} {is : Nat} {more : List Expr} {args : List Expr}
    (hargs : args = v :: io :: .lit is :: more) (hn : args.length = m) :
    callArg op (args.map (·.eval env)) 0 = (io.eval env).toNat ∧ callArg op (args.map (·.eval env)) 1 = is % W ∧
      callArg op (args.map (·.eval env)) 3 = 0 := by
  subst hargs
  have hm : more.length + 3 = m := by simp at hn; omega
  cases op <;> simp only [createArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;>
    simp only [callArg, callInPos, List.map_cons, List.getD_cons_succ, List.getD_cons_zero] <;>
    refine ⟨trivial, lit_toNat is, ?_⟩
  · have : more = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [List.getD]; rfl
  · obtain ⟨x, rfl⟩ : ∃ x, more = [x] := by
      match more, hm with
      | [x], _ => exact ⟨x, rfl⟩
    simp [List.getD]; rfl

/-- What the creator is after the creation, from the bare creator's state `b` the node goes on
with: the frame matches the post-creation symbolic state wherever the node's checks pass. -/
theorem match_post_create {env : Env} {σ : SymState} {s t b : Frame.State} {rest : List Expr}
    {io : Expr} {is i : Nat} (hm : Match env σ s)
    (hstack : t.machine.stack = b.machine.stack ++ rest.map (Expr.eval env))
    (hlen : rest.length < 1024) (hmem : mb t.machine.memory = mb s.machine.memory)
    (hsize : t.machine.memory.size = memorySizeAfterAccesses (σ.msize.eval env) [((io.eval env).toNat, is % W)])
    (hrd : t.machine.returnData = env.rd i)
    (hc : b.machine.stack = [env.obs i] ∧ b.machine.returnData = env.rd i ∧ (env.rd i).length < W) :
    Match env (createPost σ rest io is i) t := by
  obtain ⟨hbs, _, hlt⟩ := hc
  refine ⟨?_, ?_, hmem.trans hm.mem, ?_, ?_, ?_, ?_⟩
  · rw [hstack, hbs]; rfl
  · show rest.length + 1 ≤ 1024; omega
  · show _ = (σ.msize.grows _).eval env
    rw [hsize, Size.eval_grows]; rfl
  · show 32 ∣ (σ.msize.grows _).eval env
    rw [Size.eval_grows]; exact MemoryEffect.memorySizeAfterAccesses_dvd _ hm.aligned
  · intro h; cases h
  · intro j hj
    cases hj
    exact ⟨hrd, hlt⟩

/-- **A creation is its `call` node.** For `CREATE` and `CREATE2` at the program counter, with the
operands `args` on top of the symbolic stack and the init code's offset and size literal, every
frame state that is the symbolic state runs as the node does wherever the node describes the run:
wherever the status word Jaune pushes (the new address, or zero) is the observation `i` and the
return data is `Env.rd i` (shorter than `2^256`). The new address, the creator's nonce, the
endowment, the init code's run and the deposit of the code it returns are Jaune's own. Who
discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ`, `hn` and `hargs` the lifter's
`createStep`, `hk` the lift of the rest of the code. -/
theorem create_cont {env : Env} {σ : SymState} {op : MessageOp} {m : Nat} (hop : createArity op = some m)
    (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {args rest : List Expr} (hσ : σ.stack = args ++ rest) (hn : args.length = m)
    {v io : Expr} {is : Nat} {more : List Expr} (hargs : args = v :: io :: .lit is :: more)
    {i : Nat} {k : Tree} (hk : Cont env (createPost σ rest io is i) k) :
    Cont env σ (.call op args σ.msize (readAt σ.mem io (is % W)) i 0 k) := by
  intro s hm
  obtain ⟨h0, h1, h3⟩ := createArg_lits (env := env) hop hargs hn
  have hm3 : 3 ≤ m := by rw [← hn, hargs]; simp
  have hs : s.machine.stack = args.map (·.eval env) ++ rest.map (·.eval env) := by
    rw [hm.stack, hσ, List.map_append]
  have hroom : rest.length < 1024 := by
    have := hm.len
    rw [hσ, List.length_append] at this; omega
  have hroom' : (rest.map (·.eval env)).length < 1024 := by simpa using hroom
  have hl : ((readAt σ.mem io (is % W)).bytes env).length = is % W := by
    rw [Data.length_bytes, readAt_size env]
  have hR : CallRel (rest.map (·.eval env)) s.machine.memory
      (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        ((readAt σ.mem io (is % W)).bytes env)) s
      (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        ((readAt σ.mem io (is % W)).bytes env)) :=
    ⟨rfl, rfl, rfl, hs, rfl, rfl, rfl, hm.size, rfl, rfl⟩
  have hin : ∀ q, q < callArg op (args.map (·.eval env)) 1 →
      mb s.machine.memory (callArg op (args.map (·.eval env)) 0 + q) =
        mb (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
          ((readAt σ.mem io (is % W)).bytes env)) (callArg op (args.map (·.eval env)) 0 + q) := by
    intro q hq
    rw [h1] at hq
    rw [h0, mb_callMem, hl]
    by_cases hlt : (io.eval env).toNat + q < σ.msize.eval env
    · rw [if_pos ⟨hlt, by omega, by omega⟩, readAt_bytes, congrFun hm.mem]
      rw [Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hq]
    · rw [if_neg (by omega), mb_of_size_le _ (by rw [hm.size]; omega)]
  have hlen' : (args.map (·.eval env)).length = m := by rw [List.length_map, hn]
  have hbs : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      ((readAt σ.mem io (is % W)).bytes env)).machine.stack = args.map (·.eval env) := rfl
  have hrel := createStep_rel (ctx := env.ctx) hop hR hbs hlen' hroom' hin
  have hsz : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      ((readAt σ.mem io (is % W)).bytes env)).machine.memory.size = σ.msize.eval env := rfl
  rw [hsz, h0, h1] at hrel
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok ((MessageOp.step env.ctx s op).toStep (σ.pc + 1)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .message op) hat]; rfl
  simp only [Tree.run]
  rw [h0, h3]
  have hz : ∀ x : Nat, min 0 x = 0 := fun x => Nat.zero_min x
  simp only [hz, and_true]
  generalize MessageOp.step env.ctx s op = oT at hrel hstep
  generalize MessageOp.step env.ctx (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env)
    ((io.eval env).toNat) ((readAt σ.mem io (is % W)).bytes env)) op = oB at hrel ⊢
  cases oT with
  | done xT =>
    cases oB with
    | spawn _ _ => cases xT <;> exact hrel.elim
    | done xB =>
      cases xT with
      | error eT =>
        cases xB with
        | ok _ => exact hrel.elim
        | error eB =>
          obtain ⟨reason, st⟩ := eT
          obtain ⟨reason', sb⟩ := eB
          rw [run_exit (e := .halted reason st) hstep]
          exact Or.inr (congrArg Res.halted hrel)
      | ok tT =>
        cases xB with
        | error _ => exact hrel.elim
        | ok tB =>
          obtain ⟨hR', hbsz, _⟩ := hrel
          rw [run_next (pc := σ.pc + 1) (s' := tT) hstep]
          dsimp only
          by_cases hc : tB.machine.stack = [env.obs i] ∧ tB.machine.returnData = env.rd i ∧
              (env.rd i).length < W
          · rw [if_pos hc, ← hR'.strip_eq]
            exact hk tT (match_post_create hm hR'.stack hroom hR'.mem (by rw [hR'.size, hbsz])
              (by rw [hR'.returnData, hc.2.1]) hc)
          · rw [if_neg hc]; exact .off _
  | spawn cT pT =>
    cases oB with
    | done xB => cases xB <;> exact hrel.elim
    | spawn cB pB =>
      rw [run_spawn (pc := σ.pc + 1) hstep]
      obtain ⟨mT, cpT⟩ := cT
      obtain ⟨mB, cpB⟩ := cB
      obtain ⟨hmsg, rfl, hcp, hcps, hcpsz, a, htgt⟩ := hrel
      simp only at hmsg hcp hcps hcpsz
      subst hmsg
      obtain ⟨tgt, nac⟩ := pT
      simp only at htgt
      subst htgt
      dsimp only
      rw [settled_congr mT hcp.world hcp.substate hcp.trail]
      generalize settled ⟨mT, cpB⟩ = x
      cases x with
      | error f => exact Or.inr rfl
      | ok r =>
        have lT : cpT.machine.stack.length < 1024 := by rw [hcp.stack, hcps]; simpa using hroom
        have lB : cpB.machine.stack.length < 1024 := by rw [hcps]; decide
        have hT := resume_room env.ctx.block.rules ⟨.create a, nac⟩ r lT lB
        have hB := resume_room env.ctx.block.rules ⟨.create a, nac⟩ r lB lB
        simp only [resumeCaller]
        rw [hT]
        cases hres : resume env.ctx.block.rules ⟨.create a, nac⟩ cpB r with
        | error f => exact Or.inr rfl
        | ok y =>
          rw [hres] at hB
          simp only [Except.map, Except.ok.injEq] at hB
          subst hB
          obtain ⟨hw, hsub, htr, hg, hsg, hrdq, hstk, hmemq⟩ :=
            resumedState_create_rel hcp env.ctx.block.rules a nac r
          simp only [Except.map]
          by_cases hc : (resumedState env.ctx.block.rules ⟨.create a, nac⟩ cpB r).machine.stack =
                [env.obs i] ∧
              (resumedState env.ctx.block.rules ⟨.create a, nac⟩ cpB r).machine.returnData =
                env.rd i ∧ (env.rd i).length < W
          · rw [if_pos hc, ← strip_eq_of hw hsub htr hg hsg hrdq]
            exact hk _ (match_post_create hm hstk hroom (by rw [hmemq]; exact hcp.mem)
              (by rw [hmemq, hcp.size, hcpsz]) (by rw [hrdq]; exact hc.2.1) hc)
          · rw [if_neg hc]; exact .off _

/-- The symbolic state after a creation whose init code size is a word. -/
def createPostR (σ : SymState) (rest : List Expr) (io il : Expr) (i : Nat) : SymState :=
  { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
           msize := σ.msize.growR io il }

/-- A creation's init code offset and size, as the instruction reads them. -/
theorem createArg_words {env : Env} {op : MessageOp} {m : Nat} (hop : createArity op = some m)
    {v io il : Expr} {more : List Expr} {args : List Expr}
    (hargs : args = v :: io :: il :: more) (hn : args.length = m) :
    callArg op (args.map (·.eval env)) 0 = (io.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 1 = (il.eval env).toNat := by
  subst hargs
  cases op <;> simp only [createArity, Option.some.injEq, reduceCtorEq] at hop <;>
    simp only [callArg, callInPos, List.map_cons, List.getD_cons_succ, List.getD_cons_zero] <;>
    exact ⟨trivial, trivial⟩

theorem match_post_createR {env : Env} {σ : SymState} {s t b : Frame.State} {rest : List Expr}
    {io il : Expr} {i : Nat} (hm : Match env σ s)
    (hstack : t.machine.stack = b.machine.stack ++ rest.map (Expr.eval env))
    (hlen : rest.length < 1024) (hmem : mb t.machine.memory = mb s.machine.memory)
    (hsize : t.machine.memory.size =
      memorySizeAfterAccesses (σ.msize.eval env) [((io.eval env).toNat, (il.eval env).toNat)])
    (hrd : t.machine.returnData = env.rd i)
    (hc : b.machine.stack = [env.obs i] ∧ b.machine.returnData = env.rd i ∧ (env.rd i).length < W) :
    Match env (createPostR σ rest io il i) t := by
  obtain ⟨hbs, _, hlt⟩ := hc
  refine ⟨?_, ?_, hmem.trans hm.mem, ?_, ?_, ?_, ?_⟩
  · rw [hstack, hbs]; rfl
  · show rest.length + 1 ≤ 1024; omega
  · show _ = (σ.msize.growR io il).eval env
    rw [hsize, Size.eval_growR]; rfl
  · show 32 ∣ (σ.msize.growR io il).eval env
    rw [Size.eval_growR]; exact MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned
  · intro h; cases h
  · intro j hj
    cases hj
    exact ⟨hrd, hlt⟩

/-- **A creation whose init code size is a word is its `callR` node**, as `create_cont`. For `CREATE` and `CREATE2` at the program counter, with the
operands `args` on top of the symbolic stack and the init code's offset and size literal, every
frame state that is the symbolic state runs as the node does wherever the node describes the run:
wherever the status word Jaune pushes (the new address, or zero) is the observation `i` and the
return data is `Env.rd i` (shorter than `2^256`). The new address, the creator's nonce, the
endowment, the init code's run and the deposit of the code it returns are Jaune's own. Who
discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ`, `hn` and `hargs` the lifter's
`createStep`, `hk` the lift of the rest of the code. -/
theorem createR_cont {env : Env} {σ : SymState} {op : MessageOp} {m : Nat} (hop : createArity op = some m)
    (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {args rest : List Expr} (hσ : σ.stack = args ++ rest) (hn : args.length = m)
    {v io il : Expr} {more : List Expr} (hargs : args = v :: io :: il :: more)
    {i : Nat} {k : Tree} (hk : Cont env (createPostR σ rest io il i) k) :
    Cont env σ (.callR op args σ.msize σ.mem i k) := by
  intro s hm
  obtain ⟨h0, h1⟩ := createArg_words (env := env) hop hargs hn
  have hm3 : 3 ≤ m := by rw [← hn, hargs]; simp
  have hs : s.machine.stack = args.map (·.eval env) ++ rest.map (·.eval env) := by
    rw [hm.stack, hσ, List.map_append]
  have hroom : rest.length < 1024 := by
    have := hm.len
    rw [hσ, List.length_append] at this; omega
  have hroom' : (rest.map (·.eval env)).length < 1024 := by simpa using hroom
  let input : Bytes := (List.range (il.eval env).toNat).map fun q => σ.mem.byte env ((io.eval env).toNat + q)
  have hl : input.length = (il.eval env).toNat := by simp [input]
  have hR : CallRel (rest.map (·.eval env)) s.machine.memory
      (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        input) s
      (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        input) :=
    ⟨rfl, rfl, rfl, hs, rfl, rfl, rfl, hm.size, rfl, rfl⟩
  have hin : ∀ q, q < callArg op (args.map (·.eval env)) 1 →
      mb s.machine.memory (callArg op (args.map (·.eval env)) 0 + q) =
        mb (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
          input) (callArg op (args.map (·.eval env)) 0 + q) := by
    intro q hq
    rw [h1] at hq
    rw [h0, mb_callMem, hl]
    by_cases hlt : (io.eval env).toNat + q < σ.msize.eval env
    · rw [if_pos ⟨hlt, by omega, by omega⟩, congrFun hm.mem, Nat.add_sub_cancel_left]
      simp [input, List.getD_eq_getElem?_getD, List.getElem?_range hq]
    · rw [if_neg (by omega), mb_of_size_le _ (by rw [hm.size]; omega)]
  have hlen' : (args.map (·.eval env)).length = m := by rw [List.length_map, hn]
  have hbs : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      input).machine.stack = args.map (·.eval env) := rfl
  have hrel := createStep_rel (ctx := env.ctx) hop hR hbs hlen' hroom' hin
  have hsz : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      input).machine.memory.size = σ.msize.eval env := rfl
  rw [hsz, h0, h1] at hrel
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok ((MessageOp.step env.ctx s op).toStep (σ.pc + 1)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .message op) hat]; rfl
  simp only [Tree.run]
  rw [h0, h1]
  generalize MessageOp.step env.ctx s op = oT at hrel hstep
  generalize MessageOp.step env.ctx (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env)
    ((io.eval env).toNat) input) op = oB at hrel ⊢
  cases oT with
  | done xT =>
    cases oB with
    | spawn _ _ => cases xT <;> exact hrel.elim
    | done xB =>
      cases xT with
      | error eT =>
        cases xB with
        | ok _ => exact hrel.elim
        | error eB =>
          obtain ⟨reason, st⟩ := eT
          obtain ⟨reason', sb⟩ := eB
          rw [run_exit (e := .halted reason st) hstep]
          exact Or.inr (congrArg Res.halted hrel)
      | ok tT =>
        cases xB with
        | error _ => exact hrel.elim
        | ok tB =>
          obtain ⟨hR', hbsz, _⟩ := hrel
          rw [run_next (pc := σ.pc + 1) (s' := tT) hstep]
          dsimp only
          by_cases hc : tB.machine.stack = [env.obs i] ∧ tB.machine.returnData = env.rd i ∧
              (env.rd i).length < W
          · rw [if_pos hc, ← hR'.strip_eq]
            exact hk tT (match_post_createR hm hR'.stack hroom hR'.mem (by rw [hR'.size, hbsz])
              (by rw [hR'.returnData, hc.2.1]) hc)
          · rw [if_neg hc]; exact .off _
  | spawn cT pT =>
    cases oB with
    | done xB => cases xB <;> exact hrel.elim
    | spawn cB pB =>
      rw [run_spawn (pc := σ.pc + 1) hstep]
      obtain ⟨mT, cpT⟩ := cT
      obtain ⟨mB, cpB⟩ := cB
      obtain ⟨hmsg, rfl, hcp, hcps, hcpsz, a, htgt⟩ := hrel
      simp only at hmsg hcp hcps hcpsz
      subst hmsg
      obtain ⟨tgt, nac⟩ := pT
      simp only at htgt
      subst htgt
      dsimp only
      rw [settled_congr mT hcp.world hcp.substate hcp.trail]
      generalize settled ⟨mT, cpB⟩ = x
      cases x with
      | error f => exact Or.inr rfl
      | ok r =>
        have lT : cpT.machine.stack.length < 1024 := by rw [hcp.stack, hcps]; simpa using hroom
        have lB : cpB.machine.stack.length < 1024 := by rw [hcps]; decide
        have hT := resume_room env.ctx.block.rules ⟨.create a, nac⟩ r lT lB
        have hB := resume_room env.ctx.block.rules ⟨.create a, nac⟩ r lB lB
        simp only [resumeCaller]
        rw [hT]
        cases hres : resume env.ctx.block.rules ⟨.create a, nac⟩ cpB r with
        | error f => exact Or.inr rfl
        | ok y =>
          rw [hres] at hB
          simp only [Except.map, Except.ok.injEq] at hB
          subst hB
          obtain ⟨hw, hsub, htr, hg, hsg, hrdq, hstk, hmemq⟩ :=
            resumedState_create_rel hcp env.ctx.block.rules a nac r
          simp only [Except.map]
          by_cases hc : (resumedState env.ctx.block.rules ⟨.create a, nac⟩ cpB r).machine.stack =
                [env.obs i] ∧
              (resumedState env.ctx.block.rules ⟨.create a, nac⟩ cpB r).machine.returnData =
                env.rd i ∧ (env.rd i).length < W
          · rw [if_pos hc, ← strip_eq_of hw hsub htr hg hsg hrdq]
            exact hk _ (match_post_createR hm hstk hroom (by rw [hmemq]; exact hcp.mem)
              (by rw [hmemq, hcp.size, hcpsz]) (by rw [hrdq]; exact hc.2.1) hc)
          · rw [if_neg hc]; exact .off _

/-- **The lifter's creation is its node.** Whatever `createStep` returns is a `Cont` step. -/
theorem createStep_cont {env : Env} {σ σ' : SymState} {op : MessageOp} {m : Nat}
    {node : Tree → Tree} (hop : createArity op = some m)
    (h : createStep σ op m = .ok (node, σ')) (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {k : Tree} (hk : Cont env σ' k) : Cont env σ (node k) := by
  unfold createStep at h
  dsimp only at h
  split at h
  · cases h
  · rename_i args rest ht
    obtain ⟨hσ, hn⟩ := takeN_spec _ _ _ _ ht
    split at h
    · rename_i v io is more
      cases h
      exact create_cont hop hat hσ hn rfl hk
    · rename_i v io il more _
      cases h
      exact createR_cont hop hat hσ hn rfl hk
    · cases h

/-! ## The record of a creation -/

/-- Setting an account's code sets it, whether or not the account is left empty. -/
theorem State.setCode_get_code (w : Jaune.State) (a : Address) (cd : ByteArray) :
    ((w.setCode a cd).get a).code = cd := by
  rw [Jaune.State.setCode, Jaune.State.writeAccount_erase_eq_clear, Jaune.State.get_set_self]
  unfold Account.clearIfEmpty
  split
  · rename_i h
    obtain ⟨hz, _, _⟩ := h
    obtain ⟨⟨l⟩⟩ := cd
    simp only [ByteArray.size] at hz
    simp only [Account.nil]
    congr
    simp at hz
    exact (List.eq_nil_of_length_eq_zero (by simpa using hz)).symm ▸ rfl
  · rfl

/-- **A creation's settled success has the code it returned deposited at the new address.** For a
creation child whose init code finishes with output `out`, if the settlement succeeds (the
deposit is paid and the code is admissible), the settled result's output is `out` and its world
has `out` as the code of the new account. -/
theorem settle_create_deposit {f : Frame} (hk : f.message.kind = .create) {out : Bytes}
    {s : Frame.State} {out' : Bytes} {g : Nat} {sg : StateGasMeter} {w : World} {sub : Substate}
    {tr : Trail} (h : settle f (.finished out s) = .ok (.success out' g sg w sub tr)) :
    out' = out ∧ (Jaune.State.get w.state f.message.context.recipient).code = ⟨⟨out⟩⟩ := by
  unfold settle at h
  simp only [hk] at h
  unfold depositCode at h
  cases hd : chargeDeposit f.message.context.block.rules out
      (Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient s) with
  | error e => rw [hd] at h; obtain ⟨_, _⟩ := e; simp [Except.map] at h
  | ok t =>
    rw [hd] at h
    simp only [Except.map, Frame.Result.ofSuccess, Except.ok.injEq, Frame.Result.success.injEq] at h
    obtain ⟨rfl, _, _, rfl, _, _⟩ := h
    exact ⟨rfl, State.setCode_get_code _ _ _⟩

end Dreggference.Evm.Sym
