-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeAcc
import Dreggference.Evm.SymTrace

/-!
# A traced path that succeeds, with its calls

`trace` lifts one execution to a linear tree whose guards say when it describes a run. This module
turns such a tree into the statement a caller of the contract needs: from every frame whose accounts
are `st`, with at least `g` gas, the code finishes, with this output, these accounts after, and at
most so much gas used.

* `Runs ctx st need used out st'`: every frame that starts `ctx`'s code on the accounts `st` with at
  least `need` gas finishes with `out`, leaves exactly the accounts `st'`, and uses at most `used`.
* `Tree.ok`: what has to hold along a linear tree, computed on the accounts and a lower bound of the
  gas. A read pays the cold price and a write the dearest one, so nothing is asked of what is warm. A
  guard that defines a fresh observation (`letOf`) defines it; any other guard is a condition. A
  `STATICCALL` or `DELEGATECALL` asks for the `Runs` of the code it calls.
* `Tree.ok_run`: under `Tree.ordered`, `ok` gives a run of the tree, for observations that extend the
  given ones. `runs_of_trace`: and so `Runs` of the code the tree was traced from.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## One call -/

/-- The bytes a call reads back from the memory its input was put in. -/
theorem sliceD_callMem (msize off : Nat) (bs : Bytes) (h : off + bs.length ≤ msize) :
    (callMem msize off bs).data.sliceD off bs.length 0 = bs := by
  have e := read_eq (callMem msize off bs) off bs.length
  simp only [Memory.read] at e
  rw [e]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, mb_callMem]
    rw [ite_eq_left ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2]
    rfl

/-- What a call pays for its target's access. -/
def accPrice (rules : ForkRules) (e : Frame.State) (a : Address) : Nat :=
  if a ∈ e.substate.accessedAddresses then 100 else rules.gas.coldAccountAccess

/-- The message a `STATICCALL` or `DELEGATECALL` of `a`'s code sends. -/
def childMessage (ctx : CallContext) (op : MessageOp) (gas : Nat) (a : Address) (code : ByteArray) (input : Bytes) :
    Message :=
  match op with
  | .staticcall => callMessage ctx gas 0 ctx.recipient a a true true input code false
  | _ => callMessage ctx gas ctx.value ctx.caller ctx.recipient a false false input code false

/-- The context its code runs in. -/
def childCtx (ctx : CallContext) (op : MessageOp) (a : Address) (code : ByteArray) (input : Bytes) : CallContext :=
  (childMessage ctx op 0 a code input).context

theorem childMessage_context (ctx : CallContext) (op : MessageOp) (gas : Nat) (a : Address) (code : ByteArray)
    (input : Bytes) : (childMessage ctx op gas a code input).context = childCtx ctx op a code input := by
  unfold childCtx childMessage; split <;> rfl

theorem spawn_of {ctx : CallContext} (hp : Priced ctx.block.rules) (hd : ctx.depthLeft ≠ 0) (op : MessageOp)
    (hop : op = .staticcall ∨ op = .delegatecall)
    (a0 a1 a2 a3 a4 a5 : U256) (e : Frame.State) (msize off : Nat) (input : Bytes)
    (hdl : getDelegatedCodeAddress (e.world.state.get a1.toAddress).code = none) :
    let cs := MessageCall.gasCostAndChildGas 0 a0.toNat e.machine.gasLeft
      (expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]) (accPrice ctx.block.rules e a1.toAddress)
    cs.1 + expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)] ≤ e.machine.gasLeft →
    ∃ cp, MessageOp.step ctx (bareCall e [a0, a1, a2, a3, a4, a5] msize off input) op =
        .spawn ⟨childMessage ctx op cs.2 a1.toAddress (e.world.state.get a1.toAddress).code
          ((callMem msize off input).data.sliceD a2.toNat a3.toNat 0), cp⟩
          ⟨.call a4.toNat a5.toNat, false⟩ ∧
      cp.world = e.world ∧ cp.machine.stack = [] ∧
      cp.machine.gasLeft = e.machine.gasLeft - (cs.1 + expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]) := by
  intro cs hg
  have hsg := hp.stateGas
  have hacc := hp.access
  have hw : Gas.warmStorageReadCost = 100 := rfl
  simp only [cs, accPrice] at hg ⊢
  rcases hop with rfl | rfl
  all_goals
    simp only [MessageOp.step, hsg, hacc, bareCall, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
      Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
      Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, ForkRules.accessDelegation,
      GasSchedule.accessDelegation, Frame.State.code, Frame.State.account, Frame.State.state,
      Frame.State.addAccessedAddress, Frame.State.withSubstate, Frame.State.gasLeft, Frame.State.memoryExpansionCost,
      Frame.State.accessedAddresses, hdl, GasSchedule.accessCost, Machine.memoryExpansionCost, callMem, ite_self,
      Nat.add_zero, hw]
    simp only [expCosts] at hg ⊢
    simp only [Machine.chargeGas, safeSub, hg, ite_true, pure, Except.pure, MessageOp.Outcome.ofExcept, prepareCall.step,
      hd, ite_false, Frame.State.withReturnData, Frame.State.withMachine, childMessage]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The code `ctx` runs, on the accounts `st`**: every frame that starts it with at least `need` gas
(and less than `2 ^ 64`, as any gas limit is) finishes with the output `out`, leaves exactly the accounts `st'`
and uses at most `used` gas. -/
def Runs (ctx : CallContext) (st : State) (need used : Nat) (out : Bytes) (st' : State) : Prop :=
  ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty → s.world.state = st → need ≤ s.machine.gasLeft →
    s.machine.gasLeft < 2 ^ 64 →
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished out e' ∧ e'.world.state = st' ∧
      e'.machine.gasLeft ≤ s.machine.gasLeft ∧ s.machine.gasLeft ≤ e'.machine.gasLeft + used

theorem Res.of_finished {x : Except Fault Frame.Exit} {out : Bytes} {e : Frame.State} (h : Res.of x = .finished out e) :
    ∃ s, x = .ok (.finished out s) ∧ strip s = e := by
  rcases x with _ | (⟨o, s⟩ | ⟨o, s⟩ | ⟨r, s⟩) <;> simp only [Res.of, reduceCtorEq, Res.finished.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨s, rfl, rfl⟩

/-- A child whose code `Runs` hands its caller the status one, its output, its accounts and its gas. -/
theorem resumed {rules : ForkRules} (hsg : rules.stateGas = none) (child : Frame) (oi os : Nat) {a : Address}
    (hk : child.message.kind = .call) (ha : child.message.codeAddress = some a)
    (hpre : ¬ child.message.context.block.rules.isPrecompile a)
    (ht : ∀ w, child.message.transfer w = .ok w) (hs : child.checkpoint.machine.stack = [])
    {need used : Nat} {out : Bytes} {st' : State}
    (hrun : Runs child.message.context child.checkpoint.world.state need used out st')
    (hneed : need ≤ child.message.gas) (hlt : child.message.gas < 2 ^ 64) :
    ∃ s, resumeCaller rules child ⟨.call oi os, false⟩ (settled child) = .ok s ∧ s.machine.stack = [1] ∧
      s.machine.returnData = out ∧ s.world.state = st' ∧
      s.machine.gasLeft ≤ child.checkpoint.machine.gasLeft + child.message.gas ∧
      child.checkpoint.machine.gasLeft + child.message.gas ≤ s.machine.gasLeft + used := by
  have hen : ∃ cr, enter child = .run cr ∧ cr.state.world = child.checkpoint.world := by
    have he : child.enteredWorld = child.checkpoint.world := by simp [Frame.enteredWorld, hk]
    refine ⟨Frame.entered child child.startState child.checkpoint.world, ?_, rfl⟩
    unfold enter enterWith
    simp only [he, ht, ha]
    rw [ite_eq_right (by simp [hpre])]
  obtain ⟨cr, hen, hcw⟩ := hen
  obtain ⟨hpc, hcx, hst, hmem, _, hgas⟩ := enter_run hen
  have hcr : cr = ⟨0, child.message.context, cr.state⟩ := by
    obtain ⟨pc, c, st⟩ := cr; simp only at hpc hcx; subst hpc hcx; rfl
  obtain ⟨e', hr, hw, hle, hg⟩ := hrun cr.state hst hmem (by rw [hcw]) (by rw [hgas]; exact hneed)
    (by rw [hgas]; exact hlt)
  rw [← hcr] at hr
  obtain ⟨s', hs', he'⟩ := Res.of_finished hr
  have hset : settled child = settle child (.finished out s') := by
    unfold settled; rw [hen]; simp only [hs']; rfl
  subst he'
  rw [hset]
  simp only [settle, hk, Frame.Result.ofSuccess, resumeCaller, resume, hsg, Option.isSome_none, Bool.false_eq_true,
    ite_false, bind, Except.bind, pure, Except.pure, absorbMeters, hs, List.length_nil, Nat.zero_lt_succ, ite_true]
  have hm : (s'.recordTouch child.message.context.block.rules true child.message.context.recipient).machine = s'.machine := by
    unfold Frame.State.recordTouch; split <;> rfl
  have hg' : child.message.gas ≤ s'.machine.gasLeft + used := by rw [← hgas]; exact hg
  have hl' : s'.machine.gasLeft ≤ child.message.gas := by rw [← hgas]; exact hle
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact hw
  · show child.checkpoint.machine.gasLeft + (s'.recordTouch _ true _).machine.gasLeft ≤ _
    rw [hm]; omega
  · show _ ≤ child.checkpoint.machine.gasLeft + (s'.recordTouch _ true _).machine.gasLeft + used
    rw [hm]; omega

theorem runs_def (ctx : CallContext) (st : State) (need used : Nat) (out : Bytes) (st' : State) :
    Runs ctx st need used out st' = ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty → s.world.state = st →
      need ≤ s.machine.gasLeft → s.machine.gasLeft < 2 ^ 64 →
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished out e' ∧ e'.world.state = st' ∧
        e'.machine.gasLeft ≤ s.machine.gasLeft ∧ s.machine.gasLeft ≤ e'.machine.gasLeft + used := rfl

-- A run is used by its statement: unfolding it opens the interpreter.
attribute [irreducible] Runs

/-! ## One read, one write -/

/-- The rules a succeeding path is priced under: EIP-2929 access with one gas dimension and a cold
account at 2,600 at most, and net-metered `SSTORE`. -/
structure Usual (rules : ForkRules) : Prop extends Priced rules where
  cold : rules.gas.coldAccountAccess ≤ 2600
  net : rules.sstore.netMetering = true

theorem effRun_sload {ctx : CallContext} (hp : Priced ctx.block.rules) (k : U256) (e : Frame.State)
    (hg : 2100 ≤ e.machine.gasLeft) :
    ∃ e', effRun ctx .sload [k] e = .ok (e', [(e.world.state.get ctx.recipient).storage.get k]) ∧
      e'.world.state = e.world.state ∧ e'.machine.gasLeft ≤ e.machine.gasLeft ∧ e.machine.gasLeft ≤ e'.machine.gasLeft + 2100 ∧
      e'.machine.returnData = e.machine.returnData := by
  unfold effRun
  rw [stepCore_sload]
  simp only [Frame.State.liftRead]
  have hstack : (e.withMachine { e.machine with stack := [k] }).machine.stack = k :: [] := rfl
  rw [sloadRow_step _ _ _ _ hstack (by simp)]
  have hv : (e.withMachine { e.machine with stack := [k] }).readView = e.readView := rfl
  rw [hv, sload_quote hp]
  by_cases hw : ((ctx.recipient, k) : Address × U256) ∈ e.readView.accessedStorageKeys
  · simp only [hw, ite_true]
    rw [ite_eq_left (show Gas.warmStorageReadCost ≤ (e.withMachine { e.machine with stack := [k] }).machine.gasLeft by
      show (100 : Nat) ≤ e.machine.gasLeft; omega)]
    refine ⟨_, rfl, rfl, Nat.sub_le _ _, ?_, rfl⟩
    show _ ≤ e.machine.gasLeft - 100 + 2100
    omega
  · simp only [hw, ite_false]
    rw [ite_eq_left (show Gas.coldSloadCost ≤ (e.withMachine { e.machine with stack := [k] }).machine.gasLeft by
      show (2100 : Nat) ≤ e.machine.gasLeft; omega)]
    refine ⟨_, rfl, rfl, Nat.sub_le _ _, ?_, rfl⟩
    show _ ≤ e.machine.gasLeft - 2100 + 2100
    omega

theorem effStep_of_run {ctx : CallContext} {op : PlainOp} {vs : List U256} {e e' : Frame.State} {outs : List U256}
    (h : effRun ctx op vs e = .ok (e', outs)) : effStep ctx op vs e = .ok e' := by
  unfold effRun at h; unfold effStep
  split at h
  · cases h; rfl
  · cases h

theorem effStep_sstore {ctx : CallContext} (hu : Usual ctx.block.rules) (hst : ctx.isStatic = false) (k v : U256)
    (e : Frame.State) (hg : 22100 ≤ e.machine.gasLeft) :
    ∃ e', effStep ctx .sstore [k, v] e = .ok e' ∧
      e'.world.state = e.world.state.setStorageValue ctx.recipient k v ∧
      e'.machine.gasLeft ≤ e.machine.gasLeft ∧ e.machine.gasLeft ≤ e'.machine.gasLeft + 22100 := by
  have h := (effStep_sstore_gauge hu.toPriced hst k v e).1
  have hsen : ∀ c, (SstoreRow.ofRules ctx.block.rules).sentry c ≤ 22100 := by
    intro c
    simp only [SstoreRow.ofRules, hu.stateGas]
    split <;> decide
  have hcost : ∀ c o cur, (SstoreRow.ofRules ctx.block.rules).gasCost c v o cur ≤ 22100 := by
    intro c o cur
    simp only [SstoreRow.ofRules, hu.stateGas, hu.access, sstoreRegimeGasCost, hu.net, ite_true, Gas.sstoreSetGas,
      Gas.sstoreResetGas, Gas.coldSloadCost, Gas.warmStorageReadCost]
    repeat' split
    all_goals omega
  unfold Gauge.sstore at h
  have hgg : (gaugeOf ctx e).gas = e.machine.gasLeft := rfl
  rw [ite_eq_right (by rw [hgg]; exact Nat.not_lt.2 (Nat.le_trans (hsen _) hg)),
    ite_eq_left (by rw [hgg]; exact Nat.le_trans (hcost _ _ _) hg)] at h
  cases he : effStep ctx .sstore [k, v] e with
  | error x => rw [he] at h; cases h
  | ok e' =>
    rw [he] at h
    simp only [Except.toOption, Option.map, Option.some.injEq] at h
    refine ⟨e', rfl, effStep_sstore_state he, ?_⟩
    have h2 := congrArg Gauge.gas h
    simp only [gaugeOf] at h2
    rw [h2]
    have := hcost (!(gaugeOf ctx e).warm k) (origOf ctx e k) ((gaugeOf ctx e).cur k)
    simp only [gaugeOf] at this
    exact ⟨Nat.sub_le _ _, by omega⟩

theorem effRun_gas {ctx : CallContext} (e : Frame.State) (hg : 2 ≤ e.machine.gasLeft) :
    ∃ e', effRun ctx .gas [] e = .ok (e', [Nat.toU256 (e.machine.gasLeft - 2)]) ∧
      e'.world.state = e.world.state ∧ e'.machine.gasLeft = e.machine.gasLeft - 2 ∧
      e'.machine.returnData = e.machine.returnData := by
  refine ⟨setGas (strip e) (e.machine.gasLeft - 2), ?_, rfl, rfl, rfl⟩
  simp only [effRun, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftMachine, Frame.State.withMachine]
  rw [context_ok _ _ _ _ { e.machine with stack := [] } (show Gas.base ≤ e.machine.gasLeft from hg) (by simp)]
  rfl

theorem effRun_returndatasize {ctx : CallContext} (e : Frame.State) (hg : 2 ≤ e.machine.gasLeft) :
    ∃ e', effRun ctx .returndatasize [] e = .ok (e', [Nat.toU256 e.machine.returnData.length]) ∧
      e'.world.state = e.world.state ∧ e'.machine.gasLeft = e.machine.gasLeft - 2 ∧
      e'.machine.returnData = e.machine.returnData := by
  refine ⟨setGas (strip e) (e.machine.gasLeft - 2), ?_, rfl, rfl, rfl⟩
  simp only [effRun, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftMachine, Frame.State.withMachine]
  rw [context_ok _ _ _ _ { e.machine with stack := [] } (show Gas.base ≤ e.machine.gasLeft from hg) (by simp)]
  rfl

end Dreggference.Evm.Sym
