-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymGas
import Dreggference.Evm.SymCallLink

/-!
# The gas of a frame's tree, on one state

`SymGas.Tree.meter` runs a tree on a gauge (gas left, the recipient's warm keys and storage, the
refund counter) from the frame's words and its gas words (`Env.gas`). This module says that it is
the gas of Jaune's run: `Tree.meter_runWith`, for every frame state `e` and every tree the meter
covers (`Tree.metered`), the run of the tree from `e`, with its children settled by any `sub`
(`SymCallLink.Tree.runWith`), halts exactly where the meter gives `none` and otherwise ends with
the gauge the meter gives, wherever the gas words are the run's (`Tree.GasMatch`) and the run is
not `off`. Nothing else is assumed: no second state, no bound on the gas.

`Tree.GasMatch` is what the gas words say about the state the run reaches at each node that reads
one: the cold bit of an observed account; at a call, the delegation, the callee's emptiness,
whether it fails at entry, the child's gas left and refund, and the recipient's warm keys and
storage when the caller resumes. Who discharges it: the read/write table (warmth as the first
access of a key in the transaction, the account words) and the children's own statements (a child's
gas left is its meter's, by induction over the call tree).
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- How a meter's answer agrees with a run: a run that is not `off` halts where the meter gives
`none`, and otherwise finishes or reverts with the meter's gauge. -/
def MeterOk (env : Env) : Option Gauge → Res → Prop
  | none, r => r = .off ∨ ∃ v, r = .halted v
  | some g, r => r = .off ∨ ∃ out s, (r = .finished out s ∨ r = .reverted out s) ∧ gaugeOf env.ctx s = g

theorem MeterOk.off (env : Env) (m : Option Gauge) : MeterOk env m .off := by
  cases m <;> exact Or.inl rfl

theorem MeterOk.halted (env : Env) (v : HaltView) : MeterOk env none (.halted v) := Or.inr ⟨v, rfl⟩

/-- The observing instructions the meter prices, with how many words each takes and leaves (the
lifter's `effSpec`, and `SLOAD` after a call). -/
def effMetered : PlainOp → Nat → Nat → Bool
  | .sload, 1, 1 | .balance, 1, 1 | .extcodesize, 1, 1 | .extcodehash, 1, 1 | .tload, 1, 1 => true
  | .selfbalance, 0, 1 | .gas, 0, 1 | .returndatasize, 0, 1 | .tstore, 2, 0 => true
  | _, _, _ => false

/-! ## Calls -/

/-- What a call instruction does to the gas, by its outcome. -/
def CallGas (ctx : CallContext) (op : MessageOp) (vs : List U256) (G C stip : Nat) (e : Frame.State) :
    MessageOp.Outcome → Prop
  | .done (.error _) => ¬ C ≤ G ∨ (op = .call ∧ ctx.isStatic = true ∧ vs.getD 2 0 ≠ 0)
  | .done (.ok s) => C ≤ G ∧ ¬ (op = .call ∧ ctx.isStatic = true ∧ vs.getD 2 0 ≠ 0) ∧
      s.machine.gasLeft = G - C + stip ∧ s.substate.refund = e.substate.refund
  | .spawn child _ => C ≤ G ∧ ¬ (op = .call ∧ ctx.isStatic = true ∧ vs.getD 2 0 ≠ 0) ∧
      child.checkpoint.machine.gasLeft = G - C ∧ child.checkpoint.substate.refund = e.substate.refund ∧
      child.message.gas = stip ∧ child.checkpoint.machine.stack = []

/-- The account words a call instruction's price reads are the state's: the code address's
coldness, its delegation and the delegate's coldness, and its emptiness. -/
structure CallWords (env : Env) (vs : List U256) (i : Nat) (e : Frame.State) : Prop where
  cold : env.gas.cold i = decide ((vs.getD 1 0).toAddress ∉ e.substate.accessedAddresses)
  dcold : env.gas.dcold i = if env.ctx.block.rules.delegationEnabled then
      (getDelegatedCodeAddress (e.world.state.get (vs.getD 1 0).toAddress).code).map
        (fun d => decide (d ∉ e.substate.accessedAddresses.insert (vs.getD 1 0).toAddress)) else none
  empty : env.gas.empty i = (e.world.state.get (vs.getD 1 0).toAddress).isEmpty

set_option hygiene false in
local macro "call_gas" : tactic => `(tactic| (
  by_cases hw : a1.toAddress ∈ e.substate.accessedAddresses <;>
  cases hde : env.ctx.block.rules.delegationEnabled <;>
  rcases hdl : getDelegatedCodeAddress (e.world.state.get a1.toAddress).code with _ | d <;>
  simp only [hw, hde, hdl, decide_true, decide_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
    Bool.false_eq_true, Option.map_none, Option.map_some, List.getD_cons_zero, List.getD_cons_succ,
    Nat.reduceAdd, Substate.addAccessedAddress, U256.toNat_zero] at hc hd ⊢
  all_goals (try (by_cases hdw : d ∈ e.substate.accessedAddresses.insert a1.toAddress <;>
    simp only [hdw, decide_true, decide_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      Bool.false_eq_true] at hd ⊢))
  all_goals generalize calculateMemoryGasCost _ - calculateMemoryGasCost msize = ext
  all_goals generalize MessageCall.gasCostAndChildGas _ _ _ _ _ = cs
  all_goals obtain ⟨c1, c2⟩ := cs
  all_goals by_cases hg : c1 + ext ≤ e.machine.gasLeft
  all_goals simp [Machine.chargeGas, safeSub, hg, CallGas, prepareCall.step, MessageOp.Outcome.ofExcept,
    Frame.State.withReturnData, Frame.State.withMachine, Frame.State.extendMemoryForAccesses, pure, Except.pure]
  all_goals by_cases hdp : env.ctx.depthLeft = 0
  all_goals try simp [hdp, Machine.extendMemoryForAccesses, Frame.State.push, Frame.State.liftMachine, Machine.push,
    Frame.State.withGasLeft, Frame.State.withReturnData, Frame.State.withMachine, Frame.State.gasLeft, callMessage,
    bind, Except.bind, pure, Except.pure, MessageOp.Outcome.ofExcept, Except.assert]
  all_goals try simp_all [Machine.extendMemoryForAccesses, Frame.State.push, Frame.State.liftMachine, Machine.push,
    Frame.State.withGasLeft, Frame.State.withReturnData, Frame.State.withMachine, Frame.State.gasLeft, callMessage,
    bind, Except.bind, pure, Except.pure, MessageOp.Outcome.ofExcept, Except.assert, prepareCall.step, CallGas]))

theorem callStep_gas_static {env : Env} (hp : Priced env.ctx.block.rules) (op : MessageOp) (hop : op = .staticcall)
    (vs : List U256) (hl : callArity op = some vs.length) (i msize off : Nat) (input : Bytes) (e : Frame.State)
    (hw : CallWords env vs i e) :
    let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
    let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat
      e.machine.gasLeft ext (callExtra env.ctx.block.rules env op vs i)
    CallGas env.ctx op vs e.machine.gasLeft (cs.1 + ext) cs.2 e
      (MessageOp.step env.ctx (bareCall e vs msize off input) op) := by
  have hsg := hp.stateGas
  have hacc := hp.access
  obtain ⟨hc, hd, he⟩ := hw
  subst hop
  rcases vs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [callArity] at hl
  all_goals simp only [List.getD_cons_zero, List.getD_cons_succ] at hc hd he
  all_goals simp only [MessageOp.step, hsg, hacc, bareCall, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, ForkRules.accessDelegation,
    GasSchedule.accessDelegation, Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Frame.State.gasLeft, Frame.State.memoryExpansionCost,
    Frame.State.accessedAddresses, callExtra, callValue, callArg, callInPos, acctPrice, hc, hd, he,
    GasSchedule.accessCost, Machine.memoryExpansionCost, expCosts, callMem]
  all_goals call_gas

theorem callStep_gas_delegate {env : Env} (hp : Priced env.ctx.block.rules) (op : MessageOp) (hop : op = .delegatecall)
    (vs : List U256) (hl : callArity op = some vs.length) (i msize off : Nat) (input : Bytes) (e : Frame.State)
    (hw : CallWords env vs i e) :
    let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
    let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat
      e.machine.gasLeft ext (callExtra env.ctx.block.rules env op vs i)
    CallGas env.ctx op vs e.machine.gasLeft (cs.1 + ext) cs.2 e
      (MessageOp.step env.ctx (bareCall e vs msize off input) op) := by
  have hsg := hp.stateGas
  have hacc := hp.access
  obtain ⟨hc, hd, he⟩ := hw
  subst hop
  rcases vs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [callArity] at hl
  all_goals simp only [List.getD_cons_zero, List.getD_cons_succ] at hc hd he
  all_goals simp only [MessageOp.step, hsg, hacc, bareCall, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, ForkRules.accessDelegation,
    GasSchedule.accessDelegation, Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Frame.State.gasLeft, Frame.State.memoryExpansionCost,
    Frame.State.accessedAddresses, callExtra, callValue, callArg, callInPos, acctPrice, hc, hd, he,
    GasSchedule.accessCost, Machine.memoryExpansionCost, expCosts, callMem]
  all_goals call_gas

theorem callStep_gas_callcode {env : Env} (hp : Priced env.ctx.block.rules) (op : MessageOp) (hop : op = .callcode)
    (vs : List U256) (hl : callArity op = some vs.length) (i msize off : Nat) (input : Bytes) (e : Frame.State)
    (hw : CallWords env vs i e) :
    let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
    let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat
      e.machine.gasLeft ext (callExtra env.ctx.block.rules env op vs i)
    CallGas env.ctx op vs e.machine.gasLeft (cs.1 + ext) cs.2 e
      (MessageOp.step env.ctx (bareCall e vs msize off input) op) := by
  have hsg := hp.stateGas
  have hacc := hp.access
  obtain ⟨hc, hd, he⟩ := hw
  subst hop
  rcases vs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [callArity] at hl
  all_goals simp only [List.getD_cons_zero, List.getD_cons_succ] at hc hd he
  all_goals simp only [MessageOp.step, hsg, hacc, bareCall, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, ForkRules.accessDelegation,
    GasSchedule.accessDelegation, Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Frame.State.gasLeft, Frame.State.memoryExpansionCost,
    Frame.State.accessedAddresses, callExtra, callValue, callArg, callInPos, acctPrice, hc, hd, he,
    GasSchedule.accessCost, Machine.memoryExpansionCost, expCosts, callMem]
  all_goals by_cases hb : (e.world.state.get env.ctx.recipient).balance < a2 <;> call_gas

theorem callStep_gas_call {env : Env} (hp : Priced env.ctx.block.rules) (op : MessageOp) (hop : op = .call)
    (vs : List U256) (hl : callArity op = some vs.length) (i msize off : Nat) (input : Bytes) (e : Frame.State)
    (hw : CallWords env vs i e) :
    let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
    let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat
      e.machine.gasLeft ext (callExtra env.ctx.block.rules env op vs i)
    CallGas env.ctx op vs e.machine.gasLeft (cs.1 + ext) cs.2 e
      (MessageOp.step env.ctx (bareCall e vs msize off input) op) := by
  have hsg := hp.stateGas
  have hacc := hp.access
  obtain ⟨hc, hd, he⟩ := hw
  subst hop
  rcases vs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [callArity] at hl
  all_goals simp only [List.getD_cons_zero, List.getD_cons_succ] at hc hd he
  all_goals simp only [MessageOp.step, hsg, hacc, bareCall, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, ForkRules.accessDelegation,
    GasSchedule.accessDelegation, Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Frame.State.gasLeft, Frame.State.memoryExpansionCost,
    Frame.State.accessedAddresses, callExtra, callValue, callArg, callInPos, acctPrice, hc, hd, he,
    GasSchedule.accessCost, Machine.memoryExpansionCost, expCosts, callMem]
  all_goals cases hst : env.ctx.isStatic <;> by_cases hv : a2 = 0 <;>
    by_cases hb : (e.world.state.get env.ctx.recipient).balance < a2 <;> call_gas

/-- What a child adds to its caller's refund counter: a success's counter; nothing otherwise. -/
def refundOf : Frame.Result → Int
  | .success _ _ _ _ sub _ => sub.refund
  | _ => 0

/-- **A caller resumes with its child's gas left and refund.** Without state gas, from a checkpoint
with an empty stack (a call instruction's bare state), the caller goes on with the checkpoint's gas
left plus the child's and the checkpoint's refund counter plus a success's. -/
theorem resumeCaller_gas {rules : ForkRules} (hsg : rules.stateGas = none) (child : Frame) (p : Pending)
    (hst : child.checkpoint.machine.stack = []) (r : Frame.Result) :
    ∃ s, resumeCaller rules child p (.ok r) = .ok s ∧
      s.machine.gasLeft = child.checkpoint.machine.gasLeft + r.gasLeft ∧
      s.substate.refund = child.checkpoint.substate.refund + refundOf r := by
  cases r <;>
    simp [resumeCaller, resume, hsg, absorbMeters, hst, finishTarget, refundOf, Frame.Result.gasLeft,
      Frame.Result.failed, Substate.absorb, Substate.keepTouch, bind, Except.bind, pure, Except.pure] <;>
    (try split) <;> simp_all

theorem callStep_gas {env : Env} (hp : Priced env.ctx.block.rules) (op : MessageOp) (vs : List U256)
    (hl : callArity op = some vs.length) (i msize off : Nat) (input : Bytes) (e : Frame.State)
    (hw : CallWords env vs i e) :
    let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
    let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat
      e.machine.gasLeft ext (callExtra env.ctx.block.rules env op vs i)
    CallGas env.ctx op vs e.machine.gasLeft (cs.1 + ext) cs.2 e
      (MessageOp.step env.ctx (bareCall e vs msize off input) op) := by
  cases op <;> simp only [callArity, reduceCtorEq] at hl
  · exact callStep_gas_call hp _ rfl vs hl i msize off input e hw
  · exact callStep_gas_callcode hp _ rfl vs hl i msize off input e hw
  · exact callStep_gas_delegate hp _ rfl vs hl i msize off input e hw
  · exact callStep_gas_static hp _ rfl vs hl i msize off input e hw

/-- The gauge's recipient fields after a call are the gas words', and the transaction's original
storage is the same. -/
def PostCall (env : Env) (i : Nat) (e s : Frame.State) : Prop :=
  (gaugeOf env.ctx s).warm = env.gas.warm i ∧ (gaugeOf env.ctx s).cur = env.gas.cur i ∧
    origOf env.ctx s = origOf env.ctx e

/-- What the gas words of call `i` say of the run at a call node: the account words the price reads
(`CallWords`); an entry failure, which adds no refund; or a child whose settled result is a result
with the child's gas left and refund; the recipient's fields after the caller resumes (`PostCall`). -/
def CallMatch (sub : Frame → Option (Except Fault Frame.Result)) (env : Env) (i : Nat) (e : Frame.State)
    (K : Frame.State → Prop) : MessageOp.Outcome → Prop
  | .done (.error _) => True
  | .done (.ok s) => env.gas.fail i = true ∧ env.gas.cref i = 0 ∧ PostCall env i e (strip s) ∧ K (strip s)
  | .spawn child p => env.gas.fail i = false ∧ ∀ x, sub child = some x → ∃ r, x = .ok r ∧
      r.gasLeft = env.gas.cgas i ∧ refundOf r = env.gas.cref i ∧
      ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → PostCall env i e (strip s) ∧ K (strip s)

/-- The nodes the meter covers. -/
def Tree.metered : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k => k.metered
  | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k => k.metered
  | .branch _ nz z => nz.metered && z.metered
  | .ret _ _ | .revert _ _ | .stop | .invalid | .retR _ _ _ | .revertR _ _ _ => true
  | .eff op args out k => effMetered op args.length out.length && k.metered
  | .extcopy args _ _ k => args.length == 4 && k.metered
  | .call op args _ _ _ _ k | .callR op args _ _ _ k => (callArity op == some args.length) && k.metered
  | .selfdestruct _ _ => false

/-- **The gas words are the run's**, node by node along the run of `t` from `e` with children
settled by `sub`. -/
def Tree.GasMatch (sub : Frame → Option (Except Fault Frame.Result)) (env : Env) : Tree → Frame.State → Prop
  | .charge n k, e => n ≤ e.machine.gasLeft → k.GasMatch sub env (setGas e (e.machine.gasLeft - n))
  | .grow n sz rs k, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    c ≤ e.machine.gasLeft → k.GasMatch sub env (setGas e (e.machine.gasLeft - c))
  | .sload key k, e => ∀ e', effStep env.ctx .sload [key.eval env] e = .ok e' → k.GasMatch sub env e'
  | .sstore key val k, e =>
    ∀ e', effStep env.ctx .sstore [key.eval env, val.eval env] e = .ok e' → k.GasMatch sub env e'
  | .log topics data k, e =>
    k.GasMatch sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.GasMatch sub env e else nz.GasMatch sub env e
  | .guard _ _ k, e => k.GasMatch sub env e
  | .growR n w b len sz rs k, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    c ≤ e.machine.gasLeft → k.GasMatch sub env (setGas e (e.machine.gasLeft - c))
  | .logR topics h x l k, e =>
    k.GasMatch sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .eff op args out k, e =>
    (∀ i, out = [i] → (op = .balance ∨ op = .extcodehash ∨ op = .extcodesize) →
      env.gas.cold i = decide (((args.map (Expr.eval env)).headD 0).toAddress ∉ e.substate.accessedAddresses)) ∧
    ∀ e' outs, effRun env.ctx op (args.map (·.eval env)) e = .ok (e', outs) → k.GasMatch sub env e'
  | .extcopy args msize j k, e =>
    env.gas.cold j = decide (((args.map (Expr.eval env)).getD 0 0).toAddress ∉ e.substate.accessedAddresses) ∧
    ∀ s, PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy = .ok s →
      k.GasMatch sub env (strip s)
  | .call op args msize input i _ k, e =>
    CallWords env (args.map (fun x : Expr => x.eval env)) i e ∧
    CallMatch sub env i e (k.GasMatch sub env) (MessageOp.step env.ctx (bareCall e (args.map (fun x : Expr => x.eval env))
      (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env)) op)
  | .callR op args msize h i k, e =>
    CallWords env (args.map (fun x : Expr => x.eval env)) i e ∧
    CallMatch sub env i e (k.GasMatch sub env) (MessageOp.step env.ctx (bareCall e (args.map (fun x : Expr => x.eval env))
      (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0)
      ((List.range (callArg op (args.map (fun x : Expr => x.eval env)) 1)).map
        fun q => h.byte env (callArg op (args.map (fun x : Expr => x.eval env)) 0 + q))) op)
  | .ret _ _, _ | .revert _ _, _ | .stop, _ | .selfdestruct _ _, _ | .invalid, _ => True
  | .retR _ _ _, _ | .revertR _ _ _, _ => True

theorem gaugeOf_setGas (ctx : CallContext) (e : Frame.State) (n : Nat) :
    gaugeOf ctx (setGas e n) = { gaugeOf ctx e with gas := n } := rfl

theorem origOf_setGas (ctx : CallContext) (e : Frame.State) (n : Nat) : origOf ctx (setGas e n) = origOf ctx e := rfl

theorem gaugeOf_addLog (ctx : CallContext) (e : Frame.State) (l : Log) : gaugeOf ctx (e.addLog l) = gaugeOf ctx e := rfl

theorem origOf_addLog (ctx : CallContext) (e : Frame.State) (l : Log) : origOf ctx (e.addLog l) = origOf ctx e := rfl

/-- A static frame halts at `SSTORE`. -/
theorem effStep_sstore_static {ctx : CallContext} (hs : ctx.isStatic = true) (k v : U256) (e : Frame.State) :
    ∃ w, effStep ctx .sstore [k, v] e = .error w := by
  unfold effStep
  rw [stepCore_sstore]
  split
  · rename_i t ht
    exfalso
    simp only [Frame.State.liftStore] at ht
    split at ht
    · cases ht
    · rename_i m tc hrow
      obtain ⟨_, _, _, h, _⟩ := SstoreRow.step_ok hrow
      rw [hs] at h; cases h
  · exact ⟨_, rfl⟩

/-! ## Observing instructions and `EXTCODECOPY` -/

/-- A plain instruction keeps the accounts created in the transaction. -/
theorem stepCore_created {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok s') : s'.trail.createdAccounts = s.trail.createdAccounts := by
  unfold PlainOp.stepCore at h
  revert h
  generalize PlainOp.family op = f
  intro h
  cases f with
  | word row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | shuffle row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | memory row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | log row => simp only [Family.step, Frame.State.liftLog] at h; split at h <;> cases h; rfl
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h <;> cases h
    rename_i m t _
    exact (Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)).2.2.2.2.2.2
  | store kind =>
    cases kind <;> simp only [Family.step, Frame.State.liftStore] at h <;> split at h <;> cases h <;>
      rename_i m t _ <;>
      exact Frame.State.applyStoreTouch_createdAccounts ctx.block.rules ctx.recipient t (s.withMachine m)

theorem effRun_orig {ctx : CallContext} {op : PlainOp} {vs : List U256} {e e' : Frame.State} {outs : List U256}
    (h : effRun ctx op vs e = .ok (e', outs)) : origOf ctx e' = origOf ctx e := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    exact origOf_congr ctx ((stepCore_created hs).trans rfl)
  · cases h

local macro "eff_by " c:term : tactic => `(tactic| (
  simp only [effRun, effMeter, effAvail, Gauge.pay, acctPrice, PlainOp.stepCore, PlainOp.family,
    Family.step, Frame.State.liftRead, Frame.State.liftMachine, ReadRow.step, WordRow.step,
    WordRow.context, ReadTarget.pop, Machine.popToAddress, Machine.pop, ReadPrice.quote,
    ReadResult.finish, Frame.State.withMachine, Frame.State.readView, Machine.chargeGas, safeSub,
    Machine.push, List.headD, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, gaugeOf,
    Frame.State.accessedAddresses, Machine.popWords, bind, Except.bind, pure, Except.pure, *]
  by_cases hg : $c
  · simp [*, Except.toOption, strip, Frame.State.applyReadTouch, Frame.State.withMachine,
      ReadTarget.readKey, Frame.State.recordAccountRead, Frame.State.addAccessedAddress, Substate.addAccessedAddress] <;>
      first | rfl | exact ⟨rfl, rfl⟩ | skip
  · simp [*, Except.toOption]))

local macro "eff_av " av:term "," c:term : tactic => `(tactic| (
  cases hav : $av
  · simp [effRun, effMeter, effAvail, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead,
      ReadRow.step, Frame.State.withMachine, Except.toOption, *]
  · eff_by $c))

theorem effRun_acct_gauge {env : Env} (hp : Priced env.ctx.block.rules) (op : PlainOp)
    (hop : op = .balance ∨ op = .extcodehash ∨ op = .extcodesize) (a : U256) (i : Nat) (e : Frame.State)
    (hc : env.gas.cold i = decide (a.toAddress ∉ e.substate.accessedAddresses)) :
    (effRun env.ctx op [a] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env op [a] [i] (gaugeOf env.ctx e) := by
  have hacc := hp.access
  by_cases hw : a.toAddress ∈ e.substate.accessedAddresses <;>
    simp only [hw, not_true_eq_false, not_false_eq_true, decide_false, decide_true] at hc <;>
    rcases hop with rfl | rfl | rfl
  · eff_by Gas.warmStorageReadCost ≤ e.machine.gasLeft
  · eff_av env.ctx.block.rules.opcodes.extcodehash, Gas.warmStorageReadCost ≤ e.machine.gasLeft
  · eff_by Gas.warmStorageReadCost + env.ctx.block.rules.gas.codeReadSurcharge ≤ e.machine.gasLeft
  · eff_by env.ctx.block.rules.gas.coldAccountAccess ≤ e.machine.gasLeft
  · eff_av env.ctx.block.rules.opcodes.extcodehash, env.ctx.block.rules.gas.coldAccountAccess ≤ e.machine.gasLeft
  · eff_by env.ctx.block.rules.gas.coldAccountAccess + env.ctx.block.rules.gas.codeReadSurcharge ≤ e.machine.gasLeft

theorem effRun_fixed_gauge {env : Env} (hp : Priced env.ctx.block.rules) (e : Frame.State) (a : U256) (i : Nat) :
    (effRun env.ctx .selfbalance [] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env .selfbalance [] [i] (gaugeOf env.ctx e) ∧
    (effRun env.ctx .tload [a] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env .tload [a] [i] (gaugeOf env.ctx e) ∧
    (effRun env.ctx .gas [] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env .gas [] [i] (gaugeOf env.ctx e) ∧
    (effRun env.ctx .returndatasize [] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env .returndatasize [] [i] (gaugeOf env.ctx e) := by
  have hacc := hp.access
  refine ⟨?_, ?_, ?_, ?_⟩
  · eff_av env.ctx.block.rules.opcodes.selfBalance, Gas.low ≤ e.machine.gasLeft
  · eff_av env.ctx.block.rules.opcodes.transient, Gas.warmStorageReadCost ≤ e.machine.gasLeft
  · eff_by Gas.base ≤ e.machine.gasLeft
  · eff_by Gas.base ≤ e.machine.gasLeft


theorem effRun_tstore_gauge {env : Env} (hp : Priced env.ctx.block.rules) (k v : U256) (i : List Nat) (e : Frame.State) :
    (effRun env.ctx .tstore [k, v] e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env .tstore [k, v] i (gaugeOf env.ctx e) := by
  have hsg := hp.stateGas
  simp only [effRun, effMeter, effAvail, Gauge.pay, PlainOp.stepCore, PlainOp.family, Family.step,
    Frame.State.liftStore, TstoreRow.step, TstoreRow.ofRules, hsg, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ite_false, Machine.pop, Machine.chargeGas, safeSub, Frame.State.withMachine, gaugeOf]
  cases hav : env.ctx.block.rules.opcodes.transient
  · simp [Except.toOption]
  · cases hst : env.ctx.isStatic
    · by_cases hg : Gas.warmStorageReadCost ≤ e.machine.gasLeft
      · simp [hg, Except.toOption, strip, Frame.State.withMachine, Frame.State.applyStoreTouch, storeOf]
        rfl
      · simp [hg, Except.toOption]
    · by_cases hg : Gas.warmStorageReadCost ≤ e.machine.gasLeft <;> simp [hg, Except.toOption]

theorem effRun_toOption_fst (ctx : CallContext) (op : PlainOp) (vs : List U256) (e : Frame.State) :
    (effRun ctx op vs e).toOption.map (·.1) = (effStep ctx op vs e).toOption := by
  unfold effRun effStep
  split <;> rfl


/-- **An observing instruction on a frame is `effMeter` on its gauge**, where the cold bit of an
account it reads is the state's. -/
theorem effRun_gauge {env : Env} (hp : Priced env.ctx.block.rules) (op : PlainOp) (vs : List U256)
    (out : List Nat) (e : Frame.State) (hsh : effMetered op vs.length out.length = true)
    (hcold : ∀ i, out = [i] → (op = .balance ∨ op = .extcodehash ∨ op = .extcodesize) →
      env.gas.cold i = decide ((vs.headD 0).toAddress ∉ e.substate.accessedAddresses)) :
    (effRun env.ctx op vs e).toOption.map (fun p => gaugeOf env.ctx p.1) =
      effMeter env.ctx.block.rules env op vs out (gaugeOf env.ctx e) := by
  cases op <;> (try simp only [effMetered, reduceCtorEq] at hsh)
  all_goals rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> rcases out with _ | ⟨i, _ | ⟨j, out⟩⟩ <;>
    simp only [effMetered, List.length_nil, List.length_cons, Nat.reduceAdd, reduceCtorEq] at hsh
  all_goals (try simp at hsh)
  case balance.cons.nil.cons.nil => exact effRun_acct_gauge hp _ (Or.inl rfl) a i e (hcold i rfl (Or.inl rfl))
  case extcodesize.cons.nil.cons.nil =>
    exact effRun_acct_gauge hp _ (Or.inr (Or.inr rfl)) a i e (hcold i rfl (Or.inr (Or.inr rfl)))
  case extcodehash.cons.nil.cons.nil =>
    exact effRun_acct_gauge hp _ (Or.inr (Or.inl rfl)) a i e (hcold i rfl (Or.inr (Or.inl rfl)))
  case returndatasize.nil.cons.nil => exact (effRun_fixed_gauge hp e 0 i).2.2.2
  case gas.nil.cons.nil => exact (effRun_fixed_gauge hp e 0 i).2.2.1
  case selfbalance.nil.cons.nil => exact (effRun_fixed_gauge hp e 0 i).1
  case tload.cons.nil.cons.nil => exact (effRun_fixed_gauge hp e a i).2.1
  case tstore.cons.cons.nil.nil => exact effRun_tstore_gauge hp a b [] e
  case sload.cons.nil.cons.nil =>
    have h1 := (effStep_sload_gauge hp a e).1
    rw [← effRun_toOption_fst, Option.map_map] at h1
    rw [show (fun p : Frame.State × List U256 => gaugeOf env.ctx p.1) = gaugeOf env.ctx ∘ Prod.fst from rfl, h1]
    simp [effMeter, effAvail, PlainOp.family]

/-- **`EXTCODECOPY` on a frame is `extMeter` on its gauge**, where the cold bit of the account
it reads is the state's. -/
theorem extcopy_gauge {env : Env} (hp : Priced env.ctx.block.rules) (vs : List U256) (hl : vs.length = 4)
    (msize j : Nat) (e : Frame.State)
    (hc : env.gas.cold j = decide ((vs.getD 0 0).toAddress ∉ e.substate.accessedAddresses)) :
    (PlainOp.stepCore 0 env.ctx (bareCall e vs msize 0 []) .extcodecopy).toOption.map (fun s => gaugeOf env.ctx (strip s)) =
      extMeter env.ctx.block.rules env vs msize j (gaugeOf env.ctx e) := by
  have hacc := hp.access
  rcases vs with _ | ⟨a, _ | ⟨d, _ | ⟨o, _ | ⟨n, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.getD_cons_zero] at hc
  by_cases hw : a.toAddress ∈ e.substate.accessedAddresses <;>
    simp only [hw, not_true_eq_false, not_false_eq_true, decide_false, decide_true] at hc <;>
    simp only [extMeter, Gauge.pay, acctPrice, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead,
      ReadRow.step, ReadTarget.pop, Machine.popToAddress, Machine.pop, Machine.popToNat, ReadPrice.quote,
      ReadResult.finish, bareCall, Frame.State.withMachine, Frame.State.readView, Machine.chargeGas, safeSub,
      Frame.State.accessedAddresses, hacc, hw, hc, gaugeOf, List.getD_cons_zero, List.getD_cons_succ, ite_true,
      ite_false, Bool.not_true, Bool.false_eq_true]
  · by_cases hg : Gas.warmStorageReadCost + env.ctx.block.rules.gas.codeReadSurcharge + Gas.copy * ceilDiv n.toNat 32 +
        (calculateMemoryGasCost (memorySizeAfterAccesses msize [(d.toNat, n.toNat)]) - calculateMemoryGasCost msize) ≤
          e.machine.gasLeft
    · simp [hg, Except.toOption, strip, Frame.State.applyReadTouch, Frame.State.withMachine, ReadTarget.readKey,
        Frame.State.recordAccountRead, Machine.writeMemory, Machine.memoryExpansionCost, expCosts, callMem] <;>
        first | rfl | exact ⟨rfl, rfl⟩ | skip
    · simp [hg, Except.toOption, Machine.memoryExpansionCost, expCosts, callMem]
  · by_cases hg : env.ctx.block.rules.gas.coldAccountAccess + env.ctx.block.rules.gas.codeReadSurcharge +
        Gas.copy * ceilDiv n.toNat 32 +
        (calculateMemoryGasCost (memorySizeAfterAccesses msize [(d.toNat, n.toNat)]) - calculateMemoryGasCost msize) ≤
          e.machine.gasLeft
    · simp [hg, Except.toOption, strip, Frame.State.applyReadTouch, Frame.State.withMachine, ReadTarget.readKey,
        Frame.State.recordAccountRead, Frame.State.addAccessedAddress, Substate.addAccessedAddress,
        Machine.writeMemory, Machine.memoryExpansionCost, expCosts, callMem] <;>
        first | rfl | exact ⟨rfl, rfl⟩ | skip
    · simp [hg, Except.toOption, Machine.memoryExpansionCost, expCosts, callMem]

/-- One call node of `Tree.meter_runWith`, for any continuation `go` of the caller that is `off` or
runs the rest. -/
theorem meter_call_node (sub : Frame → Option (Except Fault Frame.Result)) (env : Env)
    (hp : Priced env.ctx.block.rules) (op : MessageOp) (vs : List U256) (hl : callArity op = some vs.length)
    (msize i : Nat) (input : Bytes) (e : Frame.State) (k : Tree)
    (ih : ∀ e', k.GasMatch sub env e' →
      MeterOk env (k.meter env.ctx.block.rules (origOf env.ctx e') env (gaugeOf env.ctx e')) (k.runWith sub env e'))
    (go : Frame.State → Res) (hgo : ∀ s, go s = .off ∨ go s = k.runWith sub env (strip s))
    (hw : CallWords env vs i e)
    (hm : CallMatch sub env i e (k.GasMatch sub env) (MessageOp.step env.ctx (bareCall e vs msize (callArg op vs 0) input) op)) :
    MeterOk env ((callMeter env.ctx.block.rules env op vs msize i (gaugeOf env.ctx e)).bind
        (k.meter env.ctx.block.rules (origOf env.ctx e) env))
      (match MessageOp.step env.ctx (bareCall e vs msize (callArg op vs 0) input) op with
        | .done (.error (_, s)) => .halted (HaltView.of s)
        | .done (.ok s) => go s
        | .spawn child p =>
          match sub child with
          | none => .off
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error out => Res.of out
            | .ok s => go s) := by
  have hcg := callStep_gas hp op vs hl i msize (callArg op vs 0) input e hw
  dsimp only at hcg
  have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
  generalize MessageOp.step env.ctx (bareCall e vs msize (callArg op vs 0) input) op = o at hcg hm
  simp only [callMeter, hg]
  generalize hext : expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)] = ext at hcg ⊢
  generalize MessageCall.gasCostAndChildGas _ _ _ _ _ = cs at hcg ⊢
  obtain ⟨c1, c2⟩ := cs
  -- the gauge the meter goes on with, and the run's
  have step : ∀ s', origOf env.ctx (strip s') = origOf env.ctx e → k.GasMatch sub env (strip s') →
      gaugeOf env.ctx (strip s') = ⟨e.machine.gasLeft - (c1 + ext) + (if env.gas.fail i then c2 else env.gas.cgas i),
        env.gas.warm i, env.gas.cur i, (gaugeOf env.ctx e).refund + env.gas.cref i⟩ →
      MeterOk env (k.meter env.ctx.block.rules (origOf env.ctx e) env
        ⟨e.machine.gasLeft - (c1 + ext) + (if env.gas.fail i then c2 else env.gas.cgas i),
          env.gas.warm i, env.gas.cur i, (gaugeOf env.ctx e).refund + env.gas.cref i⟩) (go s') := by
    intro s' ho hk hgs
    rcases hgo s' with h | h
    · rw [h]; exact MeterOk.off _ _
    · rw [h, ← hgs, ← ho]; exact ih _ hk
  rcases o with (⟨_, s⟩ | s) | ⟨child, p⟩
  · simp only [CallGas] at hcg
    by_cases hC : c1 + ext ≤ e.machine.gasLeft
    · rcases hcg with h | h
      · exact absurd hC h
      · simp only [if_pos hC, if_pos h, Option.bind_none]; exact MeterOk.halted _ _
    · simp only [if_neg hC, Option.bind_none]; exact MeterOk.halted _ _
  · obtain ⟨hC, hns, hgas, hrf⟩ := hcg
    obtain ⟨hf, hcr, ⟨hpw, hpc, hpo⟩, hk⟩ := hm
    simp only [if_pos hC, if_neg hns, Option.bind_some]
    refine step s hpo hk (Gauge.ext' ?_ (fun x => by rw [hpw]) (fun x => by rw [hpc]) ?_)
    · show s.machine.gasLeft = _; rw [hgas, hf]; rfl
    · show s.substate.refund = _; rw [hrf, hcr]; simp [gaugeOf]
  · obtain ⟨hC, hns, hcpg, hcpr, hcg', hcps⟩ := hcg
    obtain ⟨hf, hm⟩ := hm
    simp only [if_pos hC, if_neg hns, Option.bind_some]
    cases hx : sub child with
    | none => exact MeterOk.off _ _
    | some x =>
      obtain ⟨r, rfl, hrg, hrr, hpost⟩ := hm x hx
      obtain ⟨s, hs, hsg, hsr⟩ := resumeCaller_gas hp.stateGas child p hcps r
      simp only [hs]
      obtain ⟨⟨hpw, hpc, hpo⟩, hk⟩ := hpost s hs
      refine step s hpo hk (Gauge.ext' ?_ (fun x => by rw [hpw]) (fun x => by rw [hpc]) ?_)
      · show s.machine.gasLeft = _; rw [hsg, hcpg, hrg, hf]; rfl
      · show s.substate.refund = _; rw [hsr, hcpr, hrr]; rfl

/-- **A tree's meter is the gas of its run.** Under rules with EIP-2929 access and one gas
dimension (`hp`), for every frame state `e` and every tree the meter covers: where the gas words
are the run's (`hm`), the run of `t` from `e` with children settled by `sub` is `off`, or halts
where the meter gives `none`, or finishes or reverts with the gauge the meter gives from `e`'s
gauge (gas left, the recipient's warm keys and storage, the refund counter). Who discharges the
hypotheses: `hp`, the block's fork; `hmt`, the receiver, evaluating `Tree.metered` on the tree;
`hm`, the read/write table and the children's statements (`Tree.GasMatch`). -/
theorem Tree.meter_runWith (sub : Frame → Option (Except Fault Frame.Result)) (env : Env)
    (hp : Priced env.ctx.block.rules) :
    ∀ (t : Tree) (e : Frame.State), t.metered = true → t.GasMatch sub env e →
      MeterOk env (t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e)) (t.runWith sub env e) := by
  intro t
  induction t with
  | charge n k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith, Tree.GasMatch] at hm ⊢
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    rw [hg]
    by_cases hn : n ≤ e.machine.gasLeft
    · rw [if_pos hn, if_pos hn]
      have := ih _ hmt (hm hn)
      rwa [gaugeOf_setGas, origOf_setGas] at this
    · rw [if_neg hn, if_neg hn]; exact MeterOk.halted _ _
  | grow n sz rs k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith, Tree.GasMatch] at hm ⊢
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    rw [hg]
    split
    · rename_i hn
      have := ih _ hmt (hm hn)
      rwa [gaugeOf_setGas, origOf_setGas] at this
    · exact MeterOk.halted _ _
  | growR n w b len sz rs k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith, Tree.GasMatch] at hm ⊢
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    rw [hg]
    split
    · rename_i hn
      have := ih _ hmt (hm hn)
      rwa [gaugeOf_setGas, origOf_setGas] at this
    · exact MeterOk.halted _ _
  | sload key k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    obtain ⟨hmap, horig⟩ := effStep_sload_gauge hp (key.eval env) e
    simp only [Tree.meter, Tree.runWith]
    cases hstep : effStep env.ctx .sload [key.eval env] e with
    | error v =>
      rw [hstep] at hmap
      rw [← hmap]
      exact MeterOk.halted _ _
    | ok e1 =>
      rw [hstep] at hmap
      rw [← hmap]
      have := ih e1 hmt (hm e1 hstep)
      rwa [horig e1 hstep] at this
  | sstore key v k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith]
    cases hs : env.ctx.isStatic with
    | true =>
      obtain ⟨w, hw⟩ := effStep_sstore_static hs (key.eval env) (v.eval env) e
      simp only [ite_true, hw]
      exact MeterOk.halted _ _
    | false =>
      obtain ⟨hmap, horig⟩ := effStep_sstore_gauge hp hs (key.eval env) (v.eval env) e
      simp only [Bool.false_eq_true, ite_false]
      cases hstep : effStep env.ctx .sstore [key.eval env, v.eval env] e with
      | error w =>
        rw [hstep] at hmap
        rw [← hmap]
        exact MeterOk.halted _ _
      | ok e1 =>
        rw [hstep] at hmap
        rw [← hmap]
        have := ih e1 hmt (hm e1 hstep)
        rwa [horig e1 hstep] at this
  | log ts dd k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith]
    cases hs : env.ctx.isStatic with
    | true => simp only [ite_true]; exact MeterOk.halted _ _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have := ih _ hmt hm
      rwa [gaugeOf_addLog, origOf_addLog] at this
  | logR ts h x l k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith]
    cases hs : env.ctx.isStatic with
    | true => simp only [ite_true]; exact MeterOk.halted _ _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have := ih _ hmt hm
      rwa [gaugeOf_addLog, origOf_addLog] at this
  | branch c nz z ihnz ihz =>
    intro e hmt hm
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    simp only [Tree.GasMatch] at hm
    simp only [Tree.meter, Tree.runWith]
    by_cases h0 : c.eval env = 0
    · rw [if_pos h0] at hm ⊢; rw [if_pos h0]; exact ihz e hmt.2 hm
    · rw [if_neg h0] at hm ⊢; rw [if_neg h0]; exact ihnz e hmt.1 hm
  | guard c d k ih =>
    intro e hmt hm
    simp only [Tree.metered] at hmt
    simp only [Tree.meter, Tree.runWith]
    split
    · exact ih e hmt hm
    · exact MeterOk.off _ _
  | ret d n =>
    intro e _ _
    exact Or.inr ⟨_, e, Or.inl rfl, rfl⟩
  | revert d n =>
    intro e _ _
    exact Or.inr ⟨_, e, Or.inr rfl, rfl⟩
  | stop =>
    intro e _ _
    exact Or.inr ⟨_, e, Or.inl rfl, rfl⟩
  | retR h x l =>
    intro e _ _
    exact Or.inr ⟨_, e, Or.inl rfl, rfl⟩
  | revertR h x l =>
    intro e _ _
    exact Or.inr ⟨_, e, Or.inr rfl, rfl⟩
  | invalid =>
    intro e _ _
    exact MeterOk.halted _ _
  | eff op args out k ih =>
    intro e hmt hm
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    obtain ⟨hsh, hk⟩ := hmt
    obtain ⟨hc, hm⟩ := hm
    have hmap := effRun_gauge (env := env) hp op (args.map (Expr.eval env)) out e (by rw [List.length_map]; exact hsh) hc
    simp only [Tree.meter, Tree.runWith]
    cases hrun : effRun env.ctx op (args.map (·.eval env)) e with
    | error v =>
      rw [hrun] at hmap
      rw [← hmap]
      exact MeterOk.halted _ _
    | ok p =>
      obtain ⟨e', outs⟩ := p
      rw [hrun] at hmap
      rw [← hmap]
      simp only [Except.toOption, Option.map_some, Option.bind_some]
      split
      · have := ih e' hk (hm e' outs hrun)
        rwa [effRun_orig hrun] at this
      · exact MeterOk.off _ _
  | extcopy args msize j k ih =>
    intro e hmt hm
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hk⟩ := hmt
    obtain ⟨hc, hm⟩ := hm
    have hmap := extcopy_gauge (env := env) hp (args.map (Expr.eval env)) (by rw [List.length_map]; exact hlen) (msize.eval env) j e hc
    simp only [Tree.meter, Tree.runWith]
    cases hrun : PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | error p =>
      obtain ⟨_, s⟩ := p
      rw [hrun] at hmap
      rw [← hmap]
      exact MeterOk.halted _ _
    | ok s =>
      rw [hrun] at hmap
      rw [← hmap]
      simp only [Except.toOption, Option.map_some, Option.bind_some]
      split
      · have := ih (strip s) hk (hm s hrun)
        rwa [show origOf env.ctx (strip s) = origOf env.ctx e from origOf_congr _ ((stepCore_created hrun).trans rfl)] at this
      · exact MeterOk.off _ _
  | call op args msize input i n k ih =>
    intro e hmt hm
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hl, hk⟩ := hmt
    obtain ⟨hw, hm⟩ := hm
    simp only [Tree.meter, Tree.runWith]
    exact meter_call_node sub env hp op (args.map (fun x : Expr => x.eval env)) (by rw [List.length_map]; exact hl)
      (msize.eval env) i (input.bytes env) e k (fun e' h => ih e' hk h) _ (fun s => by split <;> simp) hw hm
  | callR op args msize h i k ih =>
    intro e hmt hm
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hl, hk⟩ := hmt
    obtain ⟨hw, hm⟩ := hm
    simp only [Tree.meter, Tree.runWith]
    exact meter_call_node sub env hp op (args.map (fun x : Expr => x.eval env)) (by rw [List.length_map]; exact hl)
      (msize.eval env) i _ e k (fun e' h => ih e' hk h) _ (fun s => by split <;> simp) hw hm
  | selfdestruct _ _ => intro e hmt; simp [Tree.metered] at hmt

#assert_std_axioms effStep_sstore_static stepCore_created effRun_gauge extcopy_gauge callStep_gas resumeCaller_gas
  meter_call_node Tree.meter_runWith

end Dreggference.Evm.Sym
