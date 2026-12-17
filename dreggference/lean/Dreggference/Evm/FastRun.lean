-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Jaune.MessageCall.Trace

/-!
# Jaune's interpreter with one jump-destination table per frame

Jaune's jump step checks a destination with `Jaune.jumpable`, whose backward scan
(`noPushBefore`) takes time exponential in the number of push opcodes before the destination,
and Jaune's compiled `JUMP` and `JUMPI` call it on every jump. A real mainnet transaction does
not finish under it. This module runs the same interpreter with the jump test as a parameter
and, for every frame that runs code, one table of its valid jump destinations, built by a single
forward scan of its code when the frame is entered:

* `jumpTable code` holds, at `k`, `Jaune.jumpdestOk code k` (`okOf_jumpTable`), which is
  `jumpable code k` by Jaune's own `jumpable_eq_jumpdestOk`;
* `stepWith ok r` is `Jaune.step r` with `ok` in place of `jumpable r.context.code`, and equals it
  whenever `ok` agrees with `jumpable` on that code (`stepWith_eq`);
* the drivers below copy Jaune's traced drivers (`Jaune.Trace.runFrameFueled`, `runFrame`,
  `runTop`, `runPrepared`, `runInput`, `runTransaction`, in `Jaune/MessageCall/Trace.lean`) with
  `stepWith` and the frame's table in place of `step`. Each returns Jaune's certificate type, whose
  erased proof field says its value is Jaune's own function on the same arguments:
  `Frame.runFueled`, `Frame.run`, `Frame.runTop`, `TopLevel.run` and `Transaction.run`.

So `Transaction.runFast = Transaction.run` (`Transaction.runFast_eq`) for every block, state,
block output, transaction and index, and a sink sees the same events Jaune's traced driver would
emit.
-/

namespace Dreggference.Evm.FastRun

open Jaune

/-! ## The jump test as a parameter -/

/-- `Jaune.JumpOp.stepCore` with `ok` as the jump test. -/
def jumpStepCore (ok : Nat → Bool) (pc : Nat) (s : Frame.State) :
    JumpOp → Except (ExceptionalHalt × Frame.State) (Nat × Frame.State)
  | .jumpdest => do
    let s ← s.chargeGas Gas.jumpdest
    .ok (pc + 1, s)
  | .jump => do
    let (dest, s) ← s.pop
    let s ← s.chargeGas Gas.mid
    Except.assert (ok dest.toNat) (.invalidJumpDestination .none, s)
    .ok (dest.toNat, s)
  | .jumpi => do
    let (dest, s) ← s.pop
    let (cond, s) ← s.pop
    let s ← s.chargeGas Gas.high
    let pc' : Nat ←
      if cond = 0 then .ok (pc + 1)
      else do
        Except.assert (ok dest.toNat) (.invalidJumpDestination .none, s)
        .ok dest.toNat
    .ok (pc', s)

/-- `ok` is the jump test of `code`. -/
def JumpsOk (ok : Nat → Bool) (code : ByteArray) : Prop := ∀ k, ok k = jumpable code k

theorem jumpStepCore_eq {ok : Nat → Bool} {ctx : CallContext} (h : JumpsOk ok ctx.code)
    (pc : Nat) (s : Frame.State) (j : JumpOp) :
    jumpStepCore ok pc s j = JumpOp.stepCore pc ctx s j := by
  obtain rfl : ok = jumpable ctx.code := funext h
  cases j <;> rfl

/-- `Jaune.step` with `ok` as the jump test. -/
def stepWith (ok : Nat → Bool) (r : Frame.Running) : Except Fault Step :=
  match r.getOp with
  | some (.jump j) =>
    .ok (Step.ofJump (match jumpStepCore ok r.pc r.state j with
      | .error e => .error e
      | .ok (pc, s) => .ok ⟨pc, r.context, s⟩))
  | _ => step r

theorem stepWith_eq {ok : Nat → Bool} {r : Frame.Running} (h : JumpsOk ok r.context.code) :
    stepWith ok r = step r := by
  unfold stepWith step
  split
  · rename_i j hj
    rw [hj, jumpStepCore_eq h]
    rfl
  · rfl

/-! ## One table per frame -/

/-- The valid jump destinations of `code`, by one forward scan (`Jaune.opStarts`). -/
def jumpTable (code : ByteArray) : Array Bool :=
  let starts := (opStarts code).toArray
  Array.ofFn (n := code.size) fun i => decide (code[i] = JumpOp.toUInt8 .jumpdest) && starts.getD i false

def okOf (t : Array Bool) (k : Nat) : Bool := if h : k < t.size then t[k] else false

theorem okOf_jumpTable (code : ByteArray) : JumpsOk (okOf (jumpTable code)) code := by
  intro k
  rw [jumpable_eq_jumpdestOk]
  unfold okOf jumpTable jumpdestOk opStartAt
  by_cases hk : k < code.size
  · simp only [Array.size_ofFn, hk, dite_true, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, List.getD_eq_getElem?_getD, Bool.decide_and, Bool.decide_eq_true]
    rfl
  · simp [hk]

/-! ## The traced drivers -/

/-- `Jaune.Trace.runFrameFueled` with the jump test `ok` of the running frame's code; each child
gets its own code's table. -/
def runFrameFueled {m : Type → Type} [Monad m] (sink : Trace.Sink m) (msg : Message) :
    (ok : Nat → Bool) → (r : Frame.Running) → JumpsOk ok r.context.code → (fuel : Nat) →
      Trace.Context → Nat → m (Trace.CertifiedFueled r fuel)
  | _, _, _, 0, context, nextFrame => do
    sink (.exited context none)
    pure ⟨Fueled.exhausted, nextFrame, by simp only [Jaune.Frame.runFueled]⟩
  | ok, r, hok, fuel + 1, context, nextFrame => do
    match hstep' : stepWith ok r with
    | .error fault =>
      have hstep : step r = .error fault := (stepWith_eq hok).symm.trans hstep'
      sink (.instruction context msg r (.error fault))
      sink (.exited context (some (.error fault)))
      pure ⟨Fueled.ofExcept (.error fault), nextFrame, by simp only [Jaune.Frame.runFueled, hstep]⟩
    | .ok (.exit e) =>
      have hstep : step r = .ok (.exit e) := (stepWith_eq hok).symm.trans hstep'
      sink (.instruction context msg r (.ok (.exit e)))
      sink (.exited context (some (.ok e)))
      pure ⟨Fueled.ofExcept (.ok e), nextFrame, by simp only [Jaune.Frame.runFueled, hstep]⟩
    | .ok (.next pc s) =>
      have hstep : step r = .ok (.next pc s) := (stepWith_eq hok).symm.trans hstep'
      sink (.instruction context msg r (.ok (.next pc s)))
      cast (congrArg (fun expected => m (Trace.Certified expected)) (by
        simp only [Jaune.Frame.runFueled, hstep]))
        (runFrameFueled sink msg ok ⟨pc, r.context, s⟩ hok fuel context nextFrame)
    | .ok (.spawn child p pc) =>
      have hstep : step r = .ok (.spawn child p pc) := (stepWith_eq hok).symm.trans hstep'
      sink (.instruction context msg r (.ok (.spawn child p pc)))
      let childContext := { context with frame := nextFrame, depth := context.depth + 1 }
      let rules := r.context.block.rules
      match hentry : enter child with
      | .done settled =>
        sink (.entered childContext child (.done settled))
        sink (.settled childContext child settled)
        match hresume : Trace.resumed rules child p settled with
        | .ok (.ok s) =>
          sink (.resumed context nextFrame (.ok (.ok s)))
          cast (congrArg (fun expected => m (Trace.Certified expected)) (by
            rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only; rw [hresume]; rfl))
            (runFrameFueled sink msg ok ⟨pc, r.context, s⟩ hok fuel context (nextFrame + 1))
        | .ok (.error (reason, s)) =>
          sink (.resumed context nextFrame (.ok (.error (reason, s))))
          sink (.exited context (some (.ok (.halted reason s))))
          pure ⟨Fueled.ofExcept (.ok (.halted reason s)), nextFrame + 1, by
            rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only; rw [hresume]; rfl⟩
        | .error fault =>
          sink (.resumed context nextFrame (.error fault))
          sink (.exited context (some (.error fault)))
          pure ⟨Fueled.ofExcept (.error fault), nextFrame + 1, by
            rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only; rw [hresume]; rfl⟩
      | .run cr =>
        sink (.entered childContext child (.run cr))
        let childResult ← runFrameFueled sink child.message (okOf (jumpTable cr.context.code)) cr
          (okOf_jumpTable cr.context.code) fuel childContext (nextFrame + 1)
        match hchild : childResult.value.run with
        | none =>
          sink (.exited context none)
          pure ⟨Fueled.exhausted, childResult.nextFrame, by
            rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only
            rw [← childResult.erases, hchild]; rfl⟩
        | some x =>
          let settled := x >>= settle child
          sink (.settled childContext child settled)
          match hresume : Trace.resumed rules child p settled with
          | .ok (.ok s) =>
            sink (.resumed context nextFrame (.ok (.ok s)))
            cast (congrArg (fun expected => m (Trace.Certified expected)) (by
              rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only
              rw [← childResult.erases, hchild]; dsimp only [Option.map]; rw [hresume]; rfl))
              (runFrameFueled sink msg ok ⟨pc, r.context, s⟩ hok fuel context childResult.nextFrame)
          | .ok (.error (reason, s)) =>
            sink (.resumed context nextFrame (.ok (.error (reason, s))))
            sink (.exited context (some (.ok (.halted reason s))))
            pure ⟨Fueled.ofExcept (.ok (.halted reason s)), childResult.nextFrame, by
              rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only
              rw [← childResult.erases, hchild]; dsimp only [Option.map]; rw [hresume]; rfl⟩
          | .error fault =>
            sink (.resumed context nextFrame (.error fault))
            sink (.exited context (some (.error fault)))
            pure ⟨Fueled.ofExcept (.error fault), childResult.nextFrame, by
              rw [Trace.runFrameFueled_spawn hstep, hentry]; dsimp only
              rw [← childResult.erases, hchild]; dsimp only [Option.map]; rw [hresume]; rfl⟩
  termination_by _ _ _ fuel _ _ => fuel

/-- `Jaune.Trace.runFrame`: the same sufficient fuel as Jaune's total interpreter. -/
def runFrame {m : Type → Type} [Monad m] (sink : Trace.Sink m) (msg : Message)
    (r : Frame.Running) (context : Trace.Context) (nextFrame : Nat) :
    m (Trace.CertifiedFrame r) := do
  let result ← runFrameFueled sink msg (okOf (jumpTable r.context.code)) r
    (okOf_jumpTable r.context.code) (sufficientFuel r.state.machine.gasMeasure) context nextFrame
  match hrun : result.value.run with
  | some x =>
    pure ⟨x, result.nextFrame, by simp only [Jaune.Frame.run, ← result.erases, hrun]⟩
  | none =>
    pure ⟨.error (.internal (.invariant .none)), result.nextFrame, by
      simp only [Jaune.Frame.run, ← result.erases, hrun]⟩

/-- `Jaune.Trace.runTop`. -/
def runTop {m : Type → Type} [Monad m] (sink : Trace.Sink m) (f : Frame)
    (runId : String) : m (Trace.CertifiedTop f) := do
  let context : Trace.Context := ⟨runId, 0, 1⟩
  match hentry : enterWith f f.checkpoint with
  | .done settled =>
    sink (.entered context f (.done settled))
    sink (.settled context f settled)
    pure ⟨settled.map (fun value => ⟨none, value⟩), 1, by
      simp only [Frame.runTop, hentry]⟩
  | .run r =>
    sink (.entered context f (.run r))
    let result ← runFrame sink f.message r context 1
    let settled := result.value >>= settle f
    sink (.settled context f settled)
    pure ⟨settled.map (fun value => ⟨some r, value⟩), result.nextFrame, by
      simp only [Frame.runTop, hentry, settled, result.erases]⟩

/-- `Jaune.Trace.runPrepared`. -/
def runPrepared {m : Type → Type} [Monad m] (sink : Trace.Sink m)
    (reportRefund : Nat → m Unit) (preparation : TopLevel.Preparation) (runId : String)
    : m (Trace.CertifiedPrepared preparation) := do
  match hprep : preparation with
  | .refused reason => pure ⟨.ok (.refused reason), by rw [hprep]; rfl⟩
  | .frame f refund =>
    reportRefund refund
    let result ← runTop sink f runId
    pure ⟨result.run.map (.frame f refund), by
      rw [result.run_erases, hprep]
      rfl⟩

/-- `Jaune.Trace.runInput`. -/
def runInput {m : Type → Type} [Monad m] (sink : Trace.Sink m)
    (reportRefund : Nat → m Unit) (input : TopLevel.Input) (runId : String) :
    m (Trace.CertifiedInput input) := do
  match h : TopLevel.prepare input with
  | .error fault => pure ⟨.error fault, by rw [TopLevel.run, h]; rfl⟩
  | .ok prepared =>
    let result ← runPrepared sink reportRefund prepared.toPreparation runId
    pure ⟨result.run, by rw [result.erases, TopLevel.run, h]; rfl⟩

/-- `Jaune.Trace.runTransaction`: admit, prepare, run traced and settle a signed transaction. -/
def runTransaction {m : Type → Type} [Monad m] (sink : Trace.Sink m)
    (authorizationRefund : Nat → m Unit) (block : BlockContext) (state : State) (bout : BlockOutput)
    (tx : Jaune.Transaction) (index : Nat) (runId : String) :
    m (Trace.CertifiedTransaction block state bout tx index) := do
  match ha : Transaction.admit block state bout tx index with
  | .error error =>
    pure ⟨.error error, by simp only [Transaction.run, ha, bind, Except.bind]⟩
  | .ok admitted =>
    match hp : Transaction.prepare block state admitted tx with
    | .error error =>
      pure ⟨.error error, by simp only [Transaction.run, ha, hp, bind, Except.bind]⟩
    | .ok prepared =>
      let message := prepared.input.message
      let reportRefund := if message.context.block.rules.stateGas.isNone && message.target.isSome
        then authorizationRefund else fun _ => pure ()
      let result ← runInput sink reportRefund prepared.input runId
      let value := do
        let run ← result.run.mapError (fun fault => TransitionError.vm fault.toEvmError)
        Transaction.settle admitted prepared tx index run
      pure ⟨value, by simp only [value, result.erases, Transaction.run, ha, hp, bind, Except.bind]⟩

/-! ## Without a sink -/

/-- A transaction run with the frame tables and no trace. -/
def Transaction.runFast (block : BlockContext) (state : State) (bout : BlockOutput)
    (tx : Jaune.Transaction) (index : Nat) : Except TransitionError (Transaction.Result × BlockOutput) :=
  (runTransaction (m := Id) (fun _ => pure ()) (fun _ => pure ()) block state bout tx index "").value

/-- The fast run is Jaune's `Transaction.run`, for every block, state, block output, transaction
and index. -/
theorem Transaction.runFast_eq (block : BlockContext) (state : State) (bout : BlockOutput)
    (tx : Jaune.Transaction) (index : Nat) :
    Transaction.runFast block state bout tx index = Jaune.Transaction.run block state bout tx index :=
  (runTransaction (m := Id) (fun _ => pure ()) (fun _ => pure ()) block state bout tx index "").erases

/-- The fast driver with no sink is Jaune's `Frame.runFueled`, for every message, jump test of
the frame's code, frame, fuel and trace context. -/
theorem runFrameFueled_eq (msg : Message) (ok : Nat → Bool) (r : Frame.Running)
    (hok : JumpsOk ok r.context.code) (fuel : Nat) (c : Trace.Context) (n : Nat) :
    (runFrameFueled (m := Id) (fun _ => pure ()) msg ok r hok fuel c n).value =
      Jaune.Frame.runFueled r fuel :=
  (runFrameFueled (m := Id) (fun _ => pure ()) msg ok r hok fuel c n).erases

/-- A frame run with the frame tables and no trace. The message only labels trace events, which
there are none of, so any message will do; this one is the frame's own context. -/
def Frame.runFast (r : Frame.Running) : Except Fault Frame.Exit :=
  (runFrame (m := Id) (fun _ => pure ())
    { context := r.context, kind := .call, codeAddress := none, target := none, gas := 0,
      stateGasGrant := 0, transfersValue := false, disablePrecompiles := false }
    r ⟨"", 0, 1⟩ 1).value

/-- Jaune's `Frame.run` is the fast run, and the compiled-code substitution: code compiled with this
in scope (any module importing this one) runs `Frame.runFast` wherever it calls `Frame.run`, as
the lifter's `Tree.run` does for a call's child frame. -/
@[csimp] theorem Frame.run_eq_runFast : @Jaune.Frame.run = @Frame.runFast := by
  funext r
  exact (runFrame (m := Id) (fun _ => pure ())
    { context := r.context, kind := .call, codeAddress := none, target := none, gas := 0,
      stateGasGrant := 0, transfersValue := false, disablePrecompiles := false }
    r ⟨"", 0, 1⟩ 1).erases.symm

end Dreggference.Evm.FastRun
