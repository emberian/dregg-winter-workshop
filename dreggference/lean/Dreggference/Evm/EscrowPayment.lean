-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirOrderGate
import Dreggference.Evm.TxPlain
import Jaune.FrameRun.Entered
import Dsig.Tooth

/-!
# Storage across a value payment

Opening the actual Jaune CALL suffices when the destination has no code.
An entry that runs a frame stops immediately. A precompile settles at entry.
Either way the balance transfers keep the storage of every account with code
or a nonce, in particular a deployed escrow's order slots.
-/

namespace Dreggference.Evm.EscrowPayment
open Jaune Dreggference.Evm Dreggference.Evm.StaticWorld Dreggference.Evm.Wp
set_option autoImplicit false

private def Plain (w : World) : MessageOp.Outcome → Prop
  | .done (.error e) => e.2.world = w
  | .done (.ok t) => t.world = w
  | .spawn f _ => f.message.context.code.size = 0 ∧ f.message.kind = .call ∧ f.checkpoint.world = w

private theorem machine_error {s : Frame.State} {f : Machine → Except (ExceptionalHalt × Machine) Machine}
    {e : ExceptionalHalt × Frame.State} (h : s.liftMachine f = .error e) : e.2.world = s.world := by
  unfold Frame.State.liftMachine at h
  split at h <;> cases h
  rfl

private theorem push_zero (s : Frame.State) (f : Frame.State → Frame.State) (hf : ∀ t, (f t).world = t.world) :
    Plain s.world (.ofExcept (s.push 0 >>= fun t => pure (.done (.ok (f t))))) := by
  cases h : s.push 0 with
  | error e => exact machine_error (s := s) (f := Machine.push 0) h
  | ok t => exact (hf t).trans (machine_ok (s := s) (f := Machine.push 0) h)

private theorem prepare (ctx : CallContext) (s : Frame.State) (gas : Nat) (v : U256) (a : Address)
    (i n o z : Nat) (code : ByteArray) (hc : code.size = 0) :
    Plain s.world (prepareCall.step ctx s gas v ctx.recipient a a true false i n o z code false) := by
  unfold prepareCall.step
  simp only
  split
  · exact push_zero ((s.withReturnData []).withGasLeft ((s.withReturnData []).gasLeft + gas)) id (fun _ => rfl)
  · exact ⟨hc, rfl, rfl⟩

private theorem pay_tail (ctx : CallContext) (s : Frame.State) (cost gas : Nat) (v : U256) (a : Address)
    (i n o z : Nat) (code : ByteArray) (hc : code.size = 0) :
    Plain s.world (.ofExcept do
      let s ← s.chargeGas cost
      Except.assert (!ctx.isStatic ∨ v = 0) (.writeInStaticContext .none, s)
      let s := s.extendMemoryForAccesses [(i, n), (o, z)]
      if (s.account ctx.recipient).balance < v then
        let s ← s.push 0
        return .done (.ok ((s.withReturnData []).withGasLeft (s.gasLeft + gas)))
      else
        return prepareCall.step ctx s gas v ctx.recipient a a true false i n o z code false) := by
  cases h : s.chargeGas cost with
  | error e => exact machine_error (s := s) (f := Machine.chargeGas cost) h
  | ok t =>
    have eq := (P3AirInvoke.charge_ok h).2.2
    rw [← eq]
    simp only [Sym.ok_bind, Except.assert]
    split
    · simp only [Sym.ok_bind]
      split
      · exact push_zero (t.extendMemoryForAccesses [(i, n), (o, z)])
          (fun u => (u.withReturnData []).withGasLeft (u.gasLeft + gas)) (fun _ => rfl)
      · exact prepare ctx (t.extendMemoryForAccesses [(i, n), (o, z)]) gas v a i n o z code hc
    · rfl

private theorem plain_call {ctx : CallContext} (hsg : ctx.block.rules.stateGas = none) {s : Frame.State}
    {g a v i n o z : U256} {rest : List U256}
    (hs : s.machine.stack = g :: a :: v :: i :: n :: o :: z :: rest)
    (hc : (s.code a.toAddress).size = 0) : Plain s.world (MessageOp.step ctx s .call) := by
  have hd : getDelegatedCodeAddress (s.code a.toAddress) = none := by
    simp [getDelegatedCodeAddress, isValidDelegation, hc, eoaDelegatedCodeLength]
  rcases s with ⟨⟨stk, mem, gl, sg, rdata⟩, w, sub, tr⟩
  change stk = _ at hs
  subst hs
  simp only [MessageOp.step, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress, Machine.pop,
    Frame.State.withMachine, Sym.ok_bind]
  let t : Frame.State := ⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩
  cases ctx.block.rules.access <;> simp only []
  · rw [P3AirInvoke.accessDelegation_plain _ t a.toAddress hd]
    exact pay_tail ctx t _ _ _ _ _ _ _ _ _ hc
  · rw [P3AirInvoke.accessDelegation_plain _ (t.addAccessedAddress a.toAddress) a.toAddress hd]
    exact pay_tail ctx (t.addAccessedAddress a.toAddress) _ _ _ _ _ _ _ _ _ hc

/-- A non-static CALL on a fork without state gas to an account without
code keeps the storage of every account with code or a nonce. -/
theorem _root_.Dreggference.Evm.Wp.Ran.plain_keeps {ctx : CallContext}
    {w w' : World} {to v : Nat} {input : Bytes} {outs : List Nat}
    (h : Ran ctx false w w' to v input outs) (hsg : ctx.block.rules.stateGas = none)
    (hc : (w.state.get (Nat.toU256 to).toAddress).code.size = 0) : Keeps w w' := by
  obtain ⟨s, t, g, rest, rest', rfl, stack, -, hrun, -, rfl, -⟩ := h
  simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append] at stack hrun
  have q := plain_call hsg stack hc
  unfold runNextOpJaune at hrun
  simp only [NextOp.step] at hrun
  cases ho : MessageOp.step ctx s .call with
  | done res =>
    rw [ho] at q hrun
    cases res with
    | error e => cases hrun
    | ok u => cases hrun; rw [show t.world = s.world from q]; exact Keeps.refl _
  | spawn child p =>
    rw [ho] at q hrun
    obtain ⟨empty, hk, hcp⟩ := q
    simp only [MessageOp.Outcome.toStep] at hrun
    split at hrun
    · cases hrun
    · rename_i u hr
      cases hrun
      rcases resumed_world hsg hr with ⟨o, gas, sg, w, sub, tr, e, hw⟩ | hw
      · rw [hw, ← hcp]
        cases he : enter child with
        | done result =>
          rw [he] at e
          simp only at e
          subst e
          exact (entered_keeps hk).2 _ _ _ _ _ _ he
        | run cr =>
          rw [he] at e
          obtain ⟨hcx, hen⟩ := (entered_keeps hk).1 _ he
          obtain ⟨ex, hraw, hs'⟩ := bind_ok e
          obtain ⟨s', hex, rfl⟩ := settle_world hk hs' _ _ _ _ _ _ rfl
          obtain ⟨pc, -, -⟩ := Frame.enterWith_run (f := child) (start := child.startState) he
          rcases cr with ⟨pc', cx, st⟩
          change pc' = 0 at pc
          subst pc'
          have noCode : cx.code.size = 0 := by
            change cx = _ at hcx
            rw [hcx]
            exact empty
          rw [TxPlain.run_empty cx st noCode, hex] at hraw
          cases hraw
          exact hen
      · rw [hw, hcp]; exact Keeps.refl _

open Dreggference.Evm.WhirOrderGate

/-- The known-leaf query takes the read-only branch of the deployed gate.
The caller resumes in exactly the world in which it asked. -/
theorem known_world {pg : WhirOrderGate.Params} {ctx : CallContext} {w u : World}
    {a leaf : Nat} (bound : leaf < 2 ^ 256) (d : Deployed pg ctx w a)
    (h : Ran ctx true w u a 0 (callInput OrderEscrow.Sel.known [leaf] []) [1]) : u = w := by
  have hlen : (callInput OrderEscrow.Sel.known [leaf] []).length < 2 ^ 256 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨cc, s, o, x, data, code, stack, start, run, finish, -, -, here, block, mem⟩ :=
    h.child d.stateGas hlen (by decide) d.plain d.notPrecompile
  have r : OrderEscrow.Runs (gate pg) cc s :=
    ⟨by rw [code]; exact d.code, by rw [block]; exact d.stateGas, stack, mem,
      by rw [start, here]; exact d.held⟩
  have sel : selOf cc = OrderEscrow.Sel.known := by
    unfold selOf cdRange
    rw [data]
    exact (known_input bound).1
  obtain ⟨l, -, out⟩ := whirOrderGate_outcome r run
  suffices ∀ {v : World}, Outcome pg cc s.world l v → v = s.world from
    finish.symm.trans ((this out).trans start)
  intro v o
  cases o with
  | said | saidRoot | saidAnchor | saidSeq => rfl
  | admitted _ e | opened _ _ e | anchorSet _ e => exact absurd (sel.symm.trans e) (by decide)

private theorem slots_after_write {ctx : CallContext} {w v : World} {to : Nat}
    (hsg : ctx.block.rules.stateGas = none) (held : w.state.Protected ctx.recipient)
    (empty : (w.state.get (Nat.toU256 to).toAddress).code.size = 0)
    (paid : Ran ctx false (write ctx w (OrderEscrow.orderId ctx) 2) v to (OrderEscrow.amount ctx) [] []) :
    ∀ k, slot ctx v k = slot ctx (write ctx w (OrderEscrow.orderId ctx) 2) k := by
  have still : (write ctx w (OrderEscrow.orderId ctx) 2).state.Protected ctx.recipient := by
    simpa only [write, Jaune.State.Protected, Jaune.State.setStorageValue_get_self] using held
  have same : ((write ctx w (OrderEscrow.orderId ctx) 2).state.get (Nat.toU256 to).toAddress).code.size = 0 := by
    by_cases eq : ctx.recipient = (Nat.toU256 to).toAddress
    · simpa only [write, ← eq, Jaune.State.setStorageValue_get_self] using empty
    · simpa only [write, Jaune.State.setStorageValue_get_ne _ eq] using empty
  intro k
  unfold slot
  rw [((paid.plain_keeps hsg same) ctx.recipient still).2]

/-- The payout starts at the write closing the order, immediately after
the gate read. Neither operation changes the target's code. -/
theorem payout_slots {pg : WhirOrderGate.Params} {ctx : CallContext} {w u v : World}
    {a to : Nat} (d : Deployed pg ctx w a) (held : w.state.Protected ctx.recipient)
    (empty : (w.state.get (Nat.toU256 to).toAddress).code.size = 0)
    (read : Ran ctx true w u a 0 (callInput OrderEscrow.Sel.known [OrderEscrow.leaf ctx] []) [1])
    (paid : Ran ctx false (write ctx u (OrderEscrow.orderId ctx) 2) v to (OrderEscrow.amount ctx) [] []) :
    ∀ k, slot ctx v k = slot ctx (write ctx u (OrderEscrow.orderId ctx) 2) k := by
  have gate := known_world (U256.toNat_lt _) d read
  subst u
  exact slots_after_write d.stateGas held empty paid

/-- Mutating just the order slot after the write would reopen the escrow.
A successful plain payout cannot produce this post-world. -/
#tooth tooth_plain_payout_refuses_reopening :
    ∀ {ctx : CallContext} {w : World} {to : Nat},
      ctx.block.rules.stateGas = none → w.state.Protected ctx.recipient →
      (w.state.get (Nat.toU256 to).toAddress).code.size = 0 →
      let k := OrderEscrow.orderId ctx
      let closed := write ctx w k 2
      let reopened := write ctx closed k 1
      slot ctx closed k = 2 ∧ slot ctx reopened k = 1 ∧
        ¬ Ran ctx false closed reopened to (OrderEscrow.amount ctx) [] [] := by
  intro ctx w to hsg held empty k closed reopened
  have before : slot ctx closed k = 2 := Erc8551.Gate.slot_write_self (by decide)
  have after : slot ctx reopened k = 1 := Erc8551.Gate.slot_write_self (by decide)
  refine ⟨before, after, fun paid => ?_⟩
  have eq := slots_after_write hsg held empty paid k
  exact absurd (after.symm.trans (eq.trans before)) (by decide)

#assert_std_axioms Plain machine_error push_zero prepare pay_tail plain_call slots_after_write
#assert_std_axioms Wp.Ran.plain_keeps known_world payout_slots tooth_plain_payout_refuses_reopening

end Dreggference.Evm.EscrowPayment
