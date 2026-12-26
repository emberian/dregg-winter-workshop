-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirOrderGate
import Dreggference.Evm.TxPlain
import Jaune.FrameRun.Entered
import Dsig.Tooth

/-!
# Storage across a value payment

Resolve the destination code, including EIP-7702, and open the value CALL.
If a distinct recipient changes a deployed escrow's storage, an actual
execution prefix reaches a non-static message instruction or SELFDESTRUCT.
The recipient can write its own storage and make arbitrary static callbacks.
Only the instructions reached by this execution matter.
-/

namespace Dreggference.Evm.EscrowPayment
open Jaune Dreggference.Evm Dreggference.Evm.StaticWorld Dreggference.Evm.Wp
set_option autoImplicit false

/-- The bytes selected for an ordinary CALL on this fork. -/
def effective (rules : ForkRules) (w : World) (a : Address) : ByteArray :=
  let code := (w.state.get a).code
  if rules.delegationEnabled then
    match getDelegatedCodeAddress code with
    | some b => (w.state.get b).code
    | none => code
  else code

private theorem route (rules : ForkRules) (s : Frame.State) (a : Address) :
    ∃ d addr cost t, rules.accessDelegation s a =
      (d, addr, effective rules s.world a, cost, t) ∧ t.world = s.world := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation effective
  simp only
  split
  · cases getDelegatedCodeAddress (s.code a) <;> exact ⟨_, _, _, _, rfl, rfl⟩
  · exact ⟨_, _, _, _, rfl, rfl⟩

private def Plain (w : World) (a : Address) (block : BlockContext) (code : ByteArray) : MessageOp.Outcome → Prop
  | .done (.error e) => e.2.world = w
  | .done (.ok t) => t.world = w
  | .spawn f _ => f.message.context.code = code ∧ f.message.context.recipient = a ∧
      f.message.context.block = block ∧ f.message.kind = .call ∧ f.checkpoint.world = w

private theorem machine_error {s : Frame.State} {f : Machine → Except (ExceptionalHalt × Machine) Machine}
    {e : ExceptionalHalt × Frame.State} (h : s.liftMachine f = .error e) : e.2.world = s.world := by
  unfold Frame.State.liftMachine at h
  split at h <;> cases h
  rfl

private theorem push_zero {a : Address} {block : BlockContext} {code : ByteArray} (s : Frame.State) (f : Frame.State → Frame.State) (hf : ∀ t, (f t).world = t.world) :
    Plain s.world a block code (.ofExcept (s.push 0 >>= fun t => pure (.done (.ok (f t))))) := by
  cases h : s.push 0 with
  | error e => exact machine_error (s := s) (f := Machine.push 0) h
  | ok t => exact (hf t).trans (machine_ok (s := s) (f := Machine.push 0) h)

private theorem prepare (ctx : CallContext) (s : Frame.State) (gas : Nat) (v : U256) (a : Address)
    (i n o z : Nat) (code : ByteArray) (addr : Address) (dis : Bool) :
    Plain s.world a ctx.block code (prepareCall.step ctx s gas v ctx.recipient a addr true false i n o z code dis) := by
  unfold prepareCall.step
  simp only
  split
  · exact push_zero ((s.withReturnData []).withGasLeft ((s.withReturnData []).gasLeft + gas)) id (fun _ => rfl)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem pay_tail (ctx : CallContext) (s : Frame.State) (cost gas : Nat) (v : U256) (a : Address)
    (i n o z : Nat) (code : ByteArray) (addr : Address) (dis : Bool) :
    Plain s.world a ctx.block code (.ofExcept do
      let s ← s.chargeGas cost
      Except.assert (!ctx.isStatic ∨ v = 0) (.writeInStaticContext .none, s)
      let s := s.extendMemoryForAccesses [(i, n), (o, z)]
      if (s.account ctx.recipient).balance < v then
        let s ← s.push 0
        return .done (.ok ((s.withReturnData []).withGasLeft (s.gasLeft + gas)))
      else
        return prepareCall.step ctx s gas v ctx.recipient a addr true false i n o z code dis) := by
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
      · exact prepare ctx (t.extendMemoryForAccesses [(i, n), (o, z)]) gas v a i n o z code addr dis
    · rfl

private theorem plain_call {ctx : CallContext} (hsg : ctx.block.rules.stateGas = none) {s : Frame.State}
    {g a v i n o z : U256} {rest : List U256}
    (hs : s.machine.stack = g :: a :: v :: i :: n :: o :: z :: rest)
    : Plain s.world a.toAddress ctx.block (effective ctx.block.rules s.world a.toAddress)
        (MessageOp.step ctx s .call) := by
  rcases s with ⟨⟨stk, mem, gl, sg, rdata⟩, w, sub, tr⟩
  change stk = _ at hs
  subst hs
  simp only [MessageOp.step, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress, Machine.pop,
    Frame.State.withMachine, Sym.ok_bind]
  let t : Frame.State := ⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩
  cases ctx.block.rules.access <;> simp only []
  · obtain ⟨d, b, c, u, h, hu⟩ := route ctx.block.rules t a.toAddress
    rw [h]
    change u.world = w at hu
    refine Eq.mp (congrArg (fun w => Plain w _ _ _ _) hu) ?_
    exact pay_tail ctx u _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨d, b, c, u, h, hu⟩ := route ctx.block.rules (t.addAccessedAddress a.toAddress) a.toAddress
    rw [h]
    change u.world = w at hu
    refine Eq.mp (congrArg (fun w => Plain w _ _ _ _) hu) ?_
    exact pay_tail ctx u _ _ _ _ _ _ _ _ _ _ _

/-- Opening a successful value CALL gives either immediate preservation
or the actual code run at the destination and its returned world. A
delegation designator changes the code source, not the storage owner. -/
theorem _root_.Dreggference.Evm.Wp.Ran.payout_result {ctx : CallContext}
    {w w' : World} {to v : Nat} {input : Bytes} {outs : List Nat}
    (h : Ran ctx false w w' to v input outs) (hsg : ctx.block.rules.stateGas = none) :
    Keeps w w' ∨ ∃ (cx : CallContext) (s : Frame.State) (o : Bytes) (t : Frame.State),
      cx.code = effective ctx.block.rules w (Nat.toU256 to).toAddress ∧
      cx.recipient = (Nat.toU256 to).toAddress ∧ cx.block = ctx.block ∧
      Keeps w s.world ∧ Frame.run ⟨0, cx, s⟩ = .ok (.finished o t) ∧ t.world = w' := by
  obtain ⟨s, t, g, rest, rest', rfl, stack, -, hrun, -, rfl, -⟩ := h
  simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append] at stack hrun
  have q := plain_call hsg stack
  unfold runNextOpJaune at hrun
  simp only [NextOp.step] at hrun
  cases ho : MessageOp.step ctx s .call with
  | done res =>
    rw [ho] at q hrun
    cases res with
    | error e => cases hrun
    | ok u => cases hrun; rw [show t.world = s.world from q]; exact .inl (Keeps.refl _)
  | spawn child p =>
    rw [ho] at q hrun
    obtain ⟨code, dest, block, hk, hcp⟩ := q
    simp only [MessageOp.Outcome.toStep] at hrun
    split at hrun
    · cases hrun
    · rename_i u hr
      cases hrun
      rcases resumed_world hsg hr with ⟨o, gas, sg, w, sub, tr, e, hw⟩ | hw
      · rw [hw]
        cases he : enter child with
        | done result =>
          rw [he] at e
          simp only at e
          subst e
          left
          rw [← hcp]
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
          change cx = child.message.context at hcx
          rw [hcp] at hen
          rw [hex] at hraw
          exact .inr ⟨cx, st, o, s', by rw [hcx]; exact code, by rw [hcx]; exact dest,
            by rw [hcx]; exact block, hen, hraw, rfl⟩
      · rw [hw, hcp]; exact .inl (Keeps.refl _)

/-- An empty account runs no instructions before STOP. -/
theorem _root_.Dreggference.Evm.Wp.Ran.plain_keeps {ctx : CallContext}
    {w w' : World} {to v : Nat} {input : Bytes} {outs : List Nat}
    (h : Ran ctx false w w' to v input outs) (hsg : ctx.block.rules.stateGas = none)
    (hc : (w.state.get (Nat.toU256 to).toAddress).code.size = 0) : Keeps w w' := by
  rcases h.payout_result hsg with keeps | ⟨cx, s, o, t, code, _, _, kept, run, rfl⟩
  · exact keeps
  have empty : cx.code.size = 0 := by
    rw [code]
    simp [effective, getDelegatedCodeAddress, isValidDelegation, hc, eoaDelegatedCodeLength]
  rw [TxPlain.run_empty cx s empty] at run
  cases run
  exact kept


/-- The recipient may maintain its own storage and make arbitrary STATICCALLs,
including calls back to the escrow. No instruction may open a non-static
child or self-destruct. This test is on the resolved code, even for EIP-7702. -/
structure WalletCode (code : ByteArray) : Prop where
  calls : ∀ pc x, Jaune.ByteArray.getOp code pc = some (.next (.message x)) → x = .staticcall
  lives : ∀ pc, Jaune.ByteArray.getOp code pc ≠ some (.halt .selfdestruct)

/-- A concrete same-frame prefix ending at an instruction outside the
local-store and static-call fragment. Unreachable code gives no witness. -/
def ReachesExternal (r : Frame.Running) : Prop :=
  ∃ (pc : Nat) (s : Frame.State), Nonempty (Frame.Run.Prefix r ⟨pc, r.context, s⟩) ∧
    (Jaune.ByteArray.getOp r.context.code pc = some (.halt .selfdestruct) ∨
      ∃ x, Jaune.ByteArray.getOp r.context.code pc = some (.next (.message x)) ∧ x ≠ .staticcall)

theorem WalletCode.safe {r : Frame.Running} (ok : WalletCode r.context.code) : ¬ ReachesExternal r := by
  rintro ⟨pc, _, _, halt | ⟨x, message, notStatic⟩⟩
  · exact ok.lives pc halt
  · exact notStatic (ok.calls pc x message)

private theorem tail_safe {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (safe : ¬ ReachesExternal r) (pre : Frame.Run.Prefix r ⟨pc, r.context, s⟩) :
    ¬ ReachesExternal ⟨pc, r.context, s⟩ := by
  rintro ⟨i, state, ⟨path⟩, op⟩
  exact safe ⟨i, state, ⟨Frame.Run.append pre path⟩, op⟩

/-- A concrete receiving wallet can store a receipt in its own slot.
Changing the store to a dynamic call invalidates the code check. -/
#tooth tooth_wallet_rejects_dynamic_call :
    WalletCode ⟨#[0x60, 0x01, 0x5f, 0x55, 0x00]⟩ ∧
    ¬ WalletCode ⟨#[0x60, 0x01, 0x5f, 0xf1, 0x00]⟩ := by
  constructor
  · constructor
    · intro pc x h
      by_cases inside : pc < 5
      · have choices : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 := by omega
        rcases choices with rfl | rfl | rfl | rfl | rfl <;> cases h
      · have outside : ¬ pc < (⟨#[0x60, 0x01, 0x5f, 0x55, 0x00]⟩ : ByteArray).size := inside
        rw [Jaune.ByteArray.getOp, dif_neg outside] at h
        cases h
    · intro pc h
      by_cases inside : pc < 5
      · have choices : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 := by omega
        rcases choices with rfl | rfl | rfl | rfl | rfl <;> cases h
      · have outside : ¬ pc < (⟨#[0x60, 0x01, 0x5f, 0x55, 0x00]⟩ : ByteArray).size := inside
        rw [Jaune.ByteArray.getOp, dif_neg outside] at h
        cases h
  · intro bad
    cases bad.calls 3 .call rfl

#assert_std_axioms tooth_wallet_rejects_dynamic_call

private theorem touch_other (rules : ForkRules) {a b : Address} (apart : a ≠ b) (t : StoreTouch) (s : Frame.State) :
    ((s.applyStoreTouch rules a t).world.state.get b) = (s.world.state.get b) := by
  let pre := s.applyStoreTouch rules a { t with write := none }
  have unchanged : pre.world = s.world := touch_world rules a { t with write := none } rfl s
  have splitTouch : s.applyStoreTouch rules a t =
      match t.write with
      | none => pre
      | some (.storage k v) => pre.setStorageValue a k v
      | some (.transient k v) => pre.setTransientValue a k v := rfl
  rw [splitTouch]
  cases t.write with
  | none => exact congrArg (fun w : World => w.state.get b) unchanged
  | some x =>
    cases x with
    | storage k v =>
      change (pre.world.state.setStorageValue a k v).get b = _
      rw [Jaune.State.setStorageValue_get_ne _ apart, unchanged]
    | transient =>
      change pre.world.state.get b = _
      rw [unchanged]

private theorem plain_other {ctx : CallContext} {b : Address} (apart : ctx.recipient ≠ b)
    {pc : Nat} {s t : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok t) : t.world.state.get b = s.world.state.get b := by
  suffices t.world = s.world ∨ t.world.state.get b = s.world.state.get b by
    rcases this with same | same
    · rw [same]
    · exact same
  unfold PlainOp.stepCore at h
  cases hf : PlainOp.family op with
  | word row | shuffle row | memory row =>
    left
    rw [hf] at h
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h
    rfl
  | log row =>
    rw [hf] at h; simp only [Family.step] at h
    have := Frame.State.liftLog_keeps s (row.step ctx s.machine)
    rw [h] at this; exact .inl this.1
  | read row =>
    rw [hf] at h; simp only [Family.step] at h
    have := Frame.State.liftRead_keeps ctx.block.rules (row.step ctx.block.rules ctx s.readView) s
    simp only [h] at this; exact .inl this.1
  | store k =>
    right
    rw [hf] at h
    cases k <;> simp only [Family.step, Frame.State.liftStore] at h <;>
      split at h <;> cases h <;> exact touch_other _ apart _ _

private theorem wallet_halt {ctx : CallContext} {s : Frame.State} {l : Jaune.HaltOp} (safe : l ≠ .selfdestruct) :
    ∀ o t, HaltOp.step ctx s l = .ok (.finished o t) → t.world = s.world := by
  cases l
  case stop => intro o t h; cases h; rfl
  case «revert» =>
    refine (?_ : Rests s.world _)
    refine rests_value rfl fun _ _ h1 => rests_value h1 fun _ _ h2 => rests_machine h2 fun _ h3 => ?_
    intro o t h; cases h
  case return_ =>
    refine (?_ : Rests s.world _)
    refine rests_value rfl fun _ _ h1 => rests_value h1 fun _ _ h2 => rests_machine h2 fun _ h3 => ?_
    intro o t h; cases h; exact h3
  case selfdestruct => exact absurd rfl safe

private theorem wallet_step {r : Frame.Running} {b : Address} (apart : r.context.recipient ≠ b)
    (safe : ¬ ReachesExternal r) (hsg : r.context.block.rules.stateGas = none) :
    (∀ pc t, step r = .ok (.next pc t) → t.world.state.get b = r.state.world.state.get b) ∧
    (∀ f p pc, step r = .ok (.spawn f p pc) → Quiet r.context r.state.world (.spawn f p)) ∧
    (∀ o t, step r = .ok (.exit (.finished o t)) → t.world.state.get b = r.state.world.state.get b) := by
  unfold step
  cases hg : r.getOp with
  | none => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
  | some op =>
    cases op with
    | next n =>
      simp only [Except.ok.injEq]
      have fam : ∀ (f : Family) (pc : Nat), (∃ row, f = .word row) ∨ (∃ row, f = .shuffle row) →
          (∀ pc' t, Step.ofHalt pc (f.step r) = .next pc' t → t.world.state.get b = r.state.world.state.get b) ∧
          (∀ c p pc', Step.ofHalt pc (f.step r) = .spawn c p pc' → Quiet r.context r.state.world (.spawn c p)) ∧
          (∀ o t, Step.ofHalt pc (f.step r) = .exit (.finished o t) → t.world.state.get b = r.state.world.state.get b) := by
        intro f pc hf
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · have := halt_next h
          rcases hf with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;> rw [machine_ok this]
        · cases hx : f.step r <;> rw [hx] at h <;> cases h
        · cases hx : f.step r <;> rw [hx] at h <;> cases h
      cases n with
      | push xs _ => exact fam _ _ (.inl ⟨_, rfl⟩)
      | dupn imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | swapn imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | exchange imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | plain op =>
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · exact plain_other apart (halt_next h)
        · simp only [NextOp.step] at h; cases hx : PlainOp.step r op <;> rw [hx] at h <;> cases h
        · simp only [NextOp.step] at h; cases hx : PlainOp.step r op <;> rw [hx] at h <;> cases h
      | message x =>
        have hx : x = .staticcall := by
          apply Classical.byContradiction
          exact fun bad => safe ⟨r.pc, r.state, ⟨.stop r⟩, .inr ⟨x, hg, bad⟩⟩
        subst x
        have q := staticcall_quiet hsg r.state
        simp only [NextOp.step]
        cases ho : MessageOp.step r.context r.state .staticcall with
        | done res =>
          rw [ho] at q
          cases res with
          | error e => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
          | ok t =>
            refine ⟨fun pc' t' h => ?_, fun c p pc' h => ?_, fun o t' h => ?_⟩
            · cases h; rw [show t.world = r.state.world from q]
            · cases h
            · cases h
        | spawn f p =>
          rw [ho] at q
          refine ⟨fun pc' t' h => ?_, fun c p' pc' h => ?_, fun o t' h => ?_⟩
          · cases h
          · cases h; exact q
          · cases h
    | jump j =>
      simp only [Except.ok.injEq, JumpOp.step]
      cases hj : JumpOp.stepCore r.pc r.context r.state j with
      | error e => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
      | ok v =>
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · cases h; rw [jump_world hj]
        · cases h
        · cases h
    | halt l =>
      refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
      · cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h
      · cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h
      · have hl : HaltOp.step r.context r.state l = .ok (.finished o t) := by
          cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h; rfl
        have hne : l ≠ .selfdestruct := by
          intro e
          subst l
          exact safe ⟨r.pc, r.state, ⟨.stop r⟩, .inl hg⟩
        rw [wallet_halt hne _ _ hl]

private theorem through {b : Address} {u v z : World} (h : u.state.Protected b)
    (tail : v.state.Protected b → z.state.Protected b ∧ (z.state.get b).storage = (v.state.get b).storage)
    (first : Keeps u v) : z.state.Protected b ∧ (z.state.get b).storage = (u.state.get b).storage :=
  let hx := first b h
  let hy := tail hx.1
  ⟨hy.1, hy.2.trans hx.2⟩

/-- Induction on execution, including nested calls. A wallet's own stores
do not touch the escrow, and its static descendants preserve protected
storage even when the escrow itself is the recipient of a nested call. -/
theorem wallet_run {b : Address} : ∀ {r : Frame.Running} {e : Frame.Run.End} (_ : Frame.Run r e), r.context.recipient ≠ b → ¬ ReachesExternal r →
    r.context.block.rules.stateGas = none → ∀ o t, e = .exit (.ok (.finished o t)) → r.state.world.state.Protected b →
      t.world.state.Protected b ∧ (t.world.state.get b).storage = (r.state.world.state.get b).storage
  | _, _, .stop _, _, _, _, _, _, h, _ => by cases h
  | r, _, .halt (out := out) hs, apart, safe, chain, o, t, h, holds => by
    injection h with h; subst h
    have same := (wallet_step apart safe chain).2.2 o t hs
    unfold Jaune.State.Protected at *
    rw [same]
    exact ⟨holds, rfl⟩
  | r, _, .next hs rest, apart, safe, chain, o, t, h, holds => by
    have ih := wallet_run rest apart (tail_safe safe (.next hs (.stop _))) chain o t h
    have eq := (wallet_step apart safe chain).1 _ _ hs
    simp only [Jaune.State.Protected, eq] at ih
    exact ih holds
  | r, _, .callDone hs he hr rest, apart, safe, chain, o, t, h, holds => by
    obtain ⟨-, -, hk, hcp⟩ := (wallet_step apart safe chain).2.1 _ _ _ hs
    have tail := wallet_run rest apart (tail_safe safe (.callDone hs he hr (.stop _))) chain o t h
    apply through holds tail
    rcases resumed_world chain hr with ⟨o', g, sg, w, sub, tr, e, hw⟩ | hw
    · subst e
      rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, ← hcp]
      exact (entered_keeps hk).2 _ _ _ _ _ _ he
    · rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, hcp]; exact Keeps.refl _
  | r, _, .callRan hs he child hr rest, apart, safe, chain, o, t, h, holds => by
    obtain ⟨hst, hb, hk, hcp⟩ := (wallet_step apart safe chain).2.1 _ _ _ hs
    have tail := wallet_run rest apart (tail_safe safe (.callRan hs he child hr (.stop _))) chain o t h
    apply through holds tail
    obtain ⟨hcx, hen⟩ := (entered_keeps hk).1 _ he
    have ih := static_run child (by rw [hcx]; exact hst) (by rw [hcx, hb]; exact chain)
    rcases resumed_world chain hr with ⟨o', g, sg, w, sub, tr, e, hw⟩ | hw
    · obtain ⟨ex, hraw, hs'⟩ := bind_ok e
      obtain ⟨s', hex, rfl⟩ := settle_world hk hs' _ _ _ _ _ _ rfl
      have := ih o' s' (by rw [hraw, hex])
      rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, ← hcp]
      exact hen.trans this
    · rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, hcp]; exact Keeps.refl _
  | _, _, .callDoneEnd hs he hr, apart, safe, chain, o, t, h, holds => by
    injection h with h; subst h
    rcases P3OrdinaryFetch.resumeCaller_err hr with ⟨f, hf⟩ | ⟨_, _, hf⟩ <;> cases hf
  | _, _, .callRanEnd hs he child hr, apart, safe, chain, o, t, h, holds => by
    injection h with h; subst h
    rcases P3OrdinaryFetch.resumeCaller_err hr with ⟨f, hf⟩ | ⟨_, _, hf⟩ <;> cases hf
termination_by _ _ p => sizeOf p

#assert_std_axioms WalletCode.safe tail_safe
#assert_std_axioms touch_other plain_other wallet_halt wallet_step through wallet_run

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

private theorem effective_write (ctx : CallContext) (w : World) (k x : Nat) (a : Address) :
    effective ctx.block.rules (write ctx w k x) a = effective ctx.block.rules w a := by
  have code : ∀ b, ((write ctx w k x).state.get b).code = (w.state.get b).code := by
    intro b
    by_cases eq : ctx.recipient = b
    · subst b
      simp only [write, Jaune.State.setStorageValue_get_self]
    · simp only [write, Jaune.State.setStorageValue_get_ne _ eq]
  simp only [effective, code]

/-- A distinct wallet can write its own storage and call back into any
contract with STATICCALL. The successful payout keeps the escrow's storage. -/
theorem wallet_slots {pg : WhirOrderGate.Params} {ctx : CallContext} {w u v : World}
    {a to : Nat} (d : Deployed pg ctx w a) (held : w.state.Protected ctx.recipient)
    (apart : (Nat.toU256 to).toAddress ≠ ctx.recipient)
    (safe : WalletCode (effective ctx.block.rules w (Nat.toU256 to).toAddress))
    (read : Ran ctx true w u a 0 (callInput OrderEscrow.Sel.known [OrderEscrow.leaf ctx] []) [1])
    (paid : Ran ctx false (write ctx u (OrderEscrow.orderId ctx) 2) v to (OrderEscrow.amount ctx) [] []) :
    ∀ k, slot ctx v k = slot ctx (write ctx u (OrderEscrow.orderId ctx) 2) k := by
  have gate := known_world (U256.toNat_lt _) d read
  subst u
  have still : (write ctx w (OrderEscrow.orderId ctx) 2).state.Protected ctx.recipient := by
    simpa only [write, Jaune.State.Protected, Jaune.State.setStorageValue_get_self] using held
  intro k
  unfold slot
  rcases paid.payout_result d.stateGas with kept | ⟨cx, s, o, t, code, dest, block, kept, run, finish⟩
  · rw [(kept _ still).2]
  rw [effective_write] at code
  obtain ⟨path⟩ := (Frame.run_iff _ _).mpr run
  have here : cx.recipient ≠ ctx.recipient := by rw [dest]; exact apart
  have good : WalletCode cx.code := by rw [code]; exact safe
  have chain : cx.block.rules.stateGas = none := by rw [block]; exact d.stateGas
  have result := wallet_run path here (WalletCode.safe good) chain _ _ rfl (kept _ still).1
  rw [← finish, result.2, (kept _ still).2]

/-- If the escrow observes a changed slot after an actual payout to
another address, the code selected for that payment finished and reached
an instruction capable of an external effect. The witness identifies
the initial and final state of this very frame. -/
theorem changed_slot {ctx : CallContext} {w v : World} {to k : Nat}
    (chain : ctx.block.rules.stateGas = none) (held : w.state.Protected ctx.recipient)
    (paid : Ran ctx false (write ctx w (OrderEscrow.orderId ctx) 2) v to (OrderEscrow.amount ctx) [] [])
    (changed : slot ctx v k ≠ slot ctx (write ctx w (OrderEscrow.orderId ctx) 2) k) :
    ∃ (cx : CallContext) (s : Frame.State) (o : Bytes) (t : Frame.State),
      cx.code = effective ctx.block.rules w (Nat.toU256 to).toAddress ∧
      cx.recipient = (Nat.toU256 to).toAddress ∧ cx.block = ctx.block ∧
      Keeps (write ctx w (OrderEscrow.orderId ctx) 2) s.world ∧
      Frame.run ⟨0, cx, s⟩ = .ok (.finished o t) ∧ t.world = v ∧
      slot ctx t.world k ≠ slot ctx s.world k ∧
      (cx.recipient = ctx.recipient ∨ ReachesExternal ⟨0, cx, s⟩) := by
  have still : (write ctx w (OrderEscrow.orderId ctx) 2).state.Protected ctx.recipient := by
    simpa only [write, Jaune.State.Protected, Jaune.State.setStorageValue_get_self] using held
  rcases paid.payout_result chain with kept | ⟨cx, s, o, t, code, dest, block, kept, run, finish⟩
  · exact absurd (by unfold slot; rw [(kept _ still).2]) changed
  rw [effective_write] at code
  have diff : slot ctx t.world k ≠ slot ctx s.world k := by
    rw [finish]
    unfold slot
    rw [(kept _ still).2]
    exact changed
  refine ⟨cx, s, o, t, code, dest, block, kept, run, finish, diff, ?_⟩
  by_cases same : cx.recipient = ctx.recipient
  · exact .inl same
  right
  apply Classical.byContradiction
  intro safe
  obtain ⟨path⟩ := (Frame.run_iff _ _).mpr run
  have result := wallet_run path same safe (by change cx.block.rules.stateGas = none; rw [block]; exact chain)
    _ _ rfl (kept _ still).1
  apply diff
  unfold slot
  rw [result.2]

#assert_std_axioms changed_slot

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

#assert_std_axioms wallet_slots effective_write
#assert_std_axioms route effective Wp.Ran.payout_result
#assert_std_axioms Plain machine_error push_zero prepare pay_tail plain_call slots_after_write
#assert_std_axioms Wp.Ran.plain_keeps known_world payout_slots tooth_plain_payout_refuses_reopening

end Dreggference.Evm.EscrowPayment
