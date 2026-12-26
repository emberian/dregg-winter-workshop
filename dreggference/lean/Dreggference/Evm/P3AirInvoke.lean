-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirFinish
import Dreggference.Evm.CompileSoundLocated
import Dsig.Tooth
import Dreggference.Evm.P3OrdinaryFetch

/-!
# The AIR verifiers' calls to their evaluators

`P3AirCommon.invoke addr out err size` is `STATICCALL(gas, addr, raw, size, out, 64)`, the status
stored at `tmp`, then `must` on the status and on a 64-byte reply. This module states what a
receiver may rely on when it continues: the child ran the code of the account at `addr` on the
`size` bytes at `raw`, from an empty stack, in the caller's world, and finished normally with an
output whose first 64 bytes are at `out`.

* `step_cases`: Jaune's `MessageOp.step` of `STATICCALL` without state gas, when the target's code
  is not a delegation designator (`accessDelegation_plain`): a halt, status 0 in place (depth), or
  a spawn of the target's code on the input bytes with value 0;
* `run_cases`: the instruction as `runNextOpJaune` completes it (`enter_call`, `resume_none`,
  `resumed_call`): status 0, or a child `Frame.run` that finished, its output at the window, the
  child's world (`Returned`);
* `line_call`: the same in the DSL evaluator over `Line`;
* `invoke_spec`: `invoke` reverts, halts, or continues with `Invoked`.

Hypotheses and who discharges them: the account at `addr` holds `code` (the deployment), `code` is
not a delegation designator (a fact of the compiled code), `addr` is not a precompile and the fork
has no state gas (the deployment's chain).
-/

namespace Dreggference.Evm.P3AirInvoke
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
set_option autoImplicit false

/-! ## The instruction -/

theorem accessDelegation_plain (rules : ForkRules) (s : Frame.State) (a : Address)
    (h : getDelegatedCodeAddress (s.code a) = none) :
    ForkRules.accessDelegation rules s a = ⟨false, a, s.code a, 0, s⟩ := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · simp only [h]
  · rfl

variable {ctx : CallContext}

theorem charge_ok {s t : Frame.State} {c : Nat} (h : s.chargeGas c = .ok t) :
    t.machine.stack = s.machine.stack ∧ t.machine.memory = s.machine.memory ∧ t.world = s.world := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · rename_i m hc
    cases h
    split at hc
    · cases hc
    · cases hc
      exact ⟨rfl, rfl, rfl⟩

/-- What `STATICCALL` does after its operands, its access and its delegation lookup. -/
def Cases (rest : List U256) (M : Nat → UInt8) (w : World) (target : Address) (ii is oi os : Nat) (code : ByteArray)
    (o : MessageOp.Outcome) : Prop :=
  (∃ e, o = .done (.error e)) ∨ (∃ t, o = .done (.ok t) ∧ t.machine.stack = 0 :: rest) ∨
    ∃ child gas, o = .spawn child ⟨.call oi os, false⟩ ∧
      child.message = callMessage ctx gas 0 ctx.recipient target target true true
        (rd M ii is) code false ∧
      child.checkpoint.machine.stack = rest ∧ mb child.checkpoint.machine.memory = M ∧
      child.checkpoint.world = w

theorem push0 {rest : List U256} (s2 : Frame.State) (h : s2.machine.stack = rest) :
    (∃ e, (MessageOp.Outcome.ofExcept do
        let s ← s2.push 0
        return .done (.ok s)) = .done (.error e)) ∨
      ∃ t, (MessageOp.Outcome.ofExcept do
        let s ← s2.push 0
        return .done (.ok s)) = .done (.ok t) ∧ t.machine.stack = 0 :: rest := by
  simp only [Frame.State.push, Frame.State.liftMachine, Machine.push, bind, Except.bind]
  by_cases hl : s2.machine.stack.length < 1024
  · simp only [hl, ite_true, pure, Except.pure, MessageOp.Outcome.ofExcept]
    exact .inr ⟨_, rfl, by rw [← h]; rfl⟩
  · simp only [hl, ite_false, MessageOp.Outcome.ofExcept]
    exact .inl ⟨_, rfl⟩

theorem tail {rest : List U256} (s1 : Frame.State) (hst : s1.machine.stack = rest) (c gas : Nat)
    (target : Address) (code : ByteArray) (P : List (Nat × Nat)) (ii is oi os : Nat) :
    Cases (ctx := ctx) rest (mb s1.machine.memory) s1.world target ii is oi os code (MessageOp.Outcome.ofExcept
      (Frame.State.chargeGas c s1 >>= fun v => pure (prepareCall.step ctx
            { machine := v.machine.extendMemoryForAccesses P, world := v.world, substate := v.substate,
              trail := v.trail } gas 0 ctx.recipient target target true true ii is oi os code false))) := by
  cases hc : Frame.State.chargeGas c s1 with
  | error e => exact .inl ⟨e, by simp only [bind, Except.bind, MessageOp.Outcome.ofExcept]⟩
  | ok v =>
    obtain ⟨hvs, hvm, hvw⟩ := charge_ok hc
    simp only [bind, Except.bind, pure, Except.pure, MessageOp.Outcome.ofExcept]
    unfold prepareCall.step
    split
    · refine Or.elim (push0 (rest := rest) _ ?_) Or.inl (fun h => Or.inr (Or.inl h))
      show v.machine.stack = rest
      rw [hvs, hst]
    · right; right
      refine ⟨_, gas, rfl, ?_, ?_, ?_, ?_⟩
      · show callMessage _ _ _ _ _ _ _ _ ((v.machine.memory.extends P).read ii is).1 _ _ = _
        rw [ViewCall.read_rd, hvm]; rfl
      · show v.machine.stack = rest
        rw [hvs, hst]
      · show mb (v.machine.memory.extends P) = _
        rw [hvm]; rfl
      · exact hvw

/-- **`STATICCALL` without state gas**, on a stack holding its six operands, when the target's
code is not a delegation designator: it halts, or finishes in place with status 0 on the rest of
the stack (the call depth is exhausted), or spawns a call of the target's own code on the input
bytes, with value 0, returning into the output window, from a checkpoint with the caller's world,
memory bytes and the rest of the stack. -/
theorem step_cases (hsg : ctx.block.rules.stateGas = none) {s : Frame.State}
    {gw aw iw nw ow zw : U256} {rest : List U256}
    (hs : s.machine.stack = gw :: aw :: iw :: nw :: ow :: zw :: rest)
    (hdel : getDelegatedCodeAddress (s.code aw.toAddress) = none) :
    Cases (ctx := ctx) rest (mb s.machine.memory) s.world aw.toAddress iw.toNat nw.toNat ow.toNat zw.toNat (s.code aw.toAddress)
      (MessageOp.step ctx s .staticcall) := by
  rcases s with ⟨⟨stk, mem, gl, sg, rdata⟩, w, sub, tr⟩
  change stk = _ at hs
  subst hs
  simp only [MessageOp.step, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress, Machine.pop,
    Frame.State.withMachine, Sym.ok_bind]
  have hd0 : getDelegatedCodeAddress ((⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩ : Frame.State).code
    aw.toAddress) = none := hdel
  rcases hacc : ctx.block.rules.access with g | g <;> simp only []
  · rw [accessDelegation_plain _ _ _ hd0]
    exact tail (rest := rest) ⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩ rfl _ _ _ _ _ _ _ _ _
  · rw [accessDelegation_plain _ (Frame.State.addAccessedAddress ⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩
      aw.toAddress) aw.toAddress hd0]
    exact tail (rest := rest) (Frame.State.addAccessedAddress ⟨⟨rest, mem, gl, sg, rdata⟩, w, sub, tr⟩
      aw.toAddress) rfl _ _ _ _ _ _ _ _ _

/-! ## The call, its child and the caller's resumption -/

theorem resume_none {rules : ForkRules} (hsg : rules.stateGas = none) {p : Pending} {cp t : Frame.State}
    {r : Frame.Result} (h : resume rules p cp r = .ok (.ok t)) : t = resumedState rules p cp r := by
  by_cases room : cp.machine.stack.length < 1024
  · have e := RunInvariants.resume_ok_of_room room h
    cases e; rfl
  · unfold resume at h
    simp [hsg, absorbMeters_stack, room, pure, Except.pure] at h

/-- The caller resumed from a call: the status on its saved stack, the output's first `os` bytes
written at `oi` into its saved memory, the output as return data, and the child's world after
a success. -/
theorem resumed_call {rules : ForkRules} (hsg : rules.stateGas = none) (oi os : Nat) (nac : Bool)
    (cp : Frame.State) (r : Frame.Result) :
    let t := resumedState rules ⟨.call oi os, nac⟩ cp r
    t.machine.stack = ReturnTarget.status (.call oi os) r :: cp.machine.stack ∧
      t.machine.memory = cp.machine.memory.write oi (r.output.take os) ∧ t.machine.returnData = r.output ∧
      ∀ o g sg w sub tr, r = .success o g sg w sub tr → t.world = w := by
  refine ⟨?_, ?_, ?_, fun o g sg w sub tr e => by subst e; rfl⟩ <;>
    simp only [resumedState, returnedMachine, finishTarget, absorbMeters, hsg]

/-- A call child whose value is zero, whose code address is not a precompile and whose
precompiles are not disabled runs its own code from its start state. -/
theorem enter_call {child : Frame} {gas : Nat} {target : Address} {cd : Bytes} {code : ByteArray}
    (hm : child.message = callMessage ctx gas 0 ctx.recipient target target true true cd code false)
    (hpre : ¬ ctx.block.rules.isPrecompile target) :
    enter child = .run (Frame.entered child child.startState child.checkpoint.world) := by
  unfold enter enterWith
  simp only [hm, Message.transfer, callMessage, ne_eq, not_true_eq_false, and_false,
    Frame.enteredWorld, Bool.not_false, Bool.true_and, decide_eq_false hpre, Bool.false_eq_true,
    ↓reduceIte]

/-- What the caller holds after a call that returned normally: the child ran in the block `blk`, for the account
`target`, from an empty stack and memory. -/
structure Returned (rest : List U256) (M : Nat → UInt8) (w : World) (target : Address) (ii is oi os : Nat)
    (code : ByteArray) (blk : BlockContext) (t : Frame.State) : Prop where
  run : ∃ (ctxC : CallContext) (sC : Frame.State) (o : Bytes) (x : Frame.State),
    ctxC.calldata = rd M ii is ∧ ctxC.code = code ∧ sC.machine.stack = [] ∧ sC.world = w ∧
    Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x) ∧
    t.machine.stack = 1 :: rest ∧ mb t.machine.memory = upd M oi (o.take os) ∧ t.world = x.world ∧
    t.machine.returnData = o ∧ ctxC.recipient = target ∧ ctxC.block = blk ∧ ∀ k, mb sC.machine.memory k = 0

/-- The actual spawn and entry of a static call, before hiding the caller's state. -/
def Spawned (ctx : CallContext) (s : Frame.State) (ctxC : CallContext) (sC : Frame.State) : Prop :=
  ∃ child pending, MessageOp.step ctx s .staticcall = .spawn child pending ∧
    enter child = .run ⟨0, ctxC, sC⟩

/-- The spawned non-precompile call enters the child at its checkpoint world.
The caller's step fixes the child whose entry state we derive. -/
theorem spawned_of_staticcall {s : Frame.State} {child : Frame} {pending : Pending}
    {gas : Nat} {target : Address} {cd : Bytes} {code : ByteArray}
    (he : MessageOp.step ctx s .staticcall = .spawn child pending)
    (hm : child.message = callMessage ctx gas 0 ctx.recipient target target true true cd code false)
    (hpre : ¬ ctx.block.rules.isPrecompile target) :
    Spawned ctx s child.message.context
      (child.entered child.startState child.checkpoint.world).state :=
  ⟨child, pending, he, enter_call hm hpre⟩

/-- **`STATICCALL` run by the DSL evaluator**, without state gas, on its six operands, when the
target's code is not a delegation designator and the target is not a precompile: if the
instruction completes, either the status word is 0, or the child, a frame of the target's code on
the input bytes from an empty stack in the caller's world, finished with output `o`; the status is
1, the caller's memory has `o`'s first `os` bytes at the output window, its world is the child's
final world and its return data is `o`. -/
theorem run_cases_from (hsg : ctx.block.rules.stateGas = none) {s t : Frame.State}
    {gw aw iw nw ow zw : U256} {rest : List U256}
    (hs : s.machine.stack = gw :: aw :: iw :: nw :: ow :: zw :: rest)
    (hdel : getDelegatedCodeAddress (s.code aw.toAddress) = none)
    (hpre : ¬ ctx.block.rules.isPrecompile aw.toAddress)
    (h : runNextOpJaune ctx s (.message .staticcall) = .cont t) :
    t.machine.stack = 0 :: rest ∨
      ∃ (ctxC : CallContext) (sC : Frame.State) (o : Bytes) (x : Frame.State),
        Spawned ctx s ctxC sC ∧ ctxC.calldata = rd (mb s.machine.memory) iw.toNat nw.toNat ∧
        ctxC.code = s.code aw.toAddress ∧ sC.machine.stack = [] ∧ sC.world = s.world ∧
        Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x) ∧ t.machine.stack = 1 :: rest ∧
        mb t.machine.memory = upd (mb s.machine.memory) ow.toNat (o.take zw.toNat) ∧
        t.world = x.world ∧ t.machine.returnData = o ∧ ctxC.recipient = aw.toAddress ∧
        ctxC.block = ctx.block ∧ ∀ k, mb sC.machine.memory k = 0 := by
  unfold runNextOpJaune at h
  rcases step_cases (ctx := ctx) hsg hs hdel with ⟨e, he⟩ | ⟨t', he, hst⟩ |
    ⟨child, gas, he, hm, hcs, hcm, hcw⟩
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, Step.ofHalt] at h
    obtain ⟨_, _⟩ := e
    cases h
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, Step.ofHalt] at h
    cases h
    exact .inl hst
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, enter_call hm hpre] at h
    split at h
    · cases h
    · rename_i t' hr
      cases h
      obtain ⟨r, hres, hresume⟩ := P3OrdinaryFetch.resumeCaller_ok hr
      have ht := resume_none hsg hresume
      subst ht
      obtain ⟨e1, e2, e3, e4⟩ := resumed_call hsg ow.toNat zw.toNat false child.checkpoint r
      have hk : child.message.kind = .call := by rw [hm]; rfl
      cases hrun : Frame.run (child.entered child.startState child.checkpoint.world) with
      | error f => rw [hrun] at hres; cases hres
      | ok ex =>
        rw [hrun] at hres
        cases ex with
        | reverted o x =>
          simp only [bind, Except.bind, settle] at hres
          cases hres
          exact .inl (by rw [e1, hcs]; rfl)
        | halted reason x =>
          simp only [bind, Except.bind, settle] at hres
          cases hres
          exact .inl (by rw [e1, hcs]; rfl)
        | finished o x =>
          simp only [bind, Except.bind, settle, hk] at hres
          cases hres
          refine .inr ⟨_, _, o, x, ?_, ?_, ?_, rfl, ?_, hrun, ?_, ?_, ?_, ?_⟩
          · exact spawned_of_staticcall he hm hpre
          · rw [hm]; rfl
          · rw [hm]; rfl
          · show child.checkpoint.world = _
            exact hcw
          · rw [e1, hcs]; rfl
          · rw [e2, ViewCall.mb_write', hcm]; rfl
          · exact e4 _ _ _ _ _ _ rfl
          · refine ⟨by rw [e3]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, fun k => ?_⟩
            show mb Memory.empty k = 0
            simp [mb, Memory.empty]

theorem run_cases (hsg : ctx.block.rules.stateGas = none) {s t : Frame.State}
    {gw aw iw nw ow zw : U256} {rest : List U256}
    (hs : s.machine.stack = gw :: aw :: iw :: nw :: ow :: zw :: rest)
    (hdel : getDelegatedCodeAddress (s.code aw.toAddress) = none)
    (hpre : ¬ ctx.block.rules.isPrecompile aw.toAddress)
    (h : runNextOpJaune ctx s (.message .staticcall) = .cont t) :
    t.machine.stack = 0 :: rest ∨
      Returned rest (mb s.machine.memory) s.world aw.toAddress iw.toNat nw.toNat ow.toNat zw.toNat
        (s.code aw.toAddress) ctx.block t := by
  rcases run_cases_from hsg hs hdel hpre h with h0 | ⟨c, u, o, x, _, hrun⟩
  · exact .inl h0
  · exact .inr ⟨⟨c, u, o, x, hrun⟩⟩

/-! ## The instruction in the DSL evaluator, and `invoke` -/

section Dsl
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3WideRead (hp hq)
variable {fns : Array EvmFn} {rank hidden : Nat} {R : Except Fault Frame.Exit → Prop}

/-- What a caller holds after a call that returned normally, in the DSL's view: the child, a frame
of `code` on the bytes `[i, i + n)` of `F` from an empty stack in the world `w`, finished with
output `o` in a state `x`; the caller's world is `x`'s, its memory `F` with `o`'s first `z` bytes
at `out`, its stack `st`. -/
def Called (w : World) (F : Nat → UInt8) (code : ByteArray) (i n out z : Nat) (st : List Nat)
    (t : Frame.State) : Prop :=
  ∃ (ctxC : CallContext) (sC : Frame.State) (o : Bytes) (x : Frame.State),
    ctxC.calldata = rd F i n ∧ ctxC.code = code ∧ sC.machine.stack = [] ∧ sC.world = w ∧
    Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x) ∧ Line x.world (upd F out (o.take z)) st t

/-- **`STATICCALL` in the DSL evaluator**, without state gas, when the account at `a` holds `code`,
`code` is not a delegation designator and `a` is not a precompile: it halts exceptionally, or
pushes 0 (memory and world unknown), or pushes 1 after a child running `code` on the input bytes
finished normally (`Called`). -/
theorem line_call_from {P : Frame.State → Prop} {Q : CallContext → Frame.State → Prop}
    (link : ∀ s c u, P s → Spawned ctx (padHiddenStack hidden s) c u → Q c u)
    (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hsg : ctx.block.rules.stateGas = none)
    {w : World} {F : Nat → UInt8} {code : ByteArray} (g a i n o z : Nat)
    (hcode : (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = code)
    (hdel : getDelegatedCodeAddress code = none)
    (hpre : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress) :
    EvmHoare fns ctx rank hidden (fun s => Line w F [g, a, i, n, o, z] s ∧ P s)
      (fun t => (∃ w' F', Line w' F' [0] t) ∨ ∃ c u y x,
        Q c u ∧ c.recipient = (Nat.toU256 a).toAddress ∧ c.calldata = rd F i n ∧ c.code = code ∧ u.machine.stack = [] ∧ u.world = w ∧
        Frame.run ⟨0, c, u⟩ = .ok (.finished y x) ∧ Line x.world (upd F o (y.take z)) [1] t) R (.prim (.coreOp 0xfa)) := by
  rintro s ⟨hs, hp⟩
  have hdec : primOpToNextOp (.coreOp 0xfa) = some (.message .staticcall) := by decide
  obtain ⟨x1, x2, x3, r1, hl1, -, h2, h3, hr1⟩ := map_cons3 hs.2.2
  obtain ⟨x4, x5, x6, r2, hl2, h4, h5, h6, hr2⟩ := map_cons3 hr1
  have hr2' : r2 = [] := List.map_eq_nil_iff.mp hr2
  subst hr2' hl2
  simp only [evalStmt, evalPrimOp, hdec]
  have hpre' : (padHiddenStack hidden s).stack =
      x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: List.replicate hidden 0 := by
    show (padHiddenStack hidden s).machine.stack = _
    rw [pad_stack, hl1]; rfl
  have hx2 : x2 = Nat.toU256 a := by rw [← h2, toU256_toNat]
  have hc' : (padHiddenStack hidden s).code x2.toAddress = code := by
    rw [hx2, ← hcode, ← hs.1]; rfl
  cases h : runNextOpJaune ctx (padHiddenStack hidden s) (.message .staticcall) with
  | halt out => exact P3OrdinaryFetch.halt_of_message hR hE h
  | cont t =>
    simp only
    rcases run_cases_from hsg hpre' (by rw [hc']; exact hdel) (by rw [hx2]; exact hpre) h with h0 | hc
    · refine .inl ⟨t.world, mb t.machine.memory, ?_⟩
      exact ⟨rfl, rfl, by rw [strip_stack hidden t [0] h0]; rfl⟩
    · obtain ⟨ctxC, sC, out, x, hspawn, hcd, hcc, hsC, hwC, hrun, hst, hmem, hwt, _, htgt, _⟩ := hc
      refine .inr ⟨ctxC, sC, out, x, link s ctxC sC hp hspawn, by rw [htgt, hx2], ?_, ?_, hsC, ?_, hrun, hwt, ?_, ?_⟩
      · rw [hcd, h3, h4]; exact congrArg (fun G => rd G _ _) hs.2.1
      · rw [hcc, hc']
      · rw [hwC]; exact hs.1
      · show mb t.machine.memory = _
        rw [hmem, h5, h6]; exact congrArg (fun G => upd G _ _) hs.2.1
      · show (stripHiddenStack hidden t).machine.stack.map U256.toNat = [1]
        rw [strip_stack hidden t [1] hst]; rfl

theorem line_call (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hsg : ctx.block.rules.stateGas = none)
    {w : World} {F : Nat → UInt8} {code : ByteArray} (g a i n o z : Nat)
    (hcode : (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = code)
    (hdel : getDelegatedCodeAddress code = none)
    (hpre : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress) :
    EvmHoare fns ctx rank hidden (Line w F [g, a, i, n, o, z])
      (fun t => (∃ w' F', Line w' F' [0] t) ∨ Called w F code i n o z [1] t) R (.prim (.coreOp 0xfa)) := by
  refine hoare_weaken (fun _ hs => ⟨hs, trivial⟩) ?_ (fun _ h => h)
    (line_call_from (P := fun _ => True) (Q := fun _ _ => True)
      (fun _ _ _ _ _ => trivial) hR hE hsg g a i n o z hcode hdel hpre)
  rintro t (h0 | ⟨c, u, y, x, _, _, hrun⟩)
  · exact .inl h0
  · exact .inr ⟨c, u, y, x, hrun⟩

theorem small (k : Nat) (h : k < 2 ^ 64) : k % 2 ^ 256 = k := Nat.mod_eq_of_lt (by omega)

theorem push_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) (k : Nat) (h : k < 2 ^ 256) :
    prun cd (P3AirCommon.c k) (G, st) = some (G, k :: st) := by
  simp only [P3AirCommon.c, prun_pushNat, Nat.mod_eq_of_lt h]

theorem store_run (cd : Bytes) (G : Nat → UInt8) (a v : Nat) (st : List Nat) :
    prun cd (.prim (.coreOp 0x52)) (G, a :: v :: st) = some (upd G a (word v), st) := rfl

theorem load_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 64) :
    prun cd (P3AirCommon.g a) (G, []) = some (G, [val G a]) := by
  simp only [P3AirCommon.g, P3AirCommon.c, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
    P3OrdinaryProg.pstep_mload, small a ha]

/-- A statement from a state no run reaches. -/
theorem hoare_false (stmt : EvmStmt) {Q : Frame.State → Prop} :
    EvmHoare fns ctx rank hidden (fun _ => False) Q R stmt := fun _ h => h.elim

/-- A point of the deployed main program, reached from its entry state. -/
def AtStep (fns : Array EvmFn) (ctx : CallContext) (frame : Frame.State) (stmt : EvmStmt)
    (s : Frame.State) : Prop :=
  ∃ pc, RunPrefix ⟨0, ctx, frame⟩ ⟨pc, ctx, s⟩ ∧ Located fns ctx pc stmt s

/-- The caller reaches the STATICCALL instruction which spawns exactly this child. -/
def Child (ctx : CallContext) (frame : Frame.State) (ctxC : CallContext) (sC : Frame.State) : Prop :=
  ∃ pc s child pending next,
    RunPrefix ⟨0, ctx, frame⟩ ⟨pc, ctx, s⟩ ∧
    Jaune.ByteArray.getOp ctx.code pc = some (.next (.message .staticcall)) ∧
    Jaune.step ⟨pc, ctx, s⟩ = .ok (.spawn child pending next) ∧ enter child = .run ⟨0, ctxC, sC⟩

/-- Even an independently successful evaluator with matching calldata cannot be
cited for a parent whose first instruction exited. -/
#tooth stopped_parent_has_no_child :
    ∀ {ctx : CallContext} {s : Frame.State} {e : Frame.Exit},
      Jaune.step ⟨0, ctx, s⟩ = .ok (.exit e) → ∀ c u, ¬ Child ctx s c u := by
  rintro ctx s e hs c u ⟨pc, t, child, pending, next, hprefix, _, hspawn, _⟩
  rw [hprefix.eq_of_exit hs, hs] at hspawn
  cases hspawn

variable {frame : Frame.State}

theorem AtStep.child {s c u}
    (h : AtStep fns ctx frame (.prim (.coreOp 0xfa)) s)
    (hspawn : Spawned ctx (padHiddenStack 0 s) c u) : Child ctx frame c u := by
  obtain ⟨pc, hp, ha⟩ := h
  obtain ⟨child, pending, hs, he⟩ := hspawn
  simp only [padHiddenStack, List.replicate_zero, List.append_nil, setStateStack_self] at hs
  refine ⟨pc, s, child, pending, pc + 1, hp, ha.staticcall, ?_, he⟩
  unfold Jaune.step Jaune.Frame.Running.getOp
  simp only [ha.staticcall, NextOp.step, hs, MessageOp.Outcome.toStep]
  rfl

/-- Carry the compiled position through a continuing statement. -/
theorem hoare_next {a b : EvmStmt} {P M Q : Frame.State → Prop}
    (ha : EvmHoare fns ctx fns.size 0 P M R a)
    (hb : EvmHoare fns ctx fns.size 0 (fun t => M t ∧ AtStep fns ctx frame b t) Q R b) :
    EvmHoare fns ctx fns.size 0 (fun s => P s ∧ AtStep fns ctx frame (.seq a b) s) Q R (.seq a b) := by
  rintro s ⟨hs, pc, hp, hl⟩
  have h := ha s hs
  rw [evalStmt]
  cases he : evalStmt fns ctx fns.size a 0 s with
  | halt _ => rw [he] at h; exact h
  | cont t =>
    rw [he] at h
    exact hb t ⟨h, _, hp.trans (hl.left.advance he), hl.right he⟩

/-- What `invoke` leaves: a child running `code` on the `size` bytes at `raw` from an empty stack
in the caller's world finished with output `o`; the world is the child's final world, the memory
`F` with `o`'s first 64 bytes at `out` and the status word 1 at `tmp`. -/
def Invoked (ctx : CallContext) (frame : Frame.State) (w : World) (F : Nat → UInt8) (code : ByteArray)
    (addr size out : Nat) (t : Frame.State) : Prop :=
  ∃ (ctxC : CallContext) (sC : Frame.State) (o : Bytes) (x : Frame.State),
    Child ctx frame ctxC sC ∧ ctxC.recipient = (Nat.toU256 addr).toAddress ∧
    ctxC.calldata = rd F 0x1300 size ∧ ctxC.code = code ∧ sC.machine.stack = [] ∧ sC.world = w ∧
    Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x) ∧
    Line x.world (upd (upd F out (o.take 64)) 0x5e0 (word 1)) [] t

/-- **`invoke addr out err size`**: without state gas, when the account at `addr` holds `code`,
which is not a delegation designator, and `addr` is not a precompile, it halts exceptionally or
reverts, or continues after a child running `code` on the `size` bytes at `raw` finished normally
(`Invoked`). The status check reverts on a failed child; the reply-size check is passed or
reverts. -/
theorem invoke_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hsg : ctx.block.rules.stateGas = none) {w : World} {F : Nat → UInt8} {code : ByteArray}
    (addr out err size : Nat) (ha : addr < 2 ^ 256) (ho : out < 2 ^ 64) (he : err + 1 < 2 ^ 64)
    (hn : size < 2 ^ 64)
    (hcode : (Jaune.State.get w.state (Nat.toU256 addr).toAddress).code = code)
    (hdel : getDelegatedCodeAddress code = none)
    (hpre : ¬ ctx.block.rules.isPrecompile (Nat.toU256 addr).toAddress) :
    EvmHoare fns ctx fns.size 0
      (fun s => Line w F [] s ∧ AtStep fns ctx frame (P3AirCommon.invoke addr out err size) s)
      (Invoked ctx frame w F code addr size out) R
      (P3AirCommon.invoke addr out err size) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (P3AirCommon.c 64) (.seq (P3AirCommon.c out) (.seq (P3AirCommon.c size)
    (.seq (P3AirCommon.c P3AirCommon.raw) (.seq (P3AirCommon.c addr) (.seq EvmDsl.eGas
    (.seq (.prim (.coreOp 0xfa)) (.seq (P3AirCommon.c P3AirCommon.tmp) (.seq (.prim (.coreOp 0x52))
    (.seq (P3AirCommon.must (P3AirCommon.g P3AirCommon.tmp) err)
      (P3AirCommon.must (EvmDsl.eEq EvmDsl.eReturndataSize (P3AirCommon.c 64)) (err + 1))))))))))))
  refine hoare_next (prun_sound hR _ (push_run _ _ _ 64 (by decide))) ?_
  refine hoare_next (prun_sound hR _ (push_run _ _ _ out (by omega))) ?_
  refine hoare_next (prun_sound hR _ (push_run _ _ _ size (by omega))) ?_
  refine hoare_next (prun_sound hR _ (push_run _ _ _ 0x1300 (by decide))) ?_
  refine hoare_next (prun_sound hR _ (push_run _ _ _ addr ha)) ?_
  refine hoare_next (P3OrdinaryFetch.line_gas hR _) ?_
  rintro u ⟨⟨g, hg⟩, pc, hpath, hl⟩
  refine hoare_seq (line_call_from (P := AtStep fns ctx frame (.prim (.coreOp 0xfa)))
    (Q := Child ctx frame) (fun _ _ _ h => h.child) hR hE hsg g addr 0x1300 size out 64 hcode hdel hpre)
    ?_ u ⟨hg, pc, hpath, hl.left⟩
  intro s hs
  rcases hs with ⟨w', F', hs⟩ | ⟨ctxC, sC, o, x, horigin, htgt, hcd, hcc, hsC, hwC, hrun, hs⟩
  · -- status 0: the status check reverts
    refine (hp hR (push_run _ _ _ 0x5e0 (by decide)) (hp hR (store_run _ F' 0x5e0 0 []) (hoare_seq (P3AirFinish.must_spec (Q := fun _ => True)
        (P := fun v => v = 0) hR hRev err (by omega) (hq hR (load_run _ _ 0x5e0 (by decide))
          fun t ht => ⟨_, _, trivial, P3OrdinaryRun.val_word _ _ (by decide), ht⟩))
        (hoare_weaken (P := fun _ => False) (fun _ ⟨_, _, _, v, hv, hv0⟩ => hv0 hv) (fun _ h => h)
          (fun _ h => h) (hoare_false _))))) s hs
  · have hm2 : EvmHoare fns ctx fns.size 0 (Line x.world (upd (upd F out (o.take 64)) 0x5e0 (word 1)) [])
        (Invoked ctx frame w F code addr size out) R (.seq (P3AirCommon.must (P3AirCommon.g P3AirCommon.tmp) err)
          (P3AirCommon.must (EvmDsl.eEq EvmDsl.eReturndataSize (P3AirCommon.c 64)) (err + 1))) := by
      refine hoare_seq (P3AirFinish.must_spec (Q := fun G => G = upd (upd F out (o.take 64)) 0x5e0 (word 1))
        (P := fun _ => True) hR hRev err (by omega)
          (hq hR (load_run _ _ 0x5e0 (by decide)) fun t ht => ⟨_, _, rfl, trivial, ht⟩)) ?_
      intro t ⟨G, hG, ht, _⟩
      subst hG
      have hx2 : EvmHoare fns ctx fns.size 0 (Line x.world (upd (upd F out (o.take 64)) 0x5e0 (word 1)) [])
          (fun t => ∃ G' v, G' = upd (upd F out (o.take 64)) 0x5e0 (word 1) ∧ True ∧ Line x.world G' [v] t) R
          (EvmDsl.eEq EvmDsl.eReturndataSize (P3AirCommon.c 64)) :=
        hoare_weaken (fun _ h => h) (fun t ⟨v, h⟩ => ⟨_, v, rfl, trivial, h⟩) (fun _ h => h)
          (P3OrdinaryFetch.line_bin_ctx hR (fun st => P3OrdinaryFetch.line_returndatasize hR st)
            (fun a c st => P3OrdinaryFetch.pcore_bin _ _ 0x14 (.inl rfl) a c st) [])
      refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
        (P3AirFinish.must_spec hR hRev (err + 1) he hx2) t ht
      rintro t' ⟨G', hG', ht', _⟩
      subst hG'
      exact ⟨ctxC, sC, o, x, horigin, htgt, hcd, hcc, hsC, hwC, hrun, ht'⟩
    exact (hp hR (push_run _ _ _ 0x5e0 (by decide)) (hp hR (store_run _ (upd F out (o.take 64)) 0x5e0 1 [])
      hm2)) s hs

end Dsl

/-! ## A child that writes no world -/

/-- Every primitive of a statement is a push or an opcode that writes no world
(`Tactics.isWorldPureCoreOp`); subroutine calls are checked at their bodies. Structural, so the
kernel evaluates it on a compiled program. -/
def opsPure : EvmStmt → Bool
  | .skip => true
  | .halt _ => true
  | .prim (.pushBytes _) => true
  | .prim (.coreOp op) => Tactics.isWorldPureCoreOp op
  | .seq a b => opsPure a && opsPure b
  | .ifNz a b => opsPure a && opsPure b
  | .whileNz a b => opsPure a && opsPure b
  | .callFn _ => true

theorem opsPure_world (fns : Array EvmFn) (hf : fns.all (fun f => opsPure f.body) = true) :
    ∀ rank stmt, opsPure stmt = true → Tactics.stmtWorldPure fns rank stmt = true := by
  have hb : ∀ (i : Nat) (fn : EvmFn), fns[i]? = some fn → opsPure fn.body = true := fun i fn h => by
    rw [Array.all_eq_true] at hf
    obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.mp h
    have := hf i hi
    rwa [e] at this
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ih =>
    intro stmt
    induction stmt with
    | skip => intro _; simp [Tactics.stmtPureBy]
    | halt _ => intro _; simp [Tactics.stmtPureBy]
    | prim p => cases p <;> intro h <;> simp_all [Tactics.stmtPureBy, opsPure]
    | seq a c iha ihc =>
      intro h; simp only [opsPure, Bool.and_eq_true] at h
      simp [Tactics.stmtPureBy, iha h.1, ihc h.2]
    | ifNz a c iha ihc =>
      intro h; simp only [opsPure, Bool.and_eq_true] at h
      simp [Tactics.stmtPureBy, iha h.1, ihc h.2]
    | whileNz a c iha ihc =>
      intro h; simp only [opsPure, Bool.and_eq_true] at h
      simp [Tactics.stmtPureBy, iha h.1, ihc h.2]
    | callFn idx =>
      intro _
      cases rank with
      | zero => simp [Tactics.stmtPureBy]
      | succ r =>
        unfold Tactics.stmtPureBy
        split
        · rename_i hlt
          split
          · rfl
          · rename_i fn hget
            exact ih idx hlt fn.body (hb idx fn hget)
        · rfl

/-- **A compiled program whose operations write no world keeps it**: a frame of it that finishes
leaves the world it started in. -/
theorem run_world {prog : EvmProg} {code : ByteArray} (hc : prog.compile = .ok code)
    (hm : opsPure prog.main = true) (hf : prog.fns.all (fun f => opsPure f.body) = true)
    {ctxC : CallContext} (hcode : ctxC.code = code) {sC : Frame.State} (hE : sC.machine.stack = [])
    {o : Bytes} {x : Frame.State} (hrun : Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x)) :
    x.world = sC.world := by
  have h := Tactics.jaune_run_worldPure hc (opsPure_world _ hf _ _ hm) ctxC hcode sC hE
  rw [hrun] at h
  exact h

#assert_std_axioms stopped_parent_has_no_child step_cases spawned_of_staticcall run_cases_from run_cases line_call_from line_call AtStep.child hoare_next invoke_spec opsPure_world run_world

end Dreggference.Evm.P3AirInvoke
