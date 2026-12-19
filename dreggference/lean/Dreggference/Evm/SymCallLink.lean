-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymTrace

/-!
# The record of a message call, and the composition of a caller's and a callee's statements

A lifted caller's tree reaches its callee through `call` nodes, whose run takes the child's
settled result from Jaune: `settled child`, which for a child that runs code is
`Frame.run cr >>= settle child`. `CallRecord` is what passes between the two frames: the child
frame (its message, and the caller's state it was spawned from, of which entering reads the
world, the substate and the trail) and its settled result.

A creation (`CREATE`, `CREATE2`) is the same node with the same record: its child runs the init
code (the message's code, with empty call data) at the new address, entered on the world Jaune
sets up for it (`Frame.enteredWorld`: the new account's storage cleared and its nonce set), and
its settlement charges and deposits the code the init code returns (`settle`, `depositCode`).
`settle_strip` shows the deposit reads nothing a callee's tree drops, so the init code's lifted
statement settles its creator's record exactly as a callee's does (`liftedCallee_sound` covers any
child that runs lifted code, a creation's init code included).

`Tree.runWith sub` is the caller's tree run with each child's settled result taken from `sub`
(given the call's index and the child) where `sub` gives one. `compose` is the theorem that makes a circuit for the caller and one for
the callee, linked by equating the record, one statement about the caller's `Frame.run`: if the
callee statements `sub` is built from are sound (`CalleesSound`, given by `liftedCallee_sound`
for any code that `lift` lifts), the caller's run agrees with `Tree.runWith sub`, in which no
callee's `Frame.run` occurs, only the callees' trees.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## The record -/

/-- The record of one message call, as both frames' circuits publish it. The caller publishes it
from its `call` node: the child's message (`context`: caller, recipient, value, call data, code,
call depth left, static flag; `codeAddress`, `target`, `gas`, `stateGasGrant`,
`transfersValue`, `disablePrecompiles`, `kind`) and the state it was spawned from, whose world,
substate and trail the child is entered on. The callee publishes the same message and entry
state, and its settled result: success (output, gas left, state-gas meter, world, substate,
trail), revert (output, gas left, meter, trail) or exceptional halt (meter, trail; the reason is
not part of the record, and the caller's resumption does not read it). For a
creation the message is the init code, the new address, the endowment and the gas, the world it
is entered on is the creator's with the new account set up, and a success's world has the returned
code deposited at the new address. -/
structure CallRecord where
  child : Frame
  result : Except Fault Frame.Result

/-- The record of the child a `call` node spawns on the bare state `b`, if it spawns one. -/
def callRecord (ctx : CallContext) (op : MessageOp) (b : Frame.State) : Option CallRecord :=
  match MessageOp.step ctx b op with
  | .spawn child _ => some ⟨child, settled child⟩
  | .done _ => none

/-! ## A callee's statement settles its child -/

/-- A computation's result with its state stripped, on both channels. -/
def stripE : Except (ExceptionalHalt × Frame.State) Frame.State → Except (ExceptionalHalt × Frame.State) Frame.State
  | .ok s => .ok (strip s)
  | .error (r, s) => .error (r, strip s)

theorem chargeGas_strip (c : Nat) (s : Frame.State) : (strip s).chargeGas c = stripE (s.chargeGas c) := by
  obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := s
  simp only [Frame.State.chargeGas, Frame.State.liftMachine, Machine.chargeGas, strip, Frame.State.withMachine]
  cases safeSub g c <;> rfl

theorem chargeStateGas_strip (c : Nat) (s : Frame.State) :
    (strip s).chargeStateGas c = stripE (s.chargeStateGas c) := by
  obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := s
  simp only [Frame.State.chargeStateGas, Frame.State.liftMachine, Machine.chargeStateGas, strip,
    Frame.State.withMachine]
  by_cases h1 : c ≤ sg.left
  · simp only [h1, ite_true]; rfl
  · by_cases h2 : c - sg.left ≤ g
    · simp only [h1, h2, ite_true, ite_false]; rfl
    · simp only [h1, h2, ite_false]; rfl

theorem stripE_bind (x : Except (ExceptionalHalt × Frame.State) Frame.State)
    (k : Frame.State → Except (ExceptionalHalt × Frame.State) Frame.State)
    (hk : ∀ s, k (strip s) = stripE (k s)) : stripE x >>= k = stripE (x >>= fun s => k s) := by
  cases x with
  | error e => obtain ⟨r, s⟩ := e; rfl
  | ok s => exact hk s

theorem chargeDeposit_strip (rules : ForkRules) (code : Bytes) (s : Frame.State) :
    chargeDeposit rules code (strip s) = stripE (chargeDeposit rules code s) := by
  unfold chargeDeposit
  cases rules.stateGas with
  | none =>
    dsimp only
    have h : ∀ x : Frame.State, (if rules.code.maxCodeSize < code.length then
        (Except.error (.outOfGas .none, strip x) : Except (ExceptionalHalt × Frame.State) Frame.State)
        else .ok (strip x)) = stripE (if rules.code.maxCodeSize < code.length then .error (.outOfGas .none, x)
        else .ok x) := fun x => by split <;> rfl
    split
    · split
      · rfl
      · rw [chargeGas_strip, stripE_bind _ _ h]
    · rw [chargeGas_strip, stripE_bind _ _ h]
  | some state =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [chargeGas_strip, stripE_bind _ _ (fun x => chargeStateGas_strip _ x)]

/-- **Settlement does not read the stack or the memory** a frame ends with: a finished or reverted
frame settles the same from its stripped state, for a call and for a creation, whose code deposit
(`depositCode`: the charge per byte, the size and prefix rules, the code set at the new address)
reads only the gas, the state-gas meter, the world, the substate and the trail. -/
theorem settle_strip (f : Frame) (out : Bytes) (s : Frame.State) :
    settle f (.finished out (strip s)) = settle f (.finished out s) ∧
      settle f (.reverted out (strip s)) = settle f (.reverted out s) := by
  constructor
  · unfold settle
    dsimp only
    cases f.message.kind
    · obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := s; rfl
    · dsimp only
      have e : Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient (strip s) =
          strip (Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient s) := rfl
      rw [e]
      unfold depositCode
      rw [chargeDeposit_strip]
      generalize chargeDeposit _ _ _ = x
      cases x with
      | error e =>
        obtain ⟨r, ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩⟩ := e
        cases f.message.context.block.rules.stateGas <;> rfl
      | ok t => obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := t; rfl
  · obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := s
    unfold settle
    dsimp only
    cases f.message.context.block.rules.stateGas <;> rfl

/-- A settled result without the reason of a halt: everything the caller's resumption reads
(`resumeCaller_sansReason`). -/
def Frame.Result.sansReason : Frame.Result → Frame.Result
  | .halt _ sg tr => .halt (.outOfGas .none) sg tr
  | r => r

/-- The settled result of a child that halted exceptionally, from its halt view: `settle`'s halt
branch (the meter refilled under state gas, the trail with the RIPEMD-160 touch the child made
or that its own address carries), with the reason left as `outOfGas`. -/
def haltSettled (child : Frame) (v : HaltView) : Frame.Result :=
  let m := child.message
  let rules := m.context.block.rules
  let sg : StateGasMeter := match rules.stateGas with
    | none => v.stateGas
    | some _ => { v.stateGas with left := v.stateGas.baseline, spilled := 0 }
  let selfTouch := rules.settlement.touchedSweep && (m.context.recipient == ripemd160Address) &&
    decide (accountExistsAndIsEmpty child.enteredWorld.state m.context.recipient)
  .halt (.outOfGas .none) sg { v.trail with touchedRIPEMD160 := selfTouch || v.ripemd }

/-- **A halted frame settles from its halt view**, but for the reason. -/
theorem settle_halted_view (f : Frame) (r : ExceptionalHalt) (s : Frame.State) :
    (settle f (.halted r s)).map Frame.Result.sansReason = .ok (haltSettled f (HaltView.of s)) := by
  simp only [settle, haltSettled, Except.map, Frame.Result.sansReason]
  cases h : f.message.context.block.rules.stateGas <;> simp only [h] <;> rfl

/-- **The caller's resumption does not read why its child halted.** -/
theorem resumeCaller_sansReason (rules : ForkRules) (child : Frame) (p : Pending)
    (x : Except Fault Frame.Result) :
    resumeCaller rules child p (x.map Frame.Result.sansReason) = resumeCaller rules child p x := by
  rcases x with f | (_ | _ | ⟨r, sg, tr⟩) <;> try rfl
  simp only [Except.map, Frame.Result.sansReason, resumeCaller, resume, absorbMeters, Frame.Result.failed,
    Frame.Result.gasLeft, Frame.Result.stateGas, Frame.Result.output, Frame.Result.trail, finishTarget,
    ReturnTarget.status]
  cases rules.stateGas <;> simp

/-- The settled result a callee's tree gives, but for a halt's reason: where it finishes or
reverts, `settle` of its outcome (for a creation, with the code it returns deposited); where it
halts exceptionally, `haltSettled` of its halt view. -/
def Res.settled (child : Frame) (r : Res) : Option (Except Fault Frame.Result) :=
  match r with
  | .finished out s => some (settle child (.finished out s))
  | .reverted out s => some (settle child (.reverted out s))
  | .halted v => some (.ok (haltSettled child v))
  | _ => none

/-- **A callee's statement determines its record's result.** If a child runs code (`enter`
gives `cr`) and the child's run agrees with a tree's run `r` (the callee's lifted statement)
that finishes, reverts or halts, the settled result is the one `r` gives, but for a halt's
reason. -/
theorem settled_of_callee {child : Frame} {cr : Frame.Running} {r : Res}
    {x : Except Fault Frame.Result} (hen : enter child = .run cr)
    (hcallee : (Res.of (Frame.run cr)).Agrees r) (hr : Res.settled child r = some x) :
    (settled child).map Frame.Result.sansReason = x.map Frame.Result.sansReason := by
  have hs : settled child = Frame.run cr >>= settle child := by unfold settled; rw [hen]
  rw [hs]
  rcases hcallee with h | h
  · subst h; cases hr
  · subst h
    cases hrun : Frame.run cr with
    | error f => rw [hrun] at hr; cases hr
    | ok ex =>
      rw [hrun] at hr
      cases ex with
      | finished out s =>
        simp only [Res.of, Res.settled, Option.some.injEq] at hr
        subst hr
        exact congrArg _ ((settle_strip child out s).1).symm
      | reverted out s =>
        simp only [Res.of, Res.settled, Option.some.injEq] at hr
        subst hr
        exact congrArg _ ((settle_strip child out s).2).symm
      | halted r s =>
        simp only [Res.of, Res.settled, Option.some.injEq] at hr
        subst hr
        exact settle_halted_view child r s

/-! ## The caller's run with its callees' statements -/

/-- The caller's tree run with each child's settled result taken from `sub`: the caller's
statement after its call records are linked to its callees' statements. `sub` is given the call's
index (the observation of its status word) with the child, so the caller's call records choose each
child's statement. Where `sub` gives no result for a child the run is `off`: no child's `Frame.run`
occurs in it. -/
def Tree.runWith (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    Tree → Frame.State → Res
  | .charge n k, e =>
    if n ≤ e.machine.gasLeft then k.runWith sub env (setGas e (e.machine.gasLeft - n))
    else .halted (HaltView.of e)
  | .grow n sz rs k, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then k.runWith sub env (setGas e (e.machine.gasLeft - c))
    else .halted (HaltView.of e)
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => k.runWith sub env e'
    | .error v => .halted v
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => k.runWith sub env e'
    | .error v => .halted v
  | .log topics data k, e =>
    if env.ctx.isStatic then .halted (HaltView.of e)
    else k.runWith sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.runWith sub env e else nz.runWith sub env e
  | .guard c d k, e => if decide (c.eval env ≠ 0) = d then k.runWith sub env e else .off
  | .eff op args out k, e =>
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .error v => .halted v
    | .ok (e', outs) => if outs = out.map env.obs then k.runWith sub env e' else .off
  | .extcopy args msize j k, e =>
    let vs := args.map (·.eval env)
    match PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy with
    | .error (_, s) => .halted (HaltView.of s)
    | .ok s =>
      if s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
          (env.rd j).length = (vs.getD 3 0).toNat then k.runWith sub env (strip s)
      else .off
  | .call op args msize input i n k, e =>
    let vs := args.map (·.eval env)
    let go : Frame.State → Res := fun s =>
      if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
          min (callArg op vs 3) (env.rd i).length = n then k.runWith sub env (strip s)
      else .off
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op with
    | .done (.error (_, s)) => .halted (HaltView.of s)
    | .done (.ok s) => go s
    | .spawn child p =>
      match sub i child with
      | none => .off
      | some x =>
        match resumeCaller env.ctx.block.rules child p x with
        | .error out => Res.of out
        | .ok s => go s
  | .ret data len, e => .finished ((data.bytes env).take len) e
  | .revert data len, e => .reverted ((data.bytes env).take len) e
  | .stop, e => .finished [] e
  | .selfdestruct donee msize, e =>
    Res.of (HaltOp.step env.ctx (bareCall e [donee.eval env] (msize.eval env) 0 []) .selfdestruct)
  | .invalid, e => .halted (HaltView.of e)
  | .growR n w b len sz rs k, e =>
    let l := (len.eval env).toNat
    let c := n + w * ceilDiv l 32 + b * l +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then k.runWith sub env (setGas e (e.machine.gasLeft - c))
    else .halted (HaltView.of e)
  | .logR topics h x l k, e =>
    if env.ctx.isStatic then .halted (HaltView.of e)
    else k.runWith sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .callR op args msize h i k, e =>
    let vs := args.map (·.eval env)
    let input := (List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q)
    let go : Frame.State → Res := fun s =>
      if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W then
        k.runWith sub env (strip s)
      else .off
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) input) op with
    | .done (.error (_, s)) => .halted (HaltView.of s)
    | .done (.ok s) => go s
    | .spawn child p =>
      match sub i child with
      | none => .off
      | some x =>
        match resumeCaller env.ctx.block.rules child p x with
        | .error out => Res.of out
        | .ok s => go s
  | .retR h x l, e => .finished (Mem.range env h x l) e
  | .revertR h x l, e => .reverted (Mem.range env h x l) e

/-- A substitution of settled results that are the children's own, but for a halt's reason. -/
def SubSound (sub : Nat → Frame → Option (Except Fault Frame.Result)) : Prop :=
  ∀ i child x, sub i child = some x →
    (settled child).map Frame.Result.sansReason = x.map Frame.Result.sansReason

/-- A result that is `off` or `r`. -/
def Res.OffOr (a r : Res) : Prop := a = .off ∨ a = r

/-- **With sound results, the linked run is the run, or `off`**: `off` exactly where `sub` gives a
child no result, or the tree does not describe the run. -/
theorem Tree.runWith_offOr {sub : Nat → Frame → Option (Except Fault Frame.Result)} (hsub : SubSound sub)
    (env : Env) : ∀ (t : Tree) (e : Frame.State), (t.runWith sub env e).OffOr (t.run env e) := by
  intro t
  induction t with
  | charge n k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact ih _
    · exact Or.inr rfl
  | grow n sz rs k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact ih _
    · exact Or.inr rfl
  | sload key k ih =>
    intro e; simp only [Tree.runWith, Tree.run]
    cases effStep env.ctx .sload [key.eval env] e with
    | ok e' => exact ih e'
    | error v => exact Or.inr rfl
  | sstore key v k ih =>
    intro e; simp only [Tree.runWith, Tree.run]
    cases effStep env.ctx .sstore [key.eval env, v.eval env] e with
    | ok e' => exact ih e'
    | error v => exact Or.inr rfl
  | log ts d k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact Or.inr rfl
    · exact ih _
  | branch c nz z ihnz ihz =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact ihz _
    · exact ihnz _
  | guard c d k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact ih _
    · exact Or.inr rfl
  | eff op args out k ih =>
    intro e; simp only [Tree.runWith, Tree.run]
    cases effRun env.ctx op (args.map (·.eval env)) e with
    | error v => exact Or.inr rfl
    | ok p =>
      obtain ⟨e', outs⟩ := p
      dsimp only
      split
      · exact ih _
      · exact Or.inr rfl
  | extcopy args msize j k ih =>
    intro e; simp only [Tree.runWith, Tree.run]
    cases PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | error p => obtain ⟨_, s⟩ := p; exact Or.inr rfl
    | ok s =>
      dsimp only
      split
      · exact ih _
      · exact Or.inr rfl
  | call op args msize input i n k ih =>
    intro e
    simp only [Tree.runWith, Tree.run]
    generalize MessageOp.step env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env)
      (callArg op (args.map (·.eval env)) 0) (input.bytes env)) op = o
    have hgo : ∀ s : Frame.State,
        (if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
          min (callArg op (args.map (·.eval env)) 3) (env.rd i).length = n then
            k.runWith sub env (strip s) else .off).OffOr
        (if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
          min (callArg op (args.map (·.eval env)) 3) (env.rd i).length = n then
            k.run env (strip s) else .off) := by
      intro s; split
      · exact ih _
      · exact Or.inr rfl
    rcases o with (_ | s) | ⟨child, p⟩
    · exact Or.inr rfl
    · exact hgo s
    · dsimp only
      cases hs : sub i child with
      | none => exact Or.inl rfl
      | some x =>
        dsimp only
        have hx : resumeCaller env.ctx.block.rules child p x =
            resumeCaller env.ctx.block.rules child p (settled child) := by
          rw [← resumeCaller_sansReason env.ctx.block.rules child p x, ← hsub i child x hs,
            resumeCaller_sansReason]
        rw [hx]
        generalize resumeCaller env.ctx.block.rules child p (settled child) = y
        rcases y with out | s
        · exact Or.inr rfl
        · exact hgo s
  | ret d n => intro e; exact Or.inr rfl
  | revert d n => intro e; exact Or.inr rfl
  | stop => intro e; exact Or.inr rfl
  | selfdestruct _ _ => intro e; exact Or.inr rfl
  | invalid => intro e; exact Or.inr rfl
  | growR n w b len sz rs k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact ih _
    · exact Or.inr rfl
  | logR ts hm x l k ih =>
    intro e; simp only [Tree.runWith, Tree.run]; split
    · exact Or.inr rfl
    · exact ih _
  | callR op args msize hm i k ih =>
    intro e
    simp only [Tree.runWith, Tree.run]
    generalize MessageOp.step env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env)
      (callArg op (args.map (·.eval env)) 0) ((List.range (callArg op (args.map (·.eval env)) 1)).map
        fun q => hm.byte env (callArg op (args.map (·.eval env)) 0 + q))) op = o
    have hgo : ∀ s : Frame.State,
        (if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W then
            k.runWith sub env (strip s) else .off).OffOr
        (if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W then
            k.run env (strip s) else .off) := by
      intro s; split
      · exact ih _
      · exact Or.inr rfl
    rcases o with (_ | s) | ⟨child, p⟩
    · exact Or.inr rfl
    · exact hgo s
    · dsimp only
      cases hs : sub i child with
      | none => exact Or.inl rfl
      | some x =>
        dsimp only
        have hx : resumeCaller env.ctx.block.rules child p x =
            resumeCaller env.ctx.block.rules child p (settled child) := by
          rw [← resumeCaller_sansReason env.ctx.block.rules child p x, ← hsub i child x hs,
            resumeCaller_sansReason]
        rw [hx]
        generalize resumeCaller env.ctx.block.rules child p (settled child) = y
        rcases y with out | s
        · exact Or.inr rfl
        · exact hgo s
  | retR _ _ _ => intro e; exact Or.inr rfl
  | revertR _ _ _ => intro e; exact Or.inr rfl

theorem Res.Agrees.of_offOr {real a r : Res} (hr : real.Agrees r) (ha : a.OffOr r) : real.Agrees a := by
  rcases ha with h | h
  · exact Or.inl h
  · subst h; exact hr

/-! ## Callee statements -/

/-- Statements about children: for a child that runs code, the result its statement gives. -/
abbrev Callees := Frame → Frame.Running → Option Res

/-- Each statement is the child's: its run agrees with the result on the child's entry state. -/
def CalleesSound (callee : Callees) : Prop :=
  ∀ child cr r, enter child = .run cr → callee child cr = some r → (Res.of (Frame.run cr)).Agrees r

/-- The settled results the callee statements give: for a child that settles at entry (a
precompile, an account without code, a failed transfer), Jaune's entry result, a function of the
message and the world it is entered on; for a child that runs code, its statement's result
settled. -/
def calleeSub (callee : Callees) (child : Frame) : Option (Except Fault Frame.Result) :=
  match enter child with
  | .done r => some r
  | .run cr =>
    match callee child cr with
    | some r => Res.settled child r
    | none => none

theorem calleeSub_sound {callee : Callees} (h : CalleesSound callee) : SubSound (fun _ => calleeSub callee) := by
  intro _ child x hx
  dsimp only at hx
  unfold calleeSub at hx
  split at hx
  · rename_i r hen
    cases hx
    unfold settled
    rw [hen]
  · rename_i cr hen
    split at hx
    · rename_i r hc
      exact settled_of_callee hen (h child cr r hen hc) hx
    · cases hx

/-- **A caller's and its callees' statements compose.** If the caller's code lifts to `t` from
`σ` (`Cont`, given by `lift_cont`) and the callee statements are their children's
(`CalleesSound`, given by `liftedCallee_sound` for code that `lift` lifts), then every frame
state that is `σ` runs as `t` with each child's settled result taken from its callee's tree,
wherever `t` describes the run. The children `t` reaches are those its `call` nodes spawn; for
each, the two circuits publish and equate the fields of its `CallRecord`. -/
theorem compose {env : Env} {σ : SymState} {t : Tree} (hcaller : Cont env σ t) {callee : Callees}
    (hcallees : CalleesSound callee) (s : Frame.State) (hm : Match env σ s) :
    (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees
      (t.runWith (fun _ => calleeSub callee) env (strip s)) := by
  exact (hcaller s hm).of_offOr (Tree.runWith_offOr (calleeSub_sound hcallees) env t (strip s))

/-- The environment a callee's statement is read in: the child's context, the recipient's storage
on the world it is entered on, and the callee's observations and return data. -/
def entryEnv (cr : Frame.Running) (obs : Nat → U256) (rd : Nat → Bytes) : Env :=
  { ctx := cr.context, store := storeOf cr.context cr.state, obs, rd }

open Classical in
/-- The callee statement of code that lifts to `t`: for every child whose code is `code` (for a
creation, its init code) and whose context satisfies `cfg`, `t` read in the child's entry
environment with the observations `obs child` and return data `rd child`. -/
noncomputable def liftedCallee (cfg : Cfg) (code : ByteArray) (t : Tree)
    (obs : Frame → Nat → U256) (rd : Frame → Nat → Bytes) : Callees := fun child cr =>
  if cr.context.code = code ∧ cfg.Holds cr.context then
    some (t.run (entryEnv cr (obs child) (rd child)) (strip cr.state))
  else none

/-- **Lifted code is a sound callee statement.** If `lift` lifts `t` from the first instruction
of `code` (in either mode), then for every child that runs `code` under `cfg`, the child's whole
run agrees with `t` on its entry state: the child starts at its first instruction with an empty
stack and memory (`enter_run`), which is what the callee's statement needs of the caller's. Who
discharges the hypotheses: `hl` by evaluating the lifter, `hr` by `Code.getOp_eq` and
`Code.jumpable` for `code`'s table. -/
theorem liftedCallee_sound {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool}
    {ev : Option Steps} {fuel : Nat} {t : Tree} {code : ByteArray}
    (hl : lift cfg getOp jumpOk ev fuel .entry = .ok t) (hr : Reads code getOp jumpOk)
    (obs : Frame → Nat → U256) (rd : Frame → Nat → Bytes) :
    CalleesSound (liftedCallee cfg code t obs rd) := by
  intro child cr r hen hc
  unfold liftedCallee at hc
  split at hc
  · rename_i hh
    obtain ⟨hcode, hcfg⟩ := hh
    simp only [Option.some.injEq] at hc
    subst hc
    obtain ⟨hpc, _, hst, hmem, _, _⟩ := enter_run hen
    have hcr : cr = ⟨0, cr.context, cr.state⟩ := by
      obtain ⟨pc, c, st⟩ := cr; simp only at hpc; subst hpc; rfl
    rw [hcr]
    exact lift_cont (env := entryEnv cr (obs child) (rd child)) hcfg (hcode ▸ hr) ev fuel .entry t hl
      cr.state (match_entry _ cr.state hst hmem rfl)
  · cases hc

end Dreggference.Evm.Sym
