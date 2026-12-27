-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TreeReceipt

/-! # Receipts along a metered path with message calls

The public reader needs only the selected path, its environment and one
list of committed logs per call in execution order. A separate pass finds
those lists from the child statements. It follows the caller's state to
identify the children, but never reads the caller's final logs or output.
An entry failure, revert or exceptional halt contributes an empty list.
-/
namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.TxCall
open Dreggference.Evm.TxTreeStmt Dreggference.Evm.SysStmt
set_option autoImplicit false

/-- The successful path's receipt. Only the call nodes consume child rows.
A row belongs to an occurrence, so repeated indices do not overwrite it. -/
def Tree.readReceipt (env : Env) : Tree → List (List Log) → List Log → Bytes × List Log
  | .charge _ k, cs, ls | .grow _ _ _ k, cs, ls | .growR _ _ _ _ _ _ k, cs, ls
  | .sload _ k, cs, ls | .sstore _ _ k, cs, ls | .guard _ _ k, cs, ls
  | .eff _ _ _ k, cs, ls | .extcopy _ _ _ k, cs, ls => k.readReceipt env cs ls
  | .call _ _ _ _ _ _ k, cs, ls | .callR _ _ _ _ _ k, cs, ls =>
    k.readReceipt env cs.tail (ls ++ cs.headD [])
  | .log ts d k, cs, ls =>
    k.readReceipt env cs (ls ++ [⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩])
  | .logR ts m x l k, cs, ls =>
    k.readReceipt env cs (ls ++ [⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env m x l⟩])
  | .branch c nz z, cs, ls =>
    if c.eval env = 0 then z.readReceipt env cs ls else nz.readReceipt env cs ls
  | .ret d n, _, ls => ((d.bytes env).take n, ls)
  | .retR m x l, _, ls => (Mem.range env m x l, ls)
  | _, _, ls => ([], ls)

def committedLogs : Frame.Result → List Log
  | .success _ _ _ _ u _ => u.logs
  | _ => []

def callRowWith {α : Type} (quiet : α) (row : Nat → Frame → Frame.Result → α)
    (rules : ForkRules) (sub : Nat → Frame → Option (Except Fault Frame.Result))
    (i : Nat) (next : Frame.State → List α) : MessageOp.Outcome → List α
  | .done (.error _) => []
  | .done (.ok s) => quiet :: next (strip s)
  | .spawn child p =>
    match sub i child with
    | some (.ok r) =>
      match resumeCaller rules child p (.ok r) with
      | .ok s => row i child r :: next (strip s)
      | _ => []
    | _ => []

/-- One row per call on the path. The projection selects what to record
for a child that resumed the caller. Guards and status checks belong to
the existing run, and the reader is used only on finished paths. -/
def Tree.rowsWith {α : Type} (quiet : α) (row : Nat → Frame → Frame.Result → α)
    (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    Tree → Frame.State → List α
  | .charge n k, e => k.rowsWith quiet row sub env (setGas e (e.machine.gasLeft - n))
  | .grow n sz rs k, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    k.rowsWith quiet row sub env (setGas e (e.machine.gasLeft - c))
  | .growR n w b len sz rs k, e =>
    let l := (len.eval env).toNat
    let c := n + w * ceilDiv l 32 + b * l +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    k.rowsWith quiet row sub env (setGas e (e.machine.gasLeft - c))
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok s => k.rowsWith quiet row sub env s
    | _ => []
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok s => k.rowsWith quiet row sub env s
    | _ => []
  | .log ts d k, e =>
    k.rowsWith quiet row sub env (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩)
  | .logR ts m x l k, e =>
    k.rowsWith quiet row sub env (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env m x l⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.rowsWith quiet row sub env e else nz.rowsWith quiet row sub env e
  | .guard _ _ k, e => k.rowsWith quiet row sub env e
  | .eff op args _ k, e =>
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .ok (s, _) => k.rowsWith quiet row sub env s
    | _ => []
  | .extcopy args sz _ k, e =>
    match PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (sz.eval env) 0 []) .extcodecopy with
    | .ok s => k.rowsWith quiet row sub env (strip s)
    | _ => []
  | .call op args sz input i _ k, e =>
    let vs := args.map (·.eval env)
    callRowWith quiet row env.ctx.block.rules sub i (k.rowsWith quiet row sub env)
      (MessageOp.step env.ctx (bareCall e vs (sz.eval env) (callArg op vs 0) (input.bytes env)) op)
  | .callR op args sz m i k, e =>
    let vs := args.map (·.eval env)
    let input := (List.range (callArg op vs 1)).map fun q => m.byte env (callArg op vs 0 + q)
    callRowWith quiet row env.ctx.block.rules sub i (k.rowsWith quiet row sub env)
      (MessageOp.step env.ctx (bareCall e vs (sz.eval env) (callArg op vs 0) input) op)
  | _, _ => []

/-- The projection used by the direct receipt reader. -/
def Tree.childRows (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env)
    (t : Tree) (e : Frame.State) : List (List Log) :=
  t.rowsWith [] (fun _ _ r => committedLogs r) sub env e

theorem resumeCaller_logs {rules : ForkRules} (hsg : rules.stateGas = none)
    {child : Frame} {p : Pending} {r : Frame.Result} {s : Frame.State}
    (h : resumeCaller rules child p (.ok r) = .ok s) :
    s.substate.logs = child.checkpoint.substate.logs ++ committedLogs r := by
  unfold resumeCaller at h
  dsimp only at h
  cases hres : resume rules p child.checkpoint r with
  | error f => rw [hres] at h; cases h
  | ok o =>
    rw [hres] at h
    cases o with
    | error e => cases h
    | ok st =>
      cases h
      unfold resume at hres
      simp only [hsg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
      cases r <;> simp only [pure, Except.pure] at hres <;>
        split at hres <;> cases hres <;> simp only [committedLogs, List.append_nil] <;> rfl

private theorem receipt_call {sub : Nat → Frame → Option (Except Fault Frame.Result)}
    {env : Env} (hp : Priced env.ctx.block.rules)
    {k : Tree} {i : Nat} {to : Address} {e : Frame.State} {o : MessageOp.Outcome}
    {cond : Frame.State → Prop} [DecidablePred cond] {out : Bytes} {s : Frame.State}
    (ih : ∀ e, k.runWith sub env e = .finished out s →
      k.readReceipt env (k.childRows sub env e) e.substate.logs = (out, s.substate.logs))
    (hcs : CallSubPost (callSub env.ctx.block.rules e.world.state to e.substate) o)
    (h : (match (generalizing := false) o with
      | .done (.error (_, s)) => Res.halted (HaltView.of s)
      | .done (.ok s) => if cond s then k.runWith sub env (strip s) else .off
      | .spawn child p =>
        match sub i child with
        | none => .off
        | some x =>
          match resumeCaller env.ctx.block.rules child p x with
          | .error out => Res.of out
          | .ok s => if cond s then k.runWith sub env (strip s) else .off) = .finished out s) :
    let cs := callRowWith [] (fun _ _ r => committedLogs r) env.ctx.block.rules sub i (k.childRows sub env) o
    k.readReceipt env cs.tail (e.substate.logs ++ cs.headD []) = (out, s.substate.logs) := by
  have hu : (callSub env.ctx.block.rules e.world.state to e.substate).logs = e.substate.logs := by
    unfold callSub; split <;> rfl
  rcases o with (⟨_, s0⟩ | s0) | ⟨child, p⟩ <;> dsimp only [CallSubPost, callRowWith] at hcs h ⊢
  · cases h
  · split at h
    · have eq := ih _ h
      change k.readReceipt env _ s0.substate.logs = _ at eq
      rw [hcs, hu] at eq
      simpa using eq
    · cases h
  · cases hx : sub i child with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      dsimp only at h
      cases hr : resumeCaller env.ctx.block.rules child p x with
      | error o =>
        rw [hr] at h
        dsimp only at h
        have bad := Res.kind_of_resume hp.stateGas hr
        rw [h] at bad
        cases bad
      | ok st =>
        rw [hr] at h
        cases x with
        | error f => cases hr
        | ok r =>
          dsimp only at h
          split at h
          · have eq := ih _ h
            change k.readReceipt env _ st.substate.logs = _ at eq
            rw [resumeCaller_logs hp.stateGas hr, hcs, hu] at eq
            simp only [hr]
            exact eq
          · cases h

private theorem metered_quiet {op : PlainOp} {n m : Nat} (h : effMetered op n m = true) :
    quietFamily op.family = true := by
  unfold effMetered at h
  split at h <;> first | rfl | cases h

theorem Tree.readReceipt_run {sub : Nat → Frame → Option (Except Fault Frame.Result)}
    {env : Env} (hp : Priced env.ctx.block.rules) (t : Tree) (e : Frame.State)
    {out : Bytes} {s : Frame.State} (hm : t.metered = true)
    (h : t.runWith sub env e = .finished out s) :
    t.readReceipt env (t.childRows sub env e) e.substate.logs = (out, s.substate.logs) := by
  induction t generalizing e <;>
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hm <;>
    simp only [Tree.runWith] at h <;> simp only [Tree.readReceipt, Tree.childRows, Tree.rowsWith]
  case charge n k ih | grow _ _ _ k ih | growR _ _ _ _ _ _ k ih | guard _ _ k ih =>
    split at h
    · exact ih _ hm h
    · cases h
  case log _ _ k ih | logR _ _ _ _ k ih =>
    split at h
    · cases h
    · exact ih _ hm h
  case branch c nz z ih₁ ih₂ =>
    split at h
    · rename_i hz; rw [ite_eq_left hz, ite_eq_left hz]; exact ih₂ _ hm.2 h
    · rename_i hn; rw [ite_eq_right hn, ite_eq_right hn]; exact ih₁ _ hm.1 h
  case sload key k ih =>
    split at h
    · rename_i e' he
      have eq := ih e' hm h
      rw [effStep_sload_logs he] at eq
      rw [he]; exact eq
    · cases h
  case sstore key val k ih =>
    split at h
    · rename_i e' he
      have eq := ih e' hm h
      rw [effStep_sstore_logs he] at eq
      rw [he]; exact eq
    · cases h
  case eff op args outs k ih =>
    split at h
    · cases h
    · rename_i e' vs he
      split at h
      · have eq := ih e' hm.2 h
        rw [eff_quiet_logs (metered_quiet hm.1) he] at eq
        rw [he]; exact eq
      · cases h
  case extcopy args sz j k ih =>
    split at h
    · cases h
    · rename_i st hs
      split at h
      · have eq := ih (strip st) hm.2 h
        change k.readReceipt env _ st.substate.logs = _ at eq
        rw [step_quiet_logs (by rfl) hs] at eq
        rw [hs]; exact eq
      · cases h
  case call op args sz input i n k ih | callR op args sz input i k ih =>
    exact receipt_call hp (fun e => ih e hm.2)
      (step_callSub hp (n := args.length) hm.1 _ (by simp [bareCall, Frame.State.withMachine])) h
  case selfdestruct => cases hm
  all_goals cases h <;> rfl

/-- A key frame supplies the environment and the children supply the rows.
The two settlement checks can use the same pair. -/
noncomputable def KeyTree.readReceipt (cr : Frame.Running) : KeyTree → Option (Bytes × List Log)
  | .node k kids => (k.stmt cr).map fun (t, env) =>
    t.readReceipt env (t.childRows (CallTree.sub (KeyTree.toCalls kids)) env (strip cr.state))
      cr.state.substate.logs

theorem KeyTree.receipt_of_finished {T : KeyTree} {cr : Frame.Running} {out : Bytes} {s : Frame.State}
    (hp : Priced cr.context.block.rules) (hl : T.Linked cr)
    (hr : T.toCall.res cr = some (.finished out s)) :
    T.readReceipt cr = some (out, s.substate.logs) := by
  cases T with
  | node k kids =>
    rw [KeyTree.toCall_res] at hr
    simp only [KeyTree.stmt] at hr
    obtain ⟨⟨t, env⟩, hst, hrr⟩ := Option.map_eq_some_iff.mp hr
    have hp' : Priced env.ctx.block.rules := by rw [keyFrame_env hst]; exact hp
    rw [KeyTree.readReceipt, hst]
    exact congrArg some (t.readReceipt_run hp' (strip cr.state) (hl t env hst).2.1.1 hrr)

/-- A comparison on the computed words replaces both residual premises,
including when the path passes through a message call. -/
theorem KeyTree.published_calls {T : KeyTree} {cr : Frame.Running} {out : Bytes} {ls : List Log}
    (hp : Priced cr.context.block.rules) (hl : T.Linked cr)
    (pub : T.readReceipt cr = some (out, ls)) {r : Res} (hr : T.toCall.res cr = some r)
    (rf gl : Nat) :
    (SysEnd.finished rf out).Rest r ∧ (RootEnd.finished gl rf ls).Rest r := by
  have eq (o : Bytes) (s : Frame.State) (h : r = .finished o s) :
      o = out ∧ s.substate.logs = ls :=
    Prod.mk.inj (Option.some.inj ((KeyTree.receipt_of_finished hp hl (h ▸ hr)).symm.trans pub))
  exact ⟨fun o s h => (eq o s h).1, fun o s h => (eq o s h).2⟩

#assert_std_axioms resumeCaller_logs Tree.readReceipt_run KeyTree.receipt_of_finished KeyTree.published_calls
end Dreggference.Evm.Sym
