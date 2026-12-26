-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SysStmt
import Dreggference.Evm.TxCall

/-! # Public returns and ordered logs of a lifted frame

Read the selected path in its published environment. There is no
machine state, gas counter or storage replay in this calculation.
A successful execution must agree with the result whenever the path
can be read. Calls need a child's contribution and are left out. -/
namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.TxCall
open Dreggference.Evm.SysStmt Dreggference.Evm.TxTreeStmt
set_option autoImplicit false

def quietFamily : Family → Bool
  | .log _ => false
  | _ => true

theorem step_quiet_logs {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (ok : quietFamily op.family = true) (h : PlainOp.stepCore pc ctx s op = .ok s') :
    s'.substate.logs = s.substate.logs := by
  unfold PlainOp.stepCore at h
  generalize op.family = f at h ok
  cases f with
  | word row | shuffle row | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | log row => cases ok
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h <;> cases h
    exact (Frame.State.applyReadTouch_keeps _ _ _).2.2.1
  | store kind =>
    cases kind <;> simp only [Family.step, Frame.State.liftStore] at h <;>
      split at h <;> cases h <;> exact applyStoreTouch_logs _ _ _ _

theorem eff_quiet_logs {ctx : CallContext} {op : PlainOp} {vs : List U256}
    {e e' : Frame.State} {outs : List U256} (ok : quietFamily op.family = true)
    (h : effRun ctx op vs e = .ok (e', outs)) : e'.substate.logs = e.substate.logs := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    have eq := step_quiet_logs ok hs
    exact eq
  · cases h

/-- Only the selected branch contributes. Logs are in emission order.
The explicit LOG nodes cover both fixed and variable length payloads. -/
def Tree.receipt (env : Env) : Tree → List Log → Option (Bytes × List Log)
  | .charge _ k, ls => k.receipt env ls
  | .grow _ _ _ k, ls => k.receipt env ls
  | .growR _ _ _ _ _ _ k, ls => k.receipt env ls
  | .sload _ k, ls => k.receipt env ls
  | .sstore _ _ k, ls => k.receipt env ls
  | .guard _ _ k, ls => k.receipt env ls
  | .extcopy _ _ _ k, ls => k.receipt env ls
  | .eff op _ _ k, ls => if quietFamily op.family then k.receipt env ls else none
  | .log ts d k, ls =>
    k.receipt env (ls ++ [⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩])
  | .logR ts m x l k, ls =>
    k.receipt env (ls ++ [⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env m x l⟩])
  | .branch c nz z, ls => if c.eval env = 0 then z.receipt env ls else nz.receipt env ls
  | .ret d n, ls => some ((d.bytes env).take n, ls)
  | .retR m x l, ls => some (Mem.range env m x l, ls)
  | .stop, ls => some ([], ls)
  | _, _ => none

theorem Tree.receipt_sound (sub : Nat → Frame → Option (Except Fault Frame.Result))
    (env : Env) (t : Tree) (e : Frame.State) {out bytes : Bytes} {final : Frame.State} {ls : List Log}
    (pub : t.receipt env e.substate.logs = some (bytes, ls))
    (h : t.runWith sub env e = .finished out final) :
    out = bytes ∧ final.substate.logs = ls := by
  induction t generalizing e <;> simp only [Tree.receipt] at pub <;> try cases pub
  all_goals simp only [Tree.runWith] at h
  case charge n k ih | grow _ _ _ k ih | growR _ _ _ _ _ _ k ih | guard _ _ k ih =>
    split at h
    · refine ih _ ?_ h; exact pub
    · cases h
  case log _ _ k ih | logR _ _ _ _ k ih =>
    split at h
    · cases h
    · exact ih _ pub h
  case branch cond nz z ih₁ ih₂ =>
    split at h
    · rename_i hz
      rw [ite_eq_left hz] at pub
      exact ih₂ _ pub h
    · rename_i hn
      rw [ite_eq_right hn] at pub
      exact ih₁ _ pub h
  case sload key k ih =>
    split at h
    · rename_i e' he
      exact ih e' (by rw [effStep_sload_logs he]; exact pub) h
    · cases h
  case sstore key val k ih =>
    split at h
    · rename_i e' he
      exact ih e' (by rw [effStep_sstore_logs he]; exact pub) h
    · cases h
  case eff op args outs k ih =>
    split at pub
    · rename_i ok
      split at h
      · cases h
      · rename_i e' vs he
        split at h
        · exact ih e' (by rw [eff_quiet_logs ok he]; exact pub) h
        · cases h
    · cases pub
  case extcopy args size j k ih =>
    split at h
    · cases h
    · rename_i s hs
      split at h
      · have eq := step_quiet_logs (by rfl) hs
        exact ih (strip s) (by change k.receipt env s.substate.logs = _; rw [eq]; exact pub) h
      · cases h
  all_goals cases h; exact ⟨rfl, rfl⟩

/-- Evaluate the statement chosen by the call tree on this frame. -/
def CallTree.receipt (cr : Frame.Running) : CallTree → Option (Bytes × List Log)
  | .node _ stmt _ => (stmt cr).bind fun p => p.1.receipt p.2 cr.state.substate.logs

theorem CallTree.published {cr : Frame.Running} {t : CallTree} {out : Bytes} {logs : List Log}
    (pub : t.receipt cr = some (out, logs)) {r : Res} (hr : t.res cr = some r)
    (rf gl : Nat) :
    (SysEnd.finished rf out).Rest r ∧ (RootEnd.finished gl rf logs).Rest r := by
  cases t with
  | node idx stmt kids =>
    rw [CallTree.receipt] at pub
    rw [CallTree.res_node] at hr
    cases st : stmt cr with
    | none => rw [st] at hr; cases hr
    | some pair =>
      obtain ⟨tree, env⟩ := pair
      rw [st] at hr pub
      obtain rfl := Option.some.inj hr
      constructor
      · intro o s h
        exact (tree.receipt_sound (CallTree.sub kids) env (strip cr.state) pub h).1
      · intro o s h
        exact (tree.receipt_sound (CallTree.sub kids) env (strip cr.state) pub h).2

#assert_std_axioms Tree.receipt_sound CallTree.published
end Dreggference.Evm.Sym
