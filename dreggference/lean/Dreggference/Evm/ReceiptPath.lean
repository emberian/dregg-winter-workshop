-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallReceipt
import Dreggference.Evm.CallTreeSwap

/-! # System and transaction endings from call receipts

The output of a successful frame depends only on its selected path
and environment. Its log stream also needs one row per call occurrence.
The path gives the positions, including both fixed and ranged LOGs.
A child supplies its whole committed stream at that position. The key and
context fix the local events, even when the original state varies. -/
namespace Dreggference.Evm
open Jaune BlockLog StateTrie Sym SysStmt TxTreeStmt TxEnvelope
set_option autoImplicit false

namespace Sym

/-- A local event, or a slot for the next child's committed logs. -/
def Tree.events (env : Env) : Tree → List (Option Log)
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .sload _ k
  | .sstore _ _ k | .guard _ _ k | .eff _ _ _ k | .extcopy _ _ _ k => k.events env
  | .log ts d k => some ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩ :: k.events env
  | .logR ts m x l k =>
    some ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env m x l⟩ :: k.events env
  | .call _ _ _ _ _ _ k | .callR _ _ _ _ _ k => none :: k.events env
  | .branch c nz z => if c.eval env = 0 then z.events env else nz.events env
  | _ => []

def composeLogs : List (Option Log) → List (List Log) → List Log
  | [], _ => []
  | some l :: es, rows => l :: composeLogs es rows
  | none :: es, rows => rows.headD [] ++ composeLogs es rows.tail

/-- Changing the earlier logs or any child's logs cannot change a return
byte. In particular a system request needs no receipt rows. -/
theorem Tree.readReceipt_parts (env : Env) (t : Tree) (rows : List (List Log)) (ls : List Log) :
    t.readReceipt env rows ls =
      ((t.readReceipt env [] []).1, ls ++ composeLogs (t.events env) rows) := by
  induction t generalizing rows ls <;> simp only [Tree.readReceipt, Tree.events]
  case branch c nz z ih₁ ih₂ =>
    split
    · exact ih₂ _ _
    · exact ih₁ _ _
  case call _ _ _ _ _ _ k ih | callR _ _ _ _ _ k ih =>
    simp only [List.tail_nil, List.headD_nil, List.append_nil, composeLogs]
    rw [ih rows.tail, List.append_assoc]
  case log _ _ k ih | logR _ _ _ _ k ih =>
    rw [ih rows, ih [] (_ ++ [_])]
    simp only [composeLogs, List.append_assoc, List.cons_append, List.nil_append]
  all_goals solve | apply_assumption | simp [composeLogs]

/-- Both inputs are finite. Only the child rows require following the
calls from their entry states. -/
structure LogInputs where
  events : List (Option Log)
  rows : List (List Log)

def LogInputs.logs (d : LogInputs) : List Log := composeLogs d.events d.rows

noncomputable def KeyTree.logInputs (cr : Frame.Running) : KeyTree → Option LogInputs
  | .node k kids => (k.stmt cr).map fun (t, env) =>
    ⟨t.events env, t.childRows (CallTree.sub (KeyTree.toCalls kids)) env (strip cr.state)⟩

noncomputable def KeyTree.returnBytes (K : KeyTree) (cr : Frame.Running) : Option Bytes :=
  (K.stmt cr).map fun (t, env) => (t.readReceipt env [] []).1

theorem KeyTree.readReceipt_parts (K : KeyTree) (cr : Frame.Running) :
    K.readReceipt cr = (K.returnBytes cr).bind fun out =>
      (K.logInputs cr).map fun d => (out, cr.state.substate.logs ++ d.logs) := by
  cases K with
  | node k kids =>
    simp only [KeyTree.readReceipt, KeyTree.returnBytes, KeyTree.stmt, KeyTree.logInputs]
    cases k.stmt cr with
    | none => rfl
    | some p =>
      obtain ⟨t, env⟩ := p
      exact congrArg some (t.readReceipt_parts env _ _)

variable {K : KeyTree} {cr : Frame.Running} {r : Res}

/-- The path's return, independent of every child's log stream. -/
theorem KeyTree.sys_rest (hp : Priced cr.context.block.rules) (hl : K.Linked cr)
    {out : Bytes} (pub : K.returnBytes cr = some out) (hr : K.toCall.res cr = some r)
    (rf : Nat) : (SysEnd.finished rf out).Rest r := by
  intro o s h
  have eq := KeyTree.receipt_of_finished hp hl (h ▸ hr)
  rw [K.readReceipt_parts, pub, Option.bind_some] at eq
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp eq
  exact (Prod.mk.inj he).1.symm

/-- The receipt of a transaction starts with an empty log stream. -/
theorem KeyTree.root_rest (hp : Priced cr.context.block.rules) (hl : K.Linked cr)
    {d : LogInputs} (pub : K.logInputs cr = some d) (start : cr.state.substate.logs = [])
    (hr : K.toCall.res cr = some r) (gl rf : Nat) :
    (RootEnd.finished gl rf d.logs).Rest r := by
  intro o s h
  have eq := KeyTree.receipt_of_finished hp hl (h ▸ hr)
  rw [K.readReceipt_parts, pub, start] at eq
  obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp eq
  exact (Prod.mk.inj (Option.some.inj he)).2.symm

#assert_std_axioms Tree.readReceipt_parts KeyTree.readReceipt_parts KeyTree.sys_rest KeyTree.root_rest

/-! ## Computing the local part without a world -/

theorem Env.withDefs_reCtx (env : Env) (O : State) (defs : List (Nat × Expr)) :
    ({ env with ctx := reCtx O env.ctx } : Env).withDefs defs =
      { env.withDefs defs with ctx := reCtx O env.ctx } := by
  induction defs generalizing env with
  | nil => rfl
  | cons p ds ih =>
    obtain ⟨i, e⟩ := p
    simp only [Env.withDefs, Expr.eval_reCtx]
    exact ih { env with obs := fun j => if j = i then e.eval env else env.obs j }

theorem Tree.events_reCtx (env : Env) (O : State) (t : Tree) :
    t.events { env with ctx := reCtx O env.ctx } = t.events env := by
  induction t <;> simp_all only [Tree.events, Expr.eval_reCtx, Data.bytes_reCtx,
    Mem.range, Mem.byte_reCtx] <;> rfl

theorem Tree.readReceipt_reCtx (env : Env) (O : State) (t : Tree) (rows : List (List Log)) (ls : List Log) :
    t.readReceipt { env with ctx := reCtx O env.ctx } rows ls = t.readReceipt env rows ls := by
  induction t generalizing rows ls <;> simp_all only [Tree.readReceipt, Expr.eval_reCtx,
    Data.bytes_reCtx, Mem.range, Mem.byte_reCtx] <;> rfl

/-- Reconstruct the path and its evaluation environment using only
the frame key's words and a caller-supplied context. No admission,
state lookup or execution is involved. -/
def KeyFrame.receiptPath (k : KeyFrame) (ctx : CallContext) : Option (Tree × Env) :=
  match k.key with
  | .path sh pubIo => (pathPlan k.feats k.code sh).map fun p =>
    let env : Env := { ctx, store := recStore p.spec pubIo, obs := k.obs, rd := k.rd }
    (p.path, { env.withDefs p.spec.defs with gas := k.gw.gas })
  | .segs stages => (Seg.chainTree k.feats k.code stages).map fun t =>
    (t, { ctx, store := fun _ => 0, obs := k.obs, rd := k.rd, mem := k.mem, msize := k.msize,
          gas := k.gw.gas })

theorem KeyFrame.receiptPath_of_stmt {k : KeyFrame} {t : Tree} {env : Env}
    (hs : k.stmt cr = some (t, env)) : k.receiptPath cr.context = some (t, env) := by
  unfold KeyFrame.stmt at hs
  split at hs
  · obtain ⟨⟨tree, e⟩, h, he⟩ := Option.map_eq_some_iff.mp hs
    rw [← he]
    unfold KeyFrame.receiptPath
    cases key : k.key with
    | path sh pubIo =>
      dsimp only
      rw [key] at h
      change keyStmt _ _ _ _ _ _ cr = some (tree, e) at h
      unfold keyStmt at h
      split at h
      · cases h
      · rename_i p hp
        dsimp only at h
        split at h
        · cases h; rw [hp]; rfl
        · cases h
    | segs stages =>
      dsimp only
      rw [key] at h
      change Seg.segStmt _ _ _ _ _ _ _ _ cr = some (tree, e) at h
      unfold Seg.segStmt at h
      split at h
      · rename_i s rest t' ht
        dsimp only at h
        split at h
        · cases h; rw [ht]; rfl
        · cases h
      · cases h
  · cases hs

def KeyTree.localReceipt (ctx : CallContext) : KeyTree → Option (Bytes × List (Option Log))
  | .node k _ => (k.receiptPath ctx).map fun (t, env) =>
      ((t.readReceipt env [] []).1, t.events env)

theorem KeyTree.localReceipt_reCtx (K : KeyTree) (ctx : CallContext) (O : State) :
    K.localReceipt (reCtx O ctx) = K.localReceipt ctx := by
  have aux (env : Env) (t : Tree) :
      let e : Env := {env with ctx := reCtx O env.ctx}
      some ((t.readReceipt e [] []).1, t.events e) =
        some ((t.readReceipt env [] []).1, t.events env) := by
    dsimp only
    rw [t.readReceipt_reCtx env O, t.events_reCtx env O]
  cases K with
  | node k kids =>
    simp only [KeyTree.localReceipt, KeyFrame.receiptPath]
    cases hk : k.key with
    | path sh pubIo =>
      dsimp only
      cases pathPlan k.feats k.code sh with
      | none => rfl
      | some p =>
        let e : Env := {ctx, store := recStore p.spec pubIo, obs := k.obs, rd := k.rd}
        let f : Env := {e.withDefs p.spec.defs with gas := k.gw.gas}
        have he : ({e with ctx := reCtx O ctx} : Env).withDefs p.spec.defs =
            {e.withDefs p.spec.defs with ctx := reCtx O f.ctx} := by
          have eq : f.ctx = ctx := (Env.withDefs_ctx e p.spec.defs).1
          rw [eq]; exact Env.withDefs_reCtx e O _
        dsimp only [Option.map_some]
        simp only [e, f] at he
        rw [he]
        exact aux f p.path
    | segs stages =>
      dsimp only
      cases Seg.chainTree k.feats k.code stages with
      | none => rfl
      | some t =>
        let e : Env :=
          { ctx, store := fun _ => 0, obs := k.obs, rd := k.rd, mem := k.mem, msize := k.msize, gas := k.gw.gas }
        exact aux e t

theorem KeyTree.localReceipt_of_stmt {t : Tree} {env : Env} {ctx : CallContext} {O : State}
    (hctx : cr.context = reCtx O ctx) (hs : K.stmt cr = some (t, env)) :
    K.localReceipt ctx = some ((t.readReceipt env [] []).1, t.events env) := by
  rw [← K.localReceipt_reCtx ctx O, ← hctx]
  cases K with
  | node k kids =>
    rw [KeyTree.localReceipt, KeyFrame.receiptPath_of_stmt (k := k) hs]
    rfl

#assert_std_axioms KeyFrame.receiptPath_of_stmt KeyTree.localReceipt_reCtx KeyTree.localReceipt_of_stmt
end Sym
end Dreggference.Evm
