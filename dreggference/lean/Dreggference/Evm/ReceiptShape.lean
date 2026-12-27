-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ReceiptRuns

/-! # A receipt from just the keys and the tree of call contexts

Record one slot per call occurrence, in order. Only a successful child
that entered the interpreter needs a subtree. Its slot names its index
and context with the original state erased. No slot contains return
bytes, a final state, or a log. The receiver reconstructs every local
LOG and inserts each child's stream at its call site, recursively.

The projection here follows a linked execution. Proving agreement of
links, accesses and the projected contexts across all replay states
is separate from deriving the receipt for those inputs. -/
namespace Dreggference.Evm
open Jaune BlockLog StateTrie Sym TxTreeStmt TxEnvelope
set_option autoImplicit false

namespace Sym

/-- The caller either has a silent slot or invokes the selected code
with a context and an ordered list of slots of its own. -/
inductive ReceiptSlot where
  | quiet
  | code (i : Nat) (ctx : CallContext) (children : List ReceiptSlot)

def ReceiptSlot.read (atCall : Nat → CallContext → List ReceiptSlot → List Log) :
    ReceiptSlot → List Log
  | .quiet => []
  | .code i ctx cs => atCall i ctx cs

def receiptSlot (children : Nat → Frame.Running → List ReceiptSlot)
    (i : Nat) (child : Frame) (r : Frame.Result) : ReceiptSlot :=
  if r.failed then .quiet else
    match enter child with
    | .done _ => .quiet
    | .run cr => .code i (reCtx ∅ cr.context) (children i cr)

mutual
/-- Project the calls, keeping only the inputs used by the receipt. -/
noncomputable def KeyTree.slots : KeyTree → Frame.Running → List ReceiptSlot
  | .node k kids, cr =>
    match k.stmt cr with
    | none => []
    | some (t, env) =>
      t.rowsWith .quiet (receiptSlot (fun i c => KeyTree.slotsAt kids i c))
        (CallTree.sub (KeyTree.toCalls kids)) env (strip cr.state)

noncomputable def KeyTree.slotsAt : List KeyTree → Nat → Frame.Running → List ReceiptSlot
  | [], _, _ => []
  | k :: ks, i, cr => if k.call = i then k.slots cr else slotsAt ks i cr
end

mutual
/-- Read the logs with no machine states or child results. -/
def KeyTree.receiptLogs : KeyTree → CallContext → List ReceiptSlot → List Log
  | .node k kids, ctx, cs =>
    match (KeyTree.node k kids).localReceipt ctx with
    | none => []
    | some (_, events) => composeLogs events
        (cs.map (ReceiptSlot.read (fun i c xs => KeyTree.receiptLogsAt kids i c xs)))

def KeyTree.receiptLogsAt : List KeyTree → Nat → CallContext → List ReceiptSlot → List Log
  | [], _, _, _ => []
  | k :: ks, i, ctx, cs =>
    if k.call = i then k.receiptLogs ctx cs else receiptLogsAt ks i ctx cs
end

/-! ## Every reached call supplies exactly one slot -/

section
variable {subOk : Nat → Frame → Prop} {sub : Nat → Frame → Option (Except Fault Frame.Result)}
  {wd : Words} {env : Env} {row : Nat → Frame → Frame.Result → ReceiptSlot}
  {read : Nat → CallContext → List ReceiptSlot → List Log}
  {out : Bytes} {s : Frame.State}

private theorem slots_call (hp : Priced env.ctx.block.rules)
    (hsub : ∀ (i : Nat) (child : Frame) (r : Frame.Result), child.message.kind = .call →
      child.message.context.block = env.ctx.block → subOk i child → sub i child = some (.ok r) →
      (row i child r).read read = committedLogs r)
    {k : Tree} {i : Nat} {b : Frame.State} {o : MessageOp.Outcome} {cond : Frame.State → Prop}
    [DecidablePred cond]
    (ih : ∀ e, k.Linked subOk sub wd env e → k.runWith sub env e = .finished out s →
      let cs := k.rowsWith .quiet row sub env e
      cs.map (ReceiptSlot.read read) = k.childRows sub env e ∧
      cs.length = ((k.events env).filter Option.isNone).length)
    (hl : match (generalizing := false) o with
      | .done (.error _) => True
      | .done (.ok s) => cond s ∧ k.Linked subOk sub wd env (strip s)
      | .spawn child p => subOk i child ∧ XferOk child.message (wd.caller i) (wd.callee i) ∧
          ∀ x, sub i child = some x → (∃ r, x = .ok r) ∧
            ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → cond s ∧ k.Linked subOk sub wd env (strip s))
    (hpost : CallPost b o) (hctx : ∀ child p, o = .spawn child p → child.message.context.block = env.ctx.block)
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
    let cs := callRowWith .quiet row env.ctx.block.rules sub i (k.rowsWith .quiet row sub env) o
    cs.map (ReceiptSlot.read read) = callRowWith [] (fun _ _ r => committedLogs r)
        env.ctx.block.rules sub i (k.childRows sub env) o ∧
      cs.length = ((k.events env).filter Option.isNone).length + 1 := by
  rcases o with (⟨_, s0⟩ | s0) | ⟨child, p⟩ <;> dsimp only [CallPost, callRowWith] at hl hpost h ⊢
  · cases h
  · rw [ite_eq_left hl.1] at h
    obtain ⟨eq, len⟩ := ih _ hl.2 h
    exact ⟨congrArg (List.cons []) eq, congrArg Nat.succ len⟩
  · obtain ⟨ok, _, hres⟩ := hl
    cases hx : sub i child with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      obtain ⟨⟨r, rfl⟩, after⟩ := hres _ hx
      dsimp only at h
      cases hr : resumeCaller env.ctx.block.rules child p (.ok r) with
      | error o =>
        rw [hr] at h
        dsimp only at h
        have bad := Res.kind_of_resume hp.stateGas hr
        rw [h] at bad
        cases bad
      | ok st =>
        rw [hr] at h
        obtain ⟨hc, hk⟩ := after st hr
        dsimp only at h
        rw [ite_eq_left hc] at h
        obtain ⟨eq, len⟩ := ih _ hk h
        simp only [hr, List.map_cons, List.length_cons, hsub i child r hpost.2 (hctx child p rfl) ok hx]
        exact ⟨congrArg (List.cons _) eq, congrArg Nat.succ len⟩

private theorem slots_tree (hp : Priced env.ctx.block.rules)
    (hsub : ∀ (i : Nat) (child : Frame) (r : Frame.Result), child.message.kind = .call →
      child.message.context.block = env.ctx.block → subOk i child → sub i child = some (.ok r) →
      (row i child r).read read = committedLogs r)
    (t : Tree) (e : Frame.State) (hm : t.metered = true) (hl : t.Linked subOk sub wd env e)
    (h : t.runWith sub env e = .finished out s) :
    let cs := t.rowsWith .quiet row sub env e
    cs.map (ReceiptSlot.read read) = t.childRows sub env e ∧
      cs.length = ((t.events env).filter Option.isNone).length := by
  induction t generalizing e <;>
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hm <;>
    simp only [Tree.runWith] at h <;> simp only [Tree.rowsWith, Tree.childRows, Tree.events]
  case charge n k ih | grow _ _ _ k ih | growR _ _ _ _ _ _ k ih =>
    split at h
    · rename_i hn; exact ih _ hm (hl hn) h
    · cases h
  case guard _ _ k ih =>
    split at h
    · exact ih _ hm hl.2 h
    · cases h
  case log _ _ k ih | logR _ _ _ _ k ih =>
    split at h
    · cases h
    · rename_i hn; exact ih _ hm (hl (by simpa using hn)) h
  case branch c nz z ih₁ ih₂ =>
    simp only [Tree.Linked] at hl
    split at h
    · rename_i hz; simp only [ite_eq_left hz] at hl ⊢; exact ih₂ _ hm.2 hl h
    · rename_i hn; simp only [ite_eq_right hn] at hl ⊢; exact ih₁ _ hm.1 hl h
  case sload _ k ih | sstore _ _ k ih =>
    split at h
    · rename_i e' he; rw [he]; exact ih e' hm (hl e' he) h
    · cases h
  case eff _ _ _ k ih =>
    split at h
    · cases h
    · rename_i e' vs he
      split at h
      · rw [he]; exact ih e' hm.2 (hl.2 _ _ he).2 h
      · cases h
  case extcopy _ _ _ k ih =>
    split at h
    · cases h
    · rename_i st hs
      split at h
      · rw [hs]; exact ih (strip st) hm.2 (hl st hs).2 h
      · cases h
  case call op args _ _ i _ k ih | callR op args _ _ i k ih =>
    obtain ⟨⟨_, har⟩, _, links⟩ := hl
    exact slots_call hp hsub (fun e => ih e hm.2) links
      (step_callPost hp.stateGas har _) (fun _ _ h => (MessageOp.step_spawn_context h).1) h
  all_goals exact ⟨rfl, rfl⟩
end

/-! ## The contribution of an entered child -/

private theorem start_logs {f : Frame} (hp : Priced f.message.context.block.rules) :
    f.startState.substate.logs = [] := by
  change f.message.transferLogs = []
  simp only [Message.transferLogs, hp.stateGas]

private theorem entered_logs {f : Frame} {cr : Frame.Running}
    (hp : Priced f.message.context.block.rules) (h : enter f = .run cr) :
    cr.state.substate.logs = [] := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; exact start_logs hp
    · cases h; exact start_logs hp

private theorem immediate_logs {child : Frame} {r : Frame.Result}
    (hp : Priced child.message.context.block.rules) (hk : child.message.kind = .call)
    (h : enter child = .done (.ok r)) : committedLogs r = [] := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · simp only [Frame.Entry.done.injEq] at h
        unfold runPrecompile Frame.Exit.ofPrecompileResult at h
        split at h
        · simp only [bind, Except.bind, Jaune.settle, hk] at h
          cases h
          simp only [Frame.Result.ofSuccess, committedLogs]
          unfold Frame.State.recordTouch
          split <;> exact start_logs hp
        · split at h <;> simp only [bind, Except.bind, Jaune.settle] at h <;> cases h <;> rfl
      · cases h
    · cases h

private theorem settled_slot {child : Frame} {cr : Frame.Running} {i : Nat}
    {r : Frame.Result} {rr : Res} {children : Nat → Frame.Running → List ReceiptSlot}
    {read : Nat → CallContext → List ReceiptSlot → List Log}
    (hk : child.message.kind = .call) (hen : enter child = .run cr)
    (h : Res.settled child rr = some (.ok r))
    (ih : ∀ out s, rr = .finished out s →
      read i (reCtx ∅ cr.context) (children i cr) = s.substate.logs) :
    (receiptSlot children i child r).read read = committedLogs r := by
  cases rr with
  | finished o s =>
    simp only [Res.settled, Jaune.settle, hk, Option.some.injEq, Except.ok.injEq] at h
    subst r
    simp only [Frame.Result.ofSuccess, receiptSlot, Frame.Result.failed, Bool.false_eq_true,
      ↓reduceIte, hen, ReceiptSlot.read, committedLogs, ih o s rfl]
    unfold Frame.State.recordTouch
    split <;> rfl
  | reverted o s =>
    simp only [Res.settled, Jaune.settle, Option.some.injEq, Except.ok.injEq] at h
    subst r; rfl
  | halted v => cases h; rfl
  | fault | off => cases h

mutual
/-- Each successful linked frame's logs and the number of slots consumed,
including in frames called through the same index more than once. -/
theorem KeyTree.receiptLogs_eq : ∀ (K : KeyTree) (cr : Frame.Running) (out : Bytes) (s : Frame.State),
    Priced cr.context.block.rules → K.Linked cr → K.toCall.res cr = some (.finished out s) →
    s.substate.logs = cr.state.substate.logs ++ K.receiptLogs (reCtx ∅ cr.context) (K.slots cr) ∧
    ∃ events, K.localReceipt (reCtx ∅ cr.context) = some (out, events) ∧
      (K.slots cr).length = (events.filter Option.isNone).length
  | .node k kids, cr, out, s, hp, hl, hr => by
    rw [KeyTree.toCall_res] at hr
    simp only [KeyTree.stmt] at hr
    obtain ⟨⟨t, env⟩, hst, run⟩ := Option.map_eq_some_iff.mp hr
    dsimp only at run
    have price : Priced env.ctx.block.rules := by rw [keyFrame_env hst]; exact hp
    obtain ⟨links, meter, _⟩ := hl t env hst
    have eq := t.readReceipt_run price (strip cr.state) meter.1 run
    rw [Tree.readReceipt_parts] at eq
    obtain ⟨output, logs⟩ := Prod.mk.inj eq
    have pub : (KeyTree.node k kids).localReceipt (reCtx ∅ cr.context) = some (out, t.events env) := by
      rw [KeyTree.localReceipt_reCtx, KeyTree.localReceipt, KeyFrame.receiptPath_of_stmt hst]
      exact congrArg some (congrArg (fun b => (b, t.events env)) output)
    let children := fun i c => KeyTree.slotsAt kids i c
    let read := fun i c xs => KeyTree.receiptLogsAt kids i c xs
    have rows := slots_tree (row := receiptSlot children) (read := read)
      price (sub := CallTree.sub (KeyTree.toCalls kids)) (out := out) (s := s) (wd := k.words) (subOk := fun i child => match enter child with
        | .done _ => True
        | .run c => KeyTree.LinkedAt kids i c)
    have valid : ∀ i (child : Frame) r, child.message.kind = .call →
        child.message.context.block = env.ctx.block →
        (match enter child with | .done _ => True | .run c => KeyTree.LinkedAt kids i c) →
        CallTree.sub (KeyTree.toCalls kids) i child = some (.ok r) →
        (receiptSlot children i child r).read read = committedLogs r := by
      intro i child r hk hb linked hx
      have pc : Priced child.message.context.block.rules := by rw [hb]; exact price
      unfold CallTree.sub at hx
      cases hen : enter child with
      | done x =>
        rw [hen] at hx
        cases hx
        rw [immediate_logs pc hk hen]
        unfold receiptSlot
        rw [hen]
        split <;> rfl
      | run c =>
        rw [hen] at hx linked
        obtain ⟨rr, hrr, hset⟩ := Option.bind_eq_some_iff.mp hx
        refine settled_slot hk hen hset ?_
        intro o st he
        subst rr
        have pc' : Priced c.context.block.rules := by rw [(enter_run hen).2.1]; exact pc
        exact KeyTree.receiptLogsAt_eq kids i c o st pc' linked hrr (entered_logs pc hen)
    obtain ⟨decoded, len⟩ := rows valid t (strip cr.state) meter.1 links run
    rw [KeyTree.slots, hst]
    refine ⟨?_, t.events env, pub, len⟩
    rw [KeyTree.receiptLogs, pub]
    change s.substate.logs = cr.state.substate.logs ++ composeLogs (t.events env)
      ((t.rowsWith .quiet (receiptSlot children) (CallTree.sub (KeyTree.toCalls kids)) env
        (strip cr.state)).map (ReceiptSlot.read read))
    rw [decoded]
    exact logs.symm

theorem KeyTree.receiptLogsAt_eq : ∀ (ks : List KeyTree) (i : Nat) (cr : Frame.Running)
    (out : Bytes) (s : Frame.State), Priced cr.context.block.rules → KeyTree.LinkedAt ks i cr →
    CallTree.resAt (KeyTree.toCalls ks) i cr = some (.finished out s) → cr.state.substate.logs = [] →
    KeyTree.receiptLogsAt ks i (reCtx ∅ cr.context) (KeyTree.slotsAt ks i cr) = s.substate.logs
  | [], _, _, _, _, _, hl, _, _ => hl.elim
  | k :: ks, i, cr, out, s, hp, hl, hr, start => by
    simp only [KeyTree.LinkedAt] at hl
    simp only [KeyTree.toCalls, CallTree.resAt, KeyTree.idx_toCall] at hr
    rw [KeyTree.receiptLogsAt, KeyTree.slotsAt]
    by_cases hi : k.call = i
    · simp only [ite_eq_left hi] at hl hr ⊢
      have eq := (KeyTree.receiptLogs_eq k cr out s hp hl.2 hr).1
      rw [start, List.nil_append] at eq
      exact eq.symm
    · simp only [ite_eq_right hi] at hl hr ⊢
      exact KeyTree.receiptLogsAt_eq ks i cr out s hp hl hr start
end

/-- At a transaction entry the recursive calculation supplies the entire
residual. There is no check of a log row at any depth. -/
theorem KeyTree.root_rest_of_slots {K : KeyTree} {cr : Frame.Running} {r : Res}
    (hp : Priced cr.context.block.rules) (hl : K.Linked cr) (start : cr.state.substate.logs = [])
    (hr : K.toCall.res cr = some r) (gl rf : Nat) :
    (RootEnd.finished gl rf (K.receiptLogs (reCtx ∅ cr.context) (K.slots cr))).Rest r := by
  intro o s h
  have eq := (K.receiptLogs_eq cr o s hp hl (h ▸ hr)).1
  rw [start, List.nil_append] at eq
  exact eq

#assert_std_axioms KeyTree.receiptLogs_eq KeyTree.receiptLogsAt_eq KeyTree.root_rest_of_slots
end Sym

/-- The replay condition compares only the links, accesses, and tree of
entered call contexts with outcome tags. Compare the logs on the key
and projected contexts once per admission. Reverted and halted roots
require neither a log check nor a fixed list of slots. -/
theorem TxTreeStmt.keyTree_rootRuns_of_slots {block : BlockContext} {tx : Jaune.Transaction}
    {t : Address} {code : ByteArray} {A : Transaction.Admitted → Prop} {evs : List Acc}
    (hp : Priced block.rules) (hts : block.rules.settlement.touchedSweep = false)
    (K : KeyTree) (hacc : K.Accepted) {o : RootEnd} (cs : List ReceiptSlot)
    (hend : o.checkEnd K.gw.fend = true)
    (pub : ∀ a, A a → match o with
      | .finished _ _ ls => ls = K.receiptLogs { context block ∅ a tx t with code } cs
      | _ => True)
    (hw : ∀ a, A a → ∃ w', Acc.wsteps (txWarm block a tx t) evs = some w')
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted),
      ¬ Clash ([] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      let cr : Frame.Running := ⟨0, context block st a tx t, entryState block st a tx t⟩
      K.checkLinks cr = true ∧ K.acc cr = some evs ∧
        match o with
        | .finished .. => K.slots cr = cs
        | _ => True) :
    RootRuns block tx t code A evs o
      (fun st a => [] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) := by
  refine keyTree_rootRuns hp hts K hacc ((RootEnd.checkEnd_iff _ _).mp hend) hw ?_
  intro st bout idx a hc hadm hA hcode g hs
  obtain ⟨hl, ha, slots⟩ := hdet st bout idx a hc hadm hA hcode g hs
  have hl := (K.checkLinks_sound _ hl).2
  refine ⟨hl, ha, fun r hr => ?_⟩
  cases o with
  | reverted _ | halted => trivial
  | finished gl rf ls =>
    have hctx : reCtx ∅ (context block st a tx t) = { context block ∅ a tx t with code } := by
      simp only [context, reCtx, hcode]
    have eq : ls = K.receiptLogs { context block ∅ a tx t with code } cs := pub a hA
    have hslots : K.slots ⟨0, context block st a tx t, entryState block st a tx t⟩ = cs := slots
    rw [eq, ← hslots, ← hctx]
    exact KeyTree.root_rest_of_slots hp hl rfl hr gl rf

#assert_std_axioms TxTreeStmt.keyTree_rootRuns_of_slots
end Dreggference.Evm
