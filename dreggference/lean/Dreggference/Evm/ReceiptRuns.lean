-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ReceiptPath

namespace Dreggference.Evm
open Jaune BlockLog StateTrie Sym SysStmt TxTreeStmt TxEnvelope
set_option autoImplicit false

/-- A reader regression. Two calls reuse the same observation index.
A failed call between them still consumes its own empty row. Local
events keep their places and the final range supplies the return. -/
theorem Sym.Tree.receipt_order (env : Env) (mem : Mem) (off len : Expr) (a b c : Log) :
    let args := List.replicate 7 (Expr.lit 0)
    let t := Tree.log [] .nil (.call .call args (.lit 0) .nil 1 0
      (.call .call args (.lit 0) .nil 2 0 (.logR [] mem off len
        (.callR .call args (.lit 0) mem 1 (.retR mem off len)))))
    t.readReceipt env [[a, b], [], [c]] [] =
      (Mem.range env mem off len, [⟨env.ctx.recipient, [], []⟩, a, b,
        ⟨env.ctx.recipient, [], Mem.range env mem off len⟩, c]) := by
  rfl

#assert_std_axioms Sym.Tree.receipt_order

namespace Sym.KeyTree

variable {K : KeyTree} {cr : Frame.Running} {ctx : CallContext} {O : State} {r : Res}

/-- Once the statement applies, the fixed call context and key supply
the return bytes on *every* replay. -/
theorem returnBytes_of_context (hctx : cr.context = reCtx O ctx)
    (hr : K.toCall.res cr = some r) :
    K.returnBytes cr = (K.localReceipt ctx).map Prod.fst := by
  rw [KeyTree.toCall_res] at hr
  obtain ⟨⟨t, env⟩, hs, _⟩ := Option.map_eq_some_iff.mp hr
  rw [localReceipt_of_stmt hctx hs, KeyTree.returnBytes, hs]
  rfl

/-- Supply only the per-call rows on the replay. The local logs, their
order and the placement of the children come from the static key. -/
theorem logInputs_of_context (hctx : cr.context = reCtx O ctx) {d : LogInputs}
    (layout : (K.localReceipt ctx).map Prod.snd = some d.events)
    (rows : (K.logInputs cr).map LogInputs.rows = some d.rows) :
    K.logInputs cr = some d := by
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp rows
  rw [he]
  cases K with
  | node k kids =>
    rw [KeyTree.logInputs] at he
    obtain ⟨⟨t, env⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [localReceipt_of_stmt (K := .node k kids) hctx hs, Option.map_some] at layout
    obtain ⟨es, rs⟩ := d
    have ev : t.events env = es := Option.some.inj layout
    dsimp only at eq ⊢
    rw [ev, eq]

/-- Find the child selected by the call record. Repeated indices use
the first matching key, exactly as in `CallTree.resAt`. -/
private theorem linked_result {ks : List KeyTree} {i : Nat}
    (hl : LinkedAt ks i cr) (hr : CallTree.resAt (toCalls ks) i cr = some r) :
    ∃ k ∈ ks, k.call = i ∧ k.Linked cr ∧ k.toCall.res cr = some r := by
  induction ks with
  | nil => cases hl
  | cons k ks ih =>
    simp only [LinkedAt] at hl
    simp only [toCalls, CallTree.resAt, idx_toCall] at hr
    by_cases h : k.call = i
    · rw [if_pos h] at hl hr
      exact ⟨k, List.mem_cons_self .., h, hl.2, hr⟩
    · rw [if_neg h] at hl hr
      obtain ⟨j, mem, hj⟩ := ih hl hr
      exact ⟨j, List.mem_cons_of_mem _ mem, hj⟩

/-- A spawned code child's contribution at its caller's resume point,
at any depth. Failed children contribute nothing. On success the caller
gets the selected key's return bytes and appends that key's interleaving
of local logs with the next generation of call rows. -/
theorem resume_receipt {ks : List KeyTree} {i : Nat} {child : Frame} {p : Pending}
    {result : Frame.Result} {s : Frame.State}
    (hp : Priced child.message.context.block.rules) (hk : child.message.kind = .call)
    (hen : enter child = .run cr) (hl : LinkedAt ks i cr)
    (hx : CallTree.sub (toCalls ks) i child = some (.ok result))
    (resume : resumeCaller child.message.context.block.rules child p (.ok result) = .ok s) :
    (result.failed = true ∧ s.substate.logs = child.checkpoint.substate.logs) ∨
    (result.failed = false ∧ ∃ k ∈ ks, k.call = i ∧ ∃ d : LogInputs,
      k.logInputs cr = some d ∧
      k.localReceipt (reCtx ∅ cr.context) = some (result.output, d.events) ∧
      s.substate.logs = child.checkpoint.substate.logs ++ (cr.state.substate.logs ++ d.logs)) := by
  rw [resumeCaller_logs hp.stateGas resume]
  simp only [CallTree.sub, hen] at hx
  obtain ⟨rr, hr, hs⟩ := Option.bind_eq_some_iff.mp hx
  cases rr with
  | fault | off => cases hs
  | reverted out e =>
    simp only [Res.settled, Jaune.settle, Option.some.injEq, Except.ok.injEq] at hs
    subst result
    exact .inl ⟨rfl, List.append_nil _⟩
  | halted v =>
    cases hs
    exact .inl ⟨rfl, List.append_nil _⟩
  | finished out e =>
    obtain ⟨k, mem, idx, link, run⟩ := linked_result hl hr
    have price : Priced cr.context.block.rules := by rw [(enter_run hen).2.1]; exact hp
    have eq := KeyTree.receipt_of_finished price link run
    rw [k.readReceipt_parts] at eq
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨d, hd, pair⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, logs⟩ := Prod.mk.inj pair
    have localEq : k.localReceipt cr.context = some (o, d.events) := by
      cases k with
      | node key kids =>
        rw [KeyTree.logInputs] at hd
        obtain ⟨⟨t, env⟩, hst, rfl⟩ := Option.map_eq_some_iff.mp hd
        rw [KeyTree.returnBytes, KeyTree.stmt, hst] at ho
        rw [KeyTree.localReceipt, KeyFrame.receiptPath_of_stmt hst]
        exact congrArg some (Prod.ext (Option.some.inj ho) rfl)
    simp only [Res.settled, Jaune.settle, hk, Option.some.injEq, Except.ok.injEq] at hs
    subst result
    refine .inr ⟨rfl, k, mem, idx, d, hd, ?_, ?_⟩
    · rw [localReceipt_reCtx]; exact localEq
    · rw [logs]
      simp only [Frame.Result.ofSuccess, committedLogs]
      unfold Frame.State.recordTouch
      split <;> rfl

#assert_std_axioms returnBytes_of_context logInputs_of_context resume_receipt
end Sym.KeyTree

/-- A system contract's return is checked once on the key, with an empty
original state. No check of its return or its children is left in the
quantifier over replay states. -/
theorem SysStmt.keyTree_sysRuns_of_receipt {block : BlockContext} {target : Address}
    {code : ByteArray} {data : Bytes} {evs : List Acc} {o : SysEnd}
    (hp : Priced block.rules) (K : KeyTree) (hacc : K.Accepted) (hend : o.checkEnd K.gw.fend = true)
    (pub : match o with
      | .finished _ out => (K.localReceipt (sysRunning block ∅ target code data).context).map Prod.fst = some out
      | .failed => True)
    (hw : ∀ st : State, ∃ w', Acc.wsteps (warmOf (sysRunning block st target code data).state.substate) evs = some w')
    (hdet : ∀ st : State, ¬ Clash ([] :: K.codes (sysRunning block st target code data)) →
      st.getCode target = code → ∀ g, Acc.steps (view st) evs = some g →
      let cr := sysRunning block st target code data
      K.checkLinks cr = true ∧ K.acc cr = some evs) :
    SysRuns block target code data evs o (fun st => [] :: K.codes (sysRunning block st target code data)) := by
  refine keyTree_sysRuns hp K hacc ((SysEnd.checkEnd_iff _ _).mp hend) hw ?_
  intro st hc hcode g hs
  obtain ⟨hl, ha⟩ := hdet st hc hcode g hs
  have hl := (K.checkLinks_sound _ hl).2
  refine ⟨hl, ha, fun r hr => ?_⟩
  cases o with
  | failed => trivial
  | finished rf out =>
    have hctx : (sysRunning block st target code data).context =
        reCtx st (sysRunning block ∅ target code data).context := by
      simp only [sysRunning, sysFrame, Frame.entered, TopLevel.systemInput, hp.stateGas]; rfl
    exact KeyTree.sys_rest hp hl ((KeyTree.returnBytes_of_context hctx hr).trans pub) hr rf

/-- Supply the path's LOGs and call positions, and the per-call rows on
replay. The result's logs are computed by interleaving them. The caller
still checks the same child rows on every replay, along with links and
accesses. `KeyTree.resume_receipt` gives the source of each running
child's row. -/
theorem TxTreeStmt.keyTree_rootRuns_of_receipt {block : BlockContext} {tx : Jaune.Transaction}
    {t : Address} {code : ByteArray} {A : Transaction.Admitted → Prop} {evs : List Acc}
    (hp : Priced block.rules) (hts : block.rules.settlement.touchedSweep = false)
    (K : KeyTree) (hacc : K.Accepted) {gl rf : Nat} (d : LogInputs)
    (hend : (RootEnd.finished gl rf d.logs).checkEnd K.gw.fend = true)
    (layout : ∀ a, A a →
      (K.localReceipt { context block ∅ a tx t with code }).map Prod.snd = some d.events)
    (hw : ∀ a, A a → ∃ w', Acc.wsteps (txWarm block a tx t) evs = some w')
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted),
      ¬ Clash ([] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      let cr : Frame.Running := ⟨0, context block st a tx t, entryState block st a tx t⟩
      K.checkLinks cr = true ∧ K.acc cr = some evs ∧ (K.logInputs cr).map LogInputs.rows = some d.rows) :
    RootRuns block tx t code A evs (.finished gl rf d.logs)
      (fun st a => [] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) := by
  refine keyTree_rootRuns hp hts K hacc ((RootEnd.checkEnd_iff _ _).mp hend) hw ?_
  intro st bout idx a hc hadm hA hcode g hs
  obtain ⟨hl, ha, rows⟩ := hdet st bout idx a hc hadm hA hcode g hs
  have hl := (K.checkLinks_sound _ hl).2
  have hctx : context block st a tx t = reCtx st { context block ∅ a tx t with code } := by
    simp only [context, reCtx, hcode]
  have pub := KeyTree.logInputs_of_context hctx (layout a hA) rows
  exact ⟨hl, ha, fun _ hr => KeyTree.root_rest hp hl pub rfl hr gl rf⟩

/-- **A pre-execution system call whose contract runs as a call tree inhabits `OpStmt`**, its return
read off the key: `sysTreeStmt` with `keyTree_sysRuns_of_receipt` for its frame. Who discharges the
hypotheses: `pub` a computation on the key; the rest as in `SysStmt.sysTreeStmt`. -/
noncomputable def SysStmt.sysTreeStmt_of_receipt {X : Address → Prop} {block : BlockContext} (target : Address)
    (dataE : Except TransitionError Bytes) (index : Nat) (data : Bytes) (code : ByteArray) (T : AcctW)
    (evs : List Acc) (o : SysEnd) (reads writes : List (Key × Val)) (Q : BlockOutput → Prop) (K : KeyTree)
    (hp : Priced block.rules) (hdata : dataE = .ok data) (hpre : ¬ block.rules.isPrecompile target)
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hacc : K.Accepted) (hend : o.checkEnd K.gw.fend = true)
    (pub : match o with
      | .finished _ out => (K.localReceipt (sysRunning block ∅ target code data).context).map Prod.fst = some out
      | .failed => True)
    (hw : ∀ st : State, ∃ w', Acc.wsteps (warmOf (sysRunning block st target code data).state.substate) evs = some w')
    (hdet : ∀ st : State, ¬ Clash ([] :: K.codes (sysRunning block st target code data)) →
      st.getCode target = code → ∀ g, Acc.steps (view st) evs = some g →
      let cr := sysRunning block st target code data
      K.checkLinks cr = true ∧ K.acc cr = some evs)
    (hnet : Acc.net (sysAcc target T evs o) = some (reads, writes))
    (hQ : ∀ o b, Q o → Q { o with blockAccessListBuilder := b }) :
    OpStmt X block (.systemCall target dataE index) :=
  sysStmt target dataE index data code T evs o (fun st => [] :: K.codes (sysRunning block st target code data))
    reads writes Q hp.stateGas hdata hpre hdel hTc
    (keyTree_sysRuns_of_receipt hp K hacc hend pub hw hdet) hnet hQ

/-- **A finished transaction whose code runs as a call tree inhabits `TxStmt`**, its logs read off
the root key and one row of logs per call: `treeStmt` with `keyTree_rootRuns_of_receipt` for its
frame. A reverted or halted transaction has no logs to state, and `treeStmt` serves it. Who
discharges the hypotheses: `layout` a computation on the key; the rows of `hdet` are the calls'
committed logs on each replay (`KeyTree.resume_receipt` gives a running child's from its own key);
the rest as in `TxTreeStmt.treeStmt`. -/
noncomputable def TxTreeStmt.treeStmt_of_receipt {X : Address → Prop} {block : BlockContext}
    {tx : Jaune.Transaction} (snd t : Address)
    (code : ByteArray) (m : OutW) (p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (gl rf : Nat) (d : LogInputs)
    (A : Transaction.Admitted → Prop) (reads writes : List (Key × Val)) (D' : Bytes) (K : KeyTree)
    (hp : Priced block.rules) (hts : block.rules.settlement.touchedSweep = false) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : code.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hacc : K.Accepted) (hend : (RootEnd.finished gl rf d.logs).checkEnd K.gw.fend = true)
    (layout : ∀ a : Transaction.Admitted, a.sender = snd →
      (K.localReceipt { context block ∅ a tx t with code }).map Prod.snd = some d.events)
    (hw : ∀ a : Transaction.Admitted, a.sender = snd → ∃ w', Acc.wsteps (txWarm block a tx t) evs = some w')
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted),
      ¬ Clash ([] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      let cr : Frame.Running := ⟨0, context block st a tx t, entryState block st a tx t⟩
      K.checkLinks cr = true ∧ K.acc cr = some evs ∧ (K.logInputs cr).map LogInputs.rows = some d.rows)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs (.finished gl rf d.logs)) = some (reads, writes))
    (hSf : credit Sf ((RootEnd.finished gl rf d.logs).left block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf ((RootEnd.finished gl rf d.logs).used block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf d.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootStmt snd t code m p S T Sf Cf evs (.finished gl rf d.logs) (fun a => A a ∧ a.sender = snd)
    (fun st a => [] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) reads writes D' hp.stateGas
    hto hauth hpre hne hdel hTc
    (fun st bout hc hm hS => (hadmit st bout hc hm hS).elim fun a ⟨h1, h2, h3, h4⟩ => ⟨a, h1, h2, h3, h4, h2⟩)
    (keyTree_rootRuns_of_receipt hp hts K hacc d hend (fun a hA => layout a hA.2) (fun a hA => hw a hA.2)
      (fun st bout index a hc hadm hA => hdet st bout index a hc hadm hA.1)) hnet hSf hCf hdep

#assert_std_axioms SysStmt.keyTree_sysRuns_of_receipt TxTreeStmt.keyTree_rootRuns_of_receipt
  SysStmt.sysTreeStmt_of_receipt TxTreeStmt.treeStmt_of_receipt
end Dreggference.Evm
