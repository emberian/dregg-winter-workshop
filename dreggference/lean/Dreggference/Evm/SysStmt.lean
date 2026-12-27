-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxTreeStmt

/-!
# The block's operations that are not transactions, as block statements

Besides its transactions and withdrawals, a block body (`Body.operations`) runs the
pre-execution system calls (EIP-4788's beacon-roots contract and EIP-2935's history-storage
contract, `.systemCall`), the deposit requests parsed from the receipts (EIP-6110,
`.depositRequests`), one checked call per request contract (EIP-7002's withdrawal requests and
EIP-7251's consolidations, `.requestCall`), and the block access list's build and item limit
(`.buildAccessList`, `.checkAccessListLimit`). This module gives each a `BlockLog.OpStmt`.

**A system call** (`SystemCall.run`) is one top-level frame with no fee, no nonce and no value:
the system address calls the contract with 30,000,000 gas, the contract's code as it stands in the
state. On a fork without state gas, with the contract's code not a delegation designator and the
contract not a precompile, the frame Jaune runs is `sysRunning` (`sys_enter`), and its settled
state is the frame's world when it finished and the state before the call when it reverted or
halted (`sys_finished`, `sys_failed`). On the block's view the call is one list of accesses
(`sysAcc`): the contract's account read (its code hash names the code the frame runs), then the
frame's accesses, kept when it finishes. What the frame does is the hypothesis `SysRuns`, of
`TxTreeStmt.RootRuns`'s form: for every state whose contract has the code and every view the
frame's accesses replay to, Jaune's `Frame.run` of `sysRunning` ends as `SysEnd` says. A frame
circuit or a call tree of path circuits supplies it, as for a transaction's top-level frame: a call
tree's root statement through `keyTree_sysRuns` (`sysTreeStmt`).

* `sysStmt`: a `.systemCall` with its accesses consistent in themselves (`Acc.net`) is an
  `OpStmt` for every predicate `Q` on the block output that the access-list builder's update
  keeps; a reverted or halted system call keeps the state (Jaune does not fail the block).
* `requestStmt`: a `.requestCall` (`SystemCall.runChecked`, with no call data) whose frame
  finishes is an `OpStmt` that appends the request `[type] ++ output` to the block's requests when
  the output is not empty.
* `depositStmt`: `.depositRequests` reads and writes nothing and has no hypothesis: its `pre` is
  the block output's words between operations (`BlockLog.OutW.Holds`), whose deposits the
  transactions' statements carried from their receipts (`BlockLog.run_outW`); its `post` the
  requests with `0x00 ++ deposits` appended.
* `buildStmt`, `limitStmt`: the access-list steps read and write nothing; `limitStmt`'s `pre` is
  the item limit, which holds on every fork without a block access list (`limit_none`).
-/

namespace Dreggference.Evm.SysStmt

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.Sym Dreggference.Evm.StateTrie
open Dreggference.Evm.TxTreeStmt (getCode_of_view)
set_option autoImplicit false

/-! ## The system frame -/

@[simp] theorem sysFrame_block (block : BlockContext) (st : State) (target : Address) (code : ByteArray)
    (data : Bytes) : (sysFrame block st target code data).message.context.block = block := rfl

/-- The world the system frame starts on is the state the call is made on. -/
@[simp] theorem sysRunning_state (block : BlockContext) (st : State) (target : Address) (code : ByteArray)
    (data : Bytes) : (sysRunning block st target code data).state.world.state = st := by
  simp only [sysRunning, sysFrame, Frame.entered, TopLevel.systemInput, Message.initialCheckpoint]

theorem delegated_none {rules : ForkRules} {code : ByteArray} (hdel : ¬ isValidDelegation code) :
    rules.delegatedCodeAddress code = none := by
  simp only [ForkRules.delegatedCodeAddress]
  split
  · unfold getDelegatedCodeAddress
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdel)]
  · rfl

/-- Preparation hands on the system frame unchanged. -/
theorem sys_prepare {block : BlockContext} {st : State} {target : Address} {code : ByteArray} {data : Bytes}
    (hsg : block.rules.stateGas = none) (hdel : ¬ isValidDelegation code) :
    TopLevel.prepare (TopLevel.systemInput block st target code data) =
      .ok (.frame (sysFrame block st target code data).message (sysFrame block st target code data).checkpoint 0) := by
  unfold TopLevel.prepare
  simp only [TopLevel.systemInput, hsg]
  unfold TopLevel.prepareWithoutStateGas TopLevel.applyAuthorizations TopLevel.resolveCodeDelegation
  simp only [List.isEmpty_nil, Bool.or_true, ite_true, bind, Except.bind, delegated_none hdel]
  simp only [sysFrame, TopLevel.systemInput, hsg]

/-- Entry: no value moves, the contract is not a precompile, so the frame runs from
`sysRunning`. -/
theorem sys_enter {block : BlockContext} {st : State} {target : Address} {code : ByteArray} {data : Bytes}
    (hpre : ¬ block.rules.isPrecompile target) :
    enterWith (sysFrame block st target code data) (sysFrame block st target code data).checkpoint =
      .run (sysRunning block st target code data) := by
  unfold enterWith
  simp only [sysFrame, TopLevel.systemInput, Message.transfer, Frame.enteredWorld]
  simp only [Bool.false_eq_true, false_and, ite_false, Bool.not_false, Bool.true_and]
  split
  · rename_i h; exact absurd (of_decide_eq_true h) hpre
  · rfl

/-- `TopLevel.run` of the system input enters `sysRunning`, runs it with `Frame.run` and settles
it. -/
theorem sys_topRun {block : BlockContext} {st : State} {target : Address} {code : ByteArray} {data : Bytes}
    (hsg : block.rules.stateGas = none) (hdel : ¬ isValidDelegation code) (hpre : ¬ block.rules.isPrecompile target) :
    TopLevel.run (TopLevel.systemInput block st target code data) =
      (Frame.run (sysRunning block st target code data) >>= settle (sysFrame block st target code data)).map
        (fun result => .frame (sysFrame block st target code data) 0
          ⟨some (sysRunning block st target code data), result⟩) := by
  unfold TopLevel.run
  rw [sys_prepare hsg hdel]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hf : (⟨(sysFrame block st target code data).message, (sysFrame block st target code data).checkpoint⟩ : Frame) =
      sysFrame block st target code data := rfl
  rw [hf, sys_enter hpre]
  show Except.map _ (Except.map _ (Frame.run (sysRunning block st target code data) >>=
      settle (sysFrame block st target code data))) = Except.map _ (Frame.run (sysRunning block st target code data) >>=
      settle (sysFrame block st target code data))
  cases (Frame.run (sysRunning block st target code data) >>= settle (sysFrame block st target code data)) <;> rfl

/-- How the system frame ends: finished with its refund counter and output, or failed (reverted
or halted). -/
inductive SysEnd where
  | finished (refund : Nat) (out : Bytes)
  | failed

def SysEnd.keep : SysEnd → Bool
  | .finished .. => true
  | .failed => false

/-- The system call's settled result, as the block step reads it. -/
theorem sys_finished {block : BlockContext} {st : State} {target : Address} {code : ByteArray} {data : Bytes}
    (hsg : block.rules.stateGas = none) (hdel : ¬ isValidDelegation code) (hpre : ¬ block.rules.isPrecompile target)
    {out : Bytes} {e : Frame.State} {rf : Nat}
    (hrun : Frame.run (sysRunning block st target code data) = .ok (.finished out e))
    (hrf : e.substate.refund = (rf : Int)) :
    ∃ res, SystemCall.run block st target code data = .ok res ∧ res.settlement.state = e.world.state ∧
      res.settlement.error = none ∧ res.settlement.returnData = out := by
  have hk : (sysFrame block st target code data).message.kind = .call := rfl
  simp only [SystemCall.run, sys_topRun hsg hdel hpre, hrun, bind, Except.bind, Except.map, Jaune.settle, hk, sysFrame_block,
    TopLevel.Result.refundCounter, Frame.Result.ofSuccess, hrf, TxEnvelope.recordTouch_substate_refund,
    TxEnvelope.toNat?_of_nonneg (Int.natCast_nonneg rf), Option.toExcept, hsg, Functor.map, pure, Except.pure]
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;>
    simp [SystemCall.Result.settlement, TopLevel.Result.settlement, sysFrame, TopLevel.systemInput, hsg,
      Frame.Result.error?, Frame.Result.output]

theorem sys_failed {block : BlockContext} {st : State} {target : Address} {code : ByteArray} {data : Bytes}
    (hsg : block.rules.stateGas = none) (hdel : ¬ isValidDelegation code) (hpre : ¬ block.rules.isPrecompile target)
    {x : Frame.Exit} (hrun : Frame.run (sysRunning block st target code data) = .ok x)
    (hx : (∃ out e, x = .reverted out e) ∨ ∃ r e, x = .halted r e) :
    ∃ res, SystemCall.run block st target code data = .ok res ∧ res.settlement.state = st ∧
      res.settlement.error ≠ none := by
  rcases hx with ⟨out, e, rfl⟩ | ⟨r, e, rfl⟩ <;>
  · simp only [SystemCall.run, sys_topRun hsg hdel hpre, hrun, bind, Except.bind, Except.map, Jaune.settle,
      TopLevel.Result.refundCounter, sysFrame_block, hsg, Functor.map, pure, Except.pure]
    refine ⟨_, rfl, ?_, ?_⟩ <;>
      simp [SystemCall.Result.settlement, TopLevel.Result.settlement, sysFrame, TopLevel.systemInput, hsg,
        Frame.Result.error?, Message.initialCheckpoint]

/-! ## The system frame on the block's view -/

/-- What the system frame's run is, for a view `g` its accesses replay to. -/
def SysEnd.Holds (block : BlockContext) (st : State) (target : Address) (code : ByteArray) (data : Bytes)
    (g : Key → Val) : SysEnd → Prop
  | .finished rf out => ∃ e, Frame.run (sysRunning block st target code data) = .ok (.finished out e) ∧
      view e.world.state = g ∧ e.substate.refund = (rf : Int)
  | .failed => ∃ x, Frame.run (sysRunning block st target code data) = .ok x ∧
      ((∃ out e, x = .reverted out e) ∨ ∃ r e, x = .halted r e)

/-- **What a system call's frame does, on every state.** For every state whose contract `target`
has the code `code`, among whose codes the frame compares with words (`seen`) no two collide, and
every view `g` the frame's accesses `evs` replay to from the state's view, the frame ends as `o`
says. -/
def SysRuns (block : BlockContext) (target : Address) (code : ByteArray) (data : Bytes) (evs : List Acc)
    (o : SysEnd) (seen : State → List (List UInt8)) : Prop :=
  FrameQueries (fun st => sysRunning block st target code data) seen ∧
  ∀ (st : State) (g : Key → Val), ¬ Clash (seen st) → st.getCode target = code →
    Acc.steps (view st) evs = some g → o.Holds block st target code data g

/-- **A system call's accesses on the block's view**: the contract's account read, then the
frame. `T` is the contract's account words. -/
def sysAcc (target : Address) (T : AcctW) (evs : List Acc) (o : SysEnd) : List Acc :=
  [.rd (.acct target) (.acct T), .frame evs o.keep]

/-- The view and the system frame's ending, from the accesses. -/
theorem sys_view {block : BlockContext} {target : Address} {code : ByteArray} {data : Bytes} {T : AcctW}
    {evs : List Acc} {o : SysEnd} {reads writes : List (Key × Val)} {seen : State → List (List UInt8)} {st : State}
    (hc : ¬ Clash ((st.get target).code.data.toList :: code.data.toList :: seen st))
    (hTc : T.code = kec code.data.toList) (hR : SysRuns block target code data evs o seen)
    (hnet : Acc.net (sysAcc target T evs o) = some (reads, writes)) (hr : ∀ e ∈ reads, view st e.1 = e.2) :
    st.getCode target = code ∧ ∃ g1, o.Holds block st target code data g1 ∧
      upd (view st) writes = if o.keep then g1 else view st := by
  have hall := (Acc.net_iff _ (view st) (upd (view st) writes)).mpr ⟨reads, writes, hnet, hr, rfl⟩
  simp only [sysAcc] at hall
  obtain ⟨hvT, h1⟩ := steps_rd hall
  obtain ⟨g1, hev, h2⟩ := steps_frame h1
  have hcode := getCode_of_view (fun cl => hc (cl.mono fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢; rcases hx with h | h <;> simp [h])) hvT hTc
  exact ⟨hcode, g1, hR.2 st g1 (fun cl => hc (cl.mono fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    hcode hev, steps_nil h2⟩

/-- **A pre-execution system call inhabits `OpStmt`.** For a system frame that runs as `o` says on
every state (`SysRuns`) and the call's accesses (`sysAcc`) consistent in themselves with net reads
`reads` and surviving writes `writes`: on every prefix whose state has the read words, among whose
`seen` (the contract's code in the state, `code`, and the frame's `seen`) no two byte strings
collide, `Body.step` of the system call succeeds and the view after is the view before updated by
`writes`.

Who discharges the hypotheses: `hR`, the system frame's statement (a frame circuit of the lifted
system contract, or a call tree, as for a transaction's top-level frame); `hnet`, the block's
read/write table; `hTc`, `hdel`, `hpre`, that the contract's code hash is the keyed code's, which
is not a delegation designator, at an address that is not a precompile (the beacon-roots and
history-storage contracts' code and addresses); `hsg`, the fork; `hdata`, the call data of the
operation (the parent beacon block root, or the parent hash); `hQ`, that the block-output
predicate does not read the access-list builder. -/
def sysStmt {block : BlockContext} (target : Address) (dataE : Except TransitionError Bytes) (index : Nat)
    (data : Bytes) (code : ByteArray) (T : AcctW) (evs : List Acc) (o : SysEnd) (seen : State → List (List UInt8))
    (reads writes : List (Key × Val)) (Q : BlockOutput → Prop)
    (hsg : block.rules.stateGas = none) (hdata : dataE = .ok data) (hpre : ¬ block.rules.isPrecompile target)
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hR : SysRuns block target code data evs o seen) (hnet : Acc.net (sysAcc target T evs o) = some (reads, writes))
    (hQ : ∀ o b, Q o → Q { o with blockAccessListBuilder := b }) :
    OpStmt X block (.systemCall target dataE index) where
  reads := reads
  writes := writes
  pre := Q
  post := Q
  requests := fun p => (p.state.get target).code.data.toList :: code.data.toList :: seen p.state
  located := ⟨data, code, T, evs, o.keep, seen, hdata, hTc, hnet, hR.1, fun _ => rfl⟩
  checked := fun p _ hr hQp hc => by
    have hc := (consistent_queries _).mp hc
    obtain ⟨hcode, g1, hho, hv⟩ := sys_view hc hTc hR hnet hr
    subst hdata
    cases o with
    | finished rf out =>
      obtain ⟨e, hrun, hve, hrf⟩ := hho
      obtain ⟨res, hres, hst, _, _⟩ := sys_finished (data := data) hsg hdel hpre hrun hrf
      rw [← hcode] at hres
      let p' : Body.Prefix := { p with
        state := res.settlement.state
        blockAccessListBuilder := p.blockAccessListBuilder.incorporateSystem block.rules index p.state
          res.settlement.state (target :: res.settlement.accountReads.toList) res.settlement.storageReads.toList
          res.settlement.storageWrites.toList }
      refine ⟨p', ?_, hQ p.toBlockOutput _ hQp, ?_⟩
      · simp only [Body.step, Body.stepWith, hres, bind, Except.bind, Except.mapError, pure, Except.pure]; rfl
      · show view res.settlement.state = _
        rw [hst, hve, hv]; rfl
    | failed =>
      obtain ⟨x, hrun, hx⟩ := hho
      obtain ⟨res, hres, hst, _⟩ := sys_failed (data := data) hsg hdel hpre hrun hx
      rw [← hcode] at hres
      let p' : Body.Prefix := { p with
        state := res.settlement.state
        blockAccessListBuilder := p.blockAccessListBuilder.incorporateSystem block.rules index p.state
          res.settlement.state (target :: res.settlement.accountReads.toList) res.settlement.storageReads.toList
          res.settlement.storageWrites.toList }
      refine ⟨p', ?_, hQ p.toBlockOutput _ hQp, ?_⟩
      · simp only [Body.step, Body.stepWith, hres, bind, Except.bind, Except.mapError, pure, Except.pure]; rfl
      · show view res.settlement.state = _
        rw [hst, hv]; rfl

/-- The requests after a request call that returned `out`. -/
def reqAfter (R : List Bytes) (type : UInt8) (out : Bytes) : List Bytes :=
  if out.length > 0 then R ++ [[type] ++ out] else R

/-- **A request call inhabits `OpStmt`.** For a request contract's frame that finishes with
output `out` on every state its accesses replay on (`SysRuns` with `.finished`), with the call's
accesses consistent in themselves: on every prefix whose state has the read words, among whose
`seen` no two byte strings collide, and whose block output holds the words `m` (`BlockLog.OutW.Holds`),
`Body.step` of the request call succeeds (the contract has code and its frame did not fail, so
`SystemCall.runChecked` succeeds), the output holds `m` with `[type] ++ out` appended to the
requests when `out` is not empty, and the view after is the view before updated by `writes`.

Who discharges the hypotheses: as in `sysStmt` (the withdrawal-request and consolidation
contracts' code and addresses); `hne`, that the contract has code. -/
def requestStmt {block : BlockContext} (type : UInt8) (target : Address) (index : Nat) (code : ByteArray)
    (T : AcctW) (evs : List Acc) (rf : Nat) (out : Bytes) (seen : State → List (List UInt8))
    (reads writes : List (Key × Val)) (m : OutW)
    (hsg : block.rules.stateGas = none) (hpre : ¬ block.rules.isPrecompile target) (hne : code.size ≠ 0)
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hR : SysRuns block target code [] evs (.finished rf out) seen)
    (hnet : Acc.net (sysAcc target T evs (.finished rf out)) = some (reads, writes)) :
    OpStmt X block (.requestCall type target index) where
  reads := reads
  writes := writes
  pre := m.Holds
  post := { m with reqs := reqAfter m.reqs type out }.Holds
  requests := fun p => (p.state.get target).code.data.toList :: code.data.toList :: seen p.state
  located := ⟨[], code, T, evs, true, seen, rfl, hTc, hnet, hR.1, fun _ => rfl⟩
  checked := fun p _ hr hp hc => by
    have hc := (consistent_queries _).mp hc
    obtain ⟨hcode, g1, ⟨e, hrun, hve, hrf⟩, hv⟩ := sys_view hc hTc hR hnet hr
    obtain ⟨res, hres, hst, herr, hout⟩ := sys_finished (data := []) hsg hdel hpre hrun hrf
    rw [← hcode] at hres
    have hchk : SystemCall.runChecked block p.state target [] = .ok res := by
      unfold SystemCall.runChecked
      have hE : (p.state.getCode target).isEmpty = false := by
        simp only [ByteArray.isEmpty, hcode, beq_eq_false_iff_ne]; exact hne
      simp only [hE, Bool.false_eq_true, ite_false, hres, Except.mapError, bind, Except.bind, herr]
    let p' : Body.Prefix := { p with
      state := res.settlement.state
      requests := if res.settlement.returnData.length > 0 then p.requests ++ [[type] ++ res.settlement.returnData]
        else p.requests
      blockAccessListBuilder := match block.rules.blockAccessListRules with
        | none => p.blockAccessListBuilder
        | some _ => p.blockAccessListBuilder.incorporate index p.state res.settlement.state
            (target :: res.settlement.accountReads.toList) res.settlement.storageReads.toList
            res.settlement.storageWrites.toList }
    refine ⟨p', ?_, ⟨hp.gas, hp.blob, hp.keys, (parseDepositRequests_congr rfl).trans hp.deps, ?_⟩, ?_⟩
    · simp only [Body.step, Body.stepWith, hchk, bind, Except.bind, pure, Except.pure]; rfl
    · show (if res.settlement.returnData.length > 0 then p.requests ++ [[type] ++ res.settlement.returnData]
        else p.requests) = _
      rw [hout, show p.requests = m.reqs from hp.reqs]; rfl
    · show view res.settlement.state = _
      rw [hst, hve, hv]; rfl

/-! ## A call tree as the system frame -/

/-- The system frame's ending words are the root frame's published ending: a finish with the same
refund counter, or a revert or a halt for a failure. A check on published words. -/
def SysEnd.OfEnd : SysEnd → FrameEnd → Prop
  | .finished rf _, .finished _ rf' => (rf : Int) = rf'
  | .failed, .reverted _ | .failed, .halted => True
  | _, _ => False

/-- System settlement ignores remaining gas and treats both exceptional
halts and reverts as failures. Check the signed refund only on success. -/
def SysEnd.checkEnd : SysEnd → FrameEnd → Bool
  | .finished rf _, .finished _ rf' => decide ((rf : Int) = rf')
  | .failed, .reverted _ | .failed, .halted => true
  | _, _ => false

theorem SysEnd.checkEnd_iff (o : SysEnd) (f : FrameEnd) :
    o.checkEnd f = true ↔ o.OfEnd f := by
  cases o <;> cases f <;> simp [SysEnd.checkEnd, SysEnd.OfEnd]

/-- What a finished system frame's ending says beyond its kind and refund that the call tree's
statements do not yet give: its output is the published one. Nothing for a failure. -/
def SysEnd.Rest : SysEnd → Res → Prop
  | .finished _ out, r => ∀ out' s, r = .finished out' s → out' = out
  | .failed, _ => True

/-- **A call tree of accepted keys is the system frame.** For every state whose contract has the
code, among the codes whose frames compare with words no two collide (`KeyTree.codes` of the system
frame, beside the empty code), and every view `g` the accesses `evs` replay to from the state's
view: if `evs` replay on the system frame's accessed sets (`hw`), and on each such state the tree's
frames are linked with their gas rows and residual gas words, its accesses are `evs` and a finished
result has the published output (`hdet`), then the system frame ends as `o` says (`SysRuns`): its
run is the composed result (`CallTreeGas.keyTree_acc_run`), it finishes or fails as the root's
published ending says (`hend`), with its refund counter, and a finished run leaves the view `g`.

Who discharges the hypotheses: `hp`, the fork; `hacc`, the verification of each frame's proof against
its key; `hend`, the system call's ending words against the root frame's published ending; `hw`, the
block's read/write table (the system frame's accessed sets are the same on every state); `hdet`, as
in `TxTreeStmt.keyTree_rootRuns`, with the output in place of the logs. -/
theorem keyTree_sysRuns {block : BlockContext} {target : Address} {code : ByteArray} {data : Bytes}
    {evs : List Acc} {o : SysEnd} (hp : Priced block.rules) (K : KeyTree) (hacc : K.Accepted)
    (hend : o.OfEnd K.gw.fend)
    (hw : ∀ st : State, ∃ w', Acc.wsteps (warmOf (sysRunning block st target code data).state.substate) evs = some w')
    (hdet : ∀ st : State, ¬ Clash ([] :: K.codes (sysRunning block st target code data)) →
      st.getCode target = code → ∀ g, Acc.steps (view st) evs = some g →
      K.Linked (sysRunning block st target code data) ∧ K.acc (sysRunning block st target code data) = some evs ∧
      ∀ r, K.toCall.res (sysRunning block st target code data) = some r → o.Rest r) :
    SysRuns block target code data evs o (fun st => [] :: K.codes (sysRunning block st target code data)) := by
  refine ⟨.inr ⟨K, hacc, fun _ => rfl⟩, ?_⟩
  intro st g hc hcode hs
  obtain ⟨hl, ha, hrest⟩ := hdet st hc hcode g hs
  obtain ⟨w', hw'⟩ := hw st
  have hs' : Acc.steps (view (sysRunning block st target code data).state.world.state) evs = some g := by
    rw [sysRunning_state]; exact hs
  obtain ⟨r, hr, hrun, hv, hfe⟩ := keyTree_acc_run hc (List.mem_cons_self ..) K hacc _ hp hl ha hs' hw'
    (fun x hx => List.mem_cons_of_mem _ hx)
  have hok := hrest r hr
  generalize K.gw.fend = fe at hend hfe
  cases o with
  | finished rf out =>
    cases fe with
    | finished gl' rf' =>
      obtain ⟨out', s, rfl, _, hrf'⟩ := hfe
      have hout := hok out' s rfl
      cases hf : Frame.run (sysRunning block st target code data) with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        rw [hf] at hrun
        cases x with
        | finished out'' e =>
          simp only [Res.of, Res.finished.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          exact ⟨e, by rw [hf, hout], (hv _ (strip e) rfl).1, hrf'.trans hend.symm⟩
        | reverted _ _ => cases hrun
        | halted _ _ => cases hrun
    | reverted _ => exact hend.elim
    | halted => exact hend.elim
  | failed =>
    cases fe with
    | finished _ _ => exact hend.elim
    | reverted gl' =>
      obtain ⟨out, s, rfl, _⟩ := hfe
      cases hf : Frame.run (sysRunning block st target code data) with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        rw [hf] at hrun
        cases x with
        | reverted out' e => exact ⟨_, hf, Or.inl ⟨out', e, rfl⟩⟩
        | finished _ _ => cases hrun
        | halted _ _ => cases hrun
    | halted =>
      obtain ⟨v, rfl⟩ := hfe
      cases hf : Frame.run (sysRunning block st target code data) with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        rw [hf] at hrun
        cases x with
        | halted reason e => exact ⟨_, hf, Or.inr ⟨reason, e, rfl⟩⟩
        | finished _ _ => cases hrun
        | reverted _ _ => cases hrun

/-- **The view and the system frame's ending, from the accesses, for a system frame that is a call
tree of accepted keys**: `sys_view` with the frame's `SysRuns` from `keyTree_sysRuns`. On a state
that has the read words, among whose contract code, keyed code and the codes the tree's frames
compare with words no two collide, the contract has the code, the frame ends as `o` says with some
view `g1`, and the view after is the view before updated by the surviving writes. -/
theorem keyTree_sys_view {block : BlockContext} {target : Address} {code : ByteArray} {data : Bytes}
    {T : AcctW} {evs : List Acc} {o : SysEnd} {reads writes : List (Key × Val)} {st : State}
    (hp : Priced block.rules) (K : KeyTree) (hacc : K.Accepted) (hend : o.OfEnd K.gw.fend)
    (hw : ∀ st : State, ∃ w', Acc.wsteps (warmOf (sysRunning block st target code data).state.substate) evs = some w')
    (hdet : ∀ st : State, ¬ Clash ([] :: K.codes (sysRunning block st target code data)) →
      st.getCode target = code → ∀ g, Acc.steps (view st) evs = some g →
      K.Linked (sysRunning block st target code data) ∧ K.acc (sysRunning block st target code data) = some evs ∧
      ∀ r, K.toCall.res (sysRunning block st target code data) = some r → o.Rest r)
    (hc : ¬ Clash ((st.get target).code.data.toList :: code.data.toList ::
      [] :: K.codes (sysRunning block st target code data)))
    (hTc : T.code = kec code.data.toList) (hnet : Acc.net (sysAcc target T evs o) = some (reads, writes))
    (hr : ∀ e ∈ reads, view st e.1 = e.2) :
    st.getCode target = code ∧ ∃ g1, o.Holds block st target code data g1 ∧
      upd (view st) writes = if o.keep then g1 else view st :=
  sys_view hc hTc (keyTree_sysRuns hp K hacc hend hw hdet) hnet hr

/-- **A pre-execution system call whose contract runs as a call tree inhabits `OpStmt`**: `sysStmt`
of the call tree's `SysRuns` (`keyTree_sysRuns`). Who discharges the hypotheses: as in `sysStmt`
and `keyTree_sysRuns`. -/
noncomputable def sysTreeStmt {block : BlockContext} (target : Address) (dataE : Except TransitionError Bytes)
    (index : Nat) (data : Bytes) (code : ByteArray) (T : AcctW) (evs : List Acc) (o : SysEnd)
    (reads writes : List (Key × Val)) (Q : BlockOutput → Prop) (K : KeyTree)
    (hp : Priced block.rules) (hdata : dataE = .ok data) (hpre : ¬ block.rules.isPrecompile target)
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hacc : K.Accepted) (hend : o.OfEnd K.gw.fend)
    (hw : ∀ st : State, ∃ w', Acc.wsteps (warmOf (sysRunning block st target code data).state.substate) evs = some w')
    (hdet : ∀ st : State, ¬ Clash ([] :: K.codes (sysRunning block st target code data)) →
      st.getCode target = code → ∀ g, Acc.steps (view st) evs = some g →
      K.Linked (sysRunning block st target code data) ∧ K.acc (sysRunning block st target code data) = some evs ∧
      ∀ r, K.toCall.res (sysRunning block st target code data) = some r → o.Rest r)
    (hnet : Acc.net (sysAcc target T evs o) = some (reads, writes))
    (hQ : ∀ o b, Q o → Q { o with blockAccessListBuilder := b }) :
    OpStmt X block (.systemCall target dataE index) :=
  sysStmt target dataE index data code T evs o (fun st => [] :: K.codes (sysRunning block st target code data))
    reads writes Q hp.stateGas hdata hpre hdel hTc (keyTree_sysRuns hp K hacc hend hw hdet) hnet hQ

/-! ## The deposit requests and the access-list steps -/

/-- The requests after the deposit requests `D`. -/
def depAfter (R : List Bytes) (D : Bytes) : List Bytes :=
  if D.length > 0 then R ++ [depositRequestType ++ D] else R

/-- **The deposit requests inhabit `OpStmt`**, with no reads and no writes and no hypothesis: on
every prefix whose block output holds the words `m` (`BlockLog.OutW.Holds`: among them, that
Jaune's parse of the receipts so far gives the deposits `m.deps`, which each transaction's
statement carried from its receipt's logs), `Body.step` succeeds, keeps the state and appends
`0x00 ++ m.deps` to the requests when there are deposits. -/
def depositStmt (block : BlockContext) (m : OutW) : OpStmt X block .depositRequests where
  reads := []
  writes := []
  pre := m.Holds
  post := { m with reqs := depAfter m.reqs m.deps }.Holds
  requests := fun _ => []
  located := fun _ => rfl
  checked := fun p _ _ hp _ => by
    let p' : Body.Prefix := { p with
      requests := if m.deps.length > 0 then p.requests ++ [depositRequestType ++ m.deps] else p.requests }
    refine ⟨p', ?_, ⟨hp.gas, hp.blob, hp.keys, (parseDepositRequests_congr rfl).trans hp.deps, ?_⟩, rfl⟩
    · have h2 : parseDepositRequests p.toBlockOutput = .ok m.deps := hp.deps
      simp only [Body.step, Body.stepWith, h2, bind, Except.bind, pure, Except.pure]; rfl
    · show (if m.deps.length > 0 then p.requests ++ [depositRequestType ++ m.deps] else p.requests) = _
      rw [show p.requests = m.reqs from hp.reqs]; rfl

/-- **The access-list build inhabits `OpStmt`**, with no reads and no writes, for every predicate
on the block output that does not read the built list. Who discharges `hQ`: the choice of `Q`. -/
def buildStmt (block : BlockContext) (Q : BlockOutput → Prop)
    (hQ : ∀ o l, Q o → Q { o with blockAccessList := l }) : OpStmt X block .buildAccessList where
  reads := []
  writes := []
  pre := Q
  post := Q
  requests := fun _ => []
  located := fun _ => rfl
  checked := fun p _ _ hp _ =>
    ⟨{ p with blockAccessList := match block.rules.blockAccessListRules with
        | none => []
        | some _ => p.blockAccessListBuilder.build }, rfl, hQ p.toBlockOutput _ hp, rfl⟩

/-- **The access list's item limit inhabits `OpStmt`**, with no reads and no writes; its `pre` is
the limit. Who discharges it: `limit_none` on every fork without a block access list. -/
def limitStmt (block : BlockContext) (Q : BlockOutput → Prop) : OpStmt X block .checkAccessListLimit where
  reads := []
  writes := []
  pre := fun o => Q o ∧ checkBlockAccessListGasLimit block.rules block.gasLimit o.blockAccessList = .ok ()
  post := Q
  requests := fun _ => []
  located := fun _ => rfl
  checked := fun p _ _ hp _ => by
    have h2 : checkBlockAccessListGasLimit block.rules block.gasLimit p.blockAccessList = .ok () := hp.2
    refine ⟨p, ?_, hp.1, rfl⟩
    simp only [Body.step, Body.stepWith, h2, bind, Except.bind, pure, Except.pure]

theorem limit_none {rules : ForkRules} (h : rules.blockAccessListRules = none) (g : Nat) (l : BlockAccessList) :
    checkBlockAccessListGasLimit rules g l = .ok () := by
  simp [checkBlockAccessListGasLimit, h]

#assert_std_axioms sys_prepare sys_enter sys_topRun sys_finished sys_failed sys_view sysStmt requestStmt depositStmt
  buildStmt limitStmt limit_none keyTree_sysRuns keyTree_sys_view sysTreeStmt

end Dreggference.Evm.SysStmt
