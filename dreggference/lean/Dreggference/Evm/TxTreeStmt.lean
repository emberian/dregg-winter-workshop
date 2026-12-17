-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CallTreeAcc
import Dreggference.Evm.TxEnvelope

/-!
# A transaction that runs code, as a block statement

A call transaction is, on the block's view (`BlockLog.view`), one list of accesses
(`TxAccess.Acc`): the sender's account read and written with its nonce plus one and the up-front
fee debited; the target's account read (its code hash gives the code the frame runs); the top-level
frame, which is the value transfer and the frame's own accesses, kept when the frame finishes and
discarded when it reverts or halts; then the sender's account read and written with the unused gas
credited at the effective price, and the coinbase's read and written with the used gas credited at
the priority fee (`txAcc`). Its net reads and surviving writes (`Acc.net`) are the transaction's
statement for the block's read/write table.

`RootRuns` is what the top-level frame must do, on every state: for every state the transaction
is admitted on whose target has the frame's code, and every view `g` the frame's accesses replay to
from the view of its entry world, Jaune's `Frame.run` of the frame ends as `RootEnd` says: finished
with the view `g`, its gas left, refund counter and logs, no self-destruct and no touched account
that the touched-account sweep would change; reverted with its gas left; or halted.

`rootStmt`: a `RootRuns` frame with the transaction's accesses consistent in themselves
(`Acc.net` succeeds) inhabits `BlockLog.TxStmt`, for a finished, a reverted and a halted frame, with
the refund capped by the fork's quotient and the gas used at least the call data floor
(`settleTransactionGas`), and the touched-account sweep. The one-frame case is
`TxCallStmt.callStmt` (a frame circuit's `FrameRuns`); a call tree's root statement is
`KeyTree`'s through `CallTreeAcc.keyTree_acc_run`.
-/

namespace Dreggference.Evm.TxTreeStmt
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.Sym Dreggference.Evm.StateTrie
set_option autoImplicit false

/-! ## Account words the envelope writes -/

/-- An account's words with `v` added to its balance, as Jaune's `addBalance` adds. -/
def credit (W : AcctW) (v : U256) : AcctW := { W with balance := (W.balance.toU256 + v).toNat }

/-- An account's words with `v` taken from its balance. -/
def debit (W : AcctW) (v : U256) : AcctW := { W with balance := (W.balance.toU256 - v).toNat }

/-- The sender's words after preparation: the nonce plus one, the up-front fee `up` debited. -/
def charge1 (S : AcctW) (up : Nat) : AcctW := ⟨S.nonce + 1, S.balance - up, S.code⟩

/-- The value transfer at the top-level frame's entry, on the view. -/
def xferW (snd t : Address) (v : U256) (Wc We : AcctW) : List Acc :=
  if v ≠ 0 then
    [.rd (.acct snd) (.acct Wc), .wr (.acct snd) (.acct (debit Wc v)),
     .rd (.acct t) (.acct We), .wr (.acct t) (.acct (credit We v))]
  else []

theorem xferAcc_message (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (Wc We : AcctW) :
    xferAcc (message block st a tx t) Wc We = xferW a.sender t tx.value.toU256 Wc We := by
  simp only [xferAcc, xferW, message, context, debit, credit, true_and]

/-! ## How the top-level frame ends -/

/-- How the top-level frame ends, in the words the transaction's settlement reads. -/
inductive RootEnd where
  | finished (gasLeft refund : Nat) (logs : List Log)
  | reverted (gasLeft : Nat)
  | halted

/-- Whether the frame's writes survive. -/
def RootEnd.keep : RootEnd → Bool
  | .finished .. => true
  | _ => false

/-- The gas the transaction uses (`settleTransactionGas`: the refund capped, the call data floor;
all of it when the frame halted). -/
def RootEnd.used (rules : ForkRules) (gasLimit floor : Nat) : RootEnd → Nat
  | .finished gl rf _ => (settleTransactionGas rules gasLimit floor gl 0 rf 0).gasUsed
  | .reverted gl => (settleTransactionGas rules gasLimit floor gl 0 0 0).gasUsed
  | .halted => gasLimit

/-- The gas the sender gets back. -/
def RootEnd.left (rules : ForkRules) (gasLimit floor : Nat) : RootEnd → Nat
  | .finished gl rf _ => (settleTransactionGas rules gasLimit floor gl 0 rf 0).gasLeft
  | .reverted gl => (settleTransactionGas rules gasLimit floor gl 0 0 0).gasLeft
  | .halted => 0

/-- The touched-account sweep changes nothing of the view: every touched account that is empty
holds no storage. -/
def SweepOk (l : List Address) (w : State) : Prop :=
  ∀ x ∈ l, (w.get x).isEmpty → ∀ k, (w.get x).storage.get k = 0

/-- What the top-level frame's run is, for a view `g` its accesses replay to. -/
def RootEnd.Holds (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (g : Key → Val) : RootEnd → Prop
  | .finished gl rf L => ∃ out e,
      Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ = .ok (.finished out e) ∧
      view e.world.state = g ∧ e.machine.gasLeft = gl ∧ e.substate.refund = (rf : Int) ∧
      e.substate.logs = L ∧ e.substate.selfDestructs.toList = [] ∧
      SweepOk (e.recordTouch block.rules true t).substate.touchedAccounts.toList e.world.state
  | .reverted gl => ∃ out e,
      Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ = .ok (.reverted out e) ∧
      e.machine.gasLeft = gl
  | .halted => ∃ reason e,
      Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ = .ok (.halted reason e)

/-- **What a transaction's top-level frame does, on every state.** For every state the transaction
is admitted on (with an admission meeting `A`) whose target `t` has the code `code`, and every view
`g` the frame's accesses `evs` replay to from the view of the frame's entry world, the frame ends as
`o` says. -/
def RootRuns (block : BlockContext) (tx : Jaune.Transaction) (t : Address) (code : ByteArray)
    (A : Transaction.Admitted → Prop) (evs : List Acc) (o : RootEnd) : Prop :=
  ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted) (g : Key → Val),
    ¬ Collision → Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
    Acc.steps (view (entryState block st a tx t).world.state) evs = some g → o.Holds block st a tx t g

/-- **The transaction's accesses on the block's view**: preparation, the target's account, the
top-level frame (value transfer, then the frame's accesses), the refund and the fee. `S`, `T`, `Sf`,
`Cf` are the sender's and the target's words before, and the sender's and the coinbase's words
when the frame has ended. -/
def txAcc (block : BlockContext) (tx : Jaune.Transaction) (snd t : Address) (p : Nat)
    (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd) : List Acc :=
  let fl := (Transaction.intrinsicGas block.rules tx 0).2
  let S1 := charge1 S (tx.gasLimit * p + blobFee block tx)
  [.rd (.acct snd) (.acct S), .wr (.acct snd) (.acct S1), .rd (.acct t) (.acct T),
   .frame (xferW snd t tx.value.toU256 S1 T ++ evs) o.keep,
   .rd (.acct snd) (.acct Sf),
   .wr (.acct snd) (.acct (credit Sf (o.left block.rules tx.gasLimit fl * p).toU256)),
   .rd (.acct block.coinbase) (.acct Cf),
   .wr (.acct block.coinbase)
     (.acct (credit Cf (o.used block.rules tx.gasLimit fl * (p - block.baseFeePerGas)).toU256))]

/-! ## The envelope's steps on the view -/

theorem kec_inj {a b : List UInt8} (h : kec a = kec b) (hc : ¬ Collision) : a = b :=
  Classical.byContradiction fun hne => hc ⟨a, b, hne, h⟩

theorem acctW_of_view {st : State} {x : Address} {W : AcctW} (h : view st (.acct x) = .acct W) :
    acctW (st.get x) = W := by
  simpa [view] using h

/-- A balance credit on the view. -/
theorem view_addBalance (hc : ¬ Collision) {st : State} {x : Address} {v : U256} {W : AcctW}
    (hW : view st (.acct x) = .acct W) (hne : credit W v ≠ emptyW) :
    view (st.addBalance x v) = setV (view st) (.acct x) (.acct (credit W v)) := by
  have hW' := acctW_of_view hW
  refine view_setBalance_acct hc ?_ hne
  subst hW'
  simp [credit, acctW, State.balance, toU256_toNat]

/-- Preparation on the view: the sender's nonce plus one and the up-front fee debited. -/
theorem view_charged {block : BlockContext} {st : State} {bout : BlockOutput} {tx : Jaune.Transaction}
    {index : Nat} {a : Transaction.Admitted} (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block st bout tx index = .ok a) {S : AcctW}
    (hS : acctW (st.get a.sender) = S) :
    view (charged block st a tx) =
      setV (view st) (.acct a.sender) (.acct (charge1 S (upfront block a tx))) := by
  obtain ⟨hnonce, hn, _⟩ := admitted_facts hsg hadm
  have hcs := charged_get_sender hsg hadm
  have hb := charged_balance_sender hsg hadm
  have hW : acctW ((charged block st a tx).get a.sender) = charge1 S (upfront block a tx) := by
    subst hS
    simp only [acctW, charge1, AcctW.mk.injEq]
    refine ⟨?_, hb, by rw [hcs]⟩
    rw [hcs]
    show (tx.nonce + 1).toNat = (st.get a.sender).nonce.toNat + 1
    rw [hnonce, UInt64.toNat_add]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hne : tx.nonce.toNat ≠ 2 ^ 64 - 1 := fun h => hn (UInt64.toNat_inj.mp (by rw [h]; rfl))
    have := tx.nonce.toNat_lt_size
    have h6 : UInt64.size = 2 ^ 64 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  funext k
  cases k with
  | acct x =>
    by_cases hx : x = a.sender
    · subst hx; simp [view, setV, hW]
    · simp [view, setV, hx, charged_get_ne _ _ _ _ hx]
  | slot x y =>
    by_cases hx : x = a.sender
    · subst hx; simp [view, setV, hcs]
    · simp [view, setV, charged_get_ne _ _ _ _ hx]

theorem nil_storage (k : U256) : Account.nil.storage.get k = 0 := rfl

theorem acctW_nil : acctW Account.nil = emptyW := rfl

/-- Removing an empty account that holds no storage keeps the view. -/
theorem view_erase_empty (hc : ¬ Collision) {w : State} {x : Address} (he : (w.get x).isEmpty)
    (hz : ∀ k, (w.get x).storage.get k = 0) : view (w.erase x) = view w := by
  funext key
  cases key with
  | acct y =>
    simp only [view, get_erase]
    split
    · rename_i h; subst h; rw [acctW_nil, (acctW_empty_iff hc).mp he]
    · rfl
  | slot y k =>
    simp only [view, get_erase]
    split
    · rename_i h; subst h; rw [nil_storage, hz k]
    · rfl

theorem view_sweepFold (hc : ¬ Collision) : ∀ (l : List Address) (w : State), SweepOk l w →
    view (l.foldl (fun state adr =>
      if accountExistsAndIsEmpty state adr then destroyAccount state adr else state) w) = view w
  | [], _, _ => rfl
  | x :: l, w, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      have hz := h x (List.mem_cons_self ..) hx.2
      rw [view_sweepFold hc l _ ?_, destroyAccount, view_erase_empty hc hx.2 hz]
      intro y hy hyE
      rw [destroyAccount, get_erase] at hyE ⊢
      split
      · intro k; exact nil_storage k
      · rename_i hxy
        rw [if_neg hxy] at hyE
        exact h y (List.mem_cons_of_mem _ hy) hyE
    · exact view_sweepFold hc l w (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The touched-account sweep keeps the view** when no touched empty account holds storage. -/
theorem view_sweep (hc : ¬ Collision) (rules : ForkRules) (l : List Address) (w : State) (h : SweepOk l w) :
    view (sweepTouchedAccounts rules l w) = view w := by
  unfold sweepTouchedAccounts
  split
  · exact view_sweepFold hc l w h
  · rfl

theorem sweepOk_addBalance {l : List Address} {w : State} {x : Address} {v : U256} (h : SweepOk l w)
    (hne : ¬ ((w.addBalance x v).get x).isEmpty) : SweepOk l (w.addBalance x v) := by
  intro y hy hyE
  rw [get_addBalance] at hyE ⊢
  split
  · rename_i hyx
    subst hyx
    rw [get_addBalance, if_pos rfl] at hne
    rw [if_pos rfl] at hyE
    exact absurd hyE hne
  · rename_i hyx
    rw [if_neg hyx] at hyE
    exact h y hy hyE

/-- The refund and the fee on the view: the sender's words `Sf` credited, then the coinbase's
words `Cf` (as the view after the first credit has them) credited. -/
theorem view_settle (hc : ¬ Collision) {w : State} {snd cb : Address} {u v : U256} {Sf Cf : AcctW}
    (hS : view w (.acct snd) = .acct Sf) (hC : setV (view w) (.acct snd) (.acct (credit Sf u)) (.acct cb) = .acct Cf)
    (hSn : credit Sf u ≠ emptyW) (hCn : credit Cf v ≠ emptyW) :
    view ((w.addBalance snd u).addBalance cb v) =
      setV (setV (view w) (.acct snd) (.acct (credit Sf u))) (.acct cb) (.acct (credit Cf v)) := by
  have h1 := view_addBalance hc hS hSn
  rw [← h1] at hC
  rw [view_addBalance hc hC hCn, h1]

theorem not_isEmpty_of_view (hc : ¬ Collision) {w : State} {x : Address} {W : AcctW}
    (h : view w (.acct x) = .acct W) (hW : W ≠ emptyW) : ¬ (w.get x).isEmpty :=
  not_isEmpty_of_acctW hc (acctW_of_view h) hW

theorem sweepOk_settle (hc : ¬ Collision) {l : List Address} {w : State} {snd cb : Address} {u v : U256}
    {Sf Cf : AcctW} (h : SweepOk l w)
    (hS : view w (.acct snd) = .acct Sf) (hC : setV (view w) (.acct snd) (.acct (credit Sf u)) (.acct cb) = .acct Cf)
    (hSn : credit Sf u ≠ emptyW) (hCn : credit Cf v ≠ emptyW) :
    SweepOk l ((w.addBalance snd u).addBalance cb v) := by
  have h1 := view_addBalance hc hS hSn
  have hv := view_settle hc hS hC hSn hCn
  refine sweepOk_addBalance (sweepOk_addBalance h ?_) ?_
  · refine not_isEmpty_of_view hc (W := credit Sf u) ?_ hSn
    rw [h1]; simp [setV]
  · refine not_isEmpty_of_view hc (W := credit Cf v) ?_ hCn
    rw [hv]; simp [setV]

/-! ## The statement -/

/-- **A transaction that runs code inhabits `TxStmt`.** For a top-level frame that runs as `o`
says on every state (`RootRuns`), with the transaction's accesses (`txAcc`: preparation, the
target's account, the frame with its value transfer, the refund and the fee) consistent in
themselves with net reads `reads` and surviving writes `writes` (`Acc.net`): unless Keccak-256 has
a collision, on every state with the read words and every block output whose gas used is `G`,
`Transaction.run` succeeds, leaves the block's gas used at `G` plus the gas the settlement
computes, and the view after it is the view before updated by `writes`.

Who discharges the hypotheses: `hR`, the top-level frame's statement (`TxCallStmt.callStmt`'s
frame circuit, or a call tree's composed root); `hadmit`, admission on every state with the
sender's words `S` (`TxEnvelope.admit_eip1559` from the envelope's checks on words, the signature
from the `sidecar` circuit through `TxSig`), with the effective price `p` and the frame's
admission facts `A`; `hnet`, the block's read/write table, which checks the transaction's
accesses as memory (`Acc.net` is computed from the published words); `hTc`, `hdel`, that the
target's code hash is the hash of the keyed code, which is not a delegation designator; `hne`, that
the value transfer leaves the target nonempty (the code is not empty, or a value is credited to a
balance that stays nonzero: a check on words); `hsg`, `hto`, `hauth`, `hpre`, the fork and the transaction's decoding; `hSf`,
`hCf`, that the sender and the coinbase are not empty after settlement (checks on words). -/
def rootStmt {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (snd t : Address)
    (code : ByteArray) (G p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (reads writes : List (Key × Val))
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : code.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Collision → bout.blockGasUsed = G →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx index = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : RootRuns block tx t code A evs o)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW) :
    TxStmt block tx index where
  reads := reads
  writes := writes
  pre := fun o' => o'.blockGasUsed = G
  post := fun o' => o'.blockGasUsed = G + o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2
  run := fun hc st bout hr hG => by
    have hall := (Acc.net_iff _ (view st) (upd (view st) writes)).mpr ⟨reads, writes, hnet, hr, rfl⟩
    simp only [txAcc] at hall
    obtain ⟨hvS, h1⟩ := steps_rd hall
    rw [steps_wr] at h1
    obtain ⟨hvT, h2⟩ := steps_rd h1
    obtain ⟨g1, hfr, h3⟩ := steps_frame h2
    obtain ⟨hvSf, h4⟩ := steps_rd h3
    rw [steps_wr] at h4
    obtain ⟨hvCf, h5⟩ := steps_rd h4
    rw [steps_wr] at h5
    have hfin := steps_nil h5
    obtain ⟨a, hadm, has, hap, hA⟩ := hadmit st bout hc hG (acctW_of_view hvS)
    subst has
    have hup : upfront block a tx = tx.gasLimit * p + blobFee block tx := by rw [upfront, hap]
    have hfl : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := by
      rw [(admitted_facts hsg hadm).2.2.2.2.1]
    have hvc := view_charged hsg hadm (acctW_of_view hvS)
    rw [hup] at hvc
    rw [← hvc] at hvT hfr h3
    -- the target's code
    have hcode : st.getCode t = code := by
      have h0 := congrArg AcctW.code (acctW_of_view hvT)
      rw [hTc] at h0
      have h1 : (charged block st a tx).getCode t = code := by
        have := kec_inj h0 hc
        simp only [State.getCode]
        cases hcd : ((charged block st a tx).get t).code with
        | mk d => cases code with
          | mk d' => rw [hcd] at this; simp only [Array.toList_inj] at this; subst this; rfl
      rwa [charged_getCode] at h1
    have hdelA : block.rules.delegatedCodeAddress (st.getCode t) = none := by
      simp only [hcode, ForkRules.delegatedCodeAddress]
      split
      · unfold getDelegatedCodeAddress
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdel)]
      · rfl
    have hcs : CallShape block st tx t := ⟨hsg, hto, hauth, hdelA, hpre⟩
    -- the frame's entry
    obtain ⟨g0, hx0, hev⟩ := Option.bind_eq_some_iff.mp (by rw [← steps_append]; exact hfr)
    have hok : XferOk (message block st a tx t) (charge1 S (tx.gasLimit * p + blobFee block tx)) T := by
      intro hv
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg AcctW.nonce h
        simp [charge1, emptyW] at this
      · rcases hne with hne | hbal
        · apply hne
          have h0 := congrArg AcctW.code h
          simp only [emptyW] at h0
          rw [hTc] at h0
          have := kec_inj h0 hc
          rcases code with ⟨d⟩
          simp only [ByteArray.size, Array.size]
          simp only at this
          rw [this]; rfl
        · have hv2 : tx.value.toU256 ≠ 0 := by simpa [message, context] using hv.2
          apply hbal hv2
          have h0 := congrArg AcctW.balance h
          simpa [credit, emptyW, message, context] using h0
    have hentry : view (entryState block st a tx t).world.state = g0 := by
      refine view_transfer hc hok (transfer_eq t hsg hadm) ?_
      rw [xferAcc_message, checkpoint_world_state]
      exact hx0
    rw [← hentry] at hev
    have hho := hR st bout index a g1 hc hadm hA hcode hev
    have hrules : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := hfl
    cases o with
    | finished gl rf L =>
      obtain ⟨out, e, hrun, hve, hgl, hrf, _, hsd, hsw⟩ := hho
      obtain ⟨r, out', hrun', _, hst, _, _, hblk, _⟩ :=
        run_finished hcs hadm hrun (by rw [hrf]; exact Int.natCast_nonneg rf)
      refine ⟨r, out', hrun', ?_, ?_⟩
      · rw [hblk, hG]
        simp only [RootEnd.used, hrules, hgl, hrf, Int.toNat_natCast]
      · simp only [RootEnd.keep, ite_true, RootEnd.left, RootEnd.used, hrules] at hvSf hvCf hfin hSf hCf
        rw [← hve] at hvSf hvCf hfin
        rw [hst, hsd, settleSelfDestructs_nil, hfin]
        simp only [hgl, hrf, Int.toNat_natCast, hap] at hvCf hSf hCf ⊢
        rw [view_sweep hc _ _ _ (sweepOk_settle hc hsw hvSf hvCf hSf hCf), view_settle hc hvSf hvCf hSf hCf]
    | reverted gl =>
      obtain ⟨out, e, hrun, hgl⟩ := hho
      obtain ⟨r, out', hrun', _, hst, _, _, hblk, _⟩ := run_reverted hcs hadm hrun
      refine ⟨r, out', hrun', ?_, ?_⟩
      · rw [hblk, hG]
        simp only [RootEnd.used, hrules, hgl]
      · simp only [RootEnd.keep, Bool.false_eq_true, ite_false, RootEnd.left, RootEnd.used, hrules]
          at hvSf hvCf hfin hSf hCf
        rw [← hvc] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hgl, hap] at hvCf hSf hCf ⊢
        rw [view_settle hc hvSf hvCf hSf hCf]
    | halted =>
      obtain ⟨reason, e, hrun⟩ := hho
      obtain ⟨r, out', hrun', _, hst, _, _, hblk, _⟩ := run_halted hcs hadm hrun
      refine ⟨r, out', hrun', ?_, ?_⟩
      · rw [hblk, hG]; rfl
      · simp only [RootEnd.keep, Bool.false_eq_true, ite_false, RootEnd.left, RootEnd.used]
          at hvSf hvCf hfin hSf hCf
        rw [← hvc] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hap] at hvCf hSf hCf ⊢
        rw [view_settle hc hvSf hvCf hSf hCf]

#assert_std_axioms view_addBalance view_charged view_erase_empty view_sweep view_settle sweepOk_settle rootStmt

/-! ## A target without code -/

/-- **A target without code runs no frame**: on every state the transaction is admitted on with
intrinsic gas `ig`, whose target `t` has no code and holds the words `Te` at the frame's entry
(after the value transfer), the top-level frame finishes at once with the view it started on,
gas left `gasLimit − ig`, no refund and no logs, and the touched-account sweep has nothing to do
when `Te` is not the empty account's words. -/
theorem emptyRuns {block : BlockContext} {tx : Jaune.Transaction} {t : Address} (ig : Nat) (Te : AcctW)
    (hTe : Te ≠ emptyW) :
    RootRuns block tx t ByteArray.empty (fun a => a.intrinsicGas = ig) [.rd (.acct t) (.acct Te)]
      (.finished (tx.gasLimit - ig) 0 []) := by
  intro st bout index a g hc _ hA hcode hs
  obtain ⟨hv, h1⟩ := steps_rd hs
  have hg := steps_nil h1
  have hctx : (context block st a tx t).code.size = 0 := by
    show (st.getCode t).size = 0
    rw [hcode]; rfl
  have hnE : ¬ ((entryState block st a tx t).world.state.get t).isEmpty := not_isEmpty_of_view hc hv hTe
  refine ⟨[], entryState block st a tx t, TxPlain.run_empty _ _ hctx, hg.symm, ?_, rfl, rfl, ?_, ?_⟩
  · show tx.gasLimit - a.intrinsicGas = _
    rw [hA]
  · simp [entryState]
  · intro x hx
    have hT : (Frame.State.recordTouch block.rules true t (entryState block st a tx t)).substate.touchedAccounts =
        (entryState block st a tx t).substate.touchedAccounts := by
      simp only [Frame.State.recordTouch, Frame.State.withSubstate]
      rw [if_neg]
      simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, not_and]
      exact fun _ h => hnE h.2
    rw [hT] at hx
    simp [entryState] at hx

/-- **A call to a target without code inhabits `TxStmt`**: `rootStmt` with the frame
`emptyRuns`, for any call data, value, access list, blob fee, and sender, target and coinbase
equal or not. Its accesses are `txAcc`'s with the frame reading the target's words `Te` at entry.
Who discharges the hypotheses: as in `rootStmt`; `hig`, admission's intrinsic gas (`hadmit`
gives it as `A`); `hTe`, that the target is not left empty (a check on words). -/
def noCodeStmt {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (snd t : Address)
    (G p ig : Nat) (S T Sf Cf Te : AcctW) (reads writes : List (Key × Val))
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0) (hTc : T.code = kec [])
    (hTe : Te ≠ emptyW)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Collision → bout.blockGasUsed = G →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx index = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ a.intrinsicGas = ig)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf [.rd (.acct t) (.acct Te)]
      (.finished (tx.gasLimit - ig) 0 [])) = some (reads, writes))
    (hSf : credit Sf ((RootEnd.finished (tx.gasLimit - ig) 0 []).left block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf ((RootEnd.finished (tx.gasLimit - ig) 0 []).used block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * (p - block.baseFeePerGas)).toU256 ≠ emptyW) :
    TxStmt block tx index :=
  rootStmt snd t ByteArray.empty G p S T Sf Cf _ _ _ reads writes hsg hto hauth hpre (.inr hne)
    (by simp [isValidDelegation, eoaDelegatedCodeLength]) (by rw [hTc]; rfl) hadmit
    (emptyRuns ig Te hTe) hnet hSf hCf

#assert_std_axioms emptyRuns noCodeStmt

/-! ## A call tree as the top-level frame -/

/-- A call tree's composed result ends as `o` says (`Res` keeps the frame state without its stack
and memory, which settlement does not read). -/
def RootEnd.ResOk (rules : ForkRules) (t : Address) : RootEnd → Res → Prop
  | .finished gl rf L, r => ∃ out s, r = .finished out s ∧ s.machine.gasLeft = gl ∧
      s.substate.refund = (rf : Int) ∧ s.substate.logs = L ∧ s.substate.selfDestructs.toList = [] ∧
      SweepOk (s.recordTouch rules true t).substate.touchedAccounts.toList s.world.state
  | .reverted gl, r => ∃ out s, r = .reverted out s ∧ s.machine.gasLeft = gl
  | .halted, r => ∃ v, r = .halted v

/-- **A call tree of accepted path keys is the transaction's top-level frame.** For every state the
transaction is admitted on whose target has the code, the root frame is `⟨0, context, entryState⟩`;
if on each such state on whose entry view the accesses `evs` replay, the tree's frames are linked,
its accesses are `evs` and its composed result ends as `o` says (`hdet`), then `RootRuns` holds: the
frame's run is the composed result (`CallTreeAcc.keyTree_acc_run`) and a finished run leaves the
view `evs` replays to.

Who discharges the hypotheses: `hacc`, the verification of each frame's proof against its key;
`hdet` is the call tree's frame condition: on every admitted state on which the published accesses
replay, the links (`KeyTree.Linked`: guards, the observed words' table and code links, the call
records), the accesses (`KeyTree.acc` is `evs`) and the ending, gas, refund and logs of the
composed result. The recorded run of a transaction is an instance on its own pre-state. The
theorem that discharges it on every such state is not built: it defines the accesses from the
published words alone (children by call-record index) and shows that a state on which they replay
runs along the tree; the gas of each frame must then be a word its circuit constrains
(`SymGas.Tree.meter` over every node), which the path circuits do not yet do (`LowerStatement`). -/
theorem keyTree_rootRuns {block : BlockContext} {tx : Jaune.Transaction} {t : Address} {code : ByteArray}
    {A : Transaction.Admitted → Prop} {evs : List Acc} {o : RootEnd} (hsg : block.rules.stateGas = none)
    (T : KeyTree) (hacc : T.Accepted)
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted), ¬ Collision →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      T.Linked ⟨0, context block st a tx t, entryState block st a tx t⟩ ∧
      T.acc ⟨0, context block st a tx t, entryState block st a tx t⟩ = some evs ∧
      ∃ r, T.toCall.res ⟨0, context block st a tx t, entryState block st a tx t⟩ = some r ∧
        o.ResOk block.rules t r) :
    RootRuns block tx t code A evs o := by
  intro st bout index a g hc hadm hA hcode hs
  obtain ⟨hl, ha, r, hr, hok⟩ := hdet st bout index a hc hadm hA hcode g hs
  obtain ⟨r', hr', hrun, hv⟩ := keyTree_acc_run hc T hacc _ hsg hl ha hs
  rw [hr] at hr'
  cases hr'
  cases o with
  | finished gl rf L =>
    obtain ⟨out, s, rfl, hgl, hrf, hL, hsd, hsw⟩ := hok
    cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
    | error _ => rw [hf] at hrun; cases hrun
    | ok x =>
      rw [hf] at hrun
      cases x with
      | finished out' e =>
        simp only [Res.of, Res.finished.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨out', e, hf, hv _ (strip e) rfl, hgl, hrf, hL, hsd, hsw⟩
      | reverted _ _ => cases hrun
      | halted _ _ => cases hrun
  | reverted gl =>
    obtain ⟨out, s, rfl, hgl⟩ := hok
    cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
    | error _ => rw [hf] at hrun; cases hrun
    | ok x =>
      rw [hf] at hrun
      cases x with
      | reverted out' e =>
        simp only [Res.of, Res.reverted.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨out', e, hf, hgl⟩
      | finished _ _ => cases hrun
      | halted _ _ => cases hrun
  | halted =>
    cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
    | error _ => obtain ⟨v, rfl⟩ := hok; rw [hf] at hrun; cases hrun
    | ok x =>
      cases x with
      | halted reason e => exact ⟨reason, e, hf⟩
      | finished _ _ => obtain ⟨v, rfl⟩ := hok; rw [hf] at hrun; cases hrun
      | reverted _ _ => obtain ⟨v, rfl⟩ := hok; rw [hf] at hrun; cases hrun

/-- **A transaction whose code runs as a call tree inhabits `TxStmt`**: `rootStmt` of the call
tree's `RootRuns` (`keyTree_rootRuns`). Who discharges the hypotheses: as in `rootStmt` and
`keyTree_rootRuns`. -/
def treeStmt {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (snd t : Address)
    (code : ByteArray) (G p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (reads writes : List (Key × Val)) (K : KeyTree)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : code.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Collision → bout.blockGasUsed = G →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx index = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hacc : K.Accepted)
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted), ¬ Collision →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      K.Linked ⟨0, context block st a tx t, entryState block st a tx t⟩ ∧
      K.acc ⟨0, context block st a tx t, entryState block st a tx t⟩ = some evs ∧
      ∃ r, K.toCall.res ⟨0, context block st a tx t, entryState block st a tx t⟩ = some r ∧
        o.ResOk block.rules t r)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW) :
    TxStmt block tx index :=
  rootStmt snd t code G p S T Sf Cf evs o A reads writes hsg hto hauth hpre hne hdel hTc hadmit
    (keyTree_rootRuns hsg K hacc hdet) hnet hSf hCf

#assert_std_axioms keyTree_rootRuns treeStmt

end Dreggference.Evm.TxTreeStmt
