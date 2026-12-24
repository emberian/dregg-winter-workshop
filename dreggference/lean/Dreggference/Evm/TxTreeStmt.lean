-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeEnd
import Dreggference.Evm.TxEnvelope
import Dreggference.Evm.TxAuth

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
`KeyTree`'s through `CallTreeGas.keyTree_acc_run`.
-/

namespace Dreggference.Evm.TxTreeStmt

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.Sym Dreggference.Evm.StateTrie
open Dreggference.Evm.TxAuth (Auths AuthW authAcc authR authR_nil authSnd authSnd_nonce acp aworld
  arunning arunning_nil aexit atop atop_facts topRuns_auth authLoop authApply_balance transfer_bal acctW_of_view
  authCodes)
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateHolds (codeBytes mem_codeBytes)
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

/-- The logs the transaction's receipt carries: the frame's when it finished, none otherwise. -/
def RootEnd.logs : RootEnd → List Log
  | .finished _ _ L => L
  | _ => []

/-- The gas the transaction uses (`settleTransactionGas`: the authorization refund `R` and the
frame's refund, capped, the call data floor; a halted frame leaves no gas). -/
def RootEnd.used (rules : ForkRules) (gasLimit floor : Nat) (R : Nat := 0) : RootEnd → Nat
  | .finished gl rf _ => (settleTransactionGas rules gasLimit floor gl 0 (R + rf) 0).gasUsed
  | .reverted gl => (settleTransactionGas rules gasLimit floor gl 0 R 0).gasUsed
  | .halted => (settleTransactionGas rules gasLimit floor 0 0 R 0).gasUsed

/-- The gas the sender gets back. -/
def RootEnd.left (rules : ForkRules) (gasLimit floor : Nat) (R : Nat := 0) : RootEnd → Nat
  | .finished gl rf _ => (settleTransactionGas rules gasLimit floor gl 0 (R + rf) 0).gasLeft
  | .reverted gl => (settleTransactionGas rules gasLimit floor gl 0 R 0).gasLeft
  | .halted => (settleTransactionGas rules gasLimit floor 0 0 R 0).gasLeft

/-- The touched-account sweep changes nothing of the view: every touched account that is empty
holds no storage. -/
def SweepOk (l : List Address) (w : State) : Prop :=
  ∀ x ∈ l, (w.get x).isEmpty → ∀ k, (w.get x).storage.get k = 0

/-- What settlement's touched-account sweep needs of a world: where the fork sweeps (before Paris),
`SweepOk`; nothing where it does not (`sweepTouchedAccounts` is then the identity). -/
def SweepNeeds (rules : ForkRules) (l : List Address) (w : State) : Prop :=
  rules.settlement.touchedSweep = true → SweepOk l w

/-- What the top-level frame's run is, for a view `g` its accesses replay to: its code's run, or,
for a precompile target (`pc`), the precompile's (`TxAuth.aexit`). -/
def RootEnd.Holds (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (g : Key → Val) (dl : Option Address) (ws : List AuthW) (pc : Bool) : RootEnd → Prop
  | .finished gl rf L => ∃ out e,
      aexit t pc (arunning block st a tx t ws dl) = .ok (.finished out e) ∧
      view e.world.state = g ∧ e.machine.gasLeft = gl ∧ e.substate.refund = (rf : Int) ∧
      e.substate.logs = L ∧ e.substate.selfDestructs.toList = [] ∧
      SweepNeeds block.rules (e.recordTouch block.rules true t).substate.touchedAccounts.toList e.world.state
  | .reverted gl => ∃ out e,
      aexit t pc (arunning block st a tx t ws dl) = .ok (.reverted out e) ∧ e.machine.gasLeft = gl
  | .halted => ∃ reason e, aexit t pc (arunning block st a tx t ws dl) = .ok (.halted reason e)

/-- **What a transaction's top-level frame does, on every state.** For every state the transaction
is admitted on (with an admission meeting `A`) whose target `t` (or, for a target that delegates,
the delegate `d`: `dl = some d`) has the code `code`, among whose codes the frame compares with
words (`seen`) no two have one Keccak-256 digest, and every view `g` the frame's accesses `evs`
replay to from the view of the frame's entry world, the frame ends as `o` says. The frame runs
from the world after a set-code transaction's authorization tuples `ws` (`TxAuth.arunning`: the
authorities warm, the applied delegations written; none for any other transaction). For a
precompile target (`pc`) Jaune runs the precompile at the frame's entry instead of code. -/
def RootRuns (block : BlockContext) (tx : Jaune.Transaction) (t : Address) (code : ByteArray)
    (A : Transaction.Admitted → Prop) (evs : List Acc) (o : RootEnd) (seen : State → Transaction.Admitted → List Raw)
    (dl : Option Address := none) (ws : List AuthW := []) (pc : Bool := false) : Prop :=
  ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted) (g : Key → Val),
    ¬ Clash (seen st a) → Transaction.admit block st bout tx index = .ok a → A a →
    (arunning block st a tx t ws dl).context.code = code → Acc.steps (view (aworld block st a tx t ws).state) evs = some g → o.Holds block st a tx t g dl ws pc

/-- **The transaction's accesses on the block's view**: preparation, the target's account, the
top-level frame (value transfer, then the frame's accesses), the refund and the fee. `S`, `T`, `Sf`,
`Cf` are the sender's and the target's words before, and the sender's and the coinbase's words
when the frame has ended. `dr` reads the delegate's account when the target's code designates
one (`delAcc`); `ws` are a set-code transaction's tuples after preparation (`TxAuth.authAcc`: each
authority's words read, and written where its tuple applies), whose applied tuples add the
authorization refund `authR` to the settlement, and after which the value moves from the sender's
words as the tuples left them (`authSnd`). -/
def txAcc (block : BlockContext) (tx : Jaune.Transaction) (snd t : Address) (p : Nat)
    (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd) (dr : List Acc := []) (ws : List AuthW := []) : List Acc :=
  let fl := (Transaction.intrinsicGas block.rules tx 0).2
  let S1 := charge1 S (tx.gasLimit * p + blobFee block tx)
  let R := authR block.rules ws
  .rd (.acct snd) (.acct S) :: .wr (.acct snd) (.acct S1) :: (authAcc ws ++ .rd (.acct t) (.acct T) :: (dr ++
  [.frame (xferW snd t tx.value.toU256 (authSnd snd ws S1) T ++ evs) o.keep,
   .rd (.acct snd) (.acct Sf),
   .wr (.acct snd) (.acct (credit Sf (o.left block.rules tx.gasLimit fl R * p).toU256)),
   .rd (.acct block.coinbase) (.acct Cf),
   .wr (.acct block.coinbase)
     (.acct (credit Cf (o.used block.rules tx.gasLimit fl R * (p - block.baseFeePerGas)).toU256))]))

/-! ## The envelope's steps on the view -/

/-- A balance credit on the view. -/
theorem view_addBalance {st : State} {x : Address} {v : U256} {W : AcctW}
    (hW : view st (.acct x) = .acct W) (hne : credit W v ≠ emptyW) :
    view (st.addBalance x v) = setV (view st) (.acct x) (.acct (credit W v)) := by
  have hW' := acctW_of_view hW
  refine view_setBalance_acct ?_ hne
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
theorem view_erase_empty {w : State} {x : Address} (he : (w.get x).isEmpty)
    (hz : ∀ k, (w.get x).storage.get k = 0) : view (w.erase x) = view w := by
  funext key
  cases key with
  | acct y =>
    simp only [view, get_erase]
    split
    · rename_i h; subst h; rw [acctW_nil, acctW_of_isEmpty he]
    · rfl
  | slot y k =>
    simp only [view, get_erase]
    split
    · rename_i h; subst h; rw [nil_storage, hz k]
    · rfl

theorem view_sweepFold : ∀ (l : List Address) (w : State), SweepOk l w →
    view (l.foldl (fun state adr =>
      if accountExistsAndIsEmpty state adr then destroyAccount state adr else state) w) = view w
  | [], _, _ => rfl
  | x :: l, w, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      have hz := h x (List.mem_cons_self ..) hx.2
      rw [view_sweepFold l _ ?_, destroyAccount, view_erase_empty hx.2 hz]
      intro y hy hyE
      rw [destroyAccount, get_erase] at hyE ⊢
      split
      · intro k; exact nil_storage k
      · rename_i hxy
        rw [if_neg hxy] at hyE
        exact h y (List.mem_cons_of_mem _ hy) hyE
    · exact view_sweepFold l w (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The touched-account sweep keeps the view** when no touched empty account holds storage. -/
theorem view_sweep (rules : ForkRules) (l : List Address) (w : State)
    (h : SweepNeeds rules l w) : view (sweepTouchedAccounts rules l w) = view w := by
  unfold sweepTouchedAccounts
  split
  · rename_i hs; exact view_sweepFold l w (h hs)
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
theorem view_settle {w : State} {snd cb : Address} {u v : U256} {Sf Cf : AcctW}
    (hS : view w (.acct snd) = .acct Sf) (hC : setV (view w) (.acct snd) (.acct (credit Sf u)) (.acct cb) = .acct Cf)
    (hSn : credit Sf u ≠ emptyW) (hCn : credit Cf v ≠ emptyW) :
    view ((w.addBalance snd u).addBalance cb v) =
      setV (setV (view w) (.acct snd) (.acct (credit Sf u))) (.acct cb) (.acct (credit Cf v)) := by
  have h1 := view_addBalance hS hSn
  rw [← h1] at hC
  rw [view_addBalance hC hCn, h1]

theorem not_isEmpty_of_view {w : State} {x : Address} {W : AcctW}
    (h : view w (.acct x) = .acct W) (hW : W ≠ emptyW) : ¬ (w.get x).isEmpty :=
  not_isEmpty_of_acctW (acctW_of_view h) hW

theorem sweepOk_settle {l : List Address} {w : State} {snd cb : Address} {u v : U256}
    {Sf Cf : AcctW} (h : SweepOk l w)
    (hS : view w (.acct snd) = .acct Sf) (hC : setV (view w) (.acct snd) (.acct (credit Sf u)) (.acct cb) = .acct Cf)
    (hSn : credit Sf u ≠ emptyW) (hCn : credit Cf v ≠ emptyW) :
    SweepOk l ((w.addBalance snd u).addBalance cb v) := by
  have h1 := view_addBalance hS hSn
  have hv := view_settle hS hC hSn hCn
  refine sweepOk_addBalance (sweepOk_addBalance h ?_) ?_
  · refine not_isEmpty_of_view (W := credit Sf u) ?_ hSn
    rw [h1]; simp [setV]
  · refine not_isEmpty_of_view (W := credit Cf v) ?_ hCn
    rw [hv]; simp [setV]

theorem sweepNeeds_settle {rules : ForkRules} {l : List Address} {w : State} {snd cb : Address}
    {u v : U256} {Sf Cf : AcctW} (h : SweepNeeds rules l w)
    (hS : view w (.acct snd) = .acct Sf) (hC : setV (view w) (.acct snd) (.acct (credit Sf u)) (.acct cb) = .acct Cf)
    (hSn : credit Sf u ≠ emptyW) (hCn : credit Cf v ≠ emptyW) :
    SweepNeeds rules l ((w.addBalance snd u).addBalance cb v) :=
  fun hs => sweepOk_settle (h hs) hS hC hSn hCn

/-! ## The statement -/

/-- The delegate's account read, when the target's code designates one. -/
def delAcc : Option (Address × AcctW) → List Acc
  | none => []
  | some (d, D) => [.rd (.acct d) (.acct D)]

theorem steps_delAcc {f g : Key → Val} {rest : List Acc} (dl : Option (Address × AcctW))
    (h : Acc.steps f (delAcc dl ++ rest) = some g) :
    (∀ d D, dl = some (d, D) → f (.acct d) = .acct D) ∧ Acc.steps f rest = some g := by
  cases dl with
  | none => exact ⟨fun _ _ h' => (by cases h'), h⟩
  | some dD =>
    obtain ⟨d, D⟩ := dD
    obtain ⟨h1, h2⟩ := steps_rd h
    exact ⟨fun d' D' he => by cases he; exact h1, h2⟩

theorem getCode_of_view {st : State} {x : Address} {W : AcctW} {code : ByteArray}
    (hc : ¬ Clash [(st.get x).code.data.toList, code.data.toList])
    (h : view st (.acct x) = .acct W) (hW : W.code = kec code.data.toList) : st.getCode x = code := by
  have h0 : kec (st.get x).code.data.toList = W.code := congrArg AcctW.code (acctW_of_view h)
  rw [hW] at h0
  exact code_eq_of_kec h0 hc

/-- **A transaction that runs code inhabits `TxStmt`**, the target's own code or the code its
designator delegates to, or the precompile at the target (`pc`), after a set-code transaction's
authorization tuples. For a top-level
frame that runs as `o` says on every state (`RootRuns`), with the transaction's accesses (`txAcc`:
preparation, the tuples' reads and writes, the target's account, the delegate's when `dl` names
one, the frame with its value transfer, the refund and the fee) consistent in themselves with net
reads `reads` and surviving writes `writes` (`Acc.net`): on every state with the read words and
every block output holding the words `m`, among whose `seen` (the sender's code, `C`, `code`, the
empty code, and once admitted the codes of the world after the tuples, the codes the tuples' loop
compares and the frame's `rs`) no two byte strings have one Keccak-256 digest
(`BlockLog.OutW.Holds`: gas and blob gas used, the receipts of the `m.txs` transactions before it
and their deposits, the requests), `Transaction.run` at index `m.txs` succeeds, leaves an output
holding `m` with the gas the settlement computes (with the authorization refund `authR`) and the
transaction's blob gas added, one more receipt, and the deposits `D'` (`BlockLog.run_outW`), and
the view after it is the view before updated by `writes`.

Who discharges the hypotheses: `hR`, the top-level frame's statement (`TxCallStmt.callStmt`'s
frame circuit, or a call tree's composed root); `hadmit`, admission on every state with the
sender's words `S` (`TxEnvelope.admit_eip1559` and its siblings from the envelope's checks on
words, the signature from the `sidecar` circuit through `TxSig`), with the effective price `p` and
the frame's admission facts `A`; `hnet`, the block's read/write table, which checks the
transaction's accesses as memory (`Acc.net` is computed from the published words); `hTc`, `hdelC`,
that the target's code hash is the hash of its code `C`, which designates the delegate `dl` names
or none (a computation on `C`'s bytes); `hcode`, that the code run is `C` itself, or the
delegate's, whose code hash `D` holds; `hne`, that the value transfer leaves the target nonempty
(`C` is not empty, or a value is credited to a balance that stays nonzero: a check on words);
`hsk`, what each authorization tuple of a set-code transaction does (`TxAuth.Auths`: the tuples'
words, the authorities' signature recovery from the signature circuit, and the authorities' words,
which the transaction reads after preparation, as it reads the target's and the delegate's after
the tuples), and `hen`, that the fork admits them; `hsg`, `hto`, the fork and the transaction's decoding; `hpc`, that `pc` says whether the target is
a precompile Jaune runs (a read of the fork's precompile list); `hSf`, `hCf`, that the
sender and the coinbase are not empty after settlement (checks on words); `hdep`, that the frame's
published logs that are deposit events of the deposit contract parse (`BlockLog.depOf`, a
computation on the published words; `depOf_none` when none is). -/
def rootCore {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (C code : ByteArray) (dl : Option (Address × AcctW)) (ws : List AuthW) (m : OutW) (p : Nat)
    (S T Sf Cf : AcctW) (evs : List Acc)
    (o : RootEnd) (A : Transaction.Admitted → Prop) (rs : State → Transaction.Admitted → List Raw)
    (reads writes : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hsk : Auths block.chainId tx.authorizationList ws)
    (hen : tx.authorizationList ≠ [] → block.rules.delegationEnabled = true)
    (pc : Bool) (hpc : pc = true ↔ dl = none ∧ block.rules.isPrecompile t)
    (hne : C.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdelC : block.rules.delegatedCodeAddress C = dl.map Prod.fst) (hTc : T.code = kec C.data.toList)
    (hcode : match dl with | none => C = code | some (_, D) => D.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : RootRuns block tx t code A evs o rs (dl.map Prod.fst) ws pc)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o (delAcc dl) ws) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2
      (authR block.rules ws) * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2
      (authR block.rules ws) * (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf o.logs m.deps = .ok D') :
    TxStmt X block tx m.txs where
  reads := reads
  writes := writes
  pre := m.Holds
  post := (m.tx (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 (authR block.rules ws))
    (getTotalBlobGas tx) D').Holds
  seen := fun st bout => [] :: (st.get snd).code.data.toList :: C.data.toList :: code.data.toList ::
    match Transaction.admit block st bout tx m.txs with
    | .ok a => codeBytes (acp block st a tx t ws).world.state ++
        authCodes ws (prepared block st a tx t).input.checkpoint ++ rs st a
    | .error _ => []
  run := fun st bout hI hr hG hc => by
    try simp only [] at hc
    have hall := (Acc.net_iff _ (view st) (upd (view st) writes)).mpr ⟨reads, writes, hnet, hr, rfl⟩
    simp only [txAcc] at hall
    obtain ⟨hvS, h1⟩ := steps_rd hall
    rw [steps_wr] at h1
    obtain ⟨ga, hA, h1a⟩ := Option.bind_eq_some_iff.mp (by rw [← steps_append]; exact h1)
    obtain ⟨hvT, h1'⟩ := steps_rd h1a
    obtain ⟨hvD, h2⟩ := steps_delAcc dl h1'
    obtain ⟨g1, hfr, h3⟩ := steps_frame h2
    obtain ⟨hvSf, h4⟩ := steps_rd h3
    rw [steps_wr] at h4
    obtain ⟨hvCf, h5⟩ := steps_rd h4
    rw [steps_wr] at h5
    have hfin := steps_nil h5
    obtain ⟨a, hadm, has, hap, hA'⟩ := hadmit st bout
      (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)) hG (acctW_of_view hvS)
    subst has
    simp only [hadm] at hc
    have inA : ∀ x, x ∈ C.data.toList :: code.data.toList :: [] ∨ x = [] ∨
        x ∈ codeBytes (acp block st a tx t ws).world.state ∨ x ∈ authCodes ws (prepared block st a tx t).input.checkpoint ∨
        x ∈ rs st a → x ∈ [] :: (st.get a.sender).code.data.toList :: C.data.toList :: code.data.toList ::
          (codeBytes (acp block st a tx t ws).world.state ++
            authCodes ws (prepared block st a tx t).input.checkpoint ++ rs st a) := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with (h | h) | h | h | h | h <;> simp [h]
    have hup : upfront block a tx = tx.gasLimit * p + blobFee block tx := by rw [upfront, hap]
    have hfl : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := by
      rw [(admitted_facts hsg hadm).2.2.2.2.1]
    have hvc := view_charged hsg hadm (acctW_of_view hvS)
    rw [hup] at hvc
    rw [← hvc] at hA
    -- the authorization tuples: the world after them
    have hWf : view (acp block st a tx t ws).world.state = ga :=
      (authLoop hc (inA _ (.inr (.inl rfl))) hsk (prepared block st a tx t).input 0 ga rfl
        (by rw [show (prepared block st a tx t).input.checkpoint.world.state = charged block st a tx from
          checkpoint_world_state ..]; exact TxAuth.noEmpty_charged hI.1) hA
        (fun x hx => inA x (.inr (.inr (.inr (.inl hx)))))).2
    rw [← hWf] at hvT hfr h3 hvD
    -- the target's code, and the code the frame runs
    have hcodeT : (acp block st a tx t ws).world.state.getCode t = C :=
      getCode_of_view (noPair hc (inA _ (.inr (.inr (.inl (mem_codeBytes _ t))))) (inA _ (.inl (by simp))))
        hvT hTc
    have hdelA : block.rules.delegatedCodeAddress ((acp block st a tx t ws).world.state.getCode t) =
        dl.map Prod.fst := by rw [hcodeT, hdelC]
    have hcodeR : (arunning block st a tx t ws (dl.map Prod.fst)).context.code = code := by
      cases dl with
      | none => show (acp block st a tx t ws).world.state.getCode t = code; rw [hcodeT]; exact hcode
      | some dD =>
        obtain ⟨d, D⟩ := dD
        exact getCode_of_view (noPair hc (inA _ (.inr (.inr (.inl (mem_codeBytes _ d))))) (inA _ (.inl (by simp))))
          (hvD d D rfl) hcode
    have htop := topRuns_auth hc (inA _ (.inr (.inl rfl))) (fun x hx => inA x (.inr (.inr (.inr (.inl hx)))))
      hI.1 hsg hsk hen hA hdelA (pc := pc) (by rw [hpc, Option.map_eq_none_iff]) hadm
    have htf := atop_facts block st a tx t ws (dl.map Prod.fst)
    -- the frame's entry
    obtain ⟨g0, hx0, hev⟩ := Option.bind_eq_some_iff.mp (by rw [← steps_append]; exact hfr)
    have hok : XferOk (message block st a tx t) (authSnd a.sender ws (charge1 S (tx.gasLimit * p + blobFee block tx))) T := by
      intro hv
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg AcctW.nonce h
        exact authSnd_nonce ws (charge1 S (tx.gasLimit * p + blobFee block tx)) (by simp [charge1])
          (by simpa [emptyW] using this)
      · rcases hne with hne | hbal
        · apply hne
          have h0 := congrArg AcctW.code h
          simp only [emptyW] at h0
          rw [hTc] at h0
          have := kec_inj_in hc (inA _ (.inl (by simp))) (inA _ (.inr (.inl rfl))) h0
          rcases C with ⟨d⟩
          simp only [ByteArray.size, Array.size]
          simp only at this
          rw [this]; rfl
        · have hv2 : tx.value.toU256 ≠ 0 := by simpa [message, context] using hv.2
          apply hbal hv2
          have h0 := congrArg AcctW.balance h
          simpa [credit, emptyW, message, context] using h0
    have hbal : (acp block st a tx t ws).world.state.balance a.sender = (charged block st a tx).balance a.sender := by
      rw [acp, authApply_balance]; rfl
    have hentry : view (aworld block st a tx t ws).state = g0 := by
      refine view_transfer hok (transfer_bal t hsg hadm _ hbal) ?_
      rw [xferAcc_message]
      exact hx0
    rw [← hentry] at hev
    have hho := hR st bout m.txs a g1 (fun cl => hc (cl.mono fun x hx => inA x (.inr (.inr (.inr (.inr hx))))))
      hadm hA' hcodeR hev
    have hrules : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := hfl
    cases o with
    | finished gl rf L =>
      obtain ⟨out, e, hrun, hve, hgl, hrf, hL, hsd, hsw⟩ := hho
      obtain ⟨r, out', hrun', _, hst, hrc, _, hblk, _⟩ :=
        run_finished_top hsg hadm hto htop htf hrun (by rw [hrf]; exact Int.natCast_nonneg rf)
      refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc]; exact hL) hdep, ?_⟩
      · rw [hblk]
        simp only [RootEnd.used, hrules, hgl, hrf, Int.toNat_natCast]
      · simp only [RootEnd.keep, ite_true, RootEnd.left, RootEnd.used, hrules] at hvSf hvCf hfin hSf hCf
        rw [← hve] at hvSf hvCf hfin
        simp only [hgl, hrf, Int.toNat_natCast] at hst hsw
        rw [hst, hsd, settleSelfDestructs_nil, hfin]
        simp only [hgl, hrf, Int.toNat_natCast, hap] at hvCf hSf hCf ⊢
        rw [view_sweep _ _ _ (sweepNeeds_settle hsw hvSf hvCf hSf hCf), view_settle hvSf hvCf hSf hCf]
    | reverted gl =>
      obtain ⟨out, e, hrun, hgl⟩ := hho
      obtain ⟨r, out', hrun', _, hst, hrc, _, hblk, _⟩ := run_reverted_top hsg hadm hto htop htf hrun
      refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc]; rfl) hdep, ?_⟩
      · rw [hblk]
        simp only [RootEnd.used, hrules, hgl]
      · simp only [RootEnd.keep, Bool.false_eq_true, ite_false, ↓reduceIte, RootEnd.left, RootEnd.used, hrules]
          at hvSf hvCf hfin hSf hCf
        rw [← hWf] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hgl, hap] at hvCf hSf hCf ⊢
        rw [view_settle hvSf hvCf hSf hCf]
    | halted =>
      obtain ⟨reason, e, hrun⟩ := hho
      obtain ⟨r, out', hrun', _, hst, hrc, _, hblk, _⟩ := run_halted_top hsg hadm hto htop htf hrun
      refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc]; rfl) hdep, ?_⟩
      · rw [hblk]
        simp only [RootEnd.used, hrules]
      · simp only [RootEnd.keep, Bool.false_eq_true, ite_false, ↓reduceIte, RootEnd.left, RootEnd.used, hrules]
          at hvSf hvCf hfin hSf hCf
        rw [← hWf] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hap] at hvCf hSf hCf ⊢
        rw [view_settle hvSf hvCf hSf hCf]

theorem delegated_none {rules : ForkRules} {code : ByteArray} (hdel : ¬ isValidDelegation code) :
    rules.delegatedCodeAddress code = none := by
  simp only [ForkRules.delegatedCodeAddress]
  split
  · unfold getDelegatedCodeAddress
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdel)]
  · rfl

/-- **A transaction that runs its target's own code inhabits `TxStmt`**: `rootCore` with no
delegate. Who discharges the hypotheses: as in `rootCore`; `hdel`, that the target's code is not a
delegation designator. -/
def rootStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (code : ByteArray) (m : OutW) (p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (rs : State → Transaction.Admitted → List Raw)
    (reads writes : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : code.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : RootRuns block tx t code A evs o rs)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf o.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootCore snd t code code none [] m p S T Sf Cf evs o A rs reads writes D' hsg hto (by rw [hauth]; exact .nil)
    (fun h => absurd hauth h) false
    ⟨fun h => (by cases h), fun ⟨_, h⟩ => absurd h hpre⟩ hne
    (delegated_none hdel) hTc rfl hadmit hR hnet (by rw [authR_nil]; exact hSf) (by rw [authR_nil]; exact hCf) hdep

/-- **A call to a target that delegates its code inhabits `TxStmt`** (EIP-7702): `rootCore` with
the delegate `d`, whose account words `D` the transaction reads; the frame runs `d`'s code `code`
(`TxEnvelope.topRuns_del`). Who discharges the hypotheses: as in `rootCore`; `hdelC`, that the
target's code `C` (the 23-byte designator) names `d` under the fork's rules, a computation on its
bytes; `hDc`, that `d`'s code hash is the hash of the keyed code. -/
def delStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t d : Address)
    (C code : ByteArray) (m : OutW) (p : Nat) (S T D Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (rs : State → Transaction.Admitted → List Raw)
    (reads writes : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hdelC : block.rules.delegatedCodeAddress C = some d) (hTc : T.code = kec C.data.toList)
    (hDc : D.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : RootRuns block tx t code A evs o rs (some d))
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o [.rd (.acct d) (.acct D)]) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf o.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootCore snd t C code (some (d, D)) [] m p S T Sf Cf evs o A rs reads writes D' hsg hto (by rw [hauth]; exact .nil)
    (fun h => absurd hauth h) false
    ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
    (.inl fun h => by
      have : block.rules.delegatedCodeAddress C = none := by
        simp only [ForkRules.delegatedCodeAddress, getDelegatedCodeAddress, isValidDelegation, h,
          eoaDelegatedCodeLength]
        split <;> simp
      rw [hdelC] at this; cases this)
    hdelC hTc hDc hadmit hR hnet (by rw [authR_nil]; exact hSf) (by rw [authR_nil]; exact hCf) hdep

/-- **A call to a precompile inhabits `TxStmt`**: `rootCore` with the precompile Jaune runs at
the frame's entry (`pc`, `TxAuth.aexit`). The frame hypothesis `hR` is `RootRuns`' form for the
precompile in place of code: on every admitted state on whose entry view the accesses `evs` replay
(for a precompile that reads no state, the target's words at entry, as `emptyRuns` reads them), the
precompile's run ends as `o` says, with its gas left, no refund and no logs. Who discharges the
hypotheses: `hR`, a circuit per precompile (none is built); `hpre`, that the target is one of the
fork's precompiles (a read of the fork's list); `hdel`, `hTc`, that the target's code `C`, which
the precompile does not run, is not a designator and has the published hash; the rest as in
`rootStmt`. -/
def preStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (C : ByteArray) (m : OutW) (p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (rs : State → Transaction.Admitted → List Raw)
    (reads writes : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : block.rules.isPrecompile t)
    (hne : C.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation C) (hTc : T.code = kec C.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : RootRuns block tx t C A evs o rs none [] true)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf o.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootCore snd t C C none [] m p S T Sf Cf evs o A rs reads writes D' hsg hto (by rw [hauth]; exact .nil)
    (fun h => absurd hauth h) true
    ⟨fun _ => ⟨rfl, hpre⟩, fun _ => rfl⟩ hne (delegated_none hdel) hTc rfl hadmit hR hnet
    (by rw [authR_nil]; exact hSf) (by rw [authR_nil]; exact hCf) hdep

/-- A call to the identity precompile on the sample state, with an admission built by hand (the
sample's signature is for another target): the precompile's exit, run at the frame's entry
(`aexit`), finishes with the call data as output, and `Transaction.settle` of Jaune's `TopLevel.run`
of the prepared input uses the gas `RootEnd.used` computes from that exit's gas left. -/
def preSampleTx : Jaune.Transaction :=
  { sampleTx with gasLimit := 30000, data := [1, 2, 3, 4],
                  type := .eip1559 31337 1000000000 2000000000 (some 4) [] }

def preSampleA : Transaction.Admitted :=
  ⟨BlockOutput.init, sampleSender, 1875000000, [], 0, 21064, 21160⟩

#guard (Transaction.intrinsicGas sampleBlock.rules preSampleTx 0) == (21064, 21160)

#guard decide (sampleBlock.rules.isPrecompile 4) &&
  match aexit 4 true (arunning sampleBlock sampleState preSampleA preSampleTx 4 [] none),
      TopLevel.run (prepared sampleBlock sampleState preSampleA preSampleTx 4).input with
  | .ok (.finished out e), .ok res =>
    out == [1, 2, 3, 4] && e.machine.gasLeft == 30000 - 21064 - 18 &&
    match Transaction.settle preSampleA (prepared sampleBlock sampleState preSampleA preSampleTx 4) preSampleTx 0 res with
    | .ok (r, _) => r.gasSettlement.gasUsed ==
        (RootEnd.finished e.machine.gasLeft 0 e.substate.logs).used sampleBlock.rules 30000 21160 &&
        r.receipt.2.status
    | .error _ => false
  | _, _ => false

#assert_std_axioms view_addBalance view_charged view_erase_empty view_sweep view_settle sweepOk_settle sweepNeeds_settle rootCore
  rootStmt delStmt preStmt

/-! ## A target without code -/

/-- **A target without code runs no frame**: on every state the transaction is admitted on with
intrinsic gas `ig`, whose target `t` has no code and holds the words `Te` at the frame's entry
(after the value transfer), the top-level frame finishes at once with the view it started on,
gas left `gasLimit − ig`, no refund and no logs, and the touched-account sweep has nothing to do
when `Te` is not the empty account's words or the fork has no sweep (Paris on). -/
theorem emptyRuns {block : BlockContext} {tx : Jaune.Transaction} {t : Address} (ig : Nat) (Te : AcctW)
    (hTe : Te ≠ emptyW ∨ block.rules.settlement.touchedSweep = false) :
    RootRuns block tx t ByteArray.empty (fun a => a.intrinsicGas = ig) [.rd (.acct t) (.acct Te)]
      (.finished (tx.gasLimit - ig) 0 []) (fun _ _ => []) := by
  intro st bout index a g _ _ hA hcode hs
  rw [arunning_nil] at hcode
  simp only [RootEnd.Holds, aexit, arunning_nil]
  obtain ⟨hv, h1⟩ := steps_rd hs
  have hg := steps_nil h1
  have hctx : (context block st a tx t).code.size = 0 := by
    have hcode' : st.getCode t = ByteArray.empty := hcode
    show (st.getCode t).size = 0
    rw [hcode']; rfl
  refine ⟨[], entryState block st a tx t, TxPlain.run_empty _ _ hctx, hg.symm, ?_, rfl, rfl, ?_, ?_⟩
  · show tx.gasLimit - a.intrinsicGas = _
    rw [hA]
  · simp [entryState]
  · intro _ x hx
    have hT : (Frame.State.recordTouch block.rules true t (entryState block st a tx t)).substate.touchedAccounts =
        (entryState block st a tx t).substate.touchedAccounts := by
      simp only [Frame.State.recordTouch, Frame.State.withSubstate]
      rw [if_neg]
      simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, not_and]
      rcases hTe with hTe | hts
      · exact fun _ h => not_isEmpty_of_view hv hTe h.2
      · intro h; rw [hts] at h; cases h
    rw [hT] at hx
    simp [entryState] at hx

/-- **A call to a target without code inhabits `TxStmt`**: `rootStmt` with the frame
`emptyRuns`, for any call data, value, access list, blob fee, and sender, target and coinbase
equal or not. Its accesses are `txAcc`'s with the frame reading the target's words `Te` at entry.
Who discharges the hypotheses: as in `rootStmt`; `hig`, admission's intrinsic gas (`hadmit`
gives it as `A`); `hTe`, that the target is not left empty (a check on words) or that the fork
has no touched-account sweep (every fork from Paris on: the frame's touch then records nothing). -/
def noCodeStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (m : OutW) (p ig : Nat) (S T Sf Cf Te : AcctW) (reads writes : List (Key × Val))
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0) (hTc : T.code = kec [])
    (hTe : Te ≠ emptyW ∨ block.rules.settlement.touchedSweep = false)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ a.intrinsicGas = ig)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf [.rd (.acct t) (.acct Te)]
      (.finished (tx.gasLimit - ig) 0 [])) = some (reads, writes))
    (hSf : credit Sf ((RootEnd.finished (tx.gasLimit - ig) 0 []).left block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf ((RootEnd.finished (tx.gasLimit - ig) 0 []).used block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * (p - block.baseFeePerGas)).toU256 ≠ emptyW) :
    TxStmt X block tx m.txs :=
  rootStmt snd t ByteArray.empty m p S T Sf Cf _ _ _ _ reads writes m.deps hsg hto hauth hpre (.inr hne)
    (by simp [isValidDelegation, eoaDelegatedCodeLength]) (by rw [hTc]; rfl) hadmit
    (emptyRuns ig Te hTe) hnet hSf hCf rfl

#assert_std_axioms emptyRuns noCodeStmt

/-! ## A call tree as the top-level frame -/

/-- **The transaction's accessed sets when its top-level frame starts** (EIP-2929, EIP-2930), as a
warm view: the access list's addresses and the coinbase from Shanghai, the fork's precompiles, the
sender and the target (`TxEnvelope.warmAddresses`), and the access list's storage keys
(`TxEnvelope.warmKeys`). A function of the block, the transaction and its sender. -/
def txWarm (block : BlockContext) (a : Transaction.Admitted) (tx : Jaune.Transaction) (t : Address) :
    Key → Bool
  | .acct x => decide (x ∈ warmAddresses block a tx t)
  | .slot x k => decide ((x, k) ∈ warmKeys tx)

/-- The top-level frame starts with the transaction's accessed sets. -/
theorem warmOf_entryState (block : BlockContext) (st : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) : warmOf (entryState block st a tx t).substate = txWarm block a tx t := by
  funext x; cases x <;> rfl

/-- The transaction's ending words are the root frame's published ending: the same kind, and for a
finish or a revert the same gas left (and for a finish the same refund counter). A check on
published words. -/
def RootEnd.OfEnd : RootEnd → FrameEnd → Prop
  | .finished gl rf _, .finished gl' rf' => gl = gl' ∧ (rf : Int) = rf'
  | .reverted gl, .reverted gl' => gl = gl'
  | .halted, .halted => True
  | _, _ => False

/-- What settlement reads of a finished root result beyond its kind, gas left and refund that the
call tree's statements do not yet give: its logs are the published ones. Nothing for a revert or a
halt. (That no account was scheduled for self-destruction is a theorem, `CallTreeEnd.KeyTree.res_noSD`;
the touched-account sweep needs nothing on a fork without it: `SweepNeeds`.) -/
def RootEnd.Rest : RootEnd → Res → Prop
  | .finished _ _ L, r => ∀ out s, r = .finished out s → s.substate.logs = L
  | _, _ => True

/-- **A call tree of accepted keys is the transaction's top-level frame.** For every state the
transaction is admitted on whose target has the code, the root frame is `⟨0, context, entryState⟩`;
if the accesses `evs` replay on the transaction's initial accessed sets (`hw`, warmth), and on each
such state on whose entry view `evs` replay the tree's frames are linked with their gas rows and
residual gas words, its accesses are `evs`, and a finished result has the published logs (`hdet`),
then `RootRuns` holds: the frame's run is the composed result (`CallTreeGas.keyTree_acc_run`), it
ends as the root's published ending says (its kind, gas left and refund, from each frame's meter:
`FrameGas.Meters`, `meter_runWith`, whose gas-word match the replay gives, `Tree.acc_gas`), a
finished run leaves the view `evs` replays to, and it schedules no self-destruct
(`CallTreeEnd.KeyTree.res_noSD`: the linked frames are metered and create nothing).

Who discharges the hypotheses: `hp`, `hts`, the fork (EIP-2929 access, one gas dimension, no
touched-account sweep: every fork from Paris on); `hacc`, the verification of each frame's proof
against its key; `hend`, the transaction's ending words against the root frame's published ending
(a check on published words); `hw`, the block's read/write table: the warmth the touches of `evs`
publish replays from the transaction's accessed sets (`txWarm`, computed from the access list, the
fork's precompiles, the coinbase, the sender and the target); `hdet` is the call tree's frame
condition: on every admitted state on which the published accesses replay, the links
(`KeyTree.Linked`: guards, the observed words' table and code links, the call records; per frame
its gas rows, `FrameGas.Meters`, and the gas words the replay does not settle,
`CallTreeGas.Tree.GasRest`: the original word of every stored slot, the callees' emptiness and
delegation, the calls' entry failures and child endings), the accesses (`KeyTree.acc` is `evs`) and
`RootEnd.Rest` of the composed result. The recorded run of a transaction is an instance on its own
pre-state; the theorem that discharges it on every such state is not built. What it still needs:
the frames' accesses and links described by their published words alone (gas control on the gauge,
a child's context from its caller's call record, the callees' account words from the table; each
child is already read by the statement published for its call, `KeyFrame.call`), so that `KeyTree.acc` and `KeyTree.Linked` are the same on every state on which
the accesses replay; and `RootEnd.Rest`, the logs, as a function of the frames' published words
(each frame's `LOG` nodes in its environment, a successful child's logs after its own). -/
theorem keyTree_rootRuns {block : BlockContext} {tx : Jaune.Transaction} {t : Address} {code : ByteArray}
    {A : Transaction.Admitted → Prop} {evs : List Acc} {o : RootEnd} (hp : Priced block.rules)
    (hts : block.rules.settlement.touchedSweep = false)
    (T : KeyTree) (hacc : T.Accepted) (hend : o.OfEnd T.gw.fend)
    (hw : ∀ a, A a → ∃ w', Acc.wsteps (txWarm block a tx t) evs = some w')
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted),
      ¬ Clash ([] :: T.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      T.Linked ⟨0, context block st a tx t, entryState block st a tx t⟩ ∧
      T.acc ⟨0, context block st a tx t, entryState block st a tx t⟩ = some evs ∧
      ∀ r, T.toCall.res ⟨0, context block st a tx t, entryState block st a tx t⟩ = some r →
        o.Rest r) :
    RootRuns block tx t code A evs o
      (fun st a => [] :: T.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) := by
  intro st bout index a g hc hadm hA hcode hs
  rw [arunning_nil] at hcode
  obtain ⟨hl, ha, hrest⟩ := hdet st bout index a hc hadm hA hcode g hs
  obtain ⟨w', hw'⟩ := hw a hA
  rw [← warmOf_entryState block st] at hw'
  obtain ⟨r, hr, hrun, hv, hfe⟩ := keyTree_acc_run hc (List.mem_cons_self ..) T hacc _ hp hl ha hs hw'
    (fun x hx => List.mem_cons_of_mem _ hx)
  have hok := hrest r hr
  generalize T.gw.fend = fe at hend hfe
  cases o with
  | finished gl rf L =>
    cases fe with
    | finished gl' rf' =>
      obtain ⟨rfl, hrf⟩ := hend
      obtain ⟨out, s, rfl, hgl, hrf'⟩ := hfe
      have hL := hok out s rfl
      have hsd := toList_nil_of_noSD (KeyTree.res_noSD T _ _ hp hl hr (noSD_empty rfl) out s rfl)
      cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        rw [hf] at hrun
        cases x with
        | finished out' e =>
          simp only [Res.of, Res.finished.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          rw [← arunning_nil] at hf
          exact ⟨out', e, hf, (hv _ (strip e) rfl).1, hgl, hrf'.trans hrf.symm, hL, hsd,
            fun h => by rw [hts] at h; cases h⟩
        | reverted _ _ => cases hrun
        | halted _ _ => cases hrun
    | reverted _ => exact hend.elim
    | halted => exact hend.elim
  | reverted gl =>
    cases fe with
    | reverted gl' =>
      obtain ⟨out, s, rfl, hgl⟩ := hfe
      cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        rw [hf] at hrun
        cases x with
        | reverted out' e =>
          simp only [Res.of, Res.reverted.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          rw [← arunning_nil] at hf
          exact ⟨out', e, hf, hgl.trans hend.symm⟩
        | finished _ _ => cases hrun
        | halted _ _ => cases hrun
    | finished _ _ => exact hend.elim
    | halted => exact hend.elim
  | halted =>
    cases fe with
    | halted =>
      obtain ⟨v, rfl⟩ := hfe
      cases hf : Frame.run ⟨0, context block st a tx t, entryState block st a tx t⟩ with
      | error _ => rw [hf] at hrun; cases hrun
      | ok x =>
        cases x with
        | halted reason e => rw [← arunning_nil] at hf; exact ⟨reason, e, hf⟩
        | finished _ _ => rw [hf] at hrun; cases hrun
        | reverted _ _ => rw [hf] at hrun; cases hrun
    | finished _ _ => exact hend.elim
    | reverted _ => exact hend.elim

/-- **A transaction whose code runs as a call tree inhabits `TxStmt`**: `rootStmt` of the call
tree's `RootRuns` (`keyTree_rootRuns`), with the admission `A` and the sender `snd`. Who discharges
the hypotheses: as in `rootStmt` and `keyTree_rootRuns`; `hp`, `hts`, the fork; `hw`, the table's
warmth: `evs` replays from the accessed sets of the transaction sent by `snd` (`txWarm`). -/
noncomputable def treeStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (code : ByteArray) (m : OutW) (p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
    (A : Transaction.Admitted → Prop) (reads writes : List (Key × Val)) (D' : Bytes) (K : KeyTree)
    (hp : Priced block.rules) (hts : block.rules.settlement.touchedSweep = false) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hne : code.size ≠ 0 ∨ (tx.value.toU256 ≠ 0 → (credit T tx.value.toU256).balance ≠ 0))
    (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hacc : K.Accepted) (hend : o.OfEnd K.gw.fend)
    (hw : ∀ a : Transaction.Admitted, a.sender = snd → ∃ w', Acc.wsteps (txWarm block a tx t) evs = some w')
    (hdet : ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted),
      ¬ Clash ([] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) →
      Transaction.admit block st bout tx index = .ok a → A a → st.getCode t = code →
      ∀ g, Acc.steps (view (entryState block st a tx t).world.state) evs = some g →
      K.Linked ⟨0, context block st a tx t, entryState block st a tx t⟩ ∧
      K.acc ⟨0, context block st a tx t, entryState block st a tx t⟩ = some evs ∧
      ∀ r, K.toCall.res ⟨0, context block st a tx t, entryState block st a tx t⟩ = some r →
        o.Rest r)
    (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o) = some (reads, writes))
    (hSf : credit Sf (o.left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (o.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
      (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf o.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootStmt snd t code m p S T Sf Cf evs o (fun a => A a ∧ a.sender = snd)
    (fun st a => [] :: K.codes ⟨0, context block st a tx t, entryState block st a tx t⟩) reads writes D' hp.stateGas hto hauth
    hpre hne hdel hTc
    (fun st bout hc hm hS => (hadmit st bout hc hm hS).elim fun a ⟨h1, h2, h3, h4⟩ => ⟨a, h1, h2, h3, h4, h2⟩)
    (keyTree_rootRuns hp hts K hacc hend (fun a hA => hw a hA.2)
      (fun st bout index a hc hadm hA => hdet st bout index a hc hadm hA.1)) hnet hSf hCf hdep

#assert_std_axioms warmOf_entryState keyTree_rootRuns treeStmt

end Dreggference.Evm.TxTreeStmt
