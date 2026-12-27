-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockStateTable
import Dreggference.Evm.SysStmt
import Dreggference.Evm.TxCallStmt
import Dreggference.Evm.TxPlainTmpl

/-!
# A whole block as one flat proof

`block_flat` is what an accepted flat block proof means: Jaune's `Block.runBody` of a real block
succeeds between its parent's state root and its own, for a block every operation of whose body
(`Body.operations`) has a statement in one of the forms below, and the statements chain
(`BlockLog.OutStmts`: each starts from the block output's words the one before it ends at,
`BlockLog.OutW`). That they chain is a theorem (`OutStmts.chained`), not a hypothesis: the forms'
`pre` and `post` are the words between operations, which carry the gas, blob gas, receipts and
deposits from the first operation to the deposit-request step and the requests to the end.

The forms, by operation (each a `BlockLog.OpStmt`, the transactions' through `TxStmt.op`):

| operation | form |
| --- | --- |
| beacon-roots and history-storage calls | `SysStmt.sysStmt` with `Q := m.Holds` (`OutW.Holds.withBuilder`) |
| a call that runs code | `TxTreeStmt.rootStmt`, `treeStmt` (a call tree), `TxCallStmt.callStmt` (a frame circuit) |
| a set-code call, its tuples skipped or applied to nonempty authorities | `TxTreeStmt.rootCore` with `TxAuth.Auths` |
| a call to a delegating target (EIP-7702) | `TxTreeStmt.delStmt` |
| a call to a precompile | `TxTreeStmt.preStmt` (`rootCore` with `pc`; its `RootRuns` is the precompile's run) |
| a call to a codeless target | `TxTreeStmt.noCodeStmt`, `TxPlainTmpl.plainStmt`, `tmplStmt`, `tmplStmt_legacy` |
| withdrawals | `BlockLog.withdrawalsStmt` with `Q := m.Holds` (`OutW.Holds.withWd`) |
| deposit requests | `SysStmt.depositStmt` (no hypothesis) |
| withdrawal-request and consolidation calls | `SysStmt.requestStmt` |
| access-list build and limit | `SysStmt.buildStmt` (`OutW.Holds.withList`), `SysStmt.limitStmt` (`limit_none`) |

`OutStmts.fold_out`: the block output after the fold holds the words the last statement ends at,
so the block's gas used, blob gas used, receipt count, deposits and requests are the chained words
`e` (`block_flat` concludes it beside the state root).
-/

namespace Dreggference.Evm.BlockFlat

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds Dreggference.Evm.TrieCircuit
open Dreggference.Evm.BlockLog Dreggference.Evm.BlockState Dreggference.Evm.BlockTable
open Dreggference.Evm.BlockStateTable Dreggference.Evm.BlockTrie
open Dsig.Piop.MemCheck (Valid)
set_option autoImplicit false

/-- **The block output after the fold holds the last words.** For statements from the words `m`
to `e` that fit the log `cur`, a prefix whose output holds `m`, whose state agrees with `cur`, and
along which no two of what the statements hash collide (`Stmts.seenAlong`), every result of
Jaune's fold of `Body.step` over the operations holds `e`. -/
theorem OutStmts.fold_out {block : BlockContext} (hR : StateInv.Rules block.rules) :
    ∀ {m e : OutW} {ops : List BodyOperation} (c : OutStmts X block m ops e) (cur : List (Key × Val))
      (p q : Body.Prefix), StateInv.StateOk X p.state → c.stmts.Fits cur m.Holds → m.Holds p.toBlockOutput →
      (∀ k v, look cur k = some v → view p.state k = v) → ¬ Clash (c.stmts.seenAlong p) →
      ops.foldlM (Body.step block) p = .ok q → e.Holds q.toBlockOutput
  | _, _, _, .nil _, _, p, q, _, _, hm, _, _, hq => by
    cases hq; exact hm
  | _, _, _, .cons s _ hpost c, cur, p, q, hI, hfit, hm, hcur, hc, hq => by
    obtain ⟨hpre, hreads, hrest⟩ := hfit
    simp only [OutStmts.stmts, Stmts.seenAlong] at hc
    obtain ⟨p', hstep, hp', hv⟩ := s.run p hI (fun e he => hcur e.1 e.2 (hreads e he)) (hpre _ hm)
      (fun cl => hc (cl.append_left _))
    simp only [hstep] at hc
    rw [List.foldlM_cons, hstep] at hq
    have hcur' : ∀ k v, look (cur ++ s.writes) k = some v → view p'.state k = v := by
      rw [hv]; exact agree_append hcur
    exact OutStmts.fold_out hR c (cur ++ s.writes) p' q (StateInv.Body.step_ok hR hI hstep)
      ((c.stmts.fits_iff _ _).2 ⟨((c.stmts.fits_iff _ _).1 hrest).1, c.chained⟩) (hpost _ hp') hcur'
      (fun cl => hc (cl.append_right _)) hq

#assert_std_axioms OutStmts.fold_out

/-- **A flat block proof: a real block between its parent's state root and its own.** For every
accepted witness of the block's state circuit `stateCircuit B`, every block whose transactions
Jaune decodes to `txs`, statements for every operation of its body that start from the empty
block output's words and chain (`c : OutStmts … OutW.init … e`), operations' records whose
read/write table checks (`hv`, the state circuit's entries before and after as its first and last
entries) and of which each statement's reads and writes are part (`hops`), and every parent state a
trie with the circuit's public root before holds: the witness spells the openings `P` of the
touched accounts and slots under the root before, with their log `L` (`BlockS.openB`,
`BlockS.openLog`: what its words spell), and either two of the byte strings the block's statements hash have one Keccak-256 digest (`BlockTrie.blockSeen` of the
parent's state and of the state after the body, and what the operations' statements hash along
Jaune's fold, `Stmts.seenAlong`: the codes each compares with words), or Jaune's
`Block.runBody` succeeds, a trie holds the state after it, every
trie holding that state has the circuit's public root after, and the block output after it holds
the chained words `e` (the block's gas used `e.gas`, blob gas used `e.blob`, `e.txs` receipts,
the deposits `e.deps` and the requests `e.reqs`).

The chain itself is no hypothesis (`OutStmts.chained`). What a flat block proof still assumes, and
who discharges it:

* The state circuit and the table. `hB`: the receiver computes `B.ok` from the bytes it is sent
  (`BlockStateKey.receive`, `block_state_table_bytes`). `hsat`: the verifier of the flat proof.
  `hv`: the read/write table's memory check (`Dsig.Compiler.SlabMemory`), over the records the
  operations' templates publish; `hops`: that each template publishes its statement's reads and
  writes as its records (by `rfl` for `tmplStmt`, `TxPlainTmpl.tmplStmt_reads`). `hT0`, `hr0`:
  the parent's state root, from the chain. `hdec`: Jaune's decoding of the block's transactions.
* Transactions (each statement's own hypotheses):
  - the top-level frame, `RootRuns`: a frame circuit (`TxCallStmt.callStmt` through
    `frameRuns_rootRuns`; one frame, WETH9's `transfer` instantiated), or a call tree
    (`TxTreeStmt.treeStmt`, whose `hdet` on every admitted state no theorem yet discharges. The
    root's gas left and refund come from its published ending (`hend`, a check on published
    words; `CallTreeGas.keyTree_acc_run` proves the composed result ends so, from each frame's
    gas rows `FrameGas.Meters` and `SymMeter.Tree.meter_runWith`; `hw`, the transaction's accesses
    replay on its initial accessed sets `TxTreeStmt.txWarm`, a check on published words);
    `hdet` holds the links with each frame's gas rows and the gas words the replay does not settle
    (`KeyTree.Linked` with `CallTreeGas.Tree.GasRest`: original words, the callees' account words,
    the call records' child endings), that the tree's accesses are `evs` (`KeyTree.acc`), and a
    finished result's logs (`RootEnd.Rest`, which `ReceiptRuns.treeStmt_of_receipt` computes from the
    root key's local logs and one row of logs per call; that it schedules no self-destruct is
    `CallTreeEnd.KeyTree.res_noSD`); the touched-account sweep is
    asked only of forks that sweep (`SweepNeeds`). Built towards it: a path frame's environment is
    a function of its published words (`CallTree.keyStmt`, `SymLoads`); every instruction a frame
    runs reads the world's state only at the keys its accesses record or the recipient's existence
    (`CallTreeSwap`, `CallTreeAcc.step_swap`); warmth is a word of the replay (`TxAccess.Acc.touch`,
    `Acc.wsteps`; what each instruction and the frame boundary do to Jaune's accessed sets:
    `SymWarm`), and the replay of a frame's accesses, words and warmth, gives every warmth,
    current-word and cold-bit clause of its gas-word match (`CallTreeGas.Tree.acc_gas`). Open: the
    accesses and links described by the published
    words alone, and with them the calls' rows of logs, the same on every replay); none
    for a codeless
    target (`TxTreeStmt.emptyRuns` is proved); for a delegating target, the delegate's frame; for
    a precompile target (`preStmt`), the precompile's run at entry, a circuit per precompile (none
    built); a frame of the tree supplied as basic-block instances (`Seg.segStmt`) holds each
    instance's published words to `KeyRest` (the receiver's links, call data and storage checks)
    and its memory accesses to the frame's part of the block's read/write table
    (`KeyFrame.mtab`, `Seg.MemTable.Holds`: the table's memory check over the records the
    instances publish, from which `Seg.chain_mems` gives every memory record a path frame's
    `KeyHyp.mems` states);
  - admission, `hadmit`, over every state with the sender's words and every block output holding
    the chained words: `TxEnvelope.admit_eip1559`, `TxPlainCircuit.admit_legacy` and (Berlin on)
    `TxAdmit.admit_eip2930`, `TxAdmit.admit_eip4844`, `TxAdmit.admit_eip7702`, from checks on words
    (senders without code or with a designator) and the signature, `recoverSender = .ok snd`
    (`hrec` of each admission theorem and of `tmplStmt`). `TxSigLink.senders_linked` gives it for
    every transaction of a block, of every kind, from one linked `sidecar` batch of secp256k1
    recoveries and the `n` signature circuits (`TxSigCircuit.sigCircuit len`, one per signing
    payload length, the payload's bytes public), and `senders_of_opening` from the sidecar
    verifier's checks against the MACs the receiver computes from the circuits' words; the group
    law is proved in `dsig-v2/lean-real`
    (`DsigReal.EvmSigners.senders_linked'`, `senders_of_opening'`: no curve hypothesis). What it
    leaves to the receiver is `TxSigCircuit.Decoded`: each circuit's published payload is
    `TxSig.sigPayload` of the transaction `hdec` decodes from the block body (the transaction's
    RLP without its signature, re-headed), with its `r`, `s` and parity. `evm-sig-emit` decides
    every such hypothesis on the three recorded blocks (854 of 854 transactions);
  - a set-code transaction's `Auths`: each tuple's words, its authority's recovery
    (`recoverAuthority`, a signature circuit as for the sender) and the authority's words read
    after preparation;
  - `hnet`: the read/write table (`Acc.net` of the transaction's accesses on the published words);
  - `hTc`, `hdelC`, `hcode`, `hne`, `hSf`, `hCf`, `hTe`, `hdep`: computations on published words
    or the fork
    (code hashes, designators, nonemptiness, the deposit events' layout);
  - `hsg`, `hto`, `hauth`, `hen`, `hpre`: the fork and the transaction's decoding; `tmplStmt`'s word
    equations and `hG0` (its gas-before word is the chained gas): the decoding and the chain.
* System and request calls: `SysRuns` of the beacon-roots, history-storage, withdrawal-request
  and consolidation contracts: a frame circuit or call tree of each lifted contract (none built);
  `hnet`, `hTc`, `hdel`, `hpre`, `hne`: the table and words; `hdata`: the header.
* Withdrawals: `WdOk`, that no credit wraps a nonzero balance to zero (words); a credit that
  leaves an account empty found it absent (`NoEmpty`). Deposit requests and the
  access-list build: nothing. The access-list limit: `limit_none` on every fork without a block
  access list (Prague to BPO2).
* The state between operations: `hR`, the fork is Paris or later without state gas
  (`StateInv.Rules`: decided on the fork); `hI`, the parent state keeps `StateInv.StateOk X`:
  `NoEmpty` (EIP-161: no empty account in Jaune's state map) and `StorInv X` (no account outside
  the public set `X`, EIP-7610's accounts on mainnet, with nonce 0 and no code holds storage),
  from the chain: `block_flat` concludes both of the state after the block, through
  `StateInvBody.Body.step_ok` (every operation kind, proved on Jaune's own functions, the frame
  driver by induction: `StateInvFrame.Frame.runTop_inv`). The three recorded pre-states satisfy
  both with `X` empty (`evm-block-replay --ops`). Every statement's `run` may assume both of the
  state it runs on. `noCodeStmt`'s `hTe` holds on every fork without the touched-account sweep.
* Contract creation transactions: `TxCreate.createStmt`, whose init frame is `InitRuns` (a frame
  circuit or call tree for the transaction's data as code, none built), with `hN` (the new address
  as Keccak-256 of the sender and nonce), `hX` (it is outside `X`), `hWn`, `hWf` (words), and the
  deposit (200 gas per byte, the size limit, the `0xEF` prefix) computed in `InitEnd.top`;
  `TxCreate.collideStmt` when the new address already has code or a nonce (no frame hypothesis).
* Not covered by any form: a set-code tuple whose code write erases a
  nonempty authority (the zero address delegated by an authority with a designator and neither
  nonce nor balance); the kinds `OpCensus` reports as `none`. A tuple applied to an authority
  absent from the state map is `TxAuth.Auths.apply` with the empty account's words: under
  `NoEmpty` it pays no refund and the authority held no storage. -/
theorem block_flat (B : BlockS) (hB : B.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (stateCircuit B).Sat pubIo w)
    {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    {e : OutW}
    (c : OutStmts X (initBlockContext fork parent blk.header) OutW.init
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals) e)
    (ops : List (List Rec))
    (hops : List.Forall₂ (fun x y => (∀ e ∈ x.1, e ∈ y.1) ∧ x.2 = y.2) c.stmts.trace (trace ops))
    (hv : Valid ((B.log w).flatMap entBefore) (accesses 0 ops) ((B.log w).flatMap entAfter))
    (T0 : Node) (hT0 : Holds T0 parent.state) (hr0 : rootOf T0 = pubBytes pubIo 0)
    (hR : StateInv.Rules (initBlockContext fork parent blk.header).rules)
    (hI : StateInv.StateOk X parent.state) :
    ∃ (L : List AcctLog) (P : Node), L = B.openLog w ∧ P = B.openB w ∧ Opened (pubBytes pubIo 0) P L ∧
      (Clash (blockSeen L P T0 parent.state (bodyState fork parent blk) ++
        c.stmts.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q, Block.runBody fork parent blk = .ok q ∧ (∃ T', Holds T' q.state) ∧
        (∀ U, Holds U q.state → rootOf U = pubBytes pubIo 1) ∧ e.Holds q.toBlockOutput ∧
        StateInv.StateOk X q.state) := by
  obtain ⟨L, P, P', hL, hP, _, ho, hcl, hr', hbe, haf, _⟩ := state_proved B hB hsat
  refine ⟨L, P, hL, hP, ho, ?_⟩
  by_cases hc : Clash (blockSeen L P T0 parent.state (bodyState fork parent blk) ++
    c.stmts.seenAlong (Body.Prefix.init parent.state))
  · exact .inl hc
  right
  -- the log the statements fit, and its last entries
  have hb : (((B.log w).flatMap entBefore).map (·.1)).Nodup := by
    rw [← hbe]; exact Dreggference.Evm.BlockTrie.before_keys_nodup ho.addrs ho.slots
  obtain ⟨hmv, hlastT⟩ := memValid_of_valid _ _ ops hb hv
  have hfit : c.stmts.Fits ((B.log w).flatMap entBefore) OutW.init.Holds :=
    (c.stmts.fits_iff _ _).2 ⟨memValid_of_sub _ _ _ hops hmv, c.chained⟩
  have hw : c.stmts.writes = ops.flatMap recWrites := by
    rw [writes_eq_trace, flatMap_snd_of_forall₂ hops, trace_writes]
  have hlast : ∀ k, look ((B.log w).flatMap entBefore ++ c.stmts.writes) k = look ((B.log w).flatMap entAfter) k :=
    fun k => by rw [hw, ← hlastT k, lookup_eq_look _ (by rw [keys_after]; exact hb)]
  rw [← hbe] at hfit hlast
  rw [← haf] at hlast
  rcases block_root hdec c.stmts OutW.init.Holds L hfit OutW.init_holds hlast ho hcl T0 hT0 hr0 hR hI with
    hc' | ⟨q, T', hq, hH, _, hU⟩
  · exact absurd hc' hc
  have hqf := hq
  rw [Block.runBody_eq_runStreaming] at hqf
  simp only [Body.runStreaming, hdec, bind, Except.bind] at hqf
  have hIq : StateInv.StateOk X q.state := StateInv.Body.fold_ok hR _ hI hqf
  refine ⟨q, hq, ⟨T', hH⟩, fun U hU' => (hU U hU').trans hr', ?_, hIq⟩
  -- the fold that `Block.runBody` runs, from the parent's state
  have nb1 : ¬ Clash (blockSeen L P T0 parent.state (bodyState fork parent blk)) := fun cl => hc (cl.append_left _)
  have hqv := covers_blockSeen L P T0 parent.state (bodyState fork parent blk)
  have href : Refines P T0 := opened_refines_in nb1 ho hT0 hr0 hqv.opened hqv.honest
  have hbefore : ∀ k v, look (before L) k = some v → view parent.state k = v :=
    before_agrees nb1 ho hT0 href hqv
  exact OutStmts.fold_out hR c _ (Body.Prefix.init parent.state) q hI hfit OutW.init_holds hbefore
    (fun cl => hc (cl.append_right _)) hqf

#assert_std_axioms block_flat

end Dreggference.Evm.BlockFlat
