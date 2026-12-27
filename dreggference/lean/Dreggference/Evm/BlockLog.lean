-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeGas
import Dreggference.Evm.TxAuth
import Dreggference.Evm.TxEnvelope

/-!
# A block's access log: every operation of a block body between two states, as words

A block body is Jaune's fold of `Body.step` over the pre-execution system calls, the
transactions, the withdrawals, the request calls and the access-list steps
(`Body.operations`, run by `Block.runBody`). This module states what it takes for that fold to be
one statement between the state before the block and the state after it, with every touched
account and storage slot read once before the block and written once after it.

**Views.** What a state trie holds of a state, key by key (`view`): at `.acct a` the account's
nonce, balance and code hash (`AcctW`; the storage root is a function of the slots), at
`.slot a x` the word of slot `x` of `a` (zero when absent). `holds_congr`: two states with one
view are held by the same tries, unless two of their codes have one Keccak-256 digest.

**What an operation's statement exposes** (`OpStmt`): its reads and writes as `(key, word)` lists,
and a predicate on the block output before and after it (gas counters and the other non-state
parts of Jaune's `Body.Prefix`), and the requests for its code checker. The checker hashes each
input and tests the recorded replies. `OpStmt.run` proves that for every prefix whose state has the read
words at the read keys, whose block output meets `pre`, and among whose `seen` no two byte strings
have one Keccak-256 digest, `Body.step` succeeds, the output meets
`post`, and the view after is the view before updated by the writes (`upd`). This is a frame
condition: the operation changes nothing outside its writes, and what it writes depends on the
state only through its reads. `TxStmt` is the same for one transaction, stated on
`Transaction.run`; `TxStmt.op` makes it an `OpStmt`.

**The log.** `look cur k` is the last entry for `k` in a list of entries; a block's log is its
`before` entries (each touched key's word before the block) followed by every operation's writes
in order. `Stmts.Fits`: each operation's reads are what the log says at its position (the last
write before it, or the `before` entry), and each `post` gives the next `pre`.

* `fold_view`: such statements make Jaune's fold succeed, and the view after it is the view
  before updated by all writes in order; or two of what the statements hash on the prefixes the
  fold reaches collide (`Stmts.seenAlong`).
* `runBody_view`: the same for `Block.runBody`, the whole body of a block.
* `upd_after`: the writes in order and the `after` entries (one per key, the last write) update a
  view the same way when the `after` entries are the log's last entries.
* `withdrawalsStmt`: the withdrawals step as an `OpStmt`. A plain transfer's is
  `TxPlainTmpl.plainStmt`.

The trie side (openings of the touched keys once before the block, one write per touched key
after it) is `BlockTrie`.
-/

/-! ## The access sequences and frame entries that determine the code checks -/

namespace Dreggference.Evm.TxTreeStmt

open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.Sym
open Dreggference.Evm.TxAuth (AuthW authAcc authR authSnd)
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

/-- The delegate's account read, when the target's code designates one. -/
def delAcc : Option (Address × AcctW) → List Acc
  | none => []
  | some (d, D) => [.rd (.acct d) (.acct D)]

end Dreggference.Evm.TxTreeStmt

namespace Dreggference.Evm.TxCreate

open Jaune
open Dreggference.Evm.TxEnvelope
open Dreggference.Evm.TxAuth (xferWorld)
set_option autoImplicit false

section
variable (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The address a creation transaction creates: Keccak-256 of the sender and the nonce. -/
def newAddr : Address := computeContractAddress a.sender tx.nonce

/-- The creation's top-level message: no call data, the transaction's data as the code. -/
def cmessage : Message :=
  { message block st a tx (newAddr a tx) with
    context := { context block st a tx (newAddr a tx) with calldata := [], code := ⟨⟨tx.data⟩⟩ }
    kind := .create, codeAddress := none, target := none }

/-- The checkpoint the init frame rolls back to: the world after preparation. -/
def ccheckpoint : Frame.State :=
  (cmessage block st a tx).initialCheckpoint ⟨charged block st a tx, .empty, .emptyWithCapacity⟩
    (warmAddresses block a tx (newAddr a tx)) (warmKeys tx) .emptyWithCapacity .emptyWithCapacity

/-- What `Transaction.prepare` gives a creation. -/
def cprepared : Transaction.Prepared :=
  ⟨a.blockOutput, a.sender, a.effectiveGasPrice, a.txBlobGasUsed, a.calldataFloorGasCost,
    ⟨cmessage block st a tx, ccheckpoint block st a tx, tx.authorizationList⟩⟩

/-- The init frame. -/
def cframe : Frame := ⟨cmessage block st a tx, ccheckpoint block st a tx⟩

/-- The world the init code starts on: the new address set up, then the value moved to it. -/
def cworld : World :=
  xferWorld a tx (newAddr a tx) ((ccheckpoint block st a tx).world.createSetUp (newAddr a tx))

/-- The running init frame. -/
def crunning : Frame.Running :=
  Frame.entered (cframe block st a tx) (ccheckpoint block st a tx) (cworld block st a tx)

end

end Dreggference.Evm.TxCreate

namespace Dreggference.Evm.SysStmt

open Jaune
set_option autoImplicit false

/-! ## The system frame -/

section
variable (block : BlockContext) (st : State) (target : Address) (code : ByteArray) (data : Bytes)

/-- The system call's top-level frame, as Jaune's `TopLevel.systemInput` builds it. -/
def sysFrame : Frame :=
  ⟨(TopLevel.systemInput block st target code data).message,
    (TopLevel.systemInput block st target code data).checkpoint⟩

/-- The running frame at the system contract's first instruction. -/
def sysRunning : Frame.Running :=
  Frame.entered (sysFrame block st target code data) (sysFrame block st target code data).checkpoint
    (sysFrame block st target code data).checkpoint.world

end

end Dreggference.Evm.SysStmt

namespace Dreggference.Evm.BlockLog
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
set_option autoImplicit false

open Dreggference.Evm.StateInv (StateOk Rules)

/- `X`: the exception set of `StorInv` (EIP-7610's accounts on mainnet): statements may assume
`StateOk X` of the state they run on, and the block keeps it (`Body.step_ok`). -/
variable {X : Address → Prop}
/-! ## What an operation's statement exposes -/

open Dreggference.Evm.Sym (KeyTree)
open Dreggference.Evm.TxAuth (AuthW Auths arunning acp authCodes)
open Dreggference.Evm.TxEnvelope (charged prepared)
open Dreggference.Evm.TxTreeStmt (RootEnd txAcc delAcc)
open Dreggference.Evm.TxCreate (newAddr crunning)
open Dreggference.Evm.SysStmt (sysRunning)

/-- A proof with no code lookups needs no exception. Otherwise the same accepted
tree generates every list from the frame entry computed on that input. The empty
code is the comparison used to test an account for emptiness. -/
def FrameQueries {ι : Type} (entry : ι → Frame.Running) (seen : ι → List Raw) : Prop :=
  (∀ i, seen i = []) ∨ ∃ K : KeyTree, K.Accepted ∧ ∀ i, seen i = [] :: K.codes (entry i)

/-- The full query schedule of a transaction. The sender is read from the account
table. A root frame compares the target and any delegate to the words in the
transaction's checked accesses. Only a successful admission supplies the checkpoint,
authorization walk and frame entry. Creation uses its own init frame. -/
inductive TxQueries (block : BlockContext) (tx : Jaune.Transaction) (index : Nat)
    (reads writes : List (Key × Val)) : (State → BlockOutput → List Raw) → Prop where
  | plain (snd t : Address) (S T : AcctW) (hto : tx.type.to? = some t)
      (hs : (.acct snd, .acct S) ∈ reads) (ht : (.acct t, .acct T) ∈ reads) (hempty : T.code = kec []) :
      TxQueries block tx index reads writes
        (fun st _ => [[], (st.get snd).code.data.toList, (st.get t).code.data.toList])
  | root (snd t : Address) (C code : ByteArray) (dl : Option (Address × AcctW)) (ws : List AuthW)
      (p : Nat) (S T Sf Cf : AcctW) (evs : List Acc) (o : RootEnd)
      (rs : State → Transaction.Admitted → List Raw)
      (hto : tx.type.to? = some t) (ha : Auths block.chainId tx.authorizationList ws)
      (hdel : block.rules.delegatedCodeAddress C = dl.map Prod.fst)
      (ht : T.code = kec C.data.toList)
      (hd : match dl with | none => C = code | some (_, D) => D.code = kec code.data.toList)
      (hnet : Acc.net (txAcc block tx snd t p S T Sf Cf evs o (delAcc dl) ws) = some (reads, writes))
      (hf : FrameQueries (fun i : State × Transaction.Admitted =>
        arunning block i.1 i.2 tx t ws (dl.map Prod.fst)) (fun i => rs i.1 i.2)) :
      TxQueries block tx index reads writes (fun st bout =>
        [] :: (st.get snd).code.data.toList :: C.data.toList :: code.data.toList ::
          match Transaction.admit block st bout tx index with
          | .ok a => codeBytes (acp block st a tx t ws).world.state ++
              authCodes ws (prepared block st a tx t).input.checkpoint ++ rs st a
          | .error _ => [])
  | create (snd : Address) (S : AcctW) (rs : State → Transaction.Admitted → List Raw)
      (hto : tx.type.to? = none) (hs : (.acct snd, .acct S) ∈ reads)
      (hf : FrameQueries (fun i : State × Transaction.Admitted =>
        crunning block i.1 i.2 tx) (fun i => rs i.1 i.2)) :
      TxQueries block tx index reads writes (fun st bout => [] :: (st.get snd).code.data.toList ::
        match Transaction.admit block st bout tx index with
        | .ok a => ((charged block st a tx).get (newAddr a tx)).code.data.toList :: rs st a
        | .error _ => [])
  | occupied (snd : Address) (S : AcctW) (hto : tx.type.to? = none) (hs : (.acct snd, .acct S) ∈ reads) :
      TxQueries block tx index reads writes (fun st _ => [[], (st.get snd).code.data.toList])

/-- System calls compare exactly the target's state code and the code keyed by
the target's account read, followed by the checks at that system frame. -/
def SystemQueries (block : BlockContext) (target : Address) (input : Except TransitionError Bytes)
    (reads writes : List (Key × Val)) (requests : Body.Prefix → List Raw) : Prop :=
  ∃ (data : Bytes) (code : ByteArray) (T : AcctW) (evs : List Acc) (keep : Bool) (seen : State → List Raw),
    input = .ok data ∧ T.code = kec code.data.toList ∧
    Acc.net [.rd (.acct target) (.acct T), .frame evs keep] = some (reads, writes) ∧
    FrameQueries (fun st => sysRunning block st target code data) seen ∧
    ∀ p, requests p = (p.state.get target).code.data.toList :: code.data.toList :: seen p.state

/-- Provenance is a constraint on the whole function, before a prefix is chosen.
Only frame-bearing operations can request code comparisons. -/
def RequestsFor (block : BlockContext) (op : BodyOperation) (reads writes : List (Key × Val))
    (requests : Body.Prefix → List Raw) : Prop :=
  match op with
  | .transaction tx index => ∃ seen, TxQueries block tx index reads writes seen ∧
      ∀ p, requests p = seen p.state p.toBlockOutput
  | .systemCall target data _ => SystemQueries block target data reads writes requests
  | .requestCall _ target _ => SystemQueries block target (.ok []) reads writes requests
  | _ => ∀ p, requests p = []

/-- The operation proof's code check. Every request records both the code and the
digest computed for it. These are proof-side queries, independent of EVM SHA3 opcodes. -/
def codeQueries (xs : List Raw) : List (Raw × Raw) :=
  xs.map fun x => (x, kec x)

/-- A digest may be reused only for the same code. Compare the replies that were logged. -/
def consistent (log : List (Raw × Raw)) : Bool :=
  log.all fun a => log.all fun b => decide (a.2 = b.2 → a.1 = b.1)

theorem consistent_queries (xs : List Raw) :
    consistent (codeQueries xs) = true ↔ ¬ Clash xs := by
  simp only [consistent, codeQueries, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro h ⟨x, hx, y, hy, ne, eq⟩
    exact ne (h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ eq)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ eq
    exact Classical.byContradiction fun ne => h ⟨x, hx, y, hy, ne, eq⟩

/-- A negative answer on the *computed* replies identifies a clash in this
exact list. The implication does not apply to arbitrary supplied replies. -/
theorem clash_of_rejected {xs : List Raw} (h : consistent (codeQueries xs) = false) :
    Clash xs := by
  apply Classical.byContradiction; intro hc
  rw [(consistent_queries xs).2 hc] at h
  cases h

/-- The checker permits repeated code and rejects a changed input with a copied reply. -/
#tooth rejects_copied_digest : ∀ x y : Raw, x ≠ y →
    consistent (codeQueries [x, x]) = true ∧ consistent [(x, kec x), (y, kec x)] = false := by
  intro x y ne
  simp [consistent, codeQueries, ne, Ne.symm ne]

/-- The proof of an operation specifies the code requests to issue at the incoming prefix.
The execution obligation consumes a successful check of their computed replies. -/
structure OpStmt (X : Address → Prop) (block : BlockContext) (op : BodyOperation) where
  reads : List (Key × Val)
  writes : List (Key × Val)
  pre : BlockOutput → Prop
  post : BlockOutput → Prop
  requests : Body.Prefix → List Raw
  located : RequestsFor block op reads writes requests
  checked : ∀ p : Body.Prefix, StateOk X p.state → (∀ e ∈ reads, view p.state e.1 = e.2) →
    pre p.toBlockOutput → consistent (codeQueries (requests p)) = true →
    ∃ p', Body.step block p op = .ok p' ∧ post p'.toBlockOutput ∧ view p'.state = upd (view p.state) writes

namespace OpStmt

variable {block : BlockContext} {op : BodyOperation} (s : OpStmt X block op)

/-- The transcript at exactly the prefix where the operation is attempted. -/
def transcript (p : Body.Prefix) := codeQueries (s.requests p)

/-- Callers see only inputs of the computed transcript. -/
def seen (p : Body.Prefix) := (s.transcript p).map Prod.fst

theorem seen_eq (p : Body.Prefix) : s.seen p = s.requests p := by
  simp [seen, transcript, codeQueries, List.map_map, Function.comp_def]

theorem run (p : Body.Prefix) (ok : StateOk X p.state) (hr : ∀ e ∈ s.reads, view p.state e.1 = e.2)
    (hp : s.pre p.toBlockOutput) (hc : ¬ Clash (s.seen p)) :
    ∃ p', Body.step block p op = .ok p' ∧ s.post p'.toBlockOutput ∧
      view p'.state = upd (view p.state) s.writes := by
  rw [s.seen_eq] at hc
  exact s.checked p ok hr hp ((consistent_queries _).mpr hc)

end OpStmt

/-- Even a prefix with no execution obligations cannot be used to attach a pair
of arbitrary collision candidates to withdrawals. -/
#tooth no_withdrawal_queries : ∀ (block : BlockContext) (ws : List Withdrawal) (index : Nat)
    (s : OpStmt X block (.withdrawals ws index)) (p : Body.Prefix) (x : Raw), x ∉ s.seen p := by
  intro block ws index s p x
  have h : s.requests p = [] := s.located p
  rw [s.seen_eq, h]
  exact List.not_mem_nil

#assert_std_axioms no_withdrawal_queries

/-- **A transaction's statement**: as `OpStmt`, on Jaune's `Transaction.run`. This is what a
per-transaction circuit's theorem must give the block: the words it reads (its read set), the
words it writes (its write set), the block output it needs (the gas the block has used so far,
for admission) and the one it leaves, and the frame condition: nothing else of the state changes,
and what it writes depends on the state only through what it reads. -/
structure TxStmt (X : Address → Prop) (block : BlockContext) (tx : Jaune.Transaction) (index : Nat) where
  reads : List (Key × Val)
  writes : List (Key × Val)
  pre : BlockOutput → Prop
  post : BlockOutput → Prop
  seen : State → BlockOutput → List Raw
  located : TxQueries block tx index reads writes seen
  run : ∀ (st : State) (bout : BlockOutput), StateOk X st → (∀ e ∈ reads, view st e.1 = e.2) →
    pre bout → ¬ Clash (seen st bout) →
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧ post out' ∧
      view r.state = upd (view st) writes

/-- A transaction's statement is its operation's. -/
def TxStmt.op {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (s : TxStmt X block tx index) :
    OpStmt X block (.transaction tx index) where
  reads := s.reads
  writes := s.writes
  pre := s.pre
  post := s.post
  requests := fun p => s.seen p.state p.toBlockOutput
  located := ⟨s.seen, s.located, fun _ => rfl⟩
  checked := fun p hI hr hp hc => by
    have hc := (consistent_queries _).mp hc
    obtain ⟨r, out', hrun, hpost, hv⟩ := s.run p.state p.toBlockOutput hI hr hp hc
    refine ⟨Body.Prefix.ofBlockOutput r.state out', ?_, hpost, hv⟩
    simp only [Body.step, Body.stepWith, hrun, bind, Except.bind, pure, Except.pure]

/-- Statements for a list of operations. -/
inductive Stmts (X : Address → Prop) (block : BlockContext) : List BodyOperation → Type
  | nil : Stmts X block []
  | cons {op : BodyOperation} {ops : List BodyOperation} : OpStmt X block op → Stmts X block ops →
      Stmts X block (op :: ops)

/-- Every write, in order. -/
def Stmts.writes {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops → List (Key × Val)
  | _, .nil => []
  | _, .cons s ss => s.writes ++ ss.writes

/-- What the statements hash along Jaune's fold from the prefix `p`: each statement's `seen` on the
prefix the fold has reached before its operation, as far as the fold goes. -/
def Stmts.seenAlong {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops → Body.Prefix → List Raw
  | _, .nil, _ => []
  | _, @Stmts.cons _ _ op _ s ss, p => s.seen p ++
    match Body.step block p op with
    | .ok p' => ss.seenAlong p'
    | .error _ => []

/-- Which operation requested a particular input? Descending past a statement
requires a successful step on exactly its incoming prefix. At that statement the
whole request schedule must be justified by its code and access evidence. -/
def Stmts.Requested {block : BlockContext} :
    {ops : List BodyOperation} → Stmts X block ops → Body.Prefix → Raw → Prop
  | _, .nil, _, _ => False
  | _, @Stmts.cons _ _ op _ s ss, p, x =>
      (RequestsFor block op s.reads s.writes s.requests ∧ x ∈ s.requests p) ∨
      ∃ q, Body.step block p op = .ok q ∧ ss.Requested q x

theorem Stmts.mem_seenAlong {block : BlockContext} {ops : List BodyOperation}
    (ss : Stmts X block ops) (p : Body.Prefix) (x : Raw) :
    x ∈ ss.seenAlong p ↔ ss.Requested p x := by
  induction ss generalizing p with
  | nil => simp [seenAlong, Requested]
  | @cons op _ s ss ih =>
    simp only [seenAlong, List.mem_append, Requested, s.seen_eq, s.located, true_and]
    cases Body.step block p op <;> simp [ih]

/-- The collision exceptions in the block theorems also contain inputs from
trie openings. Each side outside those inputs has a reached operation as its
source, including when the other side came from a trie. -/
theorem Stmts.clash_sources {block : BlockContext} {ops : List BodyOperation}
    (ss : Stmts X block ops) (p : Body.Prefix) (other : List Raw)
    (h : Clash (other ++ ss.seenAlong p)) :
    ∃ x y, x ≠ y ∧ kec x = kec y ∧ (x ∈ other ∨ ss.Requested p x) ∧
      (y ∈ other ∨ ss.Requested p y) := by
  obtain ⟨x, hx, y, hy, ne, eq⟩ := h
  exact ⟨x, y, ne, eq, by simpa only [List.mem_append, mem_seenAlong] using hx,
    by simpa only [List.mem_append, mem_seenAlong] using hy⟩

#assert_std_axioms Stmts.mem_seenAlong Stmts.clash_sources

/-- Issue the checks at successive prefixes, stopping at the first failed step. -/
def Stmts.transcriptAlong {block : BlockContext} :
    {ops : List BodyOperation} → Stmts X block ops → Body.Prefix → List (Raw × Raw)
  | _, .nil, _ => []
  | _, @Stmts.cons _ _ op _ s ss, p => s.transcript p ++
    match Body.step block p op with
    | .ok p' => ss.transcriptAlong p'
    | .error _ => []

theorem Stmts.transcript_eq {block : BlockContext} {ops : List BodyOperation}
    (ss : Stmts X block ops) (p : Body.Prefix) :
    ss.transcriptAlong p = codeQueries (ss.seenAlong p) := by
  induction ss generalizing p with
  | nil => rfl
  | @cons op _ s ss ih =>
    simp only [transcriptAlong, seenAlong, OpStmt.seen_eq, OpStmt.transcript, codeQueries, List.map_append]
    cases Body.step block p op with
    | error _ => rfl
    | ok p' => simp only [ih, codeQueries]

/-- A reported collision requires two distinct inputs and a common reply in the
transcript of the reached operations. -/
theorem Stmts.clash_queries {block : BlockContext} {ops : List BodyOperation}
    (ss : Stmts X block ops) (p : Body.Prefix) (h : Clash (ss.seenAlong p)) :
    ∃ x y d, x ≠ y ∧ (x, d) ∈ ss.transcriptAlong p ∧ (y, d) ∈ ss.transcriptAlong p := by
  obtain ⟨x, hx, y, hy, ne, eq⟩ := h
  rw [ss.transcript_eq]
  refine ⟨x, y, kec x, ne, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_map.mpr ⟨y, hy, ?_⟩⟩
  simp [eq]

#assert_std_axioms consistent_queries rejects_copied_digest OpStmt.run Stmts.transcript_eq Stmts.clash_queries

/-- **The log fits the statements**: from the entries `cur` (the `before` entries, then the
writes so far) and a block output meeting `P`, each statement's `pre` holds, its reads are the
log's last entries at their keys, and the rest fit the log extended by its writes from its
`post`. -/
def Stmts.Fits {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops →
    List (Key × Val) → (BlockOutput → Prop) → Prop
  | _, .nil, _, _ => True
  | _, .cons s ss, cur, P =>
    (∀ o, P o → s.pre o) ∧ (∀ e ∈ s.reads, look cur e.1 = some e.2) ∧ ss.Fits (cur ++ s.writes) s.post

/-! ## The fold -/

/-- **Operations with statements that fit the log run as one statement.** If the statements fit
the log `cur` from `P`, and the prefix's output meets `P` and its state agrees with `cur`'s
entries: two of what the statements hash along the fold collide (`Stmts.seenAlong`), or Jaune's
fold of `Body.step` over the operations succeeds, and the view after it is the view before updated
by every write in order.

Who discharges the hypotheses: `hfit` is the block statement's consistency between operations
(each read is the last write before it, or the block's `before` entry; each `post` gives the next
`pre`); `hP` is the block output the fold starts from; `hcur` is the block's openings before it
(`BlockTrie`). -/
theorem fold_view {block : BlockContext} (hR : Rules block.rules) :
    ∀ {ops : List BodyOperation} (ss : Stmts X block ops) (cur : List (Key × Val)) (P : BlockOutput → Prop)
      (p : Body.Prefix), StateOk X p.state → ss.Fits cur P → P p.toBlockOutput →
      (∀ k v, look cur k = some v → view p.state k = v) →
      Clash (ss.seenAlong p) ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧ view q.state = upd (view p.state) ss.writes
  | _, .nil, _, _, p, _, _, _, _ => .inr ⟨p, rfl, rfl⟩
  | _, .cons s ss, cur, P, p, hI, hfit, hP, hcur => by
    obtain ⟨hpre, hreads, hrest⟩ := hfit
    cases check : consistent (s.transcript p) with
    | false =>
      have hc : Clash (s.seen p) := by
        rw [s.seen_eq]
        exact clash_of_rejected check
      exact .inl (by simp only [Stmts.seenAlong]; exact hc.append_left _)
    | true =>
      obtain ⟨p', hstep, hpost, hv⟩ := s.checked p hI (fun e he => hcur e.1 e.2 (hreads e he)) (hpre _ hP) check
      have hcur' : ∀ k v, look (cur ++ s.writes) k = some v → view p'.state k = v := by
        rw [hv]; exact agree_append hcur
      rcases fold_view hR ss (cur ++ s.writes) s.post p'
        (Dreggference.Evm.StateInv.Body.step_ok hR hI hstep) hrest hpost hcur' with hcl | ⟨q, hq, hqv⟩
      · exact .inl (by simp only [Stmts.seenAlong, hstep]; exact hcl.append_right _)
      refine .inr ⟨q, ?_, ?_⟩
      · simp only [List.foldlM_cons, hstep, bind, Except.bind, hq]
      · rw [hqv, hv, Stmts.writes, upd_append]

/-- **A block body as one statement.** For a block whose
transactions decode to `txs` under its fork's rules, statements for every operation of its body
(`Body.operations`: the pre-execution system calls, the transactions, the withdrawals, the
request calls, the access-list steps) that fit the log from its `before` entries, starting from
the empty block output, over a parent whose state agrees with the `before` entries: Jaune's
`Block.runBody` succeeds, and the view of the state after is the parent's updated by every write
in order; or two of what the statements hash along the fold collide.

Who discharges the hypotheses: `hdec` is the block's decoding (Jaune's own, run on the block);
`ss` are the operations' statements (`TxStmt.op` for transactions; `withdrawalsStmt` for
withdrawals; the system and request calls run the system contracts' code, whose statements are
the lifted contracts' like any transaction's); `hfit` and `hP` the block statement's
consistency; `hbefore` the openings before the block (`BlockTrie`). -/
theorem runBody_view {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts X (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (before : List (Key × Val)) (P : BlockOutput → Prop) (hfit : ss.Fits before P) (hP : P BlockOutput.init)
    (hbefore : ∀ k v, look before k = some v → view parent.state k = v)
    (hR : Rules (initBlockContext fork parent blk.header).rules) (hI : StateOk X parent.state) :
    Clash (ss.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q, Block.runBody fork parent blk = .ok q ∧ view q.state = upd (view parent.state) ss.writes := by
  rcases fold_view hR ss before P (Body.Prefix.init parent.state) hI hfit hP hbefore with hc | ⟨q, hq, hv⟩
  · exact .inl hc
  refine .inr ⟨q, ?_, hv⟩
  rw [Block.runBody_eq_runStreaming]
  simp only [Body.runStreaming, hdec, bind, Except.bind, hq]

#assert_std_axioms fold_view runBody_view

/-! ## Consistency between operations, two ways

`Stmts.Fits` asks every read to be the log's last entry at its key. A block circuit can establish
that in two ways.

**(i) Wiring** (`Weth9BlockCircuit`'s way): the block's plan names, for each read, the log entry
it reads (`Source`): an entry with the read's key and no later entry with that key. The plan is
computed per block, outside the circuit, and fixes the circuit's shape; in the circuit the read
word *is* the source entry's word. `look_of_source`: a read wired to its source reads the log's
last entry.

**(ii) A read/write table**: every statement is a fixed template that publishes its accesses;
one block-level argument checks the trace of accesses as memory (`MemValid`: each read is the
current word, each write updates it). `fits_iff`: the statements fit the log exactly when their
access trace is valid memory and each `post` gives the next `pre`. `memValid_iff_keys`: the trace
is valid memory exactly when, for every key separately, its accesses in position order form a
chain from its `before` entry (`KeyChain`: each read is the word the previous access of that key
left). That per-key chain is what a table sorted by key and then position checks between
consecutive rows, and what a memory-checking argument (Twist, `Dsig.Piop.Twist`) guarantees per
address; which accesses form a key's rows is that argument's permutation, not the statements'. -/

/-- A read's source in the log: an entry with its key and word, and no later entry with that
key. -/
def Source (cur : List (Key × Val)) (e : Key × Val) (i : Nat) : Prop :=
  cur[i]? = some e ∧ ∀ j, i < j → ∀ f, cur[j]? = some f → f.1 ≠ e.1

private theorem key_absent {k : Key} : ∀ {xs : List (Key × Val)}, look xs k = none →
    ∀ e ∈ xs, e.1 ≠ k
  | [], _, _, h => by cases h
  | x :: xs, h, e, he => by
    rw [look] at h
    cases hl : look xs k with
    | some v => rw [hl] at h; cases h
    | none =>
      rcases List.mem_cons.mp he with rfl | he
      · intro hk; simp [hl, hk] at h
      · exact key_absent hl e he

/-- Recover the source position even if the same key and value occurred
more than once. Search the suffix first, exactly as `look` does. -/
theorem source_of_look {e : Key × Val} : ∀ {cur : List (Key × Val)},
    look cur e.1 = some e.2 → ∃ i, Source cur e i
  | [], h => by cases h
  | x :: xs, h => by
    rw [look] at h
    cases hl : look xs e.1 with
    | none =>
      rw [hl, Option.none_or] at h
      split at h
      · rename_i hk
        refine ⟨0, by rw [List.getElem?_cons_zero, Prod.ext hk (Option.some.inj h)], ?_⟩
        intro j hj f hf
        cases j with
        | zero => omega
        | succ j => exact key_absent hl f (List.mem_of_getElem? (show xs[j]? = some f by simpa using hf))
      · cases h
    | some v =>
      rw [hl] at h
      have hv : v = e.2 := Option.some.inj h
      obtain ⟨i, hi, last⟩ := source_of_look (e := e) (cur := xs) (hl.trans (congrArg some hv))
      refine ⟨i + 1, by simpa using hi, ?_⟩
      intro j hj f hf
      cases j with
      | zero => omega
      | succ j => exact last j (by omega) f (by simpa using hf)

theorem look_of_source : ∀ {cur : List (Key × Val)} {e : Key × Val} {i : Nat}, Source cur e i →
    look cur e.1 = some e.2
  | [], _, _, ⟨h, _⟩ => by simp at h
  | c :: cs, e, 0, ⟨h, hlast⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [look, look_none_of fun f hf e' => by
      obtain ⟨j, hjf⟩ := List.mem_iff_getElem?.mp hf
      exact hlast (j + 1) (by omega) f (by simpa using hjf) e']
    simp
  | c :: cs, e, i + 1, ⟨h, hlast⟩ => by
    have := look_of_source (cur := cs) ⟨by simpa using h, fun j hj f hf => hlast (j + 1) (by omega) f (by simpa using hf)⟩
    rw [look, this]; rfl

/-- **(i) A wired block fits the log**: when every read of every statement has a source in the
log at its position (the block plan), and the statements' `pre`/`post` chain, the statements fit
the log. -/
def Stmts.Wired {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops →
    List (Key × Val) → (BlockOutput → Prop) → Prop
  | _, .nil, _, _ => True
  | _, .cons s ss, cur, P =>
    (∀ o, P o → s.pre o) ∧ (∀ e ∈ s.reads, ∃ i, Source cur e i) ∧ ss.Wired (cur ++ s.writes) s.post

theorem Stmts.fits_of_wired {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts X block ops)
    (cur : List (Key × Val)) (P : BlockOutput → Prop), ss.Wired cur P → ss.Fits cur P
  | _, .nil, _, _, _ => trivial
  | _, .cons s ss, cur, P, h =>
    ⟨h.1, fun e he => by obtain ⟨i, hi⟩ := h.2.1 e he; exact look_of_source hi, ss.fits_of_wired _ _ h.2.2⟩

/-- The statements' accesses in order: each statement's reads and writes. -/
def Stmts.trace {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops →
    List (List (Key × Val) × List (Key × Val))
  | _, .nil => []
  | _, .cons s ss => (s.reads, s.writes) :: ss.trace

/-- Each `post` gives the next `pre`, from `P`. -/
def Stmts.Chained {block : BlockContext} : {ops : List BodyOperation} → Stmts X block ops →
    (BlockOutput → Prop) → Prop
  | _, .nil, _ => True
  | _, .cons s ss, P => (∀ o, P o → s.pre o) ∧ ss.Chained s.post

/-- **(ii) An access trace that is valid memory** over the entries `cur`: each read is the
current word at its key, each write updates it. -/
def MemValid (cur : List (Key × Val)) : List (List (Key × Val) × List (Key × Val)) → Prop
  | [] => True
  | (rs, ws) :: t => (∀ e ∈ rs, look cur e.1 = some e.2) ∧ MemValid (cur ++ ws) t

/-- A valid memory trace supplies a plan for every read. Chaining the
block-output contracts is independent of the read/write table. -/
theorem Stmts.wired_of_valid {block : BlockContext} :
    ∀ {ops : List BodyOperation} (ss : Stmts X block ops) (cur : List (Key × Val)) (P : BlockOutput → Prop),
      MemValid cur ss.trace → ss.Chained P → ss.Wired cur P
  | _, .nil, _, _, _, _ => trivial
  | _, .cons s ss, cur, P, h, hc =>
    ⟨hc.1, fun e he => source_of_look (h.1 e he), ss.wired_of_valid _ _ h.2 hc.2⟩

theorem Stmts.fits_iff {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts X block ops)
    (cur : List (Key × Val)) (P : BlockOutput → Prop), ss.Fits cur P ↔ MemValid cur ss.trace ∧ ss.Chained P
  | _, .nil, _, _ => by simp [Stmts.Fits, Stmts.trace, MemValid, Stmts.Chained]
  | _, .cons s ss, cur, P => by
    constructor
    · simp only [Stmts.Fits, Stmts.trace, MemValid, Stmts.Chained, ss.fits_iff]
      rintro ⟨hp, hr, hm, hc⟩; exact ⟨⟨hr, hm⟩, hp, hc⟩
    · rintro ⟨hm, hc⟩
      exact Stmts.fits_of_wired _ _ _ (Stmts.wired_of_valid (.cons s ss) cur P hm hc)

/-- One key's accesses, in position order: the words read, and the last word written. -/
def keyTrace (k : Key) (t : List (List (Key × Val) × List (Key × Val))) : List (List Val × Option Val) :=
  t.map fun (rs, ws) => ((rs.filter (·.1 = k)).map (·.2), look ws k)

theorem keyTrace_cons (k : Key) (rs ws : List (Key × Val)) (t : List (List (Key × Val) × List (Key × Val))) :
    keyTrace k ((rs, ws) :: t) = ((rs.filter (·.1 = k)).map (·.2), look ws k) :: keyTrace k t := rfl

/-- **One key's chain**: from its current word `c`, each access reads `c`, and its write (if any)
becomes the current word. -/
def KeyChain (c : Option Val) : List (List Val × Option Val) → Prop
  | [] => True
  | (rds, wr) :: t => (∀ v ∈ rds, c = some v) ∧ KeyChain (wr.or c) t

/-- **Valid memory is a chain per key.** -/
theorem memValid_iff_keys : ∀ (t : List (List (Key × Val) × List (Key × Val))) (cur : List (Key × Val)),
    MemValid cur t ↔ ∀ k, KeyChain (look cur k) (keyTrace k t)
  | [], _ => by simp [MemValid, keyTrace, KeyChain]
  | (rs, ws) :: t, cur => by
    rw [show MemValid cur ((rs, ws) :: t) ↔ (∀ e ∈ rs, look cur e.1 = some e.2) ∧ MemValid (cur ++ ws) t from
      Iff.rfl, memValid_iff_keys t (cur ++ ws)]
    simp only [keyTrace_cons, KeyChain, look_append]
    constructor
    · rintro ⟨hr, hm⟩ k
      refine ⟨fun v hv => ?_, hm k⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      have hk := (List.mem_filter.mp he).2
      simp only [decide_eq_true_eq] at hk
      rw [← hk]; exact hr e (List.mem_filter.mp he).1
    · intro h
      refine ⟨fun e he => (h e.1).1 e.2 (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩), fun k => (h k).2⟩

#assert_std_axioms look_of_source Stmts.fits_of_wired Stmts.fits_iff memValid_iff_keys

/-! ## Code hashes

A key's word holds an account's code as Keccak-256 of its bytes: the hash of no code is the code
of no bytes, unless that code and the empty one collide. A plain transfer's statement on these views is
`TxPlainTmpl.plainStmt`. -/

theorem code_size_of_kec {acc : Account} (h : kec acc.code.data.toList = kec [])
    (hc : ¬ Clash [acc.code.data.toList, []]) : acc.code.size = 0 := by
  rw [code_eq_of_kec (c' := .empty) h hc]; rfl

theorem kec_code_of_size {c : ByteArray} (h : c.size = 0) : kec c.data.toList = kec [] := by
  rcases c with ⟨d⟩
  have : d.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h)
  simp [this]

/-! ## Withdrawals

`withdrawalsStmt`: Jaune's withdrawals step (`processWithdrawalsState`: each withdrawal's amount
in gwei credited to its address, in order) as an `OpStmt`. It reads each withdrawal's account
and writes its balance after each credit; it needs nothing of the block output and keeps any
predicate the withdrawals step does not disturb. -/

/-- An account's balance after one withdrawal's credit, as Jaune computes it. -/
def wdBal (x : AcctW) (w : Withdrawal) : Nat := (Nat.toU256 x.balance + w.amount * (10 ^ 9).toU256).toNat

/-- The accounts' words after each withdrawal, in order. -/
def wdWrites (cur : Address → AcctW) : List Withdrawal → List (Key × Val)
  | [] => []
  | w :: ws =>
    (.acct w.address, .acct { cur w.address with balance := wdBal (cur w.address) w }) ::
      wdWrites (fun a => if a = w.address then { cur w.address with balance := wdBal (cur w.address) w }
        else cur a) ws

theorem storage_withBalance (x : Account) (v : U256) : (x.withBalance v).storage = x.storage := rfl

/-- No credit wraps a nonzero balance around to zero: a credit that leaves a zero balance found
one. (A credit that wraps an account outside the state's exception set to zero would erase an
account that may hold storage in it; one that leaves zero from zero touches an empty account,
which `NoEmpty` says is absent.) -/
def WdOk (cur : Address → AcctW) : List Withdrawal → Prop
  | [] => True
  | w :: ws => (wdBal (cur w.address) w = 0 → (cur w.address).balance = 0) ∧
      WdOk (fun a => if a = w.address then { cur w.address with balance := wdBal (cur w.address) w } else cur a) ws

/-- **The withdrawals step on the view**: on a state with `StateOk X`, each credit writes the
account's words with the new balance and changes nothing else; a credit that leaves an account
empty found it absent (`NoEmpty`), so the erasure changes no key. -/
theorem view_processWithdrawals : ∀ (ws : List Withdrawal) (cur : Address → AcctW) (st : State),
    StateOk X st → WdOk cur ws → (∀ w ∈ ws, acctW (st.get w.address) = cur w.address) →
    view (processWithdrawalsState st ws) = upd (view st) (wdWrites cur ws) := by
  intro ws
  induction ws with
  | nil => intros; rfl
  | cons w ws ih =>
    intro cur st hI hok0 hr
    obtain ⟨hz, hok⟩ := hok0
    have hw := hr w (List.mem_cons_self ..)
    let x' : AcctW := { cur w.address with balance := wdBal (cur w.address) w }
    let st1 := st.addBalance w.address (w.amount * (10 ^ 9).toU256)
    have hb : wdBal (cur w.address) w = ((st.get w.address).balance + w.amount * (10 ^ 9).toU256).toNat := by
      unfold wdBal; rw [← hw]; unfold acctW; dsimp only; rw [toU256_toNat]
    have hne : ∀ b, b ≠ w.address → st1.get b = st.get b := by
      intro b hb'; rw [TxEnvelope.get_addBalance, if_neg hb']
    have hself : acctW (st1.get w.address) = x' ∧ (st1.get w.address).storage = (st.get w.address).storage := by
      have hs1 := TxEnvelope.get_addBalance st w.address w.address (w.amount * (10 ^ 9).toU256)
      rw [if_pos rfl] at hs1
      show acctW (st1.get w.address) = { cur w.address with balance := wdBal (cur w.address) w } ∧ _
      rw [hs1, hb]
      generalize hsum : (st.get w.address).balance + w.amount * (10 ^ 9).toU256 = s
      by_cases he : ((st.get w.address).withBalance s).isEmpty
      · have hr0 : s = 0 := he.2.2
        subst hr0
        have hc0 : (cur w.address).balance = 0 := hz (by rw [hb, hsum]; rfl)
        rw [← hw] at hc0
        have hb0 : (st.get w.address).balance = 0 := U256.toNat_inj _ _ hc0
        have hempty : (st.get w.address).isEmpty := ⟨he.1, he.2.1, hb0⟩
        have hnil := StateInv.NoEmpty.storage_of_empty hI.1 hempty
        have hcl : ((st.get w.address).withBalance 0).clearIfEmpty = .nil := by
          simp only [Account.clearIfEmpty, if_pos he]
        rw [hcl, ← hw, hnil]
        exact ⟨rfl, rfl⟩
      · rw [TxEnvelope.clearIfEmpty_of_not_isEmpty he, acctW_withBalance, hw, storage_withBalance]
        exact ⟨rfl, rfl⟩
    have h1 : view st1 = upd (view st) [(.acct w.address, .acct x')] := by
      funext k
      cases k with
      | acct a =>
        by_cases ha : a = w.address
        · subst ha; simp [view, upd, look, hself.1]
        · simp [view, upd, look, hne a ha, Ne.symm ha]
      | slot a x =>
        by_cases ha : a = w.address
        · subst ha; simp [view, upd, look, hself.2]
        · simp [view, upd, look, hne a ha]
    have hr1 : ∀ w' ∈ ws, acctW (st1.get w'.address) =
        (fun a => if a = w.address then x' else cur a) w'.address := by
      intro w' hw'
      show acctW (st1.get w'.address) = if w'.address = w.address then x' else cur w'.address
      by_cases ha : w'.address = w.address
      · rw [if_pos ha, ha, hself.1]
      · rw [if_neg ha, hne _ ha]; exact hr w' (List.mem_cons_of_mem _ hw')
    show view (processWithdrawalsState st1 ws) = _
    rw [ih _ st1 (StateInv.ok_addBalance hI _ _) hok hr1, h1, wdWrites, ← upd_append]
    rfl

/-- **The withdrawals step inhabits `OpStmt`.** For any predicate `Q` on the block output that
the withdrawals step does not disturb (it changes only the withdrawals trie and the access-list
builder). Who discharges `hok`: the block statement's check on the read words that no credit
wraps a nonzero balance to zero (a mainnet withdrawal credits below `2^94` wei, and every balance
is below the supply, so none wraps). -/
def withdrawalsStmt (block : BlockContext) (ws : List Withdrawal) (index : Nat) (cur : Address → AcctW)
    (hok : WdOk cur ws) (Q : BlockOutput → Prop)
    (hQ : ∀ o tr bal, Q o → Q { o with withdrawalsTrie := tr, blockAccessListBuilder := bal }) :
    OpStmt X block (.withdrawals ws index) where
  reads := ws.map fun w => (.acct w.address, .acct (cur w.address))
  writes := wdWrites cur ws
  pre := Q
  post := Q
  requests := fun _ => []
  located := fun _ => rfl
  checked := fun p hI hr hQp _ => by
    refine ⟨_, rfl, hQ _ _ _ hQp, ?_⟩
    refine view_processWithdrawals ws cur p.state hI hok fun w hw => ?_
    have := hr _ (List.mem_map_of_mem (f := fun w => (Key.acct w.address, Val.acct (cur w.address))) hw)
    simpa [view] using this

#assert_std_axioms code_size_of_kec view_processWithdrawals withdrawalsStmt

/-! ## The block output between operations

Every statement's `pre` and `post` is `OutW.Holds` of the block output's words between
operations (`OutW`): the block's gas used, its blob gas used, the number of transactions run so
far with their receipts at the keys of the indices `0 … n−1` (`Jaune.rlpKey`), the deposit requests
Jaune's `parseDepositRequests` reads from those receipts, and the requests so far. A
transaction's statement needs the words before it and gives the words after it; the steps that
are not transactions keep them, or change the requests as Jaune does.

* `parse_eq`: the deposit parse is a fold over the receipt keys (`depKey`, `depOf`, `depLog`).
* `parse_snoc`: a receipt added at the next index adds its logs' deposits.
* `run_outW`: a transaction run at index `m.txs` from an output holding `m` leaves an output
  holding `m.tx gu (getTotalBlobGas tx) D'`, for its gas used `gu` and `D'` the deposits of its
  receipt's logs appended (`depOf`). This is Jaune's `Transaction.run_output` (one receipt, at the
  transaction's key, with the frame's logs) read through the parse.
* `OutStmts`: statements each starting from the words the one before it ends at; `chained`, that
  their `pre` and `post` chain (`Stmts.Chained`), is a theorem about the list. -/

/-- One log as Jaune's deposit parse reads it: a deposit event of the deposit contract appends its
parsed data (EIP-6110); any other log leaves the deposits. -/
def depLog (acc : Bytes) (log : Log) : Except TransitionError Bytes :=
  if log.address = depositContractAddress ∧ log.topics[0]? = some depositEventSignatureHash then
    (acc ++ ·) <$> Except.mapError TransitionError.block (extractDepositData log.data)
  else .ok acc

/-- The deposits of a receipt's logs, appended to `acc`. -/
def depOf (logs : List Log) (acc : Bytes) : Except TransitionError Bytes := logs.foldlM depLog acc

/-- The deposits of the receipt at `key`, appended to `acc`. -/
def depKey (trie : Std.TreeMap Bytes (Fin 5 × Receipt) compare) (acc : Bytes) (key : Bytes) :
    Except TransitionError Bytes := do
  let x ← trie[key]?.toExcept (TransitionError.internal (.invariant (.text "receipt not found")))
  depOf x.2.logs acc

theorem forIn_foldlM {α β ε : Type} {f : α → β → Except ε (ForInStep β)} {g : β → α → Except ε β}
    (hf : ∀ a s, f a s = ForInStep.yield <$> g s a) : ∀ (l : List α) (b : β), forIn l b f = l.foldlM g b
  | [], _ => rfl
  | a :: l, b => by
    rw [List.forIn_cons, hf, List.foldlM_cons]
    cases g b a with
    | error e => rfl
    | ok r => exact forIn_foldlM hf l r

/-- **Jaune's deposit parse is a fold over the receipt keys.** -/
theorem parse_eq (o : BlockOutput) :
    parseDepositRequests o = o.receiptKeys.foldlM (depKey o.receiptsTrie) [] := by
  unfold parseDepositRequests
  simp only []
  rw [forIn_foldlM (g := depKey o.receiptsTrie)]
  · cases o.receiptKeys.foldlM (depKey o.receiptsTrie) [] <;> rfl
  · intro key s
    unfold depKey
    cases o.receiptsTrie[key]? with
    | none => rfl
    | some x =>
      simp only [Option.toExcept, bind, Except.bind]
      rw [forIn_foldlM (g := depLog)]
      · unfold depOf; cases List.foldlM depLog s x.2.logs <;> rfl
      · intro l s
        unfold depLog
        split
        · cases extractDepositData l.data <;> rfl
        · rfl

/-- **A receipt at the next index adds its logs' deposits.** For an output whose receipt keys are
those of the indices below `n`, adding the receipt `rc` at `n`'s key makes the parse the parse
before followed by `rc`'s logs. -/
theorem parse_snoc {o o' : BlockOutput} {n : Nat} {rc : Fin 5 × Receipt}
    (hk : o.receiptKeys = (List.range n).map rlpKey) (hk' : o'.receiptKeys = o.receiptKeys ++ [rlpKey n])
    (ht : o'.receiptsTrie = o.receiptsTrie.insert (rlpKey n) rc) :
    parseDepositRequests o' = parseDepositRequests o >>= depOf rc.2.logs := by
  rw [parse_eq, parse_eq, hk', ht, List.foldlM_append]
  have hsame : ∀ (l : List Bytes), (∀ k ∈ l, k ≠ rlpKey n) → ∀ acc,
      l.foldlM (depKey (o.receiptsTrie.insert (rlpKey n) rc)) acc = l.foldlM (depKey o.receiptsTrie) acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons k l ih =>
      intro hl acc
      have hne : rlpKey n ≠ k := fun h => hl k (List.mem_cons_self ..) h.symm
      simp only [List.foldlM_cons]
      have : depKey (o.receiptsTrie.insert (rlpKey n) rc) acc k = depKey o.receiptsTrie acc k := by
        simp only [depKey, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, hne, ↓reduceIte]
      rw [this]
      cases depKey o.receiptsTrie acc k with
      | error => rfl
      | ok r => exact ih (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) r
  rw [hsame _ (fun k hk' => by
    rw [hk] at hk'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk'
    intro h
    have := rlpKey_injective h
    rw [List.mem_range] at hi; omega)]
  cases o.receiptKeys.foldlM (depKey o.receiptsTrie) [] with
  | error => rfl
  | ok D =>
    simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, depKey, Std.TreeMap.getElem?_insert_self,
      Option.toExcept]
    cases depOf rc.2.logs D <;> rfl

/-- Logs of which none is a deposit event of the deposit contract add no deposits. -/
theorem depOf_none : ∀ {logs : List Log} (acc : Bytes),
    (∀ l ∈ logs, ¬ (l.address = depositContractAddress ∧ l.topics[0]? = some depositEventSignatureHash)) →
    depOf logs acc = .ok acc
  | [], _, _ => rfl
  | l :: ls, acc, h => by
    have hl : depLog acc l = .ok acc := by
      unfold depLog; rw [if_neg (h l (List.mem_cons_self ..))]
    simp only [depOf, List.foldlM_cons, hl, bind, Except.bind]
    exact depOf_none acc fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- **The block output's words between operations.** -/
structure OutW where
  /-- The block's gas used so far. -/
  gas : Nat
  /-- The block's blob gas used so far. -/
  blob : Nat
  /-- The transactions run so far (each has its receipt). -/
  txs : Nat
  /-- The deposit requests their receipts' logs give. -/
  deps : Bytes
  /-- The requests so far. -/
  reqs : List Bytes

/-- The words of the empty block output. -/
def OutW.init : OutW := ⟨0, 0, 0, [], []⟩

/-- The words after a transaction that used `gu` gas and `bg` blob gas, with the deposits `D`. -/
def OutW.tx (m : OutW) (gu bg : Nat) (D : Bytes) : OutW := ⟨m.gas + gu, m.blob + bg, m.txs + 1, D, m.reqs⟩

/-- **A block output holds the words `m`.** -/
structure OutW.Holds (m : OutW) (o : BlockOutput) : Prop where
  gas : o.blockGasUsed = m.gas
  blob : o.blobGasUsed = m.blob
  keys : o.receiptKeys = (List.range m.txs).map rlpKey
  deps : parseDepositRequests o = .ok m.deps
  reqs : o.requests = m.reqs

theorem OutW.init_holds : OutW.init.Holds BlockOutput.init := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The words do not read the access-list builder, the built list or the withdrawals trie. -/
theorem OutW.Holds.withBuilder {m : OutW} {o : BlockOutput} (h : m.Holds o) (b : BlockAccessListBuilder) :
    m.Holds { o with blockAccessListBuilder := b } := ⟨h.gas, h.blob, h.keys, h.deps, h.reqs⟩

theorem OutW.Holds.withList {m : OutW} {o : BlockOutput} (h : m.Holds o) (l : BlockAccessList) :
    m.Holds { o with blockAccessList := l } := ⟨h.gas, h.blob, h.keys, h.deps, h.reqs⟩

theorem OutW.Holds.withWd {m : OutW} {o : BlockOutput} (h : m.Holds o) (tr : Std.TreeMap Bytes Withdrawal compare)
    (b : BlockAccessListBuilder) : m.Holds { o with withdrawalsTrie := tr, blockAccessListBuilder := b } :=
  ⟨h.gas, h.blob, h.keys, h.deps, h.reqs⟩


/-- A transaction's blob gas is `getTotalBlobGas`, on a fork without state gas. -/
theorem run_blobGas {block : BlockContext} {st : State} {bout out : BlockOutput} {tx : Jaune.Transaction}
    {index : Nat} {r : Transaction.Result} (hsg : block.rules.stateGas = none)
    (h : Transaction.run block st bout tx index = .ok (r, out)) : r.blobGasUsed = getTotalBlobGas tx := by
  unfold Transaction.run at h
  obtain ⟨a, ha, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, _, hs⟩ := Except.bind_eq_ok h
  have hpb : prepared.txBlobGasUsed = a.txBlobGasUsed := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp <;> rfl
  unfold Transaction.settle at hs
  obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
  cases hs
  show prepared.txBlobGasUsed = _
  rw [hpb]
  obtain ⟨_, _, hl, _⟩ := TxEnvelope.checkTransaction_inv (TxEnvelope.admit_inv hsg ha).2.2
  simp only [checkTransactionGasLimits, hsg] at hl
  split at hl
  · cases hl
  · split at hl
    · cases hl
    · exact (Except.ok.inj hl).symm

/-- **A transaction keeps the words between operations.** On a fork without state gas, a
transaction run at index `m.txs` from a block output holding `m`, that adds `gu` to the block's gas
used and whose receipt has the logs `L`, leaves an output holding `m.tx gu (getTotalBlobGas tx) D'`,
where `D'` is `m.deps` with `L`'s deposits appended. Who discharges `hgas`, `hL`: the transaction's
statement (its gas used and its frame's logs); `hdep`: a computation on the published logs. -/
theorem run_outW {block : BlockContext} {st : State} {bout out' : BlockOutput} {tx : Jaune.Transaction}
    {m : OutW} {r : Transaction.Result} {gu : Nat} {L : List Log} {D' : Bytes}
    (hsg : block.rules.stateGas = none) (hrun : Transaction.run block st bout tx m.txs = .ok (r, out'))
    (hm : m.Holds bout) (hgas : out'.blockGasUsed = bout.blockGasUsed + gu) (hL : r.receipt.2.logs = L)
    (hdep : depOf L m.deps = .ok D') : (m.tx gu (getTotalBlobGas tx) D').Holds out' := by
  have ho := Transaction.run_output hrun
  have hk : out'.receiptKeys = bout.receiptKeys ++ [rlpKey m.txs] := by rw [ho]
  refine ⟨by rw [hgas, hm.gas]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [ho]
    show bout.blobGasUsed + r.blobGasUsed = _
    rw [hm.blob, run_blobGas hsg hrun]; rfl
  · rw [hk, hm.keys]
    show _ = (List.range (m.txs + 1)).map rlpKey
    rw [List.range_succ, List.map_append]; rfl
  · rw [parse_snoc hm.keys hk (by rw [ho]), hm.deps, hL]
    exact hdep
  · rw [ho]; exact hm.reqs

#assert_std_axioms parse_eq parse_snoc depOf_none run_blobGas run_outW

/-- A chain from `P` is a chain from anything that implies `P`. -/
theorem Stmts.chained_mono {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts X block ops)
    {P Q : BlockOutput → Prop}, (∀ o, Q o → P o) → ss.Chained P → ss.Chained Q
  | _, .nil, _, _, _, _ => trivial
  | _, .cons _ _, _, _, hQ, h => ⟨fun o ho => h.1 o (hQ o ho), h.2⟩

/-- **Statements that start where the one before ends**, from the words `m` to the words `e`. Each
operation's statement needs no more of the block output before it than the words it starts from
(`OutW.Holds`) and gives the words the next one starts from. -/
inductive OutStmts (X : Address → Prop) (block : BlockContext) : OutW → List BodyOperation → OutW → Type
  | nil (m : OutW) : OutStmts X block m [] m
  | cons {m m' e : OutW} {op : BodyOperation} {ops : List BodyOperation} (s : OpStmt X block op)
      (hpre : ∀ o, m.Holds o → s.pre o) (hpost : ∀ o, s.post o → m'.Holds o) :
      OutStmts X block m' ops e → OutStmts X block m (op :: ops) e

/-- The statements. -/
def OutStmts.stmts {block : BlockContext} : {m e : OutW} → {ops : List BodyOperation} →
    OutStmts X block m ops e → Stmts X block ops
  | _, _, _, .nil _ => .nil
  | _, _, _, .cons s _ _ c => .cons s c.stmts

/-- **They chain**, from the words they start from. -/
theorem OutStmts.chained {block : BlockContext} : ∀ {m e : OutW} {ops : List BodyOperation}
    (c : OutStmts X block m ops e), c.stmts.Chained m.Holds
  | _, _, _, .nil _ => trivial
  | _, _, _, .cons _ hpre hpost c => ⟨hpre, c.stmts.chained_mono hpost c.chained⟩

/-- Statement lists concatenate where one ends and the next starts. -/
def OutStmts.append {block : BlockContext} : {m m' e : OutW} → {ops ops' : List BodyOperation} →
    OutStmts X block m ops m' → OutStmts X block m' ops' e → OutStmts X block m (ops ++ ops') e
  | _, _, _, _, _, .nil _, c' => c'
  | _, _, _, _, _, .cons s hpre hpost c, c' => .cons s hpre hpost (c.append c')

#assert_std_axioms Stmts.chained_mono OutStmts.chained

end Dreggference.Evm.BlockLog
