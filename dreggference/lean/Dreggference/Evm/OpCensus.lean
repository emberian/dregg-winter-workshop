-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Recording
import Dreggference.Evm.BlockLog

/-!
# Which block statement covers each operation of a recorded block

`evm-block-replay <dir> --ops` lists every operation of Jaune's `Body.operations` for the
recorded block (the pre-execution system calls, the transactions, the withdrawals, the deposit
requests, the request calls and the access-list steps), runs them in order from the recorded
pre-state (`Body.step`; each transaction through `FastRun.runTransaction`, which is
`Transaction.run`), and names for each the statement form of `BlockLog` that has the shape of the
operation on the state it runs on, or the hypotheses of the nearest form it fails.

The forms and the hypotheses tested here are those of:
* `TxTreeStmt.rootStmt` (a transaction whose top-level frame is a `RootRuns` hypothesis):
  `hto` (not a creation), `hauth` (no authorization list), `hpre` (the target is not a
  precompile), `hdel` (the target's code is not a delegation designator);
* `TxTreeStmt.rootCore` for a set-code transaction whose authorization tuples skip, or apply to
  an authority absent from the state's map or one whose code write does not erase it
  (`TxAuth.Auths`);
* `TxPlainTmpl.plainStmt` (a value transfer to a codeless account): sender, target and coinbase
  distinct, no blob fee, the target not left empty;
* `TxPlainTmpl.tmplStmt` / `tmplStmt_legacy` (an instance of the one plain-transfer template):
  `plainStmt`'s, a fork from Prague to BPO2, a legacy or EIP-1559 transaction with no access
  list, a sender without code, a target above the precompile range;
* `TxTreeStmt.preStmt` (a call to a precompile, which Jaune runs at the frame's entry);
* `TxCreate.createStmt` (a contract creation; its init frame is an `InitRuns` hypothesis) and
  `TxCreate.collideStmt` (a creation whose new address already has code or a nonce);
* `TxTreeStmt.delStmt` (a call to a target whose code is an EIP-7702 designator) and
  `TxTreeStmt.noCodeStmt` (a call to a codeless target whose words are not left empty);
* `SysStmt.sysStmt`, `SysStmt.requestStmt`, `SysStmt.depositStmt`, `SysStmt.buildStmt`,
  `SysStmt.limitStmt` and `BlockLog.withdrawalsStmt` for the operations that are not
  transactions.

This is a classification of each operation by the shape a statement needs, computed on the
replayed block; the statements themselves, and what their remaining hypotheses ask (a frame's
`RootRuns`, admission, the read/write table), are in the modules named.
-/

namespace Dreggference.Evm.OpCensus

open Jaune Recording

/-- What a transaction is, on the state it runs on. -/
structure TxShape where
  create : Bool
  createCollide : Bool
  auth : Bool
  authWhy : Option String
  precompile : Bool
  delegatedTarget : Bool
  code : Bool
  accessList : Bool
  blob : Bool
  delegatedSender : Bool
  senderCode : Bool
  sameST : Bool
  coinbaseST : Bool
  leftEmpty : Bool
  sweep : Bool
  tmplFork : Bool
  lowTarget : Bool
  kind : String

def txKind (tx : Jaune.Transaction) : String :=
  match tx.type with
  | .legacy .. => "legacy"
  | .eip2930 .. => "2930"
  | .eip1559 .. => "1559"
  | .eip4844 .. => "4844"
  | .eip7702 .. => "7702"

/-- Whether `rootCore` covers a set-code transaction's tuples (`TxAuth.Auths`), as Jaune's
`authorizationStep` reads them on the state after preparation: each tuple is skipped, or applies
to an empty authority (absent under `NoEmpty`, which the census checks of the pre-state) or to one
whose code write does not erase it. `none` when covered, else why not. -/
def authCover (block : BlockContext) (st : State) (snd : Option Address) (tx : Jaune.Transaction) :
    Option String := Id.run do
  let mut w := match snd with | some s => st.incrementNonce s | none => st
  for auth in tx.authorizationList do
    if auth.chainId != block.chainId.toU256 && auth.chainId != 0 then continue
    if auth.nonce = UInt64.max then continue
    match recoverAuthority auth with
    | .error (.invalidSignature _) => continue
    | .error _ => return some "an authority's recovery faults"
    | .ok a =>
      let acc := w.get a
      if !(acc.code.isEmpty || decide (isValidDelegation acc.code)) || acc.nonce != auth.nonce then continue
      if !decide acc.isEmpty && auth.address = 0 && acc.nonce = 0 && acc.balance = 0 then
        return some "a tuple's code write erases its authority"
      let code := if auth.address = 0 then .empty else (eoaDelegationMarker ++ auth.address.toBytes).toByteArray
      w := (w.setCode a code).incrementNonce a
  return none

def shape (block : BlockContext) (st : State) (tx : Jaune.Transaction) : TxShape :=
  let snd := (recoverSender block.chainId tx).toOption
  let sCode := match snd with | some s => st.getCode s | none => .empty
  let t := tx.type.to?
  let tCode := match t with | some a => st.getCode a | none => .empty
  let tAcc := match t with | some a => st.get a | none => Account.nil
  { create := t.isNone
    createCollide := match snd with
      | some s => accountHasCodeOrNonce (st.incrementNonce s) (computeContractAddress s tx.nonce)
      | none => false
    auth := !tx.authorizationList.isEmpty
    authWhy := authCover block st snd tx
    precompile := match t with | some a => decide (block.rules.isPrecompile a) | none => false
    delegatedTarget := decide (isValidDelegation tCode)
    code := tCode.size != 0
    accessList := !tx.accessList.isEmpty
    blob := tx.isEip4844
    delegatedSender := decide (isValidDelegation sCode)
    senderCode := sCode.size != 0
    sameST := t.isSome && t == snd
    coinbaseST := snd == some block.coinbase || t == some block.coinbase
    leftEmpty := tCode.size == 0 && tAcc.nonce.toNat == 0 && tAcc.balance.toNat + tx.value == 0
    sweep := block.rules.settlement.touchedSweep
    tmplFork := block.fork == .prague || block.fork == .osaka || block.fork == .bpo1 || block.fork == .bpo2
    lowTarget := match t with | some a => a.toNat < 65536 | none => false
    kind := txKind tx }

/-- The covering form and, where none covers, the hypotheses the nearest form fails. -/
def classifyTx (s : TxShape) : String × List String :=
  if s.create then (if s.createCollide then ("collideStmt", []) else ("createStmt", [])) else
  if s.auth then
    match s.authWhy with
    | some why => ("none", [why])
    | none => ("rootCore", if s.precompile then ["set-code tuples", "precompile target"] else ["set-code tuples"]) else
  if s.precompile then (if s.delegatedTarget then ("delStmt", []) else ("preStmt", [])) else
  if s.delegatedTarget then ("delStmt", []) else
  if s.code then ("rootStmt", []) else
  if s.leftEmpty && s.sweep then ("none", ["noCodeStmt hTe: target left empty on a sweeping fork"]) else
  let plainFails :=
    (if s.sameST || s.coinbaseST then ["sender, target, coinbase not distinct"] else []) ++
    (if s.blob then ["blob fee"] else [])
  if !plainFails.isEmpty then ("noCodeStmt", plainFails.map ("not plainStmt: " ++ ·)) else
  let tmplFails :=
    (if !s.tmplFork then ["fork before Prague"] else []) ++
    (if s.accessList then ["access list"] else []) ++
    (if s.kind != "legacy" && s.kind != "1559" then ["type " ++ s.kind] else []) ++
    (if s.delegatedSender then ["delegated sender"] else if s.senderCode then ["sender code"] else []) ++
    (if s.lowTarget then ["target below 2^16"] else [])
  if tmplFails.isEmpty then ("tmplStmt", []) else ("plainStmt", tmplFails.map ("not tmpl: " ++ ·))

/-- Replay credits in order so that a second withdrawal to the same address sees
the first one's new balance. -/
def creditStep (acc : State × Bool) (w : Withdrawal) : State × Bool :=
  let b := (acc.1.get w.address).balance + w.amount * (10 ^ 9 : Nat).toU256
  (acc.1.addBalance w.address (w.amount * (10 ^ 9 : Nat).toU256),
    acc.2 && (b != 0 || (acc.1.get w.address).balance == 0))

open BlockLog in
/-- The census rules out precisely the nonzero-to-zero transition that could
erase storage. Other modular overflows are outside this claim. -/
theorem credits_wdOk (ws : List Withdrawal) (st : State)
    (ok : (ws.foldl creditStep (st, true)).2 = true) : WdOk (fun a => acctW (st.get a)) ws := by
  suffices aux : ∀ (xs : List Withdrawal) (s : State) (passed : Bool) (cur : Address → AcctW),
      (xs.foldl creditStep (s, passed)).2 = true →
      (∀ a, (cur a).balance = (s.get a).balance.toNat) → passed = true ∧ WdOk cur xs from
    (aux ws st true (fun a => acctW (st.get a)) ok (fun _ => rfl)).2
  intro xs
  induction xs with
  | nil => exact fun _ _ _ h _ => ⟨h, trivial⟩
  | cons w xs ih =>
    intro s passed cur h agree
    let v := w.amount * (10 ^ 9 : Nat).toU256
    have e : wdBal (cur w.address) w = ((s.get w.address).balance + v).toNat := by
      rw [wdBal, agree, toU256_toNat]
    let next := fun a => if a = w.address then { cur w.address with balance := wdBal (cur w.address) w } else cur a
    have same : ∀ a, (next a).balance = ((s.addBalance w.address v).get a).balance.toNat := by
      intro a
      rw [TxEnvelope.get_addBalance]
      unfold next
      by_cases ha : a = w.address
      · rw [if_pos ha, if_pos ha]
        dsimp only
        rw [e]
        generalize (s.get w.address).balance + v = b
        by_cases empty : ((s.get w.address).withBalance b).isEmpty
        · have zero : b = 0 := empty.2.2
          rw [Account.clearIfEmpty, if_pos empty, zero]
          rfl
        · rw [TxEnvelope.clearIfEmpty_of_not_isEmpty empty]; rfl
      · rw [if_neg ha, if_neg ha, agree]
    obtain ⟨pass, tail⟩ := ih (s.addBalance w.address v) (creditStep (s, passed) w).2 next h same
    change (passed && (((s.get w.address).balance + v != 0) || (s.get w.address).balance == 0)) = true at pass
    obtain ⟨prior, guard⟩ := (Bool.and_eq_true _ _).mp pass
    refine ⟨prior, fun zero => ?_, tail⟩
    have z : (s.get w.address).balance + v = 0 := U256.toNat_inj _ _ (e.symm.trans zero)
    rw [agree]
    simp [z] at guard
    rw [guard]; rfl

open BlockLog in
/-- A covered withdrawals operation can immediately supply its block-log statement. -/
def coveredWithdrawals {X : Address → Prop} (block : BlockContext) (ws : List Withdrawal)
    (index : Nat) (st : State) (ok : (ws.foldl creditStep (st, true)).2 = true)
    (Q : BlockOutput → Prop)
    (hQ : ∀ o tr bal, Q o → Q { o with withdrawalsTrie := tr, blockAccessListBuilder := bal }) :
    OpStmt X block (.withdrawals ws index) :=
  withdrawalsStmt block ws index _ (credits_wdOk ws st ok) Q hQ

/-- The covering form of an operation that is not a transaction. -/
def classifyOp (block : BlockContext) (st : State) : BodyOperation → String × List String
  | .systemCall a _ _ =>
    if decide (isValidDelegation (st.getCode a)) then ("none", ["hdel: delegated system contract"])
    else if decide (block.rules.isPrecompile a) then ("none", ["hpre: precompile"]) else ("sysStmt", [])
  | .withdrawals ws _ =>
    let ok := (ws.foldl creditStep (st, true)).2
    if ok then ("withdrawalsStmt", []) else ("none", ["WdOk: a credit wraps a balance to zero"])
  | .depositRequests => ("depositStmt", [])
  | .requestCall _ a _ =>
    if (st.getCode a).size == 0 then ("none", ["hne: request contract without code"])
    else if decide (isValidDelegation (st.getCode a)) then ("none", ["hdel: delegated request contract"])
    else if decide (block.rules.isPrecompile a) then ("none", ["hpre: precompile"]) else ("requestStmt", [])
  | .rewards .. => ("none", ["proof-of-work rewards"])
  | .buildAccessList => ("buildStmt", [])
  | .checkAccessListLimit =>
    if block.rules.blockAccessListRules.isNone then ("limitStmt", []) else ("limitStmt", ["pre: the item limit"])
  | .transaction tx _ => classifyTx (shape block st tx)

def opName : BodyOperation → String
  | .systemCall a _ _ => s!"systemCall 0x{a.toHex}"
  | .transaction _ i => s!"transaction {i}"
  | .withdrawals ws _ => s!"withdrawals ({ws.length})"
  | .depositRequests => "depositRequests"
  | .requestCall ty a _ => s!"requestCall {ty} 0x{a.toHex}"
  | .rewards .. => "rewards"
  | .buildAccessList => "buildAccessList"
  | .checkAccessListLimit => "checkAccessListLimit"

/-- Notes on a covered transaction that a later statement must still meet. -/
def notes (s : TxShape) : List String :=
  (if s.accessList then ["access list"] else []) ++ (if s.delegatedSender then ["delegated sender"] else []) ++
  (if s.blob then ["blob"] else []) ++ (if s.sameST then ["target = sender"] else []) ++
  (if s.coinbaseST then ["coinbase = sender or target"] else [])

/-- A set-code transaction's authorizations as Jaune's `authorizationStep` reads them, in order:
whether each applies or why it is skipped, its authority's words after preparation (the sender's
nonce incremented), and whether the account is in the state's map (the authorization refund reads
that). -/
def authDetail (block : BlockContext) (st : State) (tx : Jaune.Transaction) : List String := Id.run do
  let snd0 := (recoverSender block.chainId tx).toOption
  let mut w := match snd0 with | some s => st.incrementNonce s | none => st
  let mut out : List String := []
  for auth in tx.authorizationList do
    if auth.chainId != block.chainId.toU256 && auth.chainId != 0 then
      out := out ++ ["  auth: skip (chain id)"]
    else if auth.nonce = UInt64.max then
      out := out ++ ["  auth: skip (nonce max)"]
    else match recoverAuthority auth with
      | .error _ => out := out ++ ["  auth: skip or fault (recovery)"]
      | .ok a =>
        let acc := w.get a
        let codeKind := if acc.code.isEmpty then "no code" else if decide (isValidDelegation acc.code) then "designator"
          else "other code"
        let words := s!"authority 0x{a.toHex} nonce {acc.nonce.toNat} balance {acc.balance.toNat} {codeKind}, in map {(w[a]?).isSome}"
        if !(acc.code.isEmpty || decide (isValidDelegation acc.code)) then
          out := out ++ [s!"  auth: skip (code) {words}"]
        else if acc.nonce != auth.nonce then
          out := out ++ [s!"  auth: skip (nonce) {words}"]
        else
          out := out ++ [s!"  auth: applies, to 0x{auth.address.toHex}, {words}"]
          let code := if auth.address = 0 then .empty else (eoaDelegationMarker ++ auth.address.toBytes).toByteArray
          w := (w.setCode a code).incrementNonce a
  let t := tx.type.to?
  let snd := (recoverSender block.chainId tx).toOption
  out := out ++ [s!"  sender {snd.map (·.toHex)}, target {t.map (·.toHex)}, target code after: " ++
    (match t with
     | some x => if (w.getCode x).isEmpty then "none" else if decide (isValidDelegation (w.getCode x)) then "designator"
       else "code"
     | none => "-")]
  return out

def run (dir : System.FilePath) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let block := r.block
  let txs ← r.transactions.toList.mapM fun raw => match decodeRaw raw with
    | .ok tx => pure tx
    | .error e => throw (IO.userError s!"decode: {e.render}")
  let ops := Body.operations block txs [] r.withdrawals
  IO.println s!"block {r.number} fork {repr r.fork}: {ops.length} operations"
  let accts := state.toList
  let present := accts.filter fun (_, acc) => decide acc.isEmpty
  let holders := accts.filter fun (_, acc) =>
    acc.nonce == 0 && acc.code.size == 0 && !acc.storage.isEmpty
  IO.println s!"pre-state invariants over {accts.length} accounts: NoEmpty {present.isEmpty} \
    ({present.length} present empty), StorInv with X empty {holders.isEmpty} \
    ({holders.length} without nonce or code holding storage)"
  for (a, _) in present ++ holders do IO.println s!"  0x{a.toHex}"
  let mut p := Body.Prefix.init state
  let mut table : Std.HashMap String Nat := {}
  let mut noteT : Std.HashMap String Nat := {}
  for op in ops do
    let (form, why) := classifyOp block p.state op
    let row := form ++ (if why.isEmpty then "" else " [" ++ ", ".intercalate why ++ "]")
    let kindTag := match op with
      | .transaction tx _ => "tx " ++ txKind tx ++ ": "
      | _ => opName op ++ ": "
    let key := kindTag ++ row
    table := table.insert key ((table.getD key 0) + 1)
    match op with
    | .transaction tx i =>
      let s := shape block p.state tx
      if form != "none" then
        for n in notes s do
          let k := form ++ " with " ++ n
          noteT := noteT.insert k ((noteT.getD k 0) + 1)
      IO.println s!"{opName op} ({txKind tx}): {row}"
      if s.auth then
        for l in authDetail block p.state tx do IO.println l
      let (cert, _) := (FastRun.runTransaction (m := StateM Unit) (fun _ => pure ()) (fun _ => pure ())
        block p.state p.toBlockOutput tx i s!"tx{i}").run ()
      match cert.value with
      | .ok (res, bout) => p := Body.Prefix.ofBlockOutput res.state bout
      | .error e => throw (IO.userError s!"transaction {i}: {e.render}")
    | _ =>
      IO.println s!"{opName op}: {row}"
      p ← stepOrThrow block p op (opName op)
  IO.println "census:"
  for (k, n) in table.toList.mergeSort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)) do
    IO.println s!"  {n}  {k}"
  IO.println "covered transactions with:"
  for (k, n) in noteT.toList.mergeSort (fun a b => a.1 < b.1) do
    IO.println s!"  {n}  {k}"
  return 0

end Dreggference.Evm.OpCensus
