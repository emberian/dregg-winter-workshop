import Svm.Harness.TxnTest
import Svm.Spec.Crypto.Sha256

/-!
Which transactions of a set of Firedancer fixtures have the shape of the
SPL Token owner-Transfer leaf (`SolanaLift.Refine.transfer_bpfExecute`), and
for every other top-level SPL Token instruction, each condition of the leaf
it fails.

Inputs are decoded by the runtime model's own readers: `Svm.Harness.Pb.decode`,
`TxnTest.parseTxn` (the `Svm.Txn` that `Svm.executeTxn` runs) and `parseAcct`;
signer and writable flags are `Svm.Txn.isSigner` and `Svm.Txn.isWritable`.

    solana-lift-census txn      <dir of txn fixtures>      <spl_token.so> <out.tsv>
    solana-lift-census block    <dir of block fixtures>    <spl_token.so> <out.tsv>
    solana-lift-census blockctx <block-<slot>.blockctx>    <spl_token.so> <out.tsv>
    solana-lift-census show     <txn fixture>              <spl_token.so>

A txn fixture (`TxnFixture`: input 2, output 3) holds one transaction and the
accounts it loads before it runs. A block fixture holds a block's
transactions and the accounts at the start of the block; so does a block dump
(`blockctx`, written by Firedancer with ar-lean-svm's
`tools/fd_oracle/replay_dump.patch`, not wrapped in a fixture). For the
block forms the account checks read the start of the block, which is the
pre-state of a transaction only when no earlier transaction of the block
wrote its accounts; the `pre_state` column says which.

The conditions, with the hypothesis of the leaf each stands for:
* top-level instruction to `Svm.Pubkey.tokenProgram` (`TransferRules.program`);
* data tag 3 (`TransferCall.tag`), at least 9 bytes (`ixLen`);
* exactly three account positions (`count`), no repeats (`fresh`), each
  resolving to a key (lookup tables resolved by `Svm.Txn.lookupKeys` against
  the fixture's accounts, slot and slot hashes);
* source and destination writable (`TransferRules.writable₀`, `writable₁`);
* the third account signs (`signer`);
* source and destination exist, are owned by the token program, hold 165
  bytes (`AccountWords.size`), are initialized, are not native, have the same
  mint, and the source has no delegate;
* the source's owner field is the third account's address, and the third
  account's data is not 355 bytes (a multisig);
* the amount is positive and at most the source balance;
* the token program account is owned by BPFLoader2 and its data is the
  given ELF (byte equality; its sha256 is printed).
An instruction with tag 12 is checked instead against TransferChecked
(source, mint, destination, authority; data tag, amount, decimals): the same
conditions with four accounts and 10 data bytes, plus a mint account owned by
the token program, 82 bytes, initialized, whose decimals equal the
instruction's and which is the mint of both token accounts.
A transaction matches when one top-level instruction meets all of them and
every other top-level instruction is to ComputeBudget.
-/

open Svm Svm.Harness

namespace SolanaLiftCensus

def hexByte (x : UInt8) : String :=
  let ds := String.ofList (Nat.toDigits 16 x.toNat)
  if x < 16 then "0" ++ ds else ds

def hex (b : ByteArray) : String := b.foldl (fun s x => s ++ hexByte x) ""

def alphabet : Array Char := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.toArray

def base58 (b : ByteArray) : String := Id.run do
  let mut n := b.foldl (fun acc x => acc * 256 + x.toNat) 0
  let mut out : List Char := []
  for _ in [0:2 * b.size] do
    if n > 0 then
      out := alphabet[n % 58]! :: out
      n := n / 58
  let zeros := (b.toList.takeWhile (· == 0)).length
  return String.ofList (List.replicate zeros '1' ++ out)

def unbase58 (s : String) : ByteArray := Id.run do
  let n := s.toList.foldl (fun acc c => acc * 58 + (alphabet.findIdx? (· == c)).getD 0) 0
  let mut out : Array UInt8 := Array.replicate 32 0
  let mut v := n
  for i in [0:32] do
    out := out.set! (31 - i) (UInt8.ofNat (v % 256))
    v := v / 256
  return ⟨out⟩

def token2022 : ByteArray := unbase58 "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
def memo : ByteArray := unbase58 "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"

def programName (k : ByteArray) : String :=
  if k == Pubkey.tokenProgram.bytes then "SPLToken"
  else if k == Pubkey.computeBudgetProgram.bytes then "ComputeBudget"
  else if k == Pubkey.systemProgram.bytes then "System"
  else if k == Pubkey.associatedTokenProgram.bytes then "AssociatedToken"
  else if k == token2022 then "Token2022"
  else if k == memo then "Memo"
  else if k == Pubkey.voteProgram.bytes then "Vote"
  else if k == Pubkey.bpfLoader.bytes then "BPFLoader2"
  else if k == Pubkey.bpfLoaderUpgradeable.bytes then "BPFLoaderUpgradeable"
  else hex (k.extract 0 8)

/-- SPL Token instruction names by tag. -/
def tagName : Nat → String
  | 0 => "InitializeMint" | 1 => "InitializeAccount" | 2 => "InitializeMultisig"
  | 3 => "Transfer" | 4 => "Approve" | 5 => "Revoke" | 6 => "SetAuthority"
  | 7 => "MintTo" | 8 => "Burn" | 9 => "CloseAccount" | 10 => "FreezeAccount"
  | 11 => "ThawAccount" | 12 => "TransferChecked" | 13 => "ApproveChecked"
  | 14 => "MintToChecked" | 15 => "BurnChecked" | 16 => "InitializeAccount2"
  | 17 => "SyncNative" | 18 => "InitializeAccount3" | 19 => "InitializeMultisig2"
  | 20 => "InitializeMint2" | 21 => "GetAccountDataSize"
  | 22 => "InitializeImmutableOwner" | 23 => "AmountToUiAmount"
  | 24 => "UiAmountToAmount" | n => s!"tag{n}"

def le (d : ByteArray) (off n : Nat) : Nat := loadLE d off n

def field (d : ByteArray) (off : Nat) : ByteArray := d.extract off (off + 32)

/-- One transaction and the accounts the checks read. -/
structure Item where
  source : String
  index : Nat
  sig : ByteArray
  tx : Txn
  /-- First state of each address with lamports, as `TxnTest.check` loads them. -/
  accts : Array AcctState
  /-- The static keys followed by those loaded from lookup tables
  (`Svm.Txn.lookupKeys` against `accts`), or the static keys alone when a
  table does not resolve. -/
  keys : Array Pubkey
  /-- Why the lookup tables did not resolve, when they did not. -/
  lookupError : Option String := none
  /-- `true` when `accts` is the transaction's own pre-state. -/
  exactPre : Bool
  /-- What the fixture records of the run, when it does: executed, txn error,
  instruction error, its index. -/
  outcome : String := "-"

def stateOf (accts : Array AcctState) (k : ByteArray) : Option AcctState :=
  match accts.find? (·.address.bytes == k) with
  | some a => if a.lamports = 0 then none else some a
  | none => none

def tokenAccountReasons (role : String) (a? : Option AcctState) : Array String := Id.run do
  let some a := a? | return #[s!"{role}_absent"]
  let d := a.data.getD .empty
  let mut r := #[]
  if a.owner != Pubkey.tokenProgram then r := r.push s!"{role}_owner_{programName a.owner.bytes}"
  if d.size != 165 then return r.push s!"{role}_len_{d.size}"
  let st := d.get! 108
  if st == 0 then r := r.push s!"{role}_uninitialized"
  else if st == 2 then r := r.push s!"{role}_frozen"
  else if st != 1 then r := r.push s!"{role}_state_{st}"
  if le d 109 4 != 0 then r := r.push s!"{role}_native"
  return r

/-- The two instruction shapes looked for. `Transfer` is the current leaf;
`TransferChecked` (tag 12: amount, then the mint's decimals; accounts source,
mint, destination, authority) is the form wallets send, checked against the
same conditions plus those on the mint. -/
inductive Shape where
  | transfer | transferChecked

def Shape.name : Shape → String
  | .transfer => "Transfer"
  | .transferChecked => "TransferChecked"

/-- The shape an instruction is checked against: TransferChecked for tag 12,
Transfer for everything else. -/
def shapeOf (d : ByteArray) : Shape :=
  if d.size > 0 && d.get! 0 == 12 then .transferChecked else .transfer

/-- Every condition of `shapeOf ix.data` that the top-level instruction `ix` fails. -/
def ixReasons (it : Item) (ix : CompiledInstr) : Array String := Id.run do
  let tx := it.tx
  let d := ix.data
  let shape := shapeOf d
  let (wantTag, wantLen, wantAccts) := match shape with
    | .transfer => (3, 9, 3)
    | .transferChecked => (12, 10, 4)
  let mut r : Array String := #[]
  if d.size == 0 then return #["no_data"]
  let tag := (d.get! 0).toNat
  if tag != wantTag then r := r.push s!"tag_{tag}_{tagName tag}"
  if d.size < wantLen then r := r.push s!"data_len_{d.size}"
  if ix.accounts.size != wantAccts then r := r.push s!"accounts_{ix.accounts.size}"
  if ix.accounts.toList.eraseDups.length != ix.accounts.size then r := r.push "repeated_account"
  if ix.accounts.size < wantAccts then return r
  -- Positions of source, mint (TransferChecked only), destination, authority.
  let parts : Nat × Option Nat × Nat × Nat := match shape with
    | .transfer => (ix.accounts[0]!, none, ix.accounts[1]!, ix.accounts[2]!)
    | .transferChecked => (ix.accounts[0]!, some ix.accounts[1]!, ix.accounts[2]!, ix.accounts[3]!)
  let (iSrc, iMint?, iDst, iAuth) := parts
  let n := it.keys.size
  let roles := [(iSrc, "source"), (iDst, "destination"), (iAuth, "authority")]
    ++ (iMint?.map fun i => [(i, "mint")]).getD []
  for (i, role) in roles do
    if i ≥ tx.numAccountKeys then r := r.push s!"{role}_index_out_of_range"
    else if i ≥ n then r := r.push s!"{role}_lookup_unresolved"
  if roles.any (·.1 ≥ n) then return r
  if !tx.isWritable it.keys iSrc then r := r.push "source_readonly"
  if !tx.isWritable it.keys iDst then r := r.push "destination_readonly"
  if !tx.isSigner iAuth then r := r.push "authority_not_signer"
  let kAuth := it.keys[iAuth]!.bytes
  let src := stateOf it.accts it.keys[iSrc]!.bytes
  let dst := stateOf it.accts it.keys[iDst]!.bytes
  r := r ++ tokenAccountReasons "source" src ++ tokenAccountReasons "destination" dst
  if let some a := stateOf it.accts kAuth then
    if (a.data.getD .empty).size == 355 then r := r.push "authority_len_355_multisig"
  if let some iMint := iMint? then
    let kMint := it.keys[iMint]!.bytes
    match stateOf it.accts kMint with
    | none => r := r.push "mint_absent"
    | some m =>
      let md := m.data.getD .empty
      if m.owner != Pubkey.tokenProgram then r := r.push s!"mint_owner_{programName m.owner.bytes}"
      if md.size != 82 then r := r.push s!"mint_len_{md.size}"
      else
        if md.get! 45 != 1 then r := r.push "mint_uninitialized"
        if d.size ≥ 10 && md.get! 44 != d.get! 9 then r := r.push "decimals_differ"
    for (s, role) in [(src, "source"), (dst, "destination")] do
      if let some a := s then
        let ad := a.data.getD .empty
        if ad.size == 165 && field ad 0 != kMint then r := r.push s!"{role}_mint_not_mint_account"
  if let (some s, some t) := (src, dst) then
    let sd := s.data.getD .empty; let td := t.data.getD .empty
    if sd.size == 165 && td.size == 165 then
      if field sd 0 != field td 0 then r := r.push "mint_differs"
    if sd.size == 165 then
      if le sd 72 4 != 0 then r := r.push "source_delegate"
      if field sd 32 != kAuth then r := r.push "authority_not_source_owner"
      if d.size ≥ 9 then
        let amount := le d 1 8
        if amount == 0 then r := r.push "amount_zero"
        if amount > le sd 64 8 then r := r.push "amount_exceeds_balance"
  return r

/-- The token program account against the pinned ELF. -/
def programReasons (accts : Array AcctState) (elf : ByteArray) : Array String × String :=
  match stateOf accts Pubkey.tokenProgram.bytes with
  | none => (#["program_account_absent"], "-")
  | some a =>
    let d := a.data.getD .empty
    let r := if a.owner != Pubkey.bpfLoader then #[s!"program_owner_{programName a.owner.bytes}"] else #[]
    let r := if d != elf then r.push "program_elf_differs" else r
    (r, hex (Crypto.Sha256.hash d))

def topLevel (tx : Txn) : String :=
  ",".intercalate (tx.instrs.toList.map fun ix =>
    let p := match tx.staticKeys[ix.programIdx]? with
      | some k => programName k.bytes
      | none => "lookup"
    let t := if ix.data.size == 0 then "-" else toString (ix.data.get! 0).toNat
    s!"{p}:{t}")

def header : String :=
  "source\tindex\tsignature\tpre_state\toutcome\tinstrs\ttop_level\ttoken_ix\ttag\tdata_hex\taccounts\tverdict\treasons\tprogram_elf_sha256"

/-- One row per top-level SPL Token instruction; a transaction that names the
token program only as an account gets one row with `token_ix` = `-`. -/
def rows (it : Item) (elf : ByteArray) : Array String := Id.run do
  let tx := it.tx
  let isTok (ix : CompiledInstr) := (tx.staticKeys[ix.programIdx]?.map (· == Pubkey.tokenProgram)).getD false
  let isCb (ix : CompiledInstr) := (tx.staticKeys[ix.programIdx]?.map (· == Pubkey.computeBudgetProgram)).getD false
  let toks := tx.instrs.toList.zipIdx.filter (isTok ·.1)
  let pre := if it.exactPre then "transaction" else "block_start"
  let base := s!"{it.source}\t{it.index}\t{base58 it.sig}\t{pre}\t{it.outcome}\t{tx.instrs.size}\t{topLevel tx}"
  if toks.isEmpty then
    if it.keys.any (· == Pubkey.tokenProgram) then
      return #[base ++ "\t-\t-\t-\t-\tnot_top_level\ttoken_program_only_an_account\t-"]
    return #[]
  let others := tx.instrs.toList.filter fun ix => !isTok ix && !isCb ix
  let (pr, sha) := programReasons it.accts elf
  let mut out : Array String := #[]
  for (ix, j) in toks do
    let r := ixReasons it ix ++ pr
    let r := if toks.length > 1 then r.push s!"token_instructions_{toks.length}" else r
    let r := match it.lookupError with
      | some e => if r.any (·.endsWith "_lookup_unresolved") then r.push s!"lookup_error_{e}" else r
      | none => r
    let shape := (shapeOf ix.data).name
    let verdict :=
      if r.isEmpty && others.isEmpty then s!"match_{shape}"
      else if r.isEmpty then s!"match_{shape}_with_other_programs"
      else s!"miss_{shape}"
    let tag := if ix.data.size == 0 then "-" else tagName (ix.data.get! 0).toNat
    let reasons := if r.isEmpty then "-" else ",".intercalate r.toList
    out := out.push s!"{base}\t{j}\t{tag}\t{hex (ix.data.extract 0 64)}\t{ix.accounts.size}\t{verdict}\t{reasons}\t{sha}"
  return out

def outcomeOf (out : Option Pb.Msg) : String :=
  match out with
  | none => "-"
  | some o => s!"executed={o.bool 1};txn_error={o.nat 6};instr_error={o.nat 7};instr_index={o.nat 8};units={o.nat 11}"

def items (source : String) (txs : Array Pb.Msg) (acctMsgs : Array Pb.Msg) (exactPre : Bool)
    (out : Option Pb.Msg) : Except String (Array Item) := do
  let accts ← acctMsgs.mapM parseAcct
  -- The sysvars and account store as `TxnTest.check` builds them.
  let store (k : Pubkey) : Option Account := (stateOf accts k.bytes).map (·.toAccount)
  let sysvars := accts.foldl (init := ({} : SysvarCache)) fun c a =>
    match a.data with
    | some d => if a.lamports = 0 then c else c.restoreOne a.address a.lamports d
    | none => c
  let slot := (sysvars.clock.map (·.slot)).getD 0
  let slotHashes := (sysvars.slotHashes.map fun s => s.entries.map Prod.fst).getD #[]
  txs.zipIdx.mapM fun (m, i) => do
    let tx ← TxnTest.parseTxn m
    let (keys, lookupError) := match tx.lookupKeys slot slotHashes store with
      | .ok ks => (tx.staticKeys ++ ks, none)
      | .error e => (tx.staticKeys, some (reprStr e))
    pure { source, index := i, sig := (m.bytesAll 4).getD 0 .empty, tx, accts, keys, lookupError
           exactPre, outcome := if exactPre then outcomeOf out else "-" }

def fromFixture (source : String) (bytes : ByteArray) (block : Bool) : Except String (Array Item) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some accts := input.subs 2 | throw "bad accounts"
  if block then
    let some txs := input.subs 1 | throw "bad txns"
    items source txs accts (txs.size ≤ 1) none
  else
    let some tx := input.sub 1 | throw "bad tx"
    items source #[tx] accts true (fx.sub 3)

def fromBlockCtx (source : String) (bytes : ByteArray) : Except String (Array Item) := do
  let some input := Pb.decode bytes | throw "undecodable block context"
  let some txs := input.subs 1 | throw "bad txns"
  let some accts := input.subs 2 | throw "bad accounts"
  items source txs accts (txs.size ≤ 1) none

def pinned : String := "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697"

def readElf (path : System.FilePath) : IO ByteArray := do
  let elf ← IO.FS.readBinFile path
  let sha := hex (Crypto.Sha256.hash elf)
  if sha != pinned then IO.eprintln s!"note: {path} has sha256 {sha}, not the pinned p-token 1.0.0 {pinned}"
  return elf

def scan (kind : String) (path : System.FilePath) (elf : ByteArray) (outPath : System.FilePath) : IO UInt32 := do
  let files ← if kind == "blockctx" then pure #[path] else do
    let es ← System.FilePath.readDir path
    pure ((es.map (·.path)).filter (·.toString.endsWith ".fix") |>.qsort (·.toString < ·.toString))
  let mut lines : Array String := #[header]
  let mut decoded := 0
  let mut failed := 0
  let mut txns := 0
  for f in files do
    let bytes ← IO.FS.readBinFile f
    let name := f.fileName.getD f.toString
    let r := if kind == "blockctx" then fromBlockCtx name bytes else fromFixture name bytes (kind == "block")
    match r with
    | .error e =>
      failed := failed + 1
      IO.eprintln s!"{name}: {e}"
    | .ok its =>
      decoded := decoded + 1
      txns := txns + its.size
      for it in its do lines := lines ++ rows it elf
  IO.FS.writeFile outPath ("\n".intercalate lines.toList ++ "\n")
  let body := lines.toList.drop 1
  IO.println s!"{files.size} files, {decoded} decoded, {failed} not decoded, {txns} transactions, {body.length} rows"
  let verdicts := body.filterMap fun l => (l.splitOn "\t")[11]?
  for v in verdicts.eraseDups do
    IO.println s!"  {v}: {(verdicts.filter (· == v)).length}"
  return 0

/-- Everything the vector README needs about one txn fixture. -/
def showFixture (path : System.FilePath) (elf : ByteArray) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let its ← IO.ofExcept (fromFixture (path.fileName.getD "") bytes false)
  for it in its do
    let tx := it.tx
    IO.println s!"signatures-first {base58 it.sig}"
    let fmt := match tx.format with
      | .legacy => "legacy"
      | .v0 _ => "v0"
      | .v1 _ => "v1"
    IO.println s!"format {fmt} numSignatures {tx.numSignatures} readonlySigned {tx.numReadonlySigned} readonlyUnsigned {tx.numReadonlyUnsigned}"
    IO.println s!"outcome {it.outcome}"
    if let some e := it.lookupError then IO.println s!"lookup tables did not resolve: {e}"
    for (k, i) in it.keys.zipIdx do
      let st := match stateOf it.accts k.bytes with
        | some a => s!"owner {base58 a.owner.bytes} lamports {a.lamports} data_len {(a.data.getD .empty).size} executable {a.executable}"
        | none => "no state with lamports"
      let src := if i < tx.staticKeys.size then "static" else "lookup"
      IO.println s!"key {i} {src} {base58 k.bytes} signer {tx.isSigner i} writable {tx.isWritable it.keys i} {st}"
    for (ix, j) in tx.instrs.zipIdx do
      IO.println s!"instr {j} program_index {ix.programIdx} accounts {ix.accounts.toList} data {hex ix.data}"
    for a in it.accts do
      let d := a.data.getD .empty
      if a.owner == Pubkey.tokenProgram && d.size == 165 then
        IO.println s!"token_account {base58 a.address.bytes} {hex d}"
    for l in rows it elf do IO.println l
  return 0

end SolanaLiftCensus

open SolanaLiftCensus in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["show", path, elf] => showFixture path (← readElf elf)
  | [kind, path, elf, out] =>
    if kind == "txn" || kind == "block" || kind == "blockctx" then
      scan kind path (← readElf elf) out
    else do
      IO.eprintln s!"unknown kind {kind}"
      return 2
  | _ =>
    IO.eprintln "usage: solana-lift-census (txn | block | blockctx) <path> <spl_token.so> <out.tsv>\n       solana-lift-census show <txn fixture> <spl_token.so>"
    return 2
