-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.AlpenglowRun
import PanZk.Solana.BankSlab

/-!
# The receiver of a slot's receipt, as it runs

The definitions of `Solana.SlotReceipt` (that module states what the receiver does and proves
what its acceptance gives): a transaction's signed parts (`parse`), the block's entries, the
admitted voters, what the receiver holds (`Held`), the receipt's shared fields (`SlotReceipt`),
the statement it returns, `receive`, and the receiver's bytes (`receiveBytes`, which `panzk-zkvm`
links). This module imports no circuit (`Solana.AlpenglowRun`), so the compiled receiver's
start-up evaluates none.
-/

namespace Solana.SlotReceipt

open PanZk.Solana.Poh (Entry)
open Solana.Votor (Schedule Certificate Target Voter ranks select)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Transactions -/

/-- `short_vec` (compact-u16) at `i`: its value and the index after it, at most three bytes. -/
def shortVec (t : Bytes) (i : Nat) : Nat × Nat :=
  let b0 := (t.getD i 0).toNat
  if b0 < 128 then (b0, i + 1) else
  let b1 := (t.getD (i + 1) 0).toNat
  if b1 < 128 then (b0 % 128 + 128 * b1, i + 2) else
  (b0 % 128 + 128 * (b1 % 128) + 16384 * ((t.getD (i + 2) 0).toNat % 128), i + 3)

/-- `n` bytes of `t` at `o`. -/
def slice (t : Bytes) (o n : Nat) : Bytes := (t.drop o).take n

/-- A transaction's signed message, its signers and their signatures. -/
structure Signed where
  msg : Bytes
  keys : List Bytes
  sigs : List Bytes
  deriving DecidableEq, Repr

/-- Where a transaction's parts are (`consensus/solcap/src/tx.rs`): its signed message, its
signature count, the offset of its signers' keys and of its signatures. Legacy and v0 put a
short-vec of signatures before the message, whose header's first byte counts them and whose
short-vec of account keys follows the three header bytes; v1 (first byte `0x81`, SIMD-0385) puts
the message first, its signature count at byte 1, its key count at byte 41 and its keys at byte 42,
and the signatures after it. The signers are the message's first keys.

A transaction has at least one signature (its fee payer's; Agave's sanitizer refuses a message
whose header counts none). Bytes that count none are refused here: they would add an entry to the
block's transactions that no signature check and no proof-of-history mixin speaks of. -/
def layout (t : Bytes) : Option (Bytes × Nat × Nat × Nat) :=
  if t.getD 0 0 = 0x81 then
    let nsig := (t.getD 1 0).toNat
    let nkeys := (t.getD 41 0).toNat
    if 0 < nsig ∧ nsig ≤ nkeys ∧ 42 + 32 * nkeys + 64 * nsig ≤ t.length then
      some (t.take (t.length - 64 * nsig), nsig, 42, t.length - 64 * nsig)
    else none
  else
    let nsig := (shortVec t 0).1
    let p := (shortVec t 0).2
    let m := p + 64 * nsig
    let h := if t.getD m 0 = 0x80 then m + 1 else m
    let nkeys := (shortVec t (h + 3)).1
    let q := (shortVec t (h + 3)).2
    if 0 < nsig ∧ (t.getD h 0).toNat = nsig ∧ nsig ≤ nkeys ∧ q + 32 * nkeys ≤ t.length then
      some (t.drop m, nsig, q, p)
    else none

/-- A transaction's signed message, signers and signatures. -/
def parse (t : Bytes) : Option Signed :=
  (layout t).map fun (msg, n, ko, so) =>
    ⟨msg, (List.range n).map fun j => slice t (ko + 32 * j) 32, (List.range n).map fun j => slice t (so + 64 * j) 64⟩

/-- A parsed transaction has a signature, and as many signers as signatures. -/
theorem parse_signed {t : Bytes} {s : Signed} (h : parse t = some s) :
    0 < s.sigs.length ∧ s.keys.length = s.sigs.length := by
  simp only [parse, Option.map_eq_some_iff] at h
  obtain ⟨⟨msg, n, ko, so⟩, hl, rfl⟩ := h
  have pos : 0 < n := by
    unfold layout at hl
    split at hl <;>
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨c, -, rfl, -⟩ := hl
      exact c.1
  simpa using pos

/-- The batch's signatures of a transaction, in Link's order: message, signer, signature. -/
def Signed.items (s : Signed) : List (Bytes × Bytes × Bytes) :=
  (s.keys.zip s.sigs).map fun (k, g) => (s.msg, k, g)

/-! ## Entries -/

/-- An entry of the block as the receipt carries it: its hash count, its hash and its
transactions' wire bytes. -/
structure EntryRec where
  numHashes : Nat
  hash : Bytes
  txs : List Bytes

/-- The proof-of-history entry of a receipt's entry (each transaction its signature list) and its
transactions. -/
def EntryRec.read (e : EntryRec) : Option (Entry × List Signed) :=
  (e.txs.mapM parse).map fun ss => (⟨e.numHashes, e.hash, ss.map (·.sigs)⟩, ss)

/-! ## The receipt and the receiver -/

/-- A row of an epoch's stakes as `consensus/solcap`'s `SOLCAP01` sidecar carries it (from the
snapshot's `stakes_for(manifest, epoch)`): vote account, node, stake, compressed BLS key, whether
the key decompresses. -/
structure StakeRow where
  vote : Nat
  node : Nat
  stake : Nat
  key : List UInt8
  keyOk : Bool

/-- The epoch's voters as Agave's rank map admits them (`BLSPubkeyToRankMap::new`, Agave 4.5
`runtime/src/epoch_stakes.rs`): staked rows with a BLS key that decompresses, dropping every row
whose key or node another admitted row shares. That map is not what `getVoteAccounts` answers
during the epoch (stake as it activates then): for epoch 1117 that gave 680 voters where the map
has 644, in another order from rank 16 on. -/
def admitted (rows : List StakeRow) : List Voter :=
  let ok := rows.filter fun r => 0 < r.stake && r.keyOk && r.key != List.replicate 48 0
  let count {α : Type} [BEq α] (f : StakeRow → α) (x : α) := (ok.filter (f · == x)).length
  (ok.filter fun r => count (·.key) r.key == 1 && count (·.node) r.node == 1).map fun r =>
    ⟨r.vote, r.node, PanZk.Passkey.beNat r.key, r.stake⟩

/-- What the receiver holds: the epoch's schedule, the parent's bank hash and its last blockhash. -/
structure Held where
  schedule : Schedule
  parent : Bytes
  parentLast : Bytes

/-- The receipt's shared fields; its four proofs are checked on what `receive` returns. -/
structure SlotReceipt where
  cert : Certificate
  opening : AlpenglowBlock.Witness
  entries : List EntryRec

/-- The BLS answer the receiver's certificate proof gives: the certificate's own notarize
aggregate on the schedule's selected keys, nothing else. -/
def query (s : Schedule) (c : Certificate) (v : Votor.Vote) (keys : List Nat) (sig : Nat) : Bool :=
  v == .notarize c.slot c.block s.version && keys == (select (ranks s) c.notar.bits).map Voter.key &&
    sig == c.notar.signature

/-- Votor's checks as the receiver runs them: `runChecks w` with the BLS check answered by the
certificate proof (`query`). -/
def checks (w : AlpenglowBlock.Witness) (s : Schedule) (c : Certificate) : Votor.Checks :=
  { AlpenglowBlock.runChecks w with bls := query s c }

/-- The 64-bit word holding the big-endian 32-bit word `j` of `b`. -/
def word (b : Bytes) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (PanZk.Passkey.word32 (b.getD (4 * j) 0) (b.getD (4 * j + 1) 0)
    (b.getD (4 * j + 2) 0) (b.getD (4 * j + 3) 0)).toNat

def words (b : Bytes) (n : Nat) : List (BitVec 64) := (List.range n).map (word b)

/-- The bank step's public words (`BankOpen.stepCircuit`): the 18 words of its 72-byte inner
message, then the 8 of its bank hash. -/
def pubWords (inner bank : Bytes) : List (BitVec 64) := words inner 18 ++ words bank 8

/-- What the receiver returns: the target, every proof's public input, the entries it chained. -/
structure Statement where
  target : Target
  /-- The certificate proof's message, the epoch proof's keys, the certificate proof's inclusion
  bits and signature. -/
  payload : Bytes
  keys : List Bytes
  bits : List Bool
  signature : Bytes
  /-- The block's signature count and the bank step's public words. -/
  signatures : Nat
  pubIo : List (BitVec 64)
  /-- The Ed25519 batch's signatures: message, signer, signature. -/
  items : List (Bytes × Bytes × Bytes)
  /-- The block's proof-of-history entries. -/
  poh : List Entry

/-- **The receiver of a slot's receipt.** -/
def receive (h : Held) (r : SlotReceipt) : Option Statement := do
  let s := h.schedule
  let c := r.cert
  let opened ← AlpenglowBlock.target s.network c.slot s.version c.block r.opening
  let t ← Votor.receive (checks r.opening s c) s [] c ⟨opened, 0⟩
  let payload ← (Votor.Vote.notarize c.slot c.block s.version).payload
  let read ← r.entries.mapM EntryRec.read
  let poh := read.map (·.1)
  let items := (read.flatMap (·.2)).flatMap Signed.items
  let n := PanZk.Solana.Poh.signatureCount poh
  let last := PanZk.Passkey.beBytes 32 t.last
  if PanZk.Solana.Poh.SlotOk .alpenglow h.parentLast poh = true ∧
      PanZk.Solana.Poh.final h.parentLast poh = last ∧ n < 2 ^ 64 ∧ h.parent.length = 32 ∧
      items.all (fun i => i.2.1.length == 32 && i.2.2.length == 64) = true then
    some ⟨t, payload, (ranks s).map fun v => PanZk.Passkey.beBytes 48 v.key,
      (Consensus.keyTable (ranks s) c.notar.bits).map (·.2), PanZk.Passkey.beBytes 96 c.notar.signature, n,
      pubWords (h.parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last)
        (PanZk.Passkey.beBytes 32 t.bank),
      items, poh⟩
  else none

/-! ## The receiver's bytes

`receiveBytes` is the compiled receiver's entry, which `panzk-zkvm` (`solana_slot`, feature
`lean-native`) links as `dww_slot_receive`: it reads what the receiver holds and a receipt's
shared fields from bytes (`input`: `held`, then `shared` to the end), evaluates `receive` and
writes the statement (`encode`).

`Solana.SlotReceiveBytes` proves of `shared` and `input` that a receipt's shared fields have
exactly one byte form: `shared` returns `r` exactly on the bytes `SlotReceipt.encode r`
(`shared_iff`, `shared_injective`), and the bytes `input` reads after the held prefix are
`encode` of the receipt it returns (`input_bytes`, `input_injective`). No theorem speaks of what
`held` returns for its bytes (the stake rows go through `admitted`, and a row's last byte is read
as "is it 1"), nor of the statement's bytes (`encode` here and its Rust reader, `Statement::decode`).

Input, little-endian (`SLOTRCV1`):
* held: network, shred version, epoch width, epoch, anchor (`u64` each); the epoch's stake rows
  (`u32` count, each `SOLCAP01`'s 121 bytes: vote 32, node 32, stake `u64`, BLS key 48, key decodes
  `u8`), from which `admitted` takes the voters; the parent bank hash (32) and its last blockhash (32);
* the receipt's shared fields (`solana_slot::SlotReceipt`'s consensus section): the certificate
  (slot `u64`, BlockId 32, the notarize aggregate, a flag and the finalize aggregate; an aggregate is
  `u32` bit count, one byte a bit, signature 96; the flag and every bit is the byte `0` or `1`); the opening (parent slot `u64`, parent BlockId 32,
  `u32` count of 20-byte batch roots, five shreds each header 24, `u32` body length, body, chained
  root 32, six 20-byte siblings); the entries (`u32` count, each `num_hashes` `u64`, hash 32,
  `u32` transaction count, each transaction `u16` length and bytes).

Output (`SLOTSTM1`): a byte `1` and the statement (target: network, version, slot `u64`, BlockId,
bank hash, last blockhash 32 each, producer time `u64`; payload `u32` length and bytes; keys `u32`
count of 48; bits `u32` count, a byte each; signature 96; signature count `u64`; public words `u32`
count of `u64`; signatures `u32` count, each signer 32, signature 64, `u32` message length and
message), or a byte `0` and the reason as text.
-/

abbrev Reader := StateT Nat (ExceptT String (ReaderT ByteArray Id))

def bytes (n : Nat) : Reader (List UInt8) := do
  let b ← read
  let o ← get
  unless o + n ≤ b.size do throw s!"input ends at byte {b.size}, {n} bytes wanted at {o}"
  set (o + n)
  return (b.extract o (o + n)).toList

def le (n : Nat) : Reader Nat := do
  return (← bytes n).foldr (fun x acc => x.toNat + 256 * acc) 0

def many {α : Type} (n : Nat) (f : Reader α) : Reader (List α) := do
  let mut out := #[]
  for _ in [0:n] do out := out.push (← f)
  return out.toList

/-- A flag of the receipt: one byte, `0` or `1`. Any other byte is refused, so a receipt's flags
and inclusion bits have one byte form. -/
def flag : Reader Bool := do
  let b ← le 1
  unless b ≤ 1 do throw s!"a flag byte is {b}, not 0 or 1"
  return b == 1

def aggregate : Reader Votor.Aggregate := do
  let n ← le 4
  let bits ← many n flag
  return ⟨bits, PanZk.Passkey.beNat (← bytes 96)⟩

/-- A flag, then the finalize aggregate when it is set. -/
def finalizeAggregate : Reader (Option Votor.Aggregate) := do
  if ← flag then some <$> aggregate else pure none

def packet : Reader AlpenglowBlock.Packet := do
  let header ← bytes 24
  let body ← bytes (← le 4)
  let chained ← bytes 32
  return ⟨header, body, chained, ← many 6 (bytes 20)⟩

def entry : Reader EntryRec := do
  let numHashes ← le 8
  let hash ← bytes 32
  let n ← le 4
  return ⟨numHashes, hash, ← many n (do bytes (← le 2))⟩

/-- What the receiver holds, the first part of its input. -/
def held : Reader Held := do
  unless (← bytes 8) == "SLOTRCV1".toUTF8.toList do throw "not SLOTRCV1"
  let network ← le 8
  let version ← le 8
  let width ← le 8
  let epoch ← le 8
  let anchor ← le 8
  let rows ← many (← le 4) (do
    let vote ← bytes 32
    let node ← bytes 32
    let stake ← le 8
    let key ← bytes 48
    return (⟨PanZk.Passkey.beNat vote, PanZk.Passkey.beNat node, stake, key, (← le 1) == 1⟩ : StakeRow))
  let parent ← bytes 32
  let parentLast ← bytes 32
  return ⟨⟨network, version, width, epoch, anchor, admitted rows⟩, parent, parentLast⟩

/-- A receipt's shared fields, the rest of the input. -/
def shared : Reader SlotReceipt := do
  let slot ← le 8
  let block ← bytes 32
  let notar ← aggregate
  let finalize ← finalizeAggregate
  let parentSlot ← le 8
  let parentId ← bytes 32
  let roots ← many (← le 4) (bytes 20)
  let [before, first, stop, tick, last] ← many 5 packet | throw "five shreds"
  let entries ← many (← le 4) entry
  return ⟨⟨slot, PanZk.Passkey.beNat block, notar, finalize⟩,
    ⟨roots, before, first, stop, tick, last, parentSlot, parentId⟩, entries⟩

/-- The receiver's whole input: what it holds, then a receipt's shared fields, then nothing. -/
def input : Reader (Held × SlotReceipt) := do
  let h ← held
  let r ← shared
  let b ← read
  unless (← get) == b.size do throw "bytes after the entries"
  return (h, r)

def leBytes (k n : Nat) : List UInt8 := PanZk.Solana.leBytes k n

def encode (st : Statement) : ByteArray := Id.run do
  let mut o : Array UInt8 := "SLOTSTM1".toUTF8.toList.toArray.push 1
  let put (o : Array UInt8) (l : List UInt8) : Array UInt8 := l.foldl Array.push o
  let t := st.target
  for x in [leBytes 8 t.network, leBytes 8 t.version, leBytes 8 t.slot, PanZk.Passkey.beBytes 32 t.block,
      PanZk.Passkey.beBytes 32 t.bank, PanZk.Passkey.beBytes 32 t.last, leBytes 8 t.nanos,
      leBytes 4 st.payload.length, st.payload, leBytes 4 st.keys.length] do
    o := put o x
  for k in st.keys do o := put o k
  o := put o (leBytes 4 st.bits.length)
  for b in st.bits do o := o.push (if b then 1 else 0)
  o := put o st.signature
  o := put o (leBytes 8 st.signatures)
  o := put o (leBytes 4 st.pubIo.length)
  for w in st.pubIo do o := put o (leBytes 8 w.toNat)
  o := put o (leBytes 4 st.items.length)
  for (m, k, g) in st.items do
    o := put o k
    o := put o g
    o := put o (leBytes 4 m.length)
    o := put o m
  return ⟨o⟩

/-- A refusal: `SLOTSTM1`, a byte `0` and the reason. -/
def refuse (why : String) : ByteArray := "SLOTSTM1".toUTF8.push 0 ++ why.toUTF8

/-- **The compiled receiver**: what the receiver holds and the shared fields `b` (`input`)
received, the statement encoded (`encode`), or a refusal. -/
@[export dww_slot_receive]
def receiveBytes (b : ByteArray) : ByteArray :=
  match ((input.run 0).run).run b with
  | .error e => refuse s!"decode: {e}"
  | .ok ((h, r), _) =>
    match receive h r with
    | none => refuse "receive refuses the receipt"
    | some st => encode st

end Solana.SlotReceipt
