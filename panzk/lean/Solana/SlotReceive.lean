-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.AlpenglowRun
import PanZk.Solana.BankSlab

/-!
# The receiver of a slot's receipt, as it runs

The definitions of `Solana.SlotReceipt` (that module states what the receiver does and proves
what its acceptance gives): a transaction's signed parts (`parse`), the block's entries, the
admitted voters, what the receiver holds (`Held`), the receipt's shared fields (`SlotReceipt`),
the statement it returns and `receive`. `slot-receive` (`SlotReceiveMain`) compiles this
module, which imports no circuit (`Solana.AlpenglowRun`), so its start-up evaluates none.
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
and the signatures after it. The signers are the message's first keys. -/
def layout (t : Bytes) : Option (Bytes × Nat × Nat × Nat) :=
  if t.getD 0 0 = 0x81 then
    let nsig := (t.getD 1 0).toNat
    let nkeys := (t.getD 41 0).toNat
    if nsig ≤ nkeys ∧ 42 + 32 * nkeys + 64 * nsig ≤ t.length then
      some (t.take (t.length - 64 * nsig), nsig, 42, t.length - 64 * nsig)
    else none
  else
    let (nsig, p) := shortVec t 0
    let m := p + 64 * nsig
    let h := if t.getD m 0 = 0x80 then m + 1 else m
    let (nkeys, q) := shortVec t (h + 3)
    if (t.getD h 0).toNat = nsig ∧ nsig ≤ nkeys ∧ q + 32 * nkeys ≤ t.length then
      some (t.drop m, nsig, q, p)
    else none

/-- A transaction's signed message, signers and signatures. -/
def parse (t : Bytes) : Option Signed :=
  (layout t).map fun (msg, n, ko, so) =>
    ⟨msg, (List.range n).map fun j => slice t (ko + 32 * j) 32, (List.range n).map fun j => slice t (so + 64 * j) 64⟩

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

end Solana.SlotReceipt
