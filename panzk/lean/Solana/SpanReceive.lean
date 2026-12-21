-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceive

/-!
# The receiver of a span of slots under one certificate, as it runs

A span receipt is a chain of consecutive blocks with ONE certificate, for its last block (the
tip). A bank hash is `SHA-256` of an inner hash and the bank's lattice vector, and the inner hash
is `SHA-256(parent bank hash ‖ signature count ‖ last blockhash)`: a bank hash commits to its
parent's. So a certificate for the tip's bank hash finalizes every bank before it in the span, and
the blocks before the tip (the links) carry no certificate and no opening of a BlockId.

* A link (`Link`) is the bank hash it claims and its entries with their transactions. The receiver
  (`receiveLink`) recomputes the link's proof of history from the last blockhash before it, counts
  its signatures and returns its bank step's public words: the inner message
  `parent ‖ LE64 count ‖ last`, `last` the hash its entries end at, then the claimed bank hash
  (`Solana.SlotReceipt.pubWords`, the words of `PanZk.Solana.BankOpen.stepCircuit`).
* `receiveLinks` runs the links in order: each starts from the bank hash and last blockhash of the
  one before, the first from what the receiver holds.
* The tip is a slot's receipt (`Solana.SlotReceipt.SlotReceipt`): `Solana.SlotReceipt.receive`
  holding the last link's bank hash and last blockhash, with the epoch's schedule the receiver
  holds. Its certificate is the span's only one.

`receive` returns every proof's public input (`SpanStatement`): each link's bank step words and
signatures, and the tip's statement. A claimed bank hash is checked by nothing here: it is the
output word of its own bank step and the parent word of the next, and the last step's output is
the bank hash the certificate's target names. `Solana.SpanReceipt` proves what acceptance gives
with the proofs' statements.

`receiveBytes` is the compiled receiver's entry (`panzk-zkvm` `solana_slot::span`, feature
`lean-native`, links it as `dww_span_receive`). This module imports no circuit.
-/

namespace Solana.SpanReceipt

open PanZk.Solana.Poh (Entry)
open Solana.SlotReceipt (Bytes EntryRec Signed Held SlotReceipt Statement pubWords)

set_option autoImplicit false

/-- A slot of the span before its tip: the bank hash it claims and its entries. -/
structure Link where
  bank : Bytes
  entries : List EntryRec

/-- What the receiver returns for a link: the bank hash and last blockhash the next slot starts
from, its signature count, its bank step's public words, its signatures (message, signer,
signature) and its proof-of-history entries. -/
structure LinkStatement where
  bank : Bytes
  last : Bytes
  signatures : Nat
  pubIo : List (BitVec 64)
  items : List (Bytes × Bytes × Bytes)
  poh : List Entry

/-- **The receiver of a link**, from the bank hash `parent` and last blockhash `parentLast` before
it. -/
def receiveLink (parent parentLast : Bytes) (l : Link) : Option LinkStatement := do
  let read ← l.entries.mapM EntryRec.read
  let poh := read.map (·.1)
  let items := (read.flatMap (·.2)).flatMap Signed.items
  let n := PanZk.Solana.Poh.signatureCount poh
  let last := PanZk.Solana.Poh.final parentLast poh
  if PanZk.Solana.Poh.SlotOk .alpenglow parentLast poh = true ∧ n < 2 ^ 64 ∧ parent.length = 32 ∧
      last.length = 32 ∧ l.bank.length = 32 ∧
      items.all (fun i => i.2.1.length == 32 && i.2.2.length == 64) = true then
    some ⟨l.bank, last, n,
      pubWords (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last) l.bank, items, poh⟩
  else none

/-- The links in order from `parent` and `parentLast`: their statements, then the bank hash and
last blockhash the tip starts from. -/
def receiveLinks : Bytes → Bytes → List Link → Option (List LinkStatement × Bytes × Bytes)
  | parent, parentLast, [] => some ([], parent, parentLast)
  | parent, parentLast, l :: ls => do
    let s ← receiveLink parent parentLast l
    let (ss, p, q) ← receiveLinks s.bank s.last ls
    some (s :: ss, p, q)

/-- A span's shared fields: its links, then its tip with the span's certificate. -/
structure SpanReceipt where
  links : List Link
  tip : SlotReceipt

/-- What the receiver returns: every link's statement and the tip's. -/
structure SpanStatement where
  links : List LinkStatement
  tip : Statement

/-- **The receiver of a span.** -/
def receive (h : Held) (r : SpanReceipt) : Option SpanStatement := do
  let (links, parent, parentLast) ← receiveLinks h.parent h.parentLast r.links
  let tip ← Solana.SlotReceipt.receive ⟨h.schedule, parent, parentLast⟩ r.tip
  some ⟨links, tip⟩

/-- The bank steps' public words, links then `tip`: one bank step proof is checked on each. -/
def pubIosFrom : List LinkStatement → List (BitVec 64) → List (List (BitVec 64))
  | [], tip => [tip]
  | s :: ss, tip => s.pubIo :: pubIosFrom ss tip

/-- The bank steps' public words of a span, in block order. -/
def SpanStatement.pubIos (st : SpanStatement) : List (List (BitVec 64)) := pubIosFrom st.links st.tip.pubIo

/-- Each slot's last blockhash before it and its proof-of-history entries, from `start`, links
then `tip`. -/
def slotsFrom : Bytes → List LinkStatement → List Entry → List (Bytes × List Entry)
  | start, [], tip => [(start, tip)]
  | start, s :: ss, tip => (start, s.poh) :: slotsFrom s.last ss tip

/-- Each slot of a span as its proof of history sees it, in block order, the first from
`parentLast`. -/
def SpanStatement.slots (parentLast : Bytes) (st : SpanStatement) : List (Bytes × List Entry) :=
  slotsFrom parentLast st.links st.tip.poh

/-- The span's signatures in block order (message, signer, signature): the Ed25519 batches are
checked on these. -/
def SpanStatement.items (st : SpanStatement) : List (Bytes × Bytes × Bytes) :=
  st.links.flatMap (·.items) ++ st.tip.items

/-! ## The receiver's bytes

Input, little-endian: what the receiver holds (`Solana.SlotReceipt.held`, `SLOTRCV1`), the links
(`u32` count, each its claimed bank hash 32 and its entries as a slot receipt's: `u32` count, each
`num_hashes` `u64`, hash 32, `u32` transaction count, each transaction `u16` length and bytes),
then the tip's shared fields (`Solana.SlotReceipt.shared`) to the end.

Output (`SPANSTM1`): a byte `1`, the links (`u32` count, each bank hash 32, last blockhash 32,
signature count `u64`, public words `u32` count of `u64`, signatures `u32` count, each signer 32,
signature 64, `u32` message length and message), then the tip's statement as
`Solana.SlotReceipt.encode` writes it (`SLOTSTM1` and all); or a byte `0` and the reason as text.

No theorem covers these bytes: `receive` is what `Solana.SpanReceipt` speaks of. -/

open Solana.SlotReceipt (Reader bytes le many entry held shared leBytes)

/-- A link: its claimed bank hash, then its entries. -/
def link : Reader Link := do
  let bank ← bytes 32
  return ⟨bank, ← many (← le 4) entry⟩

/-- The receiver's whole input: what it holds, the links, the tip's shared fields, then nothing. -/
def input : Reader (Held × SpanReceipt) := do
  let h ← held
  let links ← many (← le 4) link
  let tip ← shared
  let b ← read
  unless (← get) == b.size do throw "bytes after the tip's entries"
  return (h, ⟨links, tip⟩)

def encodeLink (o : Array UInt8) (s : LinkStatement) : Array UInt8 := Id.run do
  let put (o : Array UInt8) (l : List UInt8) : Array UInt8 := l.foldl Array.push o
  let mut o := put (put (put o s.bank) s.last) (leBytes 8 s.signatures)
  o := put o (leBytes 4 s.pubIo.length)
  for w in s.pubIo do o := put o (leBytes 8 w.toNat)
  o := put o (leBytes 4 s.items.length)
  for (m, k, g) in s.items do
    o := put o k
    o := put o g
    o := put o (leBytes 4 m.length)
    o := put o m
  return o

def encode (st : SpanStatement) : ByteArray := Id.run do
  let mut o : Array UInt8 := "SPANSTM1".toUTF8.toList.toArray.push 1
  o := (leBytes 4 st.links.length).foldl Array.push o
  for s in st.links do o := encodeLink o s
  return ⟨o⟩ ++ Solana.SlotReceipt.encode st.tip

/-- A refusal: `SPANSTM1`, a byte `0` and the reason. -/
def refuse (why : String) : ByteArray := "SPANSTM1".toUTF8.push 0 ++ why.toUTF8

/-- **The compiled receiver of a span**: what the receiver holds and the span's shared fields `b`
(`input`) received, the statement encoded (`encode`), or a refusal. -/
@[export dww_span_receive]
def receiveBytes (b : ByteArray) : ByteArray :=
  match ((input.run 0).run).run b with
  | .error e => refuse s!"decode: {e}"
  | .ok ((h, r), _) =>
    match receive h r with
    | none => refuse "receive refuses the span"
    | some st => encode st

end Solana.SpanReceipt
