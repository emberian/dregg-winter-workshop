-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceive

/-!
# `slot-receive`: the receiver of a slot's receipt, compiled

`slot-receive` reads what the receiver holds and a receipt's shared fields on standard input,
evaluates `Solana.SlotReceipt.receive` on them and writes the statement it returns, every proof's
public input, on standard output. `panzk-zkvm`'s `solana_slot::receive` runs it as a child process
and then checks each proof on exactly those public inputs.

Prototype: the Rust receiver trusts this process's output and its decoding of the bytes below into
`Held` and `SlotReceipt` (`read`), which no theorem covers; the theorem is about `receive`. The end
state is the receiver linked into the Rust, not a process.

Input, little-endian (`SLOTRCV1`):
* held: network, shred version, epoch width, epoch, anchor (`u64` each); the epoch's stake rows
  (`u32` count, each `SOLCAP01`'s 121 bytes: vote 32, node 32, stake `u64`, BLS key 48, key decodes
  `u8`), from which `admitted` takes the voters; the parent bank hash (32) and its last blockhash (32);
* the receipt's shared fields (`solana_slot::SlotReceipt`'s consensus section): the certificate
  (slot `u64`, BlockId 32, the notarize aggregate, a flag and the finalize aggregate; an aggregate is
  `u32` bit count, one byte a bit, signature 96); the opening (parent slot `u64`, parent BlockId 32,
  `u32` count of 20-byte batch roots, five shreds each header 24, `u32` body length, body, chained
  root 32, six 20-byte siblings); the entries (`u32` count, each `num_hashes` `u64`, hash 32,
  `u32` transaction count, each transaction `u16` length and bytes).

Output (`SLOTSTM1`): a byte `1` and the statement (target: network, version, slot `u64`, BlockId,
bank hash, last blockhash 32 each, producer time `u64`; payload `u32` length and bytes; keys `u32`
count of 48; bits `u32` count, a byte each; signature 96; signature count `u64`; public words `u32`
count of `u64`; signatures `u32` count, each signer 32, signature 64, `u32` message length and
message), or a byte `0` and the reason as text.
-/

namespace Solana.SlotReceiveMain

open Solana.SlotReceipt

set_option autoImplicit false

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

def aggregate : Reader Votor.Aggregate := do
  let n ← le 4
  let bits ← many n (return (← le 1) == 1)
  return ⟨bits, PanZk.Passkey.beNat (← bytes 96)⟩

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

def input : Reader (Held × SlotReceipt) := do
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
  let slot ← le 8
  let block ← bytes 32
  let notar ← aggregate
  let finalize ← if (← le 1) == 1 then some <$> aggregate else pure none
  let parentSlot ← le 8
  let parentId ← bytes 32
  let roots ← many (← le 4) (bytes 20)
  let [before, first, stop, tick, last] ← many 5 packet | throw "five shreds"
  let entries ← many (← le 4) entry
  let b ← read
  unless (← get) == b.size do throw "bytes after the entries"
  return (⟨⟨network, version, width, epoch, anchor, admitted rows⟩, parent, parentLast⟩,
    ⟨⟨slot, PanZk.Passkey.beNat block, notar, finalize⟩,
      ⟨roots, before, first, stop, tick, last, parentSlot, parentId⟩, entries⟩)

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

end Solana.SlotReceiveMain

open Solana.SlotReceiveMain in
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut buf := ByteArray.empty
  repeat
    let chunk ← stdin.read 1048576
    if chunk.isEmpty then break
    buf := buf ++ chunk
  let out ← IO.getStdout
  let refuse (m : String) : IO UInt32 := do
    out.write ("SLOTSTM1".toUTF8.push 0 ++ m.toUTF8)
    out.flush
    return 1
  match ((input.run 0).run).run buf with
  | .error e => refuse s!"decode: {e}"
  | .ok ((h, r), _) =>
    match Solana.SlotReceipt.receive h r with
    | none => refuse "receive refuses the receipt"
    | some st =>
      out.write (encode st)
      out.flush
      return 0
