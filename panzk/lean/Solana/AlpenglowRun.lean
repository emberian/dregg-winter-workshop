-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.Poh
import Solana.Votor
import Dsig.Bls12381.Pairing
import Dsig.Prelude.CollisionIn

/-!
# Opening an Alpenglow block, as its receiver runs it

The definitions `Solana.AlpenglowBlock` proves its theorems about (that module's documentation
explains them against Agave 4.5.0): the shred and BlockId trees, `opens`, the target a witness
opens (`target`), Votor's checks with the opening computed (`runChecks`), and the key table of an
aggregate over the ranked voters (`Consensus.keyTable`).

A compiled Lean program evaluates every nullary definition of every module it imports before
`main`. This module and the slot receiver's (`Solana.SlotReceive`) import no circuit, so the
compiled receiver (`slot-receive`, `panzk-zkvm` `solana_slot`) evaluates none: through
`Solana.Consensus` the BLS key, certificate and pairing circuits, the Ed25519 pieces and the
Sepolia test vectors took 2.1 s and 1.66 GB before the receiver read its input.
-/

namespace Solana.AlpenglowBlock

open PanZk.Passkey (sha256)
open PanZk.Solana (leBytes leBytes_length leBytes_injective)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Hashes -/

/-- `SOLANA_MERKLE_SHREDS_` in ASCII. -/
def shredsTag : Bytes := [83, 79, 76, 65, 78, 65, 95, 77, 69, 82, 75, 76, 69, 95, 83, 72, 82, 69, 68, 83, 95]

/-- `MERKLE_HASH_PREFIX_LEAF`, `b"\x00SOLANA_MERKLE_SHREDS_LEAF"`. -/
def leafPrefix : Bytes := 0 :: shredsTag ++ [76, 69, 65, 70]
/-- `MERKLE_HASH_PREFIX_NODE`, `b"\x01SOLANA_MERKLE_SHREDS_NODE"`. -/
def nodePrefix : Bytes := 1 :: shredsTag ++ [78, 79, 68, 69]

#guard leafPrefix == 0 :: "SOLANA_MERKLE_SHREDS_LEAF".toUTF8.toList
#guard nodePrefix == 1 :: "SOLANA_MERKLE_SHREDS_NODE".toUTF8.toList

theorem nodePrefix_length : nodePrefix.length = 26 := by decide
theorem leafPrefix_length : leafPrefix.length = 26 := by decide

/-- The 20 bytes a node reads of a child. -/
def tr (h : Bytes) : Bytes := h.take 20

/-- SHA-256 truncated to its first 20 bytes. -/
def sha20 (x : Bytes) : Bytes := tr (sha256 x)

/-- `join_nodes`. -/
def pair (l r : Bytes) : Bytes := sha256 (nodePrefix ++ tr l ++ tr r)

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := PanZk.Solana.Poh.sha256_length m

theorem tr_length {x : Bytes} (h : 20 ≤ x.length) : (tr x).length = 20 := by
  simp [tr]; omega

theorem sha_tr {x y : Bytes} (h : tr (sha256 x) = tr (sha256 y)) :
    x = y ∨ Dsig.CollisionIn sha20 [x, y] :=
  Dsig.eq_or_collisionIn_pair (H := sha20) h

theorem pair_length (l r : Bytes) : (pair l r).length = 32 := sha256_length _

theorem pair_pre_length {l r : Bytes} (hl : 20 ≤ l.length) (hr : 20 ≤ r.length) :
    (nodePrefix ++ tr l ++ tr r).length = 66 := by
  simp [nodePrefix_length, tr_length hl, tr_length hr]

/-- Equal truncated parents: equal truncated children, or the two node preimages collide under
20-byte-truncated SHA-256. -/
theorem pair_inv {l r l' r' : Bytes} (hl : 20 ≤ l.length) (hl' : 20 ≤ l'.length)
    (e : tr (pair l r) = tr (pair l' r')) :
    (tr l = tr l' ∧ tr r = tr r') ∨
      Dsig.CollisionIn sha20 [nodePrefix ++ tr l ++ tr r, nodePrefix ++ tr l' ++ tr r'] := by
  rcases sha_tr e with p | c
  · have len : (nodePrefix ++ tr l).length = (nodePrefix ++ tr l').length := by
      simp [tr_length hl, tr_length hl']
    obtain ⟨a, b⟩ := List.append_inj p len
    exact .inl ⟨(List.append_inj a rfl).2, b⟩
  · exact .inr c

/-! ## Shreds -/

/-- A data shred without its signatures: the 24 header bytes after the leader signature, the
body (`size - 88` bytes), the chained root, and the path of six 20-byte siblings. -/
structure Packet where
  header : Bytes
  body : Bytes
  chained : Bytes
  path : List Bytes

def byteAt (b : Bytes) (i : Nat) : Nat := (b.getD i 0).toNat

def le16At (b : Bytes) (i : Nat) : Nat := byteAt b i + 256 * byteAt b (i + 1)

/-- Little-endian number of a byte string. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- Data capacity of a chained Merkle data shred with six proof entries. -/
def capacity (variant : Nat) : Option Nat :=
  if variant = 0x96 then some 963 else if variant = 0xb6 then some 899 else none

/-- The leaf's preimage, the data region restored with its zero padding. -/
def leafPreimage (cap : Nat) (p : Packet) : Bytes :=
  leafPrefix ++ p.header ++ (p.body ++ List.replicate (cap - p.body.length) 0 ++ p.chained)

/-- From a node at position `pos` up through its siblings. -/
def foldPath : Nat → Bytes → List Bytes → Bytes
  | _, node, [] => node
  | pos, node, s :: ss => foldPath (pos / 2) (if pos % 2 = 0 then pair node s else pair s node) ss

/-- Every SHA-256 input hashed while folding `node` at position `pos` up through `ps`. -/
def foldPathInputs : Nat → Bytes → List Bytes → List Bytes
  | _, _, [] => []
  | pos, node, s :: ss =>
    let pre := if pos % 2 = 0 then nodePrefix ++ tr node ++ tr s else nodePrefix ++ tr s ++ tr node
    pre :: foldPathInputs (pos / 2) (if pos % 2 = 0 then pair node s else pair s node) ss

/-- The FEC-set root of packet `p` at erasure position `pos` (empty if variant is invalid). -/
def packetRoot (pos : Nat) (p : Packet) : Bytes :=
  match capacity (byteAt p.header 0) with
  | none => []
  | some cap => foldPath pos (sha256 (leafPreimage cap p)) p.path

/-- Every SHA-256 input hashed by `packet` at erasure position `pos`. -/
def packetInputs (pos : Nat) (p : Packet) : List Bytes :=
  match capacity (byteAt p.header 0) with
  | none => []
  | some cap =>
    let leaf := leafPreimage cap p
    leaf :: foldPathInputs pos (sha256 leaf) p.path

/-- The header checks of `footer.rs::packet_root`. -/
def Packet.ok (slot version index : Nat) (completion : Option Nat) (cap : Nat) (p : Packet) : Bool :=
  p.header.length == 24 && p.chained.length == 32 && p.path.length == 6 &&
    p.path.all (·.length == 20) &&
    (p.header.drop 1).take 8 == leBytes 8 slot && (p.header.drop 9).take 4 == leBytes 4 index &&
    (p.header.drop 13).take 2 == leBytes 2 version &&
    (p.header.drop 15).take 4 == leBytes 4 (index - index % 32) &&
    le16At p.header 19 != 0 && decide (le16At p.header 19 ≤ slot) &&
    (match completion with
      | none => true
      | some f => f == byteAt p.header 21 / 64 * 64) &&
    decide (le16At p.header 22 ≤ 88 + cap) && p.body.length + 88 == le16At p.header 22

/-- The FEC-set root a data shred proves, and its body. -/
def packet (slot version index : Nat) (completion : Option Nat) (p : Packet) : Option (Bytes × Bytes) :=
  match capacity (byteAt p.header 0) with
  | none => none
  | some cap =>
    if p.ok slot version index completion cap then
      some (foldPath (index % 32) (sha256 (leafPreimage cap p)) p.path, p.body)
    else none

/-! ## The BlockId tree -/

def upLevel : List Bytes → List Bytes
  | [] => []
  | [a] => [pair a a]
  | a :: b :: rest => pair a b :: upLevel rest

/-- Every SHA-256 input hashed while computing `upLevel l`. -/
def upLevelInputs : List Bytes → List Bytes
  | [] => []
  | [a] => [nodePrefix ++ tr a ++ tr a]
  | a :: b :: rest => (nodePrefix ++ tr a ++ tr b) :: upLevelInputs rest

theorem upLevel_length : ∀ l : List Bytes, (upLevel l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [upLevel]
  | _ :: _ :: rest => by
    simp only [upLevel, List.length_cons, upLevel_length rest]
    omega

def upRoot (l : List Bytes) : Bytes :=
  if _h : l.length ≤ 1 then l.headD [] else upRoot (upLevel l)
termination_by l.length
decreasing_by rw [upLevel_length]; omega

/-- Every SHA-256 input hashed while computing `upRoot l`. -/
def upRootInputs (l : List Bytes) : List Bytes :=
  if _h : l.length ≤ 1 then [] else upLevelInputs l ++ upRootInputs (upLevel l)
termination_by l.length
decreasing_by rw [upLevel_length]; omega

/-- The parent leaf preimage. -/
def linkPreimage (parentSlot : Nat) (parent : Bytes) (count : Nat) : Bytes :=
  leBytes 8 parentSlot ++ parent ++ leBytes 4 count

/-- The parent leaf. -/
def link (parentSlot : Nat) (parent : Bytes) (count : Nat) : Bytes :=
  sha256 (linkPreimage parentSlot parent count)

/-- `MAX_DATA_SHREDS_PER_SLOT / 32` FEC sets at most. -/
def maxFecSets : Nat := 1024

/-! ## The opening -/

structure Opening where
  bank : Bytes
  last : Bytes
  producerNs : Nat
  parentSlot : Nat
  parent : Bytes
  deriving DecidableEq, Repr

/-- The footer marker and the final tick entry batch. -/
def fields (parentSlot : Nat) (parent marker entry : Bytes) : Option Opening :=
  if decide (58 ≤ marker.length) && marker.take 11 == [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] &&
      le16At marker 11 + 13 == marker.length && byteAt marker 13 == 1 &&
      entry.length == 56 && entry.take 8 == leBytes 8 1 && (entry.drop 8).take 8 == leBytes 8 1 &&
      entry.drop 48 == List.replicate 8 0 then
    some ⟨(marker.drop 14).take 32, (entry.drop 16).take 32, leNat ((marker.drop 46).take 8),
      parentSlot, parent⟩
  else none

/-- What the receiver is given besides the certified triple. -/
structure Witness where
  fecRoots : List Bytes
  before : Packet
  first : Packet
  stop : Packet
  tick : Packet
  last : Packet
  parentSlot : Nat
  parent : Bytes

/-- The upper tree's leaves. -/
def leaves (w : Witness) (prev mr tk : Bytes) : List Bytes :=
  w.fecRoots ++ [prev, mr, tk, link w.parentSlot w.parent (w.fecRoots.length + 3)]

/-- Every SHA-256 input hashed by `opens` on witness `w` (independent of slot, version, and BlockId). -/
def witnessInputs (w : Witness) : List Bytes :=
  let prev := packetRoot 31 w.before
  let mr := packetRoot 0 w.first
  let tk := packetRoot 0 w.tick
  packetInputs 0 w.first ++ packetInputs 0 w.tick ++
    (linkPreimage w.parentSlot w.parent (w.fecRoots.length + 3) :: upRootInputs (leaves w prev mr tk))

/-- **`footer.rs::open`.** -/
def opens (slot version : Nat) (block : Bytes) (w : Witness) : Option Opening :=
  let count := w.fecRoots.length + 3
  let start := (count - 2) * 32
  match packet slot version (start - 1) (some 0x40) w.before,
      packet slot version start (some 0) w.first,
      packet slot version (start + 31) (some 0x40) w.stop,
      packet slot version (start + 32) (some 0) w.tick,
      packet slot version (start + 63) (some 0xc0) w.last with
  | some (prev, _), some (mr, marker), some (er, _), some (tk, entry), some (lr, _) =>
    if count ≤ maxFecSets ∧ (∀ x ∈ w.fecRoots, x.length = 20) ∧ w.parentSlot < slot ∧
        w.parentSlot < 2 ^ 64 ∧ w.parent.length = 32 ∧ mr = er ∧ tk = lr ∧
        upRoot (leaves w prev mr tk) = block
    then fields w.parentSlot w.parent marker entry else none
  | _, _, _, _, _ => none

/-! ## The receiver that is run -/

/-- The target a witness opens at a certified `(slot, shred version, BlockId)`. -/
def target (network slot version block : Nat) (w : Witness) : Option Votor.Target :=
  (opens slot version (PanZk.Passkey.beBytes 32 block) w).map fun o =>
    ⟨network, version, slot, block, PanZk.Passkey.beNat o.bank, PanZk.Passkey.beNat o.last, o.producerNs⟩

/-- Votor's checks with the opening computed from the witness `w`. -/
def runChecks (w : Witness) : Votor.Checks where
  bls v keys sig := (v.payload.map fun msg =>
    Dsig.Bls12381.blsVerify msg (keys.map (PanZk.Passkey.beBytes 48)) (PanZk.Passkey.beBytes 96 sig)).getD false
  opens t _ := target t.network t.slot t.version t.block w == some t
  transition _ _ := false

end Solana.AlpenglowBlock

namespace Solana.Consensus

open Votor (Voter)

/-- The key table of an aggregate over the ranked voters `vs` with bitmap `bits`: every voter's
48-byte key in rank order with its bit, a voter past the bitmap's end with bit `false` (Base2's
missing suffix, `Votor.select`). Its keys are the ranked voters' whatever the bitmap's length, so
one epoch proof on them serves every certificate of the epoch. -/
def keyTable : List Voter → List Bool → List (List UInt8 × Bool)
  | [], _ => []
  | v :: vs, [] => (PanZk.Passkey.beBytes 48 v.key, false) :: keyTable vs []
  | v :: vs, b :: bs => (PanZk.Passkey.beBytes 48 v.key, b) :: keyTable vs bs

end Solana.Consensus
