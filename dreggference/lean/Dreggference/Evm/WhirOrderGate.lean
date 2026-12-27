-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OrderEscrow
import Dreggference.Evm.Erc8551Pack
import Dreggference.Evm.Blake3Anchor

/-!
# A gate of records under proved roots

`OrderEscrow.escrow` asks one contract `known(leaf)`. `gate` answers it from proofs: it keeps the roots of trees of records that its pinned
verifier accepted a proof for, and the leaves somebody opened under one of them.

* `setAnchor(bytes32 anchorDigest, uint64 seq, bytes32 recordsRoot, bytes32 bankHash)`: callable only by `p.anchorAuthority`. The contract
  `p.certificates` (`AlpenglowCertVerifier`) answers `finalizedBank(seq)` with `bankHash`, which is not zero, and `anchorDigest` is
  the BLAKE3 digest of `(seq, recordsRoot, bankHash)` under the program and the genesis hash. Marks `anchorDigest` in bit 2 of its storage slot,
  so ONE immutable verifying key `p.vk` settles batches `seq = 1, 2, ...`. **The certificate is about the bank hash. That `recordsRoot` is a tree of
  records of that bank is the authority's word**: nothing that a validator signs names it.
* `admitBatch(bytes32 recordsRoot, uint64 batchSeq, bytes32 anchorDigest, bytes proof)`: anybody. Requires `anchorDigest ≠ 0` and
  `anchored(anchorDigest) == 1`, computes the statement `keccak256(DRGXC/RECORDS/v1 ‖ program ‖ genesis ‖ batchSeq ‖ recordsRoot ‖ anchorDigest)`
  (six words), packs the 22 public words of `V_solana_records_wprg` into their `SolanaKeccakSlab` statements root
  `keccak256(0x0100 ‖ keccak256(blockBytes))`, asks the verifier `verifyReceipt(vk, statementsRoot, proof)`, and on `true` marks the root.
  Batches are admitted in any order, each as often as one likes: a record is for good, so the root of an older bank says nothing false.
  The gate keeps the highest `batchSeq` it admitted.
* `proveLeaf(bytes32 recordsRoot, bytes32 leaf, uint256 index, bytes32[16] siblings)`: anybody. The root is marked and the path of
  Keccak-256 pairs from `leaf` at `index`, below `2^16`, ends at it; the leaf is marked.
* `known(bytes32 leaf)`: `1` for a marked leaf, `0` otherwise. `admitted(bytes32)`, `anchored(bytes32)` and `latest()` read the roots,
  authorized anchors and the highest sequence number.

One storage word a key, the key being the leaf, the root, or the non-zero anchor digest itself: bit 0 says leaf, bit 1 says root,
bit 2 says anchor (strictly for keys `k ≠ 0`), and the word at key 0 holds the highest sequence number in bits `2..65`. No slot is the
hash of a key, and `anchorDigest ≠ 0` keeps bit 2 of non-zero keys disjoint from `latest` at key 0, so what the storage says needs no
assumption about Keccak.

`whirOrderGate_outcome` is of the compiled bytes as Jaune runs them. `grounded_step` carries `Grounded A` over every finishing call: each
marked root is in `A` and each marked leaf is sixteen levels under a marked root, when `A` holds of every root the verifier accepted a proof
for; `grounded_reached` carries it from a new gate over its calls and over whatever else leaves its storage alone. `settled_grounded` joins
it to the escrow: an order that the escrow settled showed a record whose hash is under a root in `A`.

**What `A` is depends on the verifier that is pinned, and only on it.** The gate gives the verifier a key and a statement. A verifier whose
key fixes a circuit, and whose statement is that circuit's public input, makes `A` what the circuit says of the root. The opening verifier
`WhirKeccakVerifier` is not one: its key names a schedule, and the commitment and the claims come with the proof, so it accepts an opening of
any table under any statement (`Erc8551.Verifier.tooth_bare_opening_proves_nothing`; `evm-order-gate` admits a root that way). A gate of
Solana's finality pins the verifier of a circuit that says: this root is of the record accounts of `program` in a bank that the cluster
`genesis` finalized.
-/

namespace Dreggference.Evm.WhirOrderGate

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.Erc8551.Verifier (blockBytes rootOf blockHash rootE Holds blockHash_ev rootE_ev
  swapE limbE limbE_ev swap8_ev toNat_be8)
open Dsig.Compiler.SlabKeccak (le8)
open PanZk.Keccak.Keccak256Slab (bswap64)
open Dreggference.Evm.OrderEscrow (at_)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
set_option autoImplicit false

/-- What a gate is deployed with: the proof verifier and its immutable key, whose records these
are, the `anchorAuthority` that may register the anchors of batches, and the contract that keeps the bank hashes which
Alpenglow certificates finalized. -/
structure Params where
  verifier : Nat
  vk : Nat
  program : Nat
  genesis : Nat
  anchorAuthority : Nat
  certificates : Nat
  small : verifier < 2 ^ 160 ∧ vk < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧
    anchorAuthority < 2 ^ 160 ∧ certificates < 2 ^ 160

/-- `DRGXC/RECORDS/v1`, left-aligned in a word. -/
def recordsTag : Nat := 0x44524758432f5245434f5244532f7631 * 2 ^ 128
theorem recordsTag_lt : recordsTag < 2 ^ 256 := by decide

/-- Levels of a tree of records. -/
def depth : Nat := 16

/-- Index of the final public verdict word in `V_solana_records_wprg` (`1#64` iff all checks pass). -/
def recordsVerdictWord : Nat := 918

/-- Four little-endian `u64` public-word entries for a 256-bit runtime expression `e`. -/
def word4Entries (base : Nat) (e : Exp) : List (Nat × Exp) :=
  [(base, limbE e 3), (base + 1, limbE e 2), (base + 2, limbE e 1), (base + 3, limbE e 0)]

/-- Four little-endian `u64` public-word entries for a fixed 256-bit constant `x`. -/
def word4LitEntries (base x : Nat) : List (Nat × Exp) :=
  [(base, .lit (x / 2 ^ 192 % 2 ^ 64)),
   (base + 1, .lit (x / 2 ^ 128 % 2 ^ 64)),
   (base + 2, .lit (x / 2 ^ 64 % 2 ^ 64)),
   (base + 3, .lit (x % 2 ^ 64))]

/-- Four `(wordIndex, u64)` public-word pairs for a 256-bit value `d`. -/
def word4Pairs (base d : Nat) : List (Nat × BitVec 64) :=
  [(base, bswap64 (BitVec.ofNat 64 (d / 2 ^ 192))),
   (base + 1, bswap64 (BitVec.ofNat 64 (d / 2 ^ 128))),
   (base + 2, bswap64 (BitVec.ofNat 64 (d / 2 ^ 64))),
   (base + 3, bswap64 (BitVec.ofNat 64 d))]

namespace Sel
def admitBatch : Nat := 0x651b18ea
def proveLeaf : Nat := 0x88f98798
def admitted : Nat := 0x43a4e56c
def latest : Nat := 0x52bfe789
def setAnchor : Nat := 0x6aa27acd
/-- `AlpenglowCertVerifier`'s, which `setAnchor` calls. -/
def finalizedBank : Nat := 0xcfdb00e6
def anchored : Nat := 0xdd649146
end Sel

#guard (abiSelector32 "admitBatch(bytes32,uint64,bytes32,bytes)").toNat == Sel.admitBatch
#guard (abiSelector32 "proveLeaf(bytes32,bytes32,uint256,bytes32[16])").toNat == Sel.proveLeaf
#guard (abiSelector32 "admitted(bytes32)").toNat == Sel.admitted
#guard (abiSelector32 "latest()").toNat == Sel.latest
#guard (abiSelector32 "setAnchor(bytes32,uint64,bytes32,bytes32)").toNat == Sel.setAnchor
#guard (abiSelector32 "finalizedBank(uint64)").toNat == Sel.finalizedBank
#guard (abiSelector32 "anchored(bytes32)").toNat == Sel.anchored

/-! ## The contract -/

/-- Set bit 1 of the word at `k`. -/
def markRoot (k : Exp) : Cmd := .ite (band (shr (.sload k) 1) 1) .skip (.sstore k (.sload k + 2))
/-- Set bit 0 of the word at `k`. -/
def markLeaf (k : Exp) : Cmd := .ite (band (.sload k) 1) .skip (.sstore k (.sload k + 1))
/-- Set bit 2 of the word at `k` (only called for non-zero anchor digests `k ≠ 0`). -/
def markAnchor (k : Exp) : Cmd := .ite (band (shr (.sload k) 2) 1) .skip (.sstore k (.sload k + 4))
/-- Raise the sequence number in the word at key 0 to `s`, if `s` is higher. -/
def raise (s : Exp) : Cmd := .ite (lt (shr (.sload 0) 2) s) (.sstore 0 (shl s 2 + field (.sload 0) 0 2)) .skip

/-- One level of the path: `v 5` the running hash, `v 6` the remaining index. -/
def climb (k : Nat) : List Cmd := [
  .set 7 (.cd (.lit (100 + 32 * k))),
  .ite (band (v 6) 1)
    (.set 5 (.hash 64 (.ofList [v 7, v 5])))
    (.set 5 (.hash 64 (.ofList [v 5, v 7]))),
  .set 6 (shr (v 6) 1)]

section
variable (p : Params)

/-- The statement of the batch `seq` with root `root` under dynamic L1 anchor `anchor`. -/
def statementE (seq root anchor : Exp) : Exp :=
  .hash 192 (.ofList [.lit recordsTag, .lit p.program, .lit p.genesis, seq, root, anchor])

/-- The 22 public-word entries of `V_solana_records_wprg` hashed into `statementsRoot`. -/
def recordsEntries (stmt seq root anchor : Exp) : List (Nat × Exp) :=
  word4Entries 0 stmt ++
  word4LitEntries 4 p.program ++
  word4LitEntries 8 p.genesis ++
  [(12, swapE seq 0 8)] ++
  word4Entries 13 root ++
  word4Entries 17 anchor ++
  [(recordsVerdictWord, .lit (2 ^ 56))]

def setAnchorC : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (eq (.env .cdsize) 132) 1,
  .require (eq (.env .caller) (.lit p.anchorAuthority)) 8,
  .set 1 (.cd 36),
  .set 2 (.cd 68),
  .set 3 (.cd 100),
  .require (lt (v 1) (.lit (2 ^ 64))) 2,
  .require (lt 0 (v 3)) 9,
  .call true (.lit p.certificates) Sel.finalizedBank (.ofList [v 1]) none [5] 9,
  .require (eq (v 5) (v 3)) 9,
  Blake3Anchor.anchorC (SolanaRecordsWprg.configBlake3Key p.program p.genesis),
  .require (eq (v 4) (.cd 4)) 7,
  .require (lt 0 (v 4)) 7,
  markAnchor (v 4),
  .stop]

def admitC : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (le 164 (.env .cdsize)) 1,
  .require (eq (.cd 100) 128) 1,
  .set 1 (.cd 4),
  .set 2 (.cd 36),
  .require (lt (v 2) (.lit (2 ^ 64))) 2,
  .set 7 (.cd 68),
  .require (lt 0 (v 7)) 7,
  .require (band (shr (.sload (v 7)) 2) 1) 7,
  .set 3 (statementE p (v 2) (v 1) (v 7)),
  .set 4 (.cd 132),
  .require (lt (v 4) (.lit (2 ^ 32))) 1,
  .require (le (164 + v 4) (.env .cdsize)) 1,
  .set 5 (blockHash (recordsEntries p (v 3) (v 2) (v 1) (v 7))),
  .call true (.lit p.verifier) Erc8551.Sel.verifyReceipt (.ofList [.lit p.vk, rootE (v 5), 96, v 4]) (some (164, v 4)) [6] 3,
  .require (eq (v 6) 1) 3,
  raise (v 2),
  markRoot (v 1),
  .stop]

def proveC : Cmd := (([
  .require (.isz (.env .value)) 6,
  .require (eq (.env .cdsize) (.lit (100 + 32 * depth))) 1,
  .set 1 (.cd 4),
  .set 8 (.cd 36),
  .require (band (shr (.sload (v 1)) 1) 1) 4,
  .set 5 (v 8),
  .set 6 (.cd 68)] : List Cmd) ++ (List.range depth).flatMap climb).foldr .seq (.block [
  .require (.isz (v 6)) 5,
  .require (eq (v 5) (v 1)) 5,
  markLeaf (v 8),
  .stop])

def knownC : Cmd := .block [
  .require (.isz (.env .value)) 6, .require (eq (.env .cdsize) 36) 1, .ret (.ofList [band (.sload (.cd 4)) 1])]
def admittedC : Cmd := .block [
  .require (.isz (.env .value)) 6, .require (eq (.env .cdsize) 36) 1, .ret (.ofList [band (shr (.sload (.cd 4)) 1) 1])]
def anchoredC : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (eq (.env .cdsize) 36) 1,
  .set 1 (.cd 4),
  .ite (lt 0 (v 1)) (.ret (.ofList [band (shr (.sload (v 1)) 2) 1])) (.ret (.ofList [0]))]
def latestC : Cmd := .block [
  .require (.isz (.env .value)) 6, .require (eq (.env .cdsize) 4) 1, .ret (.ofList [shr (.sload 0) 2])]

def routes : List (Nat × Cmd) := [(Sel.admitBatch, admitC p), (Sel.proveLeaf, proveC), (OrderEscrow.Sel.known, knownC),
  (Sel.admitted, admittedC), (Sel.latest, latestC), (Sel.setAnchor, setAnchorC p), (Sel.anchored, anchoredC)]

def gate : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch (routes p))
end

/-! ## What the storage says, and what a call says -/

section
variable (ctx : CallContext)
/-- The selector of a call. -/
def selOf : Nat := Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224
def isLeaf (w : World) (k : Nat) : Prop := slot ctx w k % 2 = 1
def isRoot (w : World) (k : Nat) : Prop := slot ctx w k / 2 % 2 = 1
def isAnchor (w : World) (k : Nat) : Prop := k ≠ 0 ∧ slot ctx w k / 4 % 2 = 1
def latest (w : World) : Nat := slot ctx w 0 / 4
end

/-- The parent of two hashes. -/
def node (a b : Nat) : Nat := keccakNat (abi [a, b])

/-- The hash at the end of a path: from `h` at index `i`, by the siblings from the leaf up. -/
def climbs (h i : Nat) : List Nat → Nat
  | [] => h
  | s :: l => climbs (if i % 2 = 1 then node s h else node h s) (i / 2) l

/-- The siblings that a call of `proveLeaf` shows, from the leaf up. -/
def sibsOf (ctx : CallContext) (n : Nat) : List Nat := (List.range n).map fun k => at_ ctx (100 + 32 * k)

def statement (p : Params) (seq root anchor : Nat) : Nat :=
  keccakNat (abi [recordsTag, p.program, p.genesis, seq, root, anchor])

/-- The 22 public `(wordIndex, u64)` pairs of `V_solana_records_wprg` for `(p, seq, root, anchor)`. -/
def recordsPairs (p : Params) (seq root anchor : Nat) : List (Nat × BitVec 64) :=
  word4Pairs 0 (statement p seq root anchor) ++
  word4Pairs 4 p.program ++
  word4Pairs 8 p.genesis ++
  [(12, BitVec.ofNat 64 seq)] ++
  word4Pairs 13 root ++
  word4Pairs 17 anchor ++
  [(recordsVerdictWord, 1#64)]

/-- The `SolanaKeccakSlab` statements root (`keccak256(0x0100 ‖ keccak256(blockBytes))`) for `(p, seq, root, anchor)`. -/
def statementsRoot (p : Params) (seq root anchor : Nat) : Nat :=
  rootOf (blockBytes (recordsPairs p seq root anchor))

/-- The proof in the call data of `admitBatch`. -/
def proofOf (ctx : CallContext) : Bytes := cdRange ctx 164 (at_ ctx 132)

/-- `verifyReceipt(vk, statementsRoot, proof)` of the pinned verifier, called from the world `w` with these bytes for `proof`, returned `true`. -/
def AcceptedBy (p : Params) (ctx : CallContext) (w : World) (seq root anchor : Nat) (proof : Bytes) : Prop :=
  seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ anchor < 2 ^ 256 ∧ proof.length < 2 ^ 64 ∧
  ∃ w' : World, Ran ctx true w w' p.verifier 0 (callInput Erc8551.Sel.verifyReceipt [p.vk, statementsRoot p seq root anchor, 96, proof.length] proof) [1]

/-- `verifyReceipt(vk, statementsRoot, proof)` of the pinned verifier, called from the world `w`, returned `true` for some bytes. -/
def Accepted (p : Params) (ctx : CallContext) (w : World) (seq root anchor : Nat) : Prop :=
  seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ anchor < 2 ^ 256 ∧
  ∃ (proof : Bytes) (w' : World), proof.length < 2 ^ 64 ∧
    Ran ctx true w w' p.verifier 0 (callInput Erc8551.Sel.verifyReceipt [p.vk, statementsRoot p seq root anchor, 96, proof.length] proof) [1]

theorem AcceptedBy.accepted {p : Params} {ctx : CallContext} {w : World} {seq root anchor : Nat} {proof : Bytes}
    (h : AcceptedBy p ctx w seq root anchor proof) :
    Accepted p ctx w seq root anchor :=
  ⟨h.1, h.2.1, h.2.2.1, proof, h.2.2.2.2.choose, h.2.2.2.1, h.2.2.2.2.choose_spec⟩

/-- `finalizedBank(slot)` of the pinned certificate verifier, called from the world `w`, answered `bank`, which is not zero. -/
def Certified (p : Params) (ctx : CallContext) (w : World) (slot bank : Nat) : Prop :=
  bank ≠ 0 ∧ ∃ w' : World, Ran ctx true w w' p.certificates 0 (callInput Sel.finalizedBank [slot] []) [bank]

variable {ctx : CallContext} {p : Params}

/-- What a finished call of the gate did. -/
inductive Outcome (p : Params) (ctx : CallContext) (w : World) : List Nat → World → Prop where
  /-- The root at call data 4 is marked: the anchor digest at call data 68 was already authorized,
  and the verifier accepted a proof of `(seq, root, anchor)` under the immutable `p.vk`. No leaf,
  no anchor, and no other root changed. -/
  | admitted (w' : World) (sel : selOf ctx = Sel.admitBatch) (small : at_ ctx 36 < 2 ^ 64)
      (anchored : isAnchor ctx w (at_ ctx 68))
      (proof : Accepted p ctx w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68))
      (now_ : latest ctx w' = max (latest ctx w) (at_ ctx 36)) (root : isRoot ctx w' (at_ ctx 4))
      (leaves : ∀ k, k < 2 ^ 256 → (isLeaf ctx w' k ↔ isLeaf ctx w k))
      (roots : ∀ k, k < 2 ^ 256 → k ≠ at_ ctx 4 → (isRoot ctx w' k ↔ isRoot ctx w k))
      (anchors : ∀ k, k < 2 ^ 256 → (isAnchor ctx w' k ↔ isAnchor ctx w k))
      (sent : AcceptedBy p ctx w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (proofOf ctx)) : Outcome p ctx w [] w'
  /-- The leaf at call data 36 is marked: the root at 4 was, and the path of the `depth` siblings in the call data from the leaf at the index at 68
  ends at it. No root, no anchor, no other leaf, and not the sequence number changed. -/
  | opened (w' : World) (sibs : List Nat) (sel : selOf ctx = Sel.proveLeaf) (was : isRoot ctx w (at_ ctx 4))
      (deep : sibs.length = depth) (shown : sibs = sibsOf ctx depth) (path : climbs (at_ ctx 36) (at_ ctx 68) sibs = at_ ctx 4) (canon : at_ ctx 68 < 2 ^ depth)
      (now_ : isLeaf ctx w' (at_ ctx 36))
      (leaves : ∀ k, k < 2 ^ 256 → k ≠ at_ ctx 36 → (isLeaf ctx w' k ↔ isLeaf ctx w k))
      (roots : ∀ k, k < 2 ^ 256 → (isRoot ctx w' k ↔ isRoot ctx w k))
      (anchors : ∀ k, k < 2 ^ 256 → (isAnchor ctx w' k ↔ isAnchor ctx w k))
      (seq : latest ctx w' = latest ctx w) : Outcome p ctx w [] w'
  /-- `setAnchor`: `p.anchorAuthority` registered the non-zero anchor digest at call data 4. It is the digest of the slot, the root and the bank hash
  behind it, and the certificate verifier has that bank hash for that slot. Of the root it says nothing. No leaf, no root, no other anchor, and not the sequence number changed. -/
  | anchorSet (w' : World) (sel : selOf ctx = Sel.setAnchor)
      (auth : ctx.caller.toU256.toNat = p.anchorAuthority)
      (nonzero : at_ ctx 4 ≠ 0)
      (now_ : isAnchor ctx w' (at_ ctx 4))
      (anchors : ∀ k, k < 2 ^ 256 → k ≠ at_ ctx 4 → (isAnchor ctx w' k ↔ isAnchor ctx w k))
      (leaves : ∀ k, k < 2 ^ 256 → (isLeaf ctx w' k ↔ isLeaf ctx w k))
      (roots : ∀ k, k < 2 ^ 256 → (isRoot ctx w' k ↔ isRoot ctx w k))
      (seq : latest ctx w' = latest ctx w)
      (small : at_ ctx 36 < 2 ^ 64)
      (digest : at_ ctx 4 = SolanaRecordsWprg.batchAnchorDigest p.program p.genesis (at_ ctx 36) (at_ ctx 68) (at_ ctx 100))
      (certified : Certified p ctx w (at_ ctx 36) (at_ ctx 100)) : Outcome p ctx w [] w'
  /-- `known`: whether the leaf is marked. -/
  | said (sel : selOf ctx = OrderEscrow.Sel.known) : Outcome p ctx w [slot ctx w (at_ ctx 4) % 2] w
  /-- `admitted`: whether the root is marked. -/
  | saidRoot (sel : selOf ctx = Sel.admitted) : Outcome p ctx w [slot ctx w (at_ ctx 4) / 2 % 2] w
  /-- `anchored`: whether the anchor digest is marked (and non-zero). -/
  | saidAnchor (sel : selOf ctx = Sel.anchored) :
      Outcome p ctx w [if at_ ctx 4 = 0 then 0 else slot ctx w (at_ ctx 4) / 4 % 2] w
  /-- `latest`. -/
  | saidSeq (sel : selOf ctx = Sel.latest) : Outcome p ctx w [latest ctx w] w

theorem at_lt (n : Nat) : at_ ctx n < 2 ^ 256 := by
  have := Bytes.toNat_lt (cdRange ctx n 32); simpa [at_, cdRange_length] using this

/-! ## Words -/

variable {Z : List Nat → World → Prop}

theorem ev_anchorBit (k : Exp) (σ : St) : (band (shr (.sload k) 2) 1).ev ctx σ = slot ctx σ.w (k.ev ctx σ) / 4 % 2 := by
  show slot ctx σ.w (k.ev ctx σ) >>> 2 &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem ev_rootBit (k : Exp) (σ : St) : (band (shr (.sload k) 1) 1).ev ctx σ = slot ctx σ.w (k.ev ctx σ) / 2 % 2 := by
  show slot ctx σ.w (k.ev ctx σ) >>> 1 &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem ev_leafBit (k : Exp) (σ : St) : (band (.sload k) 1).ev ctx σ = slot ctx σ.w (k.ev ctx σ) % 2 := by
  show slot ctx σ.w (k.ev ctx σ) &&& 1 = _
  rw [Nat.and_one_is_mod]

theorem ev_lowBit (σ : St) : (band (v 6) 1).ev ctx σ = σ.v 6 % 2 := by
  show σ.v 6 &&& 1 = _
  rw [Nat.and_one_is_mod]

theorem ev_pair (a b : Exp) (σ : St) : (Exp.hash 64 (.ofList [a, b])).ev ctx σ = node (a.ev ctx σ) (b.ev ctx σ) := by
  rw [ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]; rfl

theorem statementE_ev (seq root anchor : Exp) (σ : St) :
    (statementE p seq root anchor).ev ctx σ = statement p (seq.ev ctx σ) (root.ev ctx σ) (anchor.ev ctx σ) := by
  obtain ⟨-, -, s3, s4, -⟩ := p.small
  rw [statementE, ev_hash]
  simp only [Args.ofList, Args.ev, ev_lit, Nat.mod_eq_of_lt s3, Nat.mod_eq_of_lt s4, Nat.mod_eq_of_lt recordsTag_lt]
  rw [abi_take (by simp)]; rfl

theorem word4_holds {base : Nat} (hb : base + 3 < 2 ^ 16) {e : Exp} {d : Nat} {σ : St} (h : e.ev ctx σ = d) :
    Holds ctx σ (word4Entries base e) (word4Pairs base d) := by
  have l := fun k (hk : k < 4) => limbE_ev (ctx := ctx) (σ := σ) (k := k) h hk
  refine ⟨⟨rfl, by omega, l 3 (by decide)⟩, ⟨rfl, by omega, l 2 (by decide)⟩,
    ⟨rfl, by omega, l 1 (by decide)⟩, ⟨rfl, by omega, ?_⟩, trivial⟩
  rw [l 0 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.div_one]

theorem word4Lit_holds {base x : Nat} (hb : base + 3 < 2 ^ 16) {σ : St} :
    Holds ctx σ (word4LitEntries base x) (word4Pairs base x) := by
  refine ⟨⟨rfl, by omega, ?_⟩, ⟨rfl, by omega, ?_⟩, ⟨rfl, by omega, ?_⟩, ⟨rfl, by omega, ?_⟩, trivial⟩
  all_goals
    rw [ev_lit, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), toNat_be8]

theorem recordsEntries_holds {σ : St} {seq root anchor : Nat}
    (h1 : σ.v 1 = root) (h2 : σ.v 2 = seq) (h3 : σ.v 3 = statement p seq root anchor)
    (h7 : σ.v 7 = anchor) (hseq : seq < 2 ^ 64) :
    Holds ctx σ (recordsEntries p (v 3) (v 2) (v 1) (v 7)) (recordsPairs p seq root anchor) := by
  have hs : Holds ctx σ [(12, swapE (v 2) 0 8)] [(12, BitVec.ofNat 64 seq)] :=
    ⟨⟨rfl, by decide, swap8_ev (e := v 2) h2 hseq⟩, trivial⟩
  have hv : Holds ctx σ [(recordsVerdictWord, .lit (2 ^ 56))] [(recordsVerdictWord, 1#64)] :=
    ⟨⟨rfl, by decide, by rw [ev_lit]; decide⟩, trivial⟩
  exact ((((((word4_holds (e := v 3) (by decide) h3).append (word4Lit_holds (by decide))).append
    (word4Lit_holds (by decide))).append hs).append
    (word4_holds (e := v 1) (by decide) h1)).append
    (word4_holds (e := v 7) (by decide) h7)).append hv

theorem verifyArgs_ev {τ : St} {seq root anchor : Nat}
    (h5 : τ.v 5 = keccakNat (blockBytes (recordsPairs p seq root anchor))) :
    (Args.ofList [.lit p.vk, rootE (v 5), 96, v 4]).ev ctx τ =
      [p.vk, statementsRoot p seq root anchor, 96, τ.v 4] := by
  simp only [Args.ofList, Args.ev]
  rw [rootE_ev (e := v 5) (b := blockBytes (recordsPairs p seq root anchor)) h5, ev_lit p.vk τ, Nat.mod_eq_of_lt p.small.2.1]
  all_goals rfl

theorem sel_ev (σ : St) : (shr (.cd 0) 224).ev ctx σ = selOf ctx := ev_shr (.cd 0) σ (by decide)

/-! ## Marks -/

theorem markRoot_wp {σ : St} {Q : St → Prop} {d : Cmd} {k : Exp} {K : Nat} (hK : k.ev ctx σ = K) (hlt : K < 2 ^ 256)
    (h : ∀ w', slot ctx w' K / 2 % 2 = 1 → slot ctx w' K % 2 = slot ctx σ.w K % 2 → slot ctx w' K / 4 = slot ctx σ.w K / 4 →
      (∀ j, j < 2 ^ 256 → j ≠ K → slot ctx w' j = slot ctx σ.w j) → wp ctx Z True d Q { σ with w := w' }) :
    wp ctx Z True (.seq (markRoot k) d) Q σ := by
  have lt := slot_lt ctx σ.w K
  refine ⟨fun hc => ?_, fun hc _ => ?_⟩
  · rw [ev_rootBit, hK] at hc
    exact h σ.w (by omega) rfl rfl fun _ _ _ => rfl
  · rw [ev_rootBit, hK] at hc
    have e : (Exp.sload k + 2).ev ctx σ = slot ctx σ.w K + 2 := by
      show (slot ctx σ.w (k.ev ctx σ) + 2) % 2 ^ 256 = _
      rw [hK]; exact Nat.mod_eq_of_lt (by omega)
    show wp ctx Z True d Q { σ with w := write ctx σ.w (k.ev ctx σ) ((Exp.sload k + 2).ev ctx σ) }
    rw [hK, e]
    have s : slot ctx (write ctx σ.w K (slot ctx σ.w K + 2)) K = slot ctx σ.w K + 2 := slot_write_self (by omega)
    refine h _ ?_ ?_ ?_ fun j hj ne => slot_write_ne hlt hj (Ne.symm ne)
    all_goals (rw [s]; omega)

theorem markLeaf_wp {σ : St} {Q : St → Prop} {d : Cmd} {k : Exp} {K : Nat} (hK : k.ev ctx σ = K) (hlt : K < 2 ^ 256)
    (h : ∀ w', slot ctx w' K % 2 = 1 → slot ctx w' K / 2 = slot ctx σ.w K / 2 →
      (∀ j, j < 2 ^ 256 → j ≠ K → slot ctx w' j = slot ctx σ.w j) → wp ctx Z True d Q { σ with w := w' }) :
    wp ctx Z True (.seq (markLeaf k) d) Q σ := by
  have lt := slot_lt ctx σ.w K
  refine ⟨fun hc => ?_, fun hc _ => ?_⟩
  · rw [ev_leafBit, hK] at hc
    exact h σ.w (by omega) rfl fun _ _ _ => rfl
  · rw [ev_leafBit, hK] at hc
    have e : (Exp.sload k + 1).ev ctx σ = slot ctx σ.w K + 1 := by
      show (slot ctx σ.w (k.ev ctx σ) + 1) % 2 ^ 256 = _
      rw [hK]; exact Nat.mod_eq_of_lt (by omega)
    show wp ctx Z True d Q { σ with w := write ctx σ.w (k.ev ctx σ) ((Exp.sload k + 1).ev ctx σ) }
    rw [hK, e]
    have s : slot ctx (write ctx σ.w K (slot ctx σ.w K + 1)) K = slot ctx σ.w K + 1 := slot_write_self (by omega)
    refine h _ ?_ ?_ fun j hj ne => slot_write_ne hlt hj (Ne.symm ne)
    all_goals (rw [s]; omega)

theorem markAnchor_wp {σ : St} {Q : St → Prop} {d : Cmd} {k : Exp} {K : Nat} (hK : k.ev ctx σ = K) (hlt : K < 2 ^ 256)
    (h : ∀ w', slot ctx w' K / 4 % 2 = 1 → slot ctx w' K % 4 = slot ctx σ.w K % 4 →
      (∀ j, j < 2 ^ 256 → j ≠ K → slot ctx w' j = slot ctx σ.w j) → wp ctx Z True d Q { σ with w := w' }) :
    wp ctx Z True (.seq (markAnchor k) d) Q σ := by
  have lt := slot_lt ctx σ.w K
  refine ⟨fun hc => ?_, fun hc _ => ?_⟩
  · rw [ev_anchorBit, hK] at hc
    exact h σ.w (by omega) rfl fun _ _ _ => rfl
  · rw [ev_anchorBit, hK] at hc
    have e : (Exp.sload k + 4).ev ctx σ = slot ctx σ.w K + 4 := by
      show (slot ctx σ.w (k.ev ctx σ) + 4) % 2 ^ 256 = _
      rw [hK]; exact Nat.mod_eq_of_lt (by omega)
    show wp ctx Z True d Q { σ with w := write ctx σ.w (k.ev ctx σ) ((Exp.sload k + 4).ev ctx σ) }
    rw [hK, e]
    have s : slot ctx (write ctx σ.w K (slot ctx σ.w K + 4)) K = slot ctx σ.w K + 4 := slot_write_self (by omega)
    refine h _ ?_ ?_ fun j hj ne => slot_write_ne hlt hj (Ne.symm ne)
    all_goals (rw [s]; omega)

theorem raise_wp {σ : St} {Q : St → Prop} {d : Cmd} {s : Exp} {S : Nat} (hS : s.ev ctx σ = S) (small : S < 2 ^ 64)
    (h : ∀ w', slot ctx w' 0 / 4 = max (slot ctx σ.w 0 / 4) S → slot ctx w' 0 % 4 = slot ctx σ.w 0 % 4 →
      (∀ j, j < 2 ^ 256 → j ≠ 0 → slot ctx w' j = slot ctx σ.w j) → wp ctx Z True d Q { σ with w := w' }) :
    wp ctx Z True (.seq (raise s) d) Q σ := by
  have b0 := slot_lt ctx σ.w 0
  have c : (lt (shr (.sload 0) 2) s).ev ctx σ = if slot ctx σ.w 0 / 4 < S then 1 else 0 := by
    rw [ev_lt, ev_shr _ _ (by decide), hS]
    all_goals rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [c] at hc
    have hc : slot ctx σ.w 0 / 4 < S := bit_ne.mp hc
    intro _
    have e0 : (shl s 2 + field (.sload 0) 0 2).ev ctx σ = (S * 2 ^ 2 % 2 ^ 256 + slot ctx σ.w 0 / 2 ^ 0 % 2 ^ 2) % 2 ^ 256 := by
      rw [ev_add, ev_shl _ _ (by decide), ev_field _ _ (by decide) (by decide), hS]
      all_goals rfl
    have e : (shl s 2 + field (.sload 0) 0 2).ev ctx σ = S * 4 + slot ctx σ.w 0 % 4 := by rw [e0]; omega
    show wp ctx Z True d Q { σ with w := write ctx σ.w 0 ((shl s 2 + field (.sload 0) 0 2).ev ctx σ) }
    rw [e]
    have s1 : slot ctx (write ctx σ.w 0 (S * 4 + slot ctx σ.w 0 % 4)) 0 = S * 4 + slot ctx σ.w 0 % 4 := slot_write_self (by omega)
    refine h _ ?_ ?_ fun j hj ne => slot_write_ne (by decide) hj (Ne.symm ne)
    all_goals (rw [s1]; omega)
  · rw [c] at hc
    have hc : ¬ slot ctx σ.w 0 / 4 < S := bit_eq.mp hc
    exact h σ.w (by omega) rfl fun _ _ _ => rfl

/-! ## The path -/

/-- A branch that sets one word either way. -/
theorem wp_ite_set {Rv : Prop} {c a b : Exp} {i : Fin 48} {d : Cmd} {Q : St → Prop} {σ : St}
    (h : ∀ x, x = (if c.ev ctx σ ≠ 0 then a.ev ctx σ else b.ev ctx σ) → wp ctx Z Rv d Q (σ.set i x)) :
    wp ctx Z Rv (.seq (.ite c (.set i a) (.set i b)) d) Q σ := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have t := h _ rfl
    rw [ite_eq_left hc] at t; exact t
  · have t := h _ rfl
    rw [ite_eq_right (fun n => n hc)] at t; exact t

theorem half_pow (x n : Nat) : x / 2 / 2 ^ n = x / 2 ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem climb_wp {Q : St → Prop} {c : Cmd} : ∀ (ks : List Nat) (τ : St),
    (∀ (τ' : St) (sibs : List Nat), τ'.w = τ.w → τ'.v 1 = τ.v 1 → τ'.v 8 = τ.v 8 → sibs = ks.map (fun k => at_ ctx ((100 + 32 * k) % 2 ^ 256)) →
      τ'.v 5 = climbs (τ.v 5) (τ.v 6) sibs → τ'.v 6 = τ.v 6 / 2 ^ ks.length → wp ctx Z True c Q τ') →
    wp ctx Z True ((ks.flatMap climb).foldr .seq c) Q τ
  | [], τ, h => h τ [] rfl rfl rfl rfl rfl (by simp)
  | k :: ks, τ, h => by
    simp only [List.flatMap_cons, climb, List.cons_append, List.nil_append, List.foldr]
    refine wp_set fun s hs => ?_
    have hs : s = at_ ctx ((100 + 32 * k) % 2 ^ 256) := hs
    refine wp_ite_set fun n hn => ?_
    refine wp_set fun j hj => ?_
    have n5 : τ.v 5 = (τ.set 7 s).v 5 := by simp [St.set]
    have n6 : τ.v 6 = (τ.set 7 s).v 6 := by simp [St.set]
    have n7 : s = (τ.set 7 s).v 7 := by simp [St.set]
    have hn : n = if τ.v 6 % 2 = 1 then node s (τ.v 5) else node (τ.v 5) s := by
      rw [hn, ev_lowBit, ev_pair, ev_pair, n5, n6]
      show (if _ ≠ 0 then node ((τ.set 7 s).v 7) _ else node _ ((τ.set 7 s).v 7)) = _
      rw [← n7]
      by_cases q : (τ.set 7 s).v 6 % 2 = 1
      · rw [ite_eq_left q, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right q, ite_eq_right (by omega)]; rfl
    have hj : j = τ.v 6 / 2 := by
      rw [hj, ev_shr _ _ (by decide), Nat.pow_one]
      show (((τ.set 7 s).set 5 n).v 6) / 2 = _
      simp [St.set]
    have e5 : (((τ.set 7 s).set 5 n).set 6 j).v 5 = n := by simp [St.set]
    have e6 : (((τ.set 7 s).set 5 n).set 6 j).v 6 = j := by simp [St.set]
    refine climb_wp ks _ fun τ' sibs hw h1 h8 hl h5 h6 => h τ' (s :: sibs) hw h1 h8 (by rw [List.map_cons, hl, hs]) ?_ ?_
    · rw [h5, e5, e6, hn, hj]
      rfl
    · rw [h6, e6, hj, List.length_cons, half_pow]

/-! ## The entry points -/

theorem setAnchor_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.setAnchor) (pure : StaticPure ctx σ.w) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True (setAnchorC p) Q σ := by
  simp only [setAnchorC, Cmd.block]
  need h0; need h1
  refine wp_req (fun _ => trivial) fun hAuth => ?_
  have hAuth' : ctx.caller.toU256.toNat = p.anchorAuthority := by
    have hlt : p.anchorAuthority < 2 ^ 256 := Nat.lt_trans p.small.2.2.2.2.1 (by decide)
    rw [ev_eq] at hAuth
    have he : ctx.caller.toU256.toNat = p.anchorAuthority % 2 ^ 256 := bit_ne.mp hAuth
    rwa [Nat.mod_eq_of_lt hlt] at he
  refine wp_set fun s hs => ?_
  obtain rfl : s = at_ ctx 36 := hs
  refine wp_set fun root hroot => ?_
  obtain rfl : root = at_ ctx 68 := hroot
  refine wp_set fun bank hbank => ?_
  obtain rfl : bank = at_ ctx 100 := hbank
  need h2
  have h2 : at_ ctx 36 < 2 ^ 64 := h2
  refine wp_req (fun _ => trivial) fun hb => ?_
  have hb : at_ ctx 100 ≠ 0 := by
    rw [ev_lt] at hb
    have he : 0 < at_ ctx 100 := bit_ne.mp hb
    omega
  refine ⟨trivial, fun w0 outs hl ran => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, outs = [b] := List.length_eq_one_iff.mp hl
  have st := pure _ _ _ _ _ ran
  have e1 : ∀ τ : St, (Exp.lit p.certificates).ev ctx τ = p.certificates := fun _ => Nat.mod_eq_of_lt (Nat.lt_trans p.small.2.2.2.2.2 (by decide))
  rw [e1] at ran
  simp only [St.sets]
  refine wp_req (fun _ => trivial) fun hc => ?_
  obtain rfl : b = at_ ctx 100 := bit_ne.mp hc
  have cert : Certified p ctx σ.w (at_ ctx 36) (at_ ctx 100) := ⟨hb, w0, ran⟩
  refine Blake3Anchor.anchor_wp (seq := at_ ctx 36) (root := at_ ctx 68) (bank := at_ ctx 100) (by simp [St.set]) (by simp [St.set]) (by simp [St.set])
    h2 fun τ tw _ _ _ _ t4 => ?_
  replace tw : τ.w = w0 := tw
  refine wp_req (fun _ => trivial) fun hd => ?_
  have hd : τ.v 4 = at_ ctx 4 := bit_ne.mp hd
  refine wp_req (fun _ => trivial) fun hnz => ?_
  have hnz' : at_ ctx 4 ≠ 0 := by
    rw [ev_lt] at hnz
    have he : 0 < τ.v 4 := bit_ne.mp hnz
    omega
  refine markAnchor_wp (K := at_ ctx 4) hd (at_lt 4) fun w' b1 b2 b3 => ?_
  rw [tw] at b2 b3
  replace b2 : slot ctx w' (at_ ctx 4) % 4 = slot ctx σ.w (at_ ctx 4) % 4 := b2.trans (by rw [st (at_ ctx 4)])
  replace b3 : ∀ j, j < 2 ^ 256 → j ≠ at_ ctx 4 → slot ctx w' j = slot ctx σ.w j := fun j hj ne => (b3 j hj ne).trans (st j)
  refine Outcome.anchorSet w' hsel hAuth' hnz' ⟨hnz', b1⟩
    (fun j hj ne => by unfold isAnchor; rw [b3 j hj ne])
    (fun j hj => by
      unfold isLeaf
      by_cases e : j = at_ ctx 4
      · rw [e]; omega
      · rw [b3 j hj e])
    (fun j hj => by
      unfold isRoot
      by_cases e : j = at_ ctx 4
      · rw [e]; omega
      · rw [b3 j hj e])
    (by unfold latest; rw [b3 0 (by decide) (Ne.symm hnz')]) h2 (hd.symm.trans t4) cert

theorem admit_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.admitBatch) (pure : StaticPure ctx σ.w) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True (admitC p) Q σ := by
  simp only [admitC, Cmd.block]
  need h0; need h1; need h2
  refine wp_set fun root hroot => ?_
  obtain rfl : root = at_ ctx 4 := hroot
  refine wp_set fun seq hseq => ?_
  obtain rfl : seq = at_ ctx 36 := hseq
  need h3
  have h3 : at_ ctx 36 < 2 ^ 64 := h3
  refine wp_set fun anc hanc => ?_
  obtain rfl : anc = at_ ctx 68 := hanc
  refine wp_req (fun _ => trivial) fun hAncNz => ?_
  have hAncNz' : at_ ctx 68 ≠ 0 := by
    rw [ev_lt] at hAncNz
    have he : 0 < at_ ctx 68 := bit_ne.mp hAncNz
    omega
  refine wp_req (fun _ => trivial) fun hAncBit => ?_
  have hAncBit' : slot ctx σ.w (at_ ctx 68) / 4 % 2 = 1 := by
    rw [ev_anchorBit] at hAncBit
    replace hAncBit : slot ctx σ.w (at_ ctx 68) / 4 % 2 ≠ 0 := hAncBit
    omega
  have hIsAnc : isAnchor ctx σ.w (at_ ctx 68) := ⟨hAncNz', hAncBit'⟩
  refine wp_set fun stmt hstmt => ?_
  have hstmt' : stmt = statement p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) := by
    rw [hstmt, statementE_ev]; simp [ev_v, St.set]
  subst hstmt'
  refine wp_set fun len hlen => ?_
  obtain rfl : len = at_ ctx 132 := hlen
  need h5; need h6
  refine wp_set fun bh hbh => ?_
  have hbh' : bh = keccakNat (blockBytes (recordsPairs p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68))) := by
    rw [hbh]
    exact blockHash_ev (recordsEntries_holds (p := p) (by simp [St.set]) (by simp [St.set]) (by simp [St.set]) (by simp [St.set]) h3)
      (by simp only [recordsPairs, word4Pairs, List.length_append, List.length_cons, List.length_nil]; decide)
  subst hbh'
  refine ⟨trivial, fun w0 outs hl ran => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, outs = [a] := List.length_eq_one_iff.mp hl
  obtain ⟨short, ran⟩ := ran
  have st := pure _ _ _ _ _ ran
  have e1 : ∀ τ : St, (Exp.lit p.verifier).ev ctx τ = p.verifier := fun _ => Nat.mod_eq_of_lt (Nat.lt_trans p.small.1 (by decide))
  rw [e1, verifyArgs_ev (seq := at_ ctx 36) (root := at_ ctx 4) (anchor := at_ ctx 68) (by simp [St.set])] at ran
  simp only [St.sets]
  need h7
  obtain rfl : a = 1 := h7
  have acc : AcceptedBy p ctx σ.w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (proofOf ctx) :=
    ⟨h3, at_lt 4, at_lt 68, by rw [proofOf, cdRange_length]; exact short, w0, by rw [proofOf, cdRange_length]; exact ran⟩
  refine raise_wp (S := at_ ctx 36) rfl h3 fun w1 c1 c2 c3 => ?_
  have c1 : slot ctx w1 0 / 4 = max (slot ctx σ.w 0 / 4) (at_ ctx 36) := by rw [← st 0]; exact c1
  have c2 : slot ctx w1 0 % 4 = slot ctx σ.w 0 % 4 := by rw [← st 0]; exact c2
  have c3 : ∀ j, j < 2 ^ 256 → j ≠ 0 → slot ctx w1 j = slot ctx σ.w j := fun j hj ne => (c3 j hj ne).trans (st j)
  have low : ∀ j, j < 2 ^ 256 → slot ctx w1 j % 4 = slot ctx σ.w j % 4 := fun j hj => by
    by_cases e : j = 0
    · rw [e]; exact c2
    · rw [c3 j hj e]
  refine markRoot_wp (K := at_ ctx 4) rfl (at_lt 4) fun w2 b1 b2 b3 b4 => ?_
  have b2 : slot ctx w2 (at_ ctx 4) % 2 = slot ctx w1 (at_ ctx 4) % 2 := b2
  have b3 : slot ctx w2 (at_ ctx 4) / 4 = slot ctx w1 (at_ ctx 4) / 4 := b3
  have b4 : ∀ j, j < 2 ^ 256 → j ≠ at_ ctx 4 → slot ctx w2 j = slot ctx w1 j := b4
  have bit : ∀ j, j < 2 ^ 256 → slot ctx w2 j % 2 = slot ctx σ.w j % 2 := fun j hj => by
    have l := low j hj
    by_cases e : j = at_ ctx 4
    · rw [e] at l ⊢; omega
    · rw [b4 j hj e]; omega
  refine Outcome.admitted w2 hsel h3 hIsAnc acc.accepted ?_ b1 (fun j hj => by unfold isLeaf; rw [bit j hj])
    (fun j hj ne => by have l := low j hj; unfold isRoot; rw [b4 j hj ne]; omega)
    (fun j hj => by
      unfold isAnchor
      by_cases hj0 : j = 0
      · simp [hj0]
      · have h1 := c3 j hj hj0
        by_cases e : j = at_ ctx 4
        · rw [e] at h1 ⊢; rw [b3, h1]
        · rw [b4 j hj e, h1]) acc
  unfold latest
  by_cases e : at_ ctx 4 = 0
  · rw [e] at b3; rw [b3, c1]
  · rw [b4 0 (by decide) (Ne.symm e), c1]

theorem prove_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.proveLeaf) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True proveC Q σ := by
  unfold proveC
  rw [List.foldr_append]
  simp only [List.foldr, Cmd.block]
  need h0; need h1
  refine wp_set fun root hroot => ?_
  obtain rfl : root = at_ ctx 4 := hroot
  refine wp_set fun leaf hleaf => ?_
  obtain rfl : leaf = at_ ctx 36 := hleaf
  refine wp_req (fun _ => trivial) fun h2 => ?_
  rw [ev_rootBit] at h2
  have was : slot ctx σ.w (at_ ctx 4) / 2 % 2 ≠ 0 := by
    have e : (v 1).ev ctx ((σ.set 1 (at_ ctx 4)).set 8 (at_ ctx 36)) = at_ ctx 4 := by simp [ev_v, St.set]
    rw [e] at h2; exact h2
  refine wp_set fun h hh => ?_
  have hh' : h = at_ ctx 36 := by rw [hh]; simp [ev_v, St.set]
  subst hh'
  refine wp_set fun i hi => ?_
  obtain rfl : i = at_ ctx 68 := hi
  refine climb_wp (List.range depth) _ fun τ' sibs hw h1' h8 hl h5 h6 => ?_
  have hw : τ'.w = σ.w := hw
  have h1' : τ'.v 1 = at_ ctx 4 := by rw [h1']; simp [St.set]
  have h8 : τ'.v 8 = at_ ctx 36 := by rw [h8]; simp [St.set]
  have h5 : τ'.v 5 = climbs (at_ ctx 36) (at_ ctx 68) sibs := by rw [h5]; simp [St.set]
  have h6 : τ'.v 6 = at_ ctx 68 / 2 ^ depth := by rw [h6, List.length_range]; simp [St.set]
  have shown : sibs = sibsOf ctx depth := hl.trans (List.map_congr_left fun k hk => by
    have : k < 16 := List.mem_range.mp hk
    rw [Nat.mod_eq_of_lt (by omega)])
  have hl : sibs.length = depth := by rw [shown, sibsOf, List.length_map, List.length_range]
  need r5
  need r6
  have r6 : τ'.v 5 = τ'.v 1 := r6
  have canon : at_ ctx 68 < 2 ^ depth := by
    have z : at_ ctx 68 / 2 ^ 16 = 0 := h6.symm.trans r5
    show at_ ctx 68 < 2 ^ 16
    omega
  refine markLeaf_wp (K := at_ ctx 36) h8 (at_lt 36) fun w' b1 b2 b3 => ?_
  rw [hw] at b2 b3
  refine Outcome.opened w' sibs hsel (by unfold isRoot; omega) hl shown (h5.symm.trans (r6.trans h1')) canon b1
    (fun j hj ne => by unfold isLeaf; rw [b3 j hj ne]) (fun j hj => ?_) (fun j hj => ?_) ?_
  · unfold isRoot
    by_cases e : j = at_ ctx 36
    · rw [e, b2]
    · rw [b3 j hj e]
  · unfold isAnchor
    by_cases e : j = at_ ctx 36
    · rw [e]; have : slot ctx w' (at_ ctx 36) / 4 = slot ctx σ.w (at_ ctx 36) / 4 := by omega
      rw [this]
    · rw [b3 j hj e]
  · unfold latest
    by_cases e : (0 : Nat) = at_ ctx 36
    · rw [← e] at b2; omega
    · rw [b3 0 (by decide) e]

theorem known_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = OrderEscrow.Sel.known) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True knownC Q σ := by
  simp only [knownC, Cmd.block]
  need h0; need h1
  show Outcome p ctx σ.w [(band (.sload (.cd 4)) 1).ev ctx σ] σ.w
  rw [ev_leafBit]; exact .said hsel

theorem admitted_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.admitted) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True admittedC Q σ := by
  simp only [admittedC, Cmd.block]
  need h0; need h1
  show Outcome p ctx σ.w [(band (shr (.sload (.cd 4)) 1) 1).ev ctx σ] σ.w
  rw [ev_rootBit]; exact .saidRoot hsel

theorem anchored_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.anchored) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True anchoredC Q σ := by
  simp only [anchoredC, Cmd.block]
  need h0; need h1
  refine wp_set fun anc hanc => ?_
  obtain rfl : anc = at_ ctx 4 := hanc
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hnz : at_ ctx 4 ≠ 0 := by
      rw [ev_lt] at hc
      have he : 0 < at_ ctx 4 := bit_ne.mp hc
      omega
    show Outcome p ctx σ.w [(band (shr (.sload (v 1)) 2) 1).ev ctx (σ.set 1 (at_ ctx 4))] σ.w
    rw [ev_anchorBit]; simp only [ev_v, St.set]
    simpa [hnz] using Outcome.saidAnchor (p := p) (ctx := ctx) (w := σ.w) hsel
  · have hz : at_ ctx 4 = 0 := by
      rw [ev_lt] at hc
      have he : ¬ 0 < at_ ctx 4 := bit_eq.mp hc
      omega
    show Outcome p ctx σ.w [(Exp.lit 0).ev ctx (σ.set 1 (at_ ctx 4))] σ.w
    simpa [ev_lit, hz] using Outcome.saidAnchor (p := p) (ctx := ctx) (w := σ.w) hsel

theorem latest_wp {σ : St} {Q : St → Prop} (hsel : selOf ctx = Sel.latest) :
    wp ctx (fun l w' => Outcome p ctx σ.w l w') True latestC Q σ := by
  simp only [latestC, Cmd.block]
  need h0; need h1
  show Outcome p ctx σ.w [(shr (.sload 0) 2).ev ctx σ] σ.w
  rw [ev_shr _ _ (by decide)]; exact .saidSeq hsel

/-! ## The bytes -/

/-- The route of a call, with its selector. -/
theorem wp_dispatch_sel {Rv : Prop} {Q : St → Prop} {σ : St} (hr : Rv) : ∀ (routes : List (Nat × Cmd)),
    (∀ r ∈ routes, σ.v 0 = r.1 % 2 ^ 256 → wp ctx Z Rv r.2 Q σ) → wp ctx Z Rv (dispatch routes) Q σ
  | [], _ => hr
  | (s, c) :: r, h => ⟨fun h0 => h (s, c) List.mem_cons_self (bit_ne.mp h0),
      fun _ => wp_dispatch_sel hr r fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

set_option maxRecDepth 16000 in
theorem gate_ok (p : Params) : (gate p).ok = true := rfl

/-- **Every finishing call of the gate's bytes** marked a root that the pinned verifier accepted a proof for
under an authorized anchor, or marked a leaf under a marked root, or registered a non-zero anchor from
`p.anchorAuthority`, or changed nothing and answered from storage. -/
theorem whirOrderGate_outcome {s t : Frame.State} {o : Bytes} (r : OrderEscrow.Runs (gate p) ctx s)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : ∃ l, o = abi l ∧ Outcome p ctx s.world l t.world := by
  have g := Cmd.run_sound (Z := fun l w' => Outcome p ctx s.world l w') (Rv := True) (gate_ok p) r.code rfl r.stack r.memory
    (wp_dispatch_sel trivial _ fun x hx h0 => by
      have pure : StaticPure ctx s.world := .of_code r.stateGas r.deployed
      have h0 : selOf ctx = x.1 % 2 ^ 256 := (sel_ev _).symm.trans h0
      simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact admit_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0 pure
      · exact prove_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0
      · exact known_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0
      · exact admitted_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0
      · exact latest_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0
      · exact setAnchor_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0 pure
      · exact anchored_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) h0)
  rw [h] at g
  obtain ⟨l, h1, -, hz⟩ := g
  exact ⟨l, h1, hz⟩

/-- A successful `admitBatch` ran the pinned verifier on precisely the bytes supplied
by the caller. This also covers a staged receipt forwarded unchanged to the verifier. -/
theorem admitBatch_checked {s t : Frame.State} {o : Bytes}
    (r : OrderEscrow.Runs (gate p) ctx s) (sel : selOf ctx = Sel.admitBatch)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    isAnchor ctx s.world (at_ ctx 68) ∧ isRoot ctx t.world (at_ ctx 4) ∧
    latest ctx t.world = max (latest ctx s.world) (at_ ctx 36) ∧
    AcceptedBy p ctx s.world (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (proofOf ctx) := by
  obtain ⟨_, _, out⟩ := whirOrderGate_outcome r h
  generalize t.world = after at out ⊢
  cases out with
  | admitted _ _ _ anc _ high root _ _ _ sent => exact ⟨anc, root, high, sent⟩
  | opened _ _ x | anchorSet _ x | said x | saidRoot x | saidAnchor x | saidSeq x =>
    exact absurd (sel.symm.trans x) (by decide)

#assert_std_axioms admitBatch_checked

/-! ## What the marks rest on -/

/-- For a set `A` of roots: every marked root is in `A`, and every marked leaf is `depth` levels under a marked root. -/
structure Grounded (A : Nat → Prop) (ctx : CallContext) (w : World) : Prop where
  roots : ∀ k, k < 2 ^ 256 → isRoot ctx w k → A k
  leaves : ∀ k, k < 2 ^ 256 → isLeaf ctx w k → ∃ root index sibs, root < 2 ^ 256 ∧ isRoot ctx w root ∧ List.length sibs = depth ∧
    index < 2 ^ depth ∧ climbs k index sibs = root

/-- For a set `B` of authorized anchor digests: every marked anchor in storage is in `B`. -/
def AnchorsIn (B : Nat → Prop) (ctx : CallContext) (w : World) : Prop :=
  ∀ k, k < 2 ^ 256 → isAnchor ctx w k → B k

variable {A B : Nat → Prop}

/-- A gate with empty storage. -/
theorem grounded_new {w : World} (h : ∀ k, slot ctx w k = 0) : Grounded A ctx w :=
  ⟨fun k _ r => by unfold isRoot at r; rw [h k] at r; exact absurd r (by decide),
    fun k _ r => by unfold isLeaf at r; rw [h k] at r; exact absurd r (by decide)⟩

theorem anchorsIn_new {w : World} (h : ∀ k, slot ctx w k = 0) : AnchorsIn B ctx w :=
  fun k _ r => by unfold isAnchor at r; rw [h k] at r; exact absurd r.2 (by decide)

/-- **A call keeps authorized anchors in `B`**, when `B` holds of any non-zero anchor registered by `p.anchorAuthority`. -/
theorem anchorsIn_step {w w' : World} {l : List Nat} (o : Outcome p ctx w l w') (g : AnchorsIn B ctx w)
    (means : selOf ctx = Sel.setAnchor → ctx.caller.toU256.toNat = p.anchorAuthority → at_ ctx 4 ≠ 0 → B (at_ ctx 4)) :
    AnchorsIn B ctx w' := by
  cases o with
  | admitted _ _ _ _ _ _ _ _ _ anchors _ => exact fun k hk r => g k hk ((anchors k hk).mp r)
  | opened _ _ _ _ _ _ _ _ _ _ _ anchors _ => exact fun k hk r => g k hk ((anchors k hk).mp r)
  | anchorSet _ sel auth nz _ anchors _ _ _ =>
    intro k hk r
    by_cases e : k = at_ ctx 4
    · rw [e]; exact means sel auth nz
    · exact g k hk ((anchors k hk e).mp r)
  | said _ => exact g
  | saidRoot _ => exact g
  | saidAnchor _ => exact g
  | saidSeq _ => exact g

/-- **A call keeps the marks grounded**, when `A` holds of the root it names if its anchor is marked and the verifier accepts the proof it carries. -/
theorem grounded_step {w w' : World} {l : List Nat} (o : Outcome p ctx w l w') (g : Grounded A ctx w)
    (means : isAnchor ctx w (at_ ctx 68) → AcceptedBy p ctx w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (proofOf ctx) → A (at_ ctx 4)) :
    Grounded A ctx w' := by
  cases o with
  | admitted _ _ _ anc _ _ root leaves roots _ sent =>
    have stays : ∀ k, k < 2 ^ 256 → isRoot ctx w k → isRoot ctx w' k := fun k hk r => by
      by_cases e : k = at_ ctx 4
      · rw [e]; exact root
      · exact (roots k hk e).mpr r
    refine ⟨fun k hk r => ?_, fun k hk r => ?_⟩
    · by_cases e : k = at_ ctx 4
      · rw [e]; exact means anc sent
      · exact g.roots k hk ((roots k hk e).mp r)
    · obtain ⟨r0, i, s, a, b, c, d, e⟩ := g.leaves k hk ((leaves k hk).mp r)
      exact ⟨r0, i, s, a, stays r0 a b, c, d, e⟩
  | opened _ sibs _ was deep _ path canon _ leaves roots _ _ =>
    refine ⟨fun k hk r => g.roots k hk ((roots k hk).mp r), fun k hk r => ?_⟩
    by_cases e : k = at_ ctx 36
    · rw [e]; exact ⟨_, _, sibs, at_lt 4, (roots _ (at_lt 4)).mpr was, deep, canon, path⟩
    · obtain ⟨r0, i, s, a, b, c, d, f⟩ := g.leaves k hk ((leaves k hk e).mp r)
      exact ⟨r0, i, s, a, (roots r0 a).mpr b, c, d, f⟩
  | anchorSet _ _ _ _ _ _ leaves roots _ =>
    refine ⟨fun k hk r => g.roots k hk ((roots k hk).mp r), fun k hk r => ?_⟩
    obtain ⟨r0, i, s, a, b, c, d, f⟩ := g.leaves k hk ((leaves k hk).mp r)
    exact ⟨r0, i, s, a, (roots r0 a).mpr b, c, d, f⟩
  | said _ => exact g
  | saidRoot _ => exact g
  | saidAnchor _ => exact g
  | saidSeq _ => exact g

theorem slot_congr {c c' : CallContext} (h : c.recipient = c'.recipient) (w : World) (k : Nat) : slot c w k = slot c' w k := by
  unfold slot; rw [h]

theorem AnchorsIn.of_slots {c c' : CallContext} {w w' : World} (h : ∀ k, slot c' w' k = slot c w k) (g : AnchorsIn B c w) :
    AnchorsIn B c' w' := fun k hk r => g k hk ⟨r.1, by rw [← h k]; exact r.2⟩

theorem AnchorsIn.congr {c c' : CallContext} (h : c.recipient = c'.recipient) {w : World} (g : AnchorsIn B c w) :
    AnchorsIn B c' w :=
  g.of_slots fun k => (slot_congr h w k).symm

/-- The marks are the storage's, whichever call reads them and in whichever world. -/
theorem Grounded.of_slots {c c' : CallContext} {w w' : World} (h : ∀ k, slot c' w' k = slot c w k) (g : Grounded A c w) :
    Grounded A c' w' := by
  have hr : ∀ k, isRoot c' w' k ↔ isRoot c w k := fun k => by unfold isRoot; rw [h k]
  have hl : ∀ k, isLeaf c' w' k ↔ isLeaf c w k := fun k => by unfold isLeaf; rw [h k]
  refine ⟨fun k hk r => g.roots k hk ((hr k).mp r), fun k hk r => ?_⟩
  obtain ⟨r0, i, s, a, b, c1, d, e⟩ := g.leaves k hk ((hl k).mp r)
  exact ⟨r0, i, s, a, (hr r0).mpr b, c1, d, e⟩

theorem Grounded.congr {c c' : CallContext} (h : c.recipient = c'.recipient) {w : World} (g : Grounded A c w) : Grounded A c' w :=
  g.of_slots fun k => (slot_congr h w k).symm

/-- The worlds after `w`: by finishing calls of the gate's bytes at the account of `c`, and by whatever leaves that account's storage as it
is. -/
inductive Reached (p : Params) (c : CallContext) (w : World) : World → Prop where
  | start : Reached p c w w
  | call {w1 w2 : World} {l : List Nat} (ctx : CallContext) (h : Reached p c w w1) (here : ctx.recipient = c.recipient)
      (o : Outcome p ctx w1 l w2) : Reached p c w w2
  | other {w1 w2 : World} (h : Reached p c w w1) (same : ∀ k, slot c w2 k = slot c w1 k) : Reached p c w w2

/-- **The marks of a gate that began grounded stay grounded**, when `A` holds of every root that the verifier accepts a proof for under a marked anchor. -/
theorem grounded_reached {c : CallContext} {w w' : World} (g : Grounded A c w) (h : Reached p c w w')
    (means : ∀ (ctx : CallContext) (w : World) (seq root anchor : Nat), isAnchor ctx w anchor → Accepted p ctx w seq root anchor → A root) :
    Grounded A c w' := by
  induction h with
  | start => exact g
  | call ctx _ here o ih => exact (grounded_step o (ih.congr here.symm) fun anc a => means ctx _ _ _ _ anc a.accepted).congr here
  | other _ same ih => exact ih.of_slots same

/-! ## The escrow's question -/

theorem said_of_known {w w' : World} {l : List Nat} (o : Outcome p ctx w l w') (hsel : selOf ctx = OrderEscrow.Sel.known) :
    l = [slot ctx w (at_ ctx 4) % 2] := by
  cases o with
  | said _ => rfl
  | admitted _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | opened _ _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | anchorSet _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidRoot sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidAnchor sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidSeq sel => exact absurd (hsel.symm.trans sel) (by decide)

theorem known_input {d : Nat} (hd : d < 2 ^ 256) : let c := callInput OrderEscrow.Sel.known [d] []
    Bytes.toNat (c.sliceD 0 32 0) / 2 ^ 224 = OrderEscrow.Sel.known ∧ Bytes.toNat (c.sliceD 4 32 0) = d := by
  intro c
  have c0 : c = (word (OrderEscrow.Sel.known * 2 ^ 224)).take 4 ++ (word d ++ List.replicate (pad32 0 - 0) 0) := by
    show callInput _ _ _ = _
    simp [callInput, abi]
  have l4 : ((word (OrderEscrow.Sel.known * 2 ^ 224)).take 4).length = 4 := by rw [List.length_take, word_length]; rfl
  constructor
  · have r : c.sliceD 0 32 0 = (word (OrderEscrow.Sel.known * 2 ^ 224)).take 4 ++ (word d).take 28 := by
      unfold List.sliceD
      rw [List.drop_zero, c0, List.takeD_eq_take _ (by simp only [List.length_append, l4, word_length]; omega), List.take_append, l4,
        List.take_of_length_le (by rw [l4]; decide), List.take_append_of_le_length (by rw [word_length]; decide)]
    rw [r, P3OrdinaryRun.toNat_append]
    have hl : ((word d).take 28).length = 28 := by rw [List.length_take, word_length]; rfl
    have hb := Bytes.toNat_lt ((word d).take 28)
    rw [hl] at hb ⊢
    rw [show Bytes.toNat ((word (OrderEscrow.Sel.known * 2 ^ 224)).take 4) = OrderEscrow.Sel.known by decide]
    omega
  · have r : c.sliceD 4 32 0 = word d := by
      unfold List.sliceD
      rw [c0, List.drop_left' l4, List.takeD_eq_take _ (by simp only [List.length_append, word_length]; omega), List.take_left' (word_length d)]
    rw [r, toNat_word hd]

theorem one_word {a : Nat} (ha : a < 2 ^ 256) :
    (List.range 1).map (fun i => Bytes.toNat (((abi [a]).take 32).drop (32 * i) |>.take 32)) = [a] := by
  have e : abi [a] = word a := by simp [abi]
  simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, e]
  rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq (word_length a)),
    List.take_of_length_le (Nat.le_of_eq (word_length a)), toNat_word ha]

/-- The address `a` runs the gate's bytes: an account with that code and no delegation, not a precompile, on a chain without state gas. -/
structure Deployed (p : Params) (ctx : CallContext) (w : World) (a : Nat) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  code : (gate p).prog.compile = .ok (Jaune.State.get w.state (Nat.toU256 a).toAddress).code
  plain : getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = none
  notPrecompile : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress
  held : w.state.Protected (Nat.toU256 a).toAddress

/-- **A yes of the gate is a marked leaf**: a `STATICCALL` of `known(leaf)` to an address that runs the gate's bytes answered `1`. -/
theorem known_marked {w w' : World} {a leaf : Nat} (hl : leaf < 2 ^ 256) (d : Deployed p ctx w a) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 a).toAddress)
    (h : Ran ctx true w w' a 0 (callInput OrderEscrow.Sel.known [leaf] []) [1]) : isLeaf cG w leaf := by
  have hlen : (callInput OrderEscrow.Sel.known [leaf] []).length < 2 ^ 256 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -, -, h8, h9, h10, h11⟩ := h.child d.stateGas hlen (by decide) d.plain d.notPrecompile
  obtain ⟨i1, i2⟩ := known_input hl
  have r : OrderEscrow.Runs (gate p) ctxC sC :=
    ⟨by rw [h2]; exact d.code, by rw [h10]; exact d.stateGas, h3, h11, by rw [h4, h9]; exact d.held⟩
  have hsel : selOf ctxC = OrderEscrow.Sel.known := by unfold selOf cdRange; rw [h1]; exact i1
  have hask : at_ ctxC 4 = leaf := by unfold OrderEscrow.at_ cdRange; rw [h1]; exact i2
  obtain ⟨l, ho, out⟩ := whirOrderGate_outcome r h5
  have h8 : [1] = (List.range 1).map (fun i => Bytes.toNat ((o.take 32).drop (32 * i) |>.take 32)) := h8
  rw [ho, said_of_known out hsel, one_word (by have := slot_lt ctxC sC.world (at_ ctxC 4); omega)] at h8
  have b : 1 = slot ctxC sC.world (at_ ctxC 4) % 2 := (List.cons.inj h8).1
  rw [hask, h4] at b
  unfold isLeaf
  rw [slot_congr (hG.trans h9.symm), ← b]

/-- **A yes of the gate is a leaf under a root in `A`**: a `STATICCALL` of `known(leaf)` to an address that runs the gate's bytes answered
`1`, and the marks of that account are grounded. -/
theorem known_grounded {w w' : World} {a leaf : Nat} (hl : leaf < 2 ^ 256) (d : Deployed p ctx w a) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 a).toAddress) (g : Grounded A cG w)
    (h : Ran ctx true w w' a 0 (callInput OrderEscrow.Sel.known [leaf] []) [1]) :
    ∃ root index sibs, A root ∧ List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs leaf index sibs = root := by
  obtain ⟨r0, i, s, a0, b0, c0, d0, e0⟩ := g.leaves leaf hl (known_marked hl d hG h)
  exact ⟨r0, i, s, g.roots r0 a0 b0, c0, d0, e0⟩

/-- **A settled order showed a record under a root in `A`.** The escrow's gate runs these bytes and its marks are grounded: the record
whose bytes the call showed has its hash `depth` levels under a root in `A`. -/
theorem settled_grounded {pe : OrderEscrow.Params} {w w' : World} (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1) (d : Deployed p ctx w pe.gate) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress) (g : Grounded A cG w) :
    ∃ root index sibs, A root ∧ List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = root := by
  cases o with
  | funded _ new => rw [new] at was; exact absurd was (by decide)
  | settled w0 w1 _ to _ known => exact known_grounded (U256.toNat_lt _) d hG g known

#assert_std_axioms whirOrderGate_outcome grounded_new anchorsIn_new anchorsIn_step grounded_step grounded_reached known_marked known_grounded settled_grounded

end Dreggference.Evm.WhirOrderGate
