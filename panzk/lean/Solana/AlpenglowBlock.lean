-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.Poh
import Solana.Consensus

/-!
# Opening an Alpenglow block at its BlockId

What a receiver that holds a certified `(slot, shred version, BlockId)` reads from the block:
the bank hash, the producer's time, the last blockhash, and the parent. This is
`consensus/src/footer.rs` stated in Lean, checked against Agave 4.5.0 (`solana-ledger`,
`solana-entry`, `solana-runtime` 4.5.0).

## The trees (`solana-ledger` `shred/merkle_tree.rs`, `shred/merkle.rs`, `blockstore.rs`)

* A shred's leaf is `hashv(&[MERKLE_HASH_PREFIX_LEAF, shred[64 .. proof_offset]])`
  (`get_merkle_node`): `SHA-256("\x00SOLANA_MERKLE_SHREDS_LEAF" ‖ header ‖ data ‖ chained root)`,
  where the 24 header bytes follow the 64-byte leader signature, the data region is the body and
  its zero padding up to the variant's capacity (963 bytes for variant `0x96`, 899 for the
  resigned `0xb6`), and the chained root is the previous FEC set's root (`leafPreimage`).
* An inner node is `join_nodes`: `SHA-256("\x01SOLANA_MERKLE_SHREDS_NODE" ‖ left[..20] ‖ right[..20])`
  (`SIZE_OF_MERKLE_PROOF_ENTRY = 20`) (`pair`). An FEC set of 32 data and 32 coding shreds is a
  tree of 64 leaves and depth 6; a data shred sits at its erasure index `index - fec_set_index`
  (`foldPath`).
* `MerkleTree::try_new_with_len` pairs each level, the last node of an odd level with itself
  (`upLevel`, `upRoot`).
* The BlockId (`build_double_merkle_tree`) is the root of that tree over the FEC-set roots in
  order and one last leaf `hashv(&[LE64 parent_slot, parent BlockId, LE32 fec_set_count])`
  (`link`); Agave binds the count into that leaf so an even count cannot be read as one more.

## The components (`solana-entry` `block_component.rs`, `solana-runtime` `block_component_processor.rs`)

A block is a sequence of components, each a data-complete shred range (`blockstore_processor`
zips `completed_ranges` with the parsed components): a header, entry batches, an optional
`UpdateParent`, the footer, and the final tick, in that order (`BlockComponentStage`: after the
footer only the alpentick, which must be the final component and an entry batch of exactly one
tick with `num_hashes = 1`, `on_entry_batch`). The footer component is `LE64 0` (a marker), the
`u16` marker version 1, the `u8` variant 0 (`BlockFooter`), a `u16` length, the `u8` footer
version 1, then `BlockFooterV1`: bank hash (32), producer time (`LE64` nanoseconds), user agent,
three optional certificates (`fields`). The final tick is `LE64 1 ‖ LE64 num_hashes = 1 ‖ hash ‖
LE64 0` (one entry, no transactions).

## The opening (`opens`)

As `footer.rs`: the witness gives the FEC-set roots before the last three sets (their first 20
bytes; the node hash reads only those), and five data shreds with their 6-entry paths: the last
of the third-last set (data complete), the first and last of the footer's set (the component
starts and ends there), the first and last of the final tick's set (the last carries
`LAST_IN_SLOT`). Each shred's header is checked for slot, index, shred version and FEC-set index,
variant, parent distance, completion flags and size; the two shreds of one set must give one
root. The footer is read whole from the first shred of its set and the tick from the first shred
of the last set: **narrower than Agave**, whose shredder gives each component its own FEC sets
but lets a component span as many data shreds and sets as its bytes need (a footer carrying its
certificates and bitmaps can outgrow one shred's 899–963 bytes; the mainnet one below is 566).
A fuller opening reads each of the two components from every data shred of its data-complete
range, each with its path, across the sets the range spans; the binding argument is the same,
one `packet_binds` per shred.

That the opened bytes are the block's footer and final tick (rather than other bytes at those
places) rests on the block being valid, which a finalization certificate attests: in a valid
block a data-complete range ending in `LAST_IN_SLOT` holds the final component, and the one
before it the footer.

## Binding (`open_binds`)

Two openings of one `(slot, version, BlockId)` give the same `Opening`, or an explicit
collision of SHA-256 truncated to its first 20 bytes exists (`Collision20`): `∃ x ≠ y` with
`(sha256 x).take 20 = (sha256 y).take 20`. That is the real security level of the shred and
BlockId trees: every inner node and the comparison of FEC roots reads 20 bytes, so binding rests
on 160-bit collision resistance (2^80 work generically). A full SHA-256 collision is one of these.

`opensTarget` reads a `Votor.Target` through `opens`, and `binding` proves
`Votor.Binding (Consensus.checks opensTarget transition)` from `¬ Collision20`, the
hypothesis `Consensus.alpenglow_safe` takes. `footer_last` ties the opened last blockhash to
proof of history: when the decoded final tick is the slot's last entry, it is the last blockhash
`PanZk.Solana.Poh.Gives` gives the bank.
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

/-- `join_nodes`. -/
def pair (l r : Bytes) : Bytes := sha256 (nodePrefix ++ tr l ++ tr r)

/-- An explicit collision of SHA-256 truncated to 20 bytes. -/
def Collision20 : Prop := ∃ x y : Bytes, x ≠ y ∧ tr (sha256 x) = tr (sha256 y)

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := PanZk.Solana.Poh.sha256_length m

theorem tr_length {x : Bytes} (h : 20 ≤ x.length) : (tr x).length = 20 := by
  simp [tr]; omega

theorem sha_tr {x y : Bytes} (h : tr (sha256 x) = tr (sha256 y)) : x = y ∨ Collision20 := by
  by_cases e : x = y
  · exact .inl e
  · exact .inr ⟨x, y, e, h⟩

theorem pair_length (l r : Bytes) : (pair l r).length = 32 := sha256_length _

theorem pair_pre_length {l r : Bytes} (hl : 20 ≤ l.length) (hr : 20 ≤ r.length) :
    (nodePrefix ++ tr l ++ tr r).length = 66 := by
  simp [nodePrefix_length, tr_length hl, tr_length hr]

/-- Equal truncated parents: equal truncated children, or a collision. -/
theorem pair_inv {l r l' r' : Bytes} (hl : 20 ≤ l.length) (hl' : 20 ≤ l'.length)
    (e : tr (pair l r) = tr (pair l' r')) : (tr l = tr l' ∧ tr r = tr r') ∨ Collision20 := by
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

/-- The parent leaf. -/
def link (parentSlot : Nat) (parent : Bytes) (count : Nat) : Bytes :=
  sha256 (leBytes 8 parentSlot ++ parent ++ leBytes 4 count)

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

theorem opens_some {slot version : Nat} {block : Bytes} {w : Witness} {o : Opening}
    (h : opens slot version block w = some o) :
    ∃ prev mr marker tk entry b1 b2,
      packet slot version ((w.fecRoots.length + 3 - 2) * 32 - 1) (some 0x40) w.before = some (prev, b1) ∧
      packet slot version ((w.fecRoots.length + 3 - 2) * 32) (some 0) w.first = some (mr, marker) ∧
      packet slot version ((w.fecRoots.length + 3 - 2) * 32 + 32) (some 0) w.tick = some (tk, entry) ∧
      w.fecRoots.length + 3 ≤ maxFecSets ∧ (∀ x ∈ w.fecRoots, x.length = 20) ∧
      w.parentSlot < 2 ^ 64 ∧ w.parent.length = 32 ∧
      upRoot (leaves w prev mr tk) = block ∧ fields w.parentSlot w.parent marker entry = some o ∧
      packet slot version ((w.fecRoots.length + 3 - 2) * 32 + 31) (some 0x40) w.stop = some (mr, b2) := by
  simp only [opens] at h
  split at h
  · rename_i prev _ mr marker er _ tk entry lr _ h1 h2 h3 h4 _
    split at h
    · rename_i g
      obtain ⟨g1, g2, _, g4, g5, g6, _, g8⟩ := g
      subst g6
      exact ⟨prev, mr, marker, tk, entry, _, _, h1, h2, h4, g1, g2, g4, g5, g8, h, h3⟩
    · exact nomatch h
  · exact nomatch h

/-! ## Binding of one shred -/

theorem foldPath_length {a : Bytes} (ha : a.length = 32) :
    ∀ (pos : Nat) (ps : List Bytes), (foldPath pos a ps).length = 32 := by
  intro pos ps
  induction ps generalizing pos a with
  | nil => exact ha
  | cons s ss ih => exact ih (by split <;> exact pair_length _ _) _

/-- Equal truncated roots from one position through paths of one length: equal truncated
leaves, or a collision. -/
theorem foldPath_inv : ∀ (ps ps' : List Bytes) (pos : Nat) (a a' : Bytes), ps.length = ps'.length →
    (∀ s ∈ ps, 20 ≤ s.length) → (∀ s ∈ ps', 20 ≤ s.length) → 20 ≤ a.length → 20 ≤ a'.length →
    tr (foldPath pos a ps) = tr (foldPath pos a' ps') → tr a = tr a' ∨ Collision20
  | [], [], _, _, _, _, _, _, _, _, e => .inl e
  | s :: ss, s' :: ss', pos, a, a', len, hs, hs', ha, ha', e => by
    have up := foldPath_inv ss ss' (pos / 2) _ _ (by simpa using len)
      (fun x m => hs x (List.mem_cons_of_mem _ m)) (fun x m => hs' x (List.mem_cons_of_mem _ m))
      (by split <;> rw [pair_length] <;> omega) (by split <;> rw [pair_length] <;> omega) e
    rcases up with u | c
    · by_cases even : pos % 2 = 0
      · simp only [even, ↓reduceIte] at u
        exact (pair_inv ha ha' u).elim (fun p => .inl p.1) .inr
      · simp only [even, ↓reduceIte] at u
        exact (pair_inv (hs s List.mem_cons_self) (hs' s' List.mem_cons_self) u).elim
          (fun p => .inl p.2) .inr
    · exact .inr c
  | [], _ :: _, _, _, _, len, _, _, _, _, _ => by simp at len
  | _ :: _, [], _, _, _, len, _, _, _, _, _ => by simp at len

theorem capacity_le {v cap : Nat} (h : capacity v = some cap) : cap ≤ 963 := by
  unfold capacity at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · cases h

theorem packet_length {slot version index : Nat} {c : Option Nat} {p : Packet} {r b : Bytes}
    (h : packet slot version index c p = some (r, b)) : r.length = 32 := by
  unfold packet at h
  split at h
  · cases h
  · split at h
    · cases h
      exact foldPath_length (sha256_length _) _ _
    · cases h

theorem Packet.ok_facts {slot version index : Nat} {c : Option Nat} {cap : Nat} {p : Packet}
    (h : p.ok slot version index c cap = true) :
    p.header.length = 24 ∧ p.path.length = 6 ∧ (∀ s ∈ p.path, s.length = 20) ∧
      p.body.length + 88 = le16At p.header 22 := by
  unfold Packet.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h13⟩ := h
  simp only [beq_iff_eq, List.all_eq_true] at h1 h3 h4 h13
  exact ⟨h1, h3, fun s m => by simpa using h4 s m, h13⟩

/-- **One shred binds its body.** Two shreds at one index whose FEC roots agree in their first
20 bytes have one body, or a collision. -/
theorem packet_binds {slot slot' version version' index : Nat} {c c' : Option Nat} {p p' : Packet}
    {r r' b b' : Bytes} (h : packet slot version index c p = some (r, b))
    (h' : packet slot' version' index c' p' = some (r', b')) (e : tr r = tr r') :
    b = b' ∨ Collision20 := by
  unfold packet at h h'
  split at h
  · cases h
  rename_i cap hcap
  split at h'
  · cases h'
  rename_i cap' hcap'
  split at h
  · split at h'
    · rename_i ok ok'
      cases h
      cases h'
      obtain ⟨hl, pl, ps, bl⟩ := Packet.ok_facts ok
      obtain ⟨hl', pl', ps', bl'⟩ := Packet.ok_facts ok'
      rcases foldPath_inv _ _ _ _ _ (pl.trans pl'.symm) (fun s m => by rw [ps s m]; omega)
          (fun s m => by rw [ps' s m]; omega) (by rw [sha256_length]; omega)
          (by rw [sha256_length]; omega) e with leaf | col
      · rcases sha_tr leaf with pre | col
        · unfold leafPreimage at pre
          have l0 : (leafPrefix ++ p.header).length = (leafPrefix ++ p'.header).length := by
            simp [hl, hl']
          obtain ⟨hd, rest⟩ := List.append_inj pre l0
          have hh : p.header = p'.header := (List.append_inj hd rfl).2
          have cc : cap = cap' := by
            rw [hh] at hcap
            rw [hcap] at hcap'
            exact Option.some.inj hcap'
          have blen : p.body.length = p'.body.length := by rw [hh] at bl; omega
          have l1 : (p.body ++ List.replicate (cap - p.body.length) 0).length =
              (p'.body ++ List.replicate (cap' - p'.body.length) 0).length := by
            simp [blen, cc]
          exact .inl (List.append_inj (List.append_inj rest l1).1 blen).1
        · exact .inr col
      · exact .inr col
    · cases h'
  · cases h

/-! ## Binding of the BlockId tree -/

theorem upLevel_mem_length : ∀ {l : List Bytes} {x : Bytes}, x ∈ upLevel l → x.length = 32
  | [], _, h => by simp [upLevel] at h
  | [_], _, h => by simp only [upLevel, List.mem_singleton] at h; subst h; exact pair_length _ _
  | _ :: _ :: rest, _, h => by
    simp only [upLevel, List.mem_cons] at h
    rcases h with rfl | h
    · exact pair_length _ _
    · exact upLevel_mem_length h

/-- `h` lies above `x` on a right spine: `x`, or `pair a h'` with `h'` above `x`. -/
inductive Above : Bytes → Bytes → Prop
  | refl (x : Bytes) : Above x x
  | step {h x : Bytes} (a : Bytes) : 20 ≤ a.length → 20 ≤ h.length → Above h x → Above (pair a h) x

theorem Above.trans {h m x : Bytes} (A : Above h m) (B : Above m x) : Above h x := by
  induction A with
  | refl => exact B
  | step a ha hh _ ih => exact .step a ha hh (ih B)

theorem upLevel_last : ∀ (l : List Bytes) (z : Bytes), l.getLast? = some z → (∀ x ∈ l, 20 ≤ x.length) →
    ∃ a, 20 ≤ a.length ∧ (upLevel l).getLast? = some (pair a z)
  | [], _, h, _ => by simp at h
  | [x], z, h, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact ⟨x, hl x (by simp), by simp [upLevel]⟩
  | [x, y], z, h, hl => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact ⟨x, hl x (by simp), by simp [upLevel]⟩
  | x :: y :: c :: rest, z, h, hl => by
    have h2 : (c :: rest).getLast? = some z := by
      simpa only [List.getLast?_cons_cons] using h
    obtain ⟨a, ha, e⟩ := upLevel_last (c :: rest) z h2 (fun q m => hl q (by simp_all))
    refine ⟨a, ha, ?_⟩
    rw [upLevel, List.getLast?_cons, e]
    rfl

/-- **The root lies above the last leaf.** -/
theorem upRoot_above : ∀ (n : Nat) (l : List Bytes) (z : Bytes), l.length = n → l.getLast? = some z →
    (∀ x ∈ l, 20 ≤ x.length) → Above (upRoot l) z
  | n, l, z, ln, hz, hl => by
    rw [upRoot.eq_1]
    by_cases small : l.length ≤ 1
    · simp only [small, ↓reduceDIte]
      match l, hz with
      | [x], hz =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hz
        subst hz
        exact .refl _
    · simp only [small, ↓reduceDIte]
      obtain ⟨a, ha, e⟩ := upLevel_last l z hz hl
      have zl : 20 ≤ z.length := hl z (List.mem_of_getLast? hz)
      have up := upRoot_above ((n + 1) / 2) (upLevel l) (pair a z) (by rw [upLevel_length, ln]) e
        (fun x m => by rw [upLevel_mem_length m]; omega)
      exact up.trans (.step a ha zl (.refl z))
termination_by n => n
decreasing_by omega

/-- **Equal truncated roots of two right spines reach equal truncated bottoms**, when each
bottom is SHA-256 of 44 bytes (a parent leaf) and every node SHA-256 of 66 (`pair`), or a
collision. -/
theorem above_binds {h h' x y : Bytes} (A : Above h x) (B : Above h' y)
    (hx : ∃ p : Bytes, p.length = 44 ∧ x = sha256 p) (hy : ∃ p : Bytes, p.length = 44 ∧ y = sha256 p)
    (e : tr h = tr h') : tr x = tr y ∨ Collision20 := by
  induction A generalizing h' with
  | refl =>
    cases B with
    | refl => exact .inl e
    | step b hb hh' _ =>
      obtain ⟨p, pl, rfl⟩ := hx
      rcases sha_tr e with q | c
      · have := congrArg List.length q
        rw [pl, pair_pre_length hb hh'] at this
        omega
      · exact .inr c
  | step a ha hh _ ih =>
    cases B with
    | refl =>
      obtain ⟨p, pl, rfl⟩ := hy
      rcases sha_tr e with q | c
      · have := congrArg List.length q
        rw [pl, pair_pre_length ha hh] at this
        omega
      · exact .inr c
    | step b hb hh' B' =>
      rcases pair_inv ha hb e with ⟨_, r⟩ | c
      · exact ih B' hx r
      · exact .inr c

theorem upLevel_inj : ∀ {xs ys : List Bytes}, xs.length = ys.length → (∀ x ∈ xs, 20 ≤ x.length) →
    (∀ y ∈ ys, 20 ≤ y.length) → (upLevel xs).map tr = (upLevel ys).map tr →
    xs.map tr = ys.map tr ∨ Collision20
  | [], [], _, _, _, _ => .inl rfl
  | [a], [b], _, hx, hy, h => by
    simp only [upLevel, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rcases pair_inv (hx a (by simp)) (hy b (by simp)) h with ⟨e, _⟩ | c
    · exact .inl (by simp [e])
    · exact .inr c
  | a :: a' :: xs, b :: b' :: ys, len, hx, hy, h => by
    simp only [upLevel, List.map_cons, List.cons.injEq] at h
    rcases pair_inv (hx a (by simp)) (hy b (by simp)) h.1 with ⟨e, e'⟩ | c
    · rcases upLevel_inj (by simpa using len) (fun x m => hx x (by simp [m]))
          (fun y m => hy y (by simp [m])) h.2 with r | c
      · exact .inl (by simp only [List.map_cons, e, e', r])
      · exact .inr c
    · exact .inr c
  | [], _ :: _, len, _, _, _ => by simp at len
  | _ :: _, [], len, _, _, _ => by simp at len
  | [_], _ :: _ :: _, len, _, _, _ => by simp at len
  | _ :: _ :: _, [_], len, _, _, _ => by simp at len

/-- **Equally many leaves.** Equal truncated roots: equal truncated leaves, or a collision. -/
theorem upRoot_inj : ∀ (n : Nat) {xs ys : List Bytes}, xs.length = n → ys.length = n →
    (∀ x ∈ xs, 20 ≤ x.length) → (∀ y ∈ ys, 20 ≤ y.length) → tr (upRoot xs) = tr (upRoot ys) →
    xs.map tr = ys.map tr ∨ Collision20
  | n, xs, ys, lx, ly, hx, hy, h => by
    rw [upRoot.eq_1 xs, upRoot.eq_1 ys] at h
    by_cases small : n ≤ 1
    · simp only [lx, ly, small, ↓reduceDIte] at h
      match xs, ys, lx, ly with
      | [], [], _, _ => exact .inl rfl
      | [a], [b], _, _ => exact .inl (by simpa using h)
      | [], _ :: _, l, l' => simp at l l'; omega
      | _ :: _, [], l, l' => simp at l l'; omega
      | _ :: _ :: _, _, l, _ => simp at l; omega
      | _, _ :: _ :: _, _, l => simp at l; omega
    · simp only [lx, ly, small, ↓reduceDIte] at h
      rcases upRoot_inj ((n + 1) / 2) (by rw [upLevel_length, lx]) (by rw [upLevel_length, ly])
          (fun _ m => by rw [upLevel_mem_length m]; omega) (fun _ m => by rw [upLevel_mem_length m]; omega)
          h with e | c
      · exact upLevel_inj (lx.trans ly.symm) hx hy e
      · exact .inr c
termination_by n => n
decreasing_by omega

/-! ## Binding of the opening -/

theorem leaves_facts {slot version : Nat} {w : Witness}
    {prev mr tk b1 marker entry : Bytes}
    (hp : packet slot version ((w.fecRoots.length + 3 - 2) * 32 - 1) (some 0x40) w.before = some (prev, b1))
    (hm : packet slot version ((w.fecRoots.length + 3 - 2) * 32) (some 0) w.first = some (mr, marker))
    (ht : packet slot version ((w.fecRoots.length + 3 - 2) * 32 + 32) (some 0) w.tick = some (tk, entry))
    (h20 : ∀ x ∈ w.fecRoots, x.length = 20) :
    ∀ x ∈ leaves w prev mr tk, 20 ≤ x.length := by
  intro x m
  simp only [leaves, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | rfl | rfl | rfl | rfl
  · rw [h20 x m]; omega
  · rw [packet_length hp]; omega
  · rw [packet_length hm]; omega
  · rw [packet_length ht]; omega
  · rw [link, sha256_length]; omega

/-- **Two openings of one block agree**, or an explicit collision of SHA-256 truncated to 20
bytes exists. -/
theorem open_binds {slot version : Nat} {block : Bytes} {w w' : Witness} {o o' : Opening}
    (h : opens slot version block w = some o) (h' : opens slot version block w' = some o') :
    o = o' ∨ Collision20 := by
  obtain ⟨prev, mr, marker, tk, entry, b1, _, hp, hm, ht, hc, h20, hps, hpl, hroot, hf, _⟩ := opens_some h
  obtain ⟨prev', mr', marker', tk', entry', b1', _, hp', hm', ht', hc', h20', hps', hpl', hroot', hf', _⟩ :=
    opens_some h'
  have big := leaves_facts hp hm ht h20
  have big' := leaves_facts hp' hm' ht' h20'
  have last (v : Witness) (a b c : Bytes) : (leaves v a b c).getLast? =
      some (link v.parentSlot v.parent (v.fecRoots.length + 3)) := by
    simp [leaves]
  have link44 (v : Witness) (hv : v.parent.length = 32) : ∃ p : Bytes, p.length = 44 ∧
      link v.parentSlot v.parent (v.fecRoots.length + 3) = sha256 p :=
    ⟨_, by simp [hv], rfl⟩
  have A := upRoot_above _ _ _ rfl (last w prev mr tk) big
  have B := upRoot_above _ _ _ rfl (last w' prev' mr' tk') big'
  refine (above_binds A B (link44 w hpl) (link44 w' hpl') (by rw [hroot, hroot'])).elim
    (fun lk => ?_) Or.inr
  refine (sha_tr lk).elim (fun pre => ?_) Or.inr
  have l40 : (leBytes 8 w.parentSlot ++ w.parent).length = (leBytes 8 w'.parentSlot ++ w'.parent).length := by
    simp [hpl, hpl']
  obtain ⟨front, cnt⟩ := List.append_inj pre l40
  obtain ⟨ps, par⟩ := List.append_inj front (by simp)
  have ps' : w.parentSlot = w'.parentSlot :=
    leBytes_injective 8 _ _ (by simpa using hps) (by simpa using hps') ps
  have count : w.fecRoots.length = w'.fecRoots.length := by
    have := leBytes_injective 4 _ _ (by unfold maxFecSets at hc; omega)
      (by unfold maxFecSets at hc'; omega) cnt
    omega
  refine (upRoot_inj _ rfl (by simp [leaves, count]) big big' (by rw [hroot, hroot'])).elim
    (fun all => ?_) Or.inr
  simp only [leaves, List.map_append, List.map_cons, List.map_nil] at all
  obtain ⟨_, four⟩ := List.append_inj all (by simp [count])
  simp only [List.cons.injEq] at four
  rw [count] at hm ht
  refine (packet_binds hm hm' four.2.1).elim (fun em => ?_) Or.inr
  refine (packet_binds ht ht' four.2.2.1).elim (fun et => ?_) Or.inr
  rw [em, et, ps', par] at hf
  exact .inl (Option.some.inj (hf.symm.trans hf'))

/-! ## The Votor instance -/

/-- A target opens when some witness opens its `(slot, version, BlockId)` to its bank hash,
last blockhash and producer time (big-endian numbers of the opened bytes, as `Votor.Target`
reads digests). -/
def opensTarget (t : Votor.Target) : Prop :=
  ∃ w o, opens t.slot t.version (PanZk.Passkey.beBytes 32 t.block) w = some o ∧
    t.bank = PanZk.Passkey.beNat o.bank ∧ t.last = PanZk.Passkey.beNat o.last ∧ t.nanos = o.producerNs

/-- **The footer opening binds its target**, unless an explicit collision of SHA-256 truncated to
20 bytes exists. The hypothesis is the 160-bit collision resistance the shred trees rest on;
this is the `Votor.Binding` that `Consensus.alpenglow_safe` takes. -/
theorem binding (transition : Votor.Schedule → Votor.Schedule → Prop) (safe : ¬ Collision20) :
    Votor.Binding (Consensus.checks opensTarget transition) := by
  intro a b pa pb ha hb hn hv hs hk
  have oa : opensTarget a := by simpa [Consensus.checks] using ha
  have ob : opensTarget b := by simpa [Consensus.checks] using hb
  obtain ⟨w, o, hw, b1, l1, n1⟩ := oa
  obtain ⟨w', o', hw', b2, l2, n2⟩ := ob
  rw [← hv, ← hs, ← hk] at hw'
  rcases open_binds hw hw' with e | c
  · subst e
    cases a
    cases b
    simp_all
  · exact absurd c safe

/-! ## The receiver that is run

`Consensus.checks` asks that some witness open the target, which nothing computes. A receiver is
handed the witness: `runChecks w` are Votor's checks as it runs them, with the BLS check
`Consensus.checks`' own (`blsVerify` on the vote's wire payload), the opening computed from `w`,
and no succession. `run_finalizes`: what that receiver receives, `Consensus.alpenglow` with this
module's opening finalizes, so one evaluation of `Votor.receive (runChecks w)` on a certificate,
the epoch's voters and an opening is a finalized bank hash under `alpenglow_safe`'s regime. -/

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

/-- **What the run receiver receives is finalized.** -/
theorem run_finalizes (transition : Votor.Schedule → Votor.Schedule → Prop) {w : Witness}
    {s : Votor.Schedule} {changes : List Votor.Schedule} {c : Votor.Certificate} {f : Votor.Footer}
    {t : Votor.Target} (r : Votor.receive (runChecks w) s changes c f = some t) :
    (Consensus.alpenglow opensTarget transition).Finalizes (s, changes) (c, f) t.slot
      (PanZk.Passkey.beBytes 32 t.bank) := by
  refine ⟨t, Votor.receive_mono (h := runChecks w) ?_ ?_ ?_ r, rfl, rfl⟩
  · intro v keys sig ok
    simpa [Consensus.checks, runChecks] using ok
  · intro x _ ok
    simp only [runChecks, target, beq_iff_eq, Option.map_eq_some_iff] at ok
    obtain ⟨o, ho, e⟩ := ok
    simp only [Consensus.checks, decide_eq_true_eq]
    exact ⟨w, o, ho, by rw [← e], by rw [← e], by rw [← e]⟩
  · intro a b ok
    simp [runChecks] at ok

/-! ## The last blockhash and proof of history -/

/-- The final tick the opening reads: one hash, the opened last blockhash, no transactions. -/
def finalTick (o : Opening) : PanZk.Solana.Poh.Entry := ⟨1, o.last, []⟩

theorem finalTick_alpenglow (o : Opening) :
    (finalTick o).isTick = true ∧ (finalTick o).numHashes = 1 := ⟨rfl, rfl⟩

/-- The opened entry batch is the wire form of `[finalTick o]`: entry count 1, `num_hashes` 1,
the hash, no transactions. -/
theorem fields_tick {ps : Nat} {parent marker entry : Bytes} {o : Opening}
    (h : fields ps parent marker entry = some o) :
    entry = leBytes 8 1 ++ leBytes 8 1 ++ o.last ++ leBytes 8 0 := by
  unfold fields at h
  split at h
  · rename_i g
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, len⟩, a⟩, b⟩, c⟩ := g
    have z : leBytes 8 0 = List.replicate 8 0 := rfl
    rw [z, ← c, show leBytes 8 1 ++ leBytes 8 1 = entry.take 8 ++ (entry.drop 8).take 8 by rw [a, b]]
    apply List.ext_getElem
    · simp [len]
    · intro i h1 h2
      simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_append,
        List.length_take, List.length_drop, len]
      repeat' split
      all_goals (congr 1 <;> omega)
  · cases h

/-- **The footer's last blockhash is the bank's.** When the opened final tick is the last entry
of the slot's entries, the last blockhash those entries give the bank (`Poh.Gives`, Alpenglow
regime) is the opened one. That the final tick is the slot's last entry is what the block's
component grammar says (`on_entry_batch`: the alpentick is the final component); stating it from
the shreds needs the whole block's entries, not only the opened ones. -/
theorem footer_last {p l : Bytes} {es : List PanZk.Solana.Poh.Entry} {n : UInt64} {o : Opening}
    (g : PanZk.Solana.Poh.Gives .alpenglow p es l n) (h : es.getLast? = some (finalTick o)) :
    l = o.last := by
  rw [g.2.1, PanZk.Solana.Poh.final_getLast p es _ h]
  rfl

/-! ## Known answer

Mainnet slot 473,100,911, shred version 50093: the witness `consensus/research/bank/
footer-473100911.json` that `footer.rs::archived_mainnet_footer` opens, with the bank hash, last
blockhash and parent it expects. -/

private def hexNib (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

private def hexGo : List Char → Bytes
  | a :: b :: r => UInt8.ofNat (16 * hexNib a + hexNib b) :: hexGo r
  | _ => []

private def hex (s : String) : Bytes := hexGo s.toList

private def chunks20 : Nat → Bytes → List Bytes
  | 0, _ => []
  | k + 1, b => b.take 20 :: chunks20 k (b.drop 20)

private def pkt (h b t : String) : Packet := ⟨hex h, hex b, (hex t).take 32, chunks20 6 ((hex t).drop 32)⟩

private def mainnet : Witness where
  fecRoots := ["099202de421b7278be5ec5b129a2028807310c51", "fb3d2be11aa36a265129c8d716a250ab39c86b46",
    "6c57dcf3956f338c220b03f8c1ffcb2096449f0c", "f27dd13f2b6cf4e15a0fc61d67835160509ebe46",
    "cfa397a3157cb2d47b95ca70bb075d5336d3ad87", "c2557461329f80a3a3ad86f4c0b26480926c5a46",
    "056d2400cf4b006b8c59bd67bc5d90fdeacd70d2", "6e5567777e9d96e69460601b3db76e71b6d0215e",
    "3a993dd7effd2dbc75536f7c94e7b311fd9d7c4e", "209e6890945a1ebceedd3b9d73d1936a6e39ae49",
    "eae488105ceda52702191fd54735e34f058e4242", "3e82fe01dac1be5fcd488c6b404a2ad9fc55df49",
    "5b49e4b0ebff32d0f76dd26e4be96e86bc725c76"].map hex
  before := pkt "966ff2321c00000000bf010000adc3a00100000100405800" ""
    "5b49e4b0ebff32d0f76dd26e4be96e86bc725c7623b0e897db0b931f6889b25c7d6001284c23e8d00098d4c837b8f1286a2c1cfb1ead38bff48a73d06b209555026c37ba247bdb30481da3a33956ab6308a1892429c8326a2979aa081d55247cd8d85b749634a5a4a63fe1fd2d68cf7f38179a60ade96659103ecd4e38acf5a593a7d22f7260c9b71d20700036622f6260bcb298e6fb4824"
  first := pkt "966ff2321c00000000c0010000adc3c001000001003f8e02"
    "00000000000000000100002902015a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a284941662066a345144fcbea183a61676176652f342e342e3020287372633a61623932613561643b20666561743a39666435613062352c20636c69656e743a4a69746f4c61627329016ef2321c00000000933d60c9661067557cd120688608f8f6c42735917099e9889276cbcde57718af928fa475cbbde494e86343810ad53fd6a2528ad04e98464e2a0fc0029f9059f86ef565cbf3f6fc26778c449daade242b0e2654c21a47f6480ae7bab13c161952181b6963ca579ad0f904cf3f2ae1fba4a125a5d5a8cb5dd731b80ae8bfb854235700009a02ffd7fe97eff9fdf5b7fbfffdf7feebfbfd6fdedf377ddfbc9366bc37e9cfaffffedb71e9e2bbba650b54ab62d11c80df737ba4c3a17c45ea8c939b76e340ba9c2ec5f71c3afaa08d9d01b43f5befdc7afdf93e0200000167f2321c00000000816e510c8138b1c57a285c9e085b4549ab2b83eceb1a0ccf506ed8bda25523a48ae294afd4d5fc4e321203401ed0fc594ab8763deb80c60af7dd8dcd4e0a5854d385889d7b4519d29e23a8a34afc1f800dd9034340004aca4111c7f502797dec856135deb9386a44d66e75f29fea2595bd5cd5594cc5989e83985de517025e0557009a02ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff7fffffffffffff3e02"
    "9003456dbe1e2eff155f8ba5902ec2fa09373f80fcbe5790c4e5629320ee18caffc2d5239d9ba4f6fdd6fba9ec8f288810eff724ec6882275683babc36edf72faa04913706e83af660d751a8222b091f49c699b8a0ee4608cdac1d9b0e22a31b01cd32a2649dc776c1dab135053b3f09bb8310778f31be53aed2cd5bf859713258633743b67ffffcfe06b248f87f76a0e11884194d9f589d"
  stop := pkt "966ff2321c00000000df010000adc3c001000001007f5800" ""
    "9003456dbe1e2eff155f8ba5902ec2fa09373f80fcbe5790c4e5629320ee18cada8ae8f47cf34ff0795b1f972dae999ccfdd861fa8dd5f6796d16200586c1523e65c746a6366cd5d48c481724d375326697aecc78c6e3f4f0487883ca8635dd60bd5e2a588ac995864a6826c0389437acd54d9285891f259ba3f70260703bfa12fe899b0b67ffffcfe06b248f87f76a0e11884194d9f589d"
  tick := pkt "b66ff2321c00000000e0010000adc3e001000001003f9000"
    "01000000000000000100000000000000c83dac56273f596b4a26ac98af04ed375d835f169615f77e7b308ae3b977815b0000000000000000"
    "a8290b5e33195d364863e28de915436c462f6ad145eac8a2f19eee73c3dd28f138cf40fb04bb2be2e5825e7268d3db5361fcf91bcc9e7d3b3f51cf57a25869636752222aec0837c8df03d89c70741feae52cb0feb37f7d531b78a98b7e1e062cf2af9135e48f4cda4e8dada60b68725417ad6bd22741e45c006aa3be0842e6b8bc043722837174ddcd83b6f2f79acfaca5502b7dce7f9cd6"
  last := pkt "b66ff2321c00000000ff010000adc3e00100000100ff5800" ""
    "a8290b5e33195d364863e28de915436c462f6ad145eac8a2f19eee73c3dd28f1c0feaf219481c64baba32505d60fa705d8995dda87164fcb718ee6f6b10e1dfebdb3ded4e97d9389baf3bf32c4da8b008dc127c30d303dda828fe3e097fcf8f910636d6484928ec0761eefdb4a36e78de3e85f2637cdb996c86e51a3afd1409c1bfbb724837174ddcd83b6f2f79acfaca5502b7dce7f9cd6"
  parentSlot := 473100910
  parent := hex "933d60c9661067557cd120688608f8f6c42735917099e9889276cbcde57718af"

private def mainnetId : Bytes := hex "3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1"

#guard (opens 473100911 50093 mainnetId mainnet).map (fun o => (o.bank, o.last, o.parentSlot, o.parent)) ==
  some (hex "5a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a2849416620",
    hex "c83dac56273f596b4a26ac98af04ed375d835f169615f77e7b308ae3b977815b", 473100910,
    hex "933d60c9661067557cd120688608f8f6c42735917099e9889276cbcde57718af")
#guard (opens 473100912 50093 mainnetId mainnet).isNone
#guard (opens 473100911 50094 mainnetId mainnet).isNone
#guard (opens 473100911 50093 (mainnetId.set 31 0) mainnet).isNone

/-- **Alpenglow with the opening is safe.** `Consensus.alpenglow` with this module's opening
is a safe regime when succession is functional, every table reached has less than a fifth of its
stake faulty with honest voters notarizing one block per slot, and no 20-byte-truncated SHA-256
collision exists (the opening's binding, `binding`). -/
theorem alpenglow_safe {transition : Votor.Schedule → Votor.Schedule → Prop}
    {held : Votor.Schedule × List Votor.Schedule}
    (canonical : Votor.Canonical (Consensus.checks opensTarget transition))
    (safe : ¬ Collision20)
    (discipline : ∀ b, Votor.Chain (Consensus.checks opensTarget transition) held.1 held.2 b →
      ∃ bad : Votor.Voter → Bool, 5 * Votor.weight ((Votor.ranks b).filter bad) < Votor.weight (Votor.ranks b) ∧
        Votor.HonestVotes (Consensus.checks opensTarget transition) b bad) :
    (Consensus.alpenglow opensTarget transition).Safe held :=
  Consensus.alpenglow_safe canonical (binding transition safe) discipline

end Solana.AlpenglowBlock
