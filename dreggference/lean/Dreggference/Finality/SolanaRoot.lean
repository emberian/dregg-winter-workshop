-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.SolanaChain
import PanZk.Solana.Blake3Tree

/-!
# Chains of Solana banks over BLAKE3 root outputs

A bank step that hashes an account image by a tree opening (`PanZk.Solana.Blake3.Tree`: the
changed chunks, the parents above them and the root, the rest given by chaining values) does not
hold the image. What it establishes about each live image is a `Root`: the account's address,
the image's length and its BLAKE3 root output, of which the lattice hash is a function
(`L`, `L_rootOf`). This module is `SolanaChain` with root records in place of images.

* `Step`, `Chain`: a bank and a chain of banks over root records; the table's shape is what the
  binding needs (`Shape`: keys strictly increasing on each side, no record both removed and
  added).
* `chain_binds`: two such chains of equal length from openings of one checkpoint ending at one
  bank hash agree at every bank on the records removed and added, the signature count and the
  last blockhash, or a SHA-256 collision or a lattice relation between root records is exhibited.
* `step_of_step`, `chain_of_chain`: a chain over images is one over their root records
  (`rootOf`), or a BLAKE3 compression collision is exhibited (two distinct images of one length
  with one root output: `Blake3.rootOutput_binds`).
* `chain_binds_images`: so a chain over root records ending where a chain over images ends removes
  and adds the root records of exactly that chain's images at every bank, up to a SHA-256
  collision, a lattice relation or a BLAKE3 compression collision. With
  `Blake3.Tree.root_binds`, a tree opening whose root output is one of those records opens that
  image: its closed chaining values are the image's subtrees' and its chunks are the image's
  chunks, or a BLAKE3 compression collision is exhibited.
-/

namespace Dreggference.Finality.SolanaRoot

open SignedDifference (LatticeOn DeltaOn Canonical)
open PanZk.Solana.BankSlab (Raw bankHash)
open SolanaChain (Bytes State Checkpoint Opens Collision rawInt open_binds inner_binds sha256_length)
open PanZk.Solana.Blake3 (Output rootOutput)

set_option autoImplicit false

/-- What a bank step with tree openings establishes about one live account image: its address,
its length and its BLAKE3 root output. -/
structure Root where
  key : Bytes
  len : Nat
  out : Output
  deriving DecidableEq

/-- The root record of an image. -/
def rootOf (img : Bytes) : Root := ⟨Bank.key img, img.length, rootOutput img⟩

/-- The Accounts Lattice Hash of a root record (SIMD-0215). -/
def L : LatticeOn Root := fun r i => r.out.lat i

theorem L_rootOf (img : Bytes) : L (rootOf img) = SolanaChain.L img := rfl

/-- Keys strictly increasing on each side, and no record both removed and added. -/
def Shape (d : DeltaOn Root) : Prop :=
  d.pre.Pairwise (fun a b => a.key < b.key) ∧ d.post.Pairwise (fun a b => a.key < b.key) ∧
    ∀ x ∈ d.post, x ∉ d.pre

theorem canonical {d : DeltaOn Root} (h : Shape d) : Canonical d (Bank.size d) := by
  have nd {xs : List Root} (o : xs.Pairwise (fun a b => a.key < b.key)) : xs.Nodup :=
    o.imp (by intro a b lt eq; subst b; exact List.lt_irrefl _ lt)
  exact ⟨nd h.2.1, nd h.1, h.2.2, Nat.le_max_right .., Nat.le_max_left ..⟩

/-- What one bank adds to its parent: the signature count, the last blockhash and the root
records it removes and adds. -/
structure Block where
  signatures : UInt64
  last : Bytes
  delta : DeltaOn Root

/-- Add the new records' lattice hashes and subtract the old ones', modulo `2^16`. -/
def advance (r : Raw) (d : DeltaOn Root) : Raw := fun i =>
  ⟨(SignedDifference.advance (rawInt r) d L i).toNat, by unfold SignedDifference.advance; omega⟩

theorem advance_int (r : Raw) (d : DeltaOn Root) :
    rawInt (advance r d) = SignedDifference.advance (rawInt r) d L := by
  funext i
  simp only [rawInt, advance]
  unfold SignedDifference.advance
  omega

structure Step (p : State) (b : Block) (c : State) : Prop where
  shape : Shape b.delta
  last : b.last.length = 32
  raw : c.raw = advance p.raw b.delta
  hash : c.hash = bankHash p.hash b.signatures b.last c.raw

/-- Banks in order; the last step is outermost. -/
inductive Chain : State → List Block → State → Prop
  | nil (s : State) : Chain s [] s
  | snoc {s m t : State} {bs : List Block} {b : Block} :
      Chain s bs m → Step m b t → Chain s (bs ++ [b]) t

def Same (b b' : Block) : Prop :=
  b.delta = b'.delta ∧ b.signatures = b'.signatures ∧ b.last = b'.last

/-- An explicit short lattice relation between the root records of two tables. -/
def Relation (d d' : DeltaOn Root) : Prop :=
  Bank.RelationFound L d d' (Bank.size d) (Bank.size d')

theorem step_hash_length {p c : State} {b : Block} (h : Step p b c) : c.hash.length = 32 := by
  rw [h.hash, bankHash, sha256_length]

theorem chain_hash_length {cp : Checkpoint} {s t : State} {bs : List Block} (h : Chain s bs t)
    (o : Opens cp s) : t.hash.length = 32 := by
  cases h with
  | nil => rw [o.1]; obtain ⟨_, i, _, hb⟩ := o; rw [hb, sha256_length]
  | snoc _ st => exact step_hash_length st

/-- **A chain receipt over root records binds every bank's records.** Two chains of equal length
from openings of the same checkpoint that end at the same bank hash agree on the final vector
and, at every bank, on the root records it removes and adds, its signature count and its last
blockhash, unless a SHA-256 collision or a lattice relation between the two tables' root records
at some bank is exhibited. -/
theorem chain_binds {cp : Checkpoint} {s0 s0' s s' : State} {bs bs' : List Block}
    (o : Opens cp s0) (o' : Opens cp s0') (hc : Chain s0 bs s) (hc' : Chain s0' bs' s')
    (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (s.raw = s'.raw ∧ ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' → Same b b') ∨
      Collision ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.delta b'.delta := by
  induction hc generalizing bs' s' with
  | nil =>
    cases hc' with
    | nil =>
      obtain ⟨_, inner, il, hi⟩ := o
      obtain ⟨_, inner', il', hi'⟩ := o'
      rcases open_binds (il.trans il'.symm) (hi.symm.trans hi') with ⟨_, r⟩ | c
      · exact .inl ⟨r, fun k b _ hb => by simp at hb⟩
      · exact .inr (.inl c)
    | snoc _ _ => simp at len
  | @snoc m t bs b pre step ih =>
    cases hc' with
    | nil => simp at len
    | @snoc m' t' bs'' b' pre' step' =>
      have len' : bs.length = bs''.length := by simpa using len
      rw [step.hash, step'.hash, bankHash, bankHash] at eq
      rcases open_binds (by rw [sha256_length, sha256_length]) eq with ⟨inner, raw⟩ | c
      · have mlen : m.hash.length = m'.hash.length := by
          rw [chain_hash_length pre o, chain_hash_length pre' o']
        rcases inner_binds mlen inner with ⟨hp, hsig, hlast⟩ | c
        · rcases ih pre' len' hp with ⟨mr, earlier⟩ | c | ⟨k, x, y, hx, hy, rel⟩
          · have adv : SignedDifference.advance (rawInt m.raw) b.delta L =
                SignedDifference.advance (rawInt m.raw) b'.delta L := by
              rw [← advance_int, ← advance_int, ← step.raw, mr, ← step'.raw, raw]
            rcases Bank.exact_or_relation_by Root.key (canonical step.shape) (canonical step'.shape)
              step.shape.1 step.shape.2.1 step'.shape.1 step'.shape.2.1 _ L adv with d | rel
            · refine .inl ⟨raw, fun k x y hx hy => ?_⟩
              by_cases last : k = bs.length
              · subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hx
                rw [len'] at hy
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hy
                subst hx hy
                exact ⟨d, hsig, hlast⟩
              · have lt : k < bs.length := by
                  have := (List.getElem?_eq_some_iff.1 hx).1
                  simp at this; omega
                rw [List.getElem?_append_left lt] at hx
                rw [List.getElem?_append_left (len' ▸ lt)] at hy
                exact earlier k x y hx hy
            · exact .inr (.inr ⟨bs.length, b, b', by simp, by rw [len']; simp, rel⟩)
          · exact .inr (.inl c)
          · have lt : k < bs.length := by
              have := (List.getElem?_eq_some_iff.1 hx).1; omega
            refine .inr (.inr ⟨k, x, y, ?_, ?_, rel⟩)
            · rw [List.getElem?_append_left lt]; exact hx
            · rw [List.getElem?_append_left (len' ▸ lt)]; exact hy
        · exact .inr (.inl c)
      · exact .inr (.inl c)

/-! ## Chains over images are chains over their root records -/

/-- The root records of a table of images. -/
def rdelta (d : SignedDifference.Delta) : DeltaOn Root := ⟨d.post.map rootOf, d.pre.map rootOf⟩

def block (b : SolanaChain.Block) : Block := ⟨b.signatures, b.last, rdelta (SolanaChain.delta b.changes)⟩

theorem advance_rdelta (r : Raw) (d : SignedDifference.Delta) :
    SignedDifference.advance (rawInt r) (rdelta d) L = SignedDifference.advance (rawInt r) d SolanaChain.L := by
  funext i
  simp only [SignedDifference.advance, SignedDifference.net, SignedDifference.sum, rdelta, List.map_map]
  rfl

/-- **A bank over images is a bank over their root records**, unless two distinct images of one
length with one root output give a BLAKE3 compression collision. -/
theorem step_of_step {p c : State} {b : SolanaChain.Block} (h : SolanaChain.Step p b c) :
    Step p (block b) c ∨ PanZk.Solana.Blake3.Collision := by
  by_cases col : PanZk.Solana.Blake3.Collision
  · exact .inr col
  · obtain ⟨_, pre, post⟩ := Bank.canonical h.shape
    have cw := (Bank.canonical h.shape).1
    refine .inl ⟨⟨List.pairwise_map.2 pre, List.pairwise_map.2 post, ?_⟩, h.last, ?_, h.hash⟩
    · intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx'
      simp only [rootOf, Root.mk.injEq] at e
      rcases PanZk.Solana.Blake3.rootOutput_binds e.2.1 e.2.2 with same | c
      · subst same; exact cw.noCancellation y ha hy
      · exact col c
    · funext i
      rw [h.raw]
      apply Fin.ext
      simp only [SolanaChain.advance, advance, block, advance_rdelta]

/-- A chain over images is a chain over their root records, or a BLAKE3 compression collision
is exhibited. -/
theorem chain_of_chain {s t : State} {bs : List SolanaChain.Block} (h : SolanaChain.Chain s bs t) :
    Chain s (bs.map block) t ∨ PanZk.Solana.Blake3.Collision := by
  induction h with
  | nil => exact .inl (.nil _)
  | snoc _ st ih =>
    rcases ih with ch | c
    · rcases step_of_step st with st' | c
      · rw [List.map_append]; exact .inl (.snoc ch st')
      · exact .inr c
    · exact .inr c

/-- **A chain over root records ending where a chain over images ends.** From openings of one
checkpoint, of equal length and ending at one bank hash: at every bank the records removed and
added are the root records of the images the chain over images removes and adds, with the same
signature count and last blockhash, or a SHA-256 collision, a lattice relation between root
records at some bank, or a BLAKE3 compression collision is exhibited. -/
theorem chain_binds_images {cp : Checkpoint} {s0 s0' s s' : State} {bs : List Block}
    {bs' : List SolanaChain.Block} (o : Opens cp s0) (o' : Opens cp s0') (hc : Chain s0 bs s)
    (hc' : SolanaChain.Chain s0' bs' s') (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (∀ (k : Nat) (b : Block) (b' : SolanaChain.Block), bs[k]? = some b → bs'[k]? = some b' →
        Same b (block b')) ∨
      Collision ∨
      (∃ k : Nat, ∃ b : Block, ∃ b' : SolanaChain.Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧
        Relation b.delta (block b').delta) ∨
      PanZk.Solana.Blake3.Collision := by
  rcases chain_of_chain hc' with ch | c
  · rcases chain_binds o o' hc ch (by simpa using len) eq with ⟨_, all⟩ | c | ⟨k, x, y, hx, hy, rel⟩
    · exact .inl fun k b b' hb hb' => all k b (block b') hb (by simp [hb'])
    · exact .inr (.inl c)
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact .inr (.inr (.inl ⟨k, x, y', hx, hy', rel⟩))
  · exact .inr (.inr (.inr c))

end Dreggference.Finality.SolanaRoot
