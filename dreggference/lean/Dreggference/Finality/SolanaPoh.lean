-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.SolanaChain
import PanZk.Solana.Poh

/-!
# Proof of history in the chain statement

A bank step (`SolanaChain.Step`) takes the block's last blockhash and signature count as given.
Here they are what the slot's entries give (`PanZk.Solana.Poh.Gives`: the entries replay from the
previous bank's last blockhash under the slot's regime, tower ticks or Alpenglow's single closing
tick, the last blockhash is the hash they end at, the signature count is theirs), and the first
slot's entries start from the checkpoint's own last blockhash, opened from its bank hash
(`OpensLast`: the bank hash's inner preimage is `parent ‖ LE64 signatures ‖ last`).

`entries_bind`: two such receipts from one checkpoint, of equal length and the same final bank
hash, whose slots have entries of the same structure, agree at every bank on every entry's hash
and transaction mixin, besides what `SolanaChain.chain_binds` gives; or a SHA-256 collision or a
lattice relation is exhibited. A mixin is the Merkle root of the entry's transaction signatures
(`Poh.hashTransactions`); `Poh.slot_binds_signatures` turns equal mixins into equal signatures
given the per-entry signature counts.

What a receiver still takes from outside: the entries' structure (which entries are ticks, their
hash counts) and the regime of each slot, which the receipt's public statement names.
-/

namespace Dreggference.Finality.SolanaPoh

open SolanaChain (Bytes State Block Checkpoint Chain Opens Collision Relation Same chain_binds
  open_binds inner_binds sha256_length step_hash_length)
open PanZk.Passkey (sha256)
open PanZk.Solana.BankSlab (serialize le64)

set_option autoImplicit false

/-- The last blockhash the bank before block `k` left: `start` for the first. -/
def lastBefore (start : Bytes) (bs : List Block) : Nat → Bytes
  | 0 => start
  | k + 1 => (bs[k]?.map Block.last).getD start

/-- Every bank's last blockhash and signature count are what its slot's entries give, from the
previous bank's last blockhash. -/
def Entries (regime : Nat → PanZk.Solana.Poh.Regime) (entries : Nat → List PanZk.Solana.Poh.Entry) (start : Bytes)
    (bs : List Block) : Prop :=
  ∀ k b, bs[k]? = some b → PanZk.Solana.Poh.Gives (regime k) (lastBefore start bs k) (entries k) b.last b.signatures

/-- The checkpoint opened with its last blockhash: its bank hash is
`SHA-256(SHA-256(parent ‖ LE64 signatures ‖ last) ‖ vector)` for some 32-byte parent. -/
def OpensLast (cp : Checkpoint) (s : State) (last : Bytes) : Prop :=
  s.hash = cp.bank ∧ last.length = 32 ∧ ∃ (parent : Bytes) (sig : UInt64), parent.length = 32 ∧
    cp.bank = sha256 (sha256 (parent ++ le64 sig ++ last) ++ serialize s.raw)

theorem OpensLast.opens {cp : Checkpoint} {s : State} {last : Bytes} (h : OpensLast cp s last) :
    Opens cp s := by
  obtain ⟨hs, _, parent, sig, _, hb⟩ := h
  exact ⟨hs, _, sha256_length _, hb⟩

/-- A chain receipt whose banks' last blockhashes and signature counts are their entries'. -/
def Receipt (cp : Checkpoint) (regime : Nat → PanZk.Solana.Poh.Regime) (entries : Nat → List PanZk.Solana.Poh.Entry)
    (blocks : List Block) (target : Bytes) : Prop :=
  ∃ s0 s last0, OpensLast cp s0 last0 ∧ Chain s0 blocks s ∧ s.hash = target ∧
    Entries regime entries last0 blocks

theorem Receipt.chain {cp : Checkpoint} {regime : Nat → PanZk.Solana.Poh.Regime} {entries : Nat → List PanZk.Solana.Poh.Entry}
    {blocks : List Block} {target : Bytes} (h : Receipt cp regime entries blocks target) :
    SolanaChain.Receipt cp blocks target := by
  obtain ⟨s0, s, _, o, c, t, _⟩ := h
  exact ⟨s0, s, o.opens, c, t⟩

theorem chain_last_length {s t : State} {bs : List Block} (h : Chain s bs t) :
    ∀ b ∈ bs, b.last.length = 32 := by
  induction h with
  | nil => intro b hb; cases hb
  | snoc _ st ih =>
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ih b hb
    · rw [List.mem_singleton.1 hb]; exact st.last

theorem lastBefore_length {start : Bytes} {bs : List Block} (hs : start.length = 32)
    (hb : ∀ b ∈ bs, b.last.length = 32) : ∀ k, (lastBefore start bs k).length = 32
  | 0 => hs
  | k + 1 => by
    simp only [lastBefore]
    cases e : bs[k]? with
    | none => exact hs
    | some b => exact hb b (List.mem_of_getElem? e)

/-- Two openings of one checkpoint open the same last blockhash, or a collision is exhibited. -/
theorem opensLast_binds {cp : Checkpoint} {s s' : State} {l l' : Bytes}
    (o : OpensLast cp s l) (o' : OpensLast cp s' l') : l = l' ∨ Collision := by
  obtain ⟨_, ll, p, sig, pl, hb⟩ := o
  obtain ⟨_, ll', p', sig', pl', hb'⟩ := o'
  rcases open_binds (by rw [sha256_length, sha256_length]) (hb.symm.trans hb') with ⟨inner, _⟩ | c
  · rcases inner_binds (pl.trans pl'.symm) inner with ⟨_, _, e⟩ | c
    · exact .inl e
    · exact .inr c
  · exact .inr c

/-- **The receipt binds every slot's entries.** Two receipts from one checkpoint, of equal
length and the same final bank hash, whose slots' entries have the same structure, agree at
every bank on its table's images, signature count and last blockhash and on every entry's hash
and mixin; or a SHA-256 collision or a lattice relation is exhibited. -/
theorem entries_bind {cp : Checkpoint} {regime regime' : Nat → PanZk.Solana.Poh.Regime}
    {entries entries' : Nat → List PanZk.Solana.Poh.Entry} {bs bs' : List Block} {target : Bytes}
    (left : Receipt cp regime entries bs target) (right : Receipt cp regime' entries' bs' target)
    (len : bs.length = bs'.length)
    (shape : ∀ k, k < bs.length → PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.SameShape (entries k) (entries' k)) :
    (∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' →
        Same b b' ∧ PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.Agree (entries k) (entries' k)) ∨
      Collision ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.changes b'.changes := by
  obtain ⟨s0, s, l0, o, ch, hs, en⟩ := left
  obtain ⟨s0', s', l0', o', ch', hs', en'⟩ := right
  rcases chain_binds o.opens o'.opens ch ch' len (hs.trans hs'.symm) with ⟨_, same⟩ | c | rel
  · rcases opensLast_binds o o' with e0 | c
    · subst e0
      have before : ∀ k, k < bs.length → lastBefore l0 bs k = lastBefore l0 bs' k := by
        intro k hk
        cases k with
        | zero => rfl
        | succ k =>
          simp only [lastBefore]
          obtain ⟨b, hb⟩ : ∃ b, bs[k]? = some b := ⟨bs[k], List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨b', hb'⟩ : ∃ b', bs'[k]? = some b' := ⟨bs'[k], List.getElem?_eq_getElem (by omega)⟩
          rw [hb, hb', Option.map_some, Option.map_some, Option.getD_some, Option.getD_some,
            (same k b b' hb hb').2.2]
      have plen := lastBefore_length o.2.1 (chain_last_length ch)
      by_cases all : ∀ k, k < bs.length → PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.Agree (entries k) (entries' k)
      · refine .inl fun k b b' hb hb' => ⟨same k b b' hb hb', all k ?_⟩
        exact (List.getElem?_eq_some_iff.1 hb).1
      · apply Classical.byContradiction
        intro none
        apply all
        intro k hk
        obtain ⟨b, hb⟩ : ∃ b, bs[k]? = some b := ⟨bs[k], List.getElem?_eq_getElem hk⟩
        obtain ⟨b', hb'⟩ : ∃ b', bs'[k]? = some b' := ⟨bs'[k], List.getElem?_eq_getElem (by omega)⟩
        have g := en k b hb
        have g' := en' k b' hb'
        rw [← before k hk, ← (same k b b' hb hb').2.2] at g'
        rcases PanZk.Solana.Poh.slot_binds (plen k) g g' (shape k hk) with a | c
        · exact a
        · exact absurd (.inr (.inl c)) none
    · exact .inr (.inl c)
  · exact .inr (.inl c)
  · exact .inr (.inr rel)

end Dreggference.Finality.SolanaPoh
