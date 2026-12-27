-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.AlpenglowBlock
import Solana.Chain
import PanZk.Solana.PohSlab

/-!
# Proof of history in the chain statement

A bank step (`Chain.Step`) takes the block's last blockhash and signature count as given.
Here they are what the slot's entries give (`PanZk.Solana.Poh.Gives`: the entries replay from the
previous bank's last blockhash under the slot's regime, tower ticks or Alpenglow's single closing
tick, the last blockhash is the hash they end at, the signature count is theirs), and the first
slot's entries start from the checkpoint's own last blockhash, opened from its bank hash
(`OpensLast`: the bank hash's inner preimage is `parent ‖ LE64 signatures ‖ last`).

`entries_bind`: two such receipts from one checkpoint, of equal length and the same final bank
hash, whose slots have entries of the same structure, agree at every bank on every entry's hash
and transaction mixin, besides what `Chain.chain_binds` gives; or a SHA-256 collision or a
lattice relation is exhibited. A mixin is the Merkle root of the entry's transaction signatures
(`PanZk.Solana.Poh.hashTransactions`); `PanZk.Solana.Poh.slot_binds_signatures` turns equal mixins into equal signatures
given the per-entry signature counts.

What a receiver still takes from outside: the entries' structure (which entries are ticks, their
hash counts) and the regime of each slot, which the receipt's public statement names.
-/

namespace Solana.PohChain

open Chain (Bytes State Block Checkpoint Chain Opens OpensWith Relation Same chain_binds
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
`SHA-256(SHA-256(parent ‖ LE64 signatures ‖ last) ‖ vector)` for the 32-byte `parent` and `sig`. -/
def OpensLast (cp : Checkpoint) (parent : Bytes) (sig : UInt64) (s : State) (last : Bytes) : Prop :=
  s.hash = cp.bank ∧ last.length = 32 ∧ parent.length = 32 ∧
    cp.bank = sha256 (sha256 (parent ++ le64 sig ++ last) ++ serialize s.raw)

theorem OpensLast.opensWith {cp : Checkpoint} {parent : Bytes} {sig : UInt64} {s : State}
    {last : Bytes} (h : OpensLast cp parent sig s last) :
    OpensWith cp (sha256 (parent ++ le64 sig ++ last)) s :=
  ⟨h.1, sha256_length _, h.2.2.2⟩

theorem OpensLast.opens {cp : Checkpoint} {parent : Bytes} {sig : UInt64} {s : State}
    {last : Bytes} (h : OpensLast cp parent sig s last) :
    Opens cp s := h.opensWith.opens

/-- The two SHA-256 inputs hashed when opening a checkpoint with its last blockhash. -/
def opensLastInputs (parent : Bytes) (sig : UInt64) (last : Bytes) (s : State) : List Bytes :=
  [parent ++ le64 sig ++ last, sha256 (parent ++ le64 sig ++ last) ++ serialize s.raw]

/-- Every SHA-256 input hashed across the PoH entries of `bs` starting from `last0`. -/
def pohInputs (entries : Nat → List PanZk.Solana.Poh.Entry) (last0 : Bytes) (bs : List Block) :
    List Bytes :=
  (List.range bs.length).flatMap fun k =>
    PanZk.Solana.Poh.chainInputs (lastBefore last0 bs k) (entries k)

/-- Every SHA-256 input hashed by a PoH chain receipt. -/
def receiptInputs (entries : Nat → List PanZk.Solana.Poh.Entry) (parent : Bytes) (sig : UInt64)
    (last0 : Bytes) (s0 : State) (bs : List Block) : List Bytes :=
  opensLastInputs parent sig last0 s0 ++ Chain.chainInputs s0 bs ++ pohInputs entries last0 bs

/-- A chain receipt whose banks' last blockhashes and signature counts are their entries'. -/
def Receipt (cp : Checkpoint) (regime : Nat → PanZk.Solana.Poh.Regime)
    (entries : Nat → List PanZk.Solana.Poh.Entry) (parent : Bytes) (sig : UInt64)
    (last0 : Bytes) (s0 : State) (blocks : List Block) (target : Bytes) : Prop :=
  ∃ s, OpensLast cp parent sig s0 last0 ∧ Chain s0 blocks s ∧ s.hash = target ∧
    Entries regime entries last0 blocks

theorem Receipt.chain {cp : Checkpoint} {regime : Nat → PanZk.Solana.Poh.Regime}
    {entries : Nat → List PanZk.Solana.Poh.Entry} {parent : Bytes} {sig : UInt64}
    {last0 : Bytes} {s0 : State} {blocks : List Block} {target : Bytes}
    (h : Receipt cp regime entries parent sig last0 s0 blocks target) :
    Chain.Receipt cp blocks target := by
  obtain ⟨s, o, c, t, _⟩ := h
  exact ⟨s0, s, o.opens, c, t⟩

/-! ## Replay from a held checkpoint -/

open PanZk.Solana.BankSlab (bankHash Raw)

/-- Open the checkpoint itself, including the inner preimage needed to
authenticate the first entry's start. -/
def checkLast (cp : Checkpoint) (parent : Bytes) (sig : UInt64) (raw : Raw) (last : Bytes) : Bool :=
  parent.length == 32 && last.length == 32 && bankHash parent sig last raw == cp.bank

theorem opensLast_of_check {cp : Checkpoint} {parent last : Bytes} {sig : UInt64} {raw : Raw}
    (ok : checkLast cp parent sig raw last = true) :
    OpensLast cp parent sig ⟨cp.bank, raw⟩ last := by
  simp only [checkLast, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨rfl, ok.1.2, ok.1.1, ok.2.symm⟩

/-- Replay data indexed by position in the bank list. Only positions in range
are read. Each group contains the public inputs of one entry's segments. -/
structure Replay where
  parent : Bytes
  sig : UInt64
  last : Bytes
  raw : Raw
  blocks : List Block
  regime : Nat → PanZk.Solana.Poh.Regime
  entries : Nat → List PanZk.Solana.Poh.Entry
  groups : Nat → List (List PanZk.Solana.PohSlab.Receipt)

def Replay.start (r : Replay) (cp : Checkpoint) : State := ⟨cp.bank, r.raw⟩

/-- Check each bank's shape and public PoH fields, then compare the hash
obtained by applying the tables to the opened vector with the target. -/
def Replay.check (r : Replay) (cp : Checkpoint) (target : Bytes) : Bool :=
  checkLast cp r.parent r.sig r.raw r.last &&
  r.blocks.all (fun b => Bank.shape (Chain.delta b.changes) && b.last.length == 32) &&
  (List.range r.blocks.length).all (fun k =>
    match r.blocks[k]? with
    | none => false
    | some b => PanZk.Solana.PohSlab.checkSlot (r.regime k) (lastBefore r.last r.blocks k)
        (r.entries k) (r.groups k) b.last b.signatures) &&
  (Chain.chainState (r.start cp) r.blocks).hash == target

theorem chain_of_tables (s : State) (bs : List Block)
    (ok : bs.all (fun b => Bank.shape (Chain.delta b.changes) && b.last.length == 32) = true) :
    Chain s bs (Chain.chainState s bs) := by
  induction bs generalizing s with
  | nil => exact .nil _
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ok
    have first : Chain s [b] (Chain.stepState s b) :=
      .snoc (.nil s) ⟨ok.1.1, ok.1.2, rfl, rfl⟩
    exact Chain.chain_append first (ih _ ok.2)

/-- The segment proof system supplies traces on the compared public inputs.
No hash link between proofs or between banks is supplied by the prover. -/
theorem Replay.receipt {r : Replay} {cp : Checkpoint} {target : Bytes}
    (trace : Nat → PanZk.Solana.PohSlab.Receipt → Nat → BitVec 64)
    (sat : ∀ k, k < r.blocks.length → ∀ x ∈ (r.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace k x))
    (ok : r.check cp target = true) :
    Receipt cp r.regime r.entries r.parent r.sig r.last (r.start cp) r.blocks target := by
  simp only [Replay.check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨opened, tables⟩, slots⟩, tip⟩ := ok
  refine ⟨_, opensLast_of_check opened, chain_of_tables _ _ tables, tip, ?_⟩
  intro k b hb
  have hk := (List.getElem?_eq_some_iff.1 hb).1
  have slot := List.all_eq_true.1 slots k (List.mem_range.2 hk)
  rw [hb] at slot
  exact PanZk.Solana.PohSlab.gives_of_checkSlot (trace k) (sat k hk) slot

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

/-- Two openings of one checkpoint open the same last blockhash, or two SHA-256 inputs hashed for
them collide. -/
theorem opensLast_binds {cp : Checkpoint} {p p' : Bytes} {sig sig' : UInt64} {s s' : State}
    {l l' : Bytes} (o : OpensLast cp p sig s l) (o' : OpensLast cp p' sig' s' l') :
    l = l' ∨ Dsig.CollisionIn sha256 (opensLastInputs p sig l s ++ opensLastInputs p' sig' l' s') := by
  obtain ⟨_, _, pl, hb⟩ := o
  obtain ⟨_, _, pl', hb'⟩ := o'
  rcases open_binds (by rw [sha256_length, sha256_length]) (hb.symm.trans hb') with ⟨inner, _⟩ | c
  · rcases inner_binds (pl.trans pl'.symm) inner with ⟨_, _, e⟩ | c
    · exact .inl e
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact List.mem_append_left _ (by simp [opensLastInputs])
      · exact List.mem_append_right _ (by simp [opensLastInputs])
  · refine .inr (c.mono fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact List.mem_append_left _ (by simp [opensLastInputs])
    · exact List.mem_append_right _ (by simp [opensLastInputs])

/-- **The receipt binds every slot's entries.** Two receipts from one checkpoint, of equal
length and the same final bank hash, whose slots' entries have the same structure, agree at
every bank on its table's images, signature count and last blockhash and on every entry's hash
and mixin; or two SHA-256 inputs hashed by the two receipts collide, or a lattice relation is
exhibited. -/
theorem entries_bind {cp : Checkpoint} {regime regime' : Nat → PanZk.Solana.Poh.Regime}
    {entries entries' : Nat → List PanZk.Solana.Poh.Entry}
    {parent parent' : Bytes} {sig sig' : UInt64} {last0 last0' : Bytes} {s0 s0' : State}
    {bs bs' : List Block} {target : Bytes}
    (left : Receipt cp regime entries parent sig last0 s0 bs target)
    (right : Receipt cp regime' entries' parent' sig' last0' s0' bs' target)
    (len : bs.length = bs'.length)
    (shape : ∀ k, k < bs.length → PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.SameShape (entries k) (entries' k)) :
    (∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' →
        Same b b' ∧ PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.Agree (entries k) (entries' k)) ∨
      Dsig.CollisionIn sha256
        (receiptInputs entries parent sig last0 s0 bs ++
          receiptInputs entries' parent' sig' last0' s0' bs') ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.changes b'.changes := by
  obtain ⟨s, o, ch, hs, en⟩ := left
  obtain ⟨s', o', ch', hs', en'⟩ := right
  rcases chain_binds o.opensWith o'.opensWith ch ch' len (hs.trans hs'.symm) with ⟨_, same⟩ | c | rel
  · rcases opensLast_binds o o' with e0 | c
    · subst e0
      have before : ∀ k, k < bs.length → lastBefore last0 bs k = lastBefore last0 bs' k := by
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
        have hbef := before k hk
        rw [← hbef, ← (same k b b' hb hb').2.2] at g'
        rcases PanZk.Solana.Poh.slot_binds (plen k) g g' (shape k hk) with a | c
        · exact a
        · refine absurd (.inr (.inl (c.mono fun q hq => ?_))) none
          rcases List.mem_append.1 hq with hq | hq
          · exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hq⟩))
          · exact List.mem_append_right _ (List.mem_append_right _
              (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), hbef ▸ hq⟩))
    · refine .inr (.inl (c.mono fun q hq => ?_))
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hq))
  · refine .inr (.inl (c.mono fun q hq => ?_))
    simp only [Chain.receiptInputs] at hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [opensLastInputs])))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by simp [opensLastInputs])))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hq))
  · exact .inr (.inr rel)

/-- Compare checked receipts at the same checkpoint and target. Compare the
per-entry layout, since a signature total does not determine a Merkle shape. -/
theorem checked_entries_bind {cp : Checkpoint} {target : Bytes} {r r' : Replay}
    (trace trace' : Nat → PanZk.Solana.PohSlab.Receipt → Nat → BitVec 64)
    (sat : ∀ k, k < r.blocks.length → ∀ x ∈ (r.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace k x))
    (sat' : ∀ k, k < r'.blocks.length → ∀ x ∈ (r'.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace' k x))
    (left : r.check cp target = true) (right : r'.check cp target = true)
    (len : r.blocks.length = r'.blocks.length)
    (layout : (List.range r.blocks.length).all (fun k =>
      (r.entries k).map PanZk.Solana.Poh.Entry.counts == (r'.entries k).map PanZk.Solana.Poh.Entry.counts) = true) :
    (∀ (k : Nat) (b b' : Block), r.blocks[k]? = some b → r'.blocks[k]? = some b' →
      Same b b' ∧ PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.Agree (r.entries k) (r'.entries k) ∧
        (PanZk.Solana.Poh.Pointwise PanZk.Solana.Poh.AgreeSigs (r.entries k) (r'.entries k) ∨
          Dsig.CollisionIn sha256 ((r.entries k).flatMap PanZk.Solana.Poh.entrySigInputs ++
            (r'.entries k).flatMap PanZk.Solana.Poh.entrySigInputs))) ∨
    Dsig.CollisionIn sha256
      (receiptInputs r.entries r.parent r.sig r.last (r.start cp) r.blocks ++
        receiptInputs r'.entries r'.parent r'.sig r'.last (r'.start cp) r'.blocks) ∨
    ∃ k : Nat, ∃ b b' : Block, r.blocks[k]? = some b ∧ r'.blocks[k]? = some b' ∧
      Relation b.changes b'.changes := by
    have counts (k : Nat) (hk : k < r.blocks.length) :=
      PanZk.Solana.Poh.counts_of_check (List.all_eq_true.1 layout k (List.mem_range.2 hk))
    refine (entries_bind (Replay.receipt trace sat left) (Replay.receipt trace' sat' right) len
      (fun k hk => PanZk.Solana.Poh.pointwise_shape (counts k hk))).imp ?_ id
    intro agree k b b' hb hb'
    obtain ⟨same, entries⟩ := agree k b b' hb hb'
    exact ⟨same, entries, PanZk.Solana.Poh.pointwise_sigs (counts k (List.getElem?_eq_some_iff.1 hb).1) entries⟩

/-! ## The same chain under a certificate at its tip -/

open Votor (Schedule Certificate Footer Target Voter ranks weight)
open AlpenglowBlock (Witness opensTargetIn)
open Consensus (StakeReplay alpenglow)

/-- Keep the computed footer and BLS checks. Across epoch boundaries compare
the candidate table with the receiver's independently authenticated replay. -/
def replayChecks (db : StakeReplay) (w : Witness) : Votor.Checks :=
  { AlpenglowBlock.runChecks w with transition := db.check }

def Replay.inner (r : Replay) : Bytes := sha256 (r.parent ++ le64 r.sig ++ r.last)

theorem Replay.finalized {db : StakeReplay} {ws : List Witness} {w : Witness} (hw : w ∈ ws)
    {held : Schedule × List Schedule} {c : Certificate} {f : Footer} {t : Target}
    (received : Votor.receive (replayChecks db w) held.1 held.2 c f = some t)
    {r : Replay} {cp : Checkpoint} (trace : Nat → PanZk.Solana.PohSlab.Receipt → Nat → BitVec 64)
    (sat : ∀ k, k < r.blocks.length → ∀ x ∈ (r.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace k x))
    (ok : r.check cp (PanZk.Passkey.beBytes 32 t.bank) = true) :
    Consensus.Finalized (alpenglow (opensTargetIn ws) (fun a b => db.check a b = true))
      held cp r.inner (r.start cp) r.blocks (c, f) t.slot := by
  obtain ⟨s, op, chain, tip, _⟩ := Replay.receipt trace sat ok
  refine ⟨_, ⟨t, Votor.receive_mono (h := replayChecks db w) ?_ ?_ ?_ received, rfl, rfl⟩,
    op.opensWith, s, chain, tip⟩
  · intro _ _ _ good
    exact good
  · intro x _ opened
    simp only [replayChecks, AlpenglowBlock.runChecks, AlpenglowBlock.target,
      beq_iff_eq, Option.map_eq_some_iff] at opened
    obtain ⟨o, ho, e⟩ := opened
    simp only [Consensus.checks, decide_eq_true_eq]
    exact ⟨w, hw, o, ho, by rw [← e], by rw [← e], by rw [← e]⟩
  · intro a b h
    simp only [Consensus.checks, decide_eq_true_eq]
    exact h

/-- Two accepted receipts at the same slot bind their bank tables. Keep the
footer binding event on precisely the witnesses under comparison, and the
stake and voting discipline for the two received certificates. -/
theorem finalized_replays_bind {db : StakeReplay} {w w' : Witness}
    {held : Schedule × List Schedule} {c c' : Certificate} {f f' : Footer} {t t' : Target}
    (received : Votor.receive (replayChecks db w) held.1 held.2 c f = some t)
    (received' : Votor.receive (replayChecks db w') held.1 held.2 c' f' = some t')
    (slot : t.slot = t'.slot)
    (safe : ¬ Dsig.CollisionIn AlpenglowBlock.sha20 ([w, w'].flatMap AlpenglowBlock.witnessInputs))
    (discipline : ∀ b, Votor.Chain
      (Consensus.checks (opensTargetIn [w, w']) (fun a b => db.check a b = true)) held.1 held.2 b →
      ∃ bad : Voter → Bool, 5 * weight ((ranks b).filter bad) < weight (ranks b) ∧
        Votor.HonestVotes (Consensus.checks (opensTargetIn [w, w']) (fun a b => db.check a b = true))
          b bad (c.signatures ++ c'.signatures))
    {r r' : Replay} {cp : Checkpoint} (trace trace' : Nat → PanZk.Solana.PohSlab.Receipt → Nat → BitVec 64)
    (sat : ∀ k, k < r.blocks.length → ∀ x ∈ (r.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace k x))
    (sat' : ∀ k, k < r'.blocks.length → ∀ x ∈ (r'.groups k).flatten,
      (PanZk.Solana.PohSlab.segCircuit x.c x.mix).Sat x.pubIo (trace' k x))
    (ok : r.check cp (PanZk.Passkey.beBytes 32 t.bank) = true)
    (ok' : r'.check cp (PanZk.Passkey.beBytes 32 t'.bank) = true)
    (len : r.blocks.length = r'.blocks.length) :
    (∀ (k : Nat) (b b' : Block), r.blocks[k]? = some b → r'.blocks[k]? = some b' →
      Chain.delta b.changes = Chain.delta b'.changes) ∨
    Dsig.CollisionIn sha256 (Chain.receiptInputs r.inner (r.start cp) r.blocks ++
      Chain.receiptInputs r'.inner (r'.start cp) r'.blocks) ∨
    ∃ k : Nat, ∃ b b' : Block, r.blocks[k]? = some b ∧ r'.blocks[k]? = some b' ∧
      Relation b.changes b'.changes := by
  have left := Replay.finalized (db := db) (r := r) (held := held) (ws := [w, w']) List.mem_cons_self received trace sat ok
  have right := Replay.finalized (db := db) (r := r') (held := held) (ws := [w, w'])
    (List.mem_cons_of_mem _ List.mem_cons_self) received' trace' sat' ok'
  rw [slot] at left
  exact Consensus.finalized_binds
    (AlpenglowBlock.alpenglow_safe (held := held) (e := (c, f)) (e' := (c', f'))
      (db.canonical _) safe discipline) left right len

end Solana.PohChain
