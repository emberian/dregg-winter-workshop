import PanZk.Bushel.Modality
import PanZk.Layerless.SpineTransition

/-! # `PanZk.Bushel.SpineBridge` — ordered bushel receipts as spine turn envelopes

A `Receipt` of an ordered bushel run publishes a nullifier and a commitment, both
`Dsig.Digest50`. A spine `TurnEnvelope` carries nullifiers and commitments of the same type, so
`receiptEnvelope?` places receipts into an envelope with no conversion of any digest.

* `receiptEnvelope?_some`: the envelope's `nfs` / `cms` are exactly the receipts' nullifiers and
  commitments, in order, and the envelope is defined only when the receipts fill the bucket.
* `receiptEnvelope?_silhouette`: what an observer sees of such an envelope is `(bucket, k, k, era)`,
  independent of the receipts' digests and deltas.
* `spineStep_carries_receipts`: an accepted spine block containing the envelope inserts every
  receipt nullifier (as its 400-bit key) into the block's nullifier batch, appends every receipt
  commitment to the TCT, and verified the turn at its era-pinned fee.
* `spineStep_receipts_fresh_or_collision`: every receipt nullifier of such a block was fresh
  against the spent set and in range, or the sorted-gap Merkle hash has an explicit collision.
* `spineStep_carries_trace`: for receipts produced by `BushelSpec.trace`, the run's net deltas are
  `receiptDeltas rs` and each receipt nullifier is the state commitment `H (n + i, sᵢ)` that the
  spine inserted.
-/

namespace PanZk.Bushel

set_option autoImplicit false

open PanZk.Zkvm.SortedGapNft (MTree PartitionsDomain TailEmpty MerkleCollision)
open PanZk.Layerless.Spine (EnvelopeBucket TurnEnvelope SpineParams NecessityState SpineBlock
  spineStep spineStep_some spineStep_turns_verified spineStep_nf_fresh_or_collision blockNfs
  blockCms eraTag pinned envelopeFee mem_blockNfs_of_eternal_noCut mem_blockCms_of_noCut)

/-- The envelope carrying receipts `rs` in bucket `b` at era tag `era` with turn proof digest
`proof`. It exists exactly when `rs` fills the bucket. -/
def receiptEnvelope? (b : EnvelopeBucket) (era : UInt8) (proof : Dsig.Digest50)
    (rs : List Receipt) : Option TurnEnvelope :=
  if rs.length = b.k then
    some { nfs := (rs.map Receipt.nullifier).toArray
           cms := (rs.map Receipt.commitment).toArray
           eraIdx := era
           bucket := b
           proofDigest := proof }
  else none

section Envelope

variable {b : EnvelopeBucket} {era : UInt8} {proof : Dsig.Digest50} {rs : List Receipt}
  {t : TurnEnvelope}

theorem receiptEnvelope?_some (h : receiptEnvelope? b era proof rs = some t) :
    rs.length = b.k ∧ t.nfs.toList = rs.map Receipt.nullifier ∧
      t.cms.toList = rs.map Receipt.commitment ∧ t.bucket = b ∧ t.eraIdx = era ∧
      t.proofDigest = proof := by
  unfold receiptEnvelope? at h
  split at h
  · rename_i hk
    cases h
    exact ⟨hk, by simp, by simp, rfl, rfl, rfl⟩
  · cases h

theorem receiptEnvelope?_sizes (h : receiptEnvelope? b era proof rs = some t) :
    t.nfs.size = b.k ∧ t.cms.size = b.k := by
  obtain ⟨hk, hn, hc, _⟩ := receiptEnvelope?_some h
  refine ⟨?_, ?_⟩
  · rw [← Array.length_toList, hn, List.length_map, hk]
  · rw [← Array.length_toList, hc, List.length_map, hk]

theorem receiptEnvelope?_wellShaped (h : receiptEnvelope? b era proof rs = some t) :
    t.wellShaped = true := by
  obtain ⟨hn, hc⟩ := receiptEnvelope?_sizes h
  obtain ⟨_, _, _, hb, _⟩ := receiptEnvelope?_some h
  simp [TurnEnvelope.wellShaped, hn, hc, hb]

theorem receiptEnvelope?_eternal (h : receiptEnvelope? b era proof rs = some t) :
    t.expiryEra = none := by
  unfold receiptEnvelope? at h
  split at h
  · cases h; rfl
  · cases h

/-- **The silhouette of an eternal receipt envelope is `(bucket, k, k, era, none)`**, whatever the
receipts' digests and deltas. -/
theorem receiptEnvelope?_silhouette (h : receiptEnvelope? b era proof rs = some t) :
    t.silhouette = (b, b.k, b.k, era, none) := by
  obtain ⟨hn, hc⟩ := receiptEnvelope?_sizes h
  obtain ⟨_, _, _, hb, he, _⟩ := receiptEnvelope?_some h
  have het := receiptEnvelope?_eternal h
  simp [TurnEnvelope.silhouette, hn, hc, hb, he, het]

theorem receiptEnvelope?_exists_mem (h : receiptEnvelope? b era proof rs = some t) :
    ∃ r, r ∈ rs := by
  cases rs with
  | nil =>
    have hk := (receiptEnvelope?_some h).1
    cases b <;> simp [EnvelopeBucket.k] at hk
  | cons r _ => exact ⟨r, List.mem_cons_self⟩

end Envelope

/-- **An accepted spine block carries the receipts of each receipt envelope it contains** (when no
intra-batch ephemeral cut-elimination link cancels those receipt slots). The turn was verified at
the era-pinned fee under the era tag of the pre-state, every receipt nullifier is a key of the
block's nullifier batch, and every receipt commitment is appended to the TCT. -/
theorem spineStep_carries_receipts {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (hstep : spineStep P s blk = some s') (hnoCut : blk.ephemeralLinks = [])
    {t : TurnEnvelope} (ht : t ∈ blk.turns)
    {b : EnvelopeBucket} {era : UInt8} {proof : Dsig.Digest50} {rs : List Receipt}
    (he : receiptEnvelope? b era proof rs = some t) :
    era = eraTag s ∧ P.verifyTurn (pinned s).1 (envelopeFee P s t) t = true ∧
      (∀ r ∈ rs, r.nullifier.toNat ∈ blockNfs blk) ∧
      (∀ r ∈ rs, r.commitment ∈ blockCms blk) ∧
      s'.tctRoot = P.tctAppend s.tctRoot (blockCms blk) := by
  obtain ⟨_, hn, hc, _, hera, _⟩ := receiptEnvelope?_some he
  have het := receiptEnvelope?_eternal he
  obtain ⟨_, hE, hv⟩ := spineStep_turns_verified hstep t ht
  refine ⟨hera.symm.trans hE, hv, ?_, ?_, ?_⟩
  · intro r hr
    exact mem_blockNfs_of_eternal_noCut ht het hnoCut (hn ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro r hr
    exact mem_blockCms_of_noCut ht hnoCut (hc ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
  · rw [(spineStep_some hstep).2]
    rfl

/-- **Receipt nullifiers are fresh, or the nullifier tree hash collides.** Under the hypotheses of
`spineStep_nf_fresh_or_collision` for the pre-state tree `T` and spent set `spent`, every receipt
nullifier of an envelope in an accepted block is in `(0, MAX)` and not in `spent`, or an explicit
`MerkleCollision` is returned. -/
def spineStep_receipts_fresh_or_collision {P : SpineParams} {s s' : NecessityState}
    {blk : SpineBlock} (hstep : spineStep P s blk = some s') (hnoCut : blk.ephemeralLinks = [])
    {t : TurnEnvelope} (ht : t ∈ blk.turns)
    {b : EnvelopeBucket} {era : UInt8} {proof : Dsig.Digest50}
    {rs : List Receipt} (he : receiptEnvelope? b era proof rs = some t)
    (T : MTree P.depth) (spent : List Nat)
    (hroot : T.root P.HLeaf P.HNode = s.nftRoot) (hbound : s.nftNextFree.toNat ≤ 2 ^ P.depth)
    (hpart : PartitionsDomain P.MAX (T.activeLeaves s.nftNextFree.toNat) spent)
    (htail : TailEmpty T s.nftNextFree.toNat) :
    PLift (∀ r ∈ rs, 0 < r.nullifier.toNat ∧ r.nullifier.toNat < P.MAX ∧
        r.nullifier.toNat ∉ spent) ⊕ MerkleCollision P.HLeaf P.HNode :=
  have hmem := (spineStep_carries_receipts hstep hnoCut ht he).2.2.1
  have hne : blockNfs blk ≠ [] := by
    obtain ⟨r, hr⟩ := receiptEnvelope?_exists_mem he
    exact List.ne_nil_of_mem (hmem r hr)
  match spineStep_nf_fresh_or_collision hstep hne T spent hroot hbound hpart htail with
  | .inl v => .inl ⟨fun r hr => v.freshAndBounded _ (hmem r hr)⟩
  | .inr c => .inr c

/-- **An ordered bushel run, end to end into the spine.** If `rs` are the receipts of
`B.trace H dom p n s₀ os` and they ride in an envelope of an accepted spine block, then the run's
net deltas are `receiptDeltas rs`, and the `i`-th receipt's nullifier is the commitment
`H (n + i, sᵢ)` of the run's `i`-th state, inserted by the spine as a nullifier key. -/
theorem spineStep_carries_trace {B : BushelSpec} {H : Nat × B.State → Dsig.Digest50}
    {dom : OrderingDomain} {p : B.Params} {os : List B.Call} {n : Nat} {s₀ s₁ : B.State}
    {rs : List Receipt} (htr : B.trace H dom p n s₀ os = some (rs, s₁))
    {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (hstep : spineStep P s blk = some s') (hnoCut : blk.ephemeralLinks = [])
    {t : TurnEnvelope} (ht : t ∈ blk.turns)
    {b : EnvelopeBucket} {era : UInt8} {proof : Dsig.Digest50}
    (he : receiptEnvelope? b era proof rs = some t) :
    B.run p s₀ os = some (s₁, BushelSpec.receiptDeltas rs) ∧
      ∀ (i : Nat) (r : Receipt), rs[i]? = some r →
        ∃ si, r.nullifier = H (n + i, si) ∧ (H (n + i, si)).toNat ∈ blockNfs blk := by
  refine ⟨BushelSpec.trace_run H dom p os n s₀ s₁ rs htr, fun i r hr => ?_⟩
  obtain ⟨si, _, hsi⟩ := BushelSpec.trace_nullifier H dom p os n s₀ s₁ rs htr i r hr
  refine ⟨si, hsi, ?_⟩
  rw [← hsi]
  exact (spineStep_carries_receipts hstep hnoCut ht he).2.2.1 r (List.mem_of_getElem? hr)

end PanZk.Bushel
