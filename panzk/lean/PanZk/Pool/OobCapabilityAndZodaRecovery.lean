-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.NoteLedger
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Out-of-Band `DRGPOOL5` Capability Notes & Proof-Bound Stage-0 ZODA Delta Recovery

Maturing `PendingNote` (`Aurora.Protocol.Pool5`) and `stateDiffSubcube`
(`Aurora.Proof.ZodaStateDiffDa`) directly onto `DRGPOOL5` (`PanZk.Pool.Pool5Spend`,
`PanZk.Pool.NoteLedger`):

1. **Out-of-Band Payment Capabilities (`LiberatedNoteCap`):**
   - One immutable capability canonicalization `capId cm leafIdx expiryBatch claimKey reclaimKey`
     (`124 B`, 1 `TurboSHAKE256` block) binds the `DRGPOOL5` note commitment (`asset`, `amount`,
     `owner`, `appTag`, `salt`), exact tree index `leafIdx`, `expiryBatch`, `claimKey`, and
     `reclaimKey`.
   - `registerOobCap` enforces `OobCapLedger.Valid`: capabilities are registered strictly at note
     creation (never retroactively altering an already-committed note's nullifier namespace, and
     never allowing two distinct `unifiedSpendTag` namespaces on one `(cm, leafIdx)`), with
     `cap.unifiedSpendTag = capSpendTag spendSecret cap.digest cap.leafIdx`.
   - Recipient OOB URI claim, sender post-expiry timeout-reclaim, and `JoinSplit` spends of a
     capability note all derive the **identical** `116 B` single-block nullifier
     `unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx scope` (independent of role,
     with zero on-chain encrypted memo), while non-capability `JoinSplit` spends strictly enforce
     `sp.nullifier = note5Nullifier sp.skSpend sp.note.cm sp.leafIdx ledger.scope`.
   - Both `spendOobCap` and `spendOobJoinSplit` verify the explicit depth-`d` 4-ary `DRGPOOL5`
     Merkle opening `verifyQuadPath d ledger.poolRoot cm leafIdx.toNat merklePath`, so accepted
     transitions directly inherit `spendOobCap_implies_onchain_note` (faerie-gold-free).
   - `oob_expiry_boundary_semantics` proves exact boundary behavior at `expiryBatch - 1`,
     `expiryBatch`, and `expiryBatch + 1` against authenticated `ledger.currentBatch` and refuses
     any conflicting caller-supplied expiry.
   - Three `#tooth` controls: separate role nullifiers (`tooth_oob_separate_nullifiers_allow_double_claim`),
     unchecked non-capability `JoinSplit` nullifiers (`tooth_unchecked_noncap_joinsplit_allows_double_spend`),
     and phantom capabilities absent from `poolRoot` (`tooth_phantom_cap_absent_from_pool_refused`).

2. **Proof-Bound Compact Binary Stage-0 ZODA Delta & 24-Word Seed Recovery (`ProofBoundNoteDelta`):**
   - Strictly per-batch delta (`seq`, `epoch`, `reserve0`, `reserve1`, `pre/post` roots,
     `newCommitments`, `newNullifiers`, `pendingClears`, and fixed-size key-private
     `SeedRecoveryEntry` records `cm || leafIdx || seedRecoveryTag || kemCiphertext`).
   - `applyNoteDelta` enforces strict monotonic batch sequence (`delta.seq.toNat = s.seq + 1`),
     non-decreasing epoch (`s.epoch ≤ delta.epoch.toNat`), and pre/post pool & nullifier roots
     (`applyNoteDelta_rejects_seq_and_epoch_violations` refuses same-seq, stale, skipped, epoch
     regression, and no-op replay).
   - `deltaSubcube` & `readDeltaSubcube` pack and unpack the canonical binary subcube with exact
     round-trip `readDeltaSubcube_exact`.
   - `recoveryDeltaDigest_binds_delta` & `delta_reorder_duplicate_truncate_or_splice_breaks_digest`
     prove collision-resistant binding of every ordered delta field and seed-recovery ciphertext.
   - `delta_fold_reconstructs_full_pool_and_seed_notes` proves cacheless 24-word-seed-only
     recovery of 100% of unspent notes + exact `PoolState` across certified batches `[0..k]`.
   - `malformed_recovery_record_does_not_block_honest_notes` proves adversarial sender-chosen
     recovery records never poison or block unrelated honest notes.
   - `#tooth tooth_recovery_record_tamper_or_omission` proves omitting or modifying any
     `SeedRecoveryEntry` breaks `recoveryDeltaDigest` (modulo `Collide Q`), whereas an unproved
     pool-only digest leaves it undetected.
-/

namespace PanZk.Pool.OobCapabilityAndZodaRecovery

open PanZk.Pool.PoolSpend (hash32Lo emptyLeaf Pool QuadStep StepWF pathRoot pathIdx)
open PanZk.Pool.Pool5Spend (note5Tag nf5Tag pk5Tag own5Tag pkPrf5 ownerRoot5 note5Words note5Commit
  note5Nullifier pool5Depth pool5Root QuadMemberAt PathsCollide SlotResolved slotResolved_of_member)
open PanZk.Pool.NoteLedger (Word Asked Collide Note leavesOf)

set_option autoImplicit false

/-! ## Domain Tags (Single-Block `TurboSHAKE256`, `0x1F`, `≤ 135 B`) -/

/-- `"DRGCAP/ID/v1"` (`12 B`): `12 + 8 * 14 = 124 B ≤ 135 B`. -/
def capIdTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x41, 0x50, 0x2F, 0x49, 0x44, 0x2F, 0x76, 0x31]

/-- `"DRGCAP/CLM/v1"` (`13 B`): `13 + 64 = 77 B ≤ 135 B`. -/
def capClaimTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x41, 0x50, 0x2F, 0x43, 0x4C, 0x4D, 0x2F, 0x76, 0x31]

/-- `"DRGCAP/RCL/v1"` (`13 B`): `13 + 64 = 77 B ≤ 135 B`. -/
def capReclaimTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x41, 0x50, 0x2F, 0x52, 0x43, 0x4C, 0x2F, 0x76, 0x31]

/-- `"DRGCAP/TAG/v1"` (`13 B`): `13 + 72 = 85 B ≤ 135 B`. -/
def capSpendTagDomain : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x41, 0x50, 0x2F, 0x54, 0x41, 0x47, 0x2F, 0x76, 0x31]

/-- `"DRGCAP/NF/v1"` (`12 B`): `12 + 104 = 116 B ≤ 135 B`. -/
def capNfTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x41, 0x50, 0x2F, 0x4E, 0x46, 0x2F, 0x76, 0x31]

/-- `"DRGDLT/HD/v2"` (`12 B`): `12 + 88 = 100 B ≤ 135 B`. -/
def deltaInitTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x4C, 0x54, 0x2F, 0x48, 0x44, 0x2F, 0x76, 0x32]

/-- `"DRGDLT/S0/v2"` (`12 B`): `12 + 8 = 20 B ≤ 135 B`. -/
def deltaSeedTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x4C, 0x54, 0x2F, 0x53, 0x30, 0x2F, 0x76, 0x32]

/-- `"DRGDLT/WD/v2"` (`12 B`): `12 + 40 = 52 B ≤ 135 B`. -/
def deltaWordTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x4C, 0x54, 0x2F, 0x57, 0x44, 0x2F, 0x76, 0x32]

/-- `"DRGDLB2"` (`7 B`): `7 + 128 = 135 B` exact (1 `Keccak-p[1600, 12]` rate block). -/
def deltaBindTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x4C, 0x42, 0x32]

/-- `"DRGNFACC/v2"` (`11 B`): `11 + 72 = 83 B ≤ 135 B`. -/
def nfAccTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4E, 0x46, 0x41, 0x43, 0x43, 0x2F, 0x76, 0x32]

/-- All capability, delta, and `DRGPOOL5` domain tags are pairwise distinct. -/
theorem oob_and_delta_tags_pairwise_distinct :
    ([note5Tag, nf5Tag, pk5Tag, own5Tag, PanZk.Pool.PoolSpend.nodeTag,
      capIdTag, capClaimTag, capReclaimTag, capSpendTagDomain, capNfTag,
      deltaInitTag, deltaSeedTag, deltaWordTag, deltaBindTag, nfAccTag]).Nodup := by
  decide

/-- Exact single-block (`≤ 135 B`) byte budgets for every capability and delta hash primitive. -/
theorem single_block_byte_budgets :
    capIdTag.length + 8 * 14 = 124 ∧
    capClaimTag.length + 8 * 8 = 77 ∧
    capReclaimTag.length + 8 * 8 = 77 ∧
    capSpendTagDomain.length + 8 * 9 = 85 ∧
    capNfTag.length + 8 * 13 = 116 ∧
    deltaInitTag.length + 8 * 11 = 100 ∧
    deltaSeedTag.length + 8 * 1 = 20 ∧
    deltaWordTag.length + 8 * 5 = 52 ∧
    deltaBindTag.length + 8 * 16 = 135 ∧
    nfAccTag.length + 8 * 9 = 83 := by
  decide

/-! ## Part 1: Out-of-Band `DRGPOOL5` Capability Notes (`LiberatedNoteCap`) -/

/-- Executable boolean verifier for a single 4-ary Merkle step well-formedness. -/
def stepWfBool (s : QuadStep) : Bool :=
  decide (s.1 < 4) && decide (s.2.1.length = 4) &&
  decide (s.2.2.1.length = 4) && decide (s.2.2.2.length = 4)

/-- Executable boolean verifier for a depth-`d` 4-ary `DRGPOOL5` Merkle opening at `idx`. -/
def verifyQuadPath (d : Nat) (root leaf : List Word) (idx : Nat) (ps : List QuadStep) : Bool :=
  decide (ps.length = d) && ps.all stepWfBool &&
  decide (pathRoot ps leaf = root) && decide (pathIdx ps 0 = idx)

theorem verifyQuadPath_components {d : Nat} {root leaf : List Word} {idx : Nat}
    {ps : List QuadStep} (h : verifyQuadPath d root leaf idx ps = true) :
    ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps leaf = root ∧ pathIdx ps 0 = idx := by
  simp only [verifyQuadPath, stepWfBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hwf⟩, hroot⟩, hidx⟩ := h
  refine ⟨hlen, fun s hs => ?_, hroot, hidx⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hwf s hs
  exact ⟨h1, h2, h3, h4⟩

theorem verifyQuadPath_implies_member {d : Nat} {root leaf : List Word} {idx : Nat}
    {ps : List QuadStep} (h : verifyQuadPath d root leaf idx ps = true) :
    QuadMemberAt d root leaf idx :=
  ⟨ps, verifyQuadPath_components h⟩

/-- Recipient capability preimage lock (`77 B`, 1 block). -/
def capClaimLock (cm preimage : List Word) : List Word :=
  hash32Lo capClaimTag (cm ++ preimage)

/-- Sender timeout-reclaim preimage lock (`77 B`, 1 block). -/
def capReclaimLock (cm preimage : List Word) : List Word :=
  hash32Lo capReclaimTag (cm ++ preimage)

/-- Immutable canonicalization of a liberated capability (`124 B`, 1 block): commits to the
    `DRGPOOL5` note commitment (`asset`, `amount`, `owner`, `appTag`, `salt`), exact tree slot
    `leafIdx`, `expiryBatch`, `claimKey`, and `reclaimKey`. -/
def capId (cm : List Word) (leafIdx expiryBatch : Word)
    (claimKey reclaimKey : List Word) : List Word :=
  hash32Lo capIdTag (cm ++ [leafIdx, expiryBatch] ++ claimKey ++ reclaimKey)

/-- Single immutable spend tag derived from `(spendSecret, capId, leafIdx)` (`85 B`, 1 block).
    No spend role, witness salt, timeout path, or caller-controlled option enters this hash. -/
def capSpendTag (spendSecret capDigest : List Word) (leafIdx : Word) : List Word :=
  hash32Lo capSpendTagDomain (spendSecret ++ capDigest ++ [leafIdx])

/-- Single deterministic deployment-scoped nullifier (`116 B`, 1 block) shared identically by
    recipient OOB claim, sender post-expiry reclaim, and `JoinSplit` spends. -/
def unifiedCapNullifier (capDigest spendTag : List Word) (leafIdx : Word) (scope : List Word) :
    List Word :=
  hash32Lo capNfTag (capDigest ++ spendTag ++ [leafIdx] ++ scope)

/-- An out-of-band `DRGPOOL5` payment capability. Contains zero encrypted memo: recipient claim
    and sender timeout-reclaim operate purely on capability preimages and the unified spend tag. -/
structure LiberatedNoteCap where
  cm : List Word
  leafIdx : Word
  claimKey : List Word
  reclaimKey : List Word
  expiryBatch : Word
  unifiedSpendTag : List Word
  deriving DecidableEq

/-- Canonical capability digest of `cap`. -/
def LiberatedNoteCap.digest (c : LiberatedNoteCap) : List Word :=
  capId c.cm c.leafIdx c.expiryBatch c.claimKey c.reclaimKey

structure LiberatedNoteCap.Shaped (c : LiberatedNoteCap) : Prop where
  cm : c.cm.length = 4
  claimKey : c.claimKey.length = 4
  reclaimKey : c.reclaimKey.length = 4
  unifiedSpendTag : c.unifiedSpendTag.length = 4

/-- Authenticated capability construction invariant: the stored `claimKey` and `unifiedSpendTag`
    are deterministically derived from one 4-word `spendSecret` and the immutable `cap.digest`. -/
def LiberatedNoteCap.Authentic (c : LiberatedNoteCap) : Prop :=
  ∃ spendSecret : List Word,
    spendSecret.length = 4 ∧
    c.claimKey = capClaimLock c.cm spendSecret ∧
    c.unifiedSpendTag = capSpendTag spendSecret c.digest c.leafIdx

/-- Canonical constructor for an authentic `LiberatedNoteCap`. -/
def LiberatedNoteCap.mkAuthentic (cm : List Word) (leafIdx expiryBatch : Word)
    (spendSecret reclaimKey : List Word) : LiberatedNoteCap :=
  let ck := capClaimLock cm spendSecret
  let cid := capId cm leafIdx expiryBatch ck reclaimKey
  let stag := capSpendTag spendSecret cid leafIdx
  ⟨cm, leafIdx, ck, reclaimKey, expiryBatch, stag⟩

theorem mkAuthentic_authentic (cm : List Word) (leafIdx expiryBatch : Word)
    (spendSecret reclaimKey : List Word) (hsk : spendSecret.length = 4) :
    (LiberatedNoteCap.mkAuthentic cm leafIdx expiryBatch spendSecret reclaimKey).Authentic :=
  ⟨spendSecret, hsk, rfl, rfl⟩

/-- **Immutable Parameter Sensitivity (`capId_and_spendTag_bind_all_params`):**
    Two shaped `(note, leafIdx, expiryBatch, claimKey, reclaimKey, spendSecret, scope)` tuples
    producing the same `unifiedCapNullifier` MUST agree on every single immutable parameter
    (`note.asset`, `note.amount`, `note.owner`, `note.tag`, `note.salt`, `leafIdx`, `expiryBatch`,
    `claimKey`, `reclaimKey`, `spendSecret`, `scope`), or exhibit a `TurboSHAKE256` collision
    in `Q`. -/
theorem capId_and_spendTag_bind_all_params {Q : Asked}
    {n₁ n₂ : Note} {idx₁ idx₂ exp₁ exp₂ : Word}
    {ck₁ ck₂ rk₁ rk₂ sk₁ sk₂ sc₁ sc₂ : List Word}
    (hn₁ : n₁.Shaped) (hn₂ : n₂.Shaped)
    (hck₁ : ck₁.length = 4) (hck₂ : ck₂.length = 4)
    (hrk₁ : rk₁.length = 4) (hrk₂ : rk₂.length = 4)
    (hsk₁ : sk₁.length = 4) (hsk₂ : sk₂.length = 4)
    (hsc₁ : sc₁.length = 4) (hsc₂ : sc₂.length = 4)
    (qn₁ : Q note5Tag n₁.block) (qn₂ : Q note5Tag n₂.block)
    (qi₁ : Q capIdTag (n₁.cm ++ [idx₁, exp₁] ++ ck₁ ++ rk₁))
    (qi₂ : Q capIdTag (n₂.cm ++ [idx₂, exp₂] ++ ck₂ ++ rk₂))
    (qt₁ : Q capSpendTagDomain (sk₁ ++ capId n₁.cm idx₁ exp₁ ck₁ rk₁ ++ [idx₁]))
    (qt₂ : Q capSpendTagDomain (sk₂ ++ capId n₂.cm idx₂ exp₂ ck₂ rk₂ ++ [idx₂]))
    (qnf₁ : Q capNfTag (capId n₁.cm idx₁ exp₁ ck₁ rk₁ ++
      capSpendTag sk₁ (capId n₁.cm idx₁ exp₁ ck₁ rk₁) idx₁ ++ [idx₁] ++ sc₁))
    (qnf₂ : Q capNfTag (capId n₂.cm idx₂ exp₂ ck₂ rk₂ ++
      capSpendTag sk₂ (capId n₂.cm idx₂ exp₂ ck₂ rk₂) idx₂ ++ [idx₂] ++ sc₂))
    (heq : unifiedCapNullifier (capId n₁.cm idx₁ exp₁ ck₁ rk₁)
             (capSpendTag sk₁ (capId n₁.cm idx₁ exp₁ ck₁ rk₁) idx₁) idx₁ sc₁ =
           unifiedCapNullifier (capId n₂.cm idx₂ exp₂ ck₂ rk₂)
             (capSpendTag sk₂ (capId n₂.cm idx₂ exp₂ ck₂ rk₂) idx₂) idx₂ sc₂) :
    (n₁ = n₂ ∧ idx₁ = idx₂ ∧ exp₁ = exp₂ ∧ ck₁ = ck₂ ∧ rk₁ = rk₂ ∧ sk₁ = sk₂ ∧ sc₁ = sc₂) ∨
    Collide Q := by
  have hIdLen₁ : (capId n₁.cm idx₁ exp₁ ck₁ rk₁).length = 4 := rfl
  have hIdLen₂ : (capId n₂.cm idx₂ exp₂ ck₂ rk₂).length = 4 := rfl
  have hTagLen₁ : (capSpendTag sk₁ (capId n₁.cm idx₁ exp₁ ck₁ rk₁) idx₁).length = 4 := rfl
  have hTagLen₂ : (capSpendTag sk₂ (capId n₂.cm idx₂ exp₂ ck₂ rk₂) idx₂).length = 4 := rfl
  rcases Collide.or qnf₁ qnf₂ heq with eqNfBlk | col
  · obtain ⟨eqNfPre, eqSc⟩ := List.append_inj' eqNfBlk (hsc₁.trans hsc₂.symm)
    obtain ⟨eqIdTag, eqIdxList⟩ := List.append_inj eqNfPre (by
      simp only [List.length_append, hIdLen₁, hIdLen₂, hTagLen₁, hTagLen₂])
    obtain ⟨eqId, eqTag⟩ := List.append_inj eqIdTag (hIdLen₁.trans hIdLen₂.symm)
    simp only [List.cons.injEq, and_true] at eqIdxList
    subst eqSc eqIdxList
    rcases Collide.or qt₁ qt₂ eqTag with eqTagBlk | col
    · obtain ⟨eqSkId, _⟩ := List.append_inj eqTagBlk (by
        simp only [List.length_append, hsk₁, hsk₂, hIdLen₁, hIdLen₂])
      obtain ⟨eqSk, _⟩ := List.append_inj eqSkId (hsk₁.trans hsk₂.symm)
      subst eqSk
      rcases Collide.or qi₁ qi₂ eqId with eqIdBlk | col
      · have hCmLen₁ : n₁.cm.length = 4 := rfl
        have hCmLen₂ : n₂.cm.length = 4 := rfl
        obtain ⟨eqPre3, eqRk⟩ := List.append_inj' eqIdBlk (hrk₁.trans hrk₂.symm)
        obtain ⟨eqPre2, eqCk⟩ := List.append_inj' eqPre3 (hck₁.trans hck₂.symm)
        obtain ⟨eqCm, eqIdxExp⟩ := List.append_inj eqPre2 (hCmLen₁.trans hCmLen₂.symm)
        simp only [List.cons.injEq, and_true] at eqIdxExp
        obtain ⟨_, eqExp⟩ := eqIdxExp
        subst eqRk eqCk eqExp
        rcases Note.cm_inj hn₁ hn₂ qn₁ qn₂ eqCm with rfl | col
        · exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact .inr col
      · exact .inr col
    · exact .inr col
  · exact .inr col

/-- The two out-of-band spend authorizations for a liberated capability note.
    Each carries the caller's asserted `claimedExpiry`, checked strictly against the
    ledger-authenticated `cap.expiryBatch` (never trusted in place of `ledger.currentBatch`). -/
inductive OobClaimPath where
  | recipientClaim (claimPreimage : List Word) (claimedExpiry : Word)
  | senderReclaim (reclaimPreimage : List Word) (claimedExpiry : Word)
  deriving DecidableEq

/-- Path-independent unified nullifier derivation: both recipient claim and sender reclaim derive
    the exact same nullifier from `(cap.digest, cap.unifiedSpendTag, cap.leafIdx, scope)`. -/
def oobCapNullifier (cap : LiberatedNoteCap) (scope : List Word) (_path : OobClaimPath) :
    List Word :=
  unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx scope

/-- Authorization predicate for an out-of-band capability spend against authenticated
    `currentBatch`:
    - Conflicting caller-supplied `claimedExpiry ≠ cap.expiryBatch` is unconditionally rejected.
    - Recipient OOB claim verifies both `capClaimLock` AND `capSpendTag key cap.digest cap.leafIdx = cap.unifiedSpendTag`.
    - Sender timeout-reclaim succeeds strictly when `cap.expiryBatch.toNat ≤ currentBatch`
      (sender becomes eligible AT equality `currentBatch = cap.expiryBatch.toNat` and is refused
      strictly before it, e.g. at `expiryBatch - 1`). -/
def oobClaimAllowed (currentBatch : Nat) (cap : LiberatedNoteCap) : OobClaimPath → Bool
  | .recipientClaim key claimedExp =>
      decide (key.length = 4) &&
      decide (claimedExp = cap.expiryBatch) &&
      decide (capClaimLock cap.cm key = cap.claimKey) &&
      decide (capSpendTag key cap.digest cap.leafIdx = cap.unifiedSpendTag)
  | .senderReclaim key claimedExp =>
      decide (key.length = 4) &&
      decide (claimedExp = cap.expiryBatch) &&
      decide (cap.expiryBatch.toNat ≤ currentBatch) &&
      decide (capReclaimLock cap.cm key = cap.reclaimKey)

/-- Ledger view anchoring the `DRGPOOL5` pool root, deployment scope, authenticated batch height
    `currentBatch`, committed `(cm, leafIdx)` set, spent nullifier set, and active out-of-band
    capabilities indexed uniquely by `(cm, leafIdx)`. -/
structure OobCapLedger where
  poolRoot : List Word
  scope : List Word
  currentBatch : Nat
  committed : List Word × Word → Bool
  spent : List Word → Bool
  pending : List Word × Word → Option LiberatedNoteCap

/-- Ledger validity invariant: every registered capability at `(cm, idx)` matches its key, is
    marked committed, and satisfies `LiberatedNoteCap.Authentic` (its stored `unifiedSpendTag` is
    bound to `cap.digest` and the authorized spending secret). -/
def OobCapLedger.Valid (ledger : OobCapLedger) : Prop :=
  ∀ cm idx cap, ledger.pending (cm, idx) = some cap →
    cap.cm = cm ∧ cap.leafIdx = idx ∧ cap.Shaped ∧ cap.Authentic ∧ ledger.committed (cm, idx) = true

/-- Register a liberated capability strictly at note creation: refuses already-committed slots
    (preventing retroactive nullifier-namespace changes) and refuses duplicate registrations on
    the same `(cm, leafIdx)` (preventing two competing `unifiedSpendTag` namespaces). -/
def registerOobCap (ledger : OobCapLedger) (cm : List Word) (leafIdx expiryBatch : Word)
    (spendSecret reclaimKey : List Word) (newPoolRoot : List Word) : Option OobCapLedger :=
  if decide (cm.length = 4) &&
     decide (spendSecret.length = 4) &&
     decide (reclaimKey.length = 4) &&
     !ledger.committed (cm, leafIdx) &&
     (ledger.pending (cm, leafIdx)).isNone then
    let cap := LiberatedNoteCap.mkAuthentic cm leafIdx expiryBatch spendSecret reclaimKey
    some { ledger with
      poolRoot := newPoolRoot
      committed := fun k => ledger.committed k || decide (k = (cm, leafIdx))
      pending := fun k => if k = (cm, leafIdx) then some cap else ledger.pending k }
  else none

/-- Registration preserves `OobCapLedger.Valid`, refuses retroactive registration on any already
    committed note, and refuses attaching a second `unifiedSpendTag` namespace to `(cm, leafIdx)`. -/
theorem registerOobCap_preserves_valid {ledger ledger' : OobCapLedger}
    {cm : List Word} {leafIdx expiryBatch : Word} {spendSecret reclaimKey newPoolRoot : List Word}
    (hvalid : ledger.Valid)
    (hreg : registerOobCap ledger cm leafIdx expiryBatch spendSecret reclaimKey newPoolRoot = some ledger') :
    ledger'.Valid ∧
    (∀ sk₂ rk₂ exp₂ root₂,
      registerOobCap ledger' cm leafIdx exp₂ sk₂ rk₂ root₂ = none) ∧
    (∀ cm' idx', ledger.committed (cm', idx') = true → ledger'.pending (cm', idx') = ledger.pending (cm', idx')) := by
  unfold registerOobCap at hreg
  split at hreg
  · rename_i hc
    obtain rfl := Option.some.inj hreg
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hcmLen, hskLen⟩, hrkLen⟩, hUncom⟩, _⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · intro c i cap hp
      dsimp only at hp
      split at hp
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain rfl := Option.some.inj hp
        exact ⟨rfl, rfl, ⟨hcmLen, rfl, hrkLen, rfl⟩,
          mkAuthentic_authentic c i expiryBatch spendSecret reclaimKey hskLen, by simp⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hvalid c i cap hp
        exact ⟨h1, h2, h3, h4, by simp [h5]⟩
    · intro sk₂ rk₂ exp₂ root₂
      simp [registerOobCap]
    · intro cm' idx' hcom
      dsimp only
      have hne : (cm', idx') ≠ (cm, leafIdx) := by
        intro e; rw [e, hUncom] at hcom; cases hcom
      rw [ite_eq_right hne]
  · cases hreg

/-- **Authentic Capability Binding on `OobCapLedger.Valid`:**
    Any two authentic capabilities stored in valid ledgers whose `oobCapNullifier`s collide
    (under ANY `OobClaimPath`s `p₁`, `p₂`) MUST have identical `(note, leafIdx, expiryBatch,
    claimKey, reclaimKey, spendSecret, scope)`, or exhibit a `TurboSHAKE256` collision in `Q`. -/
theorem authentic_caps_same_nullifier_binds_params {Q : Asked}
    {l₁ l₂ : OobCapLedger} (hv₁ : l₁.Valid) (hv₂ : l₂.Valid)
    {n₁ n₂ : Note} {idx₁ idx₂ : Word} {cap₁ cap₂ : LiberatedNoteCap}
    {p₁ p₂ : OobClaimPath}
    (hn₁ : n₁.Shaped) (hn₂ : n₂.Shaped)
    (hsc₁ : l₁.scope.length = 4) (hsc₂ : l₂.scope.length = 4)
    (hp₁ : l₁.pending (n₁.cm, idx₁) = some cap₁)
    (hp₂ : l₂.pending (n₂.cm, idx₂) = some cap₂)
    (qn₁ : Q note5Tag n₁.block) (qn₂ : Q note5Tag n₂.block)
    (qi₁ : Q capIdTag (cap₁.cm ++ [cap₁.leafIdx, cap₁.expiryBatch] ++ cap₁.claimKey ++ cap₁.reclaimKey))
    (qi₂ : Q capIdTag (cap₂.cm ++ [cap₂.leafIdx, cap₂.expiryBatch] ++ cap₂.claimKey ++ cap₂.reclaimKey))
    (hqt₁ : ∀ sk, cap₁.unifiedSpendTag = capSpendTag sk cap₁.digest cap₁.leafIdx →
      Q capSpendTagDomain (sk ++ cap₁.digest ++ [cap₁.leafIdx]))
    (hqt₂ : ∀ sk, cap₂.unifiedSpendTag = capSpendTag sk cap₂.digest cap₂.leafIdx →
      Q capSpendTagDomain (sk ++ cap₂.digest ++ [cap₂.leafIdx]))
    (qnf₁ : Q capNfTag (cap₁.digest ++ cap₁.unifiedSpendTag ++ [cap₁.leafIdx] ++ l₁.scope))
    (qnf₂ : Q capNfTag (cap₂.digest ++ cap₂.unifiedSpendTag ++ [cap₂.leafIdx] ++ l₂.scope))
    (heq : oobCapNullifier cap₁ l₁.scope p₁ = oobCapNullifier cap₂ l₂.scope p₂) :
    (n₁ = n₂ ∧ cap₁ = cap₂ ∧ l₁.scope = l₂.scope) ∨ Collide Q := by
  obtain ⟨hcm₁, hidx₁, hsh₁, ⟨sk₁, hsk₁, hck₁, hst₁⟩, _⟩ := hv₁ n₁.cm idx₁ cap₁ hp₁
  obtain ⟨hcm₂, hidx₂, hsh₂, ⟨sk₂, hsk₂, hck₂, hst₂⟩, _⟩ := hv₂ n₂.cm idx₂ cap₂ hp₂
  have hqt₁' := hqt₁ sk₁ hst₁
  have hqt₂' := hqt₂ sk₂ hst₂
  unfold oobCapNullifier at heq
  rw [hst₁, hst₂] at heq
  rw [hst₁] at qnf₁
  rw [hst₂] at qnf₂
  unfold LiberatedNoteCap.digest at heq qnf₁ qnf₂ hqt₁' hqt₂'
  rw [hcm₁, hidx₁] at heq qi₁ qnf₁ hqt₁'
  rw [hcm₂, hidx₂] at heq qi₂ qnf₂ hqt₂'
  rcases capId_and_spendTag_bind_all_params hn₁ hn₂ hsh₁.claimKey hsh₂.claimKey
      hsh₁.reclaimKey hsh₂.reclaimKey hsk₁ hsk₂ hsc₁ hsc₂
      qn₁ qn₂ qi₁ qi₂ hqt₁' hqt₂' qnf₁ qnf₂ heq with
    ⟨en, eidx, eexp, eck, erk, esk, esc⟩ | col
  · left
    refine ⟨en, ?_, esc⟩
    cases cap₁ with
    | mk cm₁ li₁ ck₁ rk₁ ex₁ st₁ =>
      cases cap₂ with
      | mk cm₂ li₂ ck₂ rk₂ ex₂ st₂ =>
        simp only [LiberatedNoteCap.digest] at hcm₁ hcm₂ hidx₁ hidx₂ hst₁ hst₂ eidx eexp eck erk ⊢
        subst en eidx eexp eck erk esk
        subst cm₁ cm₂ li₁ li₂
        rw [hst₁, hst₂]
  · exact .inr col

/-- Execute a recipient OOB URI claim or sender post-expiry timeout-reclaim.
    Verifies depth-`d` 4-ary `DRGPOOL5` Merkle membership of `cm` at `leafIdx` under
    `ledger.poolRoot` directly inside the transition (eliminating phantom/faerie-gold caps). -/
def spendOobCap (d : Nat) (ledger : OobCapLedger) (cm : List Word) (leafIdx : Word)
    (merklePath : List QuadStep) (path : OobClaimPath) : Option OobCapLedger :=
  match ledger.pending (cm, leafIdx) with
  | none => none
  | some cap =>
    let nf := oobCapNullifier cap ledger.scope path
    if decide (cap.cm = cm ∧ cap.leafIdx = leafIdx) &&
       verifyQuadPath d ledger.poolRoot cm leafIdx.toNat merklePath &&
       oobClaimAllowed ledger.currentBatch cap path &&
       !ledger.spent nf then
      some { ledger with spent := fun x => ledger.spent x || decide (x = nf) }
    else none

/-- A `JoinSplit` spend of a `DRGPOOL5` note (whether registered as an OOB capability or a
    standard non-capability note), carrying its explicit depth-`d` 4-ary Merkle opening. -/
structure OobJoinSplitSpend where
  note : Note
  skSpend : List Word
  guardRoot : List Word
  leafIdx : Word
  merklePath : List QuadStep
  claimedExpiry : Word
  nullifier : List Word
  deriving DecidableEq

/-- Nullifier namespace enforcement for `JoinSplit`:
    - For a standard (non-capability) note (`pending = none`), strictly requires the canonical
      `DRGPOOL5` nullifier `note5Nullifier sp.skSpend cm sp.leafIdx ledger.scope`.
    - For a liberated capability (`pending = some cap`), strictly requires the identical
      `unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx ledger.scope`. -/
def oobJoinSplitPendingOk (ledger : OobCapLedger) (sp : OobJoinSplitSpend) : Bool :=
  let cm := sp.note.cm
  match ledger.pending (cm, sp.leafIdx) with
  | none =>
      decide (sp.nullifier = note5Nullifier sp.skSpend cm sp.leafIdx ledger.scope)
  | some cap =>
      decide (cap.cm = cm ∧ cap.leafIdx = sp.leafIdx) &&
      decide (capSpendTag sp.skSpend cap.digest sp.leafIdx = cap.unifiedSpendTag) &&
      oobClaimAllowed ledger.currentBatch cap (.recipientClaim sp.skSpend sp.claimedExpiry) &&
      decide (sp.nullifier = unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx ledger.scope)

/-- Execute a `JoinSplit` spend against `OobCapLedger`, checking ownership, Merkle membership
    against `ledger.poolRoot`, namespace-bound nullifier, and freshness. -/
def spendOobJoinSplit (d : Nat) (ledger : OobCapLedger) (sp : OobJoinSplitSpend) :
    Option OobCapLedger :=
  if decide (sp.skSpend.length = 4) &&
     decide (sp.guardRoot.length = 4) &&
     decide (sp.note.owner = ownerRoot5 (pkPrf5 sp.skSpend) sp.guardRoot) &&
     verifyQuadPath d ledger.poolRoot sp.note.cm sp.leafIdx.toNat sp.merklePath &&
     oobJoinSplitPendingOk ledger sp &&
     !ledger.spent sp.nullifier then
    some { ledger with spent := fun x => ledger.spent x || decide (x = sp.nullifier) }
  else none

/-- Operations on the capability registry. The root at registration and
the batch height are supplied by the enclosing ledger. A claim still
checks membership under that root. -/
inductive CapOp where
  | register (cm : List Word) (idx expiry : Word) (secret reclaim root : List Word)
  | claim (cm : List Word) (idx : Word) (path : List QuadStep) (auth : OobClaimPath)
  | joinSplit (sp : OobJoinSplitSpend)
  | advance (batch : Nat)

def capStep (d : Nat) (l : OobCapLedger) : CapOp → Option OobCapLedger
  | .register cm idx exp sk rk root => registerOobCap l cm idx exp sk rk root
  | .claim cm idx mp auth => spendOobCap d l cm idx mp auth
  | .joinSplit sp => spendOobJoinSplit d l sp
  | .advance b => if l.currentBatch ≤ b then some { l with currentBatch := b } else none

/-- The enclosing pool before capability issuance. Ordinary notes may
already exist, but the registry cannot be seeded with unverified entries. -/
structure CapStart where
  poolRoot : List Word
  scope : List Word
  currentBatch : Nat
  committed : List Word × Word → Bool
  spent : List Word → Bool

def CapStart.ledger (s : CapStart) : OobCapLedger :=
  ⟨s.poolRoot, s.scope, s.currentBatch, s.committed, s.spent, fun _ => none⟩

def replayCaps (d : Nat) (pool : CapStart) (ops : List CapOp) : Option OobCapLedger :=
  ops.foldlM (capStep d) pool.ledger

private theorem capStep_valid {d : Nat} {l l' : OobCapLedger} {op : CapOp}
    (valid : l.Valid) (ok : capStep d l op = some l') : l'.Valid := by
  cases op with
  | register => exact (registerOobCap_preserves_valid valid ok).1
  | claim =>
    simp only [capStep, spendOobCap] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok; exact valid
      · cases ok
  | joinSplit =>
    simp only [capStep, spendOobJoinSplit] at ok
    split at ok
    · cases ok; exact valid
    · cases ok
  | advance =>
    simp only [capStep] at ok
    split at ok
    · cases ok; exact valid
    · cases ok

theorem replayCaps_valid {d : Nat} {pool : CapStart} {l : OobCapLedger} {ops : List CapOp}
    (ok : replayCaps d pool ops = some l) : l.Valid := by
  suffices ∀ (xs : List CapOp) (s : OobCapLedger), s.Valid →
      xs.foldlM (capStep d) s = some l → l.Valid from
    this ops pool.ledger (by intro _ _ _ h; cases h) ok
  intro xs
  induction xs with
  | nil => intro s hv h; cases h; exact hv
  | cons op xs ih =>
    intro s hv h
    change (capStep d s op).bind (fun t => xs.foldlM (capStep d) t) = some l at h
    obtain ⟨t, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih t (capStep_valid hv step) rest

/-- A successful first registration really populates the registry. -/
theorem first_registration {d : Nat} (pool : CapStart) (cm : List Word) (idx exp : Word)
    (sk rk root : List Word) (hc : cm.length = 4) (hs : sk.length = 4) (hr : rk.length = 4)
    (fresh : pool.committed (cm, idx) = false) :
    ∃ l, replayCaps d pool [.register cm idx exp sk rk root] = some l ∧ l.Valid ∧
      l.pending (cm, idx) = some (LiberatedNoteCap.mkAuthentic cm idx exp sk rk) := by
  have existsReg : ∃ l, registerOobCap pool.ledger cm idx exp sk rk root = some l ∧
      l.pending (cm, idx) = some (LiberatedNoteCap.mkAuthentic cm idx exp sk rk) := by
    simp [registerOobCap, CapStart.ledger, hc, hs, hr, fresh]
  obtain ⟨l, step, hp⟩ := existsReg
  have ok : replayCaps d pool [.register cm idx exp sk rk root] = some l := by
    change (registerOobCap pool.ledger cm idx exp sk rk root).bind (fun t => some t) = some l
    rw [step]; rfl
  exact ⟨l, ok, replayCaps_valid ok, hp⟩

/-- **Non-Capability `JoinSplit` Double-Spend Prevention:**
    When `ledger.pending (sp₁.note.cm, sp₁.leafIdx) = none`, two `JoinSplit` spends of the same
    note, spend key, and leaf index MUST derive the identical `note5Nullifier`, so even with
    distinct caller-supplied `sp₁.nullifier` and `sp₂.nullifier`, at most one succeeds. -/
theorem noncap_joinsplit_no_double_spend {d : Nat}
    {ledger ledger' : OobCapLedger} {sp₁ sp₂ : OobJoinSplitSpend} (laterBatch : Nat)
    (hnone : ledger.pending (sp₁.note.cm, sp₁.leafIdx) = none)
    (hnote : sp₁.note = sp₂.note) (hsk : sp₁.skSpend = sp₂.skSpend)
    (hidx : sp₁.leafIdx = sp₂.leafIdx)
    (hSpent : spendOobJoinSplit d ledger sp₁ = some ledger') :
    spendOobJoinSplit d { ledger' with currentBatch := laterBatch } sp₂ = none := by
  unfold spendOobJoinSplit at hSpent ⊢
  split at hSpent
  · rename_i hc
    obtain rfl := Option.some.inj hSpent
    simp only [oobJoinSplitPendingOk, hnone, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hnf₁ : sp₁.nullifier = note5Nullifier sp₁.skSpend sp₁.note.cm sp₁.leafIdx ledger.scope :=
      hc.1.2
    dsimp only
    split
    · rename_i hc₂
      simp only [oobJoinSplitPendingOk, ← hnote, ← hidx, hnone, ← hsk,
        Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not] at hc₂
      exact absurd (hc₂.1.2.trans hnf₁.symm) hc₂.2.2
    · rfl
  · cases hSpent

/-- Weakened `oobJoinSplitPendingOk` that omits the `note5Nullifier` check when `pending = none`. -/
def oobJoinSplitPendingOkUnchecked (ledger : OobCapLedger) (sp : OobJoinSplitSpend) : Bool :=
  let cm := sp.note.cm
  match ledger.pending (cm, sp.leafIdx) with
  | none => true
  | some cap =>
      decide (cap.cm = cm ∧ cap.leafIdx = sp.leafIdx) &&
      decide (capSpendTag sp.skSpend cap.digest sp.leafIdx = cap.unifiedSpendTag) &&
      oobClaimAllowed ledger.currentBatch cap (.recipientClaim sp.skSpend sp.claimedExpiry) &&
      decide (sp.nullifier = unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx ledger.scope)

def spendOobJoinSplitUnchecked (d : Nat) (ledger : OobCapLedger) (sp : OobJoinSplitSpend) :
    Option OobCapLedger :=
  if decide (sp.skSpend.length = 4) &&
     decide (sp.guardRoot.length = 4) &&
     decide (sp.note.owner = ownerRoot5 (pkPrf5 sp.skSpend) sp.guardRoot) &&
     verifyQuadPath d ledger.poolRoot sp.note.cm sp.leafIdx.toNat sp.merklePath &&
     oobJoinSplitPendingOkUnchecked ledger sp &&
     !ledger.spent sp.nullifier then
    some { ledger with spent := fun x => ledger.spent x || decide (x = sp.nullifier) }
  else none

/-- **Control (`#tooth`):** Omitting the `note5Nullifier` binding in the `pending = none` branch
    lets the same note spend twice with two distinct caller-chosen nullifiers `nf₁ ≠ nf₂`, whereas
    `spendOobJoinSplit` unconditionally rejects the second spend. -/
#tooth tooth_unchecked_noncap_joinsplit_allows_double_spend :
    ∀ (d : Nat) (ledger : OobCapLedger) (base : OobJoinSplitSpend) (nf₁ nf₂ : List Word),
      base.skSpend.length = 4 → base.guardRoot.length = 4 →
      base.note.owner = ownerRoot5 (pkPrf5 base.skSpend) base.guardRoot →
      verifyQuadPath d ledger.poolRoot base.note.cm base.leafIdx.toNat base.merklePath = true →
      ledger.pending (base.note.cm, base.leafIdx) = none →
      nf₁ = note5Nullifier base.skSpend base.note.cm base.leafIdx ledger.scope →
      nf₁ ≠ nf₂ →
      ledger.spent nf₁ = false → ledger.spent nf₂ = false →
      (∃ l₁, spendOobJoinSplit d ledger { base with nullifier := nf₁ } = some l₁ ∧
        spendOobJoinSplit d l₁ { base with nullifier := nf₂ } = none) ∧
      (∃ l₁ l₂, spendOobJoinSplitUnchecked d ledger { base with nullifier := nf₁ } = some l₁ ∧
        spendOobJoinSplitUnchecked d l₁ { base with nullifier := nf₂ } = some l₂) := by
  intro d ledger base nf₁ nf₂ hsk hgd hown hpath hnone hnf₁ hne hf₁ hf₂
  have hne' : nf₂ ≠ nf₁ := Ne.symm hne
  constructor
  · have h1 : spendOobJoinSplit d ledger { base with nullifier := nf₁ } =
        some { ledger with spent := fun x => ledger.spent x || decide (x = nf₁) } := by
      simp [spendOobJoinSplit, oobJoinSplitPendingOk, hsk, hgd, hown, hpath, hnone, ← hnf₁, hf₁]
    exact ⟨_, h1, noncap_joinsplit_no_double_spend
      (sp₁ := { base with nullifier := nf₁ }) (sp₂ := { base with nullifier := nf₂ })
      ledger.currentBatch hnone rfl rfl rfl h1⟩
  · have h1 : spendOobJoinSplitUnchecked d ledger { base with nullifier := nf₁ } =
        some { ledger with spent := fun x => ledger.spent x || decide (x = nf₁) } := by
      simp [spendOobJoinSplitUnchecked, oobJoinSplitPendingOkUnchecked, hsk, hgd, hown, hpath, hnone, hf₁]
    have h2 : spendOobJoinSplitUnchecked d
        { ledger with spent := fun x => ledger.spent x || decide (x = nf₁) }
        { base with nullifier := nf₂ } =
        some { ledger with spent := fun x => (ledger.spent x || decide (x = nf₁)) || decide (x = nf₂) } := by
      simp [spendOobJoinSplitUnchecked, oobJoinSplitPendingOkUnchecked, hsk, hgd, hown, hpath, hnone, hf₂, hne']
    exact ⟨_, _, h1, h2⟩

/-- **Unified `spendTag` Mutual Exclusion:**
    Recipient OOB URI claim and sender post-expiry timeout-reclaim derive the identical
    deterministic nullifier `unifiedCapNullifier`, so once either succeeds (with any Merkle path),
    the other is permanently rejected at every future batch `laterBatch` (for any Merkle path). -/
theorem unified_spendTag_mutual_exclusion {d : Nat}
    (ledger ledger' : OobCapLedger) (cm : List Word) (leafIdx : Word)
    (mp₁ mp₂ : List QuadStep) (p₁ p₂ : OobClaimPath) (laterBatch : Nat)
    (hSpent : spendOobCap d ledger cm leafIdx mp₁ p₁ = some ledger') :
    (∀ cap, oobCapNullifier cap ledger.scope p₁ = oobCapNullifier cap ledger.scope p₂) ∧
    spendOobCap d { ledger' with currentBatch := laterBatch } cm leafIdx mp₂ p₂ = none := by
  refine ⟨fun _ => rfl, ?_⟩
  unfold spendOobCap at hSpent ⊢
  cases hp : ledger.pending (cm, leafIdx) with
  | none => rw [hp] at hSpent; cases hSpent
  | some cap =>
    simp only [hp] at hSpent
    split at hSpent
    · cases hSpent
      simp [hp, oobCapNullifier]
    · cases hSpent

/-- A claim after replay consumes a committed, authentic capability.
No later claim path can reuse it, including the other expiry branch. -/
theorem replay_claim {d : Nat} {pool : CapStart} {l l' : OobCapLedger} {ops : List CapOp}
    {cm : List Word} {idx : Word} {mp : List QuadStep} {auth : OobClaimPath}
    (ok : replayCaps d pool ops = some l)
    (spent : spendOobCap d l cm idx mp auth = some l') :
    (∃ cap, l.pending (cm, idx) = some cap ∧ cap.Authentic ∧ l.committed (cm, idx) = true) ∧
    ∀ later mp' auth', spendOobCap d { l' with currentBatch := later } cm idx mp' auth' = none := by
  refine ⟨?_, fun later mp' auth' =>
    (unified_spendTag_mutual_exclusion l l' cm idx mp mp' auth auth' later spent).2⟩
  cases hp : l.pending (cm, idx) with
  | none => simp [spendOobCap, hp] at spent
  | some cap =>
    obtain ⟨_, _, _, bound, committed⟩ := replayCaps_valid ok cm idx cap hp
    exact ⟨cap, rfl, bound, committed⟩

/-- **Exact Expiry Boundary & Conflicting-Expiry Semantics (`oob_expiry_boundary_semantics`):**
    Against authenticated `ledger.currentBatch` (with `0 < cap.expiryBatch.toNat`) and an
    authenticated Merkle path `mp`:
    1. At `expiryBatch - 1`: recipient claim is allowed, sender reclaim is refused.
    2. At `expiryBatch` (equality): both recipient claim and sender reclaim are individually
       eligible, and whichever runs first excludes the other via `unified_spendTag_mutual_exclusion`.
    3. At `expiryBatch + 1`: both remain individually eligible (until one burns the nullifier).
    4. Any conflicting caller-supplied `badExp ≠ cap.expiryBatch` is unconditionally refused on
       both recipient claim and sender reclaim at any batch. -/
theorem oob_expiry_boundary_semantics {d : Nat}
    (ledger : OobCapLedger) (cap : LiberatedNoteCap) (kClaim kReclaim : List Word)
    (mp : List QuadStep) (badExp : Word)
    (hPos : 0 < cap.expiryBatch.toNat)
    (hkC : kClaim.length = 4) (hkR : kReclaim.length = 4)
    (hp : ledger.pending (cap.cm, cap.leafIdx) = some cap)
    (hmp : verifyQuadPath d ledger.poolRoot cap.cm cap.leafIdx.toNat mp = true)
    (hC : capClaimLock cap.cm kClaim = cap.claimKey)
    (hTag : capSpendTag kClaim cap.digest cap.leafIdx = cap.unifiedSpendTag)
    (hR : capReclaimLock cap.cm kReclaim = cap.reclaimKey)
    (hf : ledger.spent (unifiedCapNullifier cap.digest cap.unifiedSpendTag cap.leafIdx ledger.scope) = false)
    (hBad : badExp ≠ cap.expiryBatch) :
    let e := cap.expiryBatch.toNat
    let atBatch (b : Nat) : OobCapLedger := { ledger with currentBatch := b }
    (spendOobCap d (atBatch (e - 1)) cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch)).isSome = true ∧
    spendOobCap d (atBatch (e - 1)) cap.cm cap.leafIdx mp (.senderReclaim kReclaim cap.expiryBatch) = none ∧
    (spendOobCap d (atBatch e) cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch)).isSome = true ∧
    (spendOobCap d (atBatch e) cap.cm cap.leafIdx mp (.senderReclaim kReclaim cap.expiryBatch)).isSome = true ∧
    (spendOobCap d (atBatch (e + 1)) cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch)).isSome = true ∧
    (spendOobCap d (atBatch (e + 1)) cap.cm cap.leafIdx mp (.senderReclaim kReclaim cap.expiryBatch)).isSome = true ∧
    (∀ b, spendOobCap d (atBatch b) cap.cm cap.leafIdx mp (.recipientClaim kClaim badExp) = none ∧
          spendOobCap d (atBatch b) cap.cm cap.leafIdx mp (.senderReclaim kReclaim badExp) = none) := by
  intro e atBatch
  have hLt : ¬ cap.expiryBatch.toNat ≤ cap.expiryBatch.toNat - 1 := by omega
  have hLe1 : cap.expiryBatch.toNat ≤ cap.expiryBatch.toNat + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun b => ⟨?_, ?_⟩⟩
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, oobCapNullifier, hkC, hC, hTag, hf]
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, hLt, e]
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, oobCapNullifier, hkC, hC, hTag, hf]
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, oobCapNullifier, hkR, hR, hf, e]
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, oobCapNullifier, hkC, hC, hTag, hf]
  · simp [atBatch, spendOobCap, hp, hmp, oobClaimAllowed, oobCapNullifier, hkR, hR, hf, hLe1, e]
  · simp [atBatch, spendOobCap, hp, oobClaimAllowed, hBad]
  · simp [atBatch, spendOobCap, hp, oobClaimAllowed, hBad]

/-- Early sender reclaim (before `expiryBatch`) and wrong-preimage recipient claims are both
    unconditionally rejected. -/
theorem oob_early_reclaim_or_wrong_key_rejected {d : Nat}
    (ledger : OobCapLedger) (cm : List Word) (leafIdx : Word) (mp : List QuadStep)
    (k s : List Word) (expC expR : Word) (cap : LiberatedNoteCap)
    (hp : ledger.pending (cm, leafIdx) = some cap)
    (hWrong : capClaimLock cap.cm k ≠ cap.claimKey)
    (hEarly : ledger.currentBatch < cap.expiryBatch.toNat) :
    spendOobCap d ledger cm leafIdx mp (.recipientClaim k expC) = none ∧
    spendOobCap d ledger cm leafIdx mp (.senderReclaim s expR) = none := by
  have hNotLe : ¬ cap.expiryBatch.toNat ≤ ledger.currentBatch := Nat.not_le.mpr hEarly
  simp [spendOobCap, hp, oobClaimAllowed, hWrong, hNotLe]

/-- **Cross-Path Mutual Exclusion (`OobClaimPath` ↔ `JoinSplit`):**
    1. Once a capability is claimed or reclaimed via `spendOobCap`, no subsequent `JoinSplit`
       spend of that note succeeds at any future batch.
    2. Once a capability note is spent via `spendOobJoinSplit`, neither recipient OOB claim nor
       sender timeout-reclaim succeeds at any future batch. -/
theorem oob_claim_and_joinsplit_mutual_exclusion {d : Nat}
    (ledger ledger' : OobCapLedger) (sp : OobJoinSplitSpend) (mp : List QuadStep)
    (path : OobClaimPath) (laterBatch : Nat) :
    (spendOobCap d ledger sp.note.cm sp.leafIdx mp path = some ledger' →
      spendOobJoinSplit d { ledger' with currentBatch := laterBatch } sp = none) ∧
    (spendOobJoinSplit d ledger sp = some ledger' →
      spendOobCap d { ledger' with currentBatch := laterBatch } sp.note.cm sp.leafIdx mp path = none) := by
  constructor
  · intro hCap
    unfold spendOobCap at hCap
    cases hp : ledger.pending (sp.note.cm, sp.leafIdx) with
    | none => rw [hp] at hCap; cases hCap
    | some cap =>
      simp only [hp] at hCap
      split at hCap
      · cases hCap
        simp only [spendOobJoinSplit, oobJoinSplitPendingOk, hp]
        split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
            decide_eq_true_eq, decide_eq_false_iff_not] at hc
          exact absurd hc.1.2.2 hc.2.2
        · rfl
      · cases hCap
  · intro hJs
    unfold spendOobJoinSplit at hJs
    split at hJs
    · rename_i hc
      cases hJs
      unfold spendOobCap
      dsimp only
      cases hp : ledger.pending (sp.note.cm, sp.leafIdx) with
      | none => rfl
      | some cap =>
        simp only [oobJoinSplitPendingOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hnf : sp.nullifier = oobCapNullifier cap ledger.scope path := hc.1.2.2
        simp [hnf]
    · cases hJs

/-- **Faerie-Gold-Free OOB Capability Opening:**
    An OOB capability URI carries `(note, leafIdx)` and zero in-band encrypted memo. Checking the
    4-ary `DRGPOOL5` Merkle path of `note.cm` at `leafIdx` against `pool5Root d (leavesOf made)`
    guarantees that the exact note committed on-chain at `leafIdx` equals `note` (identical asset,
    amount, owner, appTag, salt), or exhibits an explicit hash collision. -/
theorem oob_faerie_gold_free {Q : Asked} {d : Nat} {made : List Note} {note : Note} {leafIdx : Word}
    (hmade : ∀ m ∈ made, m.Shaped ∧ Q note5Tag m.block)
    (sn : note.Shaped) (qn : Q note5Tag note.block)
    (path : QuadMemberAt d (pool5Root d (leavesOf made)) note.cm leafIdx.toNat) :
    made[leafIdx.toNat]? = some note ∨
    Collide Q ∨ PathsCollide d (leavesOf made) note.cm leafIdx.toNat := by
  have slot : SlotResolved d (leavesOf made) note.cm leafIdx.toNat :=
    slotResolved_of_member d (leavesOf made) (PanZk.Pool.NoteLedger.leaves_length made) rfl path
  rcases slot with c | e | at_
  · exact .inr (.inr c)
  · exact .inr (.inl (.inr ⟨note5Tag, note.block, qn, e⟩))
  · simp only [leavesOf, Option.map_eq_some_iff] at at_
    obtain ⟨m, hm, hcm⟩ := at_
    obtain ⟨sm, qm⟩ := hmade m (List.mem_of_getElem? hm)
    rcases Note.cm_inj sm sn qm qn hcm with rfl | c
    · exact .inl hm
    · exact .inr (.inl c)

/-- **Executable OOB Acceptance Inherits Faerie-Gold-Freedom (`spendOobCap_implies_onchain_note`):**
    Every accepted `spendOobCap` transition directly authenticates `note.cm` against `ledger.poolRoot`,
    guaranteeing the on-chain note at `leafIdx` equals `note` (or exhibits an explicit collision). -/
theorem spendOobCap_implies_onchain_note {Q : Asked} {d : Nat}
    {ledger ledger' : OobCapLedger} {made : List Note} {note : Note} {leafIdx : Word}
    {mp : List QuadStep} {path : OobClaimPath}
    (hroot : ledger.poolRoot = pool5Root d (leavesOf made))
    (hmade : ∀ m ∈ made, m.Shaped ∧ Q note5Tag m.block)
    (sn : note.Shaped) (qn : Q note5Tag note.block)
    (hAcc : spendOobCap d ledger note.cm leafIdx mp path = some ledger') :
    made[leafIdx.toNat]? = some note ∨
    Collide Q ∨ PathsCollide d (leavesOf made) note.cm leafIdx.toNat := by
  unfold spendOobCap at hAcc
  cases hp : ledger.pending (note.cm, leafIdx) with
  | none => rw [hp] at hAcc; cases hAcc
  | some cap =>
    simp only [hp] at hAcc
    split at hAcc
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hmem : QuadMemberAt d (pool5Root d (leavesOf made)) note.cm leafIdx.toNat := by
        rw [← hroot]
        exact verifyQuadPath_implies_member hc.1.1.2
      exact oob_faerie_gold_free hmade sn qn hmem
    · cases hAcc

/-- Weakened OOB capability spend that skips Merkle membership verification against `poolRoot`. -/
def spendOobCapNoMerkle (ledger : OobCapLedger) (cm : List Word) (leafIdx : Word)
    (path : OobClaimPath) : Option OobCapLedger :=
  match ledger.pending (cm, leafIdx) with
  | none => none
  | some cap =>
    let nf := oobCapNullifier cap ledger.scope path
    if decide (cap.cm = cm ∧ cap.leafIdx = leafIdx) &&
       oobClaimAllowed ledger.currentBatch cap path &&
       !ledger.spent nf then
      some { ledger with spent := fun x => ledger.spent x || decide (x = nf) }
    else none

/-- **Control (`#tooth`):** A pending capability planted for a commitment absent from `made` at
    `leafIdx` is refused by `spendOobCap` for every non-colliding Merkle path, whereas omitting
    `verifyQuadPath` (`spendOobCapNoMerkle`) accepts the phantom capability. -/
#tooth tooth_phantom_cap_absent_from_pool_refused :
    ∀ {d : Nat} (ledger : OobCapLedger) (made : List Note) (cap : LiberatedNoteCap)
      (kClaim : List Word),
      ledger.poolRoot = pool5Root d (leavesOf made) →
      cap.cm.length = 4 → cap.cm ≠ emptyLeaf →
      made[cap.leafIdx.toNat]? = none →
      ¬ PathsCollide d (leavesOf made) cap.cm cap.leafIdx.toNat →
      kClaim.length = 4 →
      ledger.pending (cap.cm, cap.leafIdx) = some cap →
      capClaimLock cap.cm kClaim = cap.claimKey →
      capSpendTag kClaim cap.digest cap.leafIdx = cap.unifiedSpendTag →
      ledger.spent (oobCapNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch)) = false →
      (∀ mp, spendOobCap d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) = none) ∧
      (spendOobCapNoMerkle ledger cap.cm cap.leafIdx (.recipientClaim kClaim cap.expiryBatch)).isSome = true := by
  intro d ledger made cap kClaim hroot hcmLen hneEmpty habsent hnoCol hkC hp hC hTag hf
  constructor
  · intro mp
    cases h : spendOobCap d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) with
    | none => rfl
    | some l' =>
      unfold spendOobCap at h
      simp only [hp] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hmem : QuadMemberAt d (pool5Root d (leavesOf made)) cap.cm cap.leafIdx.toNat := by
          rw [← hroot]; exact verifyQuadPath_implies_member hc.1.1.2
        have hslot := slotResolved_of_member d (leavesOf made)
          (PanZk.Pool.NoteLedger.leaves_length made) hcmLen hmem
        rcases hslot with col | emp | occ
        · exact absurd col hnoCol
        · exact absurd emp hneEmpty
        · simp [leavesOf, habsent] at occ
      · cases h
  · simp [spendOobCapNoMerkle, hp, oobClaimAllowed, hkC, hC, hTag, hf]

/-- Weakened OOB capability spend that derives distinct role-tagged nullifiers for recipient claim
    vs sender reclaim instead of sharing `unifiedSpendTag`. -/
def naiveSeparateNullifier (cap : LiberatedNoteCap) (scope : List Word) : OobClaimPath → List Word
  | .recipientClaim _ _ => hash32Lo capClaimTag (cap.digest ++ cap.unifiedSpendTag)
  | .senderReclaim _ _ => hash32Lo capReclaimTag (cap.digest ++ cap.unifiedSpendTag ++ [cap.leafIdx] ++ scope)

def spendOobCapNaive (d : Nat) (ledger : OobCapLedger) (cm : List Word) (leafIdx : Word)
    (mp : List QuadStep) (path : OobClaimPath) : Option OobCapLedger :=
  match ledger.pending (cm, leafIdx) with
  | none => none
  | some cap =>
    let nf := naiveSeparateNullifier cap ledger.scope path
    if decide (cap.cm = cm ∧ cap.leafIdx = leafIdx) &&
       verifyQuadPath d ledger.poolRoot cm leafIdx.toNat mp &&
       oobClaimAllowed ledger.currentBatch cap path &&
       !ledger.spent nf then
      some { ledger with spent := fun x => ledger.spent x || decide (x = nf) }
    else none

/-- **Control (`#tooth`):** Unified `unifiedSpendTag` blocks a post-expiry sender reclaim after a
    recipient claim; separating recipient and reclaim nullifiers allows both spends to succeed on
    the exact same capability note. -/
#tooth tooth_oob_separate_nullifiers_allow_double_claim :
    ∀ (d : Nat) (ledger : OobCapLedger) (cap : LiberatedNoteCap) (mp : List QuadStep)
      (kClaim kReclaim : List Word),
      kClaim.length = 4 → kReclaim.length = 4 →
      ledger.pending (cap.cm, cap.leafIdx) = some cap →
      verifyQuadPath d ledger.poolRoot cap.cm cap.leafIdx.toNat mp = true →
      capClaimLock cap.cm kClaim = cap.claimKey →
      capSpendTag kClaim cap.digest cap.leafIdx = cap.unifiedSpendTag →
      capReclaimLock cap.cm kReclaim = cap.reclaimKey →
      ledger.spent (oobCapNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch)) = false →
      ledger.spent (naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch)) = false →
      ledger.spent (naiveSeparateNullifier cap ledger.scope (.senderReclaim kReclaim cap.expiryBatch)) = false →
      naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch) ≠
        naiveSeparateNullifier cap ledger.scope (.senderReclaim kReclaim cap.expiryBatch) →
      (∃ l₁, spendOobCap d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) = some l₁ ∧
        spendOobCap d { l₁ with currentBatch := cap.expiryBatch.toNat } cap.cm cap.leafIdx mp
          (.senderReclaim kReclaim cap.expiryBatch) = none) ∧
      (∃ l₁ l₂, spendOobCapNaive d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) = some l₁ ∧
        spendOobCapNaive d { l₁ with currentBatch := cap.expiryBatch.toNat } cap.cm cap.leafIdx mp
          (.senderReclaim kReclaim cap.expiryBatch) = some l₂) := by
  intro d ledger cap mp kClaim kReclaim hkC hkR hp hmp hC hTag hR hfU hfN1 hfN2 hNe
  constructor
  · have h1 : spendOobCap d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) =
        some { ledger with spent := fun x => (ledger.spent x ||
          decide (x = oobCapNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch))) } := by
      simp [spendOobCap, hp, hmp, oobClaimAllowed, hkC, hC, hTag, hfU]
    exact ⟨_, h1, (unified_spendTag_mutual_exclusion ledger _ cap.cm cap.leafIdx mp mp
      (.recipientClaim kClaim cap.expiryBatch) (.senderReclaim kReclaim cap.expiryBatch)
      cap.expiryBatch.toNat h1).2⟩
  · have h1 : spendOobCapNaive d ledger cap.cm cap.leafIdx mp (.recipientClaim kClaim cap.expiryBatch) =
        some { ledger with spent := fun x => (ledger.spent x ||
          decide (x = naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch))) } := by
      simp [spendOobCapNaive, hp, hmp, oobClaimAllowed, hkC, hC, hTag, hfN1]
    have hNe' : naiveSeparateNullifier cap ledger.scope (.senderReclaim kReclaim cap.expiryBatch) ≠
        naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch) := Ne.symm hNe
    have h2 : spendOobCapNaive d
        { ledger with
          spent := fun x => (ledger.spent x ||
            decide (x = naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch)))
          currentBatch := cap.expiryBatch.toNat }
        cap.cm cap.leafIdx mp (.senderReclaim kReclaim cap.expiryBatch) =
        some { ledger with
          spent := fun x => ((ledger.spent x ||
            decide (x = naiveSeparateNullifier cap ledger.scope (.recipientClaim kClaim cap.expiryBatch))) ||
            decide (x = naiveSeparateNullifier cap ledger.scope (.senderReclaim kReclaim cap.expiryBatch)))
          currentBatch := cap.expiryBatch.toNat } := by
      simp [spendOobCapNaive, hp, hmp, oobClaimAllowed, hkR, hR, hfN2, hNe']
    exact ⟨_, _, h1, h2⟩

/-! ## Part 2: Proof-Bound Stage-0 ZODA Binary Delta & 24-Word Seed Recovery -/

/-- Per-batch update to the pending cleared-escrow map (`O(|Δ_pending|)` instead of full-map dumps):
    `isSet = 1#64` inserts/updates `(escrowCm, clearWords)`; `isSet = 0#64` removes `escrowCm`. -/
structure PendingClearDelta where
  escrowCm : List Word
  isSet : Word
  clearWords : List Word
  deriving DecidableEq

structure PendingClearDelta.Shaped (p : PendingClearDelta) : Prop where
  escrowCm : p.escrowCm.length = 4
  isSet : p.isSet = 0#64 ∨ p.isSet = 1#64
  clearWords : p.clearWords.length = 5

/-- Fixed-size key-private seed-recovery record packed into the Stage-0 binary delta subcube:
    `cm (4) || leafIdx (1) || seedRecoveryTag (2) || kemCiphertext (kemWords)`. -/
structure SeedRecoveryEntry (kemWords : Nat) where
  cm : List Word
  leafIdx : Word
  seedRecoveryTag : List Word
  kemCiphertext : List Word
  deriving DecidableEq

structure SeedRecoveryEntry.Shaped {kemWords : Nat} (e : SeedRecoveryEntry kemWords) : Prop where
  cm : e.cm.length = 4
  seedRecoveryTag : e.seedRecoveryTag.length = 2
  kemCiphertext : e.kemCiphertext.length = kemWords

/-- Strictly per-batch delta (`O(|Δ_b|)` words, zero cumulative `O(N)` `leaves`/`spent` dumps),
    binding `(seq, epoch, reserve0, reserve1, pre/post roots, newCommitments, newNullifiers,
    pendingClears, seedRecoveries)`. -/
structure ProofBoundNoteDelta (kemWords : Nat) where
  seq : Word
  epoch : Word
  reserve0 : Word
  reserve1 : Word
  prePoolRoot : List Word
  postPoolRoot : List Word
  preNullifierRoot : List Word
  postNullifierRoot : List Word
  newCommitments : List (List Word)
  newNullifiers : List (List Word × Word)
  pendingClears : List PendingClearDelta
  seedRecoveries : List (SeedRecoveryEntry kemWords)
  deriving DecidableEq

structure ProofBoundNoteDelta.Shaped {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : Prop where
  prePoolRoot : d.prePoolRoot.length = 4
  postPoolRoot : d.postPoolRoot.length = 4
  preNullifierRoot : d.preNullifierRoot.length = 4
  postNullifierRoot : d.postNullifierRoot.length = 4
  newCommitments : ∀ cm ∈ d.newCommitments, cm.length = 4
  newNullifiers : ∀ p ∈ d.newNullifiers, p.1.length = 4
  pendingClears : ∀ pc ∈ d.pendingClears, pc.Shaped
  seedRecoveries : ∀ sr ∈ d.seedRecoveries, sr.Shaped

/-! ### Canonical Binary Subcube Codec (`deltaSubcube` / `readDeltaSubcube`) -/

def encodeNullifierEntry (p : List Word × Word) : List Word := p.1 ++ [p.2]

def encodePendingClear (pc : PendingClearDelta) : List Word :=
  pc.escrowCm ++ [pc.isSet] ++ pc.clearWords

def encodeSeedRecovery {kemWords : Nat} (e : SeedRecoveryEntry kemWords) : List Word :=
  e.cm ++ [e.leafIdx] ++ e.seedRecoveryTag ++ e.kemCiphertext

/-- Canonical binary word packing of `ProofBoundNoteDelta`:
    24-word fixed header + strictly per-batch commitment, nullifier, pending-clear, and
    fixed-size seed-recovery sections. -/
def deltaSubcubeWords {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : List Word :=
  [d.seq, d.epoch, d.reserve0, d.reserve1] ++
  d.prePoolRoot ++ d.postPoolRoot ++ d.preNullifierRoot ++ d.postNullifierRoot ++
  [BitVec.ofNat 64 d.newCommitments.length,
   BitVec.ofNat 64 d.newNullifiers.length,
   BitVec.ofNat 64 d.pendingClears.length,
   BitVec.ofNat 64 d.seedRecoveries.length] ++
  d.newCommitments.flatMap id ++
  d.newNullifiers.flatMap encodeNullifierEntry ++
  d.pendingClears.flatMap encodePendingClear ++
  d.seedRecoveries.flatMap encodeSeedRecovery

/-- Stage-0 subcube table embedding `deltaSubcubeWords d` with length prefix at coordinate `0`
    and circuit pad `pad` beyond the delta (maturing `ZodaStateDiffDa.stateDiffSubcube`). -/
def deltaSubcube {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) (pad : Nat → Word) : Nat → Word :=
  let ws := deltaSubcubeWords d
  fun i =>
    if i = 0 then BitVec.ofNat 64 ws.length
    else match ws[i - 1]? with
      | some w => w
      | none => pad i

/-- Take exactly `k` words from a stream, returning `(taken, rest)` or `none` if truncated. -/
def takeWords : Nat → List Word → Option (List Word × List Word)
  | 0, ws => some ([], ws)
  | _ + 1, [] => none
  | k + 1, w :: ws =>
    (takeWords k ws).map fun (hd, tl) => (w :: hd, tl)

theorem takeWords_append (a b : List Word) :
    takeWords a.length (a ++ b) = some (a, b) := by
  induction a with
  | nil => rfl
  | cons w ws ih => simp [takeWords, ih]

/-- Parse `count` consecutive items from a word stream. -/
def takeMany {α : Type} (dec : List Word → Option (α × List Word)) :
    Nat → List Word → Option (List α × List Word)
  | 0, ws => some ([], ws)
  | k + 1, ws =>
    (dec ws).bind fun (x, rest) =>
      (takeMany dec k rest).map fun (xs, tail) => (x :: xs, tail)

theorem takeMany_encode {α : Type} {P : α → Prop}
    (enc : α → List Word) (dec : List Word → Option (α × List Word))
    (hstep : ∀ x rest, P x → dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (tail : List Word), (∀ x ∈ xs, P x) →
      takeMany dec xs.length (xs.flatMap enc ++ tail) = some (xs, tail)
  | [], _, _ => rfl
  | x :: xs, tail, h => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, takeMany]
    rw [hstep x (xs.flatMap enc ++ tail) (h x List.mem_cons_self)]
    simp only [Option.bind_some]
    rw [takeMany_encode enc dec hstep xs tail (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

def decWord (ws : List Word) : Option (Word × List Word) :=
  match ws with
  | [] => none
  | w :: rest => some (w, rest)

def decHash4 (ws : List Word) : Option (List Word × List Word) :=
  takeWords 4 ws

def decNullifierEntry (ws : List Word) : Option ((List Word × Word) × List Word) :=
  (takeWords 4 ws).bind fun (nf, r1) =>
    (decWord r1).map fun (ep, r2) => ((nf, ep), r2)

def decPendingClear (ws : List Word) : Option (PendingClearDelta × List Word) :=
  (takeWords 4 ws).bind fun (cm, r1) =>
    (decWord r1).bind fun (flag, r2) =>
      if flag = 0#64 ∨ flag = 1#64 then
        (takeWords 5 r2).map fun (cw, r3) => (⟨cm, flag, cw⟩, r3)
      else none

def decSeedRecovery (kemWords : Nat) (ws : List Word) :
    Option (SeedRecoveryEntry kemWords × List Word) :=
  (takeWords 4 ws).bind fun (cm, r1) =>
    (decWord r1).bind fun (idx, r2) =>
      (takeWords 2 r2).bind fun (tag, r3) =>
        (takeWords kemWords r3).map fun (ct, r4) => (⟨cm, idx, tag, ct⟩, r4)

/-- Strict canonical decoder of `deltaSubcubeWords`: rejects truncated words, malformed flags,
    and any trailing unconsumed words. -/
def decodeDeltaWords (kemWords : Nat) (ws : List Word) : Option (ProofBoundNoteDelta kemWords) :=
  (decWord ws).bind fun (seq, r0) =>
  (decWord r0).bind fun (epoch, r0b) =>
  (decWord r0b).bind fun (res0, r0c) =>
  (decWord r0c).bind fun (res1, r1) =>
  (takeWords 4 r1).bind fun (prePool, r2) =>
  (takeWords 4 r2).bind fun (postPool, r3) =>
  (takeWords 4 r3).bind fun (preNf, r4) =>
  (takeWords 4 r4).bind fun (postNf, r5) =>
  (decWord r5).bind fun (nCm, r6) =>
  (decWord r6).bind fun (nNf, r7) =>
  (decWord r7).bind fun (nPc, r8) =>
  (decWord r8).bind fun (nSr, r9) =>
  (takeMany decHash4 nCm.toNat r9).bind fun (cms, r10) =>
  (takeMany decNullifierEntry nNf.toNat r10).bind fun (nfs, r11) =>
  (takeMany decPendingClear nPc.toNat r11).bind fun (pcs, r12) =>
  (takeMany (decSeedRecovery kemWords) nSr.toNat r12).bind fun (srs, r13) =>
  if r13.isEmpty then
    some ⟨seq, epoch, res0, res1, prePool, postPool, preNf, postNf, cms, nfs, pcs, srs⟩
  else none

/-- Read and decode a `ProofBoundNoteDelta` from a Stage-0 subcube table of capacity `2 ^ n`.
    Bounds allocation by `min (f 0).toNat (2 ^ n - 1)` before reading payload words. -/
def readDeltaSubcube (n kemWords : Nat) (f : Nat → Word) : Option (ProofBoundNoteDelta kemWords) :=
  let len := min (f 0).toNat (2 ^ n - 1)
  let ws := (List.range len).map fun j => f (j + 1)
  decodeDeltaWords kemWords ws

private theorem flatMap_length_ge {α : Type} (enc : α → List Word) (k : Nat)
    (hk : 0 < k) : ∀ (xs : List α), (∀ x ∈ xs, (enc x).length = k) → xs.length ≤ (xs.flatMap enc).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := flatMap_length_ge enc k hk xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hx]
    omega

private theorem delta_counts_lt_len {kemWords : Nat} (d : ProofBoundNoteDelta kemWords)
    (hd : d.Shaped) :
    d.newCommitments.length ≤ (deltaSubcubeWords d).length ∧
    d.newNullifiers.length ≤ (deltaSubcubeWords d).length ∧
    d.pendingClears.length ≤ (deltaSubcubeWords d).length ∧
    d.seedRecoveries.length ≤ (deltaSubcubeWords d).length := by
  have hcm : d.newCommitments.length ≤ (d.newCommitments.flatMap id).length :=
    flatMap_length_ge id 4 (by omega) d.newCommitments hd.newCommitments
  have hnf : d.newNullifiers.length ≤ (d.newNullifiers.flatMap encodeNullifierEntry).length :=
    flatMap_length_ge encodeNullifierEntry 5 (by omega) d.newNullifiers
      (fun p hp => by simp [encodeNullifierEntry, hd.newNullifiers p hp])
  have hpc : d.pendingClears.length ≤ (d.pendingClears.flatMap encodePendingClear).length :=
    flatMap_length_ge encodePendingClear 10 (by omega) d.pendingClears
      (fun p hp => by
        have h := hd.pendingClears p hp
        simp [encodePendingClear, h.escrowCm, h.clearWords])
  have hsr : d.seedRecoveries.length ≤ (d.seedRecoveries.flatMap encodeSeedRecovery).length :=
    flatMap_length_ge encodeSeedRecovery (7 + kemWords) (by omega) d.seedRecoveries
      (fun e he => by
        have h := hd.seedRecoveries e he
        simp only [encodeSeedRecovery, List.length_append, List.length_singleton,
          h.cm, h.seedRecoveryTag, h.kemCiphertext])
  unfold deltaSubcubeWords
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Exact word-stream round-trip for every shaped `ProofBoundNoteDelta` below `2 ^ 64` words. -/
theorem decodeDeltaWords_encode {kemWords : Nat} (d : ProofBoundNoteDelta kemWords)
    (hd : d.Shaped) (hcap : (deltaSubcubeWords d).length < 2 ^ 64) :
    decodeDeltaWords kemWords (deltaSubcubeWords d) = some d := by
  have hbounds := delta_counts_lt_len d hd
  have hcmLen : (BitVec.ofNat 64 d.newCommitments.length).toNat = d.newCommitments.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnfLen : (BitVec.ofNat 64 d.newNullifiers.length).toNat = d.newNullifiers.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpcLen : (BitVec.ofNat 64 d.pendingClears.length).toNat = d.pendingClears.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsrLen : (BitVec.ofNat 64 d.seedRecoveries.length).toNat = d.seedRecoveries.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDecCm : ∀ (x : List Word) (rest : List Word), x.length = 4 →
      decHash4 (id x ++ rest) = some (x, rest) := by
    intro x rest hx; unfold decHash4; rw [← hx]; exact takeWords_append x rest
  have hDecNf : ∀ (x : List Word × Word) (rest : List Word), x.1.length = 4 →
      decNullifierEntry (encodeNullifierEntry x ++ rest) = some (x, rest) := by
    intro ⟨a, b⟩ rest hx
    simp only [decNullifierEntry, encodeNullifierEntry, List.append_assoc, List.cons_append, List.nil_append]
    rw [← hx, takeWords_append]; rfl
  have hDecPc : ∀ (x : PendingClearDelta) (rest : List Word), x.Shaped →
      decPendingClear (encodePendingClear x ++ rest) = some (x, rest) := by
    intro ⟨cm, fl, cw⟩ rest hx
    simp only [decPendingClear, encodePendingClear, List.append_assoc, List.cons_append, List.nil_append]
    rw [← hx.escrowCm, takeWords_append]
    simp only [Option.bind_some, decWord]
    rw [ite_eq_left hx.isSet]
    rw [← hx.clearWords, takeWords_append]; rfl
  have hDecSr : ∀ (x : SeedRecoveryEntry kemWords) (rest : List Word), x.Shaped →
      decSeedRecovery kemWords (encodeSeedRecovery x ++ rest) = some (x, rest) := by
    intro ⟨cm, idx, tag, ct⟩ rest hx
    simp only [decSeedRecovery, encodeSeedRecovery, List.append_assoc, List.cons_append, List.nil_append]
    rw [← hx.cm, takeWords_append]
    simp only [Option.bind_some, decWord]
    rw [← hx.seedRecoveryTag, takeWords_append]
    simp only [Option.bind_some]
    rw [← hx.kemCiphertext, takeWords_append]; rfl
  unfold decodeDeltaWords deltaSubcubeWords
  simp only [List.append_assoc, List.cons_append, List.nil_append, decWord, Option.bind_some]
  have takeRoot (root rest : List Word) (hlen : root.length = 4) :
      takeWords 4 (root ++ rest) = some (root, rest) := by
    rw [← hlen, takeWords_append]
  simp only [takeRoot _ _ hd.prePoolRoot, takeRoot _ _ hd.postPoolRoot,
    takeRoot _ _ hd.preNullifierRoot, takeRoot _ _ hd.postNullifierRoot,
    Option.bind_some]
  rw [hcmLen, hnfLen, hpcLen, hsrLen]
  rw [takeMany_encode id decHash4 hDecCm d.newCommitments _ hd.newCommitments]
  simp only [Option.bind_some]
  rw [takeMany_encode encodeNullifierEntry decNullifierEntry hDecNf d.newNullifiers _ hd.newNullifiers]
  simp only [Option.bind_some]
  rw [takeMany_encode encodePendingClear decPendingClear hDecPc d.pendingClears _ hd.pendingClears]
  simp only [Option.bind_some]
  rw [← List.append_nil (d.seedRecoveries.flatMap encodeSeedRecovery)]
  rw [takeMany_encode encodeSeedRecovery (decSeedRecovery kemWords) hDecSr d.seedRecoveries [] hd.seedRecoveries]
  rfl

/-- Canonical word packing is injective on shaped deltas below `2 ^ 64` words. -/
theorem deltaSubcubeWords_inj {kemWords : Nat} {d₁ d₂ : ProofBoundNoteDelta kemWords}
    (h₁ : d₁.Shaped) (h₂ : d₂.Shaped)
    (hc₁ : (deltaSubcubeWords d₁).length < 2 ^ 64)
    (hc₂ : (deltaSubcubeWords d₂).length < 2 ^ 64)
    (heq : deltaSubcubeWords d₁ = deltaSubcubeWords d₂) : d₁ = d₂ := by
  have e₁ := decodeDeltaWords_encode d₁ h₁ hc₁
  have e₂ := decodeDeltaWords_encode d₂ h₂ hc₂
  rw [heq] at e₁
  exact Option.some.inj (e₁.symm.trans e₂)

private theorem range_map_getElem (ws : List Word) (f : Nat → Word)
    (hf : ∀ (j : Nat) (hj : j < ws.length), f (j + 1) = ws[j]) :
    (List.range ws.length).map (fun j => f (j + 1)) = ws := by
  apply List.ext_getElem
  · simp
  · intro i _ h₂
    simp only [List.getElem_map, List.getElem_range]
    exact hf i h₂

/-- **Exact Stage-0 Subcube Recovery (`readDeltaSubcube_exact`):**
    Any table `f` agreeing with `deltaSubcube d pad` on coordinates `0 ..< 2 ^ n` decodes
    deterministically back to `some d` (maturing `ZodaStateDiffDa.readDiff_exact`). -/
theorem readDeltaSubcube_exact {kemWords : Nat} (n : Nat) (d : ProofBoundNoteDelta kemWords)
    (pad f : Nat → Word) (hcap : n ≤ 64) (hd : d.Shaped)
    (hroom : (deltaSubcubeWords d).length + 1 ≤ 2 ^ n)
    (hf : ∀ i < 2 ^ n, f i = deltaSubcube d pad i) :
    readDeltaSubcube n kemWords f = some d := by
  have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hcap
  have hsmall : (deltaSubcubeWords d).length < 2 ^ 64 := by omega
  have h0 : (f 0).toNat = (deltaSubcubeWords d).length := by
    rw [hf 0 (Nat.two_pow_pos n)]
    unfold deltaSubcube
    rw [ite_eq_left rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hsmall
  have hmin : min (f 0).toNat (2 ^ n - 1) = (deltaSubcubeWords d).length := by
    rw [h0]; omega
  unfold readDeltaSubcube
  dsimp only
  rw [hmin]
  have hmap : (List.range (deltaSubcubeWords d).length).map (fun j => f (j + 1)) = deltaSubcubeWords d := by
    apply range_map_getElem
    intro j hj
    rw [hf (j + 1) (by omega)]
    unfold deltaSubcube
    rw [ite_eq_right (Nat.add_one_ne_zero j), Nat.add_sub_cancel, List.getElem?_eq_getElem hj]
  rw [hmap]
  exact decodeDeltaWords_encode d hd hsmall

/-! ### Proof-Bound `recoveryDeltaDigest` & Collision-Resistant Binding -/

/-- Streaming single-block `TurboSHAKE256` word-chain accumulator (`52 B` per step). -/
def deltaWordFold : List Word → List Word → List Word
  | acc, [] => acc
  | acc, w :: ws => deltaWordFold (hash32Lo deltaWordTag (acc ++ [w])) ws

/-- Exact set of `deltaWordTag` blocks queried while folding `ws` from `acc`. -/
def deltaWordQueries : List Word → List Word → Asked
  | _, [] => fun _ _ => False
  | acc, w :: ws => fun tag blk =>
      (tag = deltaWordTag ∧ blk = acc ++ [w]) ∨
      deltaWordQueries (hash32Lo deltaWordTag (acc ++ [w])) ws tag blk

theorem deltaWordFold_length (acc ws : List Word) (ha : acc.length = 4) :
    (deltaWordFold acc ws).length = 4 := by
  induction ws generalizing acc with
  | nil => exact ha
  | cons w ws ih => exact ih _ rfl

theorem deltaWordFold_append_singleton (acc ws : List Word) (w : Word) :
    deltaWordFold acc (ws ++ [w]) = hash32Lo deltaWordTag (deltaWordFold acc ws ++ [w]) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, deltaWordFold, ih]

theorem deltaWordQueries_append_singleton (acc ws : List Word) (w : Word)
    (tag : List UInt8) (blk : List Word) :
    deltaWordQueries acc (ws ++ [w]) tag blk ↔
      deltaWordQueries acc ws tag blk ∨ (tag = deltaWordTag ∧ blk = deltaWordFold acc ws ++ [w]) := by
  induction ws generalizing acc with
  | nil => simp [deltaWordQueries, deltaWordFold]
  | cons x xs ih => simp only [List.cons_append, deltaWordQueries, deltaWordFold, ih, or_assoc]

private theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] → ∃ pre x, l = pre ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨pre, x, h⟩ := list_split_last (b :: rest) (by simp)
    exact ⟨a :: pre, x, by simp [h]⟩

/-- Equal-length word streams with the same `deltaWordFold` are identical (and started from the
    same accumulator), or exhibit a `deltaWordTag` collision in `Q`. -/
theorem deltaWordFold_inj {Q : Asked} :
    ∀ (n : Nat) {acc₁ acc₂ ws₁ ws₂ : List Word},
      acc₁.length = 4 → acc₂.length = 4 →
      ws₁.length = n → ws₂.length = n →
      (∀ tag blk, deltaWordQueries acc₁ ws₁ tag blk → Q tag blk) →
      (∀ tag blk, deltaWordQueries acc₂ ws₂ tag blk → Q tag blk) →
      deltaWordFold acc₁ ws₁ = deltaWordFold acc₂ ws₂ →
      (acc₁ = acc₂ ∧ ws₁ = ws₂) ∨ Collide Q
  | 0, acc₁, acc₂, ws₁, ws₂, _, _, h₁, h₂, _, _, heq => by
    obtain rfl := List.eq_nil_of_length_eq_zero h₁
    obtain rfl := List.eq_nil_of_length_eq_zero h₂
    exact .inl ⟨heq, rfl⟩
  | n + 1, acc₁, acc₂, ws₁, ws₂, ha₁, ha₂, h₁, h₂, hq₁, hq₂, heq => by
    obtain ⟨pre₁, w₁, rfl⟩ := list_split_last ws₁ (by intro e; simp [e] at h₁)
    obtain ⟨pre₂, w₂, rfl⟩ := list_split_last ws₂ (by intro e; simp [e] at h₂)
    have hp₁ : pre₁.length = n := by simp only [List.length_append, List.length_singleton] at h₁; omega
    have hp₂ : pre₂.length = n := by simp only [List.length_append, List.length_singleton] at h₂; omega
    rw [deltaWordFold_append_singleton, deltaWordFold_append_singleton] at heq
    have q₁ : Q deltaWordTag (deltaWordFold acc₁ pre₁ ++ [w₁]) :=
      hq₁ _ _ ((deltaWordQueries_append_singleton acc₁ pre₁ w₁ _ _).2 (.inr ⟨rfl, rfl⟩))
    have q₂ : Q deltaWordTag (deltaWordFold acc₂ pre₂ ++ [w₂]) :=
      hq₂ _ _ ((deltaWordQueries_append_singleton acc₂ pre₂ w₂ _ _).2 (.inr ⟨rfl, rfl⟩))
    rcases Collide.or q₁ q₂ heq with eqBlk | col
    · have hl₁ : (deltaWordFold acc₁ pre₁).length = 4 := deltaWordFold_length acc₁ pre₁ ha₁
      have hl₂ : (deltaWordFold acc₂ pre₂).length = 4 := deltaWordFold_length acc₂ pre₂ ha₂
      obtain ⟨eqFold, eqW⟩ := List.append_inj eqBlk (hl₁.trans hl₂.symm)
      simp only [List.cons.injEq, and_true] at eqW
      subst eqW
      have hqp₁ : ∀ tag blk, deltaWordQueries acc₁ pre₁ tag blk → Q tag blk :=
        fun t b hm => hq₁ t b ((deltaWordQueries_append_singleton acc₁ pre₁ w₁ t b).2 (.inl hm))
      have hqp₂ : ∀ tag blk, deltaWordQueries acc₂ pre₂ tag blk → Q tag blk :=
        fun t b hm => hq₂ t b ((deltaWordQueries_append_singleton acc₂ pre₂ w₁ t b).2 (.inl hm))
      rcases deltaWordFold_inj n ha₁ ha₂ hp₁ hp₂ hqp₁ hqp₂ eqFold with ⟨eacc, epre⟩ | col
      · subst eacc epre; exact .inl ⟨rfl, rfl⟩
      · exact .inr col
    · exact .inr col

/-- Digest of the canonical subcube word stream. -/
def deltaSubcubeRoot (ws : List Word) : List Word :=
  deltaWordFold (hash32Lo deltaSeedTag [BitVec.ofNat 64 ws.length]) ws

/-- Header digest binding `(seq, epoch, subcubeLen, prePoolRoot, postPoolRoot)` (`100 B`, 1 block). -/
def deltaHeaderDigest {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : List Word :=
  let ws := deltaSubcubeWords d
  hash32Lo deltaInitTag ([d.seq, d.epoch, BitVec.ofNat 64 ws.length] ++ d.prePoolRoot ++ d.postPoolRoot)

/-- Proof-bound digest (`135 B` exact final block) committing to the batch's `PoolState`
    transition `(pre → post)` AND the entire canonical binary subcube (including `reserve0`,
    `reserve1`, every `newCommitment`, `newNullifier`, `pendingClear`, and `SeedRecoveryEntry`). -/
def recoveryDeltaDigest {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : List Word :=
  let ws := deltaSubcubeWords d
  hash32Lo deltaBindTag
    (deltaHeaderDigest d ++ d.preNullifierRoot ++ d.postNullifierRoot ++ deltaSubcubeRoot ws)

/-- All `TurboSHAKE256` blocks hashed while computing `recoveryDeltaDigest d`. -/
def deltaDigestQueries {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : Asked :=
  let ws := deltaSubcubeWords d
  fun tag blk =>
    (tag = deltaInitTag ∧ blk = [d.seq, d.epoch, BitVec.ofNat 64 ws.length] ++ d.prePoolRoot ++ d.postPoolRoot) ∨
    (tag = deltaSeedTag ∧ blk = [BitVec.ofNat 64 ws.length]) ∨
    deltaWordQueries (hash32Lo deltaSeedTag [BitVec.ofNat 64 ws.length]) ws tag blk ∨
    (tag = deltaBindTag ∧ blk = deltaHeaderDigest d ++ d.preNullifierRoot ++ d.postNullifierRoot ++ deltaSubcubeRoot ws)

/-- **Proof-Bound Digest Binding:**
    Two shaped deltas with the same `recoveryDeltaDigest` are identically equal (same `seq`,
    `epoch`, reserves, roots, commitments, nullifiers, pending clears, and every seed-recovery
    ciphertext in exact order), or exhibit a `TurboSHAKE256` collision among their hashed blocks. -/
theorem recoveryDeltaDigest_binds_delta {Q : Asked} {kemWords : Nat}
    {d₁ d₂ : ProofBoundNoteDelta kemWords}
    (h₁ : d₁.Shaped) (h₂ : d₂.Shaped)
    (hc₁ : (deltaSubcubeWords d₁).length < 2 ^ 64)
    (hc₂ : (deltaSubcubeWords d₂).length < 2 ^ 64)
    (hq₁ : ∀ tag blk, deltaDigestQueries d₁ tag blk → Q tag blk)
    (hq₂ : ∀ tag blk, deltaDigestQueries d₂ tag blk → Q tag blk)
    (heq : recoveryDeltaDigest d₁ = recoveryDeltaDigest d₂) :
    d₁ = d₂ ∨ Collide Q := by
  have qb₁ : Q deltaBindTag _ := hq₁ _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have qb₂ : Q deltaBindTag _ := hq₂ _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  rcases Collide.or qb₁ qb₂ heq with eqBind | col
  · have hHdrLen₁ : (deltaHeaderDigest d₁).length = 4 := rfl
    have hHdrLen₂ : (deltaHeaderDigest d₂).length = 4 := rfl
    have hSubLen₁ : (deltaSubcubeRoot (deltaSubcubeWords d₁)).length = 4 :=
      deltaWordFold_length _ _ rfl
    have hSubLen₂ : (deltaSubcubeRoot (deltaSubcubeWords d₂)).length = 4 :=
      deltaWordFold_length _ _ rfl
    obtain ⟨eqPre3, eqSub⟩ := List.append_inj eqBind (by
      simp only [List.length_append, hHdrLen₁, hHdrLen₂, h₁.preNullifierRoot, h₂.preNullifierRoot,
        h₁.postNullifierRoot, h₂.postNullifierRoot])
    obtain ⟨eqPre2, _⟩ := List.append_inj eqPre3 (by
      simp only [List.length_append, hHdrLen₁, hHdrLen₂, h₁.preNullifierRoot, h₂.preNullifierRoot])
    obtain ⟨eqHdr, _⟩ := List.append_inj eqPre2 (hHdrLen₁.trans hHdrLen₂.symm)
    have qh₁ : Q deltaInitTag _ := hq₁ _ _ (.inl ⟨rfl, rfl⟩)
    have qh₂ : Q deltaInitTag _ := hq₂ _ _ (.inl ⟨rfl, rfl⟩)
    rcases Collide.or qh₁ qh₂ eqHdr with eqHdrBlk | col
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at eqHdrBlk
      obtain ⟨_, _, eqLenBv, _⟩ := eqHdrBlk
      have eqLen : (deltaSubcubeWords d₁).length = (deltaSubcubeWords d₂).length := by
        have hv := congrArg BitVec.toNat eqLenBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hv
        exact hv
      have qw₁ : ∀ tag blk, deltaWordQueries (hash32Lo deltaSeedTag [BitVec.ofNat 64 (deltaSubcubeWords d₁).length])
          (deltaSubcubeWords d₁) tag blk → Q tag blk :=
        fun t b hm => hq₁ t b (.inr (.inr (.inl hm)))
      have qw₂ : ∀ tag blk, deltaWordQueries (hash32Lo deltaSeedTag [BitVec.ofNat 64 (deltaSubcubeWords d₂).length])
          (deltaSubcubeWords d₂) tag blk → Q tag blk :=
        fun t b hm => hq₂ t b (.inr (.inr (.inl hm)))
      rcases deltaWordFold_inj (deltaSubcubeWords d₁).length rfl rfl rfl eqLen.symm qw₁ qw₂ eqSub with
        ⟨_, eqWs⟩ | col
      · exact .inl (deltaSubcubeWords_inj h₁ h₂ hc₁ hc₂ eqWs)
      · exact .inr col
    · exact .inr col
  · exact .inr col

/-- Any non-trivial mutation (reordering two distinct records, duplicating, truncating, modifying
    reserves/commitments/nullifiers/pending clears, or splicing records from another batch)
    changes `recoveryDeltaDigest` unless a `TurboSHAKE256` collision occurs in `Q`. -/
theorem delta_reorder_duplicate_truncate_or_splice_breaks_digest {Q : Asked} {kemWords : Nat}
    {d₁ d₂ : ProofBoundNoteDelta kemWords}
    (h₁ : d₁.Shaped) (h₂ : d₂.Shaped)
    (hc₁ : (deltaSubcubeWords d₁).length < 2 ^ 64)
    (hc₂ : (deltaSubcubeWords d₂).length < 2 ^ 64)
    (hq₁ : ∀ tag blk, deltaDigestQueries d₁ tag blk → Q tag blk)
    (hq₂ : ∀ tag blk, deltaDigestQueries d₂ tag blk → Q tag blk)
    (hne : d₁ ≠ d₂)
    (heq : recoveryDeltaDigest d₁ = recoveryDeltaDigest d₂) :
    Collide Q :=
  (recoveryDeltaDigest_binds_delta h₁ h₂ hc₁ hc₂ hq₁ hq₂ heq).resolve_left hne

/-! ### `PoolState` Transitions (Strict `seq`/`epoch` Monotonicity), Multi-Batch Fold & Seed Recovery -/

/-- Incremental nullifier accumulator folded over `(nullifier, epoch)` entries (`83 B`, 1 block). -/
def nfAccStep (acc : List Word) (entry : List Word × Word) : List Word :=
  hash32Lo nfAccTag (acc ++ entry.1 ++ [entry.2])

def nfAccFold (init : List Word) (entries : List (List Word × Word)) : List Word :=
  entries.foldl nfAccStep init

theorem nfAccFold_append (init : List Word) (a b : List (List Word × Word)) :
    nfAccFold init (a ++ b) = nfAccFold (nfAccFold init a) b :=
  List.foldl_append

/-- Reconstructed `DRGPOOL5` pool state with authenticated batch cursor `seq` and monotone
    `epoch`, ordered note commitment frontier, nullifier log, cleared-escrow table, and reserves. -/
structure PoolState (d : Nat) where
  seq : Nat
  epoch : Nat
  commitments : List (List Word)
  spent : List (List Word × Word)
  pending : List (List Word × List Word)
  reserve0 : Word
  reserve1 : Word
  deriving DecidableEq

def PoolState.empty {d : Nat} : PoolState d := ⟨0, 0, [], [], [], 0#64, 0#64⟩

/-- Authenticated `DRGPOOL5` depth-`d` 4-ary Merkle root of the reconstructed commitment frontier. -/
def PoolState.poolRoot {d : Nat} (s : PoolState d) : List Word :=
  pool5Root d (fun i => s.commitments[i]?)

/-- Deterministic accumulator digest over the reconstructed nullifier log. -/
def PoolState.nullifierAcc {d : Nat} (s : PoolState d) : List Word :=
  nfAccFold emptyLeaf s.spent

/-- Apply one per-batch `PendingClearDelta` (`Set` or `Clear`). -/
def applyPendingClear (pending : List (List Word × List Word)) (pc : PendingClearDelta) :
    List (List Word × List Word) :=
  let pruned := pending.filter fun p => decide (p.1 ≠ pc.escrowCm)
  if pc.isSet = 1#64 then pruned ++ [(pc.escrowCm, pc.clearWords)] else pruned

def applyPendingClears (pending : List (List Word × List Word)) (pcs : List PendingClearDelta) :
    List (List Word × List Word) :=
  pcs.foldl applyPendingClear pending

/-- Apply one `ProofBoundNoteDelta` to `s`, strictly enforcing:
    - monotonic next batch sequence (`delta.seq.toNat = s.seq + 1`),
    - non-decreasing epoch (`s.epoch ≤ delta.epoch.toNat`),
    - exact pre-state and post-state `poolRoot` and `nullifierAcc`. -/
def applyNoteDelta {d kemWords : Nat} (s : PoolState d) (delta : ProofBoundNoteDelta kemWords) :
    Option (PoolState d) :=
  let s' : PoolState d := {
    seq := s.seq + 1
    epoch := delta.epoch.toNat
    commitments := s.commitments ++ delta.newCommitments
    spent := s.spent ++ delta.newNullifiers
    pending := applyPendingClears s.pending delta.pendingClears
    reserve0 := delta.reserve0
    reserve1 := delta.reserve1
  }
  if delta.seq.toNat = s.seq + 1 ∧
     s.epoch ≤ delta.epoch.toNat ∧
     delta.prePoolRoot = s.poolRoot ∧
     delta.preNullifierRoot = s.nullifierAcc ∧
     delta.postPoolRoot = s'.poolRoot ∧
     delta.postNullifierRoot = s'.nullifierAcc then
    some s'
  else none

/-- **Sequence & Epoch Enforcement (`applyNoteDelta_rejects_seq_and_epoch_violations`):**
    Refuses same-sequence replay (`seq + 0`), stale sequence (`< seq`), skipped sequence (`> seq + 1`),
    epoch regression (`< epoch`), and immediate replay of an already-applied no-op delta. -/
theorem applyNoteDelta_rejects_seq_and_epoch_violations {d kemWords : Nat}
    (s : PoolState d) (delta : ProofBoundNoteDelta kemWords) :
    (delta.seq.toNat ≠ s.seq + 1 → applyNoteDelta s delta = none) ∧
    (delta.epoch.toNat < s.epoch → applyNoteDelta s delta = none) ∧
    (∀ s', applyNoteDelta s delta = some s' → applyNoteDelta s' delta = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold applyNoteDelta
    dsimp only
    rw [ite_eq_right (fun h => hne h.1)]
  · intro hlt
    unfold applyNoteDelta
    dsimp only
    rw [ite_eq_right (fun h => Nat.not_le_of_lt hlt h.2.1)]
  · intro s' hstep
    unfold applyNoteDelta at hstep ⊢
    dsimp only at hstep ⊢
    split at hstep
    · rename_i hc
      obtain rfl := Option.some.inj hstep
      have hne : delta.seq.toNat ≠ (s.seq + 1) + 1 := by omega
      rw [ite_eq_right (fun h => hne h.1)]
    · cases hstep

/-- A user holding *only* their 24-word mnemonic seed (deriving `skSpend` and key-private
    `openEntry` over `SeedRecoveryEntry` records) with zero local wallet cache. -/
structure SeedHolder (kemWords : Nat) where
  skSpend : List Word
  hsk : skSpend.length = 4
  openEntry : SeedRecoveryEntry kemWords → Option (Note × List Word)

/-- Authenticate a decrypted recovery entry against the reconstructed `PoolState`:
    commitment matches the on-chain frontier at `leafIdx`, owner matches `skSpend + guard`, and
    the `DRGPOOL5` nullifier at `leafIdx` is unspent. Malformed entries return `none` without
    halting recovery of other entries. -/
def verifyRecoveredNote (d : Nat) (scope : List Word) {kemWords : Nat}
    (holder : SeedHolder kemWords) (s : PoolState d) (e : SeedRecoveryEntry kemWords) :
    Option (Note × List Word × Word) :=
  match holder.openEntry e with
  | none => none
  | some (note, guard) =>
    if note.cm = e.cm ∧
       note.owner = ownerRoot5 (pkPrf5 holder.skSpend) guard ∧
       s.commitments[e.leafIdx.toNat]? = some e.cm ∧
       note5Nullifier holder.skSpend e.cm e.leafIdx scope ∉ s.spent.map Prod.fst then
      some (note, guard, e.leafIdx)
    else none

/-- Certified Stage-0 batch input: header sequence `certifiedSeq` (zero-indexed, matching
    `da_recovery.rs`'s `for seq in 0..vault.seq`), reconstructed ZODA subcube table, and
    authenticated `recoveryDeltaDigest`. -/
structure CertifiedDeltaBatch where
  certifiedSeq : Nat
  table : Nat → Word
  expectedDigest : List Word

/-- Decode, sequence-bind, digest-verify, and fold one certified Stage-0 subcube delta table. -/
def foldDeltaStep (n d kemWords : Nat) (state : PoolState d)
    (recs : List (SeedRecoveryEntry kemWords)) (batch : CertifiedDeltaBatch) :
    Option (PoolState d × List (SeedRecoveryEntry kemWords)) :=
  if batch.certifiedSeq = state.seq then
    match readDeltaSubcube n kemWords batch.table with
    | none => none
    | some delta =>
      if recoveryDeltaDigest delta = batch.expectedDigest then
        match applyNoteDelta state delta with
        | none => none
        | some state' => some (state', recs ++ delta.seedRecoveries)
      else none
  else none

/-- Fold a sequence of certified Stage-0 ZODA subcube batches `[0..k]`. -/
def foldDeltaTables (n d kemWords : Nat) (state : PoolState d)
    (recs : List (SeedRecoveryEntry kemWords)) :
    List CertifiedDeltaBatch → Option (PoolState d × List (SeedRecoveryEntry kemWords))
  | [] => some (state, recs)
  | batch :: rest =>
    match foldDeltaStep n d kemWords state recs batch with
    | none => none
    | some (state', recs') => foldDeltaTables n d kemWords state' recs' rest

/-- Complete cacheless seed-only recovery from genesis over certified Stage-0 ZODA subcubes:
    reconstructs the full `PoolState` AND every unspent note belonging to `holder`. -/
def foldAuthenticatedDeltas (n d kemWords : Nat) (scope : List Word)
    (holder : SeedHolder kemWords) (batches : List CertifiedDeltaBatch) :
    Option (PoolState d × List (Note × List Word × Word)) :=
  (foldDeltaTables n d kemWords PoolState.empty [] batches).map fun (finalState, recs) =>
    (finalState, recs.filterMap (verifyRecoveredNote d scope holder finalState))

/-- Multi-batch authenticated chain of certified Stage-0 ZODA delta subcubes `[0..k]`. -/
inductive DeltaChain (n d kemWords : Nat) :
    PoolState d → PoolState d →
    List (ProofBoundNoteDelta kemWords) →
    List CertifiedDeltaBatch → Prop where
  | nil (s : PoolState d) : DeltaChain n d kemWords s s [] []
  | cons {s₀ s₁ s₂ : PoolState d} {δ : ProofBoundNoteDelta kemWords}
      {deltas : List (ProofBoundNoteDelta kemWords)}
      {table pad : Nat → Word} {batches : List CertifiedDeltaBatch}
      (hcap : n ≤ 64)
      (hshaped : δ.Shaped)
      (hroom : (deltaSubcubeWords δ).length + 1 ≤ 2 ^ n)
      (hsub : ∀ i < 2 ^ n, table i = deltaSubcube δ pad i)
      (hstep : applyNoteDelta s₀ δ = some s₁)
      (hrest : DeltaChain n d kemWords s₁ s₂ deltas batches) :
      DeltaChain n d kemWords s₀ s₂ (δ :: deltas)
        (⟨s₀.seq, table, recoveryDeltaDigest δ⟩ :: batches)

theorem applyNoteDelta_effects {d kemWords : Nat} {s s' : PoolState d}
    {delta : ProofBoundNoteDelta kemWords} (h : applyNoteDelta s delta = some s') :
    s'.seq = s.seq + 1 ∧
    s'.epoch = delta.epoch.toNat ∧
    s.epoch ≤ s'.epoch ∧
    s'.commitments = s.commitments ++ delta.newCommitments ∧
    s'.spent = s.spent ++ delta.newNullifiers ∧
    s'.pending = applyPendingClears s.pending delta.pendingClears ∧
    s'.reserve0 = delta.reserve0 ∧
    s'.reserve1 = delta.reserve1 ∧
    delta.seq.toNat = s.seq + 1 ∧
    delta.prePoolRoot = s.poolRoot ∧
    delta.postPoolRoot = s'.poolRoot ∧
    delta.preNullifierRoot = s.nullifierAcc ∧
    delta.postNullifierRoot = s'.nullifierAcc := by
  unfold applyNoteDelta at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hc.2.1, rfl, rfl, rfl, rfl, rfl, hc.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2⟩
  · cases h

theorem foldDeltaTables_of_chain {n d kemWords : Nat}
    {s₀ sEnd : PoolState d} {deltas : List (ProofBoundNoteDelta kemWords)}
    {batches : List CertifiedDeltaBatch}
    (hchain : DeltaChain n d kemWords s₀ sEnd deltas batches) :
    ∀ recs,
      foldDeltaTables n d kemWords s₀ recs batches =
        some (sEnd, recs ++ deltas.flatMap ProofBoundNoteDelta.seedRecoveries) := by
  induction hchain with
  | nil s =>
    intro recs
    simp [foldDeltaTables]
  | cons hcap hshaped hroom hsub hstep hrest ih =>
    intro recs
    simp only [foldDeltaTables, foldDeltaStep, ite_true,
      readDeltaSubcube_exact n _ _ _ hcap hshaped hroom hsub, hstep,
      ih, List.flatMap_cons, List.append_assoc]

theorem deltaChain_frontier_and_spent {n d kemWords : Nat}
    {s₀ sEnd : PoolState d} {deltas : List (ProofBoundNoteDelta kemWords)}
    {batches : List CertifiedDeltaBatch}
    (hchain : DeltaChain n d kemWords s₀ sEnd deltas batches) :
    sEnd.seq = s₀.seq + deltas.length ∧
    sEnd.commitments = s₀.commitments ++ deltas.flatMap ProofBoundNoteDelta.newCommitments ∧
    sEnd.spent = s₀.spent ++ deltas.flatMap ProofBoundNoteDelta.newNullifiers ∧
    sEnd.nullifierAcc = nfAccFold s₀.nullifierAcc (deltas.flatMap ProofBoundNoteDelta.newNullifiers) := by
  induction hchain with
  | nil s =>
    simp [PoolState.nullifierAcc, nfAccFold]
  | cons _ _ _ _ hstep hrest ih =>
    obtain ⟨hseq, _, _, hcm, hsp, _, _, _, _, _, _, _, _⟩ := applyNoteDelta_effects hstep
    obtain ⟨ihSeq, ihCm, ihSp, ihAcc⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ihSeq, hseq, List.length_cons]; omega
    · rw [ihCm, hcm, List.flatMap_cons, List.append_assoc]
    · rw [ihSp, hsp, List.flatMap_cons, List.append_assoc]
    · rw [ihAcc, List.flatMap_cons, nfAccFold_append]
      unfold PoolState.nullifierAcc at *
      rw [hsp, nfAccFold_append]

/-- **Main Reconstruction Theorem (`delta_fold_reconstructs_full_pool_and_seed_notes`):**
    Folding certified per-batch Stage-0 ZODA subcube deltas `[0..k]` starting from genesis
    deterministically reconstructs:
    1. The exact `PoolState` (`finalState = sFinal`: exact `seq = deltas.length`, `epoch`,
       commitment frontier, `poolRoot`, nullifier log, `nullifierAcc`, reserves, and `pending`),
    2. **100% Completeness of Seed-Only Recovery:** every note belonging to `holder` whose
       recovery entry appeared in any batch `δ ∈ deltas` and whose nullifier is not in
       `sFinal.spent` is recovered into `unspent` without any local wallet cache,
    3. **100% Soundness of Seed-Only Recovery:** every note in `unspent` is genuinely committed
       in `sFinal.commitments` at `leafIdx`, owned by `holder`, and strictly unspent. -/
theorem delta_fold_reconstructs_full_pool_and_seed_notes
    {n d kemWords : Nat} (scope : List Word) (holder : SeedHolder kemWords)
    {sFinal : PoolState d} {deltas : List (ProofBoundNoteDelta kemWords)}
    {batches : List CertifiedDeltaBatch}
    (hchain : DeltaChain n d kemWords PoolState.empty sFinal deltas batches) :
    ∃ unspent,
      foldAuthenticatedDeltas n d kemWords scope holder batches = some (sFinal, unspent) ∧
      sFinal.seq = deltas.length ∧
      sFinal.commitments = deltas.flatMap ProofBoundNoteDelta.newCommitments ∧
      sFinal.spent = deltas.flatMap ProofBoundNoteDelta.newNullifiers ∧
      (∀ δ ∈ deltas, ∀ e ∈ δ.seedRecoveries, ∀ note guard,
        holder.openEntry e = some (note, guard) →
        note.cm = e.cm →
        note.owner = ownerRoot5 (pkPrf5 holder.skSpend) guard →
        sFinal.commitments[e.leafIdx.toNat]? = some e.cm →
        note5Nullifier holder.skSpend e.cm e.leafIdx scope ∉ sFinal.spent.map Prod.fst →
        (note, guard, e.leafIdx) ∈ unspent) ∧
      (∀ note guard leafIdx, (note, guard, leafIdx) ∈ unspent →
        ∃ δ ∈ deltas, ∃ e ∈ δ.seedRecoveries,
          holder.openEntry e = some (note, guard) ∧
          note.cm = e.cm ∧ leafIdx = e.leafIdx ∧
          note.owner = ownerRoot5 (pkPrf5 holder.skSpend) guard ∧
          sFinal.commitments[leafIdx.toNat]? = some note.cm ∧
          note5Nullifier holder.skSpend note.cm leafIdx scope ∉ sFinal.spent.map Prod.fst) := by
  have hfold := foldDeltaTables_of_chain hchain []
  simp only [List.nil_append] at hfold
  obtain ⟨hseq, hcm, hsp, _⟩ := deltaChain_frontier_and_spent hchain
  simp only [PoolState.empty, Nat.zero_add, List.nil_append] at hseq hcm hsp
  refine ⟨(deltas.flatMap ProofBoundNoteDelta.seedRecoveries).filterMap
      (verifyRecoveredNote d scope holder sFinal), ?_, hseq, hcm, hsp, ?_, ?_⟩
  · unfold foldAuthenticatedDeltas
    rw [hfold]
    rfl
  · intro δ hδ e he note guard hopen hncm hown hslot hfresh
    apply List.mem_filterMap.2
    refine ⟨e, List.mem_flatMap.2 ⟨δ, hδ, he⟩, ?_⟩
    simp [verifyRecoveredNote, hopen, hncm, hown, hslot, hfresh]
  · intro note guard leafIdx hmem
    obtain ⟨e, heFlat, hres⟩ := List.mem_filterMap.1 hmem
    obtain ⟨δ, hδ, he⟩ := List.mem_flatMap.1 heFlat
    unfold verifyRecoveredNote at hres
    cases ho : holder.openEntry e with
    | none => rw [ho] at hres; cases hres
    | some pair =>
      rcases pair with ⟨n', g'⟩
      simp only [ho] at hres
      split at hres
      · rename_i hc
        obtain ⟨hncm, hown, hslot, hfresh⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        exact ⟨δ, hδ, e, he, ho, hncm, rfl, hown, by rw [hncm]; exact hslot, by rw [hncm]; exact hfresh⟩
      · cases hres

/-- **Malformed Sender-Chosen Records Never Block Unrelated Honest Notes:**
    If an adversarial sender injects malformed/unopenable/wrong-commitment recovery entries `bad`
    into a batch alongside honest entries `good`, every entry in `bad` is rejected by
    `verifyRecoveredNote` and every honest unspent note in `good` is still recovered identically. -/
theorem malformed_recovery_record_does_not_block_honest_notes
    {d kemWords : Nat} (scope : List Word) (holder : SeedHolder kemWords) (s : PoolState d)
    (good bad : List (SeedRecoveryEntry kemWords))
    (hbad : ∀ b ∈ bad, verifyRecoveredNote d scope holder s b = none) :
    (good ++ bad).filterMap (verifyRecoveredNote d scope holder s) =
      good.filterMap (verifyRecoveredNote d scope holder s) ∧
    (bad ++ good).filterMap (verifyRecoveredNote d scope holder s) =
      good.filterMap (verifyRecoveredNote d scope holder s) := by
  have hnil : bad.filterMap (verifyRecoveredNote d scope holder s) = [] := by
    induction bad with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.filterMap_cons, hbad b List.mem_cons_self]
      exact ih (fun x hx => hbad x (List.mem_cons_of_mem _ hx))
  constructor
  · rw [List.filterMap_append, hnil, List.append_nil]
  · rw [List.filterMap_append, hnil, List.nil_append]

/-! ### `#tooth` Control: Modified or Omitted Recovery Record Breaks `recoveryDeltaDigest` -/

/-- Legacy unproved pool-only digest (`SSQEXIT1` contrast): commits only to pool commitments,
    nullifiers, reserves, and pending clears, leaving `seedRecoveries` completely outside the digest. -/
def unprovedPoolOnlyDigest {kemWords : Nat} (d : ProofBoundNoteDelta kemWords) : List Word :=
  recoveryDeltaDigest (kemWords := kemWords) { d with seedRecoveries := [] }

/-- **Control (`#tooth`):**
    1. Under `recoveryDeltaDigest`: omitting any `SeedRecoveryEntry` (e.g. dropping the list to
       `[]` when nonempty) OR modifying any word of any `SeedRecoveryEntry` yields a different
       delta `d' ≠ d`, so `recoveryDeltaDigest d' = recoveryDeltaDigest d` is impossible without
       exhibiting a concrete `TurboSHAKE256` collision `Collide Q` over their hashed blocks.
    2. Under the legacy unproved pool-only digest (`unprovedPoolOnlyDigest`, modeling `SSQEXIT1`),
       dropping ALL `seedRecoveries` or replacing them with arbitrary corrupted records leaves the
       digest identically unchanged (`rfl`). -/
#tooth tooth_recovery_record_tamper_or_omission :
    ∀ {Q : Asked} {kemWords : Nat} (d d' : ProofBoundNoteDelta kemWords),
      d.Shaped → d'.Shaped →
      (deltaSubcubeWords d).length < 2 ^ 64 →
      (deltaSubcubeWords d').length < 2 ^ 64 →
      (∀ tag blk, deltaDigestQueries d tag blk → Q tag blk) →
      (∀ tag blk, deltaDigestQueries d' tag blk → Q tag blk) →
      d' = { d with seedRecoveries := d'.seedRecoveries } →
      d'.seedRecoveries ≠ d.seedRecoveries →
      (recoveryDeltaDigest d' = recoveryDeltaDigest d → Collide Q) ∧
      unprovedPoolOnlyDigest d' = unprovedPoolOnlyDigest d := by
  intro Q kemWords d d' hd hd' hc hc' hq hq' hsame hdiff
  constructor
  · intro heq
    rcases recoveryDeltaDigest_binds_delta hd' hd hc' hc hq' hq heq with eqD | col
    · exact absurd (congrArg ProofBoundNoteDelta.seedRecoveries eqD) hdiff
    · exact col
  · rw [hsame]
    rfl

/-! ### Axiom Hygiene Gate -/

#assert_std_axioms
  oob_and_delta_tags_pairwise_distinct
  single_block_byte_budgets
  verifyQuadPath_components verifyQuadPath_implies_member
  mkAuthentic_authentic
  capId_and_spendTag_bind_all_params
  registerOobCap_preserves_valid
  capStep_valid replayCaps_valid first_registration replay_claim
  authentic_caps_same_nullifier_binds_params
  noncap_joinsplit_no_double_spend
  tooth_unchecked_noncap_joinsplit_allows_double_spend
  unified_spendTag_mutual_exclusion
  oob_expiry_boundary_semantics
  oob_early_reclaim_or_wrong_key_rejected
  oob_claim_and_joinsplit_mutual_exclusion
  oob_faerie_gold_free
  spendOobCap_implies_onchain_note
  tooth_phantom_cap_absent_from_pool_refused
  tooth_oob_separate_nullifiers_allow_double_claim
  takeWords_append
  takeMany_encode
  decodeDeltaWords_encode
  deltaSubcubeWords_inj
  readDeltaSubcube_exact
  deltaWordFold_length
  deltaWordFold_append_singleton
  deltaWordQueries_append_singleton
  deltaWordFold_inj
  recoveryDeltaDigest_binds_delta
  delta_reorder_duplicate_truncate_or_splice_breaks_digest
  nfAccFold_append
  applyNoteDelta_effects
  applyNoteDelta_rejects_seq_and_epoch_violations
  foldDeltaTables_of_chain
  deltaChain_frontier_and_spent
  delta_fold_reconstructs_full_pool_and_seed_notes
  malformed_recovery_record_does_not_block_honest_notes
  tooth_recovery_record_tamper_or_omission

end PanZk.Pool.OobCapabilityAndZodaRecovery
