-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# `DRGPVLT4` Zero-Knowledge Pool Spend Gate (`PQVERF02` Receipt Verification)

Models `crates/dreggference-wire/src/anon_pool.rs` and
`crates/dreggference-program/src/{processor.rs, pq_tab.rs}`:
1. Exact packed wire layouts for `AnonPoolState` (`DRGPOOL2`, `9,974 B`), `PoolVaultState`
   (`DRGPVLT4`, `136 B`), `PoolNullifierRecord` (`DRGPNUL1`, `152 B`), `PoolOpenClaim` (`201 B`),
   `spend_public_io` (`122 B`), and `PQVERF02` receipts (`80 B`), together with byte-level codec
   injectivity.
2. `PoolSpendGate { verifierProgram, spendVkDigest }` pinned immutably at `INIT_ANON_POOL`:
   every accepted `OPEN_ANON_POOL_TAB` requires a well-formed `PQVERF02` receipt returned by the
   pinned verifier program for the pinned spend verifying key and the claim's exact statements root
   (`zkPoolSpend_requires_pinned_verifier_and_vk`).
3. Cross-program and cross-claim replay rejection (`zkPoolSpend_cross_program_replay_rejected`,
   `zkPoolSpend_claim_or_program_replay_rejected`): because `spend_binding = keccak256("DRGPOOL2/ZK_SPEND/v1" || program_id || claim)` enters the statements root, replaying a receipt against any
   other settlement program or claim either fails `checkSpendReceipt` or constructively yields an
   explicit `Keccak` collision.
4. Pool ledger state machine (`PoolState`): single-use nullifier enforcement across arbitrary
   traces (`zkPoolSpend_nullifier_single_use`), exact lamport liability & rent-floor conservation
   (`zkPoolSpend_liability_conserved`), and the `4,096`-deposit checkpoint-ring eviction floor
   (`checkpoint_eviction_requires_4096_deposits`).
-/

namespace Dreggference.ZkPoolSpend

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Protocol Constants & Exact Wire Layouts -/

/-- Canonical all-zero 32-byte digest (`[0u8; 32]`). -/
def zero32 : Digest32 := Vector.replicate 32 (0 : UInt8)

/-- `POOL_SPEND_BINDING_DOMAIN = b"DRGPOOL2/ZK_SPEND/v1"` (`20 B`). -/
def poolSpendBindingDomain : List UInt8 :=
  [68, 82, 71, 80, 79, 79, 76, 50, 47, 90, 75, 95, 83, 80, 69, 78, 68, 47, 118, 49]

/-- `ZK_RECEIPT_MAGIC = b"PQVERF02"` (`8 B`). -/
def zkReceiptMagic : Vector UInt8 8 :=
  ⟨#[80, 81, 86, 69, 82, 70, 48, 50], by decide⟩

/-- `POOL_VAULT_DISC = b"DRGPVLT4"` (`8 B`). -/
def poolVaultDisc : Vector UInt8 8 :=
  ⟨#[68, 82, 71, 80, 86, 76, 84, 52], by decide⟩

/-- `POOL_NULLIFIER_DISC = b"DRGPNUL1"` (`8 B`). -/
def poolNullifierDisc : Vector UInt8 8 :=
  ⟨#[68, 82, 71, 80, 78, 85, 76, 49], by decide⟩

def anonPoolDepth : Nat := 20
def recentRootsCap : Nat := 224
def checkpointRootsCap : Nat := 64
def checkpointInterval : Nat := 64
def poolSpendPubWords : Nat := 12
def zkReceiptTier : UInt8 := 1

theorem anonPoolState_len_exact :
    8 + 32 + 32 + 8 + 32 + 1 + 1 + 4 +
      anonPoolDepth * 32 + recentRootsCap * 32 + checkpointRootsCap * 32 = 9974 ∧
    9974 ≤ 10240 := by
  decide

/-- Pinned zero-knowledge spend gate stored inside `DRGPVLT4`, fixed at `INIT_ANON_POOL`. -/
structure PoolSpendGate where
  verifierProgram : Digest32
  spendVkDigest : Digest32
  deriving DecidableEq

/-- `PoolSpendGate::validate`: both fields non-zero. -/
def PoolSpendGate.valid (g : PoolSpendGate) : Prop :=
  g.verifierProgram ≠ zero32 ∧ g.spendVkDigest ≠ zero32

instance (g : PoolSpendGate) : Decidable g.valid := by
  unfold PoolSpendGate.valid; exact inferInstance

/-- Packed `DRGPVLT4` pool vault account (`136 B`). -/
structure PoolVaultAccount where
  poolId : Digest32
  liabilityLamports : UInt64
  totalDeposits : UInt64
  totalOpens : UInt64
  bump : UInt8
  pad : Vector UInt8 7
  gate : PoolSpendGate
  deriving DecidableEq

def encodePoolVault (disc : Vector UInt8 8) (v : PoolVaultAccount) : List UInt8 :=
  disc.toList ++ v.poolId.toList ++
  leBytes v.liabilityLamports.toNat 8 ++ leBytes v.totalDeposits.toNat 8 ++
  leBytes v.totalOpens.toNat 8 ++ [v.bump] ++ v.pad.toList ++
  v.gate.verifierProgram.toList ++ v.gate.spendVkDigest.toList

theorem poolVault_encoded_length (disc : Vector UInt8 8) (v : PoolVaultAccount) :
    (encodePoolVault disc v).length = 136 := by
  simp [encodePoolVault, leBytes_length]

/-- Packed `DRGPNUL1` spent-nullifier PDA record (`152 B`). -/
structure PoolNullifierRecord where
  poolId : Digest32
  nullifier : Digest32
  chanNym : Digest32
  channelPda : Digest32
  spentSlot : UInt64
  bump : UInt8
  pad : Vector UInt8 7
  deriving DecidableEq

def encodePoolNullifier (disc : Vector UInt8 8) (n : PoolNullifierRecord) : List UInt8 :=
  disc.toList ++ n.poolId.toList ++ n.nullifier.toList ++
  n.chanNym.toList ++ n.channelPda.toList ++
  leBytes n.spentSlot.toNat 8 ++ [n.bump] ++ n.pad.toList

theorem poolNullifier_encoded_length (disc : Vector UInt8 8) (n : PoolNullifierRecord) :
    (encodePoolNullifier disc n).length = 152 := by
  simp [encodePoolNullifier, leBytes_length]

/-- Public claim checked when opening an unlinkable escrow from `DRGPOOL2` (`201 B`). -/
structure PoolOpenClaim where
  poolId : Digest32
  depth : UInt8
  poolRoot : Digest32
  ticketNonce : Digest32
  nullifier : Digest32
  chanNym : Digest32
  channelPda : Digest32
  amount : UInt64
  deriving DecidableEq

def encodePoolOpenClaim (c : PoolOpenClaim) : List UInt8 :=
  c.poolId.toList ++ [c.depth] ++ c.poolRoot.toList ++ c.ticketNonce.toList ++
  c.nullifier.toList ++ c.chanNym.toList ++ c.channelPda.toList ++
  leBytes c.amount.toNat 8

theorem poolOpenClaim_encoded_length (c : PoolOpenClaim) :
    (encodePoolOpenClaim c).length = 201 := by
  simp [encodePoolOpenClaim, leBytes_length]

theorem poolOpenClaim_encode_injective {c₁ c₂ : PoolOpenClaim}
    (h : encodePoolOpenClaim c₁ = encodePoolOpenClaim c₂) : c₁ = c₂ := by
  unfold encodePoolOpenClaim at h
  simp only [List.append_assoc] at h
  have h1 := append_eq_of_len_eq (by simp) h
  have h2 := append_eq_of_len_eq (by simp : ([c₁.depth] : List UInt8).length = [c₂.depth].length) h1.2
  have h3 := append_eq_of_len_eq (by simp) h2.2
  have h4 := append_eq_of_len_eq (by simp) h3.2
  have h5 := append_eq_of_len_eq (by simp) h4.2
  have h6 := append_eq_of_len_eq (by simp) h5.2
  have h7 := append_eq_of_len_eq (by simp) h6.2
  cases c₁; cases c₂
  dsimp only at *
  have hPool := vector_eq_of_toList_eq h1.1
  have hDepth : _ = _ := (List.cons.inj h2.1).1
  have hRoot := vector_eq_of_toList_eq h3.1
  have hNonce := vector_eq_of_toList_eq h4.1
  have hNull := vector_eq_of_toList_eq h5.1
  have hNym := vector_eq_of_toList_eq h6.1
  have hChan := vector_eq_of_toList_eq h7.1
  have hAmt := leBytes_u64_injective h7.2
  subst hPool; subst hDepth; subst hRoot; subst hNonce; subst hNull; subst hNym; subst hChan; subst hAmt
  rfl

/-! ## 2. Spend Binding, Public-I/O Encoding & `PQVERF02` Receipt Verification -/

/-- Exact `253 B` Keccak-256 preimage for `PoolOpenClaim::spend_binding`:
    `"DRGPOOL2/ZK_SPEND/v1" (20 B) || program_id (32 B) || claim.to_bytes() (201 B)`. -/
def spendBindingPreimage (programId : Digest32) (c : PoolOpenClaim) : List UInt8 :=
  poolSpendBindingDomain ++ programId.toList ++ encodePoolOpenClaim c

theorem spendBindingPreimage_length (programId : Digest32) (c : PoolOpenClaim) :
    (spendBindingPreimage programId c).length = 253 := by
  simp [spendBindingPreimage, poolSpendBindingDomain, poolOpenClaim_encoded_length]

theorem spendBindingPreimage_injective {p₁ p₂ : Digest32} {c₁ c₂ : PoolOpenClaim}
    (h : spendBindingPreimage p₁ c₁ = spendBindingPreimage p₂ c₂) :
    p₁ = p₂ ∧ c₁ = c₂ := by
  unfold spendBindingPreimage at h
  simp only [List.append_assoc] at h
  have h1 := append_eq_of_len_eq rfl h
  have h2 := append_eq_of_len_eq (by simp) h1.2
  exact ⟨vector_eq_of_toList_eq h2.1, poolOpenClaim_encode_injective h2.2⟩

/-- `PoolOpenClaim::spend_binding(program_id)` parameterized over an arbitrary hash function. -/
def spendBinding (keccak : List UInt8 → Digest32) (programId : Digest32) (c : PoolOpenClaim) :
    Digest32 :=
  keccak (spendBindingPreimage programId c)

/-- Encode one 32-byte digest as four `(word_index_le16 || word_le64)` public-I/O entries
    (`40 B`), matching `PoolOpenClaim::spend_public_io`. -/
def encodeDigestAsWords (baseIdx : Nat) (d : Digest32) : List UInt8 :=
  let bs := d.toList
  leBytes baseIdx 2 ++ bs.take 8 ++
  leBytes (baseIdx + 1) 2 ++ (bs.drop 8).take 8 ++
  leBytes (baseIdx + 2) 2 ++ (bs.drop 16).take 8 ++
  leBytes (baseIdx + 3) 2 ++ (bs.drop 24).take 8

theorem encodeDigestAsWords_length (baseIdx : Nat) (d : Digest32) :
    (encodeDigestAsWords baseIdx d).length = 40 := by
  have hlen : d.toList.length = 32 := d.size_toArray
  simp [encodeDigestAsWords, leBytes_length, hlen]

private theorem list_take8_chunks_eq {xs ys : List UInt8}
    (hx : xs.length = 32) (hy : ys.length = 32)
    (h0 : xs.take 8 = ys.take 8)
    (h1 : (xs.drop 8).take 8 = (ys.drop 8).take 8)
    (h2 : (xs.drop 16).take 8 = (ys.drop 16).take 8)
    (h3 : (xs.drop 24).take 8 = (ys.drop 24).take 8) :
    xs = ys := by
  have reassemble : ∀ (zs : List UInt8), zs.length = 32 →
      zs = zs.take 8 ++ (zs.drop 8).take 8 ++ (zs.drop 16).take 8 ++ (zs.drop 24).take 8 := by
    intro zs hz
    have ha : zs = zs.take 8 ++ zs.drop 8 := (List.take_append_drop 8 zs).symm
    have hb : zs.drop 8 = (zs.drop 8).take 8 ++ zs.drop 16 := by
      have := (List.take_append_drop 8 (zs.drop 8)).symm
      simpa [List.drop_drop] using this
    have hc : zs.drop 16 = (zs.drop 16).take 8 ++ zs.drop 24 := by
      have := (List.take_append_drop 8 (zs.drop 16)).symm
      simpa [List.drop_drop] using this
    have hd : zs.drop 24 = (zs.drop 24).take 8 := by
      have hlen24 : (zs.drop 24).length = 8 := by simp [hz]
      exact (List.take_of_length_le (by omega)).symm
    calc zs = zs.take 8 ++ zs.drop 8 := ha
      _ = zs.take 8 ++ ((zs.drop 8).take 8 ++ zs.drop 16) := congrArg (zs.take 8 ++ ·) hb
      _ = zs.take 8 ++ ((zs.drop 8).take 8 ++ ((zs.drop 16).take 8 ++ zs.drop 24)) :=
          congrArg (fun t => zs.take 8 ++ ((zs.drop 8).take 8 ++ t)) hc
      _ = zs.take 8 ++ ((zs.drop 8).take 8 ++ ((zs.drop 16).take 8 ++ (zs.drop 24).take 8)) :=
          congrArg (fun t => zs.take 8 ++ ((zs.drop 8).take 8 ++ ((zs.drop 16).take 8 ++ t))) hd
      _ = zs.take 8 ++ (zs.drop 8).take 8 ++ (zs.drop 16).take 8 ++ (zs.drop 24).take 8 := by
          simp only [List.append_assoc]
  rw [reassemble xs hx, reassemble ys hy, h0, h1, h2, h3]

theorem encodeDigestAsWords_injective {baseIdx : Nat} {d₁ d₂ : Digest32}
    (h : encodeDigestAsWords baseIdx d₁ = encodeDigestAsWords baseIdx d₂) :
    d₁ = d₂ := by
  unfold encodeDigestAsWords at h
  simp only [List.append_assoc] at h
  have hl1 : d₁.toList.length = 32 := d₁.size_toArray
  have hl2 : d₂.toList.length = 32 := d₂.size_toArray
  have a0 := append_eq_of_len_eq (by simp [leBytes_length]) h
  have a1 := append_eq_of_len_eq (by simp [hl1, hl2]) a0.2
  have a2 := append_eq_of_len_eq (by simp [leBytes_length]) a1.2
  have a3 := append_eq_of_len_eq (by simp [hl1, hl2]) a2.2
  have a4 := append_eq_of_len_eq (by simp [leBytes_length]) a3.2
  have a5 := append_eq_of_len_eq (by simp [hl1, hl2]) a4.2
  have a6 := append_eq_of_len_eq (by simp [leBytes_length]) a5.2
  exact vector_eq_of_toList_eq (list_take8_chunks_eq hl1 hl2 a1.1 a3.1 a5.1 a6.2)

/-- Exact `122 B` verifier public-I/O block (`PoolOpenClaim::spend_public_io`). -/
def encodeSpendPublicIo (poolRoot nullifier binding : Digest32) : List UInt8 :=
  leBytes poolSpendPubWords 2 ++
  encodeDigestAsWords 0 poolRoot ++
  encodeDigestAsWords 4 nullifier ++
  encodeDigestAsWords 8 binding

theorem encodeSpendPublicIo_length (r nf b : Digest32) :
    (encodeSpendPublicIo r nf b).length = 122 := by
  simp [encodeSpendPublicIo, leBytes_length, encodeDigestAsWords_length]

theorem encodeSpendPublicIo_injective {r₁ r₂ nf₁ nf₂ b₁ b₂ : Digest32}
    (h : encodeSpendPublicIo r₁ nf₁ b₁ = encodeSpendPublicIo r₂ nf₂ b₂) :
    r₁ = r₂ ∧ nf₁ = nf₂ ∧ b₁ = b₂ := by
  unfold encodeSpendPublicIo at h
  simp only [List.append_assoc] at h
  have h1 := append_eq_of_len_eq (by simp [leBytes_length]) h
  have h2 := append_eq_of_len_eq (by simp [encodeDigestAsWords_length]) h1.2
  have h3 := append_eq_of_len_eq (by simp [encodeDigestAsWords_length]) h2.2
  exact ⟨encodeDigestAsWords_injective h2.1,
         encodeDigestAsWords_injective h3.1,
         encodeDigestAsWords_injective h3.2⟩

/-- Exact `34 B` preimage of `PoolOpenClaim::spend_statements_root`:
    `1_le16 || keccak256(spend_public_io)`. -/
def spendStatementsRootPreimage (keccak : List UInt8 → Digest32) (programId : Digest32)
    (c : PoolOpenClaim) : List UInt8 :=
  leBytes 1 2 ++
  (keccak (encodeSpendPublicIo c.poolRoot c.nullifier (spendBinding keccak programId c))).toList

theorem spendStatementsRootPreimage_length (keccak : List UInt8 → Digest32)
    (programId : Digest32) (c : PoolOpenClaim) :
    (spendStatementsRootPreimage keccak programId c).length = 34 := by
  simp [spendStatementsRootPreimage, leBytes_length]

/-- `PoolOpenClaim::spend_statements_root(program_id)`. -/
def spendStatementsRoot (keccak : List UInt8 → Digest32) (programId : Digest32)
    (c : PoolOpenClaim) : Digest32 :=
  keccak (spendStatementsRootPreimage keccak programId c)

/-- Verified-proof receipt returned by the pinned verifier program (`PQVERF02`, `80 B`). -/
structure ZkReceipt where
  magic : Vector UInt8 8
  vkDigest : Digest32
  statementsRoot : Digest32
  batchCount : UInt16
  tier : UInt8
  reserved : UInt8
  proofLen : UInt32
  deriving DecidableEq

def encodeZkReceipt (r : ZkReceipt) : List UInt8 :=
  r.magic.toList ++ r.vkDigest.toList ++ r.statementsRoot.toList ++
  leBytes r.batchCount.toNat 2 ++ [r.tier, r.reserved] ++ leBytes r.proofLen.toNat 4

theorem zkReceipt_encoded_length (r : ZkReceipt) : (encodeZkReceipt r).length = 80 := by
  simp [encodeZkReceipt, leBytes_length]

/-- `check_spend_receipt` of `anon_pool.rs`: accepts iff `returningProgram` is the vault's pinned
    verifier program, the `80 B` receipt is well-formed `PQVERF02` at `tier = 1`, `batchCount = 1`,
    `reserved = 0`, `vkDigest` matches the vault's pinned spend verifying key, and `statementsRoot`
    matches this `(programId, claim)` pair. -/
def checkSpendReceipt (keccak : List UInt8 → Digest32) (gate : PoolSpendGate)
    (claim : PoolOpenClaim) (programId returningProgram : Digest32) (receipt : ZkReceipt) : Bool :=
  (returningProgram == gate.verifierProgram) &&
  (receipt.magic == zkReceiptMagic) &&
  (receipt.reserved == 0) &&
  (receipt.vkDigest == gate.spendVkDigest) &&
  (receipt.batchCount == 1) &&
  (receipt.tier == zkReceiptTier) &&
  (receipt.statementsRoot == spendStatementsRoot keccak programId claim)

/-- **Pinned verifier and verifying-key soundness:**
    1. Every receipt accepted by `checkSpendReceipt` must come from `gate.verifierProgram`, carry
       `gate.spendVkDigest`, have magic `"PQVERF02"`, `batchCount = 1`, `tier = 1`, `reserved = 0`,
       and match `spendStatementsRoot keccak programId claim`.
    2. Substituting any other returning program `p ≠ gate.verifierProgram` or any other verifying
       key `vk ≠ gate.spendVkDigest` is deterministically rejected. -/
theorem zkPoolSpend_requires_pinned_verifier_and_vk
    (keccak : List UInt8 → Digest32) (gate : PoolSpendGate) (claim : PoolOpenClaim)
    (programId returningProgram : Digest32) (receipt : ZkReceipt) :
    (checkSpendReceipt keccak gate claim programId returningProgram receipt = true →
      returningProgram = gate.verifierProgram ∧
      receipt.vkDigest = gate.spendVkDigest ∧
      receipt.magic = zkReceiptMagic ∧
      receipt.reserved = 0 ∧
      receipt.batchCount = 1 ∧
      receipt.tier = zkReceiptTier ∧
      receipt.statementsRoot = spendStatementsRoot keccak programId claim) ∧
    (∀ badProg, badProg ≠ gate.verifierProgram →
      checkSpendReceipt keccak gate claim programId badProg receipt = false) ∧
    (∀ badVk, badVk ≠ gate.spendVkDigest →
      checkSpendReceipt keccak gate claim programId returningProgram
        { receipt with vkDigest := badVk } = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [checkSpendReceipt, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro badProg hNe
    unfold checkSpendReceipt
    have hBeq : (badProg == gate.verifierProgram) = false := beq_false_of_ne hNe
    simp [hBeq]
  · intro badVk hNe
    unfold checkSpendReceipt
    have hBeq : (badVk == gate.spendVkDigest) = false := beq_false_of_ne hNe
    simp [hBeq]

/-! ## 3. Constructive Collision Extractor & Cross-Program / Cross-Claim Replay Rejection -/

/-- Explicit collision witness for a byte-slice hash function (`Keccak-256`). -/
def IsKeccakCollision (keccak : List UInt8 → Digest32) (w : List UInt8 × List UInt8) : Prop :=
  w.1 ≠ w.2 ∧ keccak w.1 = keccak w.2

/-- Constructively extract the exact colliding Keccak preimage pair (`spend_binding` 253 B,
    `spend_public_io` 122 B, or `spend_statements_root` 34 B) whenever two distinct
    `(programId, claim)` pairs yield the same `spendStatementsRoot`. -/
def extractSpendCollision (keccak : List UInt8 → Digest32)
    (p₁ : Digest32) (c₁ : PoolOpenClaim) (p₂ : Digest32) (c₂ : PoolOpenClaim) :
    Option (List UInt8 × List UInt8) :=
  let b₁ := spendBinding keccak p₁ c₁
  let b₂ := spendBinding keccak p₂ c₂
  let io₁ := encodeSpendPublicIo c₁.poolRoot c₁.nullifier b₁
  let io₂ := encodeSpendPublicIo c₂.poolRoot c₂.nullifier b₂
  let hIo₁ := keccak io₁
  let hIo₂ := keccak io₂
  if p₁ = p₂ ∧ c₁ = c₂ then none
  else if b₁ = b₂ then
    some (spendBindingPreimage p₁ c₁, spendBindingPreimage p₂ c₂)
  else if hIo₁ = hIo₂ then
    some (io₁, io₂)
  else if spendStatementsRoot keccak p₁ c₁ = spendStatementsRoot keccak p₂ c₂ then
    some (spendStatementsRootPreimage keccak p₁ c₁, spendStatementsRootPreimage keccak p₂ c₂)
  else none

theorem extractSpendCollision_sound (keccak : List UInt8 → Digest32)
    {p₁ p₂ : Digest32} {c₁ c₂ : PoolOpenClaim}
    (hDiff : p₁ ≠ p₂ ∨ c₁ ≠ c₂)
    (hSameRoot : spendStatementsRoot keccak p₁ c₁ = spendStatementsRoot keccak p₂ c₂) :
    match extractSpendCollision keccak p₁ c₁ p₂ c₂ with
    | some w => IsKeccakCollision keccak w
    | none => False := by
  unfold extractSpendCollision
  dsimp only
  have hNotEq : ¬ (p₁ = p₂ ∧ c₁ = c₂) := by
    intro ⟨hp, hc⟩
    cases hDiff with
    | inl h => exact h hp
    | inr h => exact h hc
  rw [ite_eq_right hNotEq]
  by_cases hBind : spendBinding keccak p₁ c₁ = spendBinding keccak p₂ c₂
  · rw [ite_eq_left hBind]
    refine ⟨?_, hBind⟩
    intro hPreEq
    exact hNotEq (spendBindingPreimage_injective hPreEq)
  · rw [ite_eq_right hBind]
    by_cases hIoHash :
        keccak (encodeSpendPublicIo c₁.poolRoot c₁.nullifier (spendBinding keccak p₁ c₁)) =
        keccak (encodeSpendPublicIo c₂.poolRoot c₂.nullifier (spendBinding keccak p₂ c₂))
    · rw [ite_eq_left hIoHash]
      refine ⟨?_, hIoHash⟩
      intro hIoEq
      exact hBind (encodeSpendPublicIo_injective hIoEq).2.2
    · rw [ite_eq_right hIoHash, ite_eq_left hSameRoot]
      refine ⟨?_, hSameRoot⟩
      intro hRootPreEq
      unfold spendStatementsRootPreimage at hRootPreEq
      have hSuf := (append_eq_of_len_eq (by simp [leBytes_length]) hRootPreEq).2
      exact hIoHash (vector_eq_of_toList_eq hSuf)

/-- **General cross-program & cross-claim replay rejection:**
    Any `PQVERF02` receipt accepted for `(programId₁, claim₁)` cannot be replayed on any distinct
    `(programId₂, claim₂)` (different settlement program, pool, escrow, amount, or nullifier) —
    either `checkSpendReceipt` rejects it or `extractSpendCollision` returns an explicit `Keccak`
    collision. -/
theorem zkPoolSpend_claim_or_program_replay_rejected
    (keccak : List UInt8 → Digest32) (gate₁ gate₂ : PoolSpendGate)
    (p₁ p₂ ret₁ ret₂ : Digest32) (c₁ c₂ : PoolOpenClaim) (receipt : ZkReceipt)
    (hAcc₁ : checkSpendReceipt keccak gate₁ c₁ p₁ ret₁ receipt = true)
    (hDiff : p₁ ≠ p₂ ∨ c₁ ≠ c₂) :
    checkSpendReceipt keccak gate₂ c₂ p₂ ret₂ receipt = false ∨
      ∃ w, extractSpendCollision keccak p₁ c₁ p₂ c₂ = some w ∧ IsKeccakCollision keccak w := by
  cases hAcc₂ : checkSpendReceipt keccak gate₂ c₂ p₂ ret₂ receipt with
  | false => exact Or.inl rfl
  | true =>
    right
    have hr₁ := ((zkPoolSpend_requires_pinned_verifier_and_vk keccak gate₁ c₁ p₁ ret₁ receipt).1 hAcc₁).2.2.2.2.2.2
    have hr₂ := ((zkPoolSpend_requires_pinned_verifier_and_vk keccak gate₂ c₂ p₂ ret₂ receipt).1 hAcc₂).2.2.2.2.2.2
    have hSameRoot : spendStatementsRoot keccak p₁ c₁ = spendStatementsRoot keccak p₂ c₂ :=
      hr₁.symm.trans hr₂
    have hExt := extractSpendCollision_sound keccak hDiff hSameRoot
    cases hW : extractSpendCollision keccak p₁ c₁ p₂ c₂ with
    | none => rw [hW] at hExt; exact False.elim hExt
    | some w => rw [hW] at hExt; exact ⟨w, rfl, hExt⟩

/-- **Cross-program replay rejection:**
    A `PQVERF02` receipt accepted on settlement program `programId₁` cannot authorize the same
    (or any) claim on a different settlement program `programId₂ ≠ programId₁` without producing an
    explicit `Keccak` collision. -/
theorem zkPoolSpend_cross_program_replay_rejected
    (keccak : List UInt8 → Digest32) (gate₁ gate₂ : PoolSpendGate)
    (programId₁ programId₂ ret₁ ret₂ : Digest32) (claim : PoolOpenClaim) (receipt : ZkReceipt)
    (hAcc₁ : checkSpendReceipt keccak gate₁ claim programId₁ ret₁ receipt = true)
    (hDiffProg : programId₁ ≠ programId₂) :
    checkSpendReceipt keccak gate₂ claim programId₂ ret₂ receipt = false ∨
      ∃ w, extractSpendCollision keccak programId₁ claim programId₂ claim = some w ∧
        IsKeccakCollision keccak w :=
  zkPoolSpend_claim_or_program_replay_rejected keccak gate₁ gate₂ programId₁ programId₂ ret₁ ret₂
    claim claim receipt hAcc₁ (Or.inl hDiffProg)

/-! ## 4. Pool State Machine: Single-Use Nullifiers & Lamport Liability Conservation -/

/-- State of an on-chain `DRGPOOL2` + `DRGPVLT4` anonymous pool and its `DRGPNUL1` nullifier set. -/
structure PoolState where
  poolId : Digest32
  denomination : Nat
  depth : Nat
  gate : PoolSpendGate
  nextLeafIndex : Nat
  knownRoots : List Digest32
  liability : Nat
  vaultLamports : Nat
  vaultRentMin : Nat
  totalDeposits : Nat
  totalOpens : Nat
  spentNullifiers : List Digest32

/-- `INIT_ANON_POOL`: initializes an empty pool and pins `gate` immutably. -/
def initPool (poolId emptyRoot : Digest32) (denomination depth vaultRentMin : Nat)
    (gate : PoolSpendGate) : Option PoolState :=
  if poolId ≠ zero32 ∧ 0 < depth ∧ depth ≤ anonPoolDepth ∧ 0 < denomination ∧ gate.valid then
    some
      { poolId := poolId
        denomination := denomination
        depth := depth
        gate := gate
        nextLeafIndex := 0
        knownRoots := [emptyRoot]
        liability := 0
        vaultLamports := vaultRentMin
        vaultRentMin := vaultRentMin
        totalDeposits := 0
        totalOpens := 0
        spentNullifiers := [] }
  else none

/-- `DEPOSIT_ANON_POOL_LEAF`: accepts a non-zero leaf funded by at least `denomination` lamports,
    credits `denomination` to `liability`, and records the new Merkle root. -/
def depositLeaf (st : PoolState) (idLeaf newRoot : Digest32) (lamportsAdded : Nat) :
    Option PoolState :=
  if idLeaf ≠ zero32 ∧ st.nextLeafIndex < 2 ^ st.depth ∧ st.denomination ≤ lamportsAdded then
    some
      { st with
        nextLeafIndex := st.nextLeafIndex + 1
        knownRoots := newRoot :: st.knownRoots
        liability := st.liability + st.denomination
        vaultLamports := st.vaultLamports + lamportsAdded
        totalDeposits := st.totalDeposits + 1 }
  else none

/-- `OPEN_ANON_POOL_TAB`: verifies the claim against the pool rules (`AnonPoolState::verify_open_claim`),
    enforces the pinned `PQVERF02` receipt (`checkSpendReceipt`), checks nullifier non-membership,
    debits `denomination` from `liability` and `vaultLamports` while preserving the rent floor, and
    permanently records `claim.nullifier` as spent. -/
def openAnonPoolTab (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32)
    (programId : Digest32) (st : PoolState) (claim : PoolOpenClaim)
    (returningProgram : Digest32) (receipt : ZkReceipt) : Option PoolState :=
  if claim.poolId = st.poolId ∧
     claim.depth.toNat = st.depth ∧
     claim.ticketNonce = spendNonce st.poolId ∧
     claim.nullifier ≠ zero32 ∧
     claim.chanNym ≠ zero32 ∧
     claim.channelPda ≠ zero32 ∧
     claim.amount.toNat = st.denomination ∧
     claim.poolRoot ∈ st.knownRoots ∧
     claim.nullifier ∉ st.spentNullifiers ∧
     checkSpendReceipt keccak st.gate claim programId returningProgram receipt = true ∧
     st.denomination ≤ st.liability ∧
     st.denomination ≤ st.vaultLamports ∧
     st.vaultRentMin + (st.liability - st.denomination) ≤ st.vaultLamports - st.denomination then
    some
      { st with
        liability := st.liability - st.denomination
        vaultLamports := st.vaultLamports - st.denomination
        totalOpens := st.totalOpens + 1
        spentNullifiers := claim.nullifier :: st.spentNullifiers }
  else none

inductive PoolAction where
  | deposit (idLeaf newRoot : Digest32) (lamportsAdded : Nat)
  | openTab (claim : PoolOpenClaim) (returningProgram : Digest32) (receipt : ZkReceipt)

def stepPool (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32)
    (programId : Digest32) (st : PoolState) : PoolAction → PoolState
  | .deposit idLeaf newRoot lamportsAdded =>
      (depositLeaf st idLeaf newRoot lamportsAdded).getD st
  | .openTab claim returningProgram receipt =>
      (openAnonPoolTab keccak spendNonce programId st claim returningProgram receipt).getD st

def runPoolTrace (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32)
    (programId : Digest32) : PoolState → List PoolAction → PoolState
  | st, [] => st
  | st, act :: rest =>
      runPoolTrace keccak spendNonce programId (stepPool keccak spendNonce programId st act) rest

/-- Global pool invariant preserved across every reachable trace from `initPool`. -/
structure PoolInvariant (initGate : PoolSpendGate) (denom rentMin : Nat) (st : PoolState) : Prop where
  posDenom : 0 < st.denomination
  sameDenom : st.denomination = denom
  sameRent : st.vaultRentMin = rentMin
  gatePinned : st.gate = initGate
  gateValid : st.gate.valid
  opensLeDeposits : st.totalOpens ≤ st.totalDeposits
  liabilityExact : st.liability = (st.totalDeposits - st.totalOpens) * st.denomination
  solvency : st.vaultRentMin + st.liability ≤ st.vaultLamports
  nullifiersNodup : st.spentNullifiers.Nodup
  nullifierCount : st.spentNullifiers.length = st.totalOpens

theorem initPool_invariant {poolId emptyRoot : Digest32} {denom depth rentMin : Nat}
    {gate : PoolSpendGate} {st : PoolState}
    (hInit : initPool poolId emptyRoot denom depth rentMin gate = some st) :
    PoolInvariant gate denom rentMin st := by
  unfold initPool at hInit
  split at hInit
  next hOk =>
    injection hInit with hEq
    subst hEq
    exact
      { posDenom := hOk.2.2.2.1
        sameDenom := rfl
        sameRent := rfl
        gatePinned := rfl
        gateValid := hOk.2.2.2.2
        opensLeDeposits := Nat.le_refl 0
        liabilityExact := by simp
        solvency := by simp
        nullifiersNodup := List.nodup_nil
        nullifierCount := rfl }
  next => cases hInit

theorem depositLeaf_preserves_invariant {initGate : PoolSpendGate} {denom rentMin : Nat}
    {st st' : PoolState} {idLeaf newRoot : Digest32} {lamportsAdded : Nat}
    (hInv : PoolInvariant initGate denom rentMin st)
    (hDep : depositLeaf st idLeaf newRoot lamportsAdded = some st') :
    PoolInvariant initGate denom rentMin st' := by
  unfold depositLeaf at hDep
  split at hDep
  next hOk =>
    injection hDep with hEq
    subst hEq
    have hSub : st.totalDeposits + 1 - st.totalOpens = (st.totalDeposits - st.totalOpens) + 1 := by
      have := hInv.opensLeDeposits; omega
    refine
      { posDenom := hInv.posDenom
        sameDenom := hInv.sameDenom
        sameRent := hInv.sameRent
        gatePinned := hInv.gatePinned
        gateValid := hInv.gateValid
        opensLeDeposits := by dsimp only; have := hInv.opensLeDeposits; omega
        liabilityExact := ?_
        solvency := ?_
        nullifiersNodup := hInv.nullifiersNodup
        nullifierCount := hInv.nullifierCount }
    · dsimp only
      rw [hInv.liabilityExact, hSub, Nat.add_mul, Nat.one_mul]
    · dsimp only
      have := hInv.solvency
      have := hOk.2.2
      omega
  next => cases hDep

theorem openAnonPoolTab_preserves_invariant
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {initGate : PoolSpendGate} {denom rentMin : Nat}
    {st st' : PoolState} {claim : PoolOpenClaim} {ret : Digest32} {receipt : ZkReceipt}
    (hInv : PoolInvariant initGate denom rentMin st)
    (hOpen : openAnonPoolTab keccak spendNonce programId st claim ret receipt = some st') :
    PoolInvariant initGate denom rentMin st' ∧
      ret = initGate.verifierProgram ∧
      receipt.vkDigest = initGate.spendVkDigest ∧
      claim.nullifier ∈ st'.spentNullifiers := by
  unfold openAnonPoolTab at hOpen
  split at hOpen
  next hOk =>
    injection hOpen with hEq
    subst hEq
    have hReceipt :=
      (zkPoolSpend_requires_pinned_verifier_and_vk keccak st.gate claim programId ret receipt).1
        hOk.2.2.2.2.2.2.2.2.2.1
    have hLiabPos : st.denomination ≤ (st.totalDeposits - st.totalOpens) * st.denomination := by
      rw [← hInv.liabilityExact]; exact hOk.2.2.2.2.2.2.2.2.2.2.1
    have hDiffPos : 0 < st.totalDeposits - st.totalOpens := by
      by_cases h0 : st.totalDeposits - st.totalOpens = 0
      · rw [h0, Nat.zero_mul] at hLiabPos
        have := hInv.posDenom; omega
      · omega
    have hOpensLe : st.totalOpens + 1 ≤ st.totalDeposits := by
      have := hInv.opensLeDeposits; omega
    have hSub : st.totalDeposits - (st.totalOpens + 1) = (st.totalDeposits - st.totalOpens) - 1 := by
      omega
    have hLiab : st.liability - st.denomination =
        (st.totalDeposits - (st.totalOpens + 1)) * st.denomination := by
      rw [hInv.liabilityExact, hSub]
      conv => rhs; rw [Nat.sub_mul, Nat.one_mul]
    have hInv' : PoolInvariant initGate denom rentMin
        { st with
          liability := st.liability - st.denomination
          vaultLamports := st.vaultLamports - st.denomination
          totalOpens := st.totalOpens + 1
          spentNullifiers := claim.nullifier :: st.spentNullifiers } :=
      { posDenom := hInv.posDenom
        sameDenom := hInv.sameDenom
        sameRent := hInv.sameRent
        gatePinned := hInv.gatePinned
        gateValid := hInv.gateValid
        opensLeDeposits := hOpensLe
        liabilityExact := hLiab
        solvency := hOk.2.2.2.2.2.2.2.2.2.2.2.2
        nullifiersNodup := List.nodup_cons.mpr ⟨hOk.2.2.2.2.2.2.2.2.1, hInv.nullifiersNodup⟩
        nullifierCount := by simp [hInv.nullifierCount] }
    refine ⟨hInv', ?_, ?_, List.mem_cons_self ..⟩
    · rw [← hInv.gatePinned]; exact hReceipt.1
    · rw [← hInv.gatePinned]; exact hReceipt.2.1
  next => cases hOpen

theorem stepPool_preserves_invariant
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {initGate : PoolSpendGate} {denom rentMin : Nat} {st : PoolState} (act : PoolAction)
    (hInv : PoolInvariant initGate denom rentMin st) :
    PoolInvariant initGate denom rentMin (stepPool keccak spendNonce programId st act) := by
  cases act with
  | deposit idLeaf newRoot lamportsAdded =>
    dsimp only [stepPool]
    cases hd : depositLeaf st idLeaf newRoot lamportsAdded with
    | none => simpa [hd] using hInv
    | some st' => simpa [hd] using depositLeaf_preserves_invariant hInv hd
  | openTab claim ret receipt =>
    dsimp only [stepPool]
    cases ho : openAnonPoolTab keccak spendNonce programId st claim ret receipt with
    | none => simpa [ho] using hInv
    | some st' => simpa [ho] using (openAnonPoolTab_preserves_invariant keccak spendNonce programId hInv ho).1

theorem runPoolTrace_preserves_invariant
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {initGate : PoolSpendGate} {denom rentMin : Nat} (trace : List PoolAction) :
    ∀ {st : PoolState}, PoolInvariant initGate denom rentMin st →
      PoolInvariant initGate denom rentMin (runPoolTrace keccak spendNonce programId st trace) := by
  induction trace with
  | nil => intro _ h; exact h
  | cons act rest ih =>
    intro st h
    exact ih (stepPool_preserves_invariant keccak spendNonce programId act h)

theorem stepPool_preserves_spent_nullifier
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {st : PoolState} {nf : Digest32} (act : PoolAction) (hMem : nf ∈ st.spentNullifiers) :
    nf ∈ (stepPool keccak spendNonce programId st act).spentNullifiers := by
  cases act with
  | deposit idLeaf newRoot lamportsAdded =>
    dsimp only [stepPool]
    cases hd : depositLeaf st idLeaf newRoot lamportsAdded with
    | none => simpa [hd] using hMem
    | some st' =>
      dsimp only [Option.getD]
      unfold depositLeaf at hd
      split at hd
      · injection hd with hEq; subst hEq; simpa using hMem
      · cases hd
  | openTab claim ret receipt =>
    dsimp only [stepPool]
    cases ho : openAnonPoolTab keccak spendNonce programId st claim ret receipt with
    | none => simpa [ho] using hMem
    | some st' =>
      dsimp only [Option.getD]
      unfold openAnonPoolTab at ho
      split at ho
      · injection ho with hEq; subst hEq; exact List.mem_cons_of_mem _ hMem
      · cases ho

theorem runPoolTrace_preserves_spent_nullifier
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    (trace : List PoolAction) :
    ∀ {st : PoolState} {nf : Digest32}, nf ∈ st.spentNullifiers →
      nf ∈ (runPoolTrace keccak spendNonce programId st trace).spentNullifiers := by
  induction trace with
  | nil => intro _ _ h; exact h
  | cons act rest ih =>
    intro st nf h
    exact ih (stepPool_preserves_spent_nullifier keccak spendNonce programId act h)

/-- **Nullifier single-use across all traces:**
    1. Every reachable pool state has duplicate-free `spentNullifiers` (`DRGPNUL1` PDA uniqueness).
    2. Once `openAnonPoolTab` succeeds for `claim₁`, any later `openAnonPoolTab` carrying
       `claim₂.nullifier = claim₁.nullifier` — after any intervening trace of deposits and opens,
       even with a different `channelPda`, `chanNym`, or fresh `PQVERF02` receipt — is strictly
       rejected (`= none`). -/
theorem zkPoolSpend_nullifier_single_use
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {poolId emptyRoot : Digest32} {denom depth rentMin : Nat} {gate : PoolSpendGate}
    {st₀ st₁ st₂ : PoolState} (pre post : List PoolAction)
    {claim₁ claim₂ : PoolOpenClaim} {ret₁ ret₂ : Digest32} {rcpt₁ rcpt₂ : ZkReceipt}
    (hInit : initPool poolId emptyRoot denom depth rentMin gate = some st₀)
    (hSt₁ : st₁ = runPoolTrace keccak spendNonce programId st₀ pre)
    (hOpen₁ : openAnonPoolTab keccak spendNonce programId st₁ claim₁ ret₁ rcpt₁ = some st₂)
    (hSameNf : claim₂.nullifier = claim₁.nullifier) :
    (runPoolTrace keccak spendNonce programId st₂ post).spentNullifiers.Nodup ∧
    openAnonPoolTab keccak spendNonce programId
      (runPoolTrace keccak spendNonce programId st₂ post) claim₂ ret₂ rcpt₂ = none := by
  have hInv₁ : PoolInvariant gate denom rentMin st₁ := by
    rw [hSt₁]
    exact runPoolTrace_preserves_invariant keccak spendNonce programId pre (initPool_invariant hInit)
  obtain ⟨hInv₂, _, _, hIn₂⟩ :=
    openAnonPoolTab_preserves_invariant keccak spendNonce programId hInv₁ hOpen₁
  have hInvEnd := runPoolTrace_preserves_invariant keccak spendNonce programId post hInv₂
  have hInEnd : claim₁.nullifier ∈ (runPoolTrace keccak spendNonce programId st₂ post).spentNullifiers :=
    runPoolTrace_preserves_spent_nullifier keccak spendNonce programId post hIn₂
  refine ⟨hInvEnd.nullifiersNodup, ?_⟩
  unfold openAnonPoolTab
  split
  next hOk =>
    have hNotMem := hOk.2.2.2.2.2.2.2.2.1
    rw [hSameNf] at hNotMem
    exact absurd hInEnd hNotMem
  next => rfl

/-- **Exact lamport liability, rent-floor & immutable-gate conservation:**
    Across every trace of deposits and zero-knowledge pool opens from `initPool`:
    - `totalOpens ≤ totalDeposits`,
    - `liability = (totalDeposits - totalOpens) * denomination`,
    - `vaultRentMin + liability ≤ vaultLamports`,
    - `gate` stays equal to the initially pinned valid `PoolSpendGate`, and
    - `spentNullifiers.length = totalOpens`. -/
theorem zkPoolSpend_liability_conserved
    (keccak : List UInt8 → Digest32) (spendNonce : Digest32 → Digest32) (programId : Digest32)
    {poolId emptyRoot : Digest32} {denom depth rentMin : Nat} {gate : PoolSpendGate}
    {st₀ : PoolState} (trace : List PoolAction)
    (hInit : initPool poolId emptyRoot denom depth rentMin gate = some st₀) :
    let st := runPoolTrace keccak spendNonce programId st₀ trace
    st.totalOpens ≤ st.totalDeposits ∧
    st.liability = (st.totalDeposits - st.totalOpens) * denom ∧
    rentMin + st.liability ≤ st.vaultLamports ∧
    st.gate = gate ∧ st.gate.valid ∧
    st.spentNullifiers.length = st.totalOpens := by
  have hInv := runPoolTrace_preserves_invariant keccak spendNonce programId trace
    (initPool_invariant hInit)
  refine ⟨hInv.opensLeDeposits, ?_, ?_, hInv.gatePinned, hInv.gateValid, hInv.nullifierCount⟩
  · rw [← hInv.sameDenom]; exact hInv.liabilityExact
  · rw [← hInv.sameRent]; exact hInv.solvency

/-! ## 5. Two-Tier Root History: `4,096`-Deposit Checkpoint Eviction Floor -/

/-- Checkpoint `j ≥ 1` (recorded at deposit `j * checkpointInterval`) is still retained in the
    `checkpointRootsCap`-slot checkpoint ring at deposit count `n` iff `j` is among the newest
    `checkpointRootsCap` checkpoints made by deposit `n`. -/
def checkpointRetained (n j : Nat) : Prop :=
  1 ≤ j ∧ j ≤ n / checkpointInterval ∧ n / checkpointInterval < j + checkpointRootsCap

/-- Evicting a recorded checkpoint `j` (created at deposit `n₀ = j * 64`) from the `64`-slot
    checkpoint ring requires at least `64 * 64 = 4,096` subsequent full-denomination deposits. -/
theorem checkpoint_eviction_requires_4096_deposits {j n : Nat}
    (hj : 1 ≤ j) (hAfter : j * checkpointInterval ≤ n)
    (hWithin : n < j * checkpointInterval + checkpointRootsCap * checkpointInterval) :
    checkpointRetained n j := by
  unfold checkpointRetained checkpointInterval checkpointRootsCap at *
  refine ⟨hj, ?_, ?_⟩ <;> omega

/-! ## 6. Pinned Axiom Audit (`#guard_msgs`) -/

/-- info: 'Dreggference.ZkPoolSpend.poolVault_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms poolVault_encoded_length

/-- info: 'Dreggference.ZkPoolSpend.poolNullifier_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms poolNullifier_encoded_length

/-- info: 'Dreggference.ZkPoolSpend.poolOpenClaim_encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poolOpenClaim_encode_injective

/-- info: 'Dreggference.ZkPoolSpend.zkPoolSpend_requires_pinned_verifier_and_vk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zkPoolSpend_requires_pinned_verifier_and_vk

/-- info: 'Dreggference.ZkPoolSpend.zkPoolSpend_cross_program_replay_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zkPoolSpend_cross_program_replay_rejected

/-- info: 'Dreggference.ZkPoolSpend.zkPoolSpend_nullifier_single_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zkPoolSpend_nullifier_single_use

/-- info: 'Dreggference.ZkPoolSpend.zkPoolSpend_liability_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zkPoolSpend_liability_conserved

/-- info: 'Dreggference.ZkPoolSpend.checkpoint_eviction_requires_4096_deposits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkpoint_eviction_requires_4096_deposits

end Dreggference.ZkPoolSpend
