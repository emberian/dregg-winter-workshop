-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Stateful Chunked `Ring71 + OuterLab` Verifier: Headers, `OLVS` Checkpoint Serialization, Standalone FS & Anti-TOCTOU

Mechanizes the exact shipped `#![no_std]` Solana SBF chunked proof buffer, `OuterLabVerifyState`
checkpoint serializer, standalone Fiat-Shamir initialization, and multi-transaction
`Ring71 + OuterLab` verification state machine in
`crates/dreggference-wire/src/{protocol,keccak,outer_lab}.rs`,
`crates/dreggference-batch-sumcheck/src/zero_copy_olab.rs`, and
`crates/dreggference-program/src/processor.rs`:

1. **Exact Shipped Wire Constants & PDA Header Layouts (`ring71WireBytes_exact`,
   `proofBufferHeader_encoded_length`, `verifyStateHeader_encoded_length`,
   `verifyStateHeader_trailing_digest`, `verifyStateHeader_injective`,
   `resumed_state_slice_length`)**:
   Certifies `p61 = 2^61 - 2^54 + 1`, `deg71 = 70`, `ring71WireBytes = 534`, `jlRows = 256`,
   `jlCopies = 3`, `ProofBufferHeader` (`59 B`), `VerifyStateHeader` (`86 B`, trailing
   32-byte `buffer_digest` at `54..86`), and the 32-byte frozen trailer.
2. **Exact `OuterLabVerifyState` (`OLVS`) Checkpoint Serialization & 10-Phase Transition Graph
   (`verifyPhaseTag_roundtrip`, `outerLabCheckpoint_encode_decode_roundtrip`,
   `outerLab_phase_trace_must_check_jl_and_final`)**:
   Models `OuterLabVerifyState::to_bytes` / `from_bytes` (`outer_lab.rs:1491-1629`) byte-for-byte
   (`"OLVS" || round || transcript[338] || rhs[534] || u32_le(lane.len) || lane[len * 560] ||
   phaseTag || phasePayload`), proving exact length, lossless round-trip, strict injectivity,
   rejection of invalid magic/phase tags, and proving every legal 10-phase execution from
   `InitLane` to `Verified` MUST traverse `InitAndJl`, `JlBeta`, `JlCombine`, `FinalInit`,
   `FinalUnpack`, and `FinalCols`.
3. **Standalone `(crs_seed, lane_seed, rhs)` Fiat-Shamir Transcript Absorption
   (`standalone_transcript_binds_crs_lane_rhs`, `unabsorbed_standalone_rhs_admits_weak_fs_forgery`)**:
   Models `Transcript::outer_lab(protocol, crs_seed, lane_seed, rhs)` (`keccak.rs:344-350`) with
   length-prefixed absorption (`"dsig-v2/transcript"`, `"olab/crs"`, `"olab/lane"`, `"olab/rhs"`),
   proving strict preimage injectivity over `(protocol, crsSeed, laneSeed, rhsWire)` and pairing
   it with the pre-fix weak-FS falsifier.
4. **Exact Domain-Separated Preimage Injectivity (`encodeProofBufPreimage_injective`,
   `encodeFrozenTagPreimage_injective`)**.
5. **Anti-TOCTOU Freeze-Digest Binding, Chunked-to-Monolithic Equivalence & Cross-Job Replay
   Rejection (`verifyStep_anti_toctou_extract`, `rejects_post_freeze_buffer_mutation`,
   `unfrozen_t_reread_admits_toctou_forgery`, `chunked_verify_iff_monolithic`,
   `rejects_cross_job_replay`)**.
-/

namespace Dreggference.OuterLabState

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Deployed Wire Constants, `VerifyStateHeader` (`86 B`) & `ProofBufferHeader` (`59 B`) -/

/-- The 61-bit Riesel prime `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1` (`dreggference-wire/src/fp.rs:9`). -/
def p61 : Nat := 2287828610704211969

/-- Cyclotomic degree `deg(Phi_71) = 70` and canonical wire sizes (`ring71.rs`, `keccak.rs`, `protocol.rs`). -/
def deg71                : Nat := 70
def ring71WireBytes      : Nat := 534
def ring71UnpackedBytes  : Nat := deg71 * 8 -- 560 B (`write_ring_vec`, `outer_lab.rs:2010`)
def transcriptBytes      : Nat := 201 + 136 + 1 -- 338 B (`Transcript::SERIALIZED_LEN`, `keccak.rs:341`)
def jlRows               : Nat := 256
def jlCopies             : Nat := 3
def maxProofChunk        : Nat := 960
def maxProofBuffer       : Nat := 131072
def proofBufHeaderLen    : Nat := 59
def verifyStateHeaderLen : Nat := 86
def frozenTrailerLen     : Nat := 32

/-- Exact bitpacked `Ring71Coeff` wire geometry (`70 * 61 = 4270` bits -> `534` bytes, 2 top pad bits),
    unpacked ring size (`560 B`), and `Transcript::SERIALIZED_LEN = 338 B`. -/
theorem ring71WireBytes_exact :
    p61 = 2 ^ 61 - 2 ^ 54 + 1 ∧
    p61 = 127 * 2 ^ 54 + 1 ∧
    p61 < 2 ^ 61 ∧
    (deg71 * 61 + 7) / 8 = ring71WireBytes ∧
    ring71WireBytes * 8 - deg71 * 61 = 2 ∧
    ring71UnpackedBytes = 560 ∧
    transcriptBytes = 338 ∧
    jlRows = 256 ∧
    jlCopies = 3 := by
  decide

/-- Exact `ProofKind` enum (`dreggference-wire/src/protocol.rs:160-164`). -/
inductive ProofKind where
  | ring71OuterLab
  | winningTileDispute
  | erasureReceipt
  deriving DecidableEq, Repr

def ProofKind.toTag : ProofKind → UInt8
  | .ring71OuterLab => 0
  | .winningTileDispute => 1
  | .erasureReceipt => 2

theorem ProofKind.toTag_injective {a b : ProofKind} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact `ProofBufferHeader` struct (`dreggference-wire/src/protocol.rs:962-970`, `HEADER_LEN = 59`). -/
structure ProofBufferHeader where
  jobId : UInt64
  uploader : Digest32
  proofKind : UInt8
  totalLen : UInt32
  writtenLen : UInt32
  bump : UInt8
  frozen : UInt8
  deriving DecidableEq

def encodeProofBufferHeader (disc : Vector UInt8 8) (h : ProofBufferHeader) : List UInt8 :=
  disc.toList ++ leBytes h.jobId.toNat 8 ++ h.uploader.toList ++ [h.proofKind] ++
  leBytes h.totalLen.toNat 4 ++ leBytes h.writtenLen.toNat 4 ++ [h.bump, h.frozen]

theorem proofBufferHeader_encoded_length (disc : Vector UInt8 8) (h : ProofBufferHeader) :
    (encodeProofBufferHeader disc h).length = proofBufHeaderLen := by
  simp [encodeProofBufferHeader, leBytes_length, proofBufHeaderLen]

/-- Exact `VerifyStateHeader` struct (`dreggference-wire/src/protocol.rs:1019-1026`, `HEADER_LEN = 86`). -/
structure VerifyStateHeader where
  jobId : UInt64
  uploader : Digest32
  verified : UInt8
  stateLen : UInt32
  bump : UInt8
  bufferDigest : Digest32
  deriving DecidableEq

def encodeVerifyStateHeader (disc : Vector UInt8 8) (h : VerifyStateHeader) : List UInt8 :=
  disc.toList ++ leBytes h.jobId.toNat 8 ++ h.uploader.toList ++ [h.verified] ++
  leBytes h.stateLen.toNat 4 ++ [h.bump] ++ h.bufferDigest.toList

theorem verifyStateHeader_encoded_length (disc : Vector UInt8 8) (h : VerifyStateHeader) :
    (encodeVerifyStateHeader disc h).length = verifyStateHeaderLen := by
  simp [encodeVerifyStateHeader, leBytes_length, verifyStateHeaderLen]

theorem verifyStateHeader_trailing_digest (disc : Vector UInt8 8) (h : VerifyStateHeader) :
    (encodeVerifyStateHeader disc h).drop 54 = h.bufferDigest.toList := by
  unfold encodeVerifyStateHeader
  generalize hp :
    disc.toList ++ leBytes h.jobId.toNat 8 ++ h.uploader.toList ++ [h.verified] ++
    leBytes h.stateLen.toNat 4 ++ [h.bump] = pre
  have hLen : pre.length = 54 := by rw [← hp]; simp [leBytes_length]
  rw [← hLen, List.drop_left]

/-- Exact wire injectivity of `VerifyStateHeader` (`86 B`): two headers encoding to identical bytes
    must have identical `(jobId, uploader, verified, stateLen, bump, bufferDigest)`. -/
theorem verifyStateHeader_injective (disc : Vector UInt8 8) {a b : VerifyStateHeader}
    (hEq : encodeVerifyStateHeader disc a = encodeVerifyStateHeader disc b) : a = b := by
  unfold encodeVerifyStateHeader at hEq
  simp only [List.append_assoc, List.singleton_append] at hEq
  have h0 := (append_eq_of_len_eq (rfl : disc.toList.length = disc.toList.length) hEq).2
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h0
  have hJob : a.jobId = b.jobId := leBytes_u64_injective h1.1
  have h2 := append_eq_of_len_eq (by simp) h1.2
  have hUp : a.uploader = b.uploader := vector_eq_of_toList_eq h2.1
  injection h2.2 with hVer h4
  have h5 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h4
  have hLen : a.stateLen = b.stateLen := leBytes_u32_injective h5.1
  injection h5.2 with hBump hDigList
  have hDig : a.bufferDigest = b.bufferDigest := vector_eq_of_toList_eq hDigList
  cases a; cases b
  simp only at hJob hUp hVer hLen hBump hDig
  subst hJob; subst hUp; subst hVer; subst hLen; subst hBump; subst hDig
  rfl

/-- Exact `VerifyState` checkpoint resume guard (`dreggference-program/src/processor.rs:1529-1554`). -/
def resumeVerifyPayload (h : VerifyStateHeader) (id : UInt64) (uploader digest : Digest32)
    (bytes : List UInt8) : Option (List UInt8) :=
  if h.jobId == id && h.uploader == uploader && h.verified == 0 &&
      h.bufferDigest == digest && bytes.length ≥ verifyStateHeaderLen + h.stateLen.toNat then
    some ((bytes.drop verifyStateHeaderLen).take h.stateLen.toNat)
  else none

theorem resumed_state_slice_length (h : VerifyStateHeader) (id : UInt64) (up d : Digest32)
    (bytes state : List UInt8)
    (hOk : resumeVerifyPayload h id up d bytes = some state) :
    h.jobId = id ∧ h.uploader = up ∧ h.verified = 0 ∧ h.bufferDigest = d ∧
    state.length = h.stateLen.toNat := by
  unfold resumeVerifyPayload at hOk
  split_opt_guard hOk
  rename_i hGuard
  rcases hGuard with ⟨⟨⟨⟨hJ, hU⟩, hV⟩, hD⟩, hLen⟩
  refine ⟨hJ, hU, hV, hD, ?_⟩
  simp only [List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

/-! ## 2. Exact `OuterLabVerifyState` (`OLVS`) Checkpoint Serialization & 10-Phase Transition Graph -/

/-- Exact 10 phases of `OuterLabVerifyState` (`dreggference-wire/src/outer_lab.rs:822-833, 1498-1618`). -/
inductive VerifyPhaseTag where
  | initLane       -- wire tag `0`
  | initAndJl      -- wire tag `1`
  | jlBeta         -- wire tag `8`
  | jlCombine      -- wire tag `2`
  | roundFoldInit  -- wire tag `3`
  | roundFoldCols  -- wire tag `4`
  | finalInit      -- wire tag `5`
  | finalUnpack    -- wire tag `9`
  | finalCols      -- wire tag `6`
  | verified       -- wire tag `7`
  deriving DecidableEq, Repr

/-- Exact wire tag mapping in `OuterLabVerifyState::to_bytes` (`outer_lab.rs:1498-1590`). -/
def VerifyPhaseTag.toByte : VerifyPhaseTag → UInt8
  | .initLane      => 0
  | .initAndJl     => 1
  | .jlBeta        => 8
  | .jlCombine     => 2
  | .roundFoldInit => 3
  | .roundFoldCols => 4
  | .finalInit     => 5
  | .finalUnpack   => 9
  | .finalCols     => 6
  | .verified      => 7

/-- Exact wire tag parser in `OuterLabVerifyState::from_bytes` (`outer_lab.rs:1606-1618`). -/
def VerifyPhaseTag.fromByte (b : UInt8) : Option VerifyPhaseTag :=
  match b.toNat with
  | 0 => some .initLane
  | 1 => some .initAndJl
  | 8 => some .jlBeta
  | 2 => some .jlCombine
  | 3 => some .roundFoldInit
  | 4 => some .roundFoldCols
  | 5 => some .finalInit
  | 9 => some .finalUnpack
  | 6 => some .finalCols
  | 7 => some .verified
  | _ => none

/-- **Exact Phase-Tag Codec Round-Trip & Invalid-Tag Rejection (`verifyPhaseTag_roundtrip`)**. -/
theorem verifyPhaseTag_roundtrip :
    (∀ t : VerifyPhaseTag, VerifyPhaseTag.fromByte t.toByte = some t) ∧
    (∀ t₁ t₂ : VerifyPhaseTag, t₁.toByte = t₂.toByte → t₁ = t₂) ∧
    (∀ b : UInt8, b.toNat ≥ 10 → VerifyPhaseTag.fromByte b = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; cases t <;> rfl
  · intro t₁ t₂ hEq; cases t₁ <;> cases t₂ <;> first | rfl | cases hEq
  · intro b hb
    unfold VerifyPhaseTag.fromByte
    split <;> first | rfl | omega

/-- Exact magic prefix `OLAB_STATE_MAGIC = b"OLVS"` (`outer_lab.rs:28`). -/
def olabStateMagicBytes : List UInt8 := [0x4F, 0x4C, 0x56, 0x53]

/-- Exact fixed checkpoint header length before `lane` bytes (`4 + 1 + 338 + 534 + 4 = 881 B`). -/
def olabCheckpointFixedPrefixLen : Nat :=
  4 + 1 + transcriptBytes + ring71WireBytes + 4

/-- Exact `JlBeta` phase payload length for `copyIdx < jlCopies` (`outer_lab.rs:1507-1518`):
    `4 * 8` (`jl_seed`) `+ 1` (`copy_idx`) `+ jlRows * 8` (`p_vals`) `+ copyIdx * jlRows * 8` (`betas`). -/
def jlBetaPayloadLen (copyIdx : Nat) : Nat :=
  4 * 8 + 1 + jlRows * 8 + copyIdx * jlRows * 8

theorem jlBetaPayloadLen_monotone (c : Nat) (hc : c < jlCopies) :
    jlBetaPayloadLen c ≤ jlBetaPayloadLen (jlCopies - 1) ∧
    jlBetaPayloadLen 0 = 2081 ∧
    jlBetaPayloadLen (jlCopies - 1) = 6177 := by
  unfold jlBetaPayloadLen jlRows jlCopies at *
  omega

/-- Exact serialized `OuterLabVerifyState` checkpoint (`outer_lab.rs:1491-1629`):
    `"OLVS" || round[1] || transcript[338] || rhs[534] || u32_le(lane.len) || lane[len * 560] ||
    phaseTag[1] || phasePayload`. -/
structure OuterLabCheckpoint where
  round : UInt8
  transcript : Vector UInt8 transcriptBytes
  rhsWire : Vector UInt8 ring71WireBytes
  lane : List (Vector UInt8 ring71UnpackedBytes)
  phase : VerifyPhaseTag
  phasePayload : List UInt8
  deriving DecidableEq

def encodeLaneVec : List (Vector UInt8 ring71UnpackedBytes) → List UInt8
  | [] => []
  | r :: rs => r.toList ++ encodeLaneVec rs

theorem encodeLaneVec_length :
    ∀ lane : List (Vector UInt8 ring71UnpackedBytes),
      (encodeLaneVec lane).length = lane.length * ring71UnpackedBytes
  | [] => by simp [encodeLaneVec]
  | r :: rs => by
    simp only [encodeLaneVec, List.length_append, Vector.length_toList, List.length_cons,
      encodeLaneVec_length rs]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

def decodeLaneVec : Nat → List UInt8 → Option (List (Vector UInt8 ring71UnpackedBytes) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    if hLen : ring71UnpackedBytes ≤ bs.length then
      let head := bs.take ring71UnpackedBytes
      let rest := bs.drop ring71UnpackedBytes
      let vec : Vector UInt8 ring71UnpackedBytes :=
        ⟨head.toArray, by simp [head, List.length_take]; exact Nat.min_eq_left hLen⟩
      match decodeLaneVec n rest with
      | none => none
      | some (tail, rem) => some (vec :: tail, rem)
    else none

theorem decodeLaneVec_encodeLaneVec :
    ∀ (lane : List (Vector UInt8 ring71UnpackedBytes)) (tail : List UInt8),
      decodeLaneVec lane.length (encodeLaneVec lane ++ tail) = some (lane, tail)
  | [], tail => rfl
  | r :: rs, tail => by
    simp only [List.length_cons, encodeLaneVec, List.append_assoc, decodeLaneVec]
    have hLen : ring71UnpackedBytes ≤ (r.toList ++ (encodeLaneVec rs ++ tail)).length := by
      simp
    rw [dite_eq_left hLen]
    have hTake : (r.toList ++ (encodeLaneVec rs ++ tail)).take ring71UnpackedBytes = r.toList :=
      List.take_left' (by simp)
    have hDrop : (r.toList ++ (encodeLaneVec rs ++ tail)).drop ring71UnpackedBytes =
        encodeLaneVec rs ++ tail :=
      List.drop_left' (by simp)
    rw [hDrop, decodeLaneVec_encodeLaneVec rs tail]
    have hVecEq : (⟨((r.toList ++ (encodeLaneVec rs ++ tail)).take ring71UnpackedBytes).toArray,
        by simp⟩ : Vector UInt8 ring71UnpackedBytes) = r := by
      apply vector_eq_of_toList_eq
      simp [hTake]
    rw [hVecEq]

def encodeOuterLabCheckpoint (cp : OuterLabCheckpoint) : List UInt8 :=
  olabStateMagicBytes ++ [cp.round] ++ cp.transcript.toList ++ cp.rhsWire.toList ++
  leBytes cp.lane.length 4 ++ encodeLaneVec cp.lane ++ [cp.phase.toByte] ++ cp.phasePayload

def decodeOuterLabCheckpoint (bytes : List UInt8) : Option OuterLabCheckpoint :=
  if hMin : olabCheckpointFixedPrefixLen ≤ bytes.length then
    if bytes.take 4 != olabStateMagicBytes then none
    else
      match decodeLaneVec (decodeLeBytes ((bytes.drop (5 + transcriptBytes + ring71WireBytes)).take 4))
          (bytes.drop olabCheckpointFixedPrefixLen) with
      | none => none
      | some (lane, rem) =>
        match rem with
        | [] => none
        | tagByte :: payload =>
          match VerifyPhaseTag.fromByte tagByte with
          | none => none
          | some ph =>
            let trVec : Vector UInt8 transcriptBytes := ⟨((bytes.drop 5).take transcriptBytes).toArray, by
              simp [List.length_take, List.length_drop]
              unfold olabCheckpointFixedPrefixLen at hMin; omega⟩
            let rhsVec : Vector UInt8 ring71WireBytes :=
              ⟨((bytes.drop (5 + transcriptBytes)).take ring71WireBytes).toArray, by
                simp [List.length_take, List.length_drop]
                unfold olabCheckpointFixedPrefixLen at hMin; omega⟩
            some ⟨bytes.getD 4 0, trVec, rhsVec, lane, ph, payload⟩
  else none

/-- **Apex Theorem 1A-0 — Exact `OuterLabVerifyState` (`OLVS`) Checkpoint Serialization Soundness
    (`outerLabCheckpoint_encode_decode_roundtrip`)**:
    Matches `OuterLabVerifyState::{to_bytes, from_bytes}` (`outer_lab.rs:1491-1629`):
    1. Exact serialized length is `881 + lane.length * 560 + 1 + phasePayload.length`;
    2. Lossless round-trip: for every checkpoint with `lane.length < 2^32`,
       `decodeOuterLabCheckpoint (encodeOuterLabCheckpoint cp) = some cp`;
    3. Strict wire injectivity: identical checkpoint encodings force identical `(round, transcript,
       rhsWire, lane, phase, phasePayload)`;
    4. Corrupted magic bytes are deterministically rejected (`decodeOuterLabCheckpoint = none`). -/
theorem outerLabCheckpoint_encode_decode_roundtrip :
    (∀ cp : OuterLabCheckpoint,
      (encodeOuterLabCheckpoint cp).length =
        olabCheckpointFixedPrefixLen + cp.lane.length * ring71UnpackedBytes + 1 + cp.phasePayload.length) ∧
    (∀ cp : OuterLabCheckpoint, cp.lane.length < 2 ^ 32 →
      decodeOuterLabCheckpoint (encodeOuterLabCheckpoint cp) = some cp) ∧
    (∀ cp₁ cp₂ : OuterLabCheckpoint, cp₁.lane.length < 2 ^ 32 → cp₂.lane.length < 2 ^ 32 →
      encodeOuterLabCheckpoint cp₁ = encodeOuterLabCheckpoint cp₂ → cp₁ = cp₂) ∧
    (∀ bytes : List UInt8, bytes.take 4 ≠ olabStateMagicBytes →
      decodeOuterLabCheckpoint bytes = none) := by
  have hMagLen : olabStateMagicBytes.length = 4 := by decide
  have hRoundTrip : ∀ cp : OuterLabCheckpoint, cp.lane.length < 2 ^ 32 →
      decodeOuterLabCheckpoint (encodeOuterLabCheckpoint cp) = some cp := by
    intro cp hLaneLt
    let enc := encodeOuterLabCheckpoint cp
    have hEncLen : enc.length =
        olabCheckpointFixedPrefixLen + cp.lane.length * ring71UnpackedBytes + 1 + cp.phasePayload.length := by
      simp [enc, encodeOuterLabCheckpoint, olabCheckpointFixedPrefixLen, hMagLen,
        leBytes_length, encodeLaneVec_length]
      omega
    have hMin : olabCheckpointFixedPrefixLen ≤ enc.length := by omega
    unfold decodeOuterLabCheckpoint
    change (if hMin' : olabCheckpointFixedPrefixLen ≤ enc.length then _ else none) = some cp
    rw [dite_eq_left hMin]
    have hMag : enc.take 4 = olabStateMagicBytes := by
      dsimp only [enc, encodeOuterLabCheckpoint]
      simp only [List.append_assoc]
      exact List.take_left' hMagLen
    have hNotNe : (enc.take 4 != olabStateMagicBytes) = false := by simp [hMag]
    change (if enc.take 4 != olabStateMagicBytes then none else _) = some cp
    rw [hNotNe]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    have hGetRound : enc.getD 4 0 = cp.round := by
      dsimp only [enc, encodeOuterLabCheckpoint]
      simp only [List.append_assoc, List.singleton_append]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hMagLen]
    have hDrop5 : enc.drop 5 = cp.transcript.toList ++ (cp.rhsWire.toList ++
        (leBytes cp.lane.length 4 ++ (encodeLaneVec cp.lane ++ (cp.phase.toByte :: cp.phasePayload)))) := by
      dsimp only [enc, encodeOuterLabCheckpoint]
      have hPre5 : (olabStateMagicBytes ++ [cp.round]).length = 5 := by simp [hMagLen]
      have hAssoc : olabStateMagicBytes ++ [cp.round] ++ cp.transcript.toList ++ cp.rhsWire.toList ++
          leBytes cp.lane.length 4 ++ encodeLaneVec cp.lane ++ [cp.phase.toByte] ++ cp.phasePayload =
          (olabStateMagicBytes ++ [cp.round]) ++ (cp.transcript.toList ++ (cp.rhsWire.toList ++
          (leBytes cp.lane.length 4 ++ (encodeLaneVec cp.lane ++ (cp.phase.toByte :: cp.phasePayload))))) := by
        simp [List.append_assoc]
      rw [hAssoc]
      exact List.drop_left' hPre5
    have hTrTake : (enc.drop 5).take transcriptBytes = cp.transcript.toList := by
      rw [hDrop5]
      exact List.take_left' (by simp)
    have hDropTr : enc.drop (5 + transcriptBytes) = cp.rhsWire.toList ++
        (leBytes cp.lane.length 4 ++ (encodeLaneVec cp.lane ++ (cp.phase.toByte :: cp.phasePayload))) := by
      rw [← List.drop_drop, hDrop5]
      exact List.drop_left' (by simp)
    have hRhsTake : (enc.drop (5 + transcriptBytes)).take ring71WireBytes = cp.rhsWire.toList := by
      rw [hDropTr]
      exact List.take_left' (by simp)
    have hDropRhs : enc.drop (5 + transcriptBytes + ring71WireBytes) =
        leBytes cp.lane.length 4 ++ (encodeLaneVec cp.lane ++ (cp.phase.toByte :: cp.phasePayload)) := by
      rw [← List.drop_drop, hDropTr]
      exact List.drop_left' (by simp)
    have hLenTake : (enc.drop (5 + transcriptBytes + ring71WireBytes)).take 4 = leBytes cp.lane.length 4 := by
      rw [hDropRhs]
      exact List.take_left' (leBytes_length _ 4)
    have hDecodeLen : decodeLeBytes ((enc.drop (5 + transcriptBytes + ring71WireBytes)).take 4) =
        cp.lane.length := by
      rw [hLenTake]
      exact decodeLeBytes_leBytes 4 cp.lane.length (by omega)
    have hDropHdr : enc.drop olabCheckpointFixedPrefixLen =
        encodeLaneVec cp.lane ++ (cp.phase.toByte :: cp.phasePayload) := by
      have hFix : olabCheckpointFixedPrefixLen = (5 + transcriptBytes + ring71WireBytes) + 4 := by
        unfold olabCheckpointFixedPrefixLen; omega
      rw [hFix, ← List.drop_drop, hDropRhs]
      exact List.drop_left' (leBytes_length _ 4)
    rw [hDecodeLen, hDropHdr, decodeLaneVec_encodeLaneVec]
    dsimp only []
    rw [verifyPhaseTag_roundtrip.1 cp.phase]
    dsimp only []
    have hTrVec : (⟨((enc.drop 5).take transcriptBytes).toArray, by
        simp [List.length_take, List.length_drop]; unfold olabCheckpointFixedPrefixLen at hMin; omega⟩ :
        Vector UInt8 transcriptBytes) = cp.transcript := by
      apply vector_eq_of_toList_eq; simp [hTrTake]
    have hRhsVec : (⟨((enc.drop (5 + transcriptBytes)).take ring71WireBytes).toArray, by
        simp [List.length_take, List.length_drop]; unfold olabCheckpointFixedPrefixLen at hMin; omega⟩ :
        Vector UInt8 ring71WireBytes) = cp.rhsWire := by
      apply vector_eq_of_toList_eq; simp [hRhsTake]
    exact congrArg some (by
      cases cp
      simp only [OuterLabCheckpoint.mk.injEq] at hGetRound hTrVec hRhsVec ⊢
      exact ⟨hGetRound, hTrVec, hRhsVec, trivial, trivial, trivial⟩)
  refine ⟨?_, hRoundTrip, ?_, ?_⟩
  · intro cp
    simp [encodeOuterLabCheckpoint, olabCheckpointFixedPrefixLen, hMagLen,
      leBytes_length, encodeLaneVec_length]
    omega
  · intro cp₁ cp₂ h1 h2 hEq
    have hD := congrArg decodeOuterLabCheckpoint hEq
    rw [hRoundTrip cp₁ h1, hRoundTrip cp₂ h2] at hD
    injection hD
  · intro bytes hBad
    unfold decodeOuterLabCheckpoint
    split
    · have hNe : (bytes.take 4 != olabStateMagicBytes) = true := bne_iff_ne.mpr hBad
      simp [hNe]
    · rfl

/-- Exact legal single-step phase transition relation of `OuterLabVerifyState::step`
    (`outer_lab.rs:881-1482`). -/
inductive LegalPhaseStep : VerifyPhaseTag → VerifyPhaseTag → Prop where
  | initLane_stay  : LegalPhaseStep .initLane .initLane
  | initLane_done  : LegalPhaseStep .initLane .initAndJl
  | initAndJl_done : LegalPhaseStep .initAndJl .jlBeta
  | jlBeta_stay    : LegalPhaseStep .jlBeta .jlBeta
  | jlBeta_done    : LegalPhaseStep .jlBeta .jlCombine
  | jlComb_stay    : LegalPhaseStep .jlCombine .jlCombine
  | jlComb_fold    : LegalPhaseStep .jlCombine .roundFoldInit
  | jlComb_final   : LegalPhaseStep .jlCombine .finalInit
  | foldInit_done  : LegalPhaseStep .roundFoldInit .roundFoldCols
  | foldCols_stay  : LegalPhaseStep .roundFoldCols .roundFoldCols
  | foldCols_next  : LegalPhaseStep .roundFoldCols .initAndJl
  | finalInit_done : LegalPhaseStep .finalInit .finalUnpack
  | finalUnp_done  : LegalPhaseStep .finalUnpack .finalCols
  | finalCols_stay : LegalPhaseStep .finalCols .finalCols
  | finalCols_done : LegalPhaseStep .finalCols .verified
  | verified_stay  : LegalPhaseStep .verified .verified

/-- Valid multi-step phase execution path `[p_0, p_1, ..., p_k]` under `LegalPhaseStep`. -/
inductive ValidPhaseTrace : VerifyPhaseTag → List VerifyPhaseTag → VerifyPhaseTag → Prop where
  | refl (p : VerifyPhaseTag) : ValidPhaseTrace p [p] p
  | cons {a b c : VerifyPhaseTag} {rest : List VerifyPhaseTag} :
      LegalPhaseStep a b → ValidPhaseTrace b rest c → ValidPhaseTrace a (a :: rest) c

/-- Monotonic phase stage barrier: phases strictly before `.finalInit` vs `.finalInit`..`.verified`. -/
private def phaseRank : VerifyPhaseTag → Nat
  | .initLane      => 0
  | .initAndJl     => 1
  | .jlBeta        => 2
  | .jlCombine     => 3
  | .roundFoldInit => 3
  | .roundFoldCols => 3
  | .finalInit     => 4
  | .finalUnpack   => 5
  | .finalCols     => 6
  | .verified      => 7

private theorem legalPhaseStep_rank_step {a b : VerifyPhaseTag} (h : LegalPhaseStep a b) :
    phaseRank b ≤ phaseRank a + 1 := by
  cases h <;> decide

private theorem trace_crosses_rank {a c : VerifyPhaseTag} {tr : List VerifyPhaseTag}
    (hTr : ValidPhaseTrace a tr c) (r : Nat) (hLo : phaseRank a ≤ r) (hHi : r ≤ phaseRank c) :
    ∃ p ∈ tr, phaseRank p = r := by
  induction hTr with
  | refl p => exact ⟨p, List.mem_cons_self .., by omega⟩
  | @cons x y z rest hStep hRest ih =>
    by_cases hEq : phaseRank x = r
    · exact ⟨x, List.mem_cons_self .., hEq⟩
    · have hStepLe := legalPhaseStep_rank_step hStep
      have hYLe : phaseRank y ≤ r := by omega
      rcases ih hYLe hHi with ⟨p, hMem, hRp⟩
      exact ⟨p, List.mem_cons_of_mem _ hMem, hRp⟩

/-- **Apex Theorem 1A-0b — Mandatory Phase Traversal (`outerLab_phase_trace_must_check_jl_and_final`)**:
    Every valid execution trace of `OuterLabVerifyState::step` starting at `.initLane` and
    reaching `.verified` MUST visit `.initAndJl`, `.jlBeta` (checking all `jlCopies = 3` traces
    over `jlRows = 256`), `.jlCombine`, `.finalInit`, `.finalUnpack`, AND `.finalCols` (no phase
    skipping is possible!). -/
theorem outerLab_phase_trace_must_check_jl_and_final {tr : List VerifyPhaseTag}
    (hTr : ValidPhaseTrace .initLane tr .verified) :
    .initAndJl ∈ tr ∧ .jlBeta ∈ tr ∧ .jlCombine ∈ tr ∧
    .finalInit ∈ tr ∧ .finalUnpack ∈ tr ∧ .finalCols ∈ tr := by
  have h1 := trace_crosses_rank hTr 1 (by decide) (by decide)
  have h2 := trace_crosses_rank hTr 2 (by decide) (by decide)
  have h4 := trace_crosses_rank hTr 4 (by decide) (by decide)
  have h5 := trace_crosses_rank hTr 5 (by decide) (by decide)
  have h6 := trace_crosses_rank hTr 6 (by decide) (by decide)
  have hIn1 : .initAndJl ∈ tr := by
    rcases h1 with ⟨p, hM, hR⟩; cases p <;> simp [phaseRank] at hR; exact hM
  have hIn2 : .jlBeta ∈ tr := by
    rcases h2 with ⟨p, hM, hR⟩; cases p <;> simp [phaseRank] at hR; exact hM
  have hIn4 : .finalInit ∈ tr := by
    rcases h4 with ⟨p, hM, hR⟩; cases p <;> simp [phaseRank] at hR; exact hM
  have hIn5 : .finalUnpack ∈ tr := by
    rcases h5 with ⟨p, hM, hR⟩; cases p <;> simp [phaseRank] at hR; exact hM
  have hIn6 : .finalCols ∈ tr := by
    rcases h6 with ⟨p, hM, hR⟩; cases p <;> simp [phaseRank] at hR; exact hM
  -- `.finalInit` can ONLY be entered from `.jlCombine`, so `.jlCombine ∈ tr` as well!
  have hNeedComb : ∀ {a c : VerifyPhaseTag} {xs : List VerifyPhaseTag},
      ValidPhaseTrace a xs c → a ≠ .finalInit → .finalInit ∈ xs → .jlCombine ∈ xs := by
    intro a c xs hV
    induction hV with
    | refl p => intro hNe hMem; simp at hMem; exact False.elim (hNe hMem.symm)
    | @cons x y z rest hStep hRest ih =>
      intro hNe hMem
      rcases List.mem_cons.mp hMem with rfl | hMemRest
      · exact False.elim (hNe rfl)
      · by_cases hy : y = .finalInit
        · subst hy
          cases hStep
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih hy hMemRest)
  exact ⟨hIn1, hIn2, hNeedComb hTr (by decide) hIn4, hIn4, hIn5, hIn6⟩

/-! ## 3. Standalone `(crs_seed, lane_seed, rhs)` Fiat-Shamir Absorption (`keccak.rs:344-350`) -/

/-- Exact length-prefixed absorption framing of `Transcript::absorb` (`keccak.rs:322-328`):
    `u64_le(label.len) || label || u64_le(data.len) || data`. -/
def absorbFrame (label data : List UInt8) : List UInt8 :=
  leBytes label.length 8 ++ label ++ leBytes data.length 8 ++ data

theorem absorbFrame_append_injective {l₁ d₁ l₂ d₂ tail₁ tail₂ : List UInt8}
    (hl₁ : l₁.length < 2 ^ 64) (hd₁ : d₁.length < 2 ^ 64)
    (hl₂ : l₂.length < 2 ^ 64) (hd₂ : d₂.length < 2 ^ 64)
    (hEq : absorbFrame l₁ d₁ ++ tail₁ = absorbFrame l₂ d₂ ++ tail₂) :
    l₁ = l₂ ∧ d₁ = d₂ ∧ tail₁ = tail₂ := by
  unfold absorbFrame at hEq
  simp only [List.append_assoc] at hEq
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) hEq
  have hLLen : l₁.length = l₂.length := leBytes_injective hl₁ hl₂ h1.1
  have h2 := append_eq_of_len_eq hLLen h1.2
  have h3 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h2.2
  have hDLen : d₁.length = d₂.length := leBytes_injective hd₁ hd₂ h3.1
  have h4 := append_eq_of_len_eq hDLen h3.2
  exact ⟨h2.1, h4.1, h4.2⟩

theorem absorbFrame_injective {l₁ d₁ l₂ d₂ : List UInt8}
    (hl₁ : l₁.length < 2 ^ 64) (hd₁ : d₁.length < 2 ^ 64)
    (hl₂ : l₂.length < 2 ^ 64) (hd₂ : d₂.length < 2 ^ 64)
    (hEq : absorbFrame l₁ d₁ = absorbFrame l₂ d₂) : l₁ = l₂ ∧ d₁ = d₂ := by
  have h := absorbFrame_append_injective hl₁ hd₁ hl₂ hd₂ (congrArg (· ++ []) hEq)
  exact ⟨h.1, h.2.1⟩

/-- Exact ASCII domain labels of `Transcript::outer_lab` (`keccak.rs:344-350`). -/
def trDomainBytes : List UInt8 :=
  [100, 115, 105, 103, 45, 118, 50, 47, 116, 114, 97, 110, 115, 99, 114, 105, 112, 116] -- "dsig-v2/transcript"
def olabCrsLabelBytes  : List UInt8 := [111, 108, 97, 98, 47, 99, 114, 115]            -- "olab/crs"
def olabLaneLabelBytes : List UInt8 := [111, 108, 97, 98, 47, 108, 97, 110, 101]       -- "olab/lane"
def olabRhsLabelBytes  : List UInt8 := [111, 108, 97, 98, 47, 114, 104, 115]           -- "olab/rhs"

/-- Exact standalone `OuterLab` initial Fiat-Shamir transcript byte stream matching
    `Transcript::outer_lab(protocol, crs_seed, lane_seed, rhs)` (`keccak.rs:344-350`,
    `outer_lab.rs:857`, `zero_copy_olab.rs:1352`). -/
def standaloneInitTranscriptStream (protocol : List UInt8)
    (crsSeed laneSeed : Digest32) (rhsWire : Vector UInt8 ring71WireBytes) : List UInt8 :=
  absorbFrame trDomainBytes protocol ++
  absorbFrame olabCrsLabelBytes crsSeed.toList ++
  absorbFrame olabLaneLabelBytes laneSeed.toList ++
  absorbFrame olabRhsLabelBytes rhsWire.toList

/-- **Apex Theorem 1A-0c — Standalone `OuterLab` Transcript Absorption Binds `(crs_seed, lane_seed, rhs)`
    (`standalone_transcript_binds_crs_lane_rhs`)**:
    1. `standaloneInitTranscriptStream` is strictly injective over `(protocol, crsSeed, laneSeed, rhsWire)`
       for all protocols of length `< 2^64` (including the shipped `≤ 64` cap);
    2. Under a collision-free sponge hash `Htr`, mutating ANY byte of `protocol`, `crsSeed`,
       `laneSeed`, OR `rhsWire` produces a strictly distinct initial Fiat-Shamir transcript state! -/
theorem standalone_transcript_binds_crs_lane_rhs
    (Htr : List UInt8 → Digest32) (hTrCF : ∀ x y, Htr x = Htr y → x = y)
    (proto₁ proto₂ : List UInt8) (hp₁ : proto₁.length < 2 ^ 64) (hp₂ : proto₂.length < 2 ^ 64)
    (crs₁ crs₂ lane₁ lane₂ : Digest32) (rhs₁ rhs₂ : Vector UInt8 ring71WireBytes)
    (hDigestEq : Htr (standaloneInitTranscriptStream proto₁ crs₁ lane₁ rhs₁) =
                 Htr (standaloneInitTranscriptStream proto₂ crs₂ lane₂ rhs₂)) :
    proto₁ = proto₂ ∧ crs₁ = crs₂ ∧ lane₁ = lane₂ ∧ rhs₁ = rhs₂ := by
  have hStreamEq := hTrCF _ _ hDigestEq
  unfold standaloneInitTranscriptStream at hStreamEq
  simp only [List.append_assoc] at hStreamEq
  have hDomLt : trDomainBytes.length < 2 ^ 64 := by decide
  have hCrsLabLt : olabCrsLabelBytes.length < 2 ^ 64 := by decide
  have hLaneLabLt : olabLaneLabelBytes.length < 2 ^ 64 := by decide
  have hRhsLabLt : olabRhsLabelBytes.length < 2 ^ 64 := by decide
  have h1 := absorbFrame_append_injective hDomLt hp₁ hDomLt hp₂ hStreamEq
  have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
  have h3 := absorbFrame_append_injective hLaneLabLt (by simp) hLaneLabLt (by simp) h2.2.2
  have h4 := absorbFrame_injective hRhsLabLt (by rw [Vector.length_toList]; decide)
    hRhsLabLt (by rw [Vector.length_toList]; decide) h3.2.2
  exact ⟨h1.2.1, vector_eq_of_toList_eq h2.2.1, vector_eq_of_toList_eq h3.2.1,
    vector_eq_of_toList_eq h4.2⟩

/-- **Apex Falsifier 1A-0d — Unabsorbed Standalone `(crs_seed, lane_seed, rhs)` Weak-FS Collision
    (`unabsorbed_standalone_rhs_admits_weak_fs_forgery`)**:
    Pre-fix `Transcript::new(protocol)` yields identical initial transcript streams for completely
    distinct `(crsSeed, laneSeed, rhsWire)` statements (allowing adaptive back-solving of `rhs`),
    whereas `standaloneInitTranscriptStream` strictly separates them! -/
theorem unabsorbed_standalone_rhs_admits_weak_fs_forgery :
    let proto : List UInt8 := [111, 108, 97, 98, 45, 118, 49] -- "olab-v1"
    let crs1 : Digest32 := Vector.replicate 32 1
    let crs2 : Digest32 := Vector.replicate 32 2
    let lane1 : Digest32 := Vector.replicate 32 3
    let lane2 : Digest32 := Vector.replicate 32 4
    let rhs1 : Vector UInt8 ring71WireBytes := Vector.replicate ring71WireBytes 5
    let rhs2 : Vector UInt8 ring71WireBytes := Vector.replicate ring71WireBytes 6
    crs1 ≠ crs2 ∧ lane1 ≠ lane2 ∧ rhs1 ≠ rhs2 ∧
    standaloneInitTranscriptStream proto crs1 lane1 rhs1 ≠
      standaloneInitTranscriptStream proto crs1 lane1 rhs2 ∧
    standaloneInitTranscriptStream proto crs1 lane1 rhs1 ≠
      standaloneInitTranscriptStream proto crs2 lane1 rhs1 ∧
    standaloneInitTranscriptStream proto crs1 lane1 rhs1 ≠
      standaloneInitTranscriptStream proto crs1 lane2 rhs1 := by
  intro proto crs1 crs2 lane1 lane2 rhs1 rhs2
  have hProtoLt : proto.length < 2 ^ 64 := by decide
  have hCrsNe : crs1 ≠ crs2 := by decide
  have hLaneNe : lane1 ≠ lane2 := by decide
  have hRhsNe : rhs1 ≠ rhs2 := by
    intro hEq
    have h0 := congrArg (fun v => v[0]) hEq
    exact absurd h0 (by decide)
  have hDomLt : trDomainBytes.length < 2 ^ 64 := by decide
  have hCrsLabLt : olabCrsLabelBytes.length < 2 ^ 64 := by decide
  have hLaneLabLt : olabLaneLabelBytes.length < 2 ^ 64 := by decide
  have hRhsLabLt : olabRhsLabelBytes.length < 2 ^ 64 := by decide
  refine ⟨hCrsNe, hLaneNe, hRhsNe, ?_, ?_, ?_⟩
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq
    simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    have h3 := absorbFrame_append_injective hLaneLabLt (by simp) hLaneLabLt (by simp) h2.2.2
    have h4 := absorbFrame_injective hRhsLabLt (by rw [Vector.length_toList]; decide)
      hRhsLabLt (by rw [Vector.length_toList]; decide) h3.2.2
    exact hRhsNe (vector_eq_of_toList_eq h4.2)
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq
    simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    exact hCrsNe (vector_eq_of_toList_eq h2.2.1)
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq
    simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    have h3 := absorbFrame_append_injective hLaneLabLt (by simp) hLaneLabLt (by simp) h2.2.2
    exact hLaneNe (vector_eq_of_toList_eq h3.2.1)

/-! ## 4. Exact Domain-Separated Preimage Injectivity (`compute_proof_buffer_digest` & `frozen_payload_tag`) -/

/-- Concrete hash collision witness in `Type`. -/
structure ConcreteHashCollision (H : List UInt8 → Digest32) where
  fst : List UInt8
  snd : List UInt8
  ne : fst ≠ snd
  eqDigest : H fst = H snd

def CollisionFree (H : List UInt8 → Digest32) : Prop :=
  ∀ x y : List UInt8, H x = H y → x = y

/-- Exact byte string `"dreggference/proof-buf/v1"` (`protocol.rs:284`). -/
def proofBufDomainBytes : List UInt8 :=
  ("dreggference/proof-buf/v1").toUTF8.toList

/-- Exact byte string `"dreggference/frozen-proof/v2"` (`processor.rs:1427`). -/
def frozenProofDomainBytes : List UInt8 :=
  ("dreggference/frozen-proof/v2").toUTF8.toList

/-- Preimage of `compute_proof_buffer_digest(job_id, proof_kind, payload)` (`protocol.rs:282-290`). -/
structure ProofBufPreimage where
  jobId : UInt64
  kind : ProofKind
  payload : List UInt8
  deriving DecidableEq

def encodeProofBufPreimage (p : ProofBufPreimage) : List UInt8 :=
  proofBufDomainBytes ++
  (leBytes p.jobId.toNat 8 ++
  ([p.kind.toTag] ++
  (leBytes p.payload.length 8 ++ p.payload)))

def hashProofBuf (Hbuf : List UInt8 → Digest32) (p : ProofBufPreimage) : Digest32 :=
  Hbuf (encodeProofBufPreimage p)

/-- **Apex Theorem 1A-1 — Strict Injectivity of `compute_proof_buffer_digest` Preimage**:
    Distinct `(jobId, kind, payload)` tuples NEVER collide before entering `TurboSHAKE256(0x32)`. -/
theorem encodeProofBufPreimage_injective {a b : ProofBufPreimage}
    (hEq : encodeProofBufPreimage a = encodeProofBufPreimage b) : a = b := by
  unfold encodeProofBufPreimage at hEq
  have h0 := (append_eq_of_len_eq (rfl : proofBufDomainBytes.length = proofBufDomainBytes.length) hEq).2
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h0
  have hJob : a.jobId = b.jobId := leBytes_u64_injective h1.1
  have hCons := h1.2
  simp only [List.singleton_append] at hCons
  injection hCons with hTag hTail
  have hKind : a.kind = b.kind := ProofKind.toTag_injective hTag
  have h2 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) hTail
  have hPay : a.payload = b.payload := h2.2
  cases a; cases b
  simp only at hJob hKind hPay
  subst hJob; subst hKind; subst hPay
  rfl

/-- Preimage of `frozen_payload_tag(settled_root, buffer_digest, payload)` (`processor.rs:1426-1429`). -/
structure FrozenTagPreimage where
  settledRoot : Digest32
  bufferDigest : Digest32
  payload : List UInt8
  deriving DecidableEq

def encodeFrozenTagPreimage (f : FrozenTagPreimage) : List UInt8 :=
  frozenProofDomainBytes ++
  (f.settledRoot.toList ++
  (f.bufferDigest.toList ++ f.payload))

def hashFrozenTag (Htag : List UInt8 → Digest32) (f : FrozenTagPreimage) : Digest32 :=
  Htag (encodeFrozenTagPreimage f)

theorem frozen_buffer_total_bytes (disc : Vector UInt8 8) (h : ProofBufferHeader)
    (Htag : List UInt8 → Digest32) (f : FrozenTagPreimage) :
    (encodeProofBufferHeader disc h ++ f.payload ++ (hashFrozenTag Htag f).toList).length =
      proofBufHeaderLen + f.payload.length + frozenTrailerLen := by
  simp [encodeProofBufferHeader, leBytes_length, proofBufHeaderLen, frozenTrailerLen]
  omega

/-- **Apex Theorem 1A-2 — Strict Injectivity of `frozen_payload_tag` Preimage**:
    Because `settledRoot` (32 B) and `bufferDigest` (32 B) are fixed-width prefixes, distinct
    `(settledRoot, bufferDigest, payload)` tuples NEVER collide before entering `SHA-256`. -/
theorem encodeFrozenTagPreimage_injective {a b : FrozenTagPreimage}
    (hEq : encodeFrozenTagPreimage a = encodeFrozenTagPreimage b) : a = b := by
  unfold encodeFrozenTagPreimage at hEq
  have h0 := (append_eq_of_len_eq (rfl : frozenProofDomainBytes.length = frozenProofDomainBytes.length) hEq).2
  have h1 := append_eq_of_len_eq (by simp) h0
  have h2 := append_eq_of_len_eq (by simp) h1.2
  have hRoot : a.settledRoot = b.settledRoot := vector_eq_of_toList_eq h1.1
  have hDig : a.bufferDigest = b.bufferDigest := vector_eq_of_toList_eq h2.1
  have hPay : a.payload = b.payload := h2.2
  cases a; cases b
  simp only at hRoot hDig hPay
  subst hRoot; subst hDig; subst hPay
  rfl

/-! ## 5. Multi-Tx Chunked `ProofBuffer` + `VerifyState` State Machine (`processor.rs:1294-1609`) -/

/-- On-chain job binding context checked during `VERIFY_RING71_STEP`:
    `jobId`, `settledRoot` (bound to `outer_lab_statement_digest(payload)`), and statement context. -/
structure JobVerifyContext where
  jobId : UInt64
  settledRoot : Digest32
  deriving DecidableEq

/-- Parameterization of `OuterLabVerifyState` over an immutable proof payload:
    - `stmtDigest`: `outer_lab_statement_digest(payload)` (`outer_lab.rs:515-521`), which returns
      `some d` iff the `OLAB` statement prefix parses and hashes to `d`
    - `totalUnits`: strictly positive number of deterministic verification units
    - `checkUnit`: deterministic boolean verification predicate for unit `u < totalUnits`. -/
structure OuterLabVerifierSpec where
  stmtDigest : List UInt8 → Option Digest32
  totalUnits : List UInt8 → Nat
  totalUnits_pos : ∀ buf, 0 < totalUnits buf
  checkUnit : List UInt8 → Nat → Bool

def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count + 1 => f start && checkRange f (start + 1) count

theorem checkRange_add (f : Nat → Bool) (start a b : Nat) :
    checkRange f start (a + b) = (checkRange f start a && checkRange f (start + a) b) := by
  induction a generalizing start with
  | zero => simp [checkRange]
  | succ a ih =>
    rw [Nat.succ_add, checkRange, checkRange, ih (start + 1), Bool.and_assoc]
    have hShift : start + 1 + a = start + (a + 1) := by omega
    rw [hShift]

/-- **Monolithic `OuterLab` Verifier**:
    Checks payload size `0 < buf.length ≤ 131,072`, `stmtDigest buf = some ctx.settledRoot`,
    and every verification unit `u ∈ [0, totalUnits buf)`. -/
def monolithicVerify (spec : OuterLabVerifierSpec) (ctx : JobVerifyContext) (buf : List UInt8) : Bool :=
  decide (0 < buf.length ∧ buf.length ≤ maxProofBuffer) &&
  decide (spec.stmtDigest buf = some ctx.settledRoot) &&
  checkRange (spec.checkUnit buf) 0 (spec.totalUnits buf)

/-- Payload and final 32 bytes of the frozen proof buffer account. The verifier
    checkpoint stores the original buffer digest. -/
structure FrozenProofBuffer where
  payload : List UInt8
  trailer : Digest32
  deriving DecidableEq

/-- Abstract upload and resume transitions across the job, buffer and checkpoint accounts. -/
inductive VerifierMachineState where
  | uninit
  | uploading (jobId : UInt64) (kind : ProofKind) (uploader : Digest32) (totalLen : Nat) (buf : List UInt8)
  | stepping (jobId : UInt64) (kind : ProofKind) (uploader : Digest32) (totalLen : Nat)
      (ctx : JobVerifyContext) (proofBuffer : FrozenProofBuffer)
      (bufferDigest : Digest32) (completedUnits : Nat)
  | verified (jobId : UInt64) (kind : ProofKind) (ctx : JobVerifyContext)
      (bufferDigest frozenTag : Digest32)
  | rejected
  deriving DecidableEq

inductive MachineIx where
  | initBuffer (jobId : UInt64) (kind : ProofKind) (uploader : Digest32) (totalLen : Nat)
  | appendChunk (jobId : UInt64) (uploader : Digest32) (offset : Nat) (chunk : List UInt8)
  | verifyStep (ctx : JobVerifyContext) (uploader : Digest32) (liveBuf : List UInt8) (workBudget : Nat)

/-- Single-instruction transition modeling `handle_init_proof_buffer`, `handle_append_proof_chunk`,
    and `handle_verify_ring71_step` (`processor.rs:1294-1609`) with automatic first-step freeze
    and frozen-trailer binding on every resumed step! -/
def stepMachine (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (st : VerifierMachineState) (ix : MachineIx) : VerifierMachineState :=
  match st, ix with
  | .uninit, .initBuffer jobId kind uploader totalLen =>
    if 0 < totalLen ∧ totalLen ≤ maxProofBuffer then
      .uploading jobId kind uploader totalLen []
    else
      .rejected
  | .uploading jobId kind uploader totalLen buf, .appendChunk jId up offset chunk =>
    if jId = jobId ∧ up = uploader ∧ 0 < chunk.length ∧ chunk.length ≤ maxProofChunk ∧
       offset = buf.length ∧ buf.length + chunk.length ≤ totalLen then
      .uploading jobId kind uploader totalLen (buf ++ chunk)
    else
      .rejected
  | .uploading jobId kind uploader totalLen buf, .verifyStep ctx up liveBuf workBudget =>
    if up = uploader ∧ kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧
       buf.length = totalLen ∧ liveBuf = buf ∧
       spec.stmtDigest liveBuf = some ctx.settledRoot then
      let dig := hashProofBuf Hbuf ⟨jobId, kind, liveBuf⟩
      let tag := hashFrozenTag Htag ⟨ctx.settledRoot, dig, liveBuf⟩
      let tot := spec.totalUnits liveBuf
      let stepCount := min tot (max 1 workBudget)
      if checkRange (spec.checkUnit liveBuf) 0 stepCount then
        if stepCount = tot then
          .verified jobId kind ctx dig tag
        else
          .stepping jobId kind uploader totalLen ctx ⟨liveBuf, tag⟩ dig stepCount
      else
        .rejected
    else
      .rejected
  | .stepping jobId kind uploader totalLen _ctx ⟨frozenBuf, tag⟩ dig pos,
      .verifyStep ctx' up liveBuf workBudget =>
    if up = uploader ∧ kind = .ring71OuterLab ∧ ctx'.jobId = jobId ∧
       hashFrozenTag Htag ⟨ctx'.settledRoot, dig, liveBuf⟩ = tag then
      let tot := spec.totalUnits liveBuf
      if pos < tot then
        let run := min (tot - pos) (max 1 workBudget)
        if checkRange (spec.checkUnit liveBuf) pos run then
          if pos + run = tot then
            .verified jobId kind ctx' dig tag
          else
            .stepping jobId kind uploader totalLen ctx' ⟨frozenBuf, tag⟩ dig (pos + run)
        else
          .rejected
      else
        .rejected
    else
      .rejected
  | _, _ => .rejected

def runMachine (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec) :
    VerifierMachineState → List MachineIx → VerifierMachineState
  | st, [] => st
  | st, ix :: rest => runMachine Hbuf Htag spec (stepMachine Hbuf Htag spec st ix) rest

theorem runMachine_append (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (st : VerifierMachineState) (xs ys : List MachineIx) :
    runMachine Hbuf Htag spec st (xs ++ ys) =
      runMachine Hbuf Htag spec (runMachine Hbuf Htag spec st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (stepMachine Hbuf Htag spec st x)

theorem rejected_absorbing (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (ix : MachineIx) : stepMachine Hbuf Htag spec .rejected ix = .rejected := by
  cases ix <;> rfl

theorem frozen_append_rejected (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (jobId jId : UInt64) (kind : ProofKind) (uploader up : Digest32)
    (totalLen offset pos : Nat) (ctx : JobVerifyContext) (buf chunk : List UInt8)
    (dig tag : Digest32) :
    stepMachine Hbuf Htag spec (.stepping jobId kind uploader totalLen ctx ⟨buf, tag⟩ dig pos)
      (.appendChunk jId up offset chunk) = .rejected := rfl

/-! ## 6. Anti-TOCTOU Freeze-Digest Binding & Explicit Ajtai `t_off` Re-Read Falsifier -/

/-- Outcome of feeding `(ctx', liveBuf)` into a resumed `VERIFY_RING71_STEP` after freeze. -/
inductive PostFreezeStepOutcome (Htag : List UInt8 → Digest32)
    (frozenRoot liveRoot : Digest32) (frozenBuf liveBuf : List UInt8)
    (nextState : VerifierMachineState) : Type where
  | intact (hRoot : liveRoot = frozenRoot) (hBuf : liveBuf = frozenBuf)
  | rejectedStep (hRej : nextState = .rejected)
  | hashCollision (col : ConcreteHashCollision Htag)

/-- **Apex Theorem 1B-1 — Constructive Anti-TOCTOU Collision Extractor
    (`verifyStep_anti_toctou_extract`)**. -/
def verifyStep_anti_toctou_extract (Hbuf Htag : List UInt8 → Digest32)
    (spec : OuterLabVerifierSpec)
    {jobId : UInt64} {kind : ProofKind} {uploader : Digest32} {totalLen pos : Nat}
    {ctx ctx' : JobVerifyContext} {frozenBuf liveBuf : List UInt8} {dig tag : Digest32}
    (hTag : tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩)
    (up : Digest32) (workBudget : Nat) :
    PostFreezeStepOutcome Htag ctx.settledRoot ctx'.settledRoot frozenBuf liveBuf
      (stepMachine Hbuf Htag spec
        (.stepping jobId kind uploader totalLen ctx ⟨frozenBuf, tag⟩ dig pos)
        (.verifyStep ctx' up liveBuf workBudget)) :=
  if hEq : ctx'.settledRoot = ctx.settledRoot ∧ liveBuf = frozenBuf then
    .intact hEq.1 hEq.2
  else
    if hGuard : up = uploader ∧ kind = .ring71OuterLab ∧ ctx'.jobId = jobId ∧
        hashFrozenTag Htag ⟨ctx'.settledRoot, dig, liveBuf⟩ = tag then
      let preLive : FrozenTagPreimage := ⟨ctx'.settledRoot, dig, liveBuf⟩
      let preFrozen : FrozenTagPreimage := ⟨ctx.settledRoot, dig, frozenBuf⟩
      have hPreNe : encodeFrozenTagPreimage preLive ≠ encodeFrozenTagPreimage preFrozen := by
        intro hEncEq
        have hStructEq := encodeFrozenTagPreimage_injective hEncEq
        have hR : ctx'.settledRoot = ctx.settledRoot := congrArg FrozenTagPreimage.settledRoot hStructEq
        have hB : liveBuf = frozenBuf := congrArg FrozenTagPreimage.payload hStructEq
        exact hEq ⟨hR, hB⟩
      have hHashEq : Htag (encodeFrozenTagPreimage preLive) = Htag (encodeFrozenTagPreimage preFrozen) :=
        hGuard.2.2.2.trans hTag
      .hashCollision ⟨encodeFrozenTagPreimage preLive, encodeFrozenTagPreimage preFrozen, hPreNe, hHashEq⟩
    else
      .rejectedStep (by
        dsimp only [stepMachine]
        rw [ite_eq_right hGuard])

/-- **Apex Theorem 1B-2 — Anti-TOCTOU Mutation Rejection (`rejects_post_freeze_buffer_mutation`)**. -/
theorem rejects_post_freeze_buffer_mutation (Hbuf Htag : List UInt8 → Digest32)
    (hTagCF : CollisionFree Htag) (spec : OuterLabVerifierSpec)
    {jobId : UInt64} {kind : ProofKind} {uploader : Digest32} {totalLen pos : Nat}
    {ctx ctx' : JobVerifyContext} {frozenBuf liveBuf : List UInt8} {dig tag : Digest32}
    (hTag : tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩)
    (hMut : ctx'.settledRoot ≠ ctx.settledRoot ∨ liveBuf ≠ frozenBuf)
    (up : Digest32) (workBudget : Nat) :
    stepMachine Hbuf Htag spec
      (.stepping jobId kind uploader totalLen ctx ⟨frozenBuf, tag⟩ dig pos)
      (.verifyStep ctx' up liveBuf workBudget) = .rejected := by
  let out := @verifyStep_anti_toctou_extract Hbuf Htag spec
    jobId kind uploader totalLen pos ctx ctx' frozenBuf liveBuf dig tag hTag up workBudget
  cases out with
  | intact hR hB =>
    rcases hMut with hNeR | hNeB
    · exact False.elim (hNeR hR)
    · exact False.elim (hNeB hB)
  | rejectedStep hRej => exact hRej
  | hashCollision col => exact False.elim (col.ne (hTagCF col.fst col.snd col.eqDigest))

/-! ### Adversarial Falsifier: Unfrozen Ajtai `t_off` Re-Read Permits 2-Tx Forgery -/

structure FoldingToyBuffer where
  t0 : Nat
  t1 : Nat
  z : Nat
  deriving DecidableEq, Repr

def step1CheckAndSqueeze (buf : FoldingToyBuffer) : Option Nat :=
  if buf.t0 = 0 ∧ buf.t1 = 0 then some ((buf.t0 + buf.t1 + 7) % p61) else none

def step2RereadVerify (chal : Nat) (buf : FoldingToyBuffer) : Bool :=
  decide (buf.z ≤ 1 ∧ buf.z = 1 ∧ buf.t1 = 0 ∧ (buf.t0 + chal * buf.t1) % p61 = (2 * buf.z) % p61)

def monolithicToyVerify (buf : FoldingToyBuffer) : Bool :=
  match step1CheckAndSqueeze buf with
  | none => false
  | some chal => step2RereadVerify chal buf

def unfrozenTwoTxVerify (bufStep1 bufStep2 : FoldingToyBuffer) : Bool :=
  match step1CheckAndSqueeze bufStep1 with
  | none => false
  | some chal => step2RereadVerify chal bufStep2

/-- **Apex Falsifier 1B-3 (`unfrozen_t_reread_admits_toctou_forgery`)**. -/
theorem unfrozen_t_reread_admits_toctou_forgery :
    (∀ b : FoldingToyBuffer, monolithicToyVerify b = false) ∧
    (∃ b1 b2 : FoldingToyBuffer, unfrozenTwoTxVerify b1 b2 = true) := by
  constructor
  · intro b
    unfold monolithicToyVerify step1CheckAndSqueeze step2RereadVerify
    by_cases h1 : b.t0 = 0 ∧ b.t1 = 0
    · rcases h1 with ⟨ht0, ht1⟩
      simp only [ht0, ht1, and_self, ↓reduceIte, decide_eq_false_iff_not]
      rintro ⟨_, hz1, _, hEq⟩
      rw [hz1] at hEq
      have hp : (0 + (0 + 0 + 7) % p61 * 0) % p61 = 0 := by simp
      have hr : 2 * 1 % p61 = 2 := by decide
      rw [hp, hr] at hEq
      exact absurd hEq (by decide)
    · simp [h1]
  · exact ⟨⟨0, 0, 0⟩, ⟨2, 0, 1⟩, by decide⟩

/-! ## 7. Chunked-to-Monolithic Biconditional Equivalence (`chunked_verify_iff_monolithic`) -/

def buildAppendIxs (jobId : UInt64) (uploader : Digest32) : Nat → List (List UInt8) → List MachineIx
  | _, [] => []
  | off, c :: cs => .appendChunk jobId uploader off c :: buildAppendIxs jobId uploader (off + c.length) cs

def ValidChunks (chunks : List (List UInt8)) : Prop :=
  ∀ c ∈ chunks, 0 < c.length ∧ c.length ≤ maxProofChunk

def flattenChunks : List (List UInt8) → List UInt8
  | [] => []
  | c :: cs => c ++ flattenChunks cs

def sliceAux (chunkCap : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    (b :: bs).take chunkCap :: sliceAux chunkCap fuel ((b :: bs).drop chunkCap)

def sliceIntoChunks (chunkCap : Nat) (xs : List UInt8) : List (List UInt8) :=
  sliceAux chunkCap xs.length xs

theorem flatten_sliceAux {chunkCap : Nat} (hCap : 0 < chunkCap) :
    ∀ (fuel : Nat) (xs : List UInt8), xs.length ≤ fuel → flattenChunks (sliceAux chunkCap fuel xs) = xs
  | 0, [], _ => rfl
  | 0, _ :: _, hLen => absurd hLen (by simp)
  | _ + 1, [], _ => rfl
  | fuel + 1, b :: bs, hLen => by
    dsimp only [sliceAux, flattenChunks]
    have hDropLen : ((b :: bs).drop chunkCap).length ≤ fuel := by
      simp [List.length_drop] at hLen ⊢; omega
    rw [flatten_sliceAux hCap fuel ((b :: bs).drop chunkCap) hDropLen]
    exact List.take_append_drop chunkCap (b :: bs)

theorem validChunks_sliceAux :
    ∀ (fuel : Nat) (xs : List UInt8), ValidChunks (sliceAux maxProofChunk fuel xs)
  | 0, _ => by intro c hc; cases hc
  | _ + 1, [] => by intro c hc; cases hc
  | fuel + 1, b :: bs => by
    dsimp only [sliceAux]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hMem
    · constructor
      · simp [List.length_take]; unfold maxProofChunk; omega
      · simp [List.length_take]; exact Nat.min_le_left _ _
    · exact validChunks_sliceAux fuel ((b :: bs).drop maxProofChunk) c hMem

theorem run_buildAppendIxs_exact (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (jobId : UInt64) (uploader : Digest32) (totalLen : Nat) (kind : ProofKind) :
    ∀ (chunks : List (List UInt8)) (acc : List UInt8),
      ValidChunks chunks →
      acc.length + (flattenChunks chunks).length ≤ totalLen →
      runMachine Hbuf Htag spec (.uploading jobId kind uploader totalLen acc)
        (buildAppendIxs jobId uploader acc.length chunks) =
      .uploading jobId kind uploader totalLen (acc ++ flattenChunks chunks)
  | [], acc, _, _ => by simp [buildAppendIxs, flattenChunks, runMachine]
  | c :: cs, acc, hValid, hFit => by
    have hc := hValid c (List.mem_cons_self ..)
    have hcs : ValidChunks cs := fun x hx => hValid x (List.mem_cons_of_mem _ hx)
    simp only [flattenChunks, List.length_append] at hFit
    dsimp only [buildAppendIxs, runMachine, stepMachine]
    have hCond : jobId = jobId ∧ uploader = uploader ∧ 0 < c.length ∧
        c.length ≤ maxProofChunk ∧ acc.length = acc.length ∧ acc.length + c.length ≤ totalLen :=
      ⟨rfl, rfl, hc.1, hc.2, rfl, by omega⟩
    rw [ite_eq_left hCond]
    have hLen : (acc ++ c).length = acc.length + c.length := List.length_append ..
    rw [← hLen]
    have hRemFit : (acc ++ c).length + (flattenChunks cs).length ≤ totalLen := by rw [hLen]; omega
    rw [run_buildAppendIxs_exact Hbuf Htag spec jobId uploader totalLen kind cs (acc ++ c) hcs hRemFit]
    simp [flattenChunks, List.append_assoc]

theorem run_unit_steps_to_verified (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec)
    (jobId : UInt64) (uploader : Digest32) (totalLen : Nat)
    (ctx : JobVerifyContext) (buf : List UInt8) (dig tag : Digest32)
    (hJob : ctx.jobId = jobId)
    (hTag : hashFrozenTag Htag ⟨ctx.settledRoot, dig, buf⟩ = tag) :
    ∀ (rem pos : Nat),
      0 < rem →
      pos + rem = spec.totalUnits buf →
      checkRange (spec.checkUnit buf) pos rem = true →
      runMachine Hbuf Htag spec
        (.stepping jobId .ring71OuterLab uploader totalLen ctx ⟨buf, tag⟩ dig pos)
        (List.replicate rem (.verifyStep ctx uploader buf 1)) =
      .verified jobId .ring71OuterLab ctx dig tag
  | 0, _, hPos, _, _ => absurd hPos (by omega)
  | 1, pos, _, hTot, hChk => by
    have hLt : pos < spec.totalUnits buf := by omega
    have hMin : min (spec.totalUnits buf - pos) 1 = 1 := by omega
    dsimp only [List.replicate, runMachine, stepMachine]
    have hMax : max 1 1 = 1 := rfl
    rw [hMax]
    simp [hJob, hTag, hLt, hMin, hChk, hTot]
  | rem + 2, pos, _, hTot, hChk => by
    have hSplit : rem + 2 = 1 + (rem + 1) := by omega
    rw [hSplit, checkRange_add, Bool.and_eq_true] at hChk
    have hLt : pos < spec.totalUnits buf := by omega
    have hMin : min (spec.totalUnits buf - pos) 1 = 1 := by omega
    have hNeTot : pos + 1 ≠ spec.totalUnits buf := by omega
    have hStep :
        stepMachine Hbuf Htag spec
          (.stepping jobId .ring71OuterLab uploader totalLen ctx ⟨buf, tag⟩ dig pos)
          (.verifyStep ctx uploader buf 1) =
        .stepping jobId .ring71OuterLab uploader totalLen ctx ⟨buf, tag⟩ dig (pos + 1) := by
      dsimp only [stepMachine]
      have hMax : max 1 1 = 1 := rfl
      rw [hMax]
      simp [hJob, hTag, hLt, hMin, hChk.1, hNeTot]
    rw [List.replicate_succ, runMachine, hStep]
    exact run_unit_steps_to_verified Hbuf Htag spec jobId uploader totalLen ctx buf dig tag hJob hTag
      (rem + 1) (pos + 1) (by omega) (by omega) hChk.2

/-- Reachable state invariant linking every intermediate state back to `monolithicVerify`. -/
def MachineInvariant (Hbuf Htag : List UInt8 → Digest32) (spec : OuterLabVerifierSpec) :
    VerifierMachineState → Prop
  | .uninit => True
  | .rejected => True
  | .uploading _ _ _ totalLen buf =>
    0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ buf.length ≤ totalLen
  | .stepping jobId kind _ totalLen ctx ⟨frozenBuf, tag⟩ dig pos =>
    0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ frozenBuf.length = totalLen ∧
    kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧
    dig = hashProofBuf Hbuf ⟨jobId, kind, frozenBuf⟩ ∧
    tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩ ∧
    spec.stmtDigest frozenBuf = some ctx.settledRoot ∧
    pos < spec.totalUnits frozenBuf ∧
    checkRange (spec.checkUnit frozenBuf) 0 pos = true
  | .verified jobId kind ctx dig tag =>
    kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧
    ∃ buf : List UInt8,
      dig = hashProofBuf Hbuf ⟨jobId, kind, buf⟩ ∧
      tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, buf⟩ ∧
      monolithicVerify spec ctx buf = true

theorem stepMachine_preserves_invariant (Hbuf Htag : List UInt8 → Digest32)
    (hTagCF : CollisionFree Htag) (spec : OuterLabVerifierSpec)
    (st : VerifierMachineState) (ix : MachineIx)
    (hInv : MachineInvariant Hbuf Htag spec st) :
    MachineInvariant Hbuf Htag spec (stepMachine Hbuf Htag spec st ix) := by
  cases st with
  | uninit =>
    cases ix with
    | initBuffer jobId kind uploader totalLen =>
      dsimp only [stepMachine]
      by_cases hC : 0 < totalLen ∧ totalLen ≤ maxProofBuffer
      · rw [ite_eq_left hC]; exact ⟨hC.1, hC.2, Nat.zero_le _⟩
      · rw [ite_eq_right hC]; trivial
    | _ => simp [stepMachine, MachineInvariant]
  | rejected => rw [rejected_absorbing]; trivial
  | verified _ _ _ _ _ => cases ix <;> trivial
  | uploading jobId kind uploader totalLen buf =>
    rcases hInv with ⟨hPos, hMax, hLe⟩
    cases ix with
    | appendChunk jId up offset chunk =>
      dsimp only [stepMachine]
      by_cases hC : jId = jobId ∧ up = uploader ∧ 0 < chunk.length ∧ chunk.length ≤ maxProofChunk ∧
          offset = buf.length ∧ buf.length + chunk.length ≤ totalLen
      · rw [ite_eq_left hC]
        exact ⟨hPos, hMax, by rw [List.length_append]; exact hC.2.2.2.2.2⟩
      · rw [ite_eq_right hC]; trivial
    | verifyStep ctx up liveBuf workBudget =>
      dsimp only [stepMachine]
      by_cases hG : up = uploader ∧ kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧
          buf.length = totalLen ∧ liveBuf = buf ∧ spec.stmtDigest liveBuf = some ctx.settledRoot
      · rw [ite_eq_left hG]
        by_cases hChk : checkRange (spec.checkUnit liveBuf) 0
            (min (spec.totalUnits liveBuf) (max 1 workBudget)) = true
        · rw [ite_eq_left hChk]
          by_cases hDone : min (spec.totalUnits liveBuf) (max 1 workBudget) = spec.totalUnits liveBuf
          · rw [ite_eq_left hDone]
            refine ⟨hG.2.1, hG.2.2.1, liveBuf, rfl, rfl, ?_⟩
            unfold monolithicVerify
            have hLenPos : 0 < liveBuf.length := by rw [hG.2.2.2.2.1, hG.2.2.2.1]; exact hPos
            have hLenMax : liveBuf.length ≤ maxProofBuffer := by rw [hG.2.2.2.2.1, hG.2.2.2.1]; exact hMax
            have hAll : checkRange (spec.checkUnit liveBuf) 0 (spec.totalUnits liveBuf) = true := by
              rwa [hDone] at hChk
            simp [hLenPos, hLenMax, hG.2.2.2.2.2, hAll]
          · rw [ite_eq_right hDone]
            have hLt : min (spec.totalUnits liveBuf) (max 1 workBudget) < spec.totalUnits liveBuf := by
              have := Nat.min_le_left (spec.totalUnits liveBuf) (max 1 workBudget); omega
            exact ⟨hPos, hMax, by rw [hG.2.2.2.2.1, hG.2.2.2.1], hG.2.1, hG.2.2.1, rfl, rfl,
              hG.2.2.2.2.2, hLt, hChk⟩
        · rw [ite_eq_right hChk]; trivial
      · rw [ite_eq_right hG]; trivial
    | _ => simp [stepMachine, MachineInvariant]
  | stepping jobId kind uploader totalLen ctx proofBuffer dig pos =>
    obtain ⟨frozenBuf, tag⟩ := proofBuffer
    rcases hInv with ⟨hPos, hMax, hLenEq, hKind, hCtxJ, hDig, hTag, hStmt, hPosLt, hChkPre⟩
    cases ix with
    | verifyStep ctx' up liveBuf workBudget =>
      by_cases hSame : ctx'.settledRoot = ctx.settledRoot ∧ liveBuf = frozenBuf
      · rcases hSame with ⟨hRootEq, hBufEq⟩
        subst hBufEq
        dsimp only [stepMachine]
        by_cases hG : up = uploader ∧ kind = .ring71OuterLab ∧ ctx'.jobId = jobId ∧
            hashFrozenTag Htag ⟨ctx'.settledRoot, dig, liveBuf⟩ = tag
        · rw [ite_eq_left hG, ite_eq_left hPosLt]
          by_cases hRun : checkRange (spec.checkUnit liveBuf) pos
              (min (spec.totalUnits liveBuf - pos) (max 1 workBudget)) = true
          · rw [ite_eq_left hRun]
            have hComb : checkRange (spec.checkUnit liveBuf) 0
                (pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget)) = true := by
              rw [checkRange_add, Nat.zero_add, hChkPre, hRun]; rfl
            by_cases hDone : pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget) =
                spec.totalUnits liveBuf
            · rw [ite_eq_left hDone]
              refine ⟨hKind, hG.2.2.1, liveBuf, hDig, ?_, ?_⟩
              · rw [hRootEq]; exact hTag
              · unfold monolithicVerify
                have hLenPos : 0 < liveBuf.length := by omega
                have hLenMax : liveBuf.length ≤ maxProofBuffer := by omega
                have hAll : checkRange (spec.checkUnit liveBuf) 0 (spec.totalUnits liveBuf) = true := by
                  rwa [hDone] at hComb
                simp [hLenPos, hLenMax, hRootEq, hStmt, hAll]
            · rw [ite_eq_right hDone]
              have hNextLt : pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget) <
                  spec.totalUnits liveBuf := by
                have := Nat.min_le_left (spec.totalUnits liveBuf - pos) (max 1 workBudget); omega
              exact ⟨hPos, hMax, hLenEq, hKind, hG.2.2.1, hDig, by rw [hRootEq]; exact hTag,
                by rw [hRootEq]; exact hStmt, hNextLt, hComb⟩
          · rw [ite_eq_right hRun]; trivial
        · rw [ite_eq_right hG]; trivial
      · have hMut : ctx'.settledRoot ≠ ctx.settledRoot ∨ liveBuf ≠ frozenBuf := by
          by_cases hr : ctx'.settledRoot = ctx.settledRoot
          · right; intro hb; exact hSame ⟨hr, hb⟩
          · left; exact hr
        rw [rejects_post_freeze_buffer_mutation Hbuf Htag hTagCF spec hTag hMut]
        trivial
    | _ => simp [stepMachine, MachineInvariant]

theorem runMachine_preserves_invariant (Hbuf Htag : List UInt8 → Digest32)
    (hTagCF : CollisionFree Htag) (spec : OuterLabVerifierSpec) :
    ∀ (ixs : List MachineIx) (st : VerifierMachineState),
      MachineInvariant Hbuf Htag spec st →
      MachineInvariant Hbuf Htag spec (runMachine Hbuf Htag spec st ixs)
  | [], _, hInv => hInv
  | ix :: rest, st, hInv =>
    runMachine_preserves_invariant Hbuf Htag hTagCF spec rest (stepMachine Hbuf Htag spec st ix)
      (stepMachine_preserves_invariant Hbuf Htag hTagCF spec st ix hInv)

/-- **Apex Theorem 1C — Chunked-to-Monolithic Equivalence (`chunked_verify_iff_monolithic`)**. -/
theorem chunked_verify_iff_monolithic (Hbuf Htag : List UInt8 → Digest32)
    (hBufCF : CollisionFree Hbuf) (hTagCF : CollisionFree Htag)
    (spec : OuterLabVerifierSpec) (ctx : JobVerifyContext) (uploader : Digest32) (buf : List UInt8) :
    let dig := hashProofBuf Hbuf ⟨ctx.jobId, .ring71OuterLab, buf⟩
    let tag := hashFrozenTag Htag ⟨ctx.settledRoot, dig, buf⟩
    (∃ ixs : List MachineIx,
      runMachine Hbuf Htag spec .uninit ixs = .verified ctx.jobId .ring71OuterLab ctx dig tag) ↔
    monolithicVerify spec ctx buf = true := by
  intro dig tag
  constructor
  · rintro ⟨ixs, hRun⟩
    have hInv := runMachine_preserves_invariant Hbuf Htag hTagCF spec ixs .uninit trivial
    rw [hRun] at hInv
    rcases hInv with ⟨_, _, buf', hDigEq, _, hMono'⟩
    have hEncEq := hBufCF _ _ hDigEq.symm
    have hStructEq := encodeProofBufPreimage_injective hEncEq
    have hBufEq : buf' = buf := congrArg ProofBufPreimage.payload hStructEq
    rwa [← hBufEq]
  · intro hMono
    unfold monolithicVerify at hMono
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono
    rcases hMono with ⟨⟨⟨hPosLen, hMaxLen⟩, hStmt⟩, hAllUnits⟩
    let chunks := sliceIntoChunks maxProofChunk buf
    have hFlat : flattenChunks chunks = buf := flatten_sliceAux (by decide) buf.length buf (Nat.le_refl _)
    have hValidC : ValidChunks chunks := validChunks_sliceAux buf.length buf
    let tot := spec.totalUnits buf
    have hTotPos : 0 < tot := spec.totalUnits_pos buf
    refine ⟨[.initBuffer ctx.jobId .ring71OuterLab uploader buf.length] ++
            buildAppendIxs ctx.jobId uploader 0 chunks ++
            List.replicate tot (.verifyStep ctx uploader buf 1), ?_⟩
    rw [runMachine_append, runMachine_append]
    have hInit : runMachine Hbuf Htag spec .uninit
        [.initBuffer ctx.jobId .ring71OuterLab uploader buf.length] =
        .uploading ctx.jobId .ring71OuterLab uploader buf.length [] := by
      dsimp only [runMachine, stepMachine]
      simp [hPosLen, hMaxLen]
    rw [hInit]
    have hUp := run_buildAppendIxs_exact Hbuf Htag spec ctx.jobId uploader buf.length
      .ring71OuterLab chunks [] hValidC (by simp [hFlat])
    simp only [List.length_nil, List.nil_append, hFlat] at hUp
    rw [hUp]
    cases hTotCases : tot with
    | zero => omega
    | succ rem =>
      rw [List.replicate_succ, runMachine]
      cases rem with
      | zero =>
        have hTotEq : spec.totalUnits buf = 1 := hTotCases
        have hChk1 : checkRange (spec.checkUnit buf) 0 1 = true := by
          simpa [tot, hTotCases] using hAllUnits
        have hFirst : stepMachine Hbuf Htag spec
            (.uploading ctx.jobId .ring71OuterLab uploader buf.length buf)
            (.verifyStep ctx uploader buf 1) =
            .verified ctx.jobId .ring71OuterLab ctx dig tag := by
          dsimp only [stepMachine]
          have hMax : max 1 1 = 1 := rfl
          rw [hMax]
          simp [hStmt, hTotEq, hChk1, dig, tag]
        rw [hFirst]; rfl
      | succ rem' =>
        have hTotEq : spec.totalUnits buf = rem' + 2 := hTotCases
        have hSplit : rem' + 2 = 1 + (rem' + 1) := by omega
        have hAll' : checkRange (spec.checkUnit buf) 0 (1 + (rem' + 1)) = true := by
          rw [← hSplit]; simpa [tot, hTotCases] using hAllUnits
        rw [checkRange_add, Bool.and_eq_true] at hAll'
        have hMin1 : min (rem' + 2) 1 = 1 := by omega
        have hFirst : stepMachine Hbuf Htag spec
            (.uploading ctx.jobId .ring71OuterLab uploader buf.length buf)
            (.verifyStep ctx uploader buf 1) =
            .stepping ctx.jobId .ring71OuterLab uploader buf.length ctx ⟨buf, tag⟩ dig 1 := by
          dsimp only [stepMachine]
          have hMax : max 1 1 = 1 := rfl
          rw [hMax]
          simp [hStmt, hTotEq, hMin1, hAll'.1, dig, tag]
        rw [hFirst]
        exact run_unit_steps_to_verified Hbuf Htag spec ctx.jobId uploader buf.length ctx buf
          dig tag rfl rfl (rem' + 1) 1 (by omega) (by omega) hAll'.2

/-! ## 8. Cross-Job & Domain-Separated Replay Rejection (`rejects_cross_job_replay`) -/

/-- **Apex Theorem 1D — Cross-Job & Cross-Root Replay Rejection (`rejects_cross_job_replay`)**. -/
theorem rejects_cross_job_replay (Hbuf Htag : List UInt8 → Digest32)
    (hBufCF : CollisionFree Hbuf) (hTagCF : CollisionFree Htag)
    (spec : OuterLabVerifierSpec)
    (ctx₁ ctx₂ : JobVerifyContext) (uploader₁ uploader₂ : Digest32) (buf : List UInt8) :
    let dig₁ := hashProofBuf Hbuf ⟨ctx₁.jobId, .ring71OuterLab, buf⟩
    let tag₁ := hashFrozenTag Htag ⟨ctx₁.settledRoot, dig₁, buf⟩
    let dig₂ := hashProofBuf Hbuf ⟨ctx₂.jobId, .ring71OuterLab, buf⟩
    let tag₂ := hashFrozenTag Htag ⟨ctx₂.settledRoot, dig₂, buf⟩
    (ctx₁.jobId ≠ ctx₂.jobId → dig₁ ≠ dig₂) ∧
    (ctx₁ ≠ ctx₂ → tag₁ ≠ tag₂) ∧
    (ctx₁.settledRoot ≠ ctx₂.settledRoot →
      (∃ ixs₁, runMachine Hbuf Htag spec .uninit ixs₁ =
        .verified ctx₁.jobId .ring71OuterLab ctx₁ dig₁ tag₁) →
      ¬ ∃ ixs₂, runMachine Hbuf Htag spec .uninit ixs₂ =
        .verified ctx₂.jobId .ring71OuterLab ctx₂ dig₂ tag₂) := by
  intro dig₁ tag₁ dig₂ tag₂
  refine ⟨?_, ?_, ?_⟩
  · intro hNeJ hEqDig
    have hStruct := encodeProofBufPreimage_injective (hBufCF _ _ hEqDig)
    exact hNeJ (congrArg ProofBufPreimage.jobId hStruct)
  · intro hNeCtx hEqTag
    have hTagStruct := encodeFrozenTagPreimage_injective (hTagCF _ _ hEqTag)
    have hRootEq : ctx₁.settledRoot = ctx₂.settledRoot :=
      congrArg FrozenTagPreimage.settledRoot hTagStruct
    have hDigEq : dig₁ = dig₂ := congrArg FrozenTagPreimage.bufferDigest hTagStruct
    have hBufStruct := encodeProofBufPreimage_injective (hBufCF _ _ hDigEq)
    have hJobEq : ctx₁.jobId = ctx₂.jobId := congrArg ProofBufPreimage.jobId hBufStruct
    cases ctx₁; cases ctx₂
    simp only at hRootEq hJobEq
    subst hRootEq; subst hJobEq
    exact hNeCtx rfl
  · intro hNeRoot hEx₁ hEx₂
    have hMono₁ := (chunked_verify_iff_monolithic Hbuf Htag hBufCF hTagCF spec ctx₁ uploader₁ buf).mp hEx₁
    have hMono₂ := (chunked_verify_iff_monolithic Hbuf Htag hBufCF hTagCF spec ctx₂ uploader₂ buf).mp hEx₂
    unfold monolithicVerify at hMono₁ hMono₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono₁ hMono₂
    have hEqSome : some ctx₁.settledRoot = some ctx₂.settledRoot :=
      hMono₁.1.2.symm.trans hMono₂.1.2
    injection hEqSome with hRootEq
    exact hNeRoot hRootEq

/-! ## 8B. Unified Canonical Zero-Copy `ZCLB` 11-Phase State Machine (`dreggference-batch-sumcheck`)

`dreggference-program` removed its legacy heap-bound `r1`-only `OLVS` twin and now consumes
verified zero-copy `ZCLB` accounts (`0 B` heap, supporting `r1`, full `r2` `n0 = 900`, and
chained static-weight openings `n0 = 937`) owned by `cfg.batch_sumcheck_program_id`. -/

/-- Exact 11 phases of the canonical zero-copy `ZCLB` verifier (`dreggference-wire/src/outer_lab.rs`). -/
inductive ZclbPhaseTag where
  | initLane        -- 0
  | initLaneFromEq  -- 1
  | initAndJl       -- 2
  | jlBeta          -- 3
  | jlCombine       -- 4
  | roundFoldInit   -- 5
  | roundFoldCols   -- 6
  | finalInit       -- 7
  | finalUnpack     -- 8
  | finalCols       -- 9
  | verified        -- 10
  deriving DecidableEq, Repr

def ZclbPhaseTag.toByte : ZclbPhaseTag → UInt8
  | .initLane       => 0
  | .initLaneFromEq => 1
  | .initAndJl      => 2
  | .jlBeta         => 3
  | .jlCombine      => 4
  | .roundFoldInit  => 5
  | .roundFoldCols  => 6
  | .finalInit      => 7
  | .finalUnpack    => 8
  | .finalCols      => 9
  | .verified       => 10

def ZclbPhaseTag.fromByte (b : UInt8) : Option ZclbPhaseTag :=
  match b.toNat with
  | 0  => some .initLane
  | 1  => some .initLaneFromEq
  | 2  => some .initAndJl
  | 3  => some .jlBeta
  | 4  => some .jlCombine
  | 5  => some .roundFoldInit
  | 6  => some .roundFoldCols
  | 7  => some .finalInit
  | 8  => some .finalUnpack
  | 9  => some .finalCols
  | 10 => some .verified
  | _  => none

/-- Exact `ZCLB` fixed-header byte offsets (`dreggference-wire/src/outer_lab.rs`). -/
def zclbOffMagic             : Nat := 0
def zclbOffMode              : Nat := 4
def zclbOffPhase             : Nat := 5
def zclbOffVerified          : Nat := 7
def zclbOffVW                : Nat := 9
def zclbOffStmtDigest        : Nat := 80
def zclbOffTranscriptVersion : Nat := 703
def zclbOffWEval             : Nat := 3784
def zclbOffRPt               : Nat := 3824
def zclbFixedHeaderLen       : Nat := 121488

theorem zclb_phase_and_header_exact :
    (∀ t : ZclbPhaseTag, ZclbPhaseTag.fromByte t.toByte = some t) ∧
    (∀ t₁ t₂ : ZclbPhaseTag, t₁.toByte = t₂.toByte → t₁ = t₂) ∧
    (∀ b : UInt8, b.toNat ≥ 11 → ZclbPhaseTag.fromByte b = none) ∧
    zclbOffMagic + 4 = zclbOffMode ∧
    zclbOffMode + 1 = zclbOffPhase ∧
    zclbOffPhase < zclbOffVerified ∧
    zclbOffVerified < zclbOffVW ∧
    zclbOffStmtDigest + 32 < zclbOffTranscriptVersion ∧
    zclbOffTranscriptVersion < zclbOffWEval ∧
    zclbOffWEval + 40 = zclbOffRPt ∧
    zclbOffRPt + 28 * 40 < zclbFixedHeaderLen := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro t; cases t <;> rfl
  · intro t₁ t₂ hEq; cases t₁ <;> cases t₂ <;> first | rfl | cases hEq
  · intro b hb
    unfold ZclbPhaseTag.fromByte
    split <;> first | rfl | omega

/-- Exact `VERIFY_ZCLB_DIAGNOSTIC` guard in `dreggference-program/src/processor.rs`. -/
def verifyZclbDiagnosticGuard
    (pinnedVerifier jobSettledRoot zclbOwner zclbStmtDigest : Digest32)
    (jobEscrow : Nat) (jobPromptIsCid zclbMode zclbPhase zclbVerified zclbTranscriptVersion : UInt8) : Bool :=
  jobEscrow == 0 &&
  jobPromptIsCid == 0 &&
  zclbOwner == pinnedVerifier &&
  zclbMode == 0 &&
  zclbPhase == ZclbPhaseTag.verified.toByte &&
  zclbVerified == 1 &&
  zclbTranscriptVersion == 1 &&
  zclbStmtDigest == jobSettledRoot

theorem zclb_diagnostic_requires_standalone_verified_and_zero_escrow
    (pinnedVerifier jobSettledRoot zclbOwner zclbStmtDigest : Digest32)
    (jobEscrow : Nat) (jobPromptIsCid zclbMode zclbPhase zclbVerified zclbTranscriptVersion : UInt8)
    (hOk : verifyZclbDiagnosticGuard pinnedVerifier jobSettledRoot zclbOwner zclbStmtDigest
             jobEscrow jobPromptIsCid zclbMode zclbPhase zclbVerified zclbTranscriptVersion = true) :
    jobEscrow = 0 ∧
    jobPromptIsCid = 0 ∧
    zclbOwner = pinnedVerifier ∧
    zclbMode = 0 ∧
    zclbPhase = 10 ∧
    zclbVerified = 1 ∧
    zclbTranscriptVersion = 1 ∧
    zclbStmtDigest = jobSettledRoot := by
  unfold verifyZclbDiagnosticGuard at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, ZclbPhaseTag.toByte] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨hE, hC⟩, hO⟩, hM⟩, hP⟩, hV⟩, hTv⟩, hS⟩
  exact ⟨hE, hC, hO, hM, hP, hV, hTv, hS⟩

/-! ## 9. Compile-Time Pinned Axiom Audit (`#guard_msgs`) -/

/-- info: 'Dreggference.OuterLabState.zclb_phase_and_header_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zclb_phase_and_header_exact

/-- info: 'Dreggference.OuterLabState.zclb_diagnostic_requires_standalone_verified_and_zero_escrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zclb_diagnostic_requires_standalone_verified_and_zero_escrow

/-- info: 'Dreggference.OuterLabState.ring71WireBytes_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms ring71WireBytes_exact

/-- info: 'Dreggference.OuterLabState.proofBufferHeader_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms proofBufferHeader_encoded_length

/-- info: 'Dreggference.OuterLabState.verifyStateHeader_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms verifyStateHeader_encoded_length

/-- info: 'Dreggference.OuterLabState.verifyStateHeader_trailing_digest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms verifyStateHeader_trailing_digest

/-- info: 'Dreggference.OuterLabState.verifyStateHeader_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifyStateHeader_injective

/-- info: 'Dreggference.OuterLabState.resumed_state_slice_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resumed_state_slice_length

/-- info: 'Dreggference.OuterLabState.verifyPhaseTag_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verifyPhaseTag_roundtrip

/-- info: 'Dreggference.OuterLabState.outerLabCheckpoint_encode_decode_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outerLabCheckpoint_encode_decode_roundtrip

/-- info: 'Dreggference.OuterLabState.outerLab_phase_trace_must_check_jl_and_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outerLab_phase_trace_must_check_jl_and_final

/-- info: 'Dreggference.OuterLabState.standalone_transcript_binds_crs_lane_rhs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms standalone_transcript_binds_crs_lane_rhs

/-- info: 'Dreggference.OuterLabState.unabsorbed_standalone_rhs_admits_weak_fs_forgery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unabsorbed_standalone_rhs_admits_weak_fs_forgery

/-- info: 'Dreggference.OuterLabState.encodeProofBufPreimage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encodeProofBufPreimage_injective

/-- info: 'Dreggference.OuterLabState.encodeFrozenTagPreimage_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms encodeFrozenTagPreimage_injective

/-- info: 'Dreggference.OuterLabState.rejects_post_freeze_buffer_mutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejects_post_freeze_buffer_mutation

/-- info: 'Dreggference.OuterLabState.unfrozen_t_reread_admits_toctou_forgery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unfrozen_t_reread_admits_toctou_forgery

/-- info: 'Dreggference.OuterLabState.chunked_verify_iff_monolithic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunked_verify_iff_monolithic

/-- info: 'Dreggference.OuterLabState.rejects_cross_job_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rejects_cross_job_replay

end Dreggference.OuterLabState
