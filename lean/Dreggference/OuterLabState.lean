-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Stateful Chunked `Ring71 + OuterLab` Verifier (`VerifyStateHeader`, Freeze Trailer & Anti-TOCTOU)

Mechanizes the exact shipped `#![no_std]` Solana SBF chunked proof buffer and multi-transaction
`Ring71 + OuterLab` verification state machine in `crates/dreggference-wire/src/{protocol,outer_lab}.rs`
and `crates/dreggference-program/src/processor.rs`:

1. **Exact Shipped PDA Header Layouts (`proofBufferHeader_encoded_length`,
   `verifyStateHeader_encoded_length`, `verifyStateHeader_trailing_digest`, `resumed_state_slice_length`)**:
   Models `ProofBufferHeader` (`HEADER_LEN = 59`) and `VerifyStateHeader` (`HEADER_LEN = 86`,
   trailing 32-byte `buffer_digest` at bytes `54..86`) byte-for-byte with `protocol.rs:962-1070`.
2. **Exact Domain-Separated Preimage Injectivity (`encodeProofBufPreimage_injective`,
   `encodeFrozenTagPreimage_injective`)**:
   Proves strict injectivity of BOTH shipped domain-separated hash preimages:
   - `compute_proof_buffer_digest`: `"dreggference/proof-buf/v1" || u64_le(job_id) || [kind] || u64_le(len) || payload`
   - `frozen_payload_tag`: `"dreggference/frozen-proof/v1" || settled_root[32] || buffer_digest[32] || payload`.
3. **Chunked-to-Monolithic Equivalence (`chunked_verify_iff_monolithic`)**:
   Models the exact shipped instruction sequence (`INIT_PROOF_BUFFER` -> `APPEND_PROOF_CHUNK`*
   `≤ 960 B` up to `128 KiB` -> `VERIFY_RING71_STEP`* with atomic first-step freeze, `frozen = 1`,
   and 32-byte `frozen_payload_tag` trailer binding `(settled_root, buffer_digest, payload)`),
   proving a multi-tx execution reaches `Verified` **if and only if** the reassembled monolithic
   buffer passes `monolithicVerify` across all verification units.
4. **Anti-TOCTOU Freeze-Digest Binding (`verifyStep_anti_toctou_extract`,
   `rejects_post_freeze_buffer_mutation`, `unfrozen_t_reread_admits_toctou_forgery`)**:
   Constructive `Type`-valued extractor proving that ANY post-freeze byte mutation (or
   `settled_root` swap!) either transitions immediately to `.rejected` or yields a concrete
   `ConcreteHashCollision`; paired with the concrete Ajtai `t_off` re-read forgery falsifier.
5. **Cross-Job / Domain-Separation Replay Rejection (`rejects_cross_job_replay`)**:
   Proves no proof verified under `(jobId₁, settledRoot₁, ctx₁)` can ever reach `.verified`
   under any distinct `(jobId₂, settledRoot₂, ctx₂)`.
-/

namespace Dreggference.OuterLabState

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Deployed Wire Constants, `VerifyStateHeader` (`86 B`) & `ProofBufferHeader` (`59 B`) -/

/-- The 61-bit Riesel prime `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1` (`dreggference-wire/src/fp.rs:9`). -/
def p61 : Nat := 2287828610704211969

theorem p61_riesel_form : p61 = 2 ^ 61 - 2 ^ 54 + 1 ∧ p61 = 127 * 2 ^ 54 + 1 := by decide

/-- Cyclotomic degree `deg(Phi_71) = 70` and canonical wire sizes (`ring71.rs`, `protocol.rs`). -/
def deg71 : Nat := 70
def ring71WireBytes : Nat := 534
def jlRows : Nat := 256
def jlCopies : Nat := 3
def maxProofChunk : Nat := 960
def maxProofBuffer : Nat := 131072
def proofBufHeaderLen : Nat := 59
def verifyStateHeaderLen : Nat := 86
def frozenTrailerLen : Nat := 32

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
  have hUp : a.uploader = b.uploader := by
    cases u1 : a.uploader with | mk arr1 hu1 =>
    cases u2 : b.uploader with | mk arr2 hu2 =>
      rw [u1, u2] at h2; have hArr : arr1 = arr2 := Array.ext' h2.1; subst hArr; rfl
  injection h2.2 with hVer h4
  have h5 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h4
  have hLen : a.stateLen = b.stateLen := leBytes_u32_injective h5.1
  injection h5.2 with hBump hDigList
  have hDig : a.bufferDigest = b.bufferDigest := by
    cases d1 : a.bufferDigest with | mk arr1 hd1 =>
    cases d2 : b.bufferDigest with | mk arr2 hd2 =>
      rw [d1, d2] at hDigList; have hArr : arr1 = arr2 := Array.ext' hDigList; subst hArr; rfl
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

/-- Exact 10 phases of `OuterLabVerifyState` (`dreggference-wire/src/outer_lab.rs:822-833`). -/
inductive VerifyPhaseTag where
  | initLane
  | initAndJl
  | jlBeta
  | jlCombine
  | roundFoldInit
  | roundFoldCols
  | finalInit
  | finalUnpack
  | finalCols
  | verified
  deriving DecidableEq, Repr

/-! ## 2. Exact Domain-Separated Preimage Injectivity (`compute_proof_buffer_digest` & `frozen_payload_tag`) -/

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

/-- Exact byte string `"dreggference/frozen-proof/v1"` (`processor.rs:1427`). -/
def frozenProofDomainBytes : List UInt8 :=
  ("dreggference/frozen-proof/v1").toUTF8.toList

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
    Distinct `(jobId, kind, payload)` tuples with `payload.length < 2^64` NEVER collide before
    entering `TurboSHAKE256(0x32)`. -/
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

/-- **Apex Theorem 1A-2 — Strict Injectivity of `frozen_payload_tag` Preimage**:
    Because `settledRoot` (32 B) and `bufferDigest` (32 B) are fixed-width prefixes, distinct
    `(settledRoot, bufferDigest, payload)` tuples NEVER collide before entering `SHA-256`. -/
theorem encodeFrozenTagPreimage_injective {a b : FrozenTagPreimage}
    (hEq : encodeFrozenTagPreimage a = encodeFrozenTagPreimage b) : a = b := by
  unfold encodeFrozenTagPreimage at hEq
  have h0 := (append_eq_of_len_eq (rfl : frozenProofDomainBytes.length = frozenProofDomainBytes.length) hEq).2
  have h1 := append_eq_of_len_eq (by simp) h0
  have h2 := append_eq_of_len_eq (by simp) h1.2
  have hRoot : a.settledRoot = b.settledRoot := by
    cases r1 : a.settledRoot with | mk arr1 hr1 =>
    cases r2 : b.settledRoot with | mk arr2 hr2 =>
      rw [r1, r2] at h1
      have hArr : arr1 = arr2 := Array.ext' h1.1
      subst hArr; rfl
  have hDig : a.bufferDigest = b.bufferDigest := by
    cases d1 : a.bufferDigest with | mk arr1 hd1 =>
    cases d2 : b.bufferDigest with | mk arr2 hd2 =>
      rw [d1, d2] at h2
      have hArr : arr1 = arr2 := Array.ext' h2.1
      subst hArr; rfl
  have hPay : a.payload = b.payload := h2.2
  cases a; cases b
  simp only at hRoot hDig hPay
  subst hRoot; subst hDig; subst hPay
  rfl

/-! ## 3. Multi-Tx Chunked `ProofBuffer` + `VerifyState` State Machine (`processor.rs:1294-1609`) -/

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

/-- Exact on-chain PDA state machine matching `processor.rs:1294-1609`:
    - `uninit`: before `INIT_PROOF_BUFFER`
    - `uploading`: `ProofBuffer` exists with `frozen = 0`, accumulating contiguous chunks
    - `stepping`: first `VERIFY_RING71_STEP` atomically checked `stmtDigest`, froze `ProofBuffer`
      (`frozen = 1`), appended 32-byte `frozenTag`, and created `VerifyState` with `bufferDigest`
    - `verified`: all units completed (`verified = 1`, `job.vfhe_verified = 1`)
    - `rejected`: any guard failure (including `APPEND_PROOF_CHUNK` on a frozen buffer!). -/
inductive VerifierMachineState where
  | uninit
  | uploading (jobId : UInt64) (kind : ProofKind) (uploader : Digest32) (totalLen : Nat) (buf : List UInt8)
  | stepping (jobId : UInt64) (kind : ProofKind) (uploader : Digest32) (totalLen : Nat)
      (ctx : JobVerifyContext) (frozenBuf : List UInt8)
      (bufferDigest frozenTag : Digest32) (completedUnits : Nat)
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
  -- First `VERIFY_RING71_STEP`: checks completeness, `stmtDigest == settledRoot`, atomically
  -- freezes `ProofBuffer` with `bufferDigest` + 32-byte `frozenTag`, and runs first step!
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
          .stepping jobId kind uploader totalLen ctx liveBuf dig tag stepCount
      else
        .rejected
    else
      .rejected
  -- Resumed `VERIFY_RING71_STEP`: requires `frozenTag = hashFrozenTag Htag ⟨ctx'.settledRoot, dig, liveBuf⟩`!
  | .stepping jobId kind uploader totalLen _ctx frozenBuf dig tag pos,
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
            .stepping jobId kind uploader totalLen ctx' frozenBuf dig tag (pos + run)
        else
          .rejected
      else
        .rejected
    else
      .rejected
  -- Note: `appendChunk` on `.stepping` (frozen = 1) or `.verified` immediately hits `_ => .rejected`!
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
    stepMachine Hbuf Htag spec (.stepping jobId kind uploader totalLen ctx buf dig tag pos)
      (.appendChunk jId up offset chunk) = .rejected := rfl

/-! ## 4. Anti-TOCTOU Freeze-Digest Binding & Explicit Ajtai `t_off` Re-Read Falsifier -/

/-- Outcome of feeding `(ctx', liveBuf)` into a resumed `VERIFY_RING71_STEP` after freeze. -/
inductive PostFreezeStepOutcome (Htag : List UInt8 → Digest32)
    (frozenRoot liveRoot : Digest32) (frozenBuf liveBuf : List UInt8)
    (nextState : VerifierMachineState) : Type where
  | intact (hRoot : liveRoot = frozenRoot) (hBuf : liveBuf = frozenBuf)
  | rejectedStep (hRej : nextState = .rejected)
  | hashCollision (col : ConcreteHashCollision Htag)

/-- **Apex Theorem 1B-1 — Constructive Anti-TOCTOU Collision Extractor
    (`verifyStep_anti_toctou_extract`)**:
    Once the first `VERIFY_RING71_STEP` seals `tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩`,
    ANY resumed `VERIFY_RING71_STEP` passing `(ctx', liveBuf)` either:
    1. Leaves BOTH `settledRoot` AND `liveBuf` bit-for-bit identical to the frozen snapshot, OR
    2. Transitions deterministically to `.rejected`, OR
    3. Produces an explicit `ConcreteHashCollision Htag` witness in `Type`! -/
def verifyStep_anti_toctou_extract (Hbuf Htag : List UInt8 → Digest32)
    (spec : OuterLabVerifierSpec)
    {jobId : UInt64} {kind : ProofKind} {uploader : Digest32} {totalLen pos : Nat}
    {ctx ctx' : JobVerifyContext} {frozenBuf liveBuf : List UInt8} {dig tag : Digest32}
    (hTag : tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩)
    (up : Digest32) (workBudget : Nat) :
    PostFreezeStepOutcome Htag ctx.settledRoot ctx'.settledRoot frozenBuf liveBuf
      (stepMachine Hbuf Htag spec
        (.stepping jobId kind uploader totalLen ctx frozenBuf dig tag pos)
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
        rw [ite_false_branch hGuard])

/-- **Apex Theorem 1B-2 — Anti-TOCTOU Mutation Rejection (`rejects_post_freeze_buffer_mutation`)**:
    Under collision-free `Htag`, ANY post-freeze buffer mutation (`liveBuf ≠ frozenBuf`) OR
    `settledRoot` swap (`ctx'.settledRoot ≠ ctx.settledRoot`) deterministically rejects! -/
theorem rejects_post_freeze_buffer_mutation (Hbuf Htag : List UInt8 → Digest32)
    (hTagCF : CollisionFree Htag) (spec : OuterLabVerifierSpec)
    {jobId : UInt64} {kind : ProofKind} {uploader : Digest32} {totalLen pos : Nat}
    {ctx ctx' : JobVerifyContext} {frozenBuf liveBuf : List UInt8} {dig tag : Digest32}
    (hTag : tag = hashFrozenTag Htag ⟨ctx.settledRoot, dig, frozenBuf⟩)
    (hMut : ctx'.settledRoot ≠ ctx.settledRoot ∨ liveBuf ≠ frozenBuf)
    (up : Digest32) (workBudget : Nat) :
    stepMachine Hbuf Htag spec
      (.stepping jobId kind uploader totalLen ctx frozenBuf dig tag pos)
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

/-- **Apex Falsifier 1B-3 (`unfrozen_t_reread_admits_toctou_forgery`)**:
    1. ZERO static monolithic buffers satisfy the folding relation (`∀ b, monolithicToyVerify b = false`);
    2. Omitting freeze / `buffer_digest` re-verification lets a 2-tx attacker mutate `t0: 0 -> 2`
       between Step 1 and Step 2 and pass verification! -/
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

/-! ## 5. Chunked-to-Monolithic Biconditional Equivalence (`chunked_verify_iff_monolithic`) -/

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
    rw [ite_true_branch hCond]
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
        (.stepping jobId .ring71OuterLab uploader totalLen ctx buf dig tag pos)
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
          (.stepping jobId .ring71OuterLab uploader totalLen ctx buf dig tag pos)
          (.verifyStep ctx uploader buf 1) =
        .stepping jobId .ring71OuterLab uploader totalLen ctx buf dig tag (pos + 1) := by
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
  | .stepping jobId kind _ totalLen ctx frozenBuf dig tag pos =>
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
      · rw [ite_true_branch hC]; exact ⟨hC.1, hC.2, Nat.zero_le _⟩
      · rw [ite_false_branch hC]; trivial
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
      · rw [ite_true_branch hC]
        exact ⟨hPos, hMax, by rw [List.length_append]; exact hC.2.2.2.2.2⟩
      · rw [ite_false_branch hC]; trivial
    | verifyStep ctx up liveBuf workBudget =>
      dsimp only [stepMachine]
      by_cases hG : up = uploader ∧ kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧
          buf.length = totalLen ∧ liveBuf = buf ∧ spec.stmtDigest liveBuf = some ctx.settledRoot
      · rw [ite_true_branch hG]
        by_cases hChk : checkRange (spec.checkUnit liveBuf) 0
            (min (spec.totalUnits liveBuf) (max 1 workBudget)) = true
        · rw [ite_true_branch hChk]
          by_cases hDone : min (spec.totalUnits liveBuf) (max 1 workBudget) = spec.totalUnits liveBuf
          · rw [ite_true_branch hDone]
            refine ⟨hG.2.1, hG.2.2.1, liveBuf, rfl, rfl, ?_⟩
            unfold monolithicVerify
            have hLenPos : 0 < liveBuf.length := by rw [hG.2.2.2.2.1, hG.2.2.2.1]; exact hPos
            have hLenMax : liveBuf.length ≤ maxProofBuffer := by rw [hG.2.2.2.2.1, hG.2.2.2.1]; exact hMax
            have hAll : checkRange (spec.checkUnit liveBuf) 0 (spec.totalUnits liveBuf) = true := by
              rwa [hDone] at hChk
            simp [hLenPos, hLenMax, hG.2.2.2.2.2, hAll]
          · rw [ite_false_branch hDone]
            have hLt : min (spec.totalUnits liveBuf) (max 1 workBudget) < spec.totalUnits liveBuf := by
              have := Nat.min_le_left (spec.totalUnits liveBuf) (max 1 workBudget); omega
            exact ⟨hPos, hMax, by rw [hG.2.2.2.2.1, hG.2.2.2.1], hG.2.1, hG.2.2.1, rfl, rfl,
              hG.2.2.2.2.2, hLt, hChk⟩
        · rw [ite_false_branch hChk]; trivial
      · rw [ite_false_branch hG]; trivial
    | _ => simp [stepMachine, MachineInvariant]
  | stepping jobId kind uploader totalLen ctx frozenBuf dig tag pos =>
    rcases hInv with ⟨hPos, hMax, hLenEq, hKind, hCtxJ, hDig, hTag, hStmt, hPosLt, hChkPre⟩
    cases ix with
    | verifyStep ctx' up liveBuf workBudget =>
      by_cases hSame : ctx'.settledRoot = ctx.settledRoot ∧ liveBuf = frozenBuf
      · rcases hSame with ⟨hRootEq, hBufEq⟩
        subst hBufEq
        dsimp only [stepMachine]
        by_cases hG : up = uploader ∧ kind = .ring71OuterLab ∧ ctx'.jobId = jobId ∧
            hashFrozenTag Htag ⟨ctx'.settledRoot, dig, liveBuf⟩ = tag
        · rw [ite_true_branch hG, ite_true_branch hPosLt]
          by_cases hRun : checkRange (spec.checkUnit liveBuf) pos
              (min (spec.totalUnits liveBuf - pos) (max 1 workBudget)) = true
          · rw [ite_true_branch hRun]
            have hComb : checkRange (spec.checkUnit liveBuf) 0
                (pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget)) = true := by
              rw [checkRange_add, Nat.zero_add, hChkPre, hRun]; rfl
            by_cases hDone : pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget) =
                spec.totalUnits liveBuf
            · rw [ite_true_branch hDone]
              refine ⟨hKind, hG.2.2.1, liveBuf, hDig, ?_, ?_⟩
              · rw [hRootEq]; exact hTag
              · unfold monolithicVerify
                have hLenPos : 0 < liveBuf.length := by omega
                have hLenMax : liveBuf.length ≤ maxProofBuffer := by omega
                have hAll : checkRange (spec.checkUnit liveBuf) 0 (spec.totalUnits liveBuf) = true := by
                  rwa [hDone] at hComb
                simp [hLenPos, hLenMax, hRootEq, hStmt, hAll]
            · rw [ite_false_branch hDone]
              have hNextLt : pos + min (spec.totalUnits liveBuf - pos) (max 1 workBudget) <
                  spec.totalUnits liveBuf := by
                have := Nat.min_le_left (spec.totalUnits liveBuf - pos) (max 1 workBudget); omega
              exact ⟨hPos, hMax, hLenEq, hKind, hG.2.2.1, hDig, by rw [hRootEq]; exact hTag,
                by rw [hRootEq]; exact hStmt, hNextLt, hComb⟩
          · rw [ite_false_branch hRun]; trivial
        · rw [ite_false_branch hG]; trivial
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

/-- **Apex Theorem 1C — Chunked-to-Monolithic Equivalence (`chunked_verify_iff_monolithic`)**:
    Under collision-free `Hbuf` and `Htag`, a multi-tx execution over arbitrary valid chunk
    boundaries (`≤ 960 B`) and step budgets (`≥ 1`) reaches `.verified` with the sealed
    `(bufferDigest, frozenTag)` for `(ctx, buf)` **if and only if** `monolithicVerify spec ctx buf = true`! -/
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
            .stepping ctx.jobId .ring71OuterLab uploader buf.length ctx buf dig tag 1 := by
          dsimp only [stepMachine]
          have hMax : max 1 1 = 1 := rfl
          rw [hMax]
          simp [hStmt, hTotEq, hMin1, hAll'.1, dig, tag]
        rw [hFirst]
        exact run_unit_steps_to_verified Hbuf Htag spec ctx.jobId uploader buf.length ctx buf
          dig tag rfl rfl (rem' + 1) 1 (by omega) (by omega) hAll'.2

/-! ## 6. Cross-Job & Domain-Separated Replay Rejection (`rejects_cross_job_replay`) -/

/-- **Apex Theorem 1D — Cross-Job & Cross-Root Replay Rejection (`rejects_cross_job_replay`)**:
    Under collision-free `Hbuf` and `Htag`:
    1. A single `VerifyStateHeader` (`bufferDigest`) + `frozenTag` sealed for `(jobId₁, settledRoot₁, buf)`
       NEVER validates under ANY distinct `jobId₂ ≠ jobId₁` (domain-separated `bufferDigest`!) OR
       ANY distinct `settledRoot₂ ≠ settledRoot₁` (`stmtDigest` + `frozenTag`!);
    2. Even with fresh `VerifyState` initialization, no buffer verified for `settledRoot₁` can ever
       reach `.verified` for ANY distinct `settledRoot₂ ≠ settledRoot₁`! -/
theorem rejects_cross_job_replay (Hbuf Htag : List UInt8 → Digest32)
    (hBufCF : CollisionFree Hbuf) (hTagCF : CollisionFree Htag)
    (spec : OuterLabVerifierSpec)
    (ctx₁ ctx₂ : JobVerifyContext) (uploader₁ uploader₂ : Digest32) (buf : List UInt8) :
    let dig₁ := hashProofBuf Hbuf ⟨ctx₁.jobId, .ring71OuterLab, buf⟩
    let tag₁ := hashFrozenTag Htag ⟨ctx₁.settledRoot, dig₁, buf⟩
    let dig₂ := hashProofBuf Hbuf ⟨ctx₂.jobId, .ring71OuterLab, buf⟩
    let tag₂ := hashFrozenTag Htag ⟨ctx₂.settledRoot, dig₂, buf⟩
    -- (1) Distinct jobIds produce strictly distinct `bufferDigest`s (cross-job PDA digest separation):
    (ctx₁.jobId ≠ ctx₂.jobId → dig₁ ≠ dig₂) ∧
    -- (2) Distinct `(jobId, settledRoot)` contexts produce strictly distinct `frozenTag` trailers:
    (ctx₁ ≠ ctx₂ → tag₁ ≠ tag₂) ∧
    -- (3) No proof verified for `settledRoot₁` can verify for ANY distinct `settledRoot₂`:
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

/-! ## 7. Compile-Time Pinned Axiom Audit (`#guard_msgs`) -/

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
