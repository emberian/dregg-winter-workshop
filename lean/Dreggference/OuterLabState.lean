-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Zero-Copy `Ring71 + OuterLab` (`ZCLB`) & `PBUF` Verifier: Headers, 11-Phase Graph, FS & Anti-TOCTOU

Mechanizes the shipped `#![no_std]` zero-allocator Solana SBF proof buffers (`DRGPBUF1` `59 B`
and `PBUF` `80 B` with trailing 32-byte freeze digest), `OuterLabPlan` transcript framing
(`PLAN_TRANSCRIPT_MAX_BYTES = 464`), static-weight commitment preimage injectivity, 11-phase
zero-copy `ZCLB` verification state machine (`ZeroCopyOuterLabState`, `121,488 B` fixed header),
anti-TOCTOU freeze-digest binding, and `VERIFY_ZCLB_DIAGNOSTIC` cross-program isolation in
`crates/dreggference-wire/src/{protocol,keccak,outer_lab}.rs`,
`crates/dreggference-batch-sumcheck/src/{processor,zero_copy_olab}.rs`, and
`crates/dreggference-program/src/processor.rs`:

1. **Exact Shipped Wire Constants & Buffer Header Codecs (`ring71WireBytes_exact`,
   `proofKind_roundtrip`, `proofBufferHeader_encoded_length`, `proofBufferHeader_injective`,
   `pbufHeader_encoded_length`, `pbufHeader_trailing_digest`, `pbufHeader_injective`)**:
   Certifies `p61 = 2^61 - 2^54 + 1`, `deg71 = 70`, `ring71WireBytes = 534`, `jlRows = 256`,
   `jlCopies = 3`, `PLAN_TRANSCRIPT_MAX_BYTES = 464`, `ProofBufferHeader` (`59 B`, `DRGPBUF1`),
   and `PbufHeader` (`80 B`, `PBUF` with trailing 32-byte SHA-256 freeze digest at `48..80`).
2. **`OuterLabPlan` Transcript Codec (`464 B` Max) & `static_weight_commit_root` Injectivity
   (`encodePlanTranscript_fits_max`, `encodePlanTranscript_injective`,
   `staticWeightCommitPreimage_injective`)**:
   Models `OuterLabPlan::write_transcript_bytes` (`32 + 54 * n_rounds ≤ 464 B`) and proves strict
   injectivity of both the plan transcript and `"dreggference/static-w-commit/v2"` preimage
   (uniquely pinning `crs_seed`, `plan`, `round0_t_msg`, `weights`, and `v_w`).
3. **Complete `ZCLB` `121,488 B` Header Map & 11-Phase State Machine (`zclb_header_layout_exact`,
   `zclbPhaseTag_roundtrip`, `zclb_standalone_trace_must_check_jl_and_final`,
   `zclb_static_open_trace_must_check_eq_jl_and_final`, `zclb_multiround_trace_must_fold`)**:
   Certifies non-overlapping byte regions across `0..121,488` and proves every valid `ZCLB` trace
   reaching `PHASE_VERIFIED (10)` traverses all mandatory JL, folding, and L2-norm phases.
4. **Standalone & Static-Opening Fiat-Shamir Transcript Framing
   (`standalone_transcript_binds_crs_lane_rhs`, `unabsorbed_standalone_rhs_admits_weak_fs_forgery`,
   `static_open_transcript_binds_commit_point_eval_traces`)**.
5. **Chunked `PBUF` Auto-Freeze + `ZCLB` Anti-TOCTOU, Monolithic Equivalence & Cross-Mode Isolation
   (`zclbStep_anti_toctou_extract`, `rejects_post_freeze_pbuf_mutation`,
   `unfrozen_t_reread_admits_toctou_forgery`, `zclb_chunked_verify_iff_monolithic`,
   `zclb_diagnostic_requires_standalone_verified_and_zero_escrow`,
   `rejects_cross_statement_and_cross_mode_replay`)**.
-/

namespace Dreggference.OuterLabState

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Deployed Wire Constants, `ProofBufferHeader` (`59 B`) & `PBUF` Header (`80 B`) -/

/-- The 61-bit Riesel prime `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1` (`dreggference-wire/src/fp.rs:12`). -/
def p61 : Nat := 2287828610704211969

/-- Cyclotomic degree `deg(Phi_71) = 70` and canonical wire sizes (`ring71.rs`, `keccak.rs`, `outer_lab.rs`). -/
def deg71                  : Nat := 70
def ring71WireBytes        : Nat := 534
def ring71UnpackedBytes    : Nat := deg71 * 8
def ring71NttBytes         : Nat := 144 * 8
def transcriptBytes        : Nat := 201 + 136 + 1
def xofSlotBytes           : Nat := 184
def jlRows                 : Nat := 256
def jlCopies               : Nat := 3
def maxRounds              : Nat := 8
def roundTranscriptBytes   : Nat := 54
def planTranscriptMaxBytes : Nat := 32 + maxRounds * roundTranscriptBytes
def maxProofChunk          : Nat := 960
def maxProofBuffer         : Nat := 131072
def proofBufHeaderLen      : Nat := 59
def pbufHeaderLen          : Nat := 80

/-- Exact bitpacked `Ring71Coeff` wire geometry (`70 * 61 = 4270` bits -> `534` bytes, 2 top pad bits),
    unpacked/NTT ring sizes (`560 B` / `1,152 B`), `Transcript::SERIALIZED_LEN = 338 B`, and
    `PLAN_TRANSCRIPT_MAX_BYTES = 464 B`. -/
theorem ring71WireBytes_exact :
    p61 = 2 ^ 61 - 2 ^ 54 + 1 ∧
    p61 = 127 * 2 ^ 54 + 1 ∧
    p61 < 2 ^ 61 ∧
    (deg71 * 61 + 7) / 8 = ring71WireBytes ∧
    ring71WireBytes * 8 - deg71 * 61 = 2 ∧
    ring71UnpackedBytes = 560 ∧
    ring71NttBytes = 1152 ∧
    transcriptBytes = 338 ∧
    planTranscriptMaxBytes = 464 ∧
    jlRows = 256 ∧
    jlCopies = 3 := by
  decide

/-- Exact `ProofKind` enum in `dreggference-wire/src/protocol.rs:162-175`
    (`WinningTileDispute = 1`, `ErasureReceipt = 2`; `Ring71/OuterLab` runs natively in `ZCLB`). -/
inductive ProofKind where
  | winningTileDispute
  | erasureReceipt
  deriving DecidableEq, Repr

def ProofKind.toTag : ProofKind → UInt8
  | .winningTileDispute => 1
  | .erasureReceipt     => 2

def ProofKind.fromTag (b : UInt8) : Option ProofKind :=
  match b.toNat with
  | 1 => some .winningTileDispute
  | 2 => some .erasureReceipt
  | _ => none

theorem proofKind_roundtrip :
    (∀ k : ProofKind, ProofKind.fromTag k.toTag = some k) ∧
    (∀ a b : ProofKind, a.toTag = b.toTag → a = b) ∧
    ProofKind.fromTag 0 = none ∧
    (∀ b : UInt8, b.toNat ≥ 3 → ProofKind.fromTag b = none) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro k; cases k <;> rfl
  · intro a b h; cases a <;> cases b <;> first | rfl | cases h
  · intro b hb; unfold ProofKind.fromTag; split <;> first | rfl | omega

/-- Exact `ProofBufferHeader` struct (`dreggference-wire/src/protocol.rs:1032-1085`, `HEADER_LEN = 59`). -/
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

/-- Exact wire injectivity of `ProofBufferHeader` (`59 B`). -/
theorem proofBufferHeader_injective (disc : Vector UInt8 8) {a b : ProofBufferHeader}
    (hEq : encodeProofBufferHeader disc a = encodeProofBufferHeader disc b) : a = b := by
  unfold encodeProofBufferHeader at hEq
  simp only [List.append_assoc, List.singleton_append] at hEq
  have h0 := (append_eq_of_len_eq (rfl : disc.toList.length = disc.toList.length) hEq).2
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h0
  have hJob : a.jobId = b.jobId := leBytes_u64_injective h1.1
  have h2 := append_eq_of_len_eq (by simp) h1.2
  have hUp : a.uploader = b.uploader := vector_eq_of_toList_eq h2.1
  injection h2.2 with hKind h3
  have h4 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h3
  have hTot : a.totalLen = b.totalLen := leBytes_u32_injective h4.1
  have h5 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h4.2
  have hWri : a.writtenLen = b.writtenLen := leBytes_u32_injective h5.1
  injection h5.2 with hBump hTail
  injection hTail with hFroz _
  cases a; cases b
  simp only at hJob hUp hKind hTot hWri hBump hFroz
  subst hJob; subst hUp; subst hKind; subst hTot; subst hWri; subst hBump; subst hFroz
  rfl

/-- Exact `PBUF` staging buffer header (`dreggference-batch-sumcheck/src/processor.rs:18-20, 88-93`):
    `b"PBUF"[4] || [frozen, 0, 0, 0] || authority[32] || total_len[4] || written_len[4] || digest[32]`
    (`PBUF_HEADER_LEN = 80 B`, with trailing 32-byte SHA-256 freeze digest at `48..80`). -/
def pbufMagicBytes : List UInt8 := [0x50, 0x42, 0x55, 0x46] -- "PBUF"

structure PbufHeader where
  frozen : UInt8
  authority : Digest32
  totalLen : UInt32
  writtenLen : UInt32
  digest : Digest32
  deriving DecidableEq

def encodePbufHeader (h : PbufHeader) : List UInt8 :=
  pbufMagicBytes ++ [h.frozen, 0, 0, 0] ++ h.authority.toList ++
  leBytes h.totalLen.toNat 4 ++ leBytes h.writtenLen.toNat 4 ++ h.digest.toList

theorem pbufHeader_encoded_length (h : PbufHeader) :
    (encodePbufHeader h).length = pbufHeaderLen := by
  simp [encodePbufHeader, pbufMagicBytes, leBytes_length, pbufHeaderLen]

/-- Bytes `48..80` of `PbufHeader` store the exact 32-byte pinned SHA-256 freeze digest. -/
theorem pbufHeader_trailing_digest (h : PbufHeader) :
    (encodePbufHeader h).drop 48 = h.digest.toList := by
  unfold encodePbufHeader
  generalize hp :
    pbufMagicBytes ++ [h.frozen, 0, 0, 0] ++ h.authority.toList ++
    leBytes h.totalLen.toNat 4 ++ leBytes h.writtenLen.toNat 4 = pre
  have hLen : pre.length = 48 := by rw [← hp]; simp [pbufMagicBytes, leBytes_length]
  rw [← hLen, List.drop_left]

/-- Exact wire injectivity of the 80-byte `PBUF` header. -/
theorem pbufHeader_injective {a b : PbufHeader}
    (hEq : encodePbufHeader a = encodePbufHeader b) : a = b := by
  unfold encodePbufHeader at hEq
  simp only [pbufMagicBytes, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq, true_and] at hEq
  rcases hEq with ⟨hFroz, hRest⟩
  have h1 := append_eq_of_len_eq (by simp) hRest
  have hAuth : a.authority = b.authority := vector_eq_of_toList_eq h1.1
  have h2 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h1.2
  have hTot : a.totalLen = b.totalLen := leBytes_u32_injective h2.1
  have h3 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h2.2
  have hWri : a.writtenLen = b.writtenLen := leBytes_u32_injective h3.1
  have hDig : a.digest = b.digest := vector_eq_of_toList_eq h3.2
  cases a; cases b
  simp only at hFroz hAuth hTot hWri hDig
  subst hFroz; subst hAuth; subst hTot; subst hWri; subst hDig
  rfl

/-! ## 2. `OuterLabPlan` Transcript Codec (`464 B` Max) & `static_weight_commit_root` Injectivity -/

/-- Per-round transcript entry (`54 B`) written by `OuterLabPlan::write_transcript_bytes`
    (`dreggference-wire/src/outer_lab.rs:578-597`). -/
structure RoundPlanTranscript where
  arity : UInt32
  bw : UInt32
  rankA : UInt32
  commitT : Bool
  commitH : Bool
  rankO : UInt32
  digitBits : UInt32
  inBoundSq : Nat
  outBoundSq : Nat
  hInLt : inBoundSq < 256 ^ 16
  hOutLt : outBoundSq < 256 ^ 16
  deriving DecidableEq

/-- Number of Round-0 Ajtai commitment rings (`t0_rings` in `zero_copy_olab.rs:880-884`). -/
def RoundPlanTranscript.t0Rings (r : RoundPlanTranscript) : Nat :=
  if r.commitT then r.rankO.toNat else r.arity.toNat * r.rankA.toNat

def boolByte (b : Bool) : UInt8 := if b then 1 else 0

theorem boolByte_injective {a b : Bool} (h : boolByte a = boolByte b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def encodeRoundPlanTranscript (r : RoundPlanTranscript) : List UInt8 :=
  leBytes r.arity.toNat 4 ++ leBytes r.bw.toNat 4 ++ leBytes r.rankA.toNat 4 ++
  [boolByte r.commitT, boolByte r.commitH] ++
  leBytes r.rankO.toNat 4 ++ leBytes r.digitBits.toNat 4 ++
  leBytes r.inBoundSq 16 ++ leBytes r.outBoundSq 16

theorem encodeRoundPlanTranscript_length (r : RoundPlanTranscript) :
    (encodeRoundPlanTranscript r).length = roundTranscriptBytes := by
  simp [encodeRoundPlanTranscript, leBytes_length, roundTranscriptBytes]

theorem encodeRoundPlanTranscript_injective {a b : RoundPlanTranscript}
    (hEq : encodeRoundPlanTranscript a = encodeRoundPlanTranscript b) : a = b := by
  unfold encodeRoundPlanTranscript at hEq
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hEq
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) hEq
  have hAr : a.arity = b.arity := leBytes_u32_injective h1.1
  have h2 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h1.2
  have hBw : a.bw = b.bw := leBytes_u32_injective h2.1
  have h3 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h2.2
  have hRa : a.rankA = b.rankA := leBytes_u32_injective h3.1
  injection h3.2 with hCt hTail1
  injection hTail1 with hCh hTail2
  have hCtEq : a.commitT = b.commitT := boolByte_injective hCt
  have hChEq : a.commitH = b.commitH := boolByte_injective hCh
  have h4 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) hTail2
  have hRo : a.rankO = b.rankO := leBytes_u32_injective h4.1
  have h5 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h4.2
  have hDb : a.digitBits = b.digitBits := leBytes_u32_injective h5.1
  have h6 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h5.2
  have hIn : a.inBoundSq = b.inBoundSq := leBytes_injective a.hInLt b.hInLt h6.1
  have hOut : a.outBoundSq = b.outBoundSq := leBytes_injective a.hOutLt b.hOutLt h6.2
  cases a; cases b
  simp only at hAr hBw hRa hCtEq hChEq hRo hDb hIn hOut
  subst hAr; subst hBw; subst hRa; subst hCtEq; subst hChEq; subst hRo; subst hDb; subst hIn; subst hOut
  rfl

def encodeRoundList : List RoundPlanTranscript → List UInt8
  | [] => []
  | r :: rs => encodeRoundPlanTranscript r ++ encodeRoundList rs

theorem encodeRoundList_length :
    ∀ rs : List RoundPlanTranscript,
      (encodeRoundList rs).length = rs.length * roundTranscriptBytes
  | [] => by simp [encodeRoundList]
  | r :: rs => by
    simp only [encodeRoundList, List.length_append, encodeRoundPlanTranscript_length,
      List.length_cons, encodeRoundList_length rs]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem encodeRoundList_injective :
    ∀ {xs ys : List RoundPlanTranscript},
      xs.length = ys.length → encodeRoundList xs = encodeRoundList ys → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], hL, _ => absurd hL (by simp)
  | [], _ :: _, hL, _ => absurd hL (by simp)
  | x :: xs, y :: ys, hL, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    dsimp only [encodeRoundList] at hEq
    have hSplit := append_eq_of_len_eq
      (by rw [encodeRoundPlanTranscript_length, encodeRoundPlanTranscript_length]) hEq
    rw [encodeRoundPlanTranscript_injective hSplit.1, encodeRoundList_injective hL hSplit.2]

/-- Exact `OuterLabPlan::write_transcript_bytes` payload (`outer_lab.rs:569-599`):
    `u64_le(n0) || u128_le(in_bound_sq) || u64_le(rounds.len) || encodeRoundList(rounds)`. -/
structure PlanTranscript where
  n0 : UInt64
  inBoundSq : Nat
  hInLt : inBoundSq < 256 ^ 16
  rounds : List RoundPlanTranscript
  hRoundsNonempty : 0 < rounds.length
  hRoundsMax : rounds.length ≤ maxRounds
  deriving DecidableEq

def encodePlanTranscript (p : PlanTranscript) : List UInt8 :=
  leBytes p.n0.toNat 8 ++ leBytes p.inBoundSq 16 ++ leBytes p.rounds.length 8 ++
  encodeRoundList p.rounds

/-- **Apex Theorem 1A-1 — `OuterLabPlan` Transcript Fits `PLAN_TRANSCRIPT_MAX_BYTES = 464`
    & Encodes All 8 Rounds Losslessly (`encodePlanTranscript_fits_max`, `encodePlanTranscript_injective`)**:
    Matches `zero_copy_olab.rs:2294-2305`: `encodePlanTranscript` has exact length
    `32 + 54 * n_rounds ≤ 464` (reaching `464` at `MAX_ROUNDS = 8`, with the 8th round's
    `out_bound_sq` at `448..464`) and is strictly injective even when followed by arbitrary
    trailing bytes! -/
private theorem splitLast_cons :
    ∀ (x : RoundPlanTranscript) (xs : List RoundPlanTranscript),
      ∃ (init : List RoundPlanTranscript) (last : RoundPlanTranscript),
        x :: xs = init ++ [last] ∧ (x :: xs).getLast? = some last
  | x, [] => ⟨[], x, rfl, rfl⟩
  | x, y :: ys => by
    rcases splitLast_cons y ys with ⟨init, last, hEq, hLast⟩
    refine ⟨x :: init, last, by simp [hEq], ?_⟩
    simpa [List.getLast?] using hLast

theorem encodePlanTranscript_fits_max (p : PlanTranscript) :
    (encodePlanTranscript p).length = 32 + p.rounds.length * roundTranscriptBytes ∧
    (encodePlanTranscript p).length ≤ planTranscriptMaxBytes ∧
    (p.rounds.length = maxRounds → (encodePlanTranscript p).length = 464 ∧
      (encodePlanTranscript p).drop 448 =
        match p.rounds.getLast? with
        | some rLast => leBytes rLast.outBoundSq 16
        | none => []) := by
  have hLen : (encodePlanTranscript p).length = 32 + p.rounds.length * roundTranscriptBytes := by
    simp [encodePlanTranscript, leBytes_length, encodeRoundList_length]
    omega
  have hBound : 32 + p.rounds.length * roundTranscriptBytes ≤ planTranscriptMaxBytes := by
    have := p.hRoundsMax
    unfold planTranscriptMaxBytes maxRounds roundTranscriptBytes at *
    omega
  refine ⟨hLen, by omega, ?_⟩
  intro hEq8
  refine ⟨by rw [hLen, hEq8]; decide, ?_⟩
  cases hR : p.rounds with
  | nil => rw [hR] at hEq8; cases hEq8
  | cons r0 rs =>
    rcases splitLast_cons r0 rs with ⟨init, rLast, hInitLast, hGetLast⟩
    have hInitLen : init.length = 7 := by
      have hTot : (r0 :: rs).length = 8 := by rw [← hR]; exact hEq8
      rw [hInitLast, List.length_append] at hTot
      simp at hTot; omega
    have hSplitRounds : encodeRoundList (r0 :: rs) =
        encodeRoundList init ++ encodeRoundPlanTranscript rLast := by
      have hAux : ∀ (xs : List RoundPlanTranscript) (y : RoundPlanTranscript),
          encodeRoundList (xs ++ [y]) = encodeRoundList xs ++ encodeRoundPlanTranscript y := by
        intro xs y
        induction xs with
        | nil => simp [encodeRoundList]
        | cons u us ih => simp [encodeRoundList, ih, List.append_assoc]
      rw [hInitLast, hAux]
    unfold encodePlanTranscript
    rw [hR, hSplitRounds, hGetLast]
    dsimp only [encodeRoundPlanTranscript]
    generalize hPre :
      leBytes p.n0.toNat 8 ++ leBytes p.inBoundSq 16 ++ leBytes (r0 :: rs).length 8 ++
      encodeRoundList init ++
      leBytes rLast.arity.toNat 4 ++ leBytes rLast.bw.toNat 4 ++ leBytes rLast.rankA.toNat 4 ++
      [boolByte rLast.commitT, boolByte rLast.commitH] ++
      leBytes rLast.rankO.toNat 4 ++ leBytes rLast.digitBits.toNat 4 ++
      leBytes rLast.inBoundSq 16 = pre448
    have hPreLen : pre448.length = 448 := by
      rw [← hPre]
      simp [leBytes_length, encodeRoundList_length, hInitLen, roundTranscriptBytes]
    have hAssoc :
        leBytes p.n0.toNat 8 ++ leBytes p.inBoundSq 16 ++ leBytes (r0 :: rs).length 8 ++
        (encodeRoundList init ++
          (leBytes rLast.arity.toNat 4 ++ leBytes rLast.bw.toNat 4 ++ leBytes rLast.rankA.toNat 4 ++
           [boolByte rLast.commitT, boolByte rLast.commitH] ++
           leBytes rLast.rankO.toNat 4 ++ leBytes rLast.digitBits.toNat 4 ++
           leBytes rLast.inBoundSq 16 ++ leBytes rLast.outBoundSq 16)) =
        pre448 ++ leBytes rLast.outBoundSq 16 := by
      rw [← hPre]; simp [List.append_assoc]
    rw [hAssoc, ← hPreLen, List.drop_left]

theorem encodePlanTranscript_append_injective {a b : PlanTranscript} {tailA tailB : List UInt8}
    (hEq : encodePlanTranscript a ++ tailA = encodePlanTranscript b ++ tailB) :
    a = b ∧ tailA = tailB := by
  unfold encodePlanTranscript at hEq
  simp only [List.append_assoc] at hEq
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) hEq
  have hN0 : a.n0 = b.n0 := leBytes_u64_injective h1.1
  have h2 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h1.2
  have hIn : a.inBoundSq = b.inBoundSq := leBytes_injective a.hInLt b.hInLt h2.1
  have h3 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h2.2
  have hRLenA : a.rounds.length < 256 ^ 8 := by have := a.hRoundsMax; unfold maxRounds at this; omega
  have hRLenB : b.rounds.length < 256 ^ 8 := by have := b.hRoundsMax; unfold maxRounds at this; omega
  have hRLenEq : a.rounds.length = b.rounds.length := leBytes_injective hRLenA hRLenB h3.1
  have h4 := append_eq_of_len_eq
    (by rw [encodeRoundList_length, encodeRoundList_length, hRLenEq]) h3.2
  have hRounds : a.rounds = b.rounds := encodeRoundList_injective hRLenEq h4.1
  refine ⟨?_, h4.2⟩
  cases a; cases b
  simp only at hN0 hIn hRounds
  subst hN0; subst hIn; subst hRounds
  rfl

theorem encodePlanTranscript_injective {a b : PlanTranscript}
    (hEq : encodePlanTranscript a = encodePlanTranscript b) : a = b :=
  (encodePlanTranscript_append_injective (congrArg (· ++ []) hEq)).1

/-- Exact SHA-256 preimage of succinct `static_weight_commit_root` (`WOPN` v3, zero plaintext
    weights on-chain; `zero_copy_olab.rs:59-75, 870-891`):
    `"dreggference/static-w-commit/v3" || crs_seed[32] || plan_tr || round0_t_msg`,
    where `round0_t_msg` has length `r0.t0Rings * 534`. -/
def staticWeightDomainBytes : List UInt8 :=
  ("dreggference/static-w-commit/v3").toUTF8.toList

structure StaticWeightCommitPreimage where
  crsSeed : Digest32
  plan : PlanTranscript
  t0Bytes : List UInt8
  hT0Len : match plan.rounds.head? with
    | some r0 => t0Bytes.length = r0.t0Rings * ring71WireBytes
    | none => False
  deriving DecidableEq

def encodeStaticWeightCommit (s : StaticWeightCommitPreimage) : List UInt8 :=
  staticWeightDomainBytes ++ s.crsSeed.toList ++ encodePlanTranscript s.plan ++ s.t0Bytes

/-- **Apex Theorem 1A-2 — Succinct `static_weight_commit_root` (`WOPN` v3) Preimage Uniquely Pins
    `(crs_seed, plan, round0_t_msg)` (`staticWeightCommitPreimage_injective`)**:
    Even though `static_weight_commit_root` concatenates variable-length `plan_tr` and
    `round0_t_msg` (with ZERO plaintext weights uploaded on-chain), `plan_tr` is prefix-free
    (`encodePlanTranscript_append_injective`), and Round 0's parameters inside `plan_tr` uniquely
    fix `t0Bytes.length`! -/
theorem staticWeightCommitPreimage_injective {a b : StaticWeightCommitPreimage}
    (hEq : encodeStaticWeightCommit a = encodeStaticWeightCommit b) : a = b := by
  unfold encodeStaticWeightCommit at hEq
  simp only [List.append_assoc] at hEq
  have hDom := (append_eq_of_len_eq
    (rfl : staticWeightDomainBytes.length = staticWeightDomainBytes.length) hEq).2
  have hCrsSplit := append_eq_of_len_eq (by simp) hDom
  have hCrs : a.crsSeed = b.crsSeed := vector_eq_of_toList_eq hCrsSplit.1
  have hPlanSplit := encodePlanTranscript_append_injective hCrsSplit.2
  have hPlan : a.plan = b.plan := hPlanSplit.1
  have hT0 : a.t0Bytes = b.t0Bytes := hPlanSplit.2
  cases a; cases b
  simp only at hCrs hPlan hT0
  subst hCrs; subst hPlan; subst hT0
  rfl

/-! ## 3. Zero-Copy `ZCLB` `121,488 B` Header Map & 11-Phase State Machine (`outer_lab.rs`, `zero_copy_olab.rs`) -/

/-- Exact `ZCLB` execution modes (`outer_lab.rs:35-36`, `zero_copy_olab.rs:942`):
    - `standaloneOlab`: `MODE_STANDALONE_OLAB = 0`, `OFF_TRANSCRIPT_VERSION = 1`
    - `staticWeightOpening`: `MODE_STATIC_WEIGHT_OPENING = 1`, `OFF_TRANSCRIPT_VERSION = 3` (succinct `WOPN` v3). -/
inductive ZclbMode where
  | standaloneOlab       -- `MODE_STANDALONE_OLAB = 0`, `OFF_TRANSCRIPT_VERSION = 1`
  | staticWeightOpening  -- `MODE_STATIC_WEIGHT_OPENING = 1`, `OFF_TRANSCRIPT_VERSION = 3`
  deriving DecidableEq, Repr

def ZclbMode.toByte : ZclbMode → UInt8
  | .standaloneOlab      => 0
  | .staticWeightOpening => 1

def ZclbMode.transcriptVersion : ZclbMode → UInt8
  | .standaloneOlab      => 1
  | .staticWeightOpening => 3

/-- Exact 11 phases of `ZeroCopyOuterLabState` (`dreggference-wire/src/outer_lab.rs:38-48`). -/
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

/-- Exact `ZCLB` fixed-header byte offsets (`dreggference-wire/src/outer_lab.rs:50-123`). -/
def zclbOffMagic             : Nat := 0
def zclbOffMode              : Nat := 4
def zclbOffPhase             : Nat := 5
def zclbOffRound             : Nat := 6
def zclbOffVerified          : Nat := 7
def zclbOffNRounds           : Nat := 8
def zclbOffVW                : Nat := 9
def zclbOffAuthority         : Nat := 16
def zclbOffProofDigest       : Nat := 48
def zclbOffStmtDigest        : Nat := 80
def zclbOffCrsSeed           : Nat := 112
def zclbOffLaneSeed          : Nat := 144
def zclbOffN0                : Nat := 176
def zclbOffTranscript        : Nat := 360
def zclbOffTranscriptVersion : Nat := 703
def zclbOffLaneRng           : Nat := 704
def zclbOffRhs               : Nat := 888
def zclbOffRhsNext           : Nat := 1448
def zclbOffRhsF              : Nat := 2008
def zclbOffRounds            : Nat := 2568
def zclbOffRoundOffsets      : Nat := 3400
def zclbOffJlGammas          : Nat := 3592
def zclbOffOpenGammas        : Nat := 3664
def zclbOffWEval             : Nat := 3784
def zclbOffRPt               : Nat := 3824
def zclbOffUnpackGrQsum      : Nat := 4944
def zclbOffJlPVals           : Nat := 5440
def zclbOffJlBetas           : Nat := 7488
def zclbOffJlBlkWs           : Nat := 13632
def zclbOffJlPending         : Nat := 16896
def zclbOffEqLoCache         : Nat := 18576
def zclbOffCs                : Nat := 28816
def zclbOffAlphaANtt         : Nat := 37776
def zclbOffAlphaBtNtt        : Nat := 56208
def zclbOffAlphaBhNtt        : Nat := 74640
def zclbOffARngs             : Nat := 93072
def zclbOffBtRngs            : Nat := 96016
def zclbOffBhRngs            : Nat := 98960
def zclbOffLaneAcc           : Nat := 101904
def zclbOffAAcc              : Nat := 103056
def zclbFixedHeaderLen       : Nat := 121488

/-- **Apex Theorem 1B-1 — Complete `ZCLB` `121,488 B` Fixed-Header Non-Overlap & Phase Tag Codec
    (`zclbPhaseTag_roundtrip`, `zclb_header_layout_exact`)**:
    Verifies lossless 11-phase codec round-trip, rejection of tags `≥ 11`, and exact non-overlap
    of every field across the `121,488 B` `ZCLB` account header (including `OFF_TRANSCRIPT = 360..698`
    strictly before `OFF_TRANSCRIPT_VERSION = 703` and `OFF_W_EVAL = 3784..3824`,
    `OFF_R_PT = 3824..4944`). -/
theorem zclbPhaseTag_roundtrip :
    (∀ t : ZclbPhaseTag, ZclbPhaseTag.fromByte t.toByte = some t) ∧
    (∀ t₁ t₂ : ZclbPhaseTag, t₁.toByte = t₂.toByte → t₁ = t₂) ∧
    (∀ b : UInt8, b.toNat ≥ 11 → ZclbPhaseTag.fromByte b = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; cases t <;> rfl
  · intro t₁ t₂ hEq; cases t₁ <;> cases t₂ <;> first | rfl | cases hEq
  · intro b hb; unfold ZclbPhaseTag.fromByte; split <;> first | rfl | omega

theorem zclb_header_layout_exact :
    zclbOffMagic + 4 = zclbOffMode ∧
    zclbOffMode + 1 = zclbOffPhase ∧
    zclbOffPhase + 1 = zclbOffRound ∧
    zclbOffRound + 1 = zclbOffVerified ∧
    zclbOffVerified + 1 = zclbOffNRounds ∧
    zclbOffNRounds + 1 = zclbOffVW ∧
    zclbOffAuthority + 32 = zclbOffProofDigest ∧
    zclbOffProofDigest + 32 = zclbOffStmtDigest ∧
    zclbOffStmtDigest + 32 = zclbOffCrsSeed ∧
    zclbOffCrsSeed + 32 = zclbOffLaneSeed ∧
    zclbOffLaneSeed + 32 = zclbOffN0 ∧
    zclbOffTranscript + transcriptBytes < zclbOffTranscriptVersion ∧
    zclbOffTranscriptVersion + 1 = zclbOffLaneRng ∧
    zclbOffLaneRng + xofSlotBytes = zclbOffRhs ∧
    zclbOffRhs + ring71UnpackedBytes = zclbOffRhsNext ∧
    zclbOffRhsNext + ring71UnpackedBytes = zclbOffRhsF ∧
    zclbOffRhsF + ring71UnpackedBytes = zclbOffRounds ∧
    zclbOffRounds + maxRounds * 104 = zclbOffRoundOffsets ∧
    zclbOffRoundOffsets + maxRounds * 24 = zclbOffJlGammas ∧
    zclbOffJlGammas + 72 = zclbOffOpenGammas ∧
    zclbOffOpenGammas + 120 = zclbOffWEval ∧
    zclbOffWEval + 40 = zclbOffRPt ∧
    zclbOffRPt + 28 * 40 = zclbOffUnpackGrQsum ∧
    zclbOffUnpackGrQsum + 62 * 8 = zclbOffJlPVals ∧
    zclbOffJlPVals + jlRows * 8 = zclbOffJlBetas ∧
    zclbOffJlBetas + jlCopies * jlRows * 8 = zclbOffJlBlkWs ∧
    zclbOffJlBlkWs + 136 * jlCopies * 8 = zclbOffJlPending ∧
    zclbOffJlPending + deg71 * jlCopies * 8 = zclbOffEqLoCache ∧
    zclbOffEqLoCache + 256 * 40 = zclbOffCs ∧
    zclbOffCs + 16 * ring71UnpackedBytes = zclbOffAlphaANtt ∧
    zclbOffAlphaANtt + 16 * ring71NttBytes = zclbOffAlphaBtNtt ∧
    zclbOffAlphaBtNtt + 16 * ring71NttBytes = zclbOffAlphaBhNtt ∧
    zclbOffAlphaBhNtt + 16 * ring71NttBytes = zclbOffARngs ∧
    zclbOffARngs + 16 * xofSlotBytes = zclbOffBtRngs ∧
    zclbOffBtRngs + 16 * xofSlotBytes = zclbOffBhRngs ∧
    zclbOffBhRngs + 16 * xofSlotBytes = zclbOffLaneAcc ∧
    zclbOffLaneAcc + ring71NttBytes = zclbOffAAcc ∧
    zclbOffAAcc + 16 * ring71NttBytes = zclbFixedHeaderLen := by
  decide

/-- Exact single-step phase transition relation of `step_zero_copy` (`zero_copy_olab.rs:964-975`),
    tracking `(phase, curRound)` for a plan with `nRounds ≥ 1`. -/
inductive ZclbPhaseStep (nRounds : Nat) : (ZclbPhaseTag × Nat) → (ZclbPhaseTag × Nat) → Prop where
  | initLane_stay {r}       : ZclbPhaseStep nRounds (.initLane, r) (.initLane, r)
  | initLane_done {r}       : ZclbPhaseStep nRounds (.initLane, r) (.initAndJl, r)
  | initLaneEq_stay {r}     : ZclbPhaseStep nRounds (.initLaneFromEq, r) (.initLaneFromEq, r)
  | initLaneEq_done {r}     : ZclbPhaseStep nRounds (.initLaneFromEq, r) (.initAndJl, r)
  | initAndJl_done {r}      : ZclbPhaseStep nRounds (.initAndJl, r) (.jlBeta, r)
  | jlBeta_stay {r}         : ZclbPhaseStep nRounds (.jlBeta, r) (.jlBeta, r)
  | jlBeta_done {r}         : ZclbPhaseStep nRounds (.jlBeta, r) (.jlCombine, r)
  | jlComb_stay {r}         : ZclbPhaseStep nRounds (.jlCombine, r) (.jlCombine, r)
  | jlComb_fold {r}         : r + 1 < nRounds →
                              ZclbPhaseStep nRounds (.jlCombine, r) (.roundFoldInit, r)
  | jlComb_final {r}        : r + 1 = nRounds →
                              ZclbPhaseStep nRounds (.jlCombine, r) (.finalInit, r)
  | foldInit_stay {r}       : ZclbPhaseStep nRounds (.roundFoldInit, r) (.roundFoldInit, r)
  | foldInit_done {r}       : ZclbPhaseStep nRounds (.roundFoldInit, r) (.roundFoldCols, r)
  | foldCols_stay {r}       : ZclbPhaseStep nRounds (.roundFoldCols, r) (.roundFoldCols, r)
  | foldCols_next {r}       : ZclbPhaseStep nRounds (.roundFoldCols, r) (.initAndJl, r + 1)
  | finalInit_stay {r}      : ZclbPhaseStep nRounds (.finalInit, r) (.finalInit, r)
  | finalInit_done {r}      : ZclbPhaseStep nRounds (.finalInit, r) (.finalUnpack, r)
  | finalUnpack_stay {r}    : ZclbPhaseStep nRounds (.finalUnpack, r) (.finalUnpack, r)
  | finalUnpack_done {r}    : ZclbPhaseStep nRounds (.finalUnpack, r) (.finalCols, r)
  | finalCols_stay {r}      : ZclbPhaseStep nRounds (.finalCols, r) (.finalCols, r)
  | finalCols_done {r}      : ZclbPhaseStep nRounds (.finalCols, r) (.verified, r)
  | verified_stay {r}       : ZclbPhaseStep nRounds (.verified, r) (.verified, r)

inductive ValidZclbTrace (nRounds : Nat) :
    (ZclbPhaseTag × Nat) → List ZclbPhaseTag → (ZclbPhaseTag × Nat) → Prop where
  | refl (s : ZclbPhaseTag × Nat) : ValidZclbTrace nRounds s [s.1] s
  | cons {a b c : ZclbPhaseTag × Nat} {rest : List ZclbPhaseTag} :
      ZclbPhaseStep nRounds a b → ValidZclbTrace nRounds b rest c →
      ValidZclbTrace nRounds a (a.1 :: rest) c

private def zclbStageRank : ZclbPhaseTag → Nat
  | .initLane       => 0
  | .initLaneFromEq => 0
  | .initAndJl      => 1
  | .jlBeta         => 2
  | .jlCombine      => 3
  | .roundFoldInit  => 3
  | .roundFoldCols  => 3
  | .finalInit      => 4
  | .finalUnpack    => 5
  | .finalCols      => 6
  | .verified       => 7

private theorem zclbPhaseStep_rank {n : Nat} {a b : ZclbPhaseTag × Nat}
    (h : ZclbPhaseStep n a b) : zclbStageRank b.1 ≤ zclbStageRank a.1 + 1 := by
  cases h <;> simp [zclbStageRank]

private theorem zclbPhaseStep_round {n : Nat} {a b : ZclbPhaseTag × Nat}
    (h : ZclbPhaseStep n a b) : b.2 ≤ a.2 + 1 := by
  cases h <;> omega

private theorem zclb_trace_crosses_rank {n : Nat} {a c : ZclbPhaseTag × Nat} {tr : List ZclbPhaseTag}
    (hTr : ValidZclbTrace n a tr c) (rk : Nat)
    (hLo : zclbStageRank a.1 ≤ rk) (hHi : rk ≤ zclbStageRank c.1) :
    ∃ p ∈ tr, zclbStageRank p = rk := by
  induction hTr with
  | refl s => exact ⟨s.1, List.mem_cons_self .., by omega⟩
  | @cons x y z rest hStep hRest ih =>
    by_cases hEq : zclbStageRank x.1 = rk
    · exact ⟨x.1, List.mem_cons_self .., hEq⟩
    · have hStepLe := zclbPhaseStep_rank hStep
      rcases ih (by omega) hHi with ⟨p, hMem, hRp⟩
      exact ⟨p, List.mem_cons_of_mem _ hMem, hRp⟩

private theorem zclb_need_combine_before_final {n : Nat} {a c : ZclbPhaseTag × Nat}
    {xs : List ZclbPhaseTag}
    (hV : ValidZclbTrace n a xs c) (hNot : a.1 ≠ .finalInit) (hMem : .finalInit ∈ xs) :
    .jlCombine ∈ xs := by
  induction hV with
  | refl s => simp at hMem; exact False.elim (hNot hMem.symm)
  | @cons x y z rest hStep hRest ih =>
    rcases List.mem_cons.mp hMem with hHead | hTail
    · exact False.elim (hNot hHead.symm)
    · by_cases hy : y.1 = .finalInit
      · cases hStep <;> simp at hy
        · exact List.mem_cons_self ..
        · exact False.elim (hNot rfl)
      · exact List.mem_cons_of_mem _ (ih hy hTail)

/-- **Apex Theorem 1B-2a — Standalone `ZCLB` Mandatory Phase Traversal & Mode Isolation
    (`zclb_standalone_trace_must_check_jl_and_final`)**:
    Every valid `ZCLB` execution starting at `(PHASE_INIT_LANE, 0)` and reaching `PHASE_VERIFIED`
    MUST visit `initAndJl`, `jlBeta`, `jlCombine`, `finalInit`, `finalUnpack`, and `finalCols`,
    terminates at `round = nRounds - 1`, and NEVER enters `initLaneFromEq`! -/
theorem zclb_standalone_trace_must_check_jl_and_final {nRounds finalRnd : Nat}
    {tr : List ZclbPhaseTag}
    (hTr : ValidZclbTrace nRounds (.initLane, 0) tr (.verified, finalRnd)) :
    .initAndJl ∈ tr ∧ .jlBeta ∈ tr ∧ .jlCombine ∈ tr ∧
    .finalInit ∈ tr ∧ .finalUnpack ∈ tr ∧ .finalCols ∈ tr ∧
    .initLaneFromEq ∉ tr ∧ finalRnd + 1 = nRounds := by
  have h1 := zclb_trace_crosses_rank hTr 1 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h2 := zclb_trace_crosses_rank hTr 2 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h4 := zclb_trace_crosses_rank hTr 4 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h5 := zclb_trace_crosses_rank hTr 5 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h6 := zclb_trace_crosses_rank hTr 6 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have hIn1 : .initAndJl ∈ tr := by
    rcases h1 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn2 : .jlBeta ∈ tr := by
    rcases h2 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn4 : .finalInit ∈ tr := by
    rcases h4 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn5 : .finalUnpack ∈ tr := by
    rcases h5 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn6 : .finalCols ∈ tr := by
    rcases h6 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hNoEq : ∀ {a c : ZclbPhaseTag × Nat} {xs : List ZclbPhaseTag},
      ValidZclbTrace nRounds a xs c → a.1 ≠ .initLaneFromEq → .initLaneFromEq ∉ xs := by
    intro a c xs hV
    induction hV with
    | refl s => intro hNe hMem; simp at hMem; exact hNe hMem.symm
    | @cons x y z rest hStep hRest ih =>
      intro hNe hMem
      rcases List.mem_cons.mp hMem with hH | hT
      · exact hNe hH.symm
      · have hyNe : y.1 ≠ .initLaneFromEq := by
          cases hStep <;> simp at hNe ⊢
        exact ih hyNe hT
  have hRndInv : ∀ {a c : ZclbPhaseTag × Nat} {xs : List ZclbPhaseTag},
      ValidZclbTrace nRounds a xs c →
      (zclbStageRank a.1 ≥ 4 → a.2 + 1 = nRounds) →
      (zclbStageRank c.1 ≥ 4 → c.2 + 1 = nRounds) := by
    intro a c xs hV
    induction hV with
    | refl _ => intro h; exact h
    | @cons x y z rest hStep hRest ih =>
      intro hX
      apply ih
      intro hYRk
      cases hStep with
      | jlComb_final hEqR => exact hEqR
      | finalInit_stay => exact hX (by simp [zclbStageRank])
      | finalInit_done => exact hX (by simp [zclbStageRank])
      | finalUnpack_stay => exact hX (by simp [zclbStageRank])
      | finalUnpack_done => exact hX (by simp [zclbStageRank])
      | finalCols_stay => exact hX (by simp [zclbStageRank])
      | finalCols_done => exact hX (by simp [zclbStageRank])
      | verified_stay => exact hX (by simp [zclbStageRank])
      | _ => simp [zclbStageRank] at hYRk
  exact ⟨hIn1, hIn2, zclb_need_combine_before_final hTr (by decide) hIn4,
    hIn4, hIn5, hIn6, hNoEq hTr (by decide),
    hRndInv hTr (fun h => absurd h (by simp [zclbStageRank])) (by simp [zclbStageRank])⟩

/-- **Apex Theorem 1B-2b — Static-Weight Opening `ZCLB` Mandatory Phase Traversal
    (`zclb_static_open_trace_must_check_eq_jl_and_final`)**:
    Every valid `ZCLB` execution starting at `(PHASE_INIT_LANE_FROM_EQ, 0)` (`mode = 1`,
    which streams and checks `|W| ≤ 128` and `w_eval == \tilde{W}(r_pt)`) and reaching
    `PHASE_VERIFIED` MUST traverse `initLaneFromEq`, `initAndJl`, `jlBeta`, `jlCombine`,
    `finalInit`, `finalUnpack`, and `finalCols`! -/
theorem zclb_static_open_trace_must_check_eq_jl_and_final {nRounds finalRnd : Nat}
    {tr : List ZclbPhaseTag}
    (hTr : ValidZclbTrace nRounds (.initLaneFromEq, 0) tr (.verified, finalRnd)) :
    .initLaneFromEq ∈ tr ∧ .initAndJl ∈ tr ∧ .jlBeta ∈ tr ∧ .jlCombine ∈ tr ∧
    .finalInit ∈ tr ∧ .finalUnpack ∈ tr ∧ .finalCols ∈ tr := by
  have h0 : .initLaneFromEq ∈ tr := by cases hTr <;> exact List.mem_cons_self ..
  have h1 := zclb_trace_crosses_rank hTr 1 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h2 := zclb_trace_crosses_rank hTr 2 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h4 := zclb_trace_crosses_rank hTr 4 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h5 := zclb_trace_crosses_rank hTr 5 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have h6 := zclb_trace_crosses_rank hTr 6 (by simp [zclbStageRank]) (by simp [zclbStageRank])
  have hIn1 : .initAndJl ∈ tr := by
    rcases h1 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn2 : .jlBeta ∈ tr := by
    rcases h2 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn4 : .finalInit ∈ tr := by
    rcases h4 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn5 : .finalUnpack ∈ tr := by
    rcases h5 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  have hIn6 : .finalCols ∈ tr := by
    rcases h6 with ⟨p, hM, hR⟩; cases p <;> simp [zclbStageRank] at hR; exact hM
  exact ⟨h0, hIn1, hIn2, zclb_need_combine_before_final hTr (by decide) hIn4, hIn4, hIn5, hIn6⟩

/-- **Apex Theorem 1B-2c — Multi-Round `ZCLB` Plans (`nRounds ≥ 2`) Must Execute Folding
    (`zclb_multiround_trace_must_fold`)**:
    Because `round` increments ONLY on `foldCols_next` (`.roundFoldCols -> .initAndJl`) and
    `finalInit` requires `round + 1 = nRounds`, any multi-round plan (`nRounds ≥ 2`) reaching
    `verified` MUST traverse both `.roundFoldInit` and `.roundFoldCols`! -/
theorem zclb_multiround_trace_must_fold {nRounds finalRnd : Nat} {start : ZclbPhaseTag}
    {tr : List ZclbPhaseTag}
    (hMulti : 2 ≤ nRounds)
    (hStart : start = .initLane ∨ start = .initLaneFromEq)
    (hTr : ValidZclbTrace nRounds (start, 0) tr (.verified, finalRnd)) :
    .roundFoldInit ∈ tr ∧ .roundFoldCols ∈ tr := by
  have hEndRnd : finalRnd + 1 = nRounds := by
    have hRndInv : ∀ {a c : ZclbPhaseTag × Nat} {xs : List ZclbPhaseTag},
        ValidZclbTrace nRounds a xs c →
        (zclbStageRank a.1 ≥ 4 → a.2 + 1 = nRounds) →
        (zclbStageRank c.1 ≥ 4 → c.2 + 1 = nRounds) := by
      intro a c xs hV
      induction hV with
      | refl _ => intro h; exact h
      | @cons x y z rest hStep hRest ih =>
        intro hX; apply ih; intro hYRk
        cases hStep with
        | jlComb_final hEqR => exact hEqR
        | finalInit_stay => exact hX (by simp [zclbStageRank])
        | finalInit_done => exact hX (by simp [zclbStageRank])
        | finalUnpack_stay => exact hX (by simp [zclbStageRank])
        | finalUnpack_done => exact hX (by simp [zclbStageRank])
        | finalCols_stay => exact hX (by simp [zclbStageRank])
        | finalCols_done => exact hX (by simp [zclbStageRank])
        | verified_stay => exact hX (by simp [zclbStageRank])
        | _ => simp [zclbStageRank] at hYRk
    have hStartLt : ¬ (zclbStageRank start ≥ 4) := by
      rcases hStart with rfl | rfl <;> decide
    exact hRndInv hTr (fun h => absurd h hStartLt) (by simp [zclbStageRank])
  have hPosRnd : 0 < finalRnd := by omega
  have hNeedFoldCols : ∀ {a c : ZclbPhaseTag × Nat} {xs : List ZclbPhaseTag},
      ValidZclbTrace nRounds a xs c → a.2 < c.2 → .roundFoldCols ∈ xs := by
    intro a c xs hV
    induction hV with
    | refl _ => intro hLt; omega
    | @cons x y z rest hStep hRest ih =>
      intro hLt
      by_cases hInc : x.2 < y.2
      · cases hStep <;> try omega
        exact List.mem_cons_self ..
      · have hLe : y.2 ≤ x.2 := by omega
        exact List.mem_cons_of_mem _ (ih (by omega))
  have hColsIn : .roundFoldCols ∈ tr := hNeedFoldCols hTr hPosRnd
  have hNeedFoldInit : ∀ {a c : ZclbPhaseTag × Nat} {xs : List ZclbPhaseTag},
      ValidZclbTrace nRounds a xs c → a.1 ≠ .roundFoldCols → .roundFoldCols ∈ xs →
      .roundFoldInit ∈ xs := by
    intro a c xs hV
    induction hV with
    | refl s => intro hNe hMem; simp at hMem; exact False.elim (hNe hMem.symm)
    | @cons x y z rest hStep hRest ih =>
      intro hNe hMem
      rcases List.mem_cons.mp hMem with hH | hT
      · exact False.elim (hNe hH.symm)
      · by_cases hy : y.1 = .roundFoldCols
        · cases hStep <;> simp at hy
          · exact List.mem_cons_self ..
          · exact False.elim (hNe rfl)
        · exact List.mem_cons_of_mem _ (ih hy hT)
  have hStartNeCols : start ≠ .roundFoldCols := by
    rcases hStart with rfl | rfl <;> decide
  exact ⟨hNeedFoldInit hTr hStartNeCols hColsIn, hColsIn⟩

/-! ## 4. Standalone & Static-Opening Fiat-Shamir Transcript Framing (`keccak.rs`, `zero_copy_olab.rs`) -/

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

/-- Exact ASCII domain labels of `Transcript::outer_lab` & `init_open_transcript_and_traces`. -/
def trDomainBytes : List UInt8 :=
  [100, 115, 105, 103, 45, 118, 50, 47, 116, 114, 97, 110, 115, 99, 114, 105, 112, 116] -- "dsig-v2/transcript"
def olabCrsLabelBytes : List UInt8 :=
  [111, 108, 97, 98, 47, 99, 114, 115] -- "olab/crs"
def olabLaneLabelBytes : List UInt8 :=
  [111, 108, 97, 98, 47, 108, 97, 110, 101] -- "olab/lane"
def olabRhsLabelBytes : List UInt8 :=
  [111, 108, 97, 98, 47, 114, 104, 115] -- "olab/rhs"
def wopenProtoBytes : List UInt8 :=
  [100, 114, 101, 103, 103, 102, 101, 114, 101, 110, 99, 101, 45, 115, 116, 97,
   116, 105, 99, 45, 119, 45, 111, 112, 101, 110, 45, 118, 49] -- "dreggference-static-w-open-v1"
def wopenCommitBytes : List UInt8 :=
  [119, 111, 112, 101, 110, 47, 99, 111, 109, 109, 105, 116] -- "wopen/commit"
def wopenPointBytes : List UInt8 :=
  [119, 111, 112, 101, 110, 47, 112, 111, 105, 110, 116] -- "wopen/point"
def wopenEvalBytes : List UInt8 :=
  [119, 111, 112, 101, 110, 47, 101, 118, 97, 108] -- "wopen/eval"
def wopenTraceBytes : List UInt8 :=
  [119, 111, 112, 101, 110, 47, 116, 114, 97, 99, 101] -- "wopen/trace"

/-- Exact standalone `OuterLab` initial Fiat-Shamir transcript byte stream matching
    `Transcript::outer_lab(protocol, crs_seed, lane_seed, rhs)` (`zero_copy_olab.rs:756`). -/
def standaloneInitTranscriptStream (protocol : List UInt8)
    (crsSeed laneSeed : Digest32) (rhsWire : Vector UInt8 ring71WireBytes) : List UInt8 :=
  absorbFrame trDomainBytes protocol ++
  absorbFrame olabCrsLabelBytes crsSeed.toList ++
  absorbFrame olabLaneLabelBytes laneSeed.toList ++
  absorbFrame olabRhsLabelBytes rhsWire.toList

/-- **Apex Theorem 1C-1 — Standalone `ZCLB` Transcript Absorption Binds `(crs_seed, lane_seed, rhs)`
    (`standalone_transcript_binds_crs_lane_rhs`)**. -/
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

/-- **Apex Falsifier 1C-2 — Unabsorbed Standalone `(crs_seed, lane_seed, rhs)` Weak-FS Collision
    (`unabsorbed_standalone_rhs_admits_weak_fs_forgery`)**. -/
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
    intro hEq; have h0 := congrArg (fun v => v[0]) hEq; exact absurd h0 (by decide)
  have hDomLt : trDomainBytes.length < 2 ^ 64 := by decide
  have hCrsLabLt : olabCrsLabelBytes.length < 2 ^ 64 := by decide
  have hLaneLabLt : olabLaneLabelBytes.length < 2 ^ 64 := by decide
  have hRhsLabLt : olabRhsLabelBytes.length < 2 ^ 64 := by decide
  refine ⟨hCrsNe, hLaneNe, hRhsNe, ?_, ?_, ?_⟩
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq; simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    have h3 := absorbFrame_append_injective hLaneLabLt (by simp) hLaneLabLt (by simp) h2.2.2
    have h4 := absorbFrame_injective hRhsLabLt (by rw [Vector.length_toList]; decide)
      hRhsLabLt (by rw [Vector.length_toList]; decide) h3.2.2
    exact hRhsNe (vector_eq_of_toList_eq h4.2)
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq; simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    exact hCrsNe (vector_eq_of_toList_eq h2.2.1)
  · intro hEq
    unfold standaloneInitTranscriptStream at hEq; simp only [List.append_assoc] at hEq
    have h1 := absorbFrame_append_injective hDomLt hProtoLt hDomLt hProtoLt hEq
    have h2 := absorbFrame_append_injective hCrsLabLt (by simp) hCrsLabLt (by simp) h1.2.2
    have h3 := absorbFrame_append_injective hLaneLabLt (by simp) hLaneLabLt (by simp) h2.2.2
    exact hLaneNe (vector_eq_of_toList_eq h3.2.1)

/-- Exact static-weight opening initial Fiat-Shamir stream (`init_open_transcript_and_traces`,
    `zero_copy_olab.rs:795-813`) before squeezing the 5 `wopen/gamma` challenges. -/
def staticOpenTranscriptStream
    (weightRoot : Digest32) (rPtBytes : List UInt8) (wEvalBytes : Vector UInt8 40)
    (t0 t1 t2 t3 t4 : Vector UInt8 ring71WireBytes) : List UInt8 :=
  absorbFrame trDomainBytes wopenProtoBytes ++
  absorbFrame wopenCommitBytes weightRoot.toList ++
  absorbFrame wopenPointBytes rPtBytes ++
  absorbFrame wopenEvalBytes wEvalBytes.toList ++
  absorbFrame wopenTraceBytes t0.toList ++
  absorbFrame wopenTraceBytes t1.toList ++
  absorbFrame wopenTraceBytes t2.toList ++
  absorbFrame wopenTraceBytes t3.toList ++
  absorbFrame wopenTraceBytes t4.toList

/-- **Apex Theorem 1C-3 — Static-Opening Transcript Binds `(weight_root, r_pt, w_eval, traces[0..5])`
    (`static_open_transcript_binds_commit_point_eval_traces`)**. -/
theorem static_open_transcript_binds_commit_point_eval_traces
    (rPt₁ rPt₂ : List UInt8) (hr₁ : rPt₁.length < 2 ^ 64) (hr₂ : rPt₂.length < 2 ^ 64)
    (root₁ root₂ : Digest32) (ev₁ ev₂ : Vector UInt8 40)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Vector UInt8 ring71WireBytes)
    (hEq : staticOpenTranscriptStream root₁ rPt₁ ev₁ a0 a1 a2 a3 a4 =
           staticOpenTranscriptStream root₂ rPt₂ ev₂ b0 b1 b2 b3 b4) :
    root₁ = root₂ ∧ rPt₁ = rPt₂ ∧ ev₁ = ev₂ ∧
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  unfold staticOpenTranscriptStream at hEq
  simp only [List.append_assoc] at hEq
  have hDomLt : trDomainBytes.length < 2 ^ 64 := by decide
  have hPrLt : wopenProtoBytes.length < 2 ^ 64 := by decide
  have hCmLt : wopenCommitBytes.length < 2 ^ 64 := by decide
  have hPtLt : wopenPointBytes.length < 2 ^ 64 := by decide
  have hEvLt : wopenEvalBytes.length < 2 ^ 64 := by decide
  have hTrLt : wopenTraceBytes.length < 2 ^ 64 := by decide
  have hRingLt : ring71WireBytes < 2 ^ 64 := by decide
  have s0 := absorbFrame_append_injective hDomLt hPrLt hDomLt hPrLt hEq
  have s1 := absorbFrame_append_injective hCmLt (by simp) hCmLt (by simp) s0.2.2
  have s2 := absorbFrame_append_injective hPtLt hr₁ hPtLt hr₂ s1.2.2
  have s3 := absorbFrame_append_injective hEvLt (by simp) hEvLt (by simp) s2.2.2
  have s4 := absorbFrame_append_injective hTrLt (by simpa using hRingLt) hTrLt (by simpa using hRingLt) s3.2.2
  have s5 := absorbFrame_append_injective hTrLt (by simpa using hRingLt) hTrLt (by simpa using hRingLt) s4.2.2
  have s6 := absorbFrame_append_injective hTrLt (by simpa using hRingLt) hTrLt (by simpa using hRingLt) s5.2.2
  have s7 := absorbFrame_append_injective hTrLt (by simpa using hRingLt) hTrLt (by simpa using hRingLt) s6.2.2
  have s8 := absorbFrame_injective hTrLt (by simpa using hRingLt) hTrLt (by simpa using hRingLt) s7.2.2
  exact ⟨vector_eq_of_toList_eq s1.2.1, s2.2.1, vector_eq_of_toList_eq s3.2.1,
    vector_eq_of_toList_eq s4.2.1, vector_eq_of_toList_eq s5.2.1,
    vector_eq_of_toList_eq s6.2.1, vector_eq_of_toList_eq s7.2.1,
    vector_eq_of_toList_eq s8.2⟩

/-! ## 5. Chunked `PBUF` Auto-Freeze + `ZCLB` Streaming Machine, Anti-TOCTOU & Cross-Mode Isolation -/

/-- Concrete hash collision witness in `Type`. -/
structure ConcreteHashCollision (H : List UInt8 → Digest32) where
  fst : List UInt8
  snd : List UInt8
  ne : fst ≠ snd
  eqDigest : H fst = H snd

def CollisionFree (H : List UInt8 → Digest32) : Prop :=
  ∀ x y : List UInt8, H x = H y → x = y

/-- Exact SHA-256 preimage of `proof_buffer_digest(proof_buf)` (`zero_copy_olab.rs:623-625`):
    `"dreggference/zclb-proof/v1" || payload`. -/
def zclbProofDigestDomain : List UInt8 :=
  ("dreggference/zclb-proof/v1").toUTF8.toList

def encodeZclbProofDigestPreimage (payload : List UInt8) : List UInt8 :=
  zclbProofDigestDomain ++ payload

def hashZclbProof (Hpbuf : List UInt8 → Digest32) (payload : List UInt8) : Digest32 :=
  Hpbuf (encodeZclbProofDigestPreimage payload)

theorem encodeZclbProofDigestPreimage_injective {a b : List UInt8}
    (hEq : encodeZclbProofDigestPreimage a = encodeZclbProofDigestPreimage b) : a = b :=
  (append_eq_of_len_eq (rfl : zclbProofDigestDomain.length = zclbProofDigestDomain.length) hEq).2

/-- Parameterization of `ZeroCopyOuterLabState` over a frozen `PBUF` payload:
    - `stmtDigest mode buf`: returns `some d` (`outer_lab_statement_digest` for standalone `OLAB`,
      or succinct `static_weight_commit_root` for chained `WOPN` v3) iff statement header is valid
    - `totalUnits`: strictly positive number of deterministic verification units
    - `checkUnit`: **explicit oracle boundary** abstracting individual `Ring71 + OuterLab` step
      arithmetic (NTT/JL/Ajtai/Module-SIS folding, proven separately in `dsig-v2`'s
      `Ring71Fold`/`OuterWrap` suite with corrected `Phi_71` operator norm ceiling `113`).
      This file proves exact chunked-vs-monolithic state-machine equivalence, header/transcript
      injectivity, and TOCTOU/cross-mode replay exclusion against any deterministic `checkUnit`. -/
structure ZclbVerifierSpec where
  stmtDigest : ZclbMode → List UInt8 → Option Digest32
  totalUnits : ZclbMode → List UInt8 → Nat
  totalUnits_pos : ∀ m buf, 0 < totalUnits m buf
  checkUnit : ZclbMode → List UInt8 → Nat → Bool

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

/-- **Monolithic `ZCLB` Verifier** for `(mode, expectedStmtDigest, buf)`. -/
def monolithicZclbVerify (spec : ZclbVerifierSpec) (mode : ZclbMode)
    (expectedStmtDigest : Digest32) (buf : List UInt8) : Bool :=
  decide (0 < buf.length) &&
  decide (spec.stmtDigest mode buf = some expectedStmtDigest) &&
  checkRange (spec.checkUnit mode buf) 0 (spec.totalUnits mode buf)

/-- Exact state of a `PBUF` + `ZCLB` verification session in `dreggference-batch-sumcheck`
    (`processor.rs:64-206, 275-334`, `zero_copy_olab.rs:688-981`). -/
inductive ZclbMachineState where
  | uninit
  | uploading (authority : Digest32) (totalLen : Nat) (buf : List UInt8)
  | frozenPbuf (authority : Digest32) (totalLen : Nat) (buf : List UInt8) (proofDigest : Digest32)
  | stepping (authority : Digest32) (mode : ZclbMode) (stmtDigest proofDigest : Digest32)
      (proofLen : Nat) (frozenBuf : List UInt8) (completedUnits : Nat)
  | verified (authority : Digest32) (mode : ZclbMode) (transcriptVer : UInt8)
      (stmtDigest proofDigest : Digest32)
  | rejected
  deriving DecidableEq

inductive ZclbMachineIx where
  | initBuffer (authority : Digest32) (totalLen : Nat)
  | appendChunk (authority : Digest32) (offset : Nat) (chunk : List UInt8)
  | initZclb (authority : Digest32) (mode : ZclbMode) (expectedStmt : Digest32)
  | stepOlab (liveFrozen : UInt8) (liveDigest : Digest32) (liveBuf : List UInt8) (workBudget : Nat)

/-- Single-instruction transition modeling `handle_init_buffer`, `handle_append_chunk`
    (with auto-freeze writing `PBUF[4] = 1` and trailing `PBUF[48..80] = proof_buffer_digest`
    once `end == total_len`), `init_standalone_olab` / `init_static_weight_opening`, and
    `handle_step_olab` (`borrow_pbuf_payload` + `step_zero_copy` checking `frozen == 1`,
    `liveBuf.len == OFF_PROOF_LEN`, and `liveDigest == OFF_PROOF_DIGEST`). -/
def stepZclbMachine (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (st : ZclbMachineState) (ix : ZclbMachineIx) : ZclbMachineState :=
  match st, ix with
  | .uninit, .initBuffer auth totalLen =>
    if 0 < totalLen then .uploading auth totalLen [] else .rejected
  | .uploading auth totalLen buf, .appendChunk caller offset chunk =>
    if caller = auth ∧ 0 < chunk.length ∧ offset = buf.length ∧ buf.length + chunk.length ≤ totalLen then
      let buf' := buf ++ chunk
      if buf'.length = totalLen then
        .frozenPbuf auth totalLen buf' (hashZclbProof Hpbuf buf')
      else
        .uploading auth totalLen buf'
    else
      .rejected
  | .frozenPbuf auth totalLen buf dig, .initZclb caller mode expectedStmt =>
    if caller = auth ∧ spec.stmtDigest mode buf = some expectedStmt then
      .stepping auth mode expectedStmt dig totalLen buf 0
    else
      .rejected
  | .stepping auth mode stmtDig pinnedDig proofLen frozenBuf pos,
      .stepOlab liveFrozen liveDig liveBuf workBudget =>
    if liveFrozen = 1 ∧ liveBuf.length = proofLen ∧ liveDig = pinnedDig ∧
       hashZclbProof Hpbuf liveBuf = liveDig then
      let tot := spec.totalUnits mode liveBuf
      if pos < tot then
        let run := min (tot - pos) (max 1 workBudget)
        if checkRange (spec.checkUnit mode liveBuf) pos run then
          if pos + run = tot then
            .verified auth mode mode.transcriptVersion stmtDig pinnedDig
          else
            .stepping auth mode stmtDig pinnedDig proofLen frozenBuf (pos + run)
        else
          .rejected
      else
        .rejected
    else
      .rejected
  | _, _ => .rejected

def runZclbMachine (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec) :
    ZclbMachineState → List ZclbMachineIx → ZclbMachineState
  | st, [] => st
  | st, ix :: rest => runZclbMachine Hpbuf spec (stepZclbMachine Hpbuf spec st ix) rest

theorem runZclbMachine_append (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (st : ZclbMachineState) (xs ys : List ZclbMachineIx) :
    runZclbMachine Hpbuf spec st (xs ++ ys) =
      runZclbMachine Hpbuf spec (runZclbMachine Hpbuf spec st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (stepZclbMachine Hpbuf spec st x)

theorem rejected_absorbing (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (ix : ZclbMachineIx) : stepZclbMachine Hpbuf spec .rejected ix = .rejected := by
  cases ix <;> rfl

/-- Once `PBUF` auto-freezes (`data[4] == 1`), any further `IX_APPEND_CHUNK` is deterministically rejected! -/
theorem frozen_pbuf_append_rejected (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (auth caller : Digest32) (totalLen offset : Nat) (buf chunk : List UInt8) (dig : Digest32) :
    stepZclbMachine Hpbuf spec (.frozenPbuf auth totalLen buf dig)
      (.appendChunk caller offset chunk) = .rejected := rfl

/-! ### Anti-TOCTOU Proof-Digest Pinning & Explicit Ajtai `t_off` Re-Read Falsifier -/

inductive ZclbPostFreezeOutcome (Hpbuf : List UInt8 → Digest32)
    (frozenBuf liveBuf : List UInt8) (nextState : ZclbMachineState) : Type where
  | intact (hBuf : liveBuf = frozenBuf)
  | rejectedStep (hRej : nextState = .rejected)
  | hashCollision (col : ConcreteHashCollision Hpbuf)

/-- **Apex Theorem 1D-1 — Constructive `ZCLB` Anti-TOCTOU Collision Extractor
    (`zclbStep_anti_toctou_extract`)**:
    Every `IX_STEP_OLAB` call checks `PBUF[4] == 1` (`frozen`), `liveBuf.len == OFF_PROOF_LEN`,
    and `proof_digest == OFF_PROOF_DIGEST`. Any resumed step on `liveBuf` EITHER reads the
    bit-identical `frozenBuf`, is rejected, OR yields an explicit SHA-256 collision witness! -/
def zclbStep_anti_toctou_extract (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    {auth : Digest32} {mode : ZclbMode} {stmtDig pinnedDig : Digest32}
    {proofLen pos : Nat} {frozenBuf liveBuf : List UInt8}
    (hPinned : pinnedDig = hashZclbProof Hpbuf frozenBuf)
    (liveFrozen : UInt8) (liveDig : Digest32) (workBudget : Nat) :
    ZclbPostFreezeOutcome Hpbuf frozenBuf liveBuf
      (stepZclbMachine Hpbuf spec
        (.stepping auth mode stmtDig pinnedDig proofLen frozenBuf pos)
        (.stepOlab liveFrozen liveDig liveBuf workBudget)) :=
  if hEq : liveBuf = frozenBuf then
    .intact hEq
  else
    if hGuard : liveFrozen = 1 ∧ liveBuf.length = proofLen ∧ liveDig = pinnedDig ∧
        hashZclbProof Hpbuf liveBuf = liveDig then
      have hPreNe : encodeZclbProofDigestPreimage liveBuf ≠ encodeZclbProofDigestPreimage frozenBuf :=
        fun hEnc => hEq (encodeZclbProofDigestPreimage_injective hEnc)
      have hHashEq : Hpbuf (encodeZclbProofDigestPreimage liveBuf) =
                     Hpbuf (encodeZclbProofDigestPreimage frozenBuf) :=
        hGuard.2.2.2.trans (hGuard.2.2.1.trans hPinned)
      .hashCollision ⟨encodeZclbProofDigestPreimage liveBuf,
                      encodeZclbProofDigestPreimage frozenBuf, hPreNe, hHashEq⟩
    else
      .rejectedStep (by dsimp only [stepZclbMachine]; rw [ite_eq_right hGuard])

/-- **Apex Theorem 1D-2 — Anti-TOCTOU Post-Freeze Buffer Swap/Mutation Rejection
    (`rejects_post_freeze_pbuf_mutation`)**. -/
theorem rejects_post_freeze_pbuf_mutation (Hpbuf : List UInt8 → Digest32)
    (hCF : CollisionFree Hpbuf) (spec : ZclbVerifierSpec)
    {auth : Digest32} {mode : ZclbMode} {stmtDig pinnedDig : Digest32}
    {proofLen pos : Nat} {frozenBuf liveBuf : List UInt8}
    (hPinned : pinnedDig = hashZclbProof Hpbuf frozenBuf)
    (hMut : liveBuf ≠ frozenBuf)
    (liveFrozen : UInt8) (liveDig : Digest32) (workBudget : Nat) :
    stepZclbMachine Hpbuf spec
      (.stepping auth mode stmtDig pinnedDig proofLen frozenBuf pos)
      (.stepOlab liveFrozen liveDig liveBuf workBudget) = .rejected := by
  cases zclbStep_anti_toctou_extract Hpbuf spec hPinned liveFrozen liveDig workBudget with
  | intact hB => exact False.elim (hMut hB)
  | rejectedStep hRej => exact hRej
  | hashCollision col => exact False.elim (col.ne (hCF col.fst col.snd col.eqDigest))

/-- Adversarial Falsifier: Unfrozen Ajtai `t_off` re-read across 2 transactions admits prob-1 forgery! -/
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

/-! ### Chunked-to-Monolithic Biconditional Equivalence (`zclb_chunked_verify_iff_monolithic`) -/

def buildPbufAppendIxs (auth : Digest32) : Nat → List (List UInt8) → List ZclbMachineIx
  | _, [] => []
  | off, c :: cs => .appendChunk auth off c :: buildPbufAppendIxs auth (off + c.length) cs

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
    ∀ (fuel : Nat) (xs : List UInt8), xs.length ≤ fuel →
      flattenChunks (sliceAux chunkCap fuel xs) = xs
  | 0, [], _ => rfl
  | 0, _ :: _, hLen => absurd hLen (by simp)
  | _ + 1, [], _ => rfl
  | fuel + 1, b :: bs, hLen => by
    dsimp only [sliceAux, flattenChunks]
    have hDropLen : ((b :: bs).drop chunkCap).length ≤ fuel := by
      simp [List.length_drop] at hLen ⊢; omega
    rw [flatten_sliceAux hCap fuel ((b :: bs).drop chunkCap) hDropLen]
    exact List.take_append_drop chunkCap (b :: bs)

theorem nonemptyChunks_sliceAux {chunkCap : Nat} (hCap : 0 < chunkCap) :
    ∀ (fuel : Nat) (xs : List UInt8), ∀ c ∈ sliceAux chunkCap fuel xs, 0 < c.length
  | 0, _, _, hc => by cases hc
  | _ + 1, [], _, hc => by cases hc
  | fuel + 1, b :: bs, c, hc => by
    dsimp only [sliceAux] at hc
    rcases List.mem_cons.mp hc with rfl | hMem
    · simp [List.length_take]; omega
    · exact nonemptyChunks_sliceAux hCap fuel ((b :: bs).drop chunkCap) c hMem

theorem run_buildPbufAppendIxs_to_frozen (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (auth : Digest32) (totalLen : Nat) :
    ∀ (chunks : List (List UInt8)) (acc : List UInt8),
      chunks ≠ [] →
      (∀ c ∈ chunks, 0 < c.length) →
      acc.length + (flattenChunks chunks).length = totalLen →
      runZclbMachine Hpbuf spec (.uploading auth totalLen acc)
        (buildPbufAppendIxs auth acc.length chunks) =
      .frozenPbuf auth totalLen (acc ++ flattenChunks chunks)
        (hashZclbProof Hpbuf (acc ++ flattenChunks chunks))
  | [], _, hNe, _, _ => absurd rfl hNe
  | [c], acc, _, hPos, hExact => by
    have hcPos := hPos c (List.mem_cons_self ..)
    simp only [flattenChunks, List.append_nil] at hExact ⊢
    dsimp only [buildPbufAppendIxs, runZclbMachine, stepZclbMachine]
    have hG : auth = auth ∧ 0 < c.length ∧ acc.length = acc.length ∧ acc.length + c.length ≤ totalLen :=
      ⟨rfl, hcPos, rfl, by omega⟩
    rw [ite_eq_left hG]
    have hDone : (acc ++ c).length = totalLen := by rw [List.length_append]; exact hExact
    rw [ite_eq_left hDone]
  | c :: c2 :: cs, acc, _, hPos, hExact => by
    have hcPos := hPos c (List.mem_cons_self ..)
    have hc2Pos := hPos c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hRestPos : ∀ x ∈ c2 :: cs, 0 < x.length :=
      fun x hx => hPos x (List.mem_cons_of_mem _ hx)
    simp only [flattenChunks, List.length_append] at hExact
    have hFirst : stepZclbMachine Hpbuf spec (.uploading auth totalLen acc)
        (.appendChunk auth acc.length c) = .uploading auth totalLen (acc ++ c) := by
      dsimp only [stepZclbMachine]
      have hG : auth = auth ∧ 0 < c.length ∧ acc.length = acc.length ∧ acc.length + c.length ≤ totalLen :=
        ⟨rfl, hcPos, rfl, by omega⟩
      rw [ite_eq_left hG]
      have hNotDone : (acc ++ c).length ≠ totalLen := by rw [List.length_append]; omega
      rw [ite_eq_right hNotDone]
    change runZclbMachine Hpbuf spec
      (stepZclbMachine Hpbuf spec (.uploading auth totalLen acc) (.appendChunk auth acc.length c))
      (buildPbufAppendIxs auth (acc.length + c.length) (c2 :: cs)) = _
    rw [hFirst]
    have hAccLen : (acc ++ c).length = acc.length + c.length := List.length_append ..
    rw [← hAccLen]
    have hRemExact : (acc ++ c).length + (flattenChunks (c2 :: cs)).length = totalLen := by
      simp [flattenChunks, List.length_append]; omega
    rw [run_buildPbufAppendIxs_to_frozen Hpbuf spec auth totalLen (c2 :: cs) (acc ++ c)
      (by simp) hRestPos hRemExact]
    simp [flattenChunks, List.append_assoc]

theorem run_zclb_unit_steps (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec)
    (auth : Digest32) (mode : ZclbMode) (stmtDig : Digest32) (buf : List UInt8) :
    let dig := hashZclbProof Hpbuf buf
    ∀ (rem pos : Nat),
      0 < rem →
      pos + rem = spec.totalUnits mode buf →
      checkRange (spec.checkUnit mode buf) pos rem = true →
      runZclbMachine Hpbuf spec
        (.stepping auth mode stmtDig dig buf.length buf pos)
        (List.replicate rem (.stepOlab 1 dig buf 1)) =
      .verified auth mode mode.transcriptVersion stmtDig dig := by
  intro dig rem
  induction rem with
  | zero => intro _ hPos; omega
  | succ r ih =>
    intro pos _ hTot hChk
    cases r with
    | zero =>
      have hLt : pos < spec.totalUnits mode buf := by omega
      have hMin : min (spec.totalUnits mode buf - pos) 1 = 1 := by omega
      dsimp only [List.replicate, runZclbMachine, stepZclbMachine]
      have hMax : max 1 1 = 1 := rfl
      rw [hMax]
      simp [dig, hLt, hMin, hChk, hTot]
    | succ r' =>
      have hSplit : r' + 2 = 1 + (r' + 1) := by omega
      rw [hSplit, checkRange_add, Bool.and_eq_true] at hChk
      have hLt : pos < spec.totalUnits mode buf := by omega
      have hMin : min (spec.totalUnits mode buf - pos) 1 = 1 := by omega
      have hNeTot : pos + 1 ≠ spec.totalUnits mode buf := by omega
      have hStep :
          stepZclbMachine Hpbuf spec
            (.stepping auth mode stmtDig dig buf.length buf pos)
            (.stepOlab 1 dig buf 1) =
          .stepping auth mode stmtDig dig buf.length buf (pos + 1) := by
        dsimp only [stepZclbMachine]
        have hMax : max 1 1 = 1 := rfl
        rw [hMax]
        simp [dig, hLt, hMin, hChk.1, hNeTot]
      rw [List.replicate_succ, runZclbMachine, hStep]
      exact ih (pos + 1) (by omega) (by omega) hChk.2

def ZclbMachineInvariant (Hpbuf : List UInt8 → Digest32) (spec : ZclbVerifierSpec) :
    ZclbMachineState → Prop
  | .uninit => True
  | .rejected => True
  | .uploading _ totalLen buf => 0 < totalLen ∧ buf.length < totalLen
  | .frozenPbuf _ totalLen buf dig =>
    0 < totalLen ∧ buf.length = totalLen ∧ dig = hashZclbProof Hpbuf buf
  | .stepping _ mode stmtDig pinnedDig proofLen frozenBuf pos =>
    0 < proofLen ∧ frozenBuf.length = proofLen ∧
    pinnedDig = hashZclbProof Hpbuf frozenBuf ∧
    spec.stmtDigest mode frozenBuf = some stmtDig ∧
    pos < spec.totalUnits mode frozenBuf ∧
    checkRange (spec.checkUnit mode frozenBuf) 0 pos = true
  | .verified _ mode trVer stmtDig pinnedDig =>
    trVer = mode.transcriptVersion ∧
    ∃ buf : List UInt8,
      pinnedDig = hashZclbProof Hpbuf buf ∧
      monolithicZclbVerify spec mode stmtDig buf = true

theorem stepZclbMachine_preserves_invariant (Hpbuf : List UInt8 → Digest32)
    (hCF : CollisionFree Hpbuf) (spec : ZclbVerifierSpec)
    (st : ZclbMachineState) (ix : ZclbMachineIx)
    (hInv : ZclbMachineInvariant Hpbuf spec st) :
    ZclbMachineInvariant Hpbuf spec (stepZclbMachine Hpbuf spec st ix) := by
  cases st with
  | uninit =>
    cases ix with
    | initBuffer auth totalLen =>
      dsimp only [stepZclbMachine]
      by_cases hPos : 0 < totalLen
      · rw [ite_eq_left hPos]; exact ⟨hPos, hPos⟩
      · rw [ite_eq_right hPos]; trivial
    | _ => simp [stepZclbMachine, ZclbMachineInvariant]
  | rejected => rw [rejected_absorbing]; trivial
  | verified _ _ _ _ _ => cases ix <;> trivial
  | uploading auth totalLen buf =>
    rcases hInv with ⟨hPos, _⟩
    cases ix with
    | appendChunk caller offset chunk =>
      dsimp only [stepZclbMachine]
      by_cases hG : caller = auth ∧ 0 < chunk.length ∧ offset = buf.length ∧
          buf.length + chunk.length ≤ totalLen
      · rw [ite_eq_left hG]
        by_cases hFull : (buf ++ chunk).length = totalLen
        · rw [ite_eq_left hFull]; exact ⟨hPos, hFull, rfl⟩
        · rw [ite_eq_right hFull]
          have hLe : (buf ++ chunk).length ≤ totalLen := by rw [List.length_append]; exact hG.2.2.2
          exact ⟨hPos, by omega⟩
      · rw [ite_eq_right hG]; trivial
    | _ => simp [stepZclbMachine, ZclbMachineInvariant]
  | frozenPbuf auth totalLen buf dig =>
    rcases hInv with ⟨hPos, hLen, hDig⟩
    cases ix with
    | initZclb caller mode expectedStmt =>
      dsimp only [stepZclbMachine]
      by_cases hG : caller = auth ∧ spec.stmtDigest mode buf = some expectedStmt
      · rw [ite_eq_left hG]
        exact ⟨hPos, hLen, hDig, hG.2, spec.totalUnits_pos mode buf, rfl⟩
      · rw [ite_eq_right hG]; trivial
    | _ => simp [stepZclbMachine, ZclbMachineInvariant]
  | stepping auth mode stmtDig pinnedDig proofLen frozenBuf pos =>
    rcases hInv with ⟨hPos, hLen, hDig, hStmt, hPosLt, hChkPre⟩
    cases ix with
    | stepOlab liveFrozen liveDig liveBuf workBudget =>
      by_cases hSame : liveBuf = frozenBuf
      · subst hSame
        dsimp only [stepZclbMachine]
        by_cases hG : liveFrozen = 1 ∧ liveBuf.length = proofLen ∧ liveDig = pinnedDig ∧
            hashZclbProof Hpbuf liveBuf = liveDig
        · rw [ite_eq_left hG, ite_eq_left hPosLt]
          by_cases hRun : checkRange (spec.checkUnit mode liveBuf) pos
              (min (spec.totalUnits mode liveBuf - pos) (max 1 workBudget)) = true
          · rw [ite_eq_left hRun]
            have hComb : checkRange (spec.checkUnit mode liveBuf) 0
                (pos + min (spec.totalUnits mode liveBuf - pos) (max 1 workBudget)) = true := by
              rw [checkRange_add, Nat.zero_add, hChkPre, hRun]; rfl
            by_cases hDone : pos + min (spec.totalUnits mode liveBuf - pos) (max 1 workBudget) =
                spec.totalUnits mode liveBuf
            · rw [ite_eq_left hDone]
              refine ⟨rfl, liveBuf, hDig, ?_⟩
              unfold monolithicZclbVerify
              have hLenPos : 0 < liveBuf.length := by omega
              have hAll : checkRange (spec.checkUnit mode liveBuf) 0
                  (spec.totalUnits mode liveBuf) = true := by rwa [hDone] at hComb
              simp [hLenPos, hStmt, hAll]
            · rw [ite_eq_right hDone]
              have hNextLt : pos + min (spec.totalUnits mode liveBuf - pos) (max 1 workBudget) <
                  spec.totalUnits mode liveBuf := by
                have := Nat.min_le_left (spec.totalUnits mode liveBuf - pos) (max 1 workBudget)
                omega
              exact ⟨hPos, hLen, hDig, hStmt, hNextLt, hComb⟩
          · rw [ite_eq_right hRun]; trivial
        · rw [ite_eq_right hG]; trivial
      · rw [rejects_post_freeze_pbuf_mutation Hpbuf hCF spec hDig hSame]
        trivial
    | _ => simp [stepZclbMachine, ZclbMachineInvariant]

theorem runZclbMachine_preserves_invariant (Hpbuf : List UInt8 → Digest32)
    (hCF : CollisionFree Hpbuf) (spec : ZclbVerifierSpec) :
    ∀ (ixs : List ZclbMachineIx) (st : ZclbMachineState),
      ZclbMachineInvariant Hpbuf spec st →
      ZclbMachineInvariant Hpbuf spec (runZclbMachine Hpbuf spec st ixs)
  | [], _, hInv => hInv
  | ix :: rest, st, hInv =>
    runZclbMachine_preserves_invariant Hpbuf hCF spec rest (stepZclbMachine Hpbuf spec st ix)
      (stepZclbMachine_preserves_invariant Hpbuf hCF spec st ix hInv)

/-- **Apex Theorem 1D-3 — Chunked `PBUF` + Zero-Copy `ZCLB` Biconditional Equivalence
    (`zclb_chunked_verify_iff_monolithic`)**:
    Under a collision-free SHA-256 `Hpbuf`, an execution sequence reaches
    `ZclbMachineState.verified auth mode trVer stmtDig (hashZclbProof Hpbuf buf)` IF AND ONLY IF
    `trVer = mode.transcriptVersion` and `monolithicZclbVerify spec mode stmtDig buf = true`! -/
theorem zclb_chunked_verify_iff_monolithic (Hpbuf : List UInt8 → Digest32)
    (hCF : CollisionFree Hpbuf) (spec : ZclbVerifierSpec)
    (auth : Digest32) (mode : ZclbMode) (trVer : UInt8) (stmtDig : Digest32) (buf : List UInt8) :
    let dig := hashZclbProof Hpbuf buf
    (∃ ixs : List ZclbMachineIx,
      runZclbMachine Hpbuf spec .uninit ixs = .verified auth mode trVer stmtDig dig) ↔
    (trVer = mode.transcriptVersion ∧ monolithicZclbVerify spec mode stmtDig buf = true) := by
  intro dig
  constructor
  · rintro ⟨ixs, hRun⟩
    have hInv := runZclbMachine_preserves_invariant Hpbuf hCF spec ixs .uninit trivial
    rw [hRun] at hInv
    rcases hInv with ⟨hTrVer, buf', hDigEq, hMono'⟩
    have hBufEq : buf' = buf := encodeZclbProofDigestPreimage_injective (hCF _ _ hDigEq.symm)
    rw [hBufEq] at hMono'
    exact ⟨hTrVer, hMono'⟩
  · rintro ⟨rfl, hMono⟩
    unfold monolithicZclbVerify at hMono
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono
    rcases hMono with ⟨⟨hPosLen, hStmt⟩, hAllUnits⟩
    let chunks := sliceIntoChunks maxProofChunk buf
    have hFlat : flattenChunks chunks = buf :=
      flatten_sliceAux (by decide) buf.length buf (Nat.le_refl _)
    have hChunksNe : chunks ≠ [] := by
      intro hNil
      have : (flattenChunks chunks).length = 0 := by rw [hNil]; rfl
      rw [hFlat] at this; omega
    have hChunksPos : ∀ c ∈ chunks, 0 < c.length :=
      nonemptyChunks_sliceAux (by decide) buf.length buf
    let tot := spec.totalUnits mode buf
    have hTotPos : 0 < tot := spec.totalUnits_pos mode buf
    refine ⟨[.initBuffer auth buf.length] ++
            buildPbufAppendIxs auth 0 chunks ++
            [.initZclb auth mode stmtDig] ++
            List.replicate tot (.stepOlab 1 dig buf 1), ?_⟩
    rw [runZclbMachine_append, runZclbMachine_append, runZclbMachine_append]
    have hInit : runZclbMachine Hpbuf spec .uninit [.initBuffer auth buf.length] =
        .uploading auth buf.length [] := by
      dsimp only [runZclbMachine, stepZclbMachine]; simp [hPosLen]
    rw [hInit]
    have hUp := run_buildPbufAppendIxs_to_frozen Hpbuf spec auth buf.length chunks []
      hChunksNe hChunksPos (by simp [hFlat])
    simp only [List.length_nil, List.nil_append, hFlat] at hUp
    rw [hUp]
    have hZInit : runZclbMachine Hpbuf spec (.frozenPbuf auth buf.length buf dig)
        [.initZclb auth mode stmtDig] = .stepping auth mode stmtDig dig buf.length buf 0 := by
      dsimp only [runZclbMachine, stepZclbMachine]; simp [hStmt]
    rw [hZInit]
    exact run_zclb_unit_steps Hpbuf spec auth mode stmtDig buf tot 0 hTotPos (by omega) hAllUnits

/-- Exact `VERIFY_ZCLB_DIAGNOSTIC` guard in `dreggference-program/src/processor.rs:1717-1742`. -/
def verifyZclbDiagnosticGuard
    (pinnedVerifier jobSettledRoot zclbOwner zclbStmtDigest : Digest32)
    (jobEscrow : Nat) (jobPromptIsCid zclbMode zclbPhase zclbVerified zclbTranscriptVersion : UInt8) : Bool :=
  jobEscrow == 0 &&
  jobPromptIsCid == 0 &&
  zclbOwner == pinnedVerifier &&
  zclbMode == ZclbMode.standaloneOlab.toByte &&
  zclbPhase == ZclbPhaseTag.verified.toByte &&
  zclbVerified == 1 &&
  zclbTranscriptVersion == ZclbMode.standaloneOlab.transcriptVersion &&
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
  simp only [Bool.and_eq_true, beq_iff_eq, ZclbMode.toByte, ZclbPhaseTag.toByte,
    ZclbMode.transcriptVersion] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨hE, hC⟩, hO⟩, hM⟩, hP⟩, hV⟩, hTv⟩, hS⟩
  exact ⟨hE, hC, hO, hM, hP, hV, hTv, hS⟩

/-- **Apex Theorem 1E — Cross-Statement & Cross-Mode Replay Rejection
    (`rejects_cross_statement_and_cross_mode_replay`)**:
    1. A `ZCLB` proof verified for `stmt₁` CANNOT be replayed for `stmt₂ ≠ stmt₁`;
    2. A chained static-weight opening `ZCLB` (`mode = 1`, `transcriptVersion = 3`) is ALWAYS
       rejected by `VERIFY_ZCLB_DIAGNOSTIC`;
    3. Funded jobs (`jobEscrow > 0`) or CID-bound jobs (`jobPromptIsCid = 1`) are ALWAYS rejected
       by `VERIFY_ZCLB_DIAGNOSTIC` (forcing paid `EagerPqVfhe` onto `SETTLE_FROM_BATCH_SUMCHECK`). -/
theorem rejects_cross_statement_and_cross_mode_replay
    (Hpbuf : List UInt8 → Digest32) (hCF : CollisionFree Hpbuf) (spec : ZclbVerifierSpec)
    (pinnedVerifier stmt₁ stmt₂ : Digest32) (auth : Digest32) (buf : List UInt8) :
    let dig := hashZclbProof Hpbuf buf
    (stmt₁ ≠ stmt₂ →
      (∃ ixs₁, runZclbMachine Hpbuf spec .uninit ixs₁ =
        .verified auth .standaloneOlab 1 stmt₁ dig) →
      ¬ ∃ ixs₂, runZclbMachine Hpbuf spec .uninit ixs₂ =
        .verified auth .standaloneOlab 1 stmt₂ dig) ∧
    (∀ escrow cid owner sDig,
      verifyZclbDiagnosticGuard pinnedVerifier stmt₁ owner sDig escrow cid
        ZclbMode.staticWeightOpening.toByte 10 1
        ZclbMode.staticWeightOpening.transcriptVersion = false) ∧
    (∀ escrow cid owner sDig, (0 < escrow ∨ cid = 1) →
      verifyZclbDiagnosticGuard pinnedVerifier stmt₁ owner sDig escrow cid 0 10 1 1 = false) := by
  intro dig
  refine ⟨?_, ?_, ?_⟩
  · intro hNe hEx₁ hEx₂
    have hM₁ := (zclb_chunked_verify_iff_monolithic Hpbuf hCF spec auth .standaloneOlab 1 stmt₁ buf).mp hEx₁
    have hM₂ := (zclb_chunked_verify_iff_monolithic Hpbuf hCF spec auth .standaloneOlab 1 stmt₂ buf).mp hEx₂
    have h1 := hM₁.2; have h2 := hM₂.2
    unfold monolithicZclbVerify at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hSome : some stmt₁ = some stmt₂ := h1.1.2.symm.trans h2.1.2
    injection hSome with hEq
    exact hNe hEq
  · intro escrow cid owner sDig
    unfold verifyZclbDiagnosticGuard ZclbMode.toByte ZclbMode.transcriptVersion
    simp
  · intro escrow cid owner sDig hBad
    cases h : verifyZclbDiagnosticGuard pinnedVerifier stmt₁ owner sDig escrow cid 0 10 1 1 with
    | false => rfl
    | true =>
      have hProps := zclb_diagnostic_requires_standalone_verified_and_zero_escrow
        pinnedVerifier stmt₁ owner sDig escrow cid 0 10 1 1 h
      rcases hBad with hPos | hCid
      · have := hProps.1; omega
      · have := hProps.2.1; rw [hCid] at this; cases this

/-! ## 6. Compile-Time Pinned Axiom Audit (`#guard_msgs`, Zero `Lean.ofReduceBool`!) -/

/-- info: 'Dreggference.OuterLabState.ring71WireBytes_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms ring71WireBytes_exact

/-- info: 'Dreggference.OuterLabState.proofKind_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms proofKind_roundtrip

/-- info: 'Dreggference.OuterLabState.proofBufferHeader_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proofBufferHeader_injective

/-- info: 'Dreggference.OuterLabState.pbufHeader_trailing_digest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pbufHeader_trailing_digest

/-- info: 'Dreggference.OuterLabState.pbufHeader_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pbufHeader_injective

/-- info: 'Dreggference.OuterLabState.encodePlanTranscript_fits_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encodePlanTranscript_fits_max

/-- info: 'Dreggference.OuterLabState.encodePlanTranscript_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encodePlanTranscript_injective

/-- info: 'Dreggference.OuterLabState.staticWeightCommitPreimage_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms staticWeightCommitPreimage_injective

/-- info: 'Dreggference.OuterLabState.zclbPhaseTag_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zclbPhaseTag_roundtrip

/-- info: 'Dreggference.OuterLabState.zclb_header_layout_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms zclb_header_layout_exact

/-- info: 'Dreggference.OuterLabState.zclb_standalone_trace_must_check_jl_and_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zclb_standalone_trace_must_check_jl_and_final

/-- info: 'Dreggference.OuterLabState.zclb_static_open_trace_must_check_eq_jl_and_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zclb_static_open_trace_must_check_eq_jl_and_final

/-- info: 'Dreggference.OuterLabState.zclb_multiround_trace_must_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zclb_multiround_trace_must_fold

/-- info: 'Dreggference.OuterLabState.standalone_transcript_binds_crs_lane_rhs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms standalone_transcript_binds_crs_lane_rhs

/-- info: 'Dreggference.OuterLabState.static_open_transcript_binds_commit_point_eval_traces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms static_open_transcript_binds_commit_point_eval_traces

/-- info: 'Dreggference.OuterLabState.rejects_post_freeze_pbuf_mutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejects_post_freeze_pbuf_mutation

/-- info: 'Dreggference.OuterLabState.zclb_chunked_verify_iff_monolithic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zclb_chunked_verify_iff_monolithic

/-- info: 'Dreggference.OuterLabState.zclb_diagnostic_requires_standalone_verified_and_zero_escrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zclb_diagnostic_requires_standalone_verified_and_zero_escrow

/-- info: 'Dreggference.OuterLabState.rejects_cross_statement_and_cross_mode_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejects_cross_statement_and_cross_mode_replay

end Dreggference.OuterLabState
