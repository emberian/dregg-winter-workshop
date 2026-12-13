//! Wire format, PDA layouts, receipts, MMR accumulator layout, opcodes, and error codes for `dsig-solana-sbf`.

use crate::field::{EXT3_BYTES, EXT5_BYTES};
use crate::keccak::{DIGEST32_BYTES, DIGEST48_BYTES, Digest};
use crate::pcs::{
    BaseFoldParams, MAX_QUERIES, MAX_QUERIES_S128, STAGE0_SALT_BYTES, STAGE0_SALT_BYTES_S128,
    SolanaSecurityTier, TIER_EVERYDAY80, TIER_STANDARD128,
};
use crate::wprg::{MAX_ROW_VARS, MAX_SHOUT_LOG_T, MAX_SHOUT_READS};

/// PDA seed prefixes.
pub const VK_SEED: &[u8] = b"pq-wprg-vk";
pub const STAGE_SEED: &[u8] = b"pq-zk-stage";
pub const MMR_SEED: &[u8] = b"pq-zk-mmr";
pub const PKA_SEED: &[u8] = b"pq-pkf-acc";

/// Account and return-data magic headers (8 bytes each).
pub const VK_MAGIC: &[u8; 8] = b"WPRGVK01";
pub const STAGE_MAGIC: &[u8; 8] = b"PQSLAB02";
pub const RECEIPT_MAGIC: &[u8; 8] = b"PQVERF02";
pub const MMR_MAGIC: &[u8; 8] = b"PQMMRA02";

/// Instruction opcodes.
pub const OP_INIT_VK: u8 = 0;
pub const OP_WRITE_VK: u8 = 1;
pub const OP_FREEZE_VK: u8 = 2;
pub const OP_INIT_STAGE: u8 = 3;
pub const OP_WRITE_STAGE: u8 = 4;
pub const OP_FREEZE_STAGE: u8 = 5;
pub const OP_VERIFY_CRANK: u8 = 6;
/// Zero-rent ephemeral finalize: closes `StageBuffer` (100% rent refund) and emits 80 B `VerifiedProofReceipt` via CPI return data.
pub const OP_FINALIZE_EPHEMERAL_CLOSE: u8 = 7;
/// Abort & close `StageBuffer` in any phase, refunding 100% of temporary rent to `writer`.
pub const OP_CLOSE_STAGE: u8 = 8;
/// Initialize one fixed-size `1,648 B` 32-peak `StatementMmrAccumulator` PDA (`O(1)` rent forever).
pub const OP_INIT_MMR: u8 = 9;
/// Close verified `StageBuffer` (100% rent refund), append statement leaf into `StatementMmrAccumulator` (`0` new lamports), and emit 80 B receipt via CPI return data.
pub const OP_FINALIZE_APPEND_MMR: u8 = 10;
/// Verify inclusion of any historical verified statement against `StatementMmrAccumulator` (`< 1,000 CU` recent ring, `< 5,000 CU` full peak proof).
pub const OP_VERIFY_MMR_INCLUSION: u8 = 11;
/// The VK's `writer` closes a `WprgVk` PDA in any phase and takes back its rent. Nothing on chain
/// links to a VK account: a `StageBuffer` re-checks the VK's digest on every use, and an MMR or a
/// consumer pins only the digest, which the same bytes uploaded again reproduce.
pub const OP_CLOSE_VK: u8 = 12;
/// The MMR's `authority` closes a `StatementMmrAccumulator` PDA and takes back its rent.
pub const OP_CLOSE_MMR: u8 = 13;
/// Create (or grow) a `PKA1` `TTRP-PikkuFold` epoch accumulator PDA (`[PKA_SEED, authority, salt]`).
pub const OP_INIT_PKA: u8 = 14;
/// Create a `StageBuffer` (`STAGE_KIND_PIKKUFOLD`) bound to a `PKA1` accumulator PDA for a `PKF1` fold proof.
pub const OP_INIT_PKF_STAGE: u8 = 15;
/// Execute `1..=2` zero-alloc `TTRP-PikkuFold` verification steps (`sol_sha256`), updating `PKA1` and marking `PHASE_VERIFIED`.
pub const OP_VERIFY_PKF_CRANK: u8 = 16;
/// Apply a `[CDHZ25]` straight-line periodic decider checkpoint on `PKA1` (signed by `authority`).
pub const OP_APPLY_PKA_DECIDER: u8 = 17;
/// `authority` closes a `PKA1` epoch accumulator PDA and reclaims 100% of its rent.
pub const OP_CLOSE_PKA: u8 = 18;
/// Create a `StageBuffer` (`STAGE_KIND_OUTERLAB`) for a `Ring71 OuterLab` (`OLB1`) proof.
pub const OP_INIT_OLAB_STAGE: u8 = 19;
/// Advance zero-alloc `Ring71 OuterLab` verification (`<= 1.4M CU/tx`), marking `PHASE_VERIFIED` on completion.
pub const OP_VERIFY_OLAB_CRANK: u8 = 20;

/// `OP_INIT_MMR` data: `opcode || namespace || pinned_vk_digest`. The signer of the instruction
/// becomes the accumulator's authority (see [`mmr_seeds`]).
pub fn init_mmr_ix_data(namespace: &[u8; 32], pinned_vk_digest: &[u8; 32]) -> [u8; 65] {
    let mut out = [0u8; 65];
    out[0] = OP_INIT_MMR;
    out[1..33].copy_from_slice(namespace);
    out[33..].copy_from_slice(pinned_vk_digest);
    out
}

/// `OP_CLOSE_VK` data; accounts `[writer (signer, mut, rent recipient), vk_pda (mut)]`.
pub const fn close_vk_ix_data() -> [u8; 1] {
    [OP_CLOSE_VK]
}

/// `OP_CLOSE_MMR` data; accounts `[authority (signer), mmr_pda (mut), recipient (mut)]`.
pub const fn close_mmr_ix_data() -> [u8; 1] {
    [OP_CLOSE_MMR]
}

/// Seeds of the canonical `StatementMmrAccumulator` PDA:
/// `[MMR_SEED, authority, namespace, pinned_vk_digest]`. The authority is part of the address, so
/// no one can create an accumulator that another key's consumers pin and later close it under them.
pub fn mmr_seeds<'a>(
    authority: &'a [u8; 32],
    namespace: &'a [u8; 32],
    pinned_vk_digest: &'a [u8; 32],
) -> [&'a [u8]; 4] {
    [MMR_SEED, authority, namespace, pinned_vk_digest]
}

/// Legacy / v0 Solana transaction serialized packet ceiling (`PACKET_DATA_SIZE = 1,232 B`).
pub const SOLANA_LEGACY_TX_MAX_BYTES: usize = 1_232;
/// Solana SIMD-0385 v1 transaction serialized packet ceiling (`4,096 B`).
pub const SOLANA_V1_TX_MAX_BYTES: usize = 4_096;

/// Maximum chunk size per `OP_WRITE_VK` / `OP_WRITE_STAGE` transaction under legacy / v0
/// `1,232 B` MTU (`PACKET_DATA_SIZE`).
pub const MAX_CHUNK_LEGACY: usize = 920;

/// Maximum chunk size per `OP_WRITE_VK` / `OP_WRITE_STAGE` transaction under Solana SIMD-0385
/// `4,096 B` v1 transactions (`4.13x` fewer upload transactions than legacy `920 B` MTU).
pub const MAX_CHUNK_V1: usize = 3_800;

/// Maximum accepted chunk size per `OP_WRITE_VK` / `OP_WRITE_STAGE` instruction (`MAX_CHUNK_V1`).
/// Both legacy `<= 920 B` chunks and v1 `<= 3,800 B` chunks are accepted on-chain.
pub const MAX_CHUNK: usize = MAX_CHUNK_V1;

/// Select the canonical upload chunk size for Solana v1 (`3,800 B`) vs legacy/v0 (`920 B`) callers.
#[inline]
pub const fn max_chunk_for_v1(use_v1: bool) -> usize {
    if use_v1 {
        MAX_CHUNK_V1
    } else {
        MAX_CHUNK_LEGACY
    }
}

/// Maximum single-instruction account growth permitted by Solana runtime.
pub const MAX_RESIZE_STEP: usize = 10_240;

/// Maximum supported VK payload size (`4 MiB`, covering `DRGPOOL5` depth-12 `2.6 MiB` `WPRG` and
/// spine-outbox VKs cleanly under Solana's `10 MiB` PDA cap).
pub const MAX_VK_BYTES: usize = 4_194_304;

/// Terms `OP_FREEZE_VK` validates per call. A VK with at most this many terms freezes in one
/// call; a larger one takes one call per chunk and a last call that hashes it.
pub const FREEZE_VK_TERM_CHUNK: usize = 65_536;

/// Maximum supported `Everyday80` proof payload size (`640 KiB`). The compile-time bound below
/// includes maximum public I/O, outer/inner sumchecks, ShoutRead GKR, all openings, and the
/// conservative `queries * tree_height` Merkle-sibling ceiling at `m = 16` (`word_vars = 14`).
pub const MAX_PROOF_BYTES: usize = 655_360;

/// Maximum supported `Standard128` proof payload size (`1.5 MiB`, covering `m = 16`, `Ext5 = 40 B`,
/// `48 B` digests, `307` queries, and conservative worst-case Merkle sibling count).
pub const MAX_PROOF_BYTES_S128: usize = 1_572_864;

const fn conservative_proof_bytes_upper_bound() -> usize {
    let p = match BaseFoldParams::everyday80(14) {
        Some(p) => p,
        None => panic!("Everyday80 m=16 parameters must exist"),
    };
    let q = MAX_QUERIES;
    let ext = EXT3_BYTES;
    let dig = DIGEST32_BYTES;
    let header_and_pub = 44 + MAX_BATCH_COUNT * (2 + 10 * 64);
    let outer_vars = 6 + MAX_ROW_VARS + MAX_LOG_BATCH + 1;
    let outer = outer_vars * 3 * ext + 3 * ext;
    let shout_rvars = MAX_SHOUT_READS.trailing_zeros() as usize + MAX_LOG_BATCH;
    let shout_depth = MAX_SHOUT_LOG_T;
    let shout_gkr_rounds = shout_depth * (2 * shout_rvars + shout_depth - 1) / 2;
    let shout = 2 * ext
        + MAX_SHOUT_LOG_T * 2 * ext
        + shout_gkr_rounds * 3 * ext
        + shout_depth * 2 * ext;
    let inner = (6 + p.word_vars + 1) * 2 * ext + 3 * ext;
    let ring_switch_and_mask = 64 * ext + ext;
    let basefold = p.total_folds() * 2 * ext
        + (p.num_trees - 1) * dig
        + (1usize << p.final_vars) * ext
        + 8;
    let stage0_height = p.d0() - p.fold_schedule[0];
    let stage0 = q * (2 * 8 + 2 * ext + STAGE0_SALT_BYTES + stage0_height * dig);

    let mut inner_openings = 0usize;
    let mut domain_vars = p.d0() - p.fold_schedule[0];
    let mut tree = 1usize;
    while tree < p.num_trees {
        let height = domain_vars - 2;
        inner_openings += q * (3 * ext + height * dig);
        if tree + 1 < p.num_trees {
            domain_vars -= p.fold_schedule[tree];
        }
        tree += 1;
    }
    header_and_pub + outer + shout + inner + ring_switch_and_mask + basefold + stage0 + inner_openings
}

const fn conservative_proof_bytes_upper_bound_s128() -> usize {
    let p = match BaseFoldParams::standard128(14) {
        Some(p) => p,
        None => panic!("Standard128 m=16 parameters must exist"),
    };
    let q = MAX_QUERIES_S128;
    let ext = EXT5_BYTES;
    let dig = DIGEST48_BYTES;
    let header_and_pub = 60 + MAX_BATCH_COUNT * (2 + 10 * 64);
    let outer_vars = 6 + MAX_ROW_VARS + MAX_LOG_BATCH + 1;
    let outer = outer_vars * 3 * ext + 3 * ext;
    let shout_rvars = MAX_SHOUT_READS.trailing_zeros() as usize + MAX_LOG_BATCH;
    let shout_depth = MAX_SHOUT_LOG_T;
    let shout_gkr_rounds = shout_depth * (2 * shout_rvars + shout_depth - 1) / 2;
    let shout = 2 * ext
        + MAX_SHOUT_LOG_T * 2 * ext
        + shout_gkr_rounds * 3 * ext
        + shout_depth * 2 * ext;
    let inner = (6 + p.word_vars + 1) * 2 * ext + 3 * ext;
    let ring_switch_and_mask = 64 * ext + ext;
    let basefold = p.total_folds() * 2 * ext
        + (p.num_trees - 1) * dig
        + (1usize << p.final_vars) * ext
        + 8;
    let stage0_height = p.d0() - p.fold_schedule[0];
    let stage0 = q * (2 * 8 + 2 * ext + STAGE0_SALT_BYTES_S128 + stage0_height * dig);

    let mut inner_openings = 0usize;
    let mut domain_vars = p.d0() - p.fold_schedule[0];
    let mut tree = 1usize;
    while tree < p.num_trees {
        let height = domain_vars - 2;
        inner_openings += q * (3 * ext + height * dig);
        if tree + 1 < p.num_trees {
            domain_vars -= p.fold_schedule[tree];
        }
        tree += 1;
    }
    header_and_pub + outer + shout + inner + ring_switch_and_mask + basefold + stage0 + inner_openings
}

/// Maximum supported batch size `B = 2^{log_b}` (`log_b in 0..=3`, `B in {1, 2, 4, 8}`).
pub const MAX_LOG_BATCH: usize = 3;
pub const MAX_BATCH_COUNT: usize = 1usize << MAX_LOG_BATCH;

/// Account lifecycle phases.
pub const PHASE_WRITING: u8 = 0;
pub const PHASE_FROZEN: u8 = 1;
pub const PHASE_VERIFYING: u8 = 2;
pub const PHASE_VERIFIED: u8 = 3;

/// `WprgVk` PDA fixed header layout:
/// `magic[8] | writer[32] | vk_digest[32] | phase[1] | checked_terms[3] | total_len[4] | written[4] = 84 B`
/// followed by `total_len` bytes of `[wprg_len: u32][wprg_bytes][shout_spec_bytes]`.
/// `checked_terms` (24-bit LE) counts the terms `OP_FREEZE_VK` has validated so far.
pub const VK_WRITER: usize = 8;
pub const VK_DIGEST: usize = VK_WRITER + 32;
pub const VK_PHASE: usize = VK_DIGEST + 32;
pub const VK_CHECKED_TERMS: usize = VK_PHASE + 1;
pub const VK_TOTAL_LEN: usize = VK_PHASE + 4;
pub const VK_WRITTEN: usize = VK_TOTAL_LEN + 4;
pub const VK_HEADER_BYTES: usize = VK_WRITTEN + 4;

/// Canonical `80 B` `VerifiedProofReceipt` emitted via `sol_set_return_data`:
/// `magic[8]="PQVERF02" | vk_digest[32] | statements_root[32] | batch_count[2] | security_tier[1] | reserved[1] | proof_len[4] = 80 B`.
pub const RECEIPT_VK_DIGEST: usize = 8;
pub const RECEIPT_STATEMENTS_ROOT: usize = RECEIPT_VK_DIGEST + 32;
pub const RECEIPT_BATCH_COUNT: usize = RECEIPT_STATEMENTS_ROOT + 32;
pub const RECEIPT_TIER: usize = RECEIPT_BATCH_COUNT + 2;
pub const RECEIPT_RESERVED: usize = RECEIPT_TIER + 1;
pub const RECEIPT_PROOF_LEN: usize = RECEIPT_RESERVED + 1;
pub const RECEIPT_BYTES: usize = RECEIPT_PROOF_LEN + 4;

/// Fixed-size `1,680 B` `StatementMmrAccumulator` PDA layout (`O(1)` rent forever for up to `2^32` statements):
/// `magic[8]="PQMMRA02" | authority[32] | namespace[32] | pinned_vk_digest[32] | leaf_count[8]
///  | mmr_root[32] | peaks[32 * 32] | recent_ring[16 * 32] = 1,680 B`.
/// The canonical PDA is [`mmr_seeds`]`(authority, namespace, pinned_vk_digest)`; the pin is
/// nonzero and only statements verified under that VK may append. Open namespaces are rejected
/// at initialization. Only `authority` may close the accumulator (`OP_CLOSE_MMR`).
pub const MMR_MAX_PEAKS: usize = 32;
pub const MMR_RECENT_RING_LEN: usize = 16;
pub const MMR_AUTHORITY: usize = 8;
pub const MMR_NAMESPACE: usize = MMR_AUTHORITY + 32;
pub const MMR_PINNED_VK_DIGEST: usize = MMR_NAMESPACE + 32;
pub const MMR_LEAF_COUNT: usize = MMR_PINNED_VK_DIGEST + 32;
pub const MMR_ROOT: usize = MMR_LEAF_COUNT + 8;
pub const MMR_PEAKS: usize = MMR_ROOT + 32;
pub const MMR_RECENT_RING: usize = MMR_PEAKS + MMR_MAX_PEAKS * 32;
pub const MMR_BYTES: usize = MMR_RECENT_RING + MMR_RECENT_RING_LEN * 32;

/// `StageBuffer` PDA layout:
/// * `[0..STAGE_STATE_OFF]`: fixed metadata header (`168 B`)
/// * `[STAGE_STATE_OFF..STAGE_SCRATCH_OFF]`: persistent verifier crank state (`2,432 B`)
/// * `[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF]`: shared zero-alloc scratch workspace (`28,672 B`)
/// * `[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + proof_len]`: immutable frozen proof bytes.
/// * `[STAGE_PAYLOAD_OFF + proof_len..][..tail_len]`: scratch tail, present only for a circuit
///   above `2^9` words or rows (`WprgView::scratch_tail_bytes`): its row and word `eq` tables and
///   weight buckets.
pub const STAGE_WRITER: usize = 8;
pub const STAGE_VK_KEY: usize = STAGE_WRITER + 32;
pub const STAGE_VK_DIGEST: usize = STAGE_VK_KEY + 32;
pub const STAGE_STATEMENTS_ROOT: usize = STAGE_VK_DIGEST + 32;
pub const STAGE_TIER: usize = STAGE_STATEMENTS_ROOT + 32;
pub const STAGE_PHASE: usize = STAGE_TIER + 1;
pub const STAGE_CRANK_STEP: usize = STAGE_PHASE + 1;
pub const STAGE_TREE_CURSOR: usize = STAGE_CRANK_STEP + 1;
pub const STAGE_PROOF_LEN: usize = STAGE_TREE_CURSOR + 1;
pub const STAGE_WRITTEN: usize = STAGE_PROOF_LEN + 4;
pub const STAGE_ROW_CURSOR: usize = STAGE_WRITTEN + 4;
pub const STAGE_PROOF_CURSOR: usize = STAGE_ROW_CURSOR + 4;
pub const STAGE_ACTIVE_COUNT: usize = STAGE_PROOF_CURSOR + 4;
pub const STAGE_BATCH_COUNT: usize = STAGE_ACTIVE_COUNT + 2;
pub const STAGE_RESERVED: usize = STAGE_BATCH_COUNT + 2;
/// Scratch tail length in bytes (`u32`), fixed at `OP_INIT_STAGE` from the frozen VK.
pub const STAGE_TAIL_LEN: usize = STAGE_RESERVED;
/// Merkle levels already climbed in the tree being verified (`u8`).
pub const STAGE_MERKLE_LVL: usize = STAGE_TAIL_LEN + 4;
/// Nodes at the current level of the tree being verified (`u16`); `0` before its leaves are hashed.
pub const STAGE_MERKLE_COUNT: usize = STAGE_MERKLE_LVL + 1;
/// Verifier backend tag inside the fixed `168 B` `StageBuffer` header (`0` = `SolanaKeccakSlab`,
/// `1` = `TTRP-PikkuFold`, `2` = `Ring71 OuterLab`).
pub const STAGE_KIND: usize = STAGE_MERKLE_COUNT + 2;
pub const STAGE_KIND_SLAB: u8 = 0;
pub const STAGE_KIND_PIKKUFOLD: u8 = 1;
pub const STAGE_KIND_OUTERLAB: u8 = 2;
pub const STAGE_STATE_OFF: usize = 168;
/// Persistent crank state for `Everyday80` (`2,496 B`). `STAGE_PAYLOAD_OFF` stays `31_272 B`.
pub const STAGE_STATE_BYTES: usize = 2_496;
pub const STAGE_SCRATCH_OFF: usize = STAGE_STATE_OFF + STAGE_STATE_BYTES;
pub const STAGE_SCRATCH_BYTES: usize = 28_608;
pub const STAGE_PAYLOAD_OFF: usize = STAGE_SCRATCH_OFF + STAGE_SCRATCH_BYTES;

/// Persistent crank state and scratch workspace for `Standard128` (`Ext5 = 40 B`, `48 B` digests,
/// `307` queries). Fixed `168 B` header (including `STAGE_TIER = 136`, `STAGE_PHASE = 137`) is
/// identical across both tiers.
pub const STAGE_STATE_BYTES_S128: usize = 4_096;
pub const STAGE_SCRATCH_OFF_S128: usize = STAGE_STATE_OFF + STAGE_STATE_BYTES_S128;
pub const STAGE_SCRATCH_BYTES_S128: usize = 56_320;
pub const STAGE_PAYLOAD_OFF_S128: usize = STAGE_SCRATCH_OFF_S128 + STAGE_SCRATCH_BYTES_S128;

/// Payload byte offset inside `StageBuffer` for `tier` (`31_272` for `Everyday80`, `60_584` for `Standard128`).
#[inline]
pub const fn stage_payload_off_for_tier(tier: u8) -> Option<usize> {
    match tier {
        TIER_EVERYDAY80 => Some(STAGE_PAYLOAD_OFF),
        TIER_STANDARD128 => Some(STAGE_PAYLOAD_OFF_S128),
        _ => None,
    }
}

/// Scratch workspace byte offset inside `StageBuffer` for `tier`.
#[inline]
pub const fn stage_scratch_off_for_tier(tier: u8) -> Option<usize> {
    match tier {
        TIER_EVERYDAY80 => Some(STAGE_SCRATCH_OFF),
        TIER_STANDARD128 => Some(STAGE_SCRATCH_OFF_S128),
        _ => None,
    }
}

/// Maximum accepted proof byte length for `tier`.
#[inline]
pub const fn max_proof_bytes_for_tier(tier: u8) -> Option<usize> {
    match tier {
        TIER_EVERYDAY80 => Some(MAX_PROOF_BYTES),
        TIER_STANDARD128 => Some(MAX_PROOF_BYTES_S128),
        _ => None,
    }
}

/// Custom program error codes.
pub const ERR_INVALID_VK: u32 = 1;
pub const ERR_FROZEN: u32 = 2;
pub const ERR_NOT_FROZEN: u32 = 3;
pub const ERR_INCOMPLETE_UPLOAD: u32 = 4;
pub const ERR_PROOF_FORMAT: u32 = 5;
pub const ERR_PUBLIC_IO_MISMATCH: u32 = 6;
pub const ERR_OUTER_SUMCHECK: u32 = 7;
pub const ERR_SHOUT_SUMCHECK: u32 = 8;
pub const ERR_INNER_SUMCHECK: u32 = 9;
pub const ERR_RING_SWITCH: u32 = 10;
pub const ERR_BASEFOLD_SUMCHECK: u32 = 11;
pub const ERR_POW_FAILED: u32 = 12;
pub const ERR_MERKLE_FAILED: u32 = 13;
pub const ERR_FINAL_POLY_FAILED: u32 = 14;
pub const ERR_NOT_VERIFIED: u32 = 15;
pub const ERR_VK_MISMATCH: u32 = 16;
pub const ERR_INVALID_MMR: u32 = 17;
pub const ERR_MMR_INCLUSION: u32 = 18;
/// Proof or receipt security tier is strictly below the consumer's minimum required tier
/// (e.g., an `Everyday80` receipt offered to a `Standard128`-only vault).
pub const ERR_TIER_DOWNGRADE: u32 = 19;

/// Validate an `80 B` `PQVERF02` `VerifiedProofReceipt` against `(expected_vk_digest,
/// expected_statements_root, expected_batch_count)` and enforce `actual_tier >= min_tier`,
/// refusing any `Everyday80 -> Standard128` downgrade with [`ERR_TIER_DOWNGRADE`].
pub fn check_receipt_min_tier(
    receipt: &[u8],
    expected_vk_digest: &Digest,
    expected_statements_root: &Digest,
    expected_batch_count: u16,
    min_tier: SolanaSecurityTier,
) -> Result<SolanaSecurityTier, u32> {
    if receipt.len() != RECEIPT_BYTES
        || &receipt[0..8] != RECEIPT_MAGIC
        || receipt[RECEIPT_RESERVED] != 0
    {
        return Err(ERR_PROOF_FORMAT);
    }
    if &receipt[RECEIPT_VK_DIGEST..RECEIPT_STATEMENTS_ROOT] != expected_vk_digest {
        return Err(ERR_VK_MISMATCH);
    }
    let batch_count = u16::from_le_bytes([
        receipt[RECEIPT_BATCH_COUNT],
        receipt[RECEIPT_BATCH_COUNT + 1],
    ]);
    if batch_count != expected_batch_count
        || &receipt[RECEIPT_STATEMENTS_ROOT..RECEIPT_BATCH_COUNT] != expected_statements_root
    {
        return Err(ERR_PUBLIC_IO_MISMATCH);
    }
    let actual_tier = SolanaSecurityTier::from_tag(receipt[RECEIPT_TIER]).ok_or(ERR_PROOF_FORMAT)?;
    if !actual_tier.satisfies(min_tier) {
        return Err(ERR_TIER_DOWNGRADE);
    }
    Ok(actual_tier)
}

const _: () = {
    assert!(VK_HEADER_BYTES == 84);
    assert!(RECEIPT_BYTES == 80);
    assert!(MMR_BYTES == 1_680);
    assert!(conservative_proof_bytes_upper_bound() <= MAX_PROOF_BYTES);
    assert!(conservative_proof_bytes_upper_bound_s128() <= MAX_PROOF_BYTES_S128);
    assert!(STAGE_KIND + 1 <= STAGE_STATE_OFF);
    assert!(STAGE_PAYLOAD_OFF == 31_272);
    assert!(STAGE_PAYLOAD_OFF_S128 == 168 + 4_096 + 56_320);
};
