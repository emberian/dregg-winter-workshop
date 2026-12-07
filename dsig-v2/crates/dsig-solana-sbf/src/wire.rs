//! Wire format, PDA layouts, opcodes, and error codes for `dsig-solana-sbf`.

/// PDA seed prefixes.
pub const VK_SEED: &[u8] = b"pq-wprg-vk";
pub const STAGE_SEED: &[u8] = b"pq-zk-stage";
pub const ATTEST_SEED: &[u8] = b"pq-zk-attest";

/// Account magic headers (8 bytes each).
pub const VK_MAGIC: &[u8; 8] = b"WPRGVK01";
pub const STAGE_MAGIC: &[u8; 8] = b"PQSLAB01";
pub const ATTEST_MAGIC: &[u8; 8] = b"PQATTS01";

/// Instruction opcodes.
pub const OP_INIT_VK: u8 = 0;
pub const OP_WRITE_VK: u8 = 1;
pub const OP_FREEZE_VK: u8 = 2;
pub const OP_INIT_STAGE: u8 = 3;
pub const OP_WRITE_STAGE: u8 = 4;
pub const OP_FREEZE_STAGE: u8 = 5;
pub const OP_VERIFY_CRANK: u8 = 6;
pub const OP_FINALIZE_AND_CLOSE: u8 = 7;
pub const OP_CLOSE_STAGE: u8 = 8;

/// Maximum chunk size per `OP_WRITE_VK` / `OP_WRITE_STAGE` transaction (fits cleanly within 1,232 B MTU).
pub const MAX_CHUNK: usize = 920;

/// Maximum single-instruction account growth permitted by Solana runtime.
pub const MAX_RESIZE_STEP: usize = 10_240;

/// Maximum supported VK payload size (`64 KiB`).
pub const MAX_VK_BYTES: usize = 65_536;

/// Maximum supported proof payload size (`128 KiB`).
pub const MAX_PROOF_BYTES: usize = 131_072;

/// Account lifecycle phases.
pub const PHASE_WRITING: u8 = 0;
pub const PHASE_FROZEN: u8 = 1;
pub const PHASE_VERIFYING: u8 = 2;
pub const PHASE_VERIFIED: u8 = 3;

/// `WprgVk` PDA fixed header layout:
/// `magic[8] | writer[32] | vk_digest[32] | phase[1] | reserved[3] | total_len[4] | written[4] = 84 B`
/// followed by `total_len` bytes of `[wprg_len: u32][wprg_bytes][shout_spec_bytes]`.
pub const VK_WRITER: usize = 8;
pub const VK_DIGEST: usize = VK_WRITER + 32;
pub const VK_PHASE: usize = VK_DIGEST + 32;
pub const VK_TOTAL_LEN: usize = VK_PHASE + 4;
pub const VK_WRITTEN: usize = VK_TOTAL_LEN + 4;
pub const VK_HEADER_BYTES: usize = VK_WRITTEN + 4;

/// `StatementAttestation` PDA fixed layout:
/// `magic[8] | vk_digest[32] | pub_io_digest[32] | security_tier[1] | reserved[3] | proof_len[4] | verified_slot[8] = 88 B`.
pub const ATTEST_VK_DIGEST: usize = 8;
pub const ATTEST_PUB_DIGEST: usize = ATTEST_VK_DIGEST + 32;
pub const ATTEST_TIER: usize = ATTEST_PUB_DIGEST + 32;
pub const ATTEST_PROOF_LEN: usize = ATTEST_TIER + 4;
pub const ATTEST_SLOT: usize = ATTEST_PROOF_LEN + 4;
pub const ATTEST_BYTES: usize = ATTEST_SLOT + 8;

/// `StageBuffer` PDA layout:
/// * `[0..STAGE_STATE_OFF]`: fixed metadata header (`168 B`)
/// * `[STAGE_STATE_OFF..STAGE_SCRATCH_OFF]`: persistent verifier crank state (`2,048 B`)
/// * `[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF]`: shared zero-alloc scratch workspace (`28,672 B`)
/// * `[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + proof_len]`: immutable frozen proof bytes.
pub const STAGE_WRITER: usize = 8;
pub const STAGE_VK_KEY: usize = STAGE_WRITER + 32;
pub const STAGE_VK_DIGEST: usize = STAGE_VK_KEY + 32;
pub const STAGE_PUB_DIGEST: usize = STAGE_VK_DIGEST + 32;
pub const STAGE_TIER: usize = STAGE_PUB_DIGEST + 32;
pub const STAGE_PHASE: usize = STAGE_TIER + 1;
pub const STAGE_CRANK_STEP: usize = STAGE_PHASE + 1;
pub const STAGE_TREE_CURSOR: usize = STAGE_CRANK_STEP + 1;
pub const STAGE_PROOF_LEN: usize = STAGE_TREE_CURSOR + 1;
pub const STAGE_WRITTEN: usize = STAGE_PROOF_LEN + 4;
pub const STAGE_ROW_CURSOR: usize = STAGE_WRITTEN + 4;
pub const STAGE_PROOF_CURSOR: usize = STAGE_ROW_CURSOR + 4;
pub const STAGE_ACTIVE_COUNT: usize = STAGE_PROOF_CURSOR + 4;
pub const STAGE_RESERVED: usize = STAGE_ACTIVE_COUNT + 2;
pub const STAGE_STATE_OFF: usize = 168;
pub const STAGE_STATE_BYTES: usize = 2_048;
pub const STAGE_SCRATCH_OFF: usize = STAGE_STATE_OFF + STAGE_STATE_BYTES;
pub const STAGE_SCRATCH_BYTES: usize = 28_672;
pub const STAGE_PAYLOAD_OFF: usize = STAGE_SCRATCH_OFF + STAGE_SCRATCH_BYTES;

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

const _: () = {
    assert!(VK_HEADER_BYTES == 84);
    assert!(ATTEST_BYTES == 88);
    assert!(STAGE_RESERVED <= STAGE_STATE_OFF);
    assert!(STAGE_PAYLOAD_OFF == 168 + 2_048 + 28_672);
};
