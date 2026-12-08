// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `#![no_std]` `DRGPOOL2` anonymous `sol_blake3` Merkle pool (`D = 20`, `1,048,576` leaves), its
//! two-tier root history, the `DRGPVLT4` pool vault with its pinned zero-knowledge spend gate, the
//! `[b"poolnull", pool_id, nullifier]` single-use spend record, and `qsag` `PQVAULT2`
//! `SPEND_ATOMIC_1TX_POOL` (`Ev80-1TX` / `Cat1-1TX`) pool-funding wire helpers.
//!
//! **Root history.** A prover's proof names one pool root, which must still be known when the
//! claim lands. A ring of recent roots alone lets anyone evict that root by depositing as many
//! leaves as the ring holds while the prover works. The pool keeps every root of the last
//! [`RECENT_ROOTS_CAP`] deposits and, in a second ring, the root after every
//! [`CHECKPOINT_INTERVAL`]-th deposit for [`CHECKPOINT_ROOTS_CAP`] checkpoints: a prover whose leaf
//! is under a checkpoint names that root ([`AnonPoolState::checkpoint_root_covering`]), and evicting
//! it takes `64 * 64 = 4,096` full-denomination deposits. A spend proof is staged and cranked
//! on-chain over many transactions, so the checkpoint root is the one to name.
//!
//! **Spend gate.** Nobody vouches for an open. The vault pins one verifier program and the digest
//! of one spend verifying key ([`PoolSpendGate`]), both fixed at `INIT_ANON_POOL`. An open invokes
//! that program's zero-rent finalize on a verified proof stage and reads back its `80 B`
//! `PQVERF02` receipt; [`check_spend_receipt`] accepts it only if it comes from the pinned
//! program, names the pinned key, and its statement is exactly this claim's public words
//! ([`PoolOpenClaim::spend_statements_root`]): the pool root, the nullifier, and a digest binding
//! the settlement program and every other claim field. The finalize closes the stage, so a
//! receipt authorizes one open.
//!
//! **Tree kinds.** A pool account is one of two trees, told apart by its discriminator
//! ([`PoolTree`]). `DRGPOOL4` is the 4-ary `TurboSHAKE256` tree of [`crate::pool_spend`]: the one
//! the pool-spend circuit proves membership in, and the only kind the settlement program creates.
//! `DRGPOOL2` is the binary `sol_blake3` tree of the `DRGDEL02` delegation statements; no spend
//! circuit exists for it, so the program does not create one.
//!
//! The binary tree's hash operations accept an injectable [`Blake3PairFn`] so Solana SBF programs call native
//! `sol_blake3::hashv(&[left, right])` directly while host and `#![no_std]` callers use the
//! built-in bit-identical single-chunk root BLAKE3 compression [`blake3_compress_pair`], and
//! empty-subtree roots are precomputed at compile time in [`ANON_POOL_ZERO_HASHES`].

#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(feature = "alloc")]
use alloc::collections::BTreeMap;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

#[cfg(not(target_os = "solana"))]
use dsig_field::keccak::keccak256;

use crate::pool_spend::{quad_node_hash, POOL_QUAD_DEPTH, POOL_QUAD_ZERO_HASHES};
use crate::tab_escrow::PoolTabTerms;

/// Two-input 64-byte BLAKE3 compression (`BLAKE3(left || right)`), matching Solana
/// `sol_blake3::hashv(&[left, right])` and `panzk-passkey`'s in-circuit BLAKE3 gadget.
pub type Blake3PairFn = fn(&[u8; 32], &[u8; 32]) -> [u8; 32];

/// Account discriminator for [`AnonPoolState`] (`8` bytes).
pub const POOL_DISC: [u8; 8] = *b"DRGPOOL2";
/// Account discriminator for an [`AnonPoolState`] over the 4-ary `TurboSHAKE256` tree (`8` bytes).
pub const POOL_QUAD_DISC: [u8; 8] = *b"DRGPOOL4";
/// Account discriminator for [`PoolVaultState`] (`8` bytes).
pub const POOL_VAULT_DISC: [u8; 8] = *b"DRGPVLT4";
/// Account discriminator for [`PoolNullifierRecord`] (`8` bytes).
pub const POOL_NULLIFIER_DISC: [u8; 8] = *b"DRGPNUL1";

/// PDA seed prefix for an anonymous pool account: `[SEED_ANON_POOL, pool_id]`.
pub const SEED_ANON_POOL: &[u8] = b"anonpool";
/// PDA seed prefix for an anonymous pool SOL vault account: `[SEED_ANON_POOL_VAULT, pool_id]`.
pub const SEED_ANON_POOL_VAULT: &[u8] = b"anonpool_vault";
/// PDA seed prefix for a pool-scoped spent nullifier guard:
/// `[SEED_POOL_NULLIFIER, pool_id, nullifier]`.
pub const SEED_POOL_NULLIFIER: &[u8] = b"poolnull";

/// `DEPOSIT_ANON_POOL_LEAF` funding mode: direct signer System Program lamport transfer.
pub const DEPOSIT_MODE_DIRECT_SIGNER: u8 = 0;
/// `DEPOSIT_ANON_POOL_LEAF` funding mode: atomic co-execution with immediately preceding
/// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX_POOL` instruction in the same Solana transaction.
pub const DEPOSIT_MODE_QSAG_ATOMIC_1TX: u8 = 1;

/// `qsag` `PQVAULT2` account discriminator (`8` bytes).
pub const QSAG_VAULT_MAGIC: [u8; 8] = *b"PQVAULT2";
/// Byte offset of vault profile tag inside a `qsag` `PQVAULT2` account.
pub const QSAG_VAULT_PROFILE_OFFSET: usize = 8;
/// Exact byte length of a `qsag` `PQVAULT2` account (`360 B`).
pub const QSAG_VAULT_BYTES: usize = 360;

/// Domain tag for deriving the canonical single-spend `ticket_nonce` for a pool (`pool_id`).
pub const POOL_SPEND_NONCE_DOMAIN: &[u8] = b"DRGDEL02/SPEND-TICKET/v1";
/// Domain tag for deriving per-channel re-delegation `ticket_nonce` values (disjoint from spend).
pub const POOL_REDELEGATE_NONCE_DOMAIN: &[u8] = b"DRGDEL02/REDELEGATE/v1";

/// Production anonymous Merkle pool depth (`2^20 = 1,048,576` leaves).
pub const ANON_POOL_DEPTH: usize = 20;
/// Fast rolling anonymous Merkle pool depth (`2^10 = 1,024` leaves).
pub const ANON_POOL_FAST_DEPTH: usize = 10;
/// Fast-ring capacity: the roots after each of the last `223` deposits and the one before them.
pub const RECENT_ROOTS_CAP: usize = 224;
/// Fast-ring capacity of a 4-ary pool: its frontier holds three siblings per level, and the
/// account keeps the binary pool's length.
pub const QUAD_RECENT_ROOTS_CAP: usize = 214;
/// Checkpoint-ring capacity: the roots after the last `64` deposits whose count is a multiple of
/// [`CHECKPOINT_INTERVAL`].
pub const CHECKPOINT_ROOTS_CAP: usize = 64;
/// Deposits between checkpoint roots.
pub const CHECKPOINT_INTERVAL: u32 = 64;
/// Canonical [`PoolOpenClaim::to_bytes`] length (`201 B`).
pub const POOL_OPEN_CLAIM_BYTES: usize = 32 + 1 + 32 + 32 + 32 + 32 + 32 + 8;

/// Domain prefix of [`PoolOpenClaim::spend_binding`].
pub const POOL_SPEND_BINDING_DOMAIN: &[u8; 20] = b"DRGPOOL2/ZK_SPEND/v1";
/// Public words of the pool-spend statement: words `0..4` the pool root, `4..8` the nullifier,
/// `8..12` the [`PoolOpenClaim::spend_binding`], each 32-byte value as four little-endian `u64`s.
/// The pinned spend circuit keeps these as its first twelve input words.
pub const POOL_SPEND_PUB_WORDS: usize = 12;
/// Canonical public-I/O block of the statement: `count_le16 || (word_index_le16 || value_le64) * 12`.
pub const POOL_SPEND_PUB_IO_BYTES: usize = 2 + 10 * POOL_SPEND_PUB_WORDS;

/// Magic of the verifier's `80 B` verified-proof receipt (`dsig_solana_sbf::wire::RECEIPT_MAGIC`).
pub const ZK_RECEIPT_MAGIC: [u8; 8] = *b"PQVERF02";
/// Receipt layout (`dsig_solana_sbf::wire`):
/// `magic(8) || vk_digest(32) || statements_root(32) || batch_count_le16 || tier(1) || reserved(1) || proof_len_le32`.
pub const ZK_RECEIPT_BYTES: usize = 80;
/// The verifier's only security tier (`dsig_solana_sbf::pcs::TIER_EVERYDAY80`).
pub const ZK_RECEIPT_TIER: u8 = 1;
/// The verifier's zero-rent finalize opcode (`dsig_solana_sbf::wire::OP_FINALIZE_EPHEMERAL_CLOSE`):
/// accounts `[writer (signer, w), stage (w)]`, empty body; closes the verified stage to `writer`
/// and returns the receipt.
pub const ZK_OP_FINALIZE_EPHEMERAL_CLOSE: u8 = 7;

/// The verifier program's remaining interface a spender drives to stage and verify a proof:
/// PDA seeds, opcodes, the largest upload chunk, and the account offsets a client reads.
pub const ZK_VK_SEED: &[u8] = b"pq-wprg-vk";
pub const ZK_STAGE_SEED: &[u8] = b"pq-zk-stage";
pub const ZK_OP_INIT_VK: u8 = 0;
pub const ZK_OP_WRITE_VK: u8 = 1;
pub const ZK_OP_FREEZE_VK: u8 = 2;
pub const ZK_OP_INIT_STAGE: u8 = 3;
pub const ZK_OP_WRITE_STAGE: u8 = 4;
pub const ZK_OP_FREEZE_STAGE: u8 = 5;
pub const ZK_OP_VERIFY_CRANK: u8 = 6;
pub const ZK_OP_CLOSE_STAGE: u8 = 8;
/// Largest payload of one `ZK_OP_WRITE_VK` / `ZK_OP_WRITE_STAGE`.
pub const ZK_MAX_CHUNK: usize = 920;
/// Verifying-key account: digest and phase offsets.
pub const ZK_VK_DIGEST_OFF: usize = 40;
pub const ZK_VK_PHASE_OFF: usize = 72;
/// Proof-stage account: phase offset, and the offset of the proof bytes.
pub const ZK_STAGE_PHASE_OFF: usize = 137;
pub const ZK_STAGE_PAYLOAD_OFF: usize = 31_272;
/// Phase of a frozen verifying key (and of a frozen, not yet verified, stage).
pub const ZK_PHASE_FROZEN: u8 = 1;
/// Phase of a stage whose proof verified.
pub const ZK_PHASE_VERIFIED: u8 = 3;

/// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX_POOL` instruction opcode: an atomic spend whose signed
/// digest ([`qsag_pool_spend_digest_1tx`]) also covers the `(pool_id, id_leaf)` it carries.
pub const QSAG_OP_SPEND_ATOMIC_1TX_POOL: u8 = 6;
/// `qsag` `Ev80-1TX` vault profile ID (`n = 20`, `868 B` signature, `941 B` pool-spend ix data).
pub const QSAG_PROFILE_EV80_1TX: u8 = 1;
/// `qsag` `Cat1-1TX` vault profile ID (`n = 16`, `696 B` signature, `769 B` pool-spend ix data).
pub const QSAG_PROFILE_CAT1_1TX: u8 = 4;
pub const QSAG_EV80_N: usize = 20;
pub const QSAG_CAT1_N: usize = 16;
pub const QSAG_EV80_SIG_BYTES: usize = 868;
pub const QSAG_CAT1_SIG_BYTES: usize = 696;
pub const QSAG_MAX_LEAVES: usize = 1 << 10;
/// Exact `SPEND_ATOMIC_1TX_POOL` instruction length for `Ev80-1TX`:
/// `1 (op) + 64 (pool_id, id_leaf) + 8 (amount) + 868 (sig)`.
pub const QSAG_EV80_SPEND_IX_BYTES: usize = 1 + 64 + 8 + QSAG_EV80_SIG_BYTES;
/// Exact `SPEND_ATOMIC_1TX_POOL` instruction length for `Cat1-1TX`:
/// `1 (op) + 64 (pool_id, id_leaf) + 8 (amount) + 696 (sig)`.
pub const QSAG_CAT1_SPEND_IX_BYTES: usize = 1 + 64 + 8 + QSAG_CAT1_SIG_BYTES;

const QSAG_DOMAIN_TAG: &[u8; 18] = b"QSAG.SOL.DOMAIN.v2";
const QSAG_POOL_SPEND1_TAG: &[u8; 23] = b"QSAG.SOL.POOL.SPEND1.v2";

// ---------------------------------------------------------------------------
// Zero-dependency `#![no_std]` BLAKE3 single-block compression (`0x0b` / `0x1b`)
// ---------------------------------------------------------------------------

const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];
const BLAKE3_MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];
const BLAKE3_ROOT_SINGLE_FLAGS: u32 = 0x0b; // CHUNK_START | CHUNK_END | ROOT
const BLAKE3_KEYED_ROOT_SINGLE_FLAGS: u32 = 0x1b; // CHUNK_START | CHUNK_END | ROOT | KEYED_HASH

#[inline(always)]
const fn blake3_g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

#[inline(always)]
const fn blake3_round_sched(s: &mut [u32; 16], m: &[u32; 16], sched: &[usize; 16]) {
    blake3_g(s, 0, 4, 8, 12, m[sched[0]], m[sched[1]]);
    blake3_g(s, 1, 5, 9, 13, m[sched[2]], m[sched[3]]);
    blake3_g(s, 2, 6, 10, 14, m[sched[4]], m[sched[5]]);
    blake3_g(s, 3, 7, 11, 15, m[sched[6]], m[sched[7]]);
    blake3_g(s, 0, 5, 10, 15, m[sched[8]], m[sched[9]]);
    blake3_g(s, 1, 6, 11, 12, m[sched[10]], m[sched[11]]);
    blake3_g(s, 2, 7, 8, 13, m[sched[12]], m[sched[13]]);
    blake3_g(s, 3, 4, 9, 14, m[sched[14]], m[sched[15]]);
}

#[inline(never)]
const fn blake3_compress_words(
    cv: &[u32; 8],
    m: [u32; 16],
    block_len: u32,
    flags: u32,
) -> [u8; 32] {
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        0,
        0,
        block_len,
        flags,
    ];
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[0]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[1]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[2]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[3]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[4]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[5]);
    blake3_round_sched(&mut s, &m, &BLAKE3_MSG_SCHEDULE[6]);
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 8 {
        let w = (s[i] ^ s[i.wrapping_add(8)]).to_le_bytes();
        let off = i << 2;
        out[off] = w[0];
        out[off.wrapping_add(1)] = w[1];
        out[off.wrapping_add(2)] = w[2];
        out[off.wrapping_add(3)] = w[3];
        i = i.wrapping_add(1);
    }
    out
}

const fn blake3_compress_single_block(cv: &[u32; 8], msg: &[u8], flags: u32) -> [u8; 32] {
    debug_assert!(msg.len() <= 64);
    let mut padded = [0u8; 64];
    let mut i = 0usize;
    while i < msg.len() {
        padded[i] = msg[i];
        i = i.wrapping_add(1);
    }
    let mut m = [0u32; 16];
    i = 0;
    while i < 16 {
        let off = i << 2;
        m[i] = u32::from_le_bytes([
            padded[off],
            padded[off.wrapping_add(1)],
            padded[off.wrapping_add(2)],
            padded[off.wrapping_add(3)],
        ]);
        i = i.wrapping_add(1);
    }
    blake3_compress_words(cv, m, msg.len() as u32, flags)
}

const fn bytes32_to_cv(key: &[u8; 32]) -> [u32; 8] {
    let mut cv = [0u32; 8];
    let mut i = 0usize;
    while i < 8 {
        let off = i << 2;
        cv[i] = u32::from_le_bytes([
            key[off],
            key[off.wrapping_add(1)],
            key[off.wrapping_add(2)],
            key[off.wrapping_add(3)],
        ]);
        i = i.wrapping_add(1);
    }
    cv
}

/// Compile-time precomputed keyed-BLAKE3 chaining value for `POOL_SPEND_NONCE_DOMAIN`,
/// halving runtime BLAKE3 compression cost on SBF during `OPEN_ANON_POOL_TAB`.
const POOL_SPEND_NONCE_CV: [u32; 8] = bytes32_to_cv(&blake3_compress_single_block(
    &BLAKE3_IV,
    POOL_SPEND_NONCE_DOMAIN,
    BLAKE3_ROOT_SINGLE_FLAGS,
));

fn blake3_keyed_short(key: &[u8; 32], msg: &[u8]) -> [u8; 32] {
    let cv = bytes32_to_cv(key);
    blake3_compress_single_block(&cv, msg, BLAKE3_KEYED_ROOT_SINGLE_FLAGS)
}

/// Pure `#![no_std]` single-chunk 64-byte root BLAKE3 compression (`BLAKE3(left || right)`),
/// used exclusively for `sol_blake3`-exact Merkle internal nodes.
pub const fn blake3_compress_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut m = [0u32; 16];
    let mut i = 0usize;
    while i < 8 {
        let off = i << 2;
        m[i] = u32::from_le_bytes([
            left[off],
            left[off.wrapping_add(1)],
            left[off.wrapping_add(2)],
            left[off.wrapping_add(3)],
        ]);
        m[i.wrapping_add(8)] = u32::from_le_bytes([
            right[off],
            right[off.wrapping_add(1)],
            right[off.wrapping_add(2)],
            right[off.wrapping_add(3)],
        ]);
        i = i.wrapping_add(1);
    }
    blake3_compress_words(&BLAKE3_IV, m, 64, BLAKE3_ROOT_SINGLE_FLAGS)
}

/// Canonical `#![no_std]` single-spend `ticket_nonce` for `pool_id`:
/// `BLAKE3_KEYED(BLAKE3("DRGDEL02/SPEND-TICKET/v1"), pool_id || 0^32)`.
///
/// Bit-identical to `panzk_passkey::statement::spend_ticket_nonce`.
pub fn spend_ticket_nonce(pool_id: &[u8; 32]) -> [u8; 32] {
    let mut m = [0u32; 16];
    let mut i = 0usize;
    while i < 8 {
        let off = i << 2;
        m[i] = u32::from_le_bytes([
            pool_id[off],
            pool_id[off.wrapping_add(1)],
            pool_id[off.wrapping_add(2)],
            pool_id[off.wrapping_add(3)],
        ]);
        i = i.wrapping_add(1);
    }
    blake3_compress_words(&POOL_SPEND_NONCE_CV, m, 64, BLAKE3_KEYED_ROOT_SINGLE_FLAGS)
}

/// Canonical `#![no_std]` channel re-delegation `ticket_nonce` for `(pool_id, channel_pda, epoch)`:
/// `BLAKE3_KEYED(BLAKE3("DRGDEL02/REDELEGATE/v1" || pool_id), channel_pda || epoch_le8)`.
///
/// Cryptographically disjoint from [`spend_ticket_nonce`], so a re-delegation proof can never
/// satisfy [`AnonPoolState::verify_open_claim`].
pub fn redelegation_ticket_nonce(
    pool_id: &[u8; 32],
    channel_pda: &[u8; 32],
    epoch: u64,
) -> [u8; 32] {
    let mut key_pre = [0u8; 54]; // 22 + 32
    key_pre[..22].copy_from_slice(POOL_REDELEGATE_NONCE_DOMAIN);
    key_pre[22..54].copy_from_slice(pool_id);
    let key = blake3_compress_single_block(&BLAKE3_IV, &key_pre, BLAKE3_ROOT_SINGLE_FLAGS);
    let mut body = [0u8; 40];
    body[..32].copy_from_slice(channel_pda);
    body[32..40].copy_from_slice(&epoch.to_le_bytes());
    blake3_keyed_short(&key, &body)
}

/// Precompute empty-subtree zero hashes `zeros[0..=ANON_POOL_DEPTH]` where `zeros[0] = [0; 32]`
/// and `zeros[lvl] = H(zeros[lvl - 1], zeros[lvl - 1])`.
pub fn compute_zero_hashes(hash_pair: Blake3PairFn) -> [[u8; 32]; ANON_POOL_DEPTH + 1] {
    let mut zeros = [[0u8; 32]; ANON_POOL_DEPTH + 1];
    for lvl in 1..=ANON_POOL_DEPTH {
        zeros[lvl] = hash_pair(&zeros[lvl - 1], &zeros[lvl - 1]);
    }
    zeros
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[inline]
fn is_zero_32(a: &[u8; 32]) -> bool {
    ct_eq_32(a, &[0u8; 32])
}

/// Errors produced by [`AnonPoolState`] validation and transitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnonPoolError {
    ZeroPoolId,
    PoolIdMismatch,
    InvalidDepth,
    DepthMismatch,
    InvalidDenomination,
    /// Exactly one of `qsag_vault` and `qsag_program` is zero.
    UnpinnedQsagProgram,
    InvalidSpendTicketNonce,
    ZeroLeaf,
    PoolFull,
    UnknownRoot,
    NullifierAlreadySpent,
    ZeroNullifier,
    ZeroChanNym,
    ZeroChannelPda,
    DenominationMismatch,
    AlreadyInitialized,
    /// The operation is for the other tree kind than this pool's.
    TreeKindMismatch,
    /// The vault's verifier program or spend verifying-key digest is zero.
    InvalidSpendGate,
    /// No receipt, or one that is not a well-formed `PQVERF02` receipt set by the pinned verifier
    /// program.
    SpendReceiptMissing,
    /// The receipt is for a verifying key other than the vault's pinned spend key.
    SpendReceiptVkMismatch,
    /// The receipt's statement is not exactly this claim's single pool-spend statement.
    SpendReceiptStatementMismatch,
}

/// Public claim checked when opening an unlinkable payment channel (a `DRGTAB01` `PayWord`
/// escrow) from `DRGPOOL2`. `channel_pda` is the escrow address. The spend proof's statement is
/// `pool_root`, `nullifier` and [`Self::spend_binding`], which covers every field here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolOpenClaim {
    pub pool_id: [u8; 32],
    pub depth: u8,
    pub pool_root: [u8; 32],
    pub ticket_nonce: [u8; 32],
    pub nullifier: [u8; 32],
    pub chan_nym: [u8; 32],
    pub channel_pda: [u8; 32],
    pub amount: u64,
}

impl PoolOpenClaim {
    fn write_bytes(&self, out: &mut [u8]) {
        out[0..32].copy_from_slice(&self.pool_id);
        out[32] = self.depth;
        out[33..65].copy_from_slice(&self.pool_root);
        out[65..97].copy_from_slice(&self.ticket_nonce);
        out[97..129].copy_from_slice(&self.nullifier);
        out[129..161].copy_from_slice(&self.chan_nym);
        out[161..193].copy_from_slice(&self.channel_pda);
        out[193..201].copy_from_slice(&self.amount.to_le_bytes());
    }

    /// Canonical encoding: `pool_id || depth || pool_root || ticket_nonce || nullifier ||
    /// chan_nym || channel_pda || amount_le` (`201 B`).
    pub fn to_bytes(&self) -> [u8; POOL_OPEN_CLAIM_BYTES] {
        let mut out = [0u8; POOL_OPEN_CLAIM_BYTES];
        self.write_bytes(&mut out);
        out
    }

    /// Inverse of [`Self::to_bytes`].
    pub fn from_bytes(b: &[u8; POOL_OPEN_CLAIM_BYTES]) -> Self {
        let a32 = |at: usize| -> [u8; 32] { b[at..at + 32].try_into().expect("32") };
        Self {
            pool_id: a32(0),
            depth: b[32],
            pool_root: a32(33),
            ticket_nonce: a32(65),
            nullifier: a32(97),
            chan_nym: a32(129),
            channel_pda: a32(161),
            amount: u64::from_le_bytes(b[193..201].try_into().expect("8")),
        }
    }

    /// `keccak256(POOL_SPEND_BINDING_DOMAIN || program_id || self.to_bytes())`: binds a spend
    /// proof to the settlement program and to every field of this claim, so a proof for one
    /// escrow, pool, amount or program authorizes no other.
    pub fn spend_binding(&self, program_id: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 20 + 32 + POOL_OPEN_CLAIM_BYTES];
        buf[..20].copy_from_slice(POOL_SPEND_BINDING_DOMAIN);
        buf[20..52].copy_from_slice(program_id);
        self.write_bytes(&mut buf[52..]);
        keccak256_hash(&buf)
    }

    /// The statement's [`POOL_SPEND_PUB_WORDS`] public words.
    pub fn spend_public_words(&self, program_id: &[u8; 32]) -> [u64; POOL_SPEND_PUB_WORDS] {
        zk_public_words(&self.pool_root, &self.nullifier, &self.spend_binding(program_id))
    }

    /// The verifier's canonical public-I/O block for [`Self::spend_public_words`].
    pub fn spend_public_io(&self, program_id: &[u8; 32]) -> [u8; POOL_SPEND_PUB_IO_BYTES] {
        zk_public_io(&self.spend_public_words(program_id))
    }

    /// The verifier's statements root of the single-statement batch holding this claim:
    /// `keccak256(1_le16 || keccak256(self.spend_public_io()))`.
    pub fn spend_statements_root(&self, program_id: &[u8; 32]) -> [u8; 32] {
        zk_statements_root(&self.pool_root, &self.nullifier, &self.spend_binding(program_id))
    }
}

/// The [`POOL_SPEND_PUB_WORDS`] public words of a statement over three 32-byte values (a tree
/// root, a nullifier, a binding), each as four little-endian `u64`s. Every circuit with this
/// public layout (pool spends, spine outbox payouts) shares the encoding below.
pub fn zk_public_words(root: &[u8; 32], nullifier: &[u8; 32], binding: &[u8; 32]) -> [u64; POOL_SPEND_PUB_WORDS] {
    let mut out = [0u64; POOL_SPEND_PUB_WORDS];
    for (k, src) in [root, nullifier, binding].into_iter().enumerate() {
        for i in 0..4 {
            out[4 * k + i] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().expect("8"));
        }
    }
    out
}

/// The verifier's canonical public-I/O block for `words`:
/// `count_le16 || (word_index_le16 || value_le64) * 12`.
pub fn zk_public_io(words: &[u64; POOL_SPEND_PUB_WORDS]) -> [u8; POOL_SPEND_PUB_IO_BYTES] {
    let mut out = [0u8; POOL_SPEND_PUB_IO_BYTES];
    out[..2].copy_from_slice(&(POOL_SPEND_PUB_WORDS as u16).to_le_bytes());
    for (i, w) in words.iter().enumerate() {
        let at = 2 + 10 * i;
        out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
        out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// The verifier's statements root of the single-statement batch over [`zk_public_words`]:
/// `keccak256(1_le16 || keccak256(public_io))`.
pub fn zk_statements_root(root: &[u8; 32], nullifier: &[u8; 32], binding: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 2 + 32];
    buf[..2].copy_from_slice(&1u16.to_le_bytes());
    buf[2..].copy_from_slice(&keccak256_hash(&zk_public_io(&zk_public_words(root, nullifier, binding))));
    keccak256_hash(&buf)
}

/// The zero-knowledge spend gate a pool vault pins at `INIT_ANON_POOL`, immutable afterwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolSpendGate {
    /// The proof verifier program whose receipts the pool accepts.
    pub verifier_program: [u8; 32],
    /// The verifier's digest of the frozen pool-spend verifying key.
    pub spend_vk_digest: [u8; 32],
}

impl PoolSpendGate {
    /// Both fields non-zero.
    pub fn validate(&self) -> Result<(), AnonPoolError> {
        if is_zero_32(&self.verifier_program) || is_zero_32(&self.spend_vk_digest) {
            return Err(AnonPoolError::InvalidSpendGate);
        }
        Ok(())
    }
}

/// Accept the return data an open read back after invoking the verifier's finalize:
/// `returning_program` set it, and `receipt` is its bytes.
///
/// It must be a well-formed receipt from `gate.verifier_program`, for `gate.spend_vk_digest`,
/// over one statement at the verifier's tier whose statements root is
/// `claim.spend_statements_root(program_id)`.
pub fn check_spend_receipt(
    gate: &PoolSpendGate,
    claim: &PoolOpenClaim,
    program_id: &[u8; 32],
    returning_program: &[u8; 32],
    receipt: &[u8],
) -> Result<(), AnonPoolError> {
    check_zk_receipt(
        &gate.verifier_program,
        &gate.spend_vk_digest,
        &claim.spend_statements_root(program_id),
        returning_program,
        receipt,
    )
}

/// Accept `receipt`, the return data `returning_program` set after a verifier finalize, as a
/// well-formed receipt from `verifier_program` for a proof under `vk_digest` of one statement
/// at the verifier's tier with statements root `statements_root`.
pub fn check_zk_receipt(
    verifier_program: &[u8; 32],
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    returning_program: &[u8; 32],
    receipt: &[u8],
) -> Result<(), AnonPoolError> {
    if !ct_eq_32(returning_program, verifier_program)
        || receipt.len() != ZK_RECEIPT_BYTES
        || receipt[..8] != ZK_RECEIPT_MAGIC
        || receipt[75] != 0
    {
        return Err(AnonPoolError::SpendReceiptMissing);
    }
    if !ct_eq_32(arr32(receipt, 8), vk_digest) {
        return Err(AnonPoolError::SpendReceiptVkMismatch);
    }
    if receipt[72..74] != 1u16.to_le_bytes()
        || receipt[74] != ZK_RECEIPT_TIER
        || !ct_eq_32(arr32(receipt, 40), statements_root)
    {
        return Err(AnonPoolError::SpendReceiptStatementMismatch);
    }
    Ok(())
}

/// Byte offsets of the packed `DRGPOOL2` account ([`AnonPoolState`]).
/// Ring slots and fill counts derive purely from `NEXT_LEAF_INDEX`.
pub mod pool_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const PAYMENT_MINT: usize = 40; // 32
    pub const DENOMINATION: usize = 72; // 8
    pub const QSAG_VAULT: usize = 80; // 32
    pub const QSAG_PROGRAM: usize = 112; // 32
    pub const DEPTH: usize = 144; // 1
    pub const BUMP: usize = 145; // 1
    pub const NEXT_LEAF_INDEX: usize = 146; // 4
    pub const FRONTIER: usize = 150; // ANON_POOL_DEPTH * 32
    pub const RECENT_ROOTS: usize = FRONTIER + super::ANON_POOL_DEPTH * 32; // RECENT_ROOTS_CAP * 32
    pub const CHECKPOINT_ROOTS: usize = RECENT_ROOTS + super::RECENT_ROOTS_CAP * 32; // CHECKPOINT_ROOTS_CAP * 32
    /// A 4-ary pool's frontier is `POOL_QUAD_DEPTH * 3 * 32` bytes at `FRONTIER`; its fast ring
    /// starts here and ends at `CHECKPOINT_ROOTS`.
    pub const QUAD_RECENT_ROOTS: usize = FRONTIER + super::POOL_QUAD_DEPTH * 96;
}

const _: () = {
    assert!(pool_off::QUAD_RECENT_ROOTS + QUAD_RECENT_ROOTS_CAP * 32 == pool_off::CHECKPOINT_ROOTS);
};

/// The Merkle tree a pool account holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolTree {
    /// Binary `sol_blake3` tree, depth `1..=ANON_POOL_DEPTH` (`DRGPOOL2`).
    Blake3Binary,
    /// 4-ary `TurboSHAKE256` tree, `1..=POOL_QUAD_DEPTH` levels (`DRGPOOL4`).
    TurboShakeQuad,
}

impl PoolTree {
    #[inline]
    const fn disc(self) -> [u8; 8] {
        match self {
            Self::Blake3Binary => POOL_DISC,
            Self::TurboShakeQuad => POOL_QUAD_DISC,
        }
    }

    /// Largest `depth` of this kind.
    #[inline]
    pub const fn max_depth(self) -> usize {
        match self {
            Self::Blake3Binary => ANON_POOL_DEPTH,
            Self::TurboShakeQuad => POOL_QUAD_DEPTH,
        }
    }

    /// Leaves of a tree of this kind with `depth` levels.
    #[inline]
    pub const fn capacity(self, depth: u8) -> u32 {
        match self {
            Self::Blake3Binary => 1u32 << depth,
            Self::TurboShakeQuad => 1u32 << (2 * depth),
        }
    }

    /// Fast root-ring capacity.
    #[inline]
    pub const fn recent_cap(self) -> usize {
        match self {
            Self::Blake3Binary => RECENT_ROOTS_CAP,
            Self::TurboShakeQuad => QUAD_RECENT_ROOTS_CAP,
        }
    }

    #[inline]
    const fn recent_base(self) -> usize {
        match self {
            Self::Blake3Binary => pool_off::RECENT_ROOTS,
            Self::TurboShakeQuad => pool_off::QUAD_RECENT_ROOTS,
        }
    }

    /// Root of the empty tree with `depth` levels.
    #[inline]
    fn empty_root(self, depth: usize) -> &'static [u8; 32] {
        match self {
            Self::Blake3Binary => &ANON_POOL_ZERO_HASHES[depth],
            Self::TurboShakeQuad => &POOL_QUAD_ZERO_HASHES[depth],
        }
    }
}

/// Exact packed `DRGPOOL2` account size (`10,006 B`, under the `10,240 B` one `create_account` CPI
/// may allocate).
pub const ANON_POOL_STATE_LEN: usize = pool_off::CHECKPOINT_ROOTS + CHECKPOINT_ROOTS_CAP * 32;

/// Empty-subtree roots `zeros[0..=ANON_POOL_DEPTH]` of the `sol_blake3` pool tree, evaluated at
/// compile time so an insert spends exactly `depth` hash calls (not `2 * depth`).
pub const ANON_POOL_ZERO_HASHES: [[u8; 32]; ANON_POOL_DEPTH + 1] = {
    let mut zeros = [[0u8; 32]; ANON_POOL_DEPTH + 1];
    let mut lvl = 1;
    while lvl <= ANON_POOL_DEPTH {
        zeros[lvl] = blake3_compress_pair(&zeros[lvl - 1], &zeros[lvl - 1]);
        lvl += 1;
    }
    zeros
};

/// Creation parameters of a `DRGPOOL2` pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolParams {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    /// Fixed deposit and channel-open denomination (prevents deposit/open amount correlation).
    pub denomination: u64,
    /// Authorized `qsag` `PQVAULT2` treasury PDA that funds deposits via `SPEND_ATOMIC_1TX_POOL`
    /// (all-zero: the pool takes no `qsag`-funded deposit).
    pub qsag_vault: [u8; 32],
    /// The `qsag` program that owns `qsag_vault`, the only program whose spend funds a deposit
    /// (all-zero exactly when `qsag_vault` is).
    pub qsag_program: [u8; 32],
    /// Tree depth `D` in `1..=ANON_POOL_DEPTH` (default `20`, fast `10`).
    pub depth: u8,
    pub bump: u8,
}

/// Compact header snapshot of an on-chain `DRGPOOL2` [`AnonPoolState`] (`150 B`, safe on SBF stack).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolHeader {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub qsag_program: [u8; 32],
    pub depth: u8,
    pub bump: u8,
    pub next_leaf_index: u32,
    pub tree: PoolTree,
}

impl AnonPoolHeader {
    #[inline]
    pub const fn capacity(&self) -> u32 {
        self.tree.capacity(self.depth)
    }

    /// Filled fast-ring slots: the empty root and every root since, up to the ring's capacity.
    #[inline]
    pub const fn root_count(&self) -> usize {
        let n = self.next_leaf_index as usize + 1;
        let cap = self.tree.recent_cap();
        if n < cap {
            n
        } else {
            cap
        }
    }

    /// Filled checkpoint-ring slots (`0..=CHECKPOINT_ROOTS_CAP`).
    #[inline]
    pub const fn checkpoint_count(&self) -> usize {
        let c = (self.next_leaf_index / CHECKPOINT_INTERVAL) as usize;
        if c < CHECKPOINT_ROOTS_CAP {
            c
        } else {
            CHECKPOINT_ROOTS_CAP
        }
    }
}

/// Zero-copy view of an on-chain `DRGPOOL2` incremental `sol_blake3` Merkle pool account
/// (`10,006 B`): header, `D`-level left-sibling frontier, `224`-entry fast root ring, and
/// `64`-entry checkpoint root ring (every `64`th deposit, `4,096`-deposit eviction resistance).
///
/// Ring positions and fill counts are derived purely from `next_leaf_index`. Every accessor reads
/// the account bytes in place, so SBF handlers never copy the `9.97 KB` account onto their `4 KiB`
/// stack frame. `D` is `&[u8]` for reads, `&mut [u8]` for inserts, and `Box<[u8]>` on host
/// coordinators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolState<D> {
    data: D,
}

#[inline]
fn arr32(b: &[u8], at: usize) -> &[u8; 32] {
    b[at..at + 32].try_into().unwrap()
}

impl<D: AsRef<[u8]>> AnonPoolState<D> {
    /// The tree kind, read from the discriminator.
    #[inline]
    pub fn tree(&self) -> PoolTree {
        if self.bytes()[pool_off::DISC..pool_off::DISC + 8] == POOL_QUAD_DISC {
            PoolTree::TurboShakeQuad
        } else {
            PoolTree::Blake3Binary
        }
    }

    /// Fast-ring slot of the root after `n` deposits.
    #[inline]
    fn root_slot(&self, n: u32) -> usize {
        n as usize % self.tree().recent_cap()
    }

    /// Checkpoint-ring slot of checkpoint `j >= 1`.
    #[inline]
    const fn checkpoint_slot(j: u32) -> usize {
        (j as usize - 1) % CHECKPOINT_ROOTS_CAP
    }

    /// Validate the header of a packed `DRGPOOL2` buffer and wrap it (no copy, `O(1)` CU).
    ///
    /// Refuses wrong length/discriminator, zero `pool_id`, depth outside the tree kind's range,
    /// zero denomination, and `next_leaf_index` above the capacity. Deliberately skips the `O(LEN)` zero scan of
    /// unwritten ring slots to save SBF CU; off-chain callers requiring canonical zero-fill
    /// verification can use [`Self::load_strict`].
    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != ANON_POOL_STATE_LEN {
            return None;
        }
        let disc = &b[pool_off::DISC..pool_off::DISC + 8];
        let tree = if *disc == POOL_DISC {
            PoolTree::Blake3Binary
        } else if *disc == POOL_QUAD_DISC {
            PoolTree::TurboShakeQuad
        } else {
            return None;
        };
        if is_zero_32(arr32(b, pool_off::POOL_ID)) {
            return None;
        }
        let depth = b[pool_off::DEPTH];
        if depth == 0 || usize::from(depth) > tree.max_depth() {
            return None;
        }
        let s = Self { data };
        if s.denomination() == 0 || s.next_leaf_index() > s.capacity() {
            return None;
        }
        Some(s)
    }

    /// Strict canonical load: [`Self::load`] plus verifying that every ring slot not yet written
    /// is zero (one canonical encoding per pool state).
    pub fn load_strict(data: D) -> Option<Self> {
        let s = Self::load(data)?;
        for i in s.root_count()..s.tree().recent_cap() {
            if !is_zero_32(s.recent_root_at(i)) {
                return None;
            }
        }
        for i in s.checkpoint_count()..CHECKPOINT_ROOTS_CAP {
            if !is_zero_32(s.checkpoint_root_at(i)) {
                return None;
            }
        }
        Some(s)
    }

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    /// Underlying packed `DRGPOOL2` account bytes (`ANON_POOL_STATE_LEN = 10,006 B`).
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    #[inline]
    pub fn pool_id(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::POOL_ID)
    }

    #[inline]
    pub fn payment_mint(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::PAYMENT_MINT)
    }

    #[inline]
    pub fn denomination(&self) -> u64 {
        let b = self.bytes();
        u64::from_le_bytes(
            b[pool_off::DENOMINATION..pool_off::DENOMINATION + 8]
                .try_into()
                .unwrap(),
        )
    }

    #[inline]
    pub fn qsag_vault(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::QSAG_VAULT)
    }

    #[inline]
    pub fn qsag_program(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::QSAG_PROGRAM)
    }

    #[inline]
    pub fn depth(&self) -> u8 {
        self.bytes()[pool_off::DEPTH]
    }

    #[inline]
    pub fn bump(&self) -> u8 {
        self.bytes()[pool_off::BUMP]
    }

    /// Next leaf index to insert (`0..=2^depth`), equal to the number of deposits.
    #[inline]
    pub fn next_leaf_index(&self) -> u32 {
        let b = self.bytes();
        u32::from_le_bytes(
            b[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
                .try_into()
                .unwrap(),
        )
    }

    /// Compact `150 B` header snapshot safe to copy across account borrow boundaries on SBF.
    #[inline]
    pub fn header(&self) -> AnonPoolHeader {
        AnonPoolHeader {
            pool_id: *self.pool_id(),
            payment_mint: *self.payment_mint(),
            denomination: self.denomination(),
            qsag_vault: *self.qsag_vault(),
            qsag_program: *self.qsag_program(),
            depth: self.depth(),
            bump: self.bump(),
            next_leaf_index: self.next_leaf_index(),
            tree: self.tree(),
        }
    }

    /// Maximum leaf capacity (`2^depth`, or `4^depth` for a 4-ary pool).
    #[inline]
    pub fn capacity(&self) -> u32 {
        self.tree().capacity(self.depth())
    }

    /// Filled fast-ring slots (at most the ring's capacity), derived from `next_leaf_index`.
    #[inline]
    pub fn root_count(&self) -> usize {
        let n = self.next_leaf_index() as usize + 1;
        let cap = self.tree().recent_cap();
        if n < cap {
            n
        } else {
            cap
        }
    }

    /// Filled checkpoint-ring slots (`0..=CHECKPOINT_ROOTS_CAP`), derived from `next_leaf_index`.
    #[inline]
    pub fn checkpoint_count(&self) -> usize {
        let c = (self.next_leaf_index() / CHECKPOINT_INTERVAL) as usize;
        if c < CHECKPOINT_ROOTS_CAP {
            c
        } else {
            CHECKPOINT_ROOTS_CAP
        }
    }

    #[inline]
    fn recent_root_at(&self, slot: usize) -> &[u8; 32] {
        arr32(self.bytes(), self.tree().recent_base() + slot * 32)
    }

    #[inline]
    fn checkpoint_root_at(&self, slot: usize) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::CHECKPOINT_ROOTS + slot * 32)
    }

    /// Filled fast-ring roots (`0..self.root_count()`), zero-copy.
    pub fn recent_roots(&self) -> impl Iterator<Item = &[u8; 32]> {
        (0..self.root_count()).map(|i| self.recent_root_at(i))
    }

    /// Filled checkpoint-ring roots (`0..self.checkpoint_count()`), zero-copy.
    pub fn checkpoint_roots(&self) -> impl Iterator<Item = &[u8; 32]> {
        (0..self.checkpoint_count()).map(|i| self.checkpoint_root_at(i))
    }

    /// Most recently committed Merkle root.
    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        *self.recent_root_at(self.root_slot(self.next_leaf_index()))
    }

    /// Deposit count (`j * CHECKPOINT_INTERVAL`) of the newest checkpoint whose tree contains
    /// `leaf_index`, if a checkpoint already covers `leaf_index`.
    #[inline]
    pub fn checkpoint_deposit_count_covering(&self, leaf_index: u32) -> Option<u32> {
        let n = self.next_leaf_index();
        let made = n / CHECKPOINT_INTERVAL;
        if leaf_index >= n || leaf_index / CHECKPOINT_INTERVAL + 1 > made {
            return None;
        }
        Some(made * CHECKPOINT_INTERVAL)
    }

    /// The newest checkpoint root whose tree contains leaf `leaf_index`: the root a prover should
    /// name once its deposit is under a checkpoint. The newest checkpoint is always held.
    pub fn checkpoint_root_covering(&self, leaf_index: u32) -> Option<[u8; 32]> {
        let n = self.next_leaf_index();
        let made = n / CHECKPOINT_INTERVAL;
        if leaf_index >= n || leaf_index / CHECKPOINT_INTERVAL + 1 > made {
            return None;
        }
        Some(*self.checkpoint_root_at(Self::checkpoint_slot(made)))
    }

    #[inline(always)]
    fn eq_root_words(a: &[u8; 32], r0: u64, r1: u64, r2: u64, r3: u64) -> bool {
        u64::from_ne_bytes([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]) == r0
            && u64::from_ne_bytes([a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]]) == r1
            && u64::from_ne_bytes([a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23]]) == r2
            && u64::from_ne_bytes([a[24], a[25], a[26], a[27], a[28], a[29], a[30], a[31]]) == r3
    }

    /// Membership of `root` in either the fast ring or the checkpoint ring (zero heap, minimal SBF
    /// stack). Searches reverse-chronologically from the newest fast root, then newest checkpoint,
    /// using 64-bit word comparisons with immediate early exit (pool roots are public on-chain
    /// commitments).
    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        let r0 = u64::from_ne_bytes([root[0], root[1], root[2], root[3], root[4], root[5], root[6], root[7]]);
        let r1 = u64::from_ne_bytes([root[8], root[9], root[10], root[11], root[12], root[13], root[14], root[15]]);
        let r2 = u64::from_ne_bytes([root[16], root[17], root[18], root[19], root[20], root[21], root[22], root[23]]);
        let r3 = u64::from_ne_bytes([root[24], root[25], root[26], root[27], root[28], root[29], root[30], root[31]]);
        if (r0 | r1 | r2 | r3) == 0 {
            return false;
        }
        let next = self.next_leaf_index() as usize;
        let fast_count = self.root_count();
        let cap = self.tree().recent_cap();
        let mut idx = next % cap;
        let mut rem = fast_count;
        while rem > 0 {
            if Self::eq_root_words(self.recent_root_at(idx), r0, r1, r2, r3) {
                return true;
            }
            idx = if idx == 0 {
                cap - 1
            } else {
                idx.wrapping_sub(1)
            };
            rem = rem.wrapping_sub(1);
        }
        let ckpt_count = self.checkpoint_count();
        if ckpt_count > 0 {
            let made = (self.next_leaf_index() / CHECKPOINT_INTERVAL) as usize;
            let mut cidx = made.wrapping_sub(1) & (CHECKPOINT_ROOTS_CAP - 1);
            let mut crem = ckpt_count;
            while crem > 0 {
                if Self::eq_root_words(self.checkpoint_root_at(cidx), r0, r1, r2, r3) {
                    return true;
                }
                cidx = cidx.wrapping_sub(1) & (CHECKPOINT_ROOTS_CAP - 1);
                crem = crem.wrapping_sub(1);
            }
        }
        false
    }

    /// Check all `DRGPOOL2` pool rules for opening a channel from the pool:
    /// * `claim.pool_id == pool_id` (non-zero) and `claim.depth == depth`;
    /// * `claim.ticket_nonce == spend_ticket_nonce(pool_id)` (a re-delegation proof can never
    ///   open a new funded channel from the pool);
    /// * `claim.pool_root` is held in the fast or the checkpoint ring;
    /// * `[b"poolnull", pool_id, claim.nullifier]` has NOT been spent (`!nullifier_spent`);
    /// * `claim.nullifier`, `claim.chan_nym`, and `claim.channel_pda` are non-zero;
    /// * `claim.amount == denomination`.
    ///
    /// The claim's proof is checked by the pinned verifier program; [`check_spend_receipt`] binds
    /// its receipt to the claim.
    pub fn verify_open_claim(
        &self,
        claim: &PoolOpenClaim,
        nullifier_spent: bool,
    ) -> Result<(), AnonPoolError> {
        let pool_id = self.pool_id();
        if is_zero_32(&claim.pool_id) || !ct_eq_32(&claim.pool_id, pool_id) {
            return Err(AnonPoolError::PoolIdMismatch);
        }
        if claim.depth != self.depth() {
            return Err(AnonPoolError::DepthMismatch);
        }
        if !ct_eq_32(&claim.ticket_nonce, &spend_ticket_nonce(pool_id)) {
            return Err(AnonPoolError::InvalidSpendTicketNonce);
        }
        if is_zero_32(&claim.nullifier) {
            return Err(AnonPoolError::ZeroNullifier);
        }
        if is_zero_32(&claim.chan_nym) {
            return Err(AnonPoolError::ZeroChanNym);
        }
        if is_zero_32(&claim.channel_pda) {
            return Err(AnonPoolError::ZeroChannelPda);
        }
        if claim.amount != self.denomination() {
            return Err(AnonPoolError::DenominationMismatch);
        }
        if !self.is_known_root(&claim.pool_root) {
            return Err(AnonPoolError::UnknownRoot);
        }
        if nullifier_spent {
            return Err(AnonPoolError::NullifierAlreadySpent);
        }
        Ok(())
    }
}

impl<D: AsRef<[u8]> + AsMut<[u8]>> AnonPoolState<D> {
    /// Initialize an empty binary `DRGPOOL2` pool in place over a freshly created (zeroed)
    /// `ANON_POOL_STATE_LEN`-byte account buffer; refuses a wrong length or a buffer that already
    /// carries a discriminator.
    pub fn init(data: D, p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        Self::init_tree(data, p, PoolTree::Blake3Binary)
    }

    /// [`Self::init`] for a 4-ary `DRGPOOL4` pool (`p.depth` levels, `1..=POOL_QUAD_DEPTH`).
    pub fn init_quad(data: D, p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        Self::init_tree(data, p, PoolTree::TurboShakeQuad)
    }

    fn init_tree(mut data: D, p: &AnonPoolParams, tree: PoolTree) -> Result<Self, AnonPoolError> {
        if is_zero_32(&p.pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        if p.depth == 0 || usize::from(p.depth) > tree.max_depth() {
            return Err(AnonPoolError::InvalidDepth);
        }
        if p.denomination == 0 {
            return Err(AnonPoolError::InvalidDenomination);
        }
        if is_zero_32(&p.qsag_vault) != is_zero_32(&p.qsag_program) {
            return Err(AnonPoolError::UnpinnedQsagProgram);
        }
        let b = data.as_mut();
        if b.len() != ANON_POOL_STATE_LEN || b[pool_off::DISC..pool_off::DISC + 8] != [0u8; 8] {
            return Err(AnonPoolError::AlreadyInitialized);
        }
        b.fill(0);
        b[pool_off::DISC..pool_off::DISC + 8].copy_from_slice(&tree.disc());
        b[pool_off::POOL_ID..pool_off::POOL_ID + 32].copy_from_slice(&p.pool_id);
        b[pool_off::PAYMENT_MINT..pool_off::PAYMENT_MINT + 32].copy_from_slice(&p.payment_mint);
        b[pool_off::DENOMINATION..pool_off::DENOMINATION + 8]
            .copy_from_slice(&p.denomination.to_le_bytes());
        b[pool_off::QSAG_VAULT..pool_off::QSAG_VAULT + 32].copy_from_slice(&p.qsag_vault);
        b[pool_off::QSAG_PROGRAM..pool_off::QSAG_PROGRAM + 32].copy_from_slice(&p.qsag_program);
        b[pool_off::DEPTH] = p.depth;
        b[pool_off::BUMP] = p.bump;
        let r = tree.recent_base();
        b[r..r + 32].copy_from_slice(tree.empty_root(usize::from(p.depth)));
        Ok(Self { data })
    }

    /// Record `root` as the root after `n` deposits: the leaf count, the fast ring, and the
    /// checkpoint ring after every [`CHECKPOINT_INTERVAL`]-th deposit.
    fn commit_root(&mut self, n: u32, root: &[u8; 32]) {
        let r = self.tree().recent_base() + self.root_slot(n) * 32;
        let b = self.data.as_mut();
        b[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
            .copy_from_slice(&n.to_le_bytes());
        b[r..r + 32].copy_from_slice(root);
        if n % CHECKPOINT_INTERVAL == 0 {
            let c = pool_off::CHECKPOINT_ROOTS
                + Self::checkpoint_slot(n / CHECKPOINT_INTERVAL) * 32;
            b[c..c + 32].copy_from_slice(root);
        }
    }

    /// Insert one non-zero note leaf ([`crate::pool_spend::pool_note`]) into a 4-ary pool's
    /// frontier in place, record the new root in both rings, and return `(leaf_index, new_root)`.
    /// One `TurboSHAKE256` permutation per level.
    pub fn insert_leaf_quad(&mut self, leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if self.tree() != PoolTree::TurboShakeQuad {
            return Err(AnonPoolError::TreeKindMismatch);
        }
        if is_zero_32(&leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        let idx = self.next_leaf_index();
        if idx >= self.capacity() {
            return Err(AnonPoolError::PoolFull);
        }
        let depth = usize::from(self.depth());
        let b = self.data.as_mut();
        let mut cur = leaf;
        let mut pos = idx;
        for lvl in 0..depth {
            // Slots `0..p` hold the finished subtrees to the left; slots after `p` are empty.
            let p = (pos & 3) as usize;
            let f = pool_off::FRONTIER + lvl * 96;
            let mut children = [POOL_QUAD_ZERO_HASHES[lvl]; 4];
            for (i, child) in children.iter_mut().enumerate().take(p) {
                *child = *arr32(b, f + i * 32);
            }
            children[p] = cur;
            if p < 3 {
                b[f + p * 32..f + p * 32 + 32].copy_from_slice(&cur);
            }
            cur = quad_node_hash(&children);
            pos >>= 2;
        }
        self.commit_root(idx + 1, &cur);
        Ok((idx, cur))
    }

    /// Insert one non-zero `id_leaf = BLAKE3_KEYED(IDLEAF, pk_hash || nk)` into the incremental
    /// frontier in place, record the new root in the fast ring (and in the checkpoint ring after
    /// every [`CHECKPOINT_INTERVAL`]-th deposit), and return `(leaf_index, new_root)`.
    ///
    /// `hash_pair` must be bit-identical to [`blake3_compress_pair`] (on SBF: `sol_blake3`); the
    /// empty-subtree roots come from [`ANON_POOL_ZERO_HASHES`].
    pub fn insert_leaf_with(
        &mut self,
        id_leaf: [u8; 32],
        hash_pair: Blake3PairFn,
    ) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if self.tree() != PoolTree::Blake3Binary {
            return Err(AnonPoolError::TreeKindMismatch);
        }
        if is_zero_32(&id_leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        let idx = self.next_leaf_index();
        if idx >= self.capacity() {
            return Err(AnonPoolError::PoolFull);
        }
        let depth = usize::from(self.depth());
        let b = self.data.as_mut();
        let mut cur = id_leaf;
        let mut pos = idx;
        for lvl in 0..depth {
            let f = pool_off::FRONTIER + lvl * 32;
            if (pos & 1) == 0 {
                b[f..f + 32].copy_from_slice(&cur);
                cur = hash_pair(&cur, &ANON_POOL_ZERO_HASHES[lvl]);
            } else {
                cur = hash_pair(arr32(b, f), &cur);
            }
            pos >>= 1;
        }
        self.commit_root(idx + 1, &cur);
        Ok((idx, cur))
    }

    /// Host convenience insertion: [`blake3_compress_pair`] for a binary pool,
    /// [`Self::insert_leaf_quad`] for a 4-ary one.
    pub fn insert_leaf(&mut self, id_leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        match self.tree() {
            PoolTree::Blake3Binary => self.insert_leaf_with(id_leaf, blake3_compress_pair),
            PoolTree::TurboShakeQuad => self.insert_leaf_quad(id_leaf),
        }
    }
}

#[cfg(feature = "alloc")]
impl AnonPoolState<Box<[u8]>> {
    /// Allocate a zero-initialized `ANON_POOL_STATE_LEN`-byte buffer on the heap and initialize a
    /// `DRGPOOL2` pool in place without ever placing the `9.97 KB` account on the stack.
    pub fn new_boxed(p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; ANON_POOL_STATE_LEN].into_boxed_slice();
        Self::init(buf, p)
    }

    /// [`Self::new_boxed`] for a 4-ary `DRGPOOL4` pool.
    pub fn new_boxed_quad(p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; ANON_POOL_STATE_LEN].into_boxed_slice();
        Self::init_quad(buf, p)
    }
}

/// Byte offsets of the packed `DRGPVLT4` pool vault account ([`PoolVaultState`]).
pub mod vault_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const LIABILITY: usize = 40; // 8
    pub const TOTAL_DEPOSITS: usize = 48; // 8
    pub const TOTAL_OPENS: usize = 56; // 8
    pub const BUMP: usize = 64; // 1
    pub const PAD: usize = 65; // 7, zero
    pub const ZK_VERIFIER_PROGRAM: usize = 72; // 32
    pub const SPEND_VK_DIGEST: usize = 104; // 32
}

/// Exact packed `DRGPVLT4` account size (`136 B`).
pub const POOL_VAULT_STATE_LEN: usize = vault_off::SPEND_VK_DIGEST + 32;

/// Zero-copy view of the on-chain `[b"anonpool_vault", pool_id]` SOL escrow & accounting PDA
/// (`DRGPVLT4`, `136 B`, `#![no_std]`).
///
/// Tracks `liability_lamports` across every `DEPOSIT_ANON_POOL_LEAF` (`+denomination`) and
/// `OPEN_ANON_POOL_TAB` (`-denomination`) so neither a malformed `qsag` co-execution nor a
/// rent-draining debit can violate pool SOL conservation, and pins the pool's [`PoolSpendGate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolVaultState<D> {
    data: D,
}

impl<D: AsRef<[u8]>> PoolVaultState<D> {
    /// Validate a packed `DRGPVLT4` buffer and wrap it (no copy, `O(1)`): length, discriminator,
    /// non-zero pool id, zero padding, and a valid [`PoolSpendGate`].
    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != POOL_VAULT_STATE_LEN
            || b[vault_off::DISC..vault_off::DISC + 8] != POOL_VAULT_DISC
            || is_zero_32(arr32(b, vault_off::POOL_ID))
            || b[vault_off::PAD..vault_off::ZK_VERIFIER_PROGRAM] != [0u8; 7]
        {
            return None;
        }
        let s = Self { data };
        s.spend_gate().validate().ok()?;
        Some(s)
    }

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    #[inline]
    fn u64_at(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.bytes()[at..at + 8].try_into().unwrap())
    }

    /// Underlying packed account bytes ([`POOL_VAULT_STATE_LEN`]).
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    #[inline]
    pub fn pool_id(&self) -> &[u8; 32] {
        arr32(self.bytes(), vault_off::POOL_ID)
    }

    #[inline]
    pub fn liability_lamports(&self) -> u64 {
        self.u64_at(vault_off::LIABILITY)
    }

    #[inline]
    pub fn total_deposits(&self) -> u64 {
        self.u64_at(vault_off::TOTAL_DEPOSITS)
    }

    #[inline]
    pub fn total_opens(&self) -> u64 {
        self.u64_at(vault_off::TOTAL_OPENS)
    }

    #[inline]
    pub fn bump(&self) -> u8 {
        self.bytes()[vault_off::BUMP]
    }

    /// The pinned spend gate.
    #[inline]
    pub fn spend_gate(&self) -> PoolSpendGate {
        PoolSpendGate {
            verifier_program: *arr32(self.bytes(), vault_off::ZK_VERIFIER_PROGRAM),
            spend_vk_digest: *arr32(self.bytes(), vault_off::SPEND_VK_DIGEST),
        }
    }
}

impl<D: AsRef<[u8]> + AsMut<[u8]>> PoolVaultState<D> {
    /// Initialize a vault in place over a freshly created (zeroed) [`POOL_VAULT_STATE_LEN`]-byte
    /// buffer; refuses a zero pool id, an invalid gate, a wrong length or a buffer that already
    /// carries a discriminator.
    pub fn init(
        mut data: D,
        pool_id: &[u8; 32],
        bump: u8,
        gate: &PoolSpendGate,
    ) -> Result<Self, AnonPoolError> {
        if is_zero_32(pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        gate.validate()?;
        let b = data.as_mut();
        if b.len() != POOL_VAULT_STATE_LEN || b[vault_off::DISC..vault_off::DISC + 8] != [0u8; 8] {
            return Err(AnonPoolError::AlreadyInitialized);
        }
        b.fill(0);
        b[vault_off::DISC..vault_off::DISC + 8].copy_from_slice(&POOL_VAULT_DISC);
        b[vault_off::POOL_ID..vault_off::POOL_ID + 32].copy_from_slice(pool_id);
        b[vault_off::BUMP] = bump;
        b[vault_off::ZK_VERIFIER_PROGRAM..vault_off::ZK_VERIFIER_PROGRAM + 32]
            .copy_from_slice(&gate.verifier_program);
        b[vault_off::SPEND_VK_DIGEST..vault_off::SPEND_VK_DIGEST + 32]
            .copy_from_slice(&gate.spend_vk_digest);
        Ok(Self { data })
    }

    #[inline]
    fn set_u64(&mut self, at: usize, v: u64) {
        self.data.as_mut()[at..at + 8].copy_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn set_liability_lamports(&mut self, v: u64) {
        self.set_u64(vault_off::LIABILITY, v);
    }

    #[inline]
    pub fn set_total_deposits(&mut self, v: u64) {
        self.set_u64(vault_off::TOTAL_DEPOSITS, v);
    }

    #[inline]
    pub fn set_total_opens(&mut self, v: u64) {
        self.set_u64(vault_off::TOTAL_OPENS, v);
    }
}

#[cfg(feature = "alloc")]
impl PoolVaultState<Box<[u8]>> {
    /// Heap-allocated vault pinning `gate` (host mirrors and tests).
    pub fn new_boxed(
        pool_id: &[u8; 32],
        bump: u8,
        gate: &PoolSpendGate,
    ) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; POOL_VAULT_STATE_LEN].into_boxed_slice();
        Self::init(buf, pool_id, bump, gate)
    }
}

/// On-chain `[b"poolnull", pool_id, nullifier]` spent-nullifier PDA record (`152 B`, `#![no_std]`).
/// Allocating this pool-scoped PDA atomically prevents double-spending a deposit within `pool_id`
/// while allowing the same passkey to participate independently in distinct pools.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolNullifierRecord {
    pub pool_id: [u8; 32],
    pub nullifier: [u8; 32],
    pub chan_nym: [u8; 32],
    pub channel_pda: [u8; 32],
    pub spent_slot: u64,
    pub bump: u8,
}

impl PoolNullifierRecord {
    /// Exact packed account size in bytes (`152 B`, 8-byte aligned).
    pub const LEN: usize = 8 + 32 + 32 + 32 + 32 + 8 + 1 + 7;

    /// Canonical pool-scoped PDA seeds `[b"poolnull", pool_id, nullifier]`.
    #[inline]
    pub const fn pda_seeds<'a>(pool_id: &'a [u8; 32], nullifier: &'a [u8; 32]) -> [&'a [u8]; 3] {
        [SEED_POOL_NULLIFIER, pool_id, nullifier]
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&POOL_NULLIFIER_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.nullifier);
        dst[72..104].copy_from_slice(&self.chan_nym);
        dst[104..136].copy_from_slice(&self.channel_pda);
        dst[136..144].copy_from_slice(&self.spent_slot.to_le_bytes());
        dst[144] = self.bump;
        dst[145..152].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != POOL_NULLIFIER_DISC {
            return None;
        }
        Some(Self {
            pool_id: src[8..40].try_into().ok()?,
            nullifier: src[40..72].try_into().ok()?,
            chan_nym: src[72..104].try_into().ok()?,
            channel_pda: src[104..136].try_into().ok()?,
            spent_slot: u64::from_le_bytes(src[136..144].try_into().ok()?),
            bump: src[144],
        })
    }
}

// ---------------------------------------------------------------------------
// On-Chain Instruction Payloads (`INIT_ANON_POOL`, `DEPOSIT_ANON_POOL_LEAF`, `OPEN_ANON_POOL_TAB`)
// ---------------------------------------------------------------------------

/// Instruction payload for `INIT_ANON_POOL` (opcode `17`, `201 B` body): the pool parameters and
/// the vault's [`PoolSpendGate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitAnonPoolArgs {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub qsag_program: [u8; 32],
    pub depth: u8,
    pub gate: PoolSpendGate,
}

impl InitAnonPoolArgs {
    pub const BODY_LEN: usize = 32 + 32 + 8 + 32 + 32 + 1 + 32 + 32;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::INIT_ANON_POOL;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.payment_mint);
        out[65..73].copy_from_slice(&self.denomination.to_le_bytes());
        out[73..105].copy_from_slice(&self.qsag_vault);
        out[105..137].copy_from_slice(&self.qsag_program);
        out[137] = self.depth;
        out[138..170].copy_from_slice(&self.gate.verifier_program);
        out[170..202].copy_from_slice(&self.gate.spend_vk_digest);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            pool_id: body[0..32].try_into().ok()?,
            payment_mint: body[32..64].try_into().ok()?,
            denomination: u64::from_le_bytes(body[64..72].try_into().ok()?),
            qsag_vault: body[72..104].try_into().ok()?,
            qsag_program: body[104..136].try_into().ok()?,
            depth: body[136],
            gate: PoolSpendGate {
                verifier_program: body[137..169].try_into().ok()?,
                spend_vk_digest: body[169..201].try_into().ok()?,
            },
        })
    }
}

/// Instruction payload for `DEPOSIT_ANON_POOL_LEAF` (opcode `18`, `33 B` body).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepositAnonPoolLeafArgs {
    /// [`DEPOSIT_MODE_DIRECT_SIGNER`] (`0`) or [`DEPOSIT_MODE_QSAG_ATOMIC_1TX`] (`1`).
    pub funding_mode: u8,
    pub id_leaf: [u8; 32],
}

impl DepositAnonPoolLeafArgs {
    pub const BODY_LEN: usize = 1 + 32;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::DEPOSIT_ANON_POOL_LEAF;
        out[1] = self.funding_mode;
        out[2..34].copy_from_slice(&self.id_leaf);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let funding_mode = body[0];
        if funding_mode != DEPOSIT_MODE_DIRECT_SIGNER
            && funding_mode != DEPOSIT_MODE_QSAG_ATOMIC_1TX
        {
            return None;
        }
        Some(Self {
            funding_mode,
            id_leaf: body[1..33].try_into().ok()?,
        })
    }
}

/// Instruction payload for `OPEN_ANON_POOL_TAB` (opcode `19`, `325 B` body): the pool's open claim,
/// the compact `DRGTAB01` escrow terms, and the refund recipient.
///
/// The claim's `channel_pda` is the escrow address `[SEED_PQ_TAB, refund_owner, nonce]` with
/// `nonce` the [`crate::tab_escrow::pool_tab_nonce`] of the expanded terms
/// ([`PoolTabTerms::expand`]): the claim therefore binds every escrow term and the serving worker,
/// and the spend proof binds the claim, although no payer key signs for the deposit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenAnonPoolTabArgs {
    pub claim: PoolOpenClaim,
    pub terms: PoolTabTerms,
    /// Committed escrow payer: receives the unclaimed deposit and rent at expiry.
    pub refund_owner: [u8; 32],
}

impl OpenAnonPoolTabArgs {
    pub const BODY_LEN: usize = POOL_OPEN_CLAIM_BYTES + PoolTabTerms::LEN + 32;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::OPEN_ANON_POOL_TAB;
        let m = 1 + POOL_OPEN_CLAIM_BYTES;
        out[1..m].copy_from_slice(&self.claim.to_bytes());
        out[m..m + PoolTabTerms::LEN].copy_from_slice(&self.terms.encode());
        out[m + PoolTabTerms::LEN..].copy_from_slice(&self.refund_owner);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let m = POOL_OPEN_CLAIM_BYTES;
        Some(Self {
            claim: PoolOpenClaim::from_bytes(body[..m].try_into().ok()?),
            terms: PoolTabTerms::decode(&body[m..m + PoolTabTerms::LEN])?,
            refund_owner: body[m + PoolTabTerms::LEN..].try_into().ok()?,
        })
    }
}

/// Verify a `sol_blake3` Merkle inclusion path (`dir == false` means `cur` is left child).
pub fn verify_merkle_inclusion_with(
    id_leaf: &[u8; 32],
    sibs: &[[u8; 32]],
    dirs: &[bool],
    expected_root: &[u8; 32],
    hash_pair: Blake3PairFn,
) -> bool {
    if sibs.len() != dirs.len() {
        return false;
    }
    let mut cur = *id_leaf;
    for (sib, &dir) in sibs.iter().zip(dirs.iter()) {
        cur = if dir {
            hash_pair(sib, &cur)
        } else {
            hash_pair(&cur, sib)
        };
    }
    ct_eq_32(&cur, expected_root)
}

// ---------------------------------------------------------------------------
// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX_POOL` Pool Funding Helpers (`#![no_std]`)
// ---------------------------------------------------------------------------

/// Murmur3-32 Solana SBPFv3 static syscall hash (identical to `solana_define_syscall::sys_hash`).
#[cfg(any(all(target_os = "solana", target_feature = "static-syscalls"), test))]
const fn sol_syscall_hash(buf: &[u8]) -> usize {
    const fn pre_mix(b: [u8; 4]) -> u32 {
        u32::from_le_bytes(b)
            .wrapping_mul(0xcc9e_2d51)
            .rotate_left(15)
            .wrapping_mul(0x1b87_3593)
    }
    let mut hash = 0u32;
    let mut i = 0;
    while i < buf.len() / 4 {
        hash ^= pre_mix([buf[i * 4], buf[i * 4 + 1], buf[i * 4 + 2], buf[i * 4 + 3]]);
        hash = hash.rotate_left(13);
        hash = hash.wrapping_mul(5).wrapping_add(0xe654_6b64);
        i += 1;
    }
    match buf.len() % 4 {
        1 => hash ^= pre_mix([buf[i * 4], 0, 0, 0]),
        2 => hash ^= pre_mix([buf[i * 4], buf[i * 4 + 1], 0, 0]),
        3 => hash ^= pre_mix([buf[i * 4], buf[i * 4 + 1], buf[i * 4 + 2], 0]),
        _ => {}
    }
    hash ^= buf.len() as u32;
    hash ^= hash >> 16;
    hash = hash.wrapping_mul(0x85eb_ca6b);
    hash ^= hash >> 13;
    hash = hash.wrapping_mul(0xc2b2_ae35);
    hash ^= hash >> 16;
    hash as usize
}

/// Keccak-256 (`0x01` pad): routes through Solana's native `sol_keccak256` syscall on
/// `target_os = "solana"` (both SBPFv3 static syscalls and legacy `extern "C"`), and uses
/// `dsig_field::keccak::keccak256` on host/WASM.
#[inline]
pub(crate) fn keccak256_hash(data: &[u8]) -> [u8; 32] {
    #[cfg(target_os = "solana")]
    {
        #[repr(C)]
        struct SolSlice {
            ptr: *const u8,
            len: u64,
        }
        let slice = SolSlice {
            ptr: data.as_ptr(),
            len: data.len() as u64,
        };
        let mut out = [0u8; 32];
        #[cfg(target_feature = "static-syscalls")]
        unsafe {
            #[repr(usize)]
            enum Syscall {
                Code = sol_syscall_hash(b"sol_keccak256"),
            }
            let f: extern "C" fn(*const u8, u64, *mut u8) -> u64 =
                core::mem::transmute(Syscall::Code);
            f((&slice as *const SolSlice).cast::<u8>(), 1, out.as_mut_ptr());
        }
        #[cfg(not(target_feature = "static-syscalls"))]
        unsafe {
            extern "C" {
                fn sol_keccak256(vals: *const u8, val_len: u64, hash_result: *mut u8) -> u64;
            }
            sol_keccak256((&slice as *const SolSlice).cast::<u8>(), 1, out.as_mut_ptr());
        }
        out
    }
    #[cfg(not(target_os = "solana"))]
    {
        keccak256(data)
    }
}

/// Compute the `qsag` `PQVAULT2` migration domain (`Keccak-256`, byte-identical to
/// `qsag-solana-sbf::wire::migration_domain`; uses `sol_keccak256` on `target_os = "solana"`).
pub fn qsag_migration_domain(
    genesis: &[u8; 32],
    qsag_program_id: &[u8; 32],
    qsag_vault: &[u8; 32],
) -> [u8; 32] {
    let mut frame = [0u8; 18 + 32 + 32 + 32];
    frame[..18].copy_from_slice(QSAG_DOMAIN_TAG);
    frame[18..50].copy_from_slice(genesis);
    frame[50..82].copy_from_slice(qsag_program_id);
    frame[82..114].copy_from_slice(qsag_vault);
    keccak256_hash(&frame)
}

/// Compute the exact `SPEND_ATOMIC_1TX_POOL` anonymous-pool funding digest (`Ev80-1TX` or `Cat1-1TX`)
/// binding `(domain, vault, profile, pk_seed, pk_root, pool_id, id_leaf, recipient, amount, leaf)`
/// under domain tag `QSAG.SOL.POOL.SPEND1.v2` (uses `sol_keccak256` on `target_os = "solana"`).
///
/// Binding `pool_id` and `id_leaf` directly into the signed one-time digest prevents a mempool
/// observer from hijacking a pending funding signature and substituting their own `id_leaf`.
#[allow(clippy::too_many_arguments)]
pub fn qsag_pool_spend_digest_1tx(
    domain: &[u8; 32],
    qsag_vault: &[u8; 32],
    profile: u8,
    pk_seed: &[u8],
    pk_root: &[u8],
    pool_id: &[u8; 32],
    id_leaf: &[u8; 32],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> Option<[u8; 32]> {
    let expected_n = match profile {
        QSAG_PROFILE_EV80_1TX => QSAG_EV80_N,
        QSAG_PROFILE_CAT1_1TX => QSAG_CAT1_N,
        _ => return None,
    };
    if pk_seed.len() != expected_n || pk_root.len() != expected_n {
        return None;
    }
    if is_zero_32(pool_id) || is_zero_32(id_leaf) {
        return None;
    }
    let mut frame = [0u8; 23 + 1 + 32 + 32 + 2 * QSAG_EV80_N + 32 + 32 + 32 + 8 + 4];
    let mut p = 0;
    frame[p..p + 23].copy_from_slice(QSAG_POOL_SPEND1_TAG);
    p += 23;
    frame[p] = profile;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(qsag_vault);
    p += 32;
    frame[p..p + expected_n].copy_from_slice(pk_seed);
    p += expected_n;
    frame[p..p + expected_n].copy_from_slice(pk_root);
    p += expected_n;
    frame[p..p + 32].copy_from_slice(pool_id);
    p += 32;
    frame[p..p + 32].copy_from_slice(id_leaf);
    p += 32;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    p += 4;
    Some(keccak256_hash(&frame[..p]))
}

/// Decoded `qsag` `SPEND_ATOMIC_1TX_POOL` pool-funding instruction (`941 B` for `Ev80-1TX`,
/// `769 B` for `Cat1-1TX`). The `qsag` program verifies `sig` over
/// [`qsag_pool_spend_digest_1tx`] of `pool_id` and `id_leaf`, so the deposit that follows it can
/// insert no other leaf into no other pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QsagPoolFundingIx<'a> {
    pub profile: u8,
    pub pool_id: [u8; 32],
    pub id_leaf: [u8; 32],
    pub amount: u64,
    pub leaf: u32,
    pub sig: &'a [u8],
}

const fn qsag_atomic_sig_bytes(profile: u8) -> Option<usize> {
    match profile {
        QSAG_PROFILE_EV80_1TX => Some(QSAG_EV80_SIG_BYTES),
        QSAG_PROFILE_CAT1_1TX => Some(QSAG_CAT1_SIG_BYTES),
        _ => None,
    }
}

/// Encode a `qsag` `SPEND_ATOMIC_1TX_POOL` instruction
/// (`[6] || pool_id || id_leaf || amount_le8 || jorts_sig`) into `dst`, returning its length
/// (`941` for `Ev80-1TX`, `769` for `Cat1-1TX`).
pub fn encode_qsag_spend_atomic_1tx(
    profile: u8,
    pool_id: &[u8; 32],
    id_leaf: &[u8; 32],
    amount: u64,
    sig: &[u8],
    dst: &mut [u8],
) -> Option<usize> {
    let want_sig = qsag_atomic_sig_bytes(profile)?;
    let len = 1 + 64 + 8 + want_sig;
    if sig.len() != want_sig || dst.len() < len || is_zero_32(pool_id) || is_zero_32(id_leaf) {
        return None;
    }
    let leaf = u32::from_le_bytes(sig[0..4].try_into().ok()?);
    if (leaf as usize) >= QSAG_MAX_LEAVES {
        return None;
    }
    dst[0] = QSAG_OP_SPEND_ATOMIC_1TX_POOL;
    dst[1..33].copy_from_slice(pool_id);
    dst[33..65].copy_from_slice(id_leaf);
    dst[65..73].copy_from_slice(&amount.to_le_bytes());
    dst[73..len].copy_from_slice(sig);
    Some(len)
}

/// Strictly decode a `qsag` `SPEND_ATOMIC_1TX_POOL` instruction for `profile`.
pub fn decode_qsag_spend_atomic_1tx<'a>(
    ix_data: &'a [u8],
    profile: u8,
) -> Option<QsagPoolFundingIx<'a>> {
    let want_sig = qsag_atomic_sig_bytes(profile)?;
    if ix_data.len() != 1 + 64 + 8 + want_sig || ix_data[0] != QSAG_OP_SPEND_ATOMIC_1TX_POOL {
        return None;
    }
    let pool_id: [u8; 32] = ix_data[1..33].try_into().ok()?;
    let id_leaf: [u8; 32] = ix_data[33..65].try_into().ok()?;
    if is_zero_32(&pool_id) || is_zero_32(&id_leaf) {
        return None;
    }
    let amount = u64::from_le_bytes(ix_data[65..73].try_into().ok()?);
    let sig = &ix_data[73..];
    let leaf = u32::from_le_bytes(sig[0..4].try_into().ok()?);
    if (leaf as usize) >= QSAG_MAX_LEAVES {
        return None;
    }
    Some(QsagPoolFundingIx {
        profile,
        pool_id,
        id_leaf,
        amount,
        leaf,
        sig,
    })
}

// ---------------------------------------------------------------------------
// Off-chain / Host Sparse `D = 20` Merkle Witness Builder (`feature = "alloc"`)
// ---------------------------------------------------------------------------

/// Sparse `O(D)` `sol_blake3` Merkle tree mirror matching [`AnonPoolState`] root-for-root and
/// generating exact `(merkle_sibs, merkle_dirs)` witnesses for `panzk-passkey` `DRGDEL02` proofs
/// without allocating `2^D` empty nodes.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SparseAnonPoolTree {
    depth: usize,
    next_leaf_index: u32,
    zeros: [[u8; 32]; ANON_POOL_DEPTH + 1],
    /// Stored non-default nodes keyed by `(level, index)` where `level = 0` is the leaf row.
    nodes: BTreeMap<(usize, u32), [u8; 32]>,
    hash_pair: Blake3PairFn,
}

#[cfg(feature = "alloc")]
impl SparseAnonPoolTree {
    pub fn new(depth: usize) -> Result<Self, AnonPoolError> {
        if depth == 0 || depth > ANON_POOL_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        Ok(Self {
            depth,
            next_leaf_index: 0,
            zeros: ANON_POOL_ZERO_HASHES,
            nodes: BTreeMap::new(),
            hash_pair: blake3_compress_pair,
        })
    }

    pub fn new_with(depth: usize, hash_pair: Blake3PairFn) -> Result<Self, AnonPoolError> {
        if depth == 0 || depth > ANON_POOL_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        Ok(Self {
            depth,
            next_leaf_index: 0,
            zeros: compute_zero_hashes(hash_pair),
            nodes: BTreeMap::new(),
            hash_pair,
        })
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn len(&self) -> u32 {
        self.next_leaf_index
    }

    pub fn is_empty(&self) -> bool {
        self.next_leaf_index == 0
    }

    fn node(&self, level: usize, index: u32) -> [u8; 32] {
        self.nodes
            .get(&(level, index))
            .copied()
            .unwrap_or(self.zeros[level])
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(self.depth, 0)
    }

    /// Insert one non-zero `id_leaf`, returning `(leaf_index, new_root)`.
    pub fn insert(&mut self, id_leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if is_zero_32(&id_leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        if self.next_leaf_index >= (1u32 << self.depth) {
            return Err(AnonPoolError::PoolFull);
        }
        let idx = self.next_leaf_index;
        self.next_leaf_index += 1;
        let mut cur = id_leaf;
        let mut pos = idx;
        self.nodes.insert((0, pos), cur);
        for lvl in 0..self.depth {
            let sib_pos = pos ^ 1;
            let sib = self.node(lvl, sib_pos);
            cur = if (pos & 1) == 0 {
                (self.hash_pair)(&cur, &sib)
            } else {
                (self.hash_pair)(&sib, &cur)
            };
            pos >>= 1;
            self.nodes.insert((lvl + 1, pos), cur);
        }
        Ok((idx, cur))
    }

    /// Produce `(merkle_sibs, merkle_dirs)` proving membership of leaf `index` under `self.root()`.
    pub fn opening(&self, index: u32) -> Option<(Vec<[u8; 32]>, Vec<bool>)> {
        if index >= self.next_leaf_index {
            return None;
        }
        let mut sibs = Vec::with_capacity(self.depth);
        let mut dirs = Vec::with_capacity(self.depth);
        let mut pos = index;
        for lvl in 0..self.depth {
            sibs.push(self.node(lvl, pos ^ 1));
            dirs.push((pos & 1) == 1);
            pos >>= 1;
        }
        Some((sibs, dirs))
    }

    fn node_at_prefix(&self, prefix_len: u32, level: usize, index: u32) -> [u8; 32] {
        let p = u64::from(prefix_len);
        let start = u64::from(index) << level;
        if start >= p {
            return self.zeros[level];
        }
        let end = (u64::from(index) + 1) << level;
        if end <= p {
            return self.node(level, index);
        }
        let left = self.node_at_prefix(prefix_len, level - 1, index * 2);
        let right = self.node_at_prefix(prefix_len, level - 1, index * 2 + 1);
        (self.hash_pair)(&left, &right)
    }

    /// Produce `(merkle_sibs, merkle_dirs, root)` proving membership of `index` against the
    /// historical prefix tree containing exactly the first `prefix_len` leaves (`index < prefix_len
    /// <= self.len()`). Because leaves are append-only, this needs at most `depth` hash calls and
    /// zero extra stored snapshots — enabling provers to open against
    /// [`AnonPoolState::checkpoint_root_covering`] even after later deposits have occurred.
    pub fn opening_at(
        &self,
        index: u32,
        prefix_len: u32,
    ) -> Option<(Vec<[u8; 32]>, Vec<bool>, [u8; 32])> {
        if prefix_len > self.next_leaf_index || index >= prefix_len {
            return None;
        }
        let mut sibs = Vec::with_capacity(self.depth);
        let mut dirs = Vec::with_capacity(self.depth);
        let mut pos = index;
        for lvl in 0..self.depth {
            sibs.push(self.node_at_prefix(prefix_len, lvl, pos ^ 1));
            dirs.push((pos & 1) == 1);
            pos >>= 1;
        }
        let root = self.node_at_prefix(prefix_len, self.depth, 0);
        Some((sibs, dirs, root))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    const GATE: PoolSpendGate =
        PoolSpendGate { verifier_program: [0xD5; 32], spend_vk_digest: [0x7C; 32] };

    fn pool_tab_terms() -> PoolTabTerms {
        PoolTabTerms {
            pay_root: [0xE5; 32],
            payer_pq_root: [0xB2; 32],
            max_ticks: 1_000,
            expiry_slot: 9_000,
            claim_grace_slots: crate::tab_escrow::MIN_CLAIM_GRACE_SLOTS,
            model_id: 1,
        }
    }

    #[test]
    fn blake3_compress_pair_matches_official_blake3_crate() {
        for i in 0u8..32 {
            let left = [i.wrapping_mul(13).wrapping_add(1); 32];
            let right = [i.wrapping_mul(29).wrapping_add(7); 32];
            let mut cat = [0u8; 64];
            cat[..32].copy_from_slice(&left);
            cat[32..].copy_from_slice(&right);
            let want = *blake3::hash(&cat).as_bytes();
            assert_eq!(blake3_compress_pair(&left, &right), want);
        }
    }

    #[test]
    fn incremental_pool_matches_sparse_tree_and_enforces_recent_root_ring_buffer() {
        let params = AnonPoolParams {
            pool_id: [0x11; 32],
            payment_mint: [0x00; 32],
            denomination: 100_000_000,
            qsag_vault: [0x22; 32],
            qsag_program: [0x2B; 32],
            depth: ANON_POOL_DEPTH as u8,
            bump: 254,
        };
        let mut acct = vec![0u8; ANON_POOL_STATE_LEN];
        let mut pool = AnonPoolState::init(&mut acct[..], &params).unwrap();
        let mut tree = SparseAnonPoolTree::new(ANON_POOL_DEPTH).unwrap();
        assert_eq!(pool.current_root(), tree.root());
        let empty_root = pool.current_root();
        assert!(pool.is_known_root(&empty_root));

        let mut roots = Vec::new();
        roots.push(empty_root);

        for i in 0u32..(RECENT_ROOTS_CAP as u32 + 6) {
            let mut leaf = [0u8; 32];
            leaf[..4].copy_from_slice(&(i + 1).to_le_bytes());
            leaf[31] = 0xA5;
            let (idx_p, root_p) = pool.insert_leaf(leaf).unwrap();
            let (idx_t, root_t) = tree.insert(leaf).unwrap();
            assert_eq!(idx_p, i);
            assert_eq!(idx_t, i);
            assert_eq!(root_p, root_t);
            assert_eq!(pool.current_root(), root_p);
            roots.push(root_p);

            // Verify opening of leaf 0 and leaf i against current root.
            for check_idx in [0u32, i] {
                let mut check_leaf = [0u8; 32];
                check_leaf[..4].copy_from_slice(&(check_idx + 1).to_le_bytes());
                check_leaf[31] = 0xA5;
                let (sibs, dirs) = tree.opening(check_idx).unwrap();
                assert!(verify_merkle_inclusion_with(
                    &check_leaf,
                    &sibs,
                    &dirs,
                    &root_p,
                    blake3_compress_pair
                ));
            }
        }

        // The fast ring holds exactly the last `RECENT_ROOTS_CAP` roots (`roots[n]` = after `n`
        // deposits); the only older roots still known are the checkpoints after 64 and 128.
        assert_eq!(pool.root_count(), RECENT_ROOTS_CAP);
        assert_eq!(
            pool.checkpoint_count(),
            (pool.next_leaf_index() / CHECKPOINT_INTERVAL) as usize
        );
        for (n, root) in roots.iter().enumerate() {
            let in_fast = n + RECENT_ROOTS_CAP >= roots.len();
            let checkpoint = n > 0 && n % CHECKPOINT_INTERVAL as usize == 0;
            assert_eq!(
                pool.is_known_root(root),
                in_fast || checkpoint,
                "root after {n} deposits"
            );
        }

        // Exact 10,006 B layout (< 10,240 B one-CPI PDA allocation), re-init refusal, and strict encoding checks.
        assert_eq!(ANON_POOL_STATE_LEN, 10_006);
        assert!(ANON_POOL_STATE_LEN < 10_240);
        assert_eq!(
            AnonPoolState::init(&mut acct.clone()[..], &params).err(),
            Some(AnonPoolError::AlreadyInitialized)
        );
        let mut bad_idx = acct.clone();
        bad_idx[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
            .copy_from_slice(&((1u32 << ANON_POOL_DEPTH) + 1).to_le_bytes());
        assert!(AnonPoolState::load(&bad_idx[..]).is_none());
        // A ring slot not yet written must be zero under `load_strict` (one canonical encoding per state).
        let mut dirty_slot = acct.clone();
        dirty_slot[ANON_POOL_STATE_LEN - 1] = 1;
        assert!(AnonPoolState::load_strict(&dirty_slot[..]).is_none());
        let mut bad_disc = acct.clone();
        bad_disc[0] ^= 1;
        assert!(AnonPoolState::load(&bad_disc[..]).is_none());
        assert!(AnonPoolState::load(&acct[..acct.len() - 1]).is_none());
        let pool = AnonPoolState::load_strict(&acct[..]).unwrap();
        assert_eq!(pool.current_root(), *roots.last().unwrap());
        assert_eq!(pool.next_leaf_index(), RECENT_ROOTS_CAP as u32 + 6);
        assert_eq!(pool.qsag_vault(), &params.qsag_vault);
        assert_eq!(pool.qsag_program(), &params.qsag_program);
        // A funding vault with no pinned program, or the reverse, is not a pool.
        for (qsag_vault, qsag_program) in [([0x22; 32], [0u8; 32]), ([0u8; 32], [0x2B; 32])] {
            assert_eq!(
                AnonPoolState::new_boxed(&AnonPoolParams { qsag_vault, qsag_program, ..params }).err(),
                Some(AnonPoolError::UnpinnedQsagProgram)
            );
        }

        // Verify `#![no_std]` spend_ticket_nonce & redelegation_ticket_nonce match official blake3 crate.
        let want_spend_key = *blake3::hash(POOL_SPEND_NONCE_DOMAIN).as_bytes();
        let mut spend_blk = [0u8; 64];
        spend_blk[..32].copy_from_slice(pool.pool_id());
        assert_eq!(
            spend_ticket_nonce(pool.pool_id()),
            *blake3::keyed_hash(&want_spend_key, &spend_blk).as_bytes()
        );
        let redel = redelegation_ticket_nonce(pool.pool_id(), &[0x77; 32], 1);
        assert_ne!(redel, spend_ticket_nonce(pool.pool_id()));

        // Nullifier double-spend, depth pinning, pool_id pinning, spend-ticket enforcement, and denomination checks.
        let claim = PoolOpenClaim {
            pool_id: *pool.pool_id(),
            depth: pool.depth(),
            pool_root: roots[roots.len() - 10], // concurrent-deposit older root still in ring buffer!
            ticket_nonce: spend_ticket_nonce(pool.pool_id()),
            nullifier: [0x99; 32],
            chan_nym: [0x88; 32],
            channel_pda: [0x77; 32],
            amount: 100_000_000,
        };
        assert_eq!(pool.verify_open_claim(&claim, false), Ok(()));
        assert_eq!(
            pool.verify_open_claim(&claim, true),
            Err(AnonPoolError::NullifierAlreadySpent)
        );
        assert_eq!(
            pool.verify_open_claim(&PoolOpenClaim { depth: pool.depth() - 1, ..claim }, false),
            Err(AnonPoolError::DepthMismatch)
        );
        assert_eq!(
            pool.verify_open_claim(&PoolOpenClaim { pool_id: [0x99; 32], ..claim }, false),
            Err(AnonPoolError::PoolIdMismatch)
        );
        // A redelegation ticket_nonce MUST NOT open a new funded channel!
        assert_eq!(
            pool.verify_open_claim(&PoolOpenClaim { ticket_nonce: redel, ..claim }, false),
            Err(AnonPoolError::InvalidSpendTicketNonce)
        );
        assert_eq!(
            pool.verify_open_claim(&PoolOpenClaim { amount: 99_999_999, ..claim }, false),
            Err(AnonPoolError::DenominationMismatch)
        );
        assert_eq!(
            pool.verify_open_claim(&PoolOpenClaim { pool_root: empty_root, ..claim }, false),
            Err(AnonPoolError::UnknownRoot)
        );

        // Nullifier record pack/unpack & pool-scoped PDA seeds `[b"poolnull", pool_id, nullifier]`.
        let rec = PoolNullifierRecord {
            pool_id: *pool.pool_id(),
            nullifier: claim.nullifier,
            chan_nym: claim.chan_nym,
            channel_pda: claim.channel_pda,
            spent_slot: 123_456,
            bump: 253,
        };
        let seeds = PoolNullifierRecord::pda_seeds(pool.pool_id(), &claim.nullifier);
        assert_eq!(seeds[0], b"poolnull");
        assert_eq!(seeds[1], pool.pool_id());
        assert_eq!(seeds[2], &claim.nullifier);
        let mut nbuf = [0u8; PoolNullifierRecord::LEN];
        rec.pack(&mut nbuf).unwrap();
        assert_eq!(PoolNullifierRecord::unpack(&nbuf), Some(rec));
    }

    #[test]
    fn qsag_spend_atomic_1tx_wire_codec_and_mtu_fit() {
        let mut fake_ev80_sig = [0xABu8; QSAG_EV80_SIG_BYTES];
        fake_ev80_sig[0..4].copy_from_slice(&42u32.to_le_bytes());
        let mut ix = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        let (bound_pool, bound_leaf) = ([0x11u8; 32], [0x77u8; 32]);
        let n = encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            &bound_pool,
            &bound_leaf,
            100_000_000,
            &fake_ev80_sig,
            &mut ix,
        )
        .expect("encode Ev80-1TX");
        assert_eq!(n, 941);
        // 204 B Solana legacy tx envelope + 941 B ix = 1,145 B <= 1,232 B MTU!
        assert!(204 + n <= 1_232);

        let dec = decode_qsag_spend_atomic_1tx(&ix, QSAG_PROFILE_EV80_1TX).expect("decode");
        assert_eq!((dec.pool_id, dec.id_leaf), (bound_pool, bound_leaf));
        // The plain `SPEND_ATOMIC_1TX` opcode, whose signature covers no pool or leaf, and a
        // zero pool or leaf are not pool funding.
        let mut plain = ix;
        plain[0] = 1;
        assert!(decode_qsag_spend_atomic_1tx(&plain, QSAG_PROFILE_EV80_1TX).is_none());
        let mut unbound = ix;
        unbound[33..65].fill(0);
        assert!(decode_qsag_spend_atomic_1tx(&unbound, QSAG_PROFILE_EV80_1TX).is_none());
        assert_eq!(dec.amount, 100_000_000);
        assert_eq!(dec.leaf, 42);
        assert_eq!(dec.sig, &fake_ev80_sig[..]);

        // Out-of-range leaf >= 1024 rejected.
        fake_ev80_sig[0..4].copy_from_slice(&(QSAG_MAX_LEAVES as u32).to_le_bytes());
        assert!(encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            &bound_pool,
            &bound_leaf,
            100_000_000,
            &fake_ev80_sig,
            &mut ix
        )
        .is_none());

        let dom = qsag_migration_domain(&[1; 32], &[2; 32], &[3; 32]);
        let pool_id = [0x11; 32];
        let id_leaf = [0x77; 32];
        // Zero pool_id or id_leaf MUST fail closed!
        assert!(qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &[0; 32],
            &id_leaf,
            &[6; 32],
            100_000_000,
            42,
        )
        .is_none());
        assert!(qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &pool_id,
            &[0; 32],
            &[6; 32],
            100_000_000,
            42,
        )
        .is_none());
        let d1 = qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &pool_id,
            &id_leaf,
            &[6; 32],
            100_000_000,
            42,
        )
        .unwrap();
        let d2 = qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &pool_id,
            &id_leaf,
            &[6; 32],
            100_000_000,
            43,
        )
        .unwrap();
        let d_other_leaf = qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &pool_id,
            &[0x78; 32],
            &[6; 32],
            100_000_000,
            42,
        )
        .unwrap();
        let d_other_pool = qsag_pool_spend_digest_1tx(
            &dom,
            &[3; 32],
            QSAG_PROFILE_EV80_1TX,
            &[4; QSAG_EV80_N],
            &[5; QSAG_EV80_N],
            &[0x12; 32],
            &id_leaf,
            &[6; 32],
            100_000_000,
            42,
        )
        .unwrap();
        assert_ne!(d1, d2);
        assert_ne!(d1, d_other_leaf);
        assert_ne!(d1, d_other_pool);
        // Verify SBPFv3 static syscall hash for `sol_keccak256` matches Agave (`0xd7793abb`).
        assert_eq!(sol_syscall_hash(b"sol_keccak256"), 0xd779_3abb);
    }

    #[test]
    fn const_zero_hashes_match_blake3_and_insert_costs_depth_hashes() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        assert_eq!(ANON_POOL_ZERO_HASHES, compute_zero_hashes(blake3_compress_pair));
        assert_eq!(ANON_POOL_ZERO_HASHES[1], *blake3::hash(&[0u8; 64]).as_bytes());

        static CALLS: AtomicUsize = AtomicUsize::new(0);
        fn counting_pair(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
            CALLS.fetch_add(1, Ordering::Relaxed);
            blake3_compress_pair(l, r)
        }
        let mut acct = vec![0u8; ANON_POOL_STATE_LEN];
        let mut pool = AnonPoolState::init(
            &mut acct[..],
            &AnonPoolParams {
                pool_id: [0x31; 32],
                payment_mint: [0u8; 32],
                denomination: 1,
                qsag_vault: [0x32; 32],
                qsag_program: [0x2B; 32],
                depth: ANON_POOL_DEPTH as u8,
                bump: 255,
            },
        )
        .unwrap();
        let mut tree = SparseAnonPoolTree::new(ANON_POOL_DEPTH).unwrap();
        for i in 0..5u8 {
            CALLS.store(0, Ordering::Relaxed);
            let leaf = [i + 1; 32];
            let (_, root) = pool.insert_leaf_with(leaf, counting_pair).unwrap();
            // One `sol_blake3` per level: the empty-subtree roots are compile-time constants.
            assert_eq!(CALLS.load(Ordering::Relaxed), ANON_POOL_DEPTH);
            assert_eq!(root, tree.insert(leaf).unwrap().1);
        }
    }

    #[test]
    fn qsag_ev80_1tx_spend_funds_drgpool2_and_latches_belt_state() {
        use qsag_core::belt_latch::{
            BELT_LATCH_MAX_STATE_BYTES, BELT_LATCH_MIN_STATE_BYTES, BeltLatchFixedState,
        };
        use qsag_core::jorts_keccak::{
            EV80_N, EV80_SIG_BYTES, HostKeccak256, JORTS_KECCAK_TREE_HEIGHT, JortsKeccakProfile,
            JortsKeccakShamirQuorum, verify_jorts_ev80_wire,
        };

        let pool_id = [0x11u8; 32];
        let qsag_program = [0x22u8; 32];
        let qsag_vault = [0x33u8; 32];
        let genesis = [0x44u8; 32];
        let channel_pda = [0x55u8; 32];
        let denomination = 100_000_000u64; // 0.1 SOL fixed denomination

        let mut acct = vec![0u8; ANON_POOL_STATE_LEN];
        let mut pool = AnonPoolState::init(
            &mut acct[..],
            &AnonPoolParams {
                pool_id,
                payment_mint: [0u8; 32],
                denomination,
                qsag_vault,
                qsag_program: [0x2B; 32],
                depth: ANON_POOL_DEPTH as u8,
                bump: 254,
            },
        )
        .unwrap();
        let deposited_leaf = [0x77u8; 32];
        let (_, root_after_deposit) = pool.insert_leaf(deposited_leaf).unwrap();

        // 2-of-3 `qsag` Ev80-1TX quorum signs a 1-TX atomic pool spend funding `(pool_id, id_leaf, channel_pda)`.
        let mut quorum =
            JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [0x2A; 32], 2, 3, 2)
                .unwrap();
        let pk_bytes = quorum.public_key().to_bytes();
        let pk_seed: &[u8; EV80_N] = pk_bytes[..EV80_N].try_into().unwrap();
        let pk_root: &[u8; EV80_N] = pk_bytes[EV80_N..2 * EV80_N].try_into().unwrap();

        let domain = qsag_migration_domain(&genesis, &qsag_program, &qsag_vault);
        let leaf = 0u32;
        let spend_digest = qsag_pool_spend_digest_1tx(
            &domain,
            &qsag_vault,
            QSAG_PROFILE_EV80_1TX,
            pk_seed,
            pk_root,
            &pool_id,
            &deposited_leaf,
            &channel_pda,
            denomination,
            leaf,
        )
        .unwrap();

        let (signed_leaf, sig) = quorum.sign_quorum(&[0, 2], &[0, 1, 2], &spend_digest).unwrap();
        assert_eq!(signed_leaf, 0);
        let raw_sig = sig.to_bytes();
        assert_eq!(raw_sig.len(), EV80_SIG_BYTES);

        // Encode into the exact 941 B `SPEND_ATOMIC_1TX_POOL` instruction and verify via `verify_jorts_ev80_wire`.
        let mut ix = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        let ix_len = encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            &pool_id,
            &deposited_leaf,
            denomination,
            &raw_sig,
            &mut ix,
        )
        .unwrap();
        assert_eq!(ix_len, 941);
        let dec = decode_qsag_spend_atomic_1tx(&ix, QSAG_PROFILE_EV80_1TX).unwrap();
        assert_eq!((dec.pool_id, dec.id_leaf), (pool_id, deposited_leaf));
        let sig_arr: &[u8; EV80_SIG_BYTES] = dec.sig.try_into().unwrap();
        assert_eq!(
            verify_jorts_ev80_wire(&HostKeccak256, pk_seed, pk_root, &spend_digest, sig_arr),
            Some(0)
        );
        // Substituting attacker's `id_leaf` against the same one-time Jorts signature MUST FAIL (B-P1-7)!
        let hijacked_digest = qsag_pool_spend_digest_1tx(
            &domain,
            &qsag_vault,
            QSAG_PROFILE_EV80_1TX,
            pk_seed,
            pk_root,
            &pool_id,
            &[0xEEu8; 32],
            &channel_pda,
            denomination,
            leaf,
        )
        .unwrap();
        assert_eq!(
            verify_jorts_ev80_wire(&HostKeccak256, pk_seed, pk_root, &hijacked_digest, sig_arr),
            None
        );

        // Verify `BeltLatchFixedState` transitions from 49 B idle -> 125 B latched and blocks replay.
        let mut latch = BeltLatchFixedState::new_empty();
        let mut buf = [0u8; BELT_LATCH_MAX_STATE_BYTES];
        let idle_len = latch.encode_into(&mut buf).unwrap();
        assert_eq!(idle_len, BELT_LATCH_MIN_STATE_BYTES); // 49 B idle!
        assert_eq!(&buf[..8], b"QSAGBLT1");

        let mut salt32 = [0u8; 32];
        salt32[..EV80_N].copy_from_slice(&dec.sig[8..8 + EV80_N]);
        latch
            .bind_consensus_slot(JORTS_KECCAK_TREE_HEIGHT, dec.leaf.into(), &spend_digest, &salt32, &[])
            .unwrap();
        let latched_len = latch.encode_into(&mut buf).unwrap();
        assert_eq!(latched_len, 125); // 125 B latched!
        assert_eq!(BeltLatchFixedState::decode_exact(&buf[..latched_len]), Some(latch));

        // Replaying leaf 0 on BeltLatchFixedState is rejected!
        assert!(latch
            .bind_consensus_slot(JORTS_KECCAK_TREE_HEIGHT, 0, &spend_digest, &salt32, &[])
            .is_err());

        // Pool open claim verifies on fresh nullifier and rejects double-spend.
        let claim = PoolOpenClaim {
            pool_id,
            depth: ANON_POOL_DEPTH as u8,
            pool_root: root_after_deposit,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier: [0x66; 32],
            chan_nym: [0x88; 32],
            channel_pda,
            amount: dec.amount,
        };
        assert_eq!(pool.verify_open_claim(&claim, false), Ok(()));
        assert_eq!(
            pool.verify_open_claim(&claim, true),
            Err(AnonPoolError::NullifierAlreadySpent)
        );
    }

    #[test]
    fn zero_copy_pool_ops_match_boxed_byte_for_byte_and_codecs_roundtrip() {
        let pool_id = [0x42u8; 32];
        let qsag_vault = [0x24u8; 32];
        let denom = 50_000_000u64;
        let params = AnonPoolParams {
            pool_id,
            payment_mint: [0u8; 32],
            denomination: denom,
            qsag_vault,
            qsag_program: [0x2B; 32],
            depth: ANON_POOL_FAST_DEPTH as u8,
            bump: 251,
        };

        let mut boxed_pool = AnonPoolState::new_boxed(&params).unwrap();
        // Already-initialized buffer (non-zero discriminator) MUST fail closed!
        let mut dirty_buf = vec![0xFFu8; ANON_POOL_STATE_LEN];
        assert_eq!(
            AnonPoolState::init(&mut dirty_buf[..], &params).err(),
            Some(AnonPoolError::AlreadyInitialized)
        );
        let mut raw_buf = vec![0u8; ANON_POOL_STATE_LEN];
        let mut slice_pool = AnonPoolState::init(&mut raw_buf[..], &params).unwrap();
        let init_root = slice_pool.current_root();
        assert_eq!(init_root, boxed_pool.current_root());
        assert_eq!(slice_pool.as_bytes(), boxed_pool.as_bytes());

        // Insert > RECENT_ROOTS_CAP leaves to exercise frontier, ring wraparound and checkpoints.
        let mut roots = Vec::new();
        roots.push(init_root);
        for i in 0u32..(RECENT_ROOTS_CAP as u32 + 12) {
            let mut leaf = [0u8; 32];
            leaf[..4].copy_from_slice(&(i + 1).to_le_bytes());
            leaf[31] = 0x5C;
            let (idx_b, root_b) = boxed_pool.insert_leaf(leaf).unwrap();
            let (idx_s, root_s) = slice_pool
                .insert_leaf_with(leaf, blake3_compress_pair)
                .unwrap();
            assert_eq!(idx_b, idx_s);
            assert_eq!(root_b, root_s);
            roots.push(root_s);
        }
        assert_eq!(slice_pool.as_bytes(), boxed_pool.as_bytes());
        let hdr = slice_pool.header();
        assert_eq!(hdr.pool_id, pool_id);
        assert_eq!(hdr.depth, ANON_POOL_FAST_DEPTH as u8);
        assert_eq!(hdr.next_leaf_index, RECENT_ROOTS_CAP as u32 + 12);

        let claim = PoolOpenClaim {
            pool_id,
            depth: ANON_POOL_FAST_DEPTH as u8,
            pool_root: roots[roots.len() - 5],
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier: [0xA1; 32],
            chan_nym: [0xB2; 32],
            channel_pda: [0xC3; 32],
            amount: denom,
        };
        let ro_pool = AnonPoolState::load_strict(&raw_buf[..]).unwrap();
        assert_eq!(ro_pool.verify_open_claim(&claim, false), Ok(()));
        assert_eq!(
            ro_pool.verify_open_claim(&claim, true),
            Err(AnonPoolError::NullifierAlreadySpent)
        );
        assert_eq!(
            ro_pool.verify_open_claim(
                &PoolOpenClaim {
                    depth: ANON_POOL_FAST_DEPTH as u8 - 1,
                    ..claim
                },
                false,
            ),
            Err(AnonPoolError::DepthMismatch)
        );
        assert_eq!(
            ro_pool.verify_open_claim(
                &PoolOpenClaim {
                    pool_root: init_root,
                    ..claim
                },
                false,
            ),
            Err(AnonPoolError::UnknownRoot)
        );

        // Instruction argument codecs roundtrip.
        let init_args = InitAnonPoolArgs {
            pool_id,
            payment_mint: [0u8; 32],
            denomination: denom,
            qsag_vault,
            qsag_program: [0x2B; 32],
            depth: ANON_POOL_DEPTH as u8,
            gate: GATE,
        };
        let enc_init = init_args.encode_bytes();
        assert_eq!(enc_init.len(), 1 + 201);
        assert_eq!(enc_init[0], crate::protocol::ix::INIT_ANON_POOL);
        assert_eq!(InitAnonPoolArgs::decode(&enc_init[1..]), Some(init_args));
        assert!(InitAnonPoolArgs::decode(&enc_init[1..enc_init.len() - 1]).is_none());

        let dep_args = DepositAnonPoolLeafArgs {
            funding_mode: DEPOSIT_MODE_QSAG_ATOMIC_1TX,
            id_leaf: [0x77; 32],
        };
        let enc_dep = dep_args.encode_bytes();
        assert_eq!(enc_dep[0], crate::protocol::ix::DEPOSIT_ANON_POOL_LEAF);
        assert_eq!(DepositAnonPoolLeafArgs::decode(&enc_dep[1..]), Some(dep_args));
        assert!(DepositAnonPoolLeafArgs::decode(&[2u8; 33]).is_none());

        let open_args =
            OpenAnonPoolTabArgs { claim, terms: pool_tab_terms(), refund_owner: [0xF6; 32] };
        let enc_open = open_args.encode_bytes();
        assert_eq!(enc_open.len(), 1 + 325);
        assert_eq!(enc_open[0], crate::protocol::ix::OPEN_ANON_POOL_TAB);
        let dec_open = OpenAnonPoolTabArgs::decode(&enc_open[1..]).unwrap();
        assert_eq!(dec_open, open_args);
        assert_eq!(dec_open.claim, claim);
        assert_eq!(&enc_open[1..1 + POOL_OPEN_CLAIM_BYTES], &claim.to_bytes()[..]);
        assert!(OpenAnonPoolTabArgs::decode(&enc_open[1..enc_open.len() - 1]).is_none());
    }

    #[test]
    fn checkpoint_ring_outlasts_a_4095_deposit_eviction_flood() {
        let params = AnonPoolParams {
            pool_id: [0x11; 32],
            payment_mint: [0; 32],
            denomination: 1,
            qsag_vault: [0x22; 32],
            qsag_program: [0x2B; 32],
            depth: ANON_POOL_DEPTH as u8,
            bump: 254,
        };
        let mut boxed = AnonPoolState::new_boxed(&params).unwrap();
        let mut raw = vec![0u8; ANON_POOL_STATE_LEN];
        let mut slice = AnonPoolState::init(&mut raw[..], &params).unwrap();
        let mut tree = SparseAnonPoolTree::new(ANON_POOL_DEPTH).unwrap();

        let make_leaf = |n_1based: u32| -> [u8; 32] {
            let mut l = [0u8; 32];
            l[..4].copy_from_slice(&n_1based.to_le_bytes());
            l[31] = 0x5A;
            l
        };
        let insert = |boxed: &mut AnonPoolState<Box<[u8]>>,
                          slice: &mut AnonPoolState<&mut [u8]>,
                          tree: &mut SparseAnonPoolTree|
         -> u32 {
            let l = make_leaf(boxed.next_leaf_index() + 1);
            let got = boxed.insert_leaf(l).unwrap();
            assert_eq!(slice.insert_leaf_with(l, blake3_compress_pair), Ok(got));
            if tree.len() < 300 {
                assert_eq!(tree.insert(l), Ok(got));
            }
            got.0
        };

        // An honest deposit at index 5; its prover waits for the checkpoint covering it.
        for _ in 0..5 {
            insert(&mut boxed, &mut slice, &mut tree);
        }
        let honest = insert(&mut boxed, &mut slice, &mut tree);
        let honest_leaf = make_leaf(honest + 1);
        assert_eq!(honest, 5);
        assert_eq!(boxed.checkpoint_root_covering(honest), None);
        assert_eq!(boxed.checkpoint_deposit_count_covering(honest), None);
        while boxed.next_leaf_index() < CHECKPOINT_INTERVAL {
            insert(&mut boxed, &mut slice, &mut tree);
        }
        let named = boxed
            .checkpoint_root_covering(honest)
            .expect("checkpoint after 64 deposits");
        assert_eq!(named, boxed.current_root());
        assert_eq!(boxed.checkpoint_deposit_count_covering(honest), Some(64));

        // While the prover proves, an attacker floods deposits: the fast ring forgets `named`
        // after `RECENT_ROOTS_CAP` of them, the checkpoint ring only after `64 * 64`.
        let flood_start = boxed.next_leaf_index();
        let lifetime = CHECKPOINT_INTERVAL * CHECKPOINT_ROOTS_CAP as u32;
        while boxed.next_leaf_index() < flood_start + lifetime - 1 {
            insert(&mut boxed, &mut slice, &mut tree);
            assert!(
                boxed.is_known_root(&named),
                "evicted after {} deposits",
                boxed.next_leaf_index() - flood_start
            );
            // Spot-check SparseAnonPoolTree::opening_at against newest checkpoint even mid-flood
            // when `next_leaf_index` is NOT a checkpoint boundary (e.g. 65, 130, 197, 250).
            let n = boxed.next_leaf_index();
            if matches!(n, 65 | 130 | 197 | 250) {
                let ckpt_n = boxed.checkpoint_deposit_count_covering(honest).unwrap();
                let ckpt_root = boxed.checkpoint_root_covering(honest).unwrap();
                assert_ne!(ckpt_root, boxed.current_root());
                let (sibs, dirs, root) = tree.opening_at(honest, ckpt_n).unwrap();
                assert_eq!(root, ckpt_root);
                assert!(verify_merkle_inclusion_with(
                    &honest_leaf,
                    &sibs,
                    &dirs,
                    &ckpt_root,
                    blake3_compress_pair
                ));
            }
        }
        assert!(slice.is_known_root(&named));
        insert(&mut boxed, &mut slice, &mut tree);
        assert!(!boxed.is_known_root(&named), "the 4,096th deposit evicts it");
        assert!(!slice.is_known_root(&named));
        // The newest checkpoint covering the deposit is always held; boxed and slice stay byte-identical.
        let newest = boxed.checkpoint_root_covering(honest).unwrap();
        assert!(boxed.is_known_root(&newest));
        assert_eq!(boxed.checkpoint_root_covering(boxed.next_leaf_index()), None);
        assert_eq!(boxed.as_bytes(), slice.as_bytes());
        assert_eq!(AnonPoolState::load_strict(slice.as_bytes()).map(|s| s.current_root()), Some(boxed.current_root()));
    }

    fn test_claim() -> PoolOpenClaim {
        PoolOpenClaim {
            pool_id: [0x11; 32],
            depth: 20,
            pool_root: [0x21; 32],
            ticket_nonce: [0x31; 32],
            nullifier: [0x41; 32],
            chan_nym: [0x51; 32],
            channel_pda: [0x61; 32],
            amount: 7,
        }
    }

    fn receipt(vk: &[u8; 32], root: &[u8; 32]) -> [u8; ZK_RECEIPT_BYTES] {
        let mut r = [0u8; ZK_RECEIPT_BYTES];
        r[..8].copy_from_slice(&ZK_RECEIPT_MAGIC);
        r[8..40].copy_from_slice(vk);
        r[40..72].copy_from_slice(root);
        r[72..74].copy_from_slice(&1u16.to_le_bytes());
        r[74] = ZK_RECEIPT_TIER;
        r[76..80].copy_from_slice(&40_000u32.to_le_bytes());
        r
    }

    #[test]
    fn spend_statement_layout_matches_the_verifier_public_io_encoding() {
        let claim = test_claim();
        let program = [0xA9u8; 32];
        let mut pre = Vec::new();
        pre.extend_from_slice(POOL_SPEND_BINDING_DOMAIN);
        pre.extend_from_slice(&program);
        pre.extend_from_slice(&claim.to_bytes());
        let binding = keccak256(&pre);
        assert_eq!(claim.spend_binding(&program), binding);

        // `dsig_solana_sbf::prover::encode_public_io`: count, then `(index, value)` pairs.
        let words = claim.spend_public_words(&program);
        let mut block = Vec::new();
        block.extend_from_slice(&12u16.to_le_bytes());
        for (i, w) in words.iter().enumerate() {
            block.extend_from_slice(&(i as u16).to_le_bytes());
            block.extend_from_slice(&w.to_le_bytes());
        }
        assert_eq!(&claim.spend_public_io(&program)[..], &block[..]);
        let value_bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(&value_bytes[..32], &claim.pool_root[..]);
        assert_eq!(&value_bytes[32..64], &claim.nullifier[..]);
        assert_eq!(&value_bytes[64..], &binding[..]);

        // `dsig_solana_sbf::slab::compute_statements_root` for `B = 1`.
        let mut root_in = vec![1u8, 0];
        root_in.extend_from_slice(&keccak256(&block));
        assert_eq!(claim.spend_statements_root(&program), keccak256(&root_in));

        // Every claim field and the program move the statement.
        let base = claim.spend_statements_root(&program);
        let variants = [
            PoolOpenClaim { pool_id: [0x12; 32], ..claim },
            PoolOpenClaim { depth: 19, ..claim },
            PoolOpenClaim { pool_root: [0x22; 32], ..claim },
            PoolOpenClaim { ticket_nonce: [0x32; 32], ..claim },
            PoolOpenClaim { nullifier: [0x42; 32], ..claim },
            PoolOpenClaim { chan_nym: [0x52; 32], ..claim },
            PoolOpenClaim { channel_pda: [0x62; 32], ..claim },
            PoolOpenClaim { amount: 8, ..claim },
        ];
        for v in &variants {
            assert_ne!(v.spend_statements_root(&program), base);
        }
        assert_ne!(claim.spend_statements_root(&[0xAA; 32]), base);
    }

    #[test]
    fn spend_receipt_gate_accepts_only_the_pinned_verifier_key_and_statement() {
        let claim = test_claim();
        let program = [0xA9u8; 32];
        let root = claim.spend_statements_root(&program);
        let good = receipt(&GATE.spend_vk_digest, &root);
        let check = |from: &[u8; 32], r: &[u8]| check_spend_receipt(&GATE, &claim, &program, from, r);
        assert_eq!(check(&GATE.verifier_program, &good), Ok(()));

        // Return data set by any other program, truncated, or with another magic.
        assert_eq!(check(&program, &good), Err(AnonPoolError::SpendReceiptMissing));
        assert_eq!(check(&GATE.verifier_program, &[]), Err(AnonPoolError::SpendReceiptMissing));
        assert_eq!(
            check(&GATE.verifier_program, &good[..79]),
            Err(AnonPoolError::SpendReceiptMissing)
        );
        let mut bad = good;
        bad[7] = b'1';
        assert_eq!(check(&GATE.verifier_program, &bad), Err(AnonPoolError::SpendReceiptMissing));
        let mut bad = good;
        bad[75] = 1;
        assert_eq!(check(&GATE.verifier_program, &bad), Err(AnonPoolError::SpendReceiptMissing));

        // A verified proof of some other circuit.
        assert_eq!(
            check(&GATE.verifier_program, &receipt(&[0x7D; 32], &root)),
            Err(AnonPoolError::SpendReceiptVkMismatch)
        );

        // The pinned circuit proven for another claim, another program, a batch, or another tier.
        let other = PoolOpenClaim { channel_pda: [0x62; 32], ..claim };
        assert_eq!(
            check(
                &GATE.verifier_program,
                &receipt(&GATE.spend_vk_digest, &other.spend_statements_root(&program))
            ),
            Err(AnonPoolError::SpendReceiptStatementMismatch)
        );
        assert_eq!(
            check_spend_receipt(&GATE, &claim, &[0xAA; 32], &GATE.verifier_program, &good),
            Err(AnonPoolError::SpendReceiptStatementMismatch)
        );
        let mut bad = good;
        bad[72] = 2;
        assert_eq!(
            check(&GATE.verifier_program, &bad),
            Err(AnonPoolError::SpendReceiptStatementMismatch)
        );
        let mut bad = good;
        bad[74] = 2;
        assert_eq!(
            check(&GATE.verifier_program, &bad),
            Err(AnonPoolError::SpendReceiptStatementMismatch)
        );
    }

    #[test]
    fn vault_pins_its_spend_gate_and_refuses_a_zero_one() {
        let pool_id = [0x9Bu8; 32];
        let mut vault = PoolVaultState::new_boxed(&pool_id, 250, &GATE).unwrap();
        assert_eq!(vault.as_bytes().len(), 136);
        assert_eq!(vault.spend_gate(), GATE);
        assert_eq!((vault.pool_id(), vault.bump()), (&pool_id, 250));
        vault.set_liability_lamports(5);
        vault.set_total_deposits(2);
        vault.set_total_opens(1);
        let loaded = PoolVaultState::load(vault.as_bytes()).unwrap();
        assert_eq!(
            (loaded.liability_lamports(), loaded.total_deposits(), loaded.total_opens()),
            (5, 2, 1)
        );
        assert_eq!(loaded.spend_gate(), GATE);

        for gate in [
            PoolSpendGate { verifier_program: [0; 32], ..GATE },
            PoolSpendGate { spend_vk_digest: [0; 32], ..GATE },
        ] {
            assert_eq!(
                PoolVaultState::new_boxed(&pool_id, 250, &gate).err(),
                Some(AnonPoolError::InvalidSpendGate)
            );
        }
        assert_eq!(
            PoolVaultState::new_boxed(&[0; 32], 250, &GATE).err(),
            Some(AnonPoolError::ZeroPoolId)
        );
        assert_eq!(
            PoolVaultState::init(vault.as_bytes().to_vec(), &pool_id, 250, &GATE).err(),
            Some(AnonPoolError::AlreadyInitialized)
        );
        let mut raw = vault.as_bytes().to_vec();
        raw[vault_off::SPEND_VK_DIGEST..].fill(0);
        assert!(PoolVaultState::load(&raw[..]).is_none());
        let mut raw = vault.as_bytes().to_vec();
        raw[vault_off::PAD] = 1;
        assert!(PoolVaultState::load(&raw[..]).is_none());
        assert!(PoolVaultState::load(&raw[..135]).is_none());
    }

    #[test]
    fn quad_pool_matches_sparse_quad_tree_and_keeps_both_root_rings() {
        use crate::pool_spend::{pool_note, quad_path_root, SparseQuadPoolTree};

        let params = AnonPoolParams {
            pool_id: [0x51; 32],
            payment_mint: [0; 32],
            denomination: 1_000_000,
            qsag_vault: [0x52; 32],
            qsag_program: [0x2B; 32],
            depth: POOL_QUAD_DEPTH as u8,
            bump: 254,
        };
        // Depth is bounded per tree kind.
        assert_eq!(
            AnonPoolState::new_boxed_quad(&AnonPoolParams { depth: 11, ..params }).unwrap_err(),
            AnonPoolError::InvalidDepth
        );
        let mut pool = AnonPoolState::new_boxed_quad(&params).unwrap();
        assert_eq!(pool.tree(), PoolTree::TurboShakeQuad);
        assert_eq!(pool.capacity(), 1 << 20);
        assert_eq!(pool.current_root(), POOL_QUAD_ZERO_HASHES[POOL_QUAD_DEPTH]);
        assert!(AnonPoolState::load_strict(pool.as_bytes()).is_some());
        // A binary insert is refused on a 4-ary pool, and the reverse.
        assert_eq!(
            pool.insert_leaf_with([1; 32], blake3_compress_pair).unwrap_err(),
            AnonPoolError::TreeKindMismatch
        );
        let mut binary = AnonPoolState::new_boxed(&AnonPoolParams { depth: 20, ..params }).unwrap();
        assert_eq!(binary.insert_leaf_quad([1; 32]).unwrap_err(), AnonPoolError::TreeKindMismatch);
        assert_eq!(pool.insert_leaf_quad([0; 32]).unwrap_err(), AnonPoolError::ZeroLeaf);

        let mut tree = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
        let total = QUAD_RECENT_ROOTS_CAP as u32 + 40;
        let mut roots = alloc::vec![pool.current_root()];
        let mut leaves = alloc::vec![];
        for i in 0..total {
            let note = pool_note(&[i as u8; 32], &[(i >> 8) as u8 ^ 0x77; 32]);
            let (idx, root) = pool.insert_leaf_quad(note.leaf).unwrap();
            assert_eq!((idx, root), tree.insert(note.leaf).unwrap());
            assert_eq!(pool.current_root(), root);
            roots.push(root);
            leaves.push(note.leaf);
        }
        assert_eq!(pool.next_leaf_index(), total);
        assert_eq!(pool.root_count(), QUAD_RECENT_ROOTS_CAP);
        assert_eq!(pool.header().root_count(), QUAD_RECENT_ROOTS_CAP);
        assert!(AnonPoolState::load_strict(pool.as_bytes()).is_some());

        // The fast ring holds the last `QUAD_RECENT_ROOTS_CAP` roots; checkpoints outlive it.
        for (n, root) in roots.iter().enumerate() {
            let in_fast = n + QUAD_RECENT_ROOTS_CAP >= roots.len();
            let is_ckpt = n > 0 && n % CHECKPOINT_INTERVAL as usize == 0;
            assert_eq!(pool.is_known_root(root), in_fast || is_ckpt, "root after {n} deposits");
        }
        assert!(!pool.is_known_root(&[0u8; 32]));

        // A depositor proves against the checkpoint covering its leaf, after later deposits.
        let ckpt = pool.checkpoint_root_covering(5).unwrap();
        let count = pool.checkpoint_deposit_count_covering(5).unwrap();
        let (path, root) = tree.opening_at(5, count).unwrap();
        assert_eq!(root, ckpt);
        assert_eq!(quad_path_root(&leaves[5], &path), ckpt);
        assert!(pool.is_known_root(&ckpt));
    }

    #[test]
    fn precomputed_spend_nonce_matches_blake3() {
        let pool_id = [0x9Bu8; 32];
        let expected_key = *blake3::hash(POOL_SPEND_NONCE_DOMAIN).as_bytes();
        let mut msg = [0u8; 64];
        msg[..32].copy_from_slice(&pool_id);
        let expected = *blake3::keyed_hash(&expected_key, &msg).as_bytes();
        assert_eq!(spend_ticket_nonce(&pool_id), expected);
    }
}
