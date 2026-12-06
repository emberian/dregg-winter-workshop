// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `#![no_std]` `DRGPOOL1` anonymous `sol_blake3` Merkle pool (`D = 20`, `1,048,576` leaves,
//! `255`-root ring buffer), `[b"poolnull", pool_id, nullifier]` single-use spend verifier, and `qsag`
//! `PQVAULT2` `SPEND_ATOMIC_1TX` (`Ev80-1TX` / `Cat1-1TX`) atomic pool-funding wire helpers.
//!
//! All hash operations accept an injectable [`Blake3PairFn`] so Solana SBF programs call native
//! `sol_blake3::hashv(&[left, right])` directly while host and `#![no_std]` callers use the
//! built-in bit-identical single-chunk root BLAKE3 compression [`blake3_compress_pair`].

#[cfg(feature = "alloc")]
use alloc::collections::BTreeMap;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::keccak256;

/// Two-input 64-byte BLAKE3 compression (`BLAKE3(left || right)`), matching Solana
/// `sol_blake3::hashv(&[left, right])` and `panzk-passkey`'s in-circuit BLAKE3 gadget.
pub type Blake3PairFn = fn(&[u8; 32], &[u8; 32]) -> [u8; 32];

/// Account discriminator for [`AnonPoolState`] (`8` bytes).
pub const POOL_DISC: [u8; 8] = *b"DRGPOOL1";
/// Account discriminator for [`PoolVaultState`] (`8` bytes).
pub const POOL_VAULT_DISC: [u8; 8] = *b"DRGPVLT1";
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
/// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX` instruction in the same Solana transaction.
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
/// Ring-buffer capacity of recent roots (`255` fits in `u8` `root_cursor`/`root_count` while
/// keeping `AnonPoolState::LEN = 8,920 B < 10,240 B` Solana PDA `create_account` ceiling, so up
/// to `254` concurrent deposits never invalidate an in-flight browser `DRGDEL02` proof).
pub const RECENT_ROOTS_CAP: usize = 255;

/// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX` instruction opcode.
pub const QSAG_OP_SPEND_ATOMIC_1TX: u8 = 1;
/// `qsag` `Ev80-1TX` vault profile ID (`n = 20`, `868 B` signature, `877 B` ix data).
pub const QSAG_PROFILE_EV80_1TX: u8 = 1;
/// `qsag` `Cat1-1TX` vault profile ID (`n = 16`, `696 B` signature, `705 B` ix data).
pub const QSAG_PROFILE_CAT1_1TX: u8 = 4;
pub const QSAG_EV80_N: usize = 20;
pub const QSAG_CAT1_N: usize = 16;
pub const QSAG_EV80_SIG_BYTES: usize = 868;
pub const QSAG_CAT1_SIG_BYTES: usize = 696;
pub const QSAG_MAX_LEAVES: usize = 1 << 10;
/// Exact `SPEND_ATOMIC_1TX` instruction length for `Ev80-1TX`: `1 (op) + 8 (amount) + 868 (sig)`.
pub const QSAG_EV80_SPEND_IX_BYTES: usize = 1 + 8 + QSAG_EV80_SIG_BYTES;
/// Exact `SPEND_ATOMIC_1TX` instruction length for `Cat1-1TX`: `1 (op) + 8 (amount) + 696 (sig)`.
pub const QSAG_CAT1_SPEND_IX_BYTES: usize = 1 + 8 + QSAG_CAT1_SIG_BYTES;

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
const BLAKE3_MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const BLAKE3_ROOT_SINGLE_FLAGS: u32 = 0x0b; // CHUNK_START | CHUNK_END | ROOT
const BLAKE3_KEYED_ROOT_SINGLE_FLAGS: u32 = 0x1b; // CHUNK_START | CHUNK_END | ROOT | KEYED_HASH

#[inline]
fn blake3_g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

#[inline]
fn blake3_round(s: &mut [u32; 16], m: &[u32; 16]) {
    blake3_g(s, 0, 4, 8, 12, m[0], m[1]);
    blake3_g(s, 1, 5, 9, 13, m[2], m[3]);
    blake3_g(s, 2, 6, 10, 14, m[4], m[5]);
    blake3_g(s, 3, 7, 11, 15, m[6], m[7]);
    blake3_g(s, 0, 5, 10, 15, m[8], m[9]);
    blake3_g(s, 1, 6, 11, 12, m[10], m[11]);
    blake3_g(s, 2, 7, 8, 13, m[12], m[13]);
    blake3_g(s, 3, 4, 9, 14, m[14], m[15]);
}

fn blake3_compress_single_block(cv: &[u32; 8], msg: &[u8], flags: u32) -> [u8; 32] {
    debug_assert!(msg.len() <= 64);
    let mut padded = [0u8; 64];
    padded[..msg.len()].copy_from_slice(msg);
    let mut m = [0u32; 16];
    for i in 0..16 {
        m[i] = u32::from_le_bytes([
            padded[4 * i],
            padded[4 * i + 1],
            padded[4 * i + 2],
            padded[4 * i + 3],
        ]);
    }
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
        msg.len() as u32,
        flags,
    ];
    for r in 0..7 {
        blake3_round(&mut s, &m);
        if r < 6 {
            let mut next = [0u32; 16];
            for i in 0..16 {
                next[i] = m[BLAKE3_MSG_PERM[i]];
            }
            m = next;
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        let w = s[i] ^ s[i + 8];
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn blake3_keyed_short(key: &[u8; 32], msg: &[u8]) -> [u8; 32] {
    let mut cv = [0u32; 8];
    for i in 0..8 {
        cv[i] = u32::from_le_bytes([
            key[4 * i],
            key[4 * i + 1],
            key[4 * i + 2],
            key[4 * i + 3],
        ]);
    }
    blake3_compress_single_block(&cv, msg, BLAKE3_KEYED_ROOT_SINGLE_FLAGS)
}

/// Pure `#![no_std]` single-chunk 64-byte root BLAKE3 compression (`BLAKE3(left || right)`),
/// used exclusively for `sol_blake3`-exact Merkle internal nodes.
pub fn blake3_compress_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[..32].copy_from_slice(left);
    block[32..].copy_from_slice(right);
    blake3_compress_single_block(&BLAKE3_IV, &block, BLAKE3_ROOT_SINGLE_FLAGS)
}

/// Canonical `#![no_std]` single-spend `ticket_nonce` for `pool_id`:
/// `BLAKE3_KEYED(BLAKE3("DRGDEL02/SPEND-TICKET/v1"), pool_id || 0^32)`.
///
/// Bit-identical to `panzk_passkey::statement::spend_ticket_nonce`.
pub fn spend_ticket_nonce(pool_id: &[u8; 32]) -> [u8; 32] {
    let key = blake3_compress_single_block(
        &BLAKE3_IV,
        POOL_SPEND_NONCE_DOMAIN,
        BLAKE3_ROOT_SINGLE_FLAGS,
    );
    let mut block = [0u8; 64];
    block[..32].copy_from_slice(pool_id);
    blake3_keyed_short(&key, &block)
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
    InvalidSpendTicketNonce,
    ZeroLeaf,
    PoolFull,
    UnknownRoot,
    NullifierAlreadySpent,
    ZeroNullifier,
    ZeroChanNym,
    ZeroChannelPda,
    DenominationMismatch,
}

/// Public claim checked when opening an unlinkable channel from `DRGPOOL1` via a verified
/// `DRGDEL02` anonymous-pool proof and `qsag` `SPEND_ATOMIC_1TX` pool funding.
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

/// Compact header view of an on-chain `DRGPOOL1` [`AnonPoolState`] (`120 B`, safe on SBF stack).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolHeader {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub depth: u8,
    pub root_cursor: u8,
    pub root_count: u8,
    pub bump: u8,
    pub next_leaf_index: u32,
}

impl AnonPoolHeader {
    #[inline]
    pub const fn capacity(&self) -> u32 {
        1u32 << self.depth
    }
}

/// On-chain `DRGPOOL1` incremental `sol_blake3` Merkle pool account (`8,920 B`, `#![no_std]`,
/// zero heap) holding a `D`-level (`D <= 20`) frontier and a `255`-entry recent-root ring buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolState {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    /// Fixed deposit and channel-open denomination (prevents deposit/open amount correlation).
    pub denomination: u64,
    /// Authorized `qsag` `PQVAULT2` treasury PDA that funds pool spends via `SPEND_ATOMIC_1TX`.
    pub qsag_vault: [u8; 32],
    /// Tree depth `D` in `1..=ANON_POOL_DEPTH` (default `20`, fast `10`).
    pub depth: u8,
    /// Ring-buffer slot index of the most recent root (`0..RECENT_ROOTS_CAP`).
    pub root_cursor: u8,
    /// Number of valid roots currently held in `recent_roots` (`1..=RECENT_ROOTS_CAP`).
    pub root_count: u8,
    pub bump: u8,
    /// Next leaf index to insert (`0..=(1 << depth)`).
    pub next_leaf_index: u32,
    /// Incremental left-sibling frontier (`frontier[lvl]` holds the left child when bit `lvl` of
    /// `next_leaf_index` is `1`).
    pub frontier: [[u8; 32]; ANON_POOL_DEPTH],
    /// Ring buffer of the last `255` valid `sol_blake3` pool roots.
    pub recent_roots: [[u8; 32]; RECENT_ROOTS_CAP],
}

impl AnonPoolState {
    /// Exact packed account size in bytes (`8,920 B` at `RECENT_ROOTS_CAP = 255`).
    pub const LEN: usize =
        8 + 32 + 32 + 8 + 32 + 1 + 1 + 1 + 1 + 4 + ANON_POOL_DEPTH * 32 + RECENT_ROOTS_CAP * 32;
    const FRONTIER_OFF: usize = 120;
    const ROOTS_OFF: usize = Self::FRONTIER_OFF + ANON_POOL_DEPTH * 32;

    /// Zero-stack in-place initializer for Solana SBF (`0 B` heap, `< 256 B` stack): writes an
    /// empty `DRGPOOL1` account directly into `dst` and returns its initial empty Merkle root.
    #[allow(clippy::too_many_arguments)]
    pub fn init_in_place(
        dst: &mut [u8],
        pool_id: [u8; 32],
        payment_mint: [u8; 32],
        denomination: u64,
        qsag_vault: [u8; 32],
        depth: u8,
        bump: u8,
        hash_pair: Blake3PairFn,
    ) -> Result<[u8; 32], AnonPoolError> {
        if dst.len() != Self::LEN || is_zero_32(&pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        if depth == 0 || usize::from(depth) > ANON_POOL_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        if denomination == 0 {
            return Err(AnonPoolError::InvalidDenomination);
        }
        let mut empty_root = [0u8; 32];
        for _ in 0..usize::from(depth) {
            empty_root = hash_pair(&empty_root, &empty_root);
        }
        dst.fill(0);
        dst[0..8].copy_from_slice(&POOL_DISC);
        dst[8..40].copy_from_slice(&pool_id);
        dst[40..72].copy_from_slice(&payment_mint);
        dst[72..80].copy_from_slice(&denomination.to_le_bytes());
        dst[80..112].copy_from_slice(&qsag_vault);
        dst[112] = depth;
        dst[113] = 0; // root_cursor
        dst[114] = 1; // root_count
        dst[115] = bump;
        dst[116..120].copy_from_slice(&0u32.to_le_bytes());
        dst[Self::ROOTS_OFF..Self::ROOTS_OFF + 32].copy_from_slice(&empty_root);
        Ok(empty_root)
    }

    /// Parse and validate the `120`-byte header of a packed `DRGPOOL1` account without copying the
    /// `8,920`-byte account onto the SBF stack.
    pub fn header_from_bytes(src: &[u8]) -> Option<AnonPoolHeader> {
        if src.len() != Self::LEN || src[0..8] != POOL_DISC {
            return None;
        }
        let pool_id: [u8; 32] = src[8..40].try_into().ok()?;
        if is_zero_32(&pool_id) {
            return None;
        }
        let depth = src[112];
        let root_cursor = src[113];
        let root_count = src[114];
        let bump = src[115];
        if depth == 0
            || usize::from(depth) > ANON_POOL_DEPTH
            || root_count == 0
            || usize::from(root_count) > RECENT_ROOTS_CAP
            || root_cursor >= root_count
        {
            return None;
        }
        let denomination = u64::from_le_bytes(src[72..80].try_into().ok()?);
        if denomination == 0 {
            return None;
        }
        let next_leaf_index = u32::from_le_bytes(src[116..120].try_into().ok()?);
        if next_leaf_index > (1u32 << depth) {
            return None;
        }
        Some(AnonPoolHeader {
            pool_id,
            payment_mint: src[40..72].try_into().ok()?,
            denomination,
            qsag_vault: src[80..112].try_into().ok()?,
            depth,
            root_cursor,
            root_count,
            bump,
            next_leaf_index,
        })
    }

    /// Read the most recent Merkle root directly from a packed `DRGPOOL1` account buffer.
    pub fn current_root_from_bytes(src: &[u8]) -> Option<[u8; 32]> {
        let hdr = Self::header_from_bytes(src)?;
        let off = Self::ROOTS_OFF + usize::from(hdr.root_cursor) * 32;
        src[off..off + 32].try_into().ok()
    }

    /// Constant-time membership check of `root` in a packed `DRGPOOL1` buffer's `255`-root ring
    /// buffer with zero heap and minimal SBF stack.
    pub fn is_known_root_in_bytes(src: &[u8], root: &[u8; 32]) -> Option<bool> {
        let hdr = Self::header_from_bytes(src)?;
        let count = usize::from(hdr.root_count).min(RECENT_ROOTS_CAP);
        let mut found = false;
        for i in 0..count {
            let off = Self::ROOTS_OFF + i * 32;
            let slot: &[u8; 32] = src[off..off + 32].try_into().ok()?;
            found |= ct_eq_32(slot, root);
        }
        Some(found)
    }

    /// Zero-stack in-place leaf insertion into a packed `DRGPOOL1` buffer (`0 B` heap, `< 256 B`
    /// SBF stack). Produces bit-identical bytes to [`Self::insert_leaf_with`].
    pub fn insert_leaf_in_place_with(
        dst: &mut [u8],
        id_leaf: [u8; 32],
        hash_pair: Blake3PairFn,
    ) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if is_zero_32(&id_leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        let hdr = Self::header_from_bytes(dst).ok_or(AnonPoolError::ZeroPoolId)?;
        if hdr.next_leaf_index >= hdr.capacity() {
            return Err(AnonPoolError::PoolFull);
        }
        let idx = hdr.next_leaf_index;
        let mut cur = id_leaf;
        let mut zero = [0u8; 32];
        let mut pos = idx;
        for lvl in 0..usize::from(hdr.depth) {
            let f_off = Self::FRONTIER_OFF + lvl * 32;
            if (pos & 1) == 0 {
                dst[f_off..f_off + 32].copy_from_slice(&cur);
                cur = hash_pair(&cur, &zero);
            } else {
                let mut left = [0u8; 32];
                left.copy_from_slice(&dst[f_off..f_off + 32]);
                cur = hash_pair(&left, &cur);
            }
            if lvl + 1 < usize::from(hdr.depth) {
                zero = hash_pair(&zero, &zero);
            }
            pos >>= 1;
        }
        let next_idx = idx + 1;
        dst[116..120].copy_from_slice(&next_idx.to_le_bytes());
        let next_cursor = (usize::from(hdr.root_cursor) + 1) % RECENT_ROOTS_CAP;
        dst[113] = next_cursor as u8;
        if usize::from(hdr.root_count) < RECENT_ROOTS_CAP {
            dst[114] = hdr.root_count + 1;
        }
        let r_off = Self::ROOTS_OFF + next_cursor * 32;
        dst[r_off..r_off + 32].copy_from_slice(&cur);
        Ok((idx, cur))
    }

    /// Zero-stack in-place equivalent of [`Self::verify_open_claim`] operating directly on a packed
    /// `DRGPOOL1` account buffer.
    pub fn verify_open_claim_in_place(
        src: &[u8],
        claim: &PoolOpenClaim,
        nullifier_spent: bool,
    ) -> Result<AnonPoolHeader, AnonPoolError> {
        let hdr = Self::header_from_bytes(src).ok_or(AnonPoolError::ZeroPoolId)?;
        if is_zero_32(&claim.pool_id) || !ct_eq_32(&claim.pool_id, &hdr.pool_id) {
            return Err(AnonPoolError::PoolIdMismatch);
        }
        if claim.depth != hdr.depth {
            return Err(AnonPoolError::DepthMismatch);
        }
        let expected_spend_nonce = spend_ticket_nonce(&hdr.pool_id);
        if !ct_eq_32(&claim.ticket_nonce, &expected_spend_nonce) {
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
        if claim.amount != hdr.denomination {
            return Err(AnonPoolError::DenominationMismatch);
        }
        if !Self::is_known_root_in_bytes(src, &claim.pool_root).unwrap_or(false) {
            return Err(AnonPoolError::UnknownRoot);
        }
        if nullifier_spent {
            return Err(AnonPoolError::NullifierAlreadySpent);
        }
        Ok(hdr)
    }

    /// Initialize an empty `DRGPOOL1` pool of depth `depth` (`1..=20`) using `hash_pair`.
    pub fn new_with(
        pool_id: [u8; 32],
        payment_mint: [u8; 32],
        denomination: u64,
        qsag_vault: [u8; 32],
        depth: u8,
        bump: u8,
        hash_pair: Blake3PairFn,
    ) -> Result<Self, AnonPoolError> {
        if is_zero_32(&pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        if depth == 0 || usize::from(depth) > ANON_POOL_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        if denomination == 0 {
            return Err(AnonPoolError::InvalidDenomination);
        }
        let zeros = compute_zero_hashes(hash_pair);
        let mut recent_roots = [[0u8; 32]; RECENT_ROOTS_CAP];
        recent_roots[0] = zeros[usize::from(depth)];
        Ok(Self {
            pool_id,
            payment_mint,
            denomination,
            qsag_vault,
            depth,
            root_cursor: 0,
            root_count: 1,
            bump,
            next_leaf_index: 0,
            frontier: [[0u8; 32]; ANON_POOL_DEPTH],
            recent_roots,
        })
    }

    /// Host convenience constructor using [`blake3_compress_pair`].
    pub fn new(
        pool_id: [u8; 32],
        payment_mint: [u8; 32],
        denomination: u64,
        qsag_vault: [u8; 32],
        depth: u8,
        bump: u8,
    ) -> Result<Self, AnonPoolError> {
        Self::new_with(
            pool_id,
            payment_mint,
            denomination,
            qsag_vault,
            depth,
            bump,
            blake3_compress_pair,
        )
    }

    /// Maximum leaf capacity (`2^depth`).
    #[inline]
    pub const fn capacity(&self) -> u32 {
        1u32 << self.depth
    }

    /// Most recently committed Merkle root.
    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.recent_roots[usize::from(self.root_cursor)]
    }

    /// Constant-time membership check of `root` in the `255`-entry `recent_roots` ring buffer.
    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        let count = usize::from(self.root_count).min(RECENT_ROOTS_CAP);
        let mut found = false;
        for i in 0..count {
            found |= ct_eq_32(&self.recent_roots[i], root);
        }
        found
    }

    /// Insert one non-zero `id_leaf = BLAKE3_KEYED(IDLEAF, pk_hash || nk)` into the incremental
    /// frontier, advance the `255`-root ring buffer, and return `(leaf_index, new_root)`.
    pub fn insert_leaf_with(
        &mut self,
        id_leaf: [u8; 32],
        hash_pair: Blake3PairFn,
    ) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if is_zero_32(&id_leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        if self.next_leaf_index >= self.capacity() {
            return Err(AnonPoolError::PoolFull);
        }
        let idx = self.next_leaf_index;
        let zeros = compute_zero_hashes(hash_pair);
        let mut cur = id_leaf;
        let mut pos = idx;
        for lvl in 0..usize::from(self.depth) {
            if (pos & 1) == 0 {
                self.frontier[lvl] = cur;
                cur = hash_pair(&cur, &zeros[lvl]);
            } else {
                cur = hash_pair(&self.frontier[lvl], &cur);
            }
            pos >>= 1;
        }
        self.next_leaf_index = idx + 1;
        let next_cursor = (usize::from(self.root_cursor) + 1) % RECENT_ROOTS_CAP;
        self.root_cursor = next_cursor as u8;
        self.recent_roots[next_cursor] = cur;
        if usize::from(self.root_count) < RECENT_ROOTS_CAP {
            self.root_count += 1;
        }
        Ok((idx, cur))
    }

    /// Host convenience insertion using [`blake3_compress_pair`].
    pub fn insert_leaf(&mut self, id_leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        self.insert_leaf_with(id_leaf, blake3_compress_pair)
    }

    /// Check all on-chain `DRGPOOL1` invariants for opening a channel from the pool:
    /// * `claim.pool_id == self.pool_id` (non-zero) and `claim.depth == self.depth`;
    /// * `claim.ticket_nonce == spend_ticket_nonce(&self.pool_id)` (a re-delegation proof can
    ///   never open a new funded channel from the pool);
    /// * `claim.pool_root` is in the `255`-root ring buffer;
    /// * `[b"poolnull", self.pool_id, claim.nullifier]` has NOT been spent (`!nullifier_spent`);
    /// * `claim.nullifier`, `claim.chan_nym`, and `claim.channel_pda` are non-zero;
    /// * `claim.amount == self.denomination`.
    pub fn verify_open_claim(
        &self,
        claim: &PoolOpenClaim,
        nullifier_spent: bool,
    ) -> Result<(), AnonPoolError> {
        if is_zero_32(&claim.pool_id) || !ct_eq_32(&claim.pool_id, &self.pool_id) {
            return Err(AnonPoolError::PoolIdMismatch);
        }
        if claim.depth != self.depth {
            return Err(AnonPoolError::DepthMismatch);
        }
        let expected_spend_nonce = spend_ticket_nonce(&self.pool_id);
        if !ct_eq_32(&claim.ticket_nonce, &expected_spend_nonce) {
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
        if claim.amount != self.denomination {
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

    /// Pack into an exact `8,920`-byte account buffer.
    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&POOL_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.payment_mint);
        dst[72..80].copy_from_slice(&self.denomination.to_le_bytes());
        dst[80..112].copy_from_slice(&self.qsag_vault);
        dst[112] = self.depth;
        dst[113] = self.root_cursor;
        dst[114] = self.root_count;
        dst[115] = self.bump;
        dst[116..120].copy_from_slice(&self.next_leaf_index.to_le_bytes());
        let mut off = 120;
        for node in &self.frontier {
            dst[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        for root in &self.recent_roots {
            dst[off..off + 32].copy_from_slice(root);
            off += 32;
        }
        debug_assert_eq!(off, Self::LEN);
        Some(())
    }

    /// Strictly unpack from an exact `8,920`-byte account buffer.
    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != POOL_DISC {
            return None;
        }
        let pool_id: [u8; 32] = src[8..40].try_into().ok()?;
        if is_zero_32(&pool_id) {
            return None;
        }
        let depth = src[112];
        let root_cursor = src[113];
        let root_count = src[114];
        let bump = src[115];
        if depth == 0
            || usize::from(depth) > ANON_POOL_DEPTH
            || root_count == 0
            || usize::from(root_count) > RECENT_ROOTS_CAP
            || root_cursor >= root_count
        {
            return None;
        }
        let denomination = u64::from_le_bytes(src[72..80].try_into().ok()?);
        if denomination == 0 {
            return None;
        }
        let next_leaf_index = u32::from_le_bytes(src[116..120].try_into().ok()?);
        if next_leaf_index > (1u32 << depth) {
            return None;
        }
        let mut frontier = [[0u8; 32]; ANON_POOL_DEPTH];
        let mut off = 120;
        for node in &mut frontier {
            node.copy_from_slice(&src[off..off + 32]);
            off += 32;
        }
        let mut recent_roots = [[0u8; 32]; RECENT_ROOTS_CAP];
        for root in &mut recent_roots {
            root.copy_from_slice(&src[off..off + 32]);
            off += 32;
        }
        Some(Self {
            pool_id,
            payment_mint: src[40..72].try_into().ok()?,
            denomination,
            qsag_vault: src[80..112].try_into().ok()?,
            depth,
            root_cursor,
            root_count,
            bump,
            next_leaf_index,
            frontier,
            recent_roots,
        })
    }
}

/// On-chain `[b"anonpool_vault", pool_id]` SOL escrow & accounting PDA (`104 B`, `#![no_std]`).
///
/// Tracks `liability_lamports` across every `DEPOSIT_ANON_POOL_LEAF` (`+denomination`) and
/// `OPEN_ANON_POOL_CHANNEL` (`-denomination`) so neither a malformed `qsag` co-execution nor a
/// rent-draining debit can violate pool SOL conservation, and pins `verifier_authority` for
/// authenticating off-chain `panzk-passkey` `PoolDelegationBundle` openings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolVaultState {
    pub pool_id: [u8; 32],
    pub verifier_authority: [u8; 32],
    pub liability_lamports: u64,
    pub total_deposits: u64,
    pub total_opens: u64,
    pub bump: u8,
}

impl PoolVaultState {
    /// Exact packed account size in bytes (`104 B`, 8-byte aligned).
    pub const LEN: usize = 8 + 32 + 32 + 8 + 8 + 8 + 1 + 7;

    /// Canonical PDA seeds `[b"anonpool_vault", pool_id]`.
    #[inline]
    pub const fn pda_seeds<'a>(pool_id: &'a [u8; 32]) -> [&'a [u8]; 2] {
        [SEED_ANON_POOL_VAULT, pool_id]
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN
            || is_zero_32(&self.pool_id)
            || is_zero_32(&self.verifier_authority)
        {
            return None;
        }
        dst[0..8].copy_from_slice(&POOL_VAULT_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.verifier_authority);
        dst[72..80].copy_from_slice(&self.liability_lamports.to_le_bytes());
        dst[80..88].copy_from_slice(&self.total_deposits.to_le_bytes());
        dst[88..96].copy_from_slice(&self.total_opens.to_le_bytes());
        dst[96] = self.bump;
        dst[97..104].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != POOL_VAULT_DISC {
            return None;
        }
        let pool_id: [u8; 32] = src[8..40].try_into().ok()?;
        let verifier_authority: [u8; 32] = src[40..72].try_into().ok()?;
        if is_zero_32(&pool_id) || is_zero_32(&verifier_authority) {
            return None;
        }
        Some(Self {
            pool_id,
            verifier_authority,
            liability_lamports: u64::from_le_bytes(src[72..80].try_into().ok()?),
            total_deposits: u64::from_le_bytes(src[80..88].try_into().ok()?),
            total_opens: u64::from_le_bytes(src[88..96].try_into().ok()?),
            bump: src[96],
        })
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
// On-Chain Instruction Payloads (`INIT_ANON_POOL`, `DEPOSIT_ANON_POOL_LEAF`, `OPEN_ANON_POOL_CHANNEL`)
// ---------------------------------------------------------------------------

/// Instruction payload for `INIT_ANON_POOL` (opcode `17`, `137 B` body).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitAnonPoolArgs {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub verifier_authority: [u8; 32],
    pub depth: u8,
}

impl InitAnonPoolArgs {
    pub const BODY_LEN: usize = 32 + 32 + 8 + 32 + 32 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::INIT_ANON_POOL;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.payment_mint);
        out[65..73].copy_from_slice(&self.denomination.to_le_bytes());
        out[73..105].copy_from_slice(&self.qsag_vault);
        out[105..137].copy_from_slice(&self.verifier_authority);
        out[137] = self.depth;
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
            verifier_authority: body[104..136].try_into().ok()?,
            depth: body[136],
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

/// Instruction payload for `OPEN_ANON_POOL_CHANNEL` (opcode `19`, `297 B` body).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenAnonPoolChannelArgs {
    pub pool_id: [u8; 32],
    pub depth: u8,
    pub pool_root: [u8; 32],
    pub ticket_nonce: [u8; 32],
    pub nullifier: [u8; 32],
    pub chan_nym: [u8; 32],
    pub channel_pda: [u8; 32],
    pub amount: u64,
    pub channel_nonce: [u8; 32],
    pub pk_chan: [u8; 32],
    pub refund_owner: [u8; 32],
}

impl OpenAnonPoolChannelArgs {
    pub const BODY_LEN: usize = 32 + 1 + 32 * 5 + 8 + 32 * 3;

    #[inline]
    pub const fn to_open_claim(&self) -> PoolOpenClaim {
        PoolOpenClaim {
            pool_id: self.pool_id,
            depth: self.depth,
            pool_root: self.pool_root,
            ticket_nonce: self.ticket_nonce,
            nullifier: self.nullifier,
            chan_nym: self.chan_nym,
            channel_pda: self.channel_pda,
            amount: self.amount,
        }
    }

    #[inline]
    pub const fn from_claim_and_channel(
        claim: &PoolOpenClaim,
        channel_nonce: [u8; 32],
        pk_chan: [u8; 32],
        refund_owner: [u8; 32],
    ) -> Self {
        Self {
            pool_id: claim.pool_id,
            depth: claim.depth,
            pool_root: claim.pool_root,
            ticket_nonce: claim.ticket_nonce,
            nullifier: claim.nullifier,
            chan_nym: claim.chan_nym,
            channel_pda: claim.channel_pda,
            amount: claim.amount,
            channel_nonce,
            pk_chan,
            refund_owner,
        }
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::OPEN_ANON_POOL_CHANNEL;
        let mut o = 1;
        out[o..o + 32].copy_from_slice(&self.pool_id);
        o += 32;
        out[o] = self.depth;
        o += 1;
        out[o..o + 32].copy_from_slice(&self.pool_root);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.ticket_nonce);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.nullifier);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.chan_nym);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.channel_pda);
        o += 32;
        out[o..o + 8].copy_from_slice(&self.amount.to_le_bytes());
        o += 8;
        out[o..o + 32].copy_from_slice(&self.channel_nonce);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.pk_chan);
        o += 32;
        out[o..o + 32].copy_from_slice(&self.refund_owner);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut o = 0;
        let pool_id: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let depth = body[o];
        o += 1;
        let pool_root: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let ticket_nonce: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let nullifier: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let chan_nym: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let channel_pda: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let amount = u64::from_le_bytes(body[o..o + 8].try_into().ok()?);
        o += 8;
        let channel_nonce: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let pk_chan: [u8; 32] = body[o..o + 32].try_into().ok()?;
        o += 32;
        let refund_owner: [u8; 32] = body[o..o + 32].try_into().ok()?;
        Some(Self {
            pool_id,
            depth,
            pool_root,
            ticket_nonce,
            nullifier,
            chan_nym,
            channel_pda,
            amount,
            channel_nonce,
            pk_chan,
            refund_owner,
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
// `qsag` `PQVAULT2` `SPEND_ATOMIC_1TX` Pool Funding Helpers (`#![no_std]`)
// ---------------------------------------------------------------------------

/// Compute the `qsag` `PQVAULT2` migration domain (`Keccak-256`, byte-identical to
/// `qsag-solana-sbf::wire::migration_domain`).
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
    keccak256(&frame)
}

/// Compute the exact `SPEND_ATOMIC_1TX` anonymous-pool funding digest (`Ev80-1TX` or `Cat1-1TX`)
/// binding `(domain, vault, profile, pk_seed, pk_root, pool_id, id_leaf, recipient, amount, leaf)`
/// under domain tag `QSAG.SOL.POOL.SPEND1.v2`.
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
    Some(keccak256(&frame[..p]))
}

/// Decoded `qsag` `SPEND_ATOMIC_1TX` pool-funding instruction payload (`877 B` for `Ev80-1TX`,
/// `705 B` for `Cat1-1TX`; fits inside 1 single Solana legacy tx `<= 1,232 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QsagPoolFundingIx<'a> {
    pub profile: u8,
    pub amount: u64,
    pub leaf: u32,
    pub sig: &'a [u8],
}

/// Encode a `qsag` `SPEND_ATOMIC_1TX` instruction (`[1] || amount_le8 || jorts_sig`) into `dst`,
/// returning exact byte length (`877` for `Ev80-1TX`, `705` for `Cat1-1TX`).
pub fn encode_qsag_spend_atomic_1tx(
    profile: u8,
    amount: u64,
    sig: &[u8],
    dst: &mut [u8],
) -> Option<usize> {
    let want_sig = match profile {
        QSAG_PROFILE_EV80_1TX => QSAG_EV80_SIG_BYTES,
        QSAG_PROFILE_CAT1_1TX => QSAG_CAT1_SIG_BYTES,
        _ => return None,
    };
    if sig.len() != want_sig || dst.len() < 1 + 8 + want_sig {
        return None;
    }
    let leaf = u32::from_le_bytes(sig[0..4].try_into().ok()?);
    if (leaf as usize) >= QSAG_MAX_LEAVES {
        return None;
    }
    dst[0] = QSAG_OP_SPEND_ATOMIC_1TX;
    dst[1..9].copy_from_slice(&amount.to_le_bytes());
    dst[9..9 + want_sig].copy_from_slice(sig);
    Some(1 + 8 + want_sig)
}

/// Strictly decode a `qsag` `SPEND_ATOMIC_1TX` instruction for `profile`.
pub fn decode_qsag_spend_atomic_1tx<'a>(
    ix_data: &'a [u8],
    profile: u8,
) -> Option<QsagPoolFundingIx<'a>> {
    let want_sig = match profile {
        QSAG_PROFILE_EV80_1TX => QSAG_EV80_SIG_BYTES,
        QSAG_PROFILE_CAT1_1TX => QSAG_CAT1_SIG_BYTES,
        _ => return None,
    };
    if ix_data.len() != 1 + 8 + want_sig || ix_data[0] != QSAG_OP_SPEND_ATOMIC_1TX {
        return None;
    }
    let amount = u64::from_le_bytes(ix_data[1..9].try_into().ok()?);
    let sig = &ix_data[9..];
    let leaf = u32::from_le_bytes(sig[0..4].try_into().ok()?);
    if (leaf as usize) >= QSAG_MAX_LEAVES {
        return None;
    }
    Some(QsagPoolFundingIx {
        profile,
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
        Self::new_with(depth, blake3_compress_pair)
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
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let mut pool = AnonPoolState::new(
            [0x11; 32],
            [0x00; 32],
            100_000_000,
            [0x22; 32],
            ANON_POOL_DEPTH as u8,
            254,
        )
        .unwrap();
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

        // Last 255 roots are valid; earlier evicted roots are rejected!
        assert_eq!(pool.root_count as usize, RECENT_ROOTS_CAP);
        for old_root in &roots[..roots.len() - RECENT_ROOTS_CAP] {
            assert!(!pool.is_known_root(old_root), "evicted root must be rejected");
        }
        for recent_root in &roots[roots.len() - RECENT_ROOTS_CAP..] {
            assert!(pool.is_known_root(recent_root), "recent root must remain valid");
        }

        // Pack / unpack exact 8,920 B roundtrip (< 10 KiB Solana PDA limit) + A-P2-1 checks.
        assert_eq!(AnonPoolState::LEN, 8_920);
        assert!(AnonPoolState::LEN < 10_240);
        let mut buf = [0u8; AnonPoolState::LEN];
        pool.pack(&mut buf).unwrap();
        assert_eq!(AnonPoolState::unpack(&buf), Some(pool));
        // Malformed `root_cursor >= root_count` MUST fail unpack (A-P2-1)!
        let mut bad_cursor = buf;
        bad_cursor[113] = 5; // root_cursor = 5
        bad_cursor[114] = 1; // root_count = 1
        assert!(AnonPoolState::unpack(&bad_cursor).is_none());
        let mut zero_count = buf;
        zero_count[113] = 0;
        zero_count[114] = 0;
        assert!(AnonPoolState::unpack(&zero_count).is_none());
        buf[0] ^= 1;
        assert!(AnonPoolState::unpack(&buf).is_none());

        // Verify `#![no_std]` spend_ticket_nonce & redelegation_ticket_nonce match official blake3 crate.
        let want_spend_key = *blake3::hash(POOL_SPEND_NONCE_DOMAIN).as_bytes();
        let mut spend_blk = [0u8; 64];
        spend_blk[..32].copy_from_slice(&pool.pool_id);
        assert_eq!(
            spend_ticket_nonce(&pool.pool_id),
            *blake3::keyed_hash(&want_spend_key, &spend_blk).as_bytes()
        );
        let redel = redelegation_ticket_nonce(&pool.pool_id, &[0x77; 32], 1);
        assert_ne!(redel, spend_ticket_nonce(&pool.pool_id));

        // Nullifier double-spend, depth pinning, pool_id pinning, spend-ticket enforcement, and denomination checks.
        let claim = PoolOpenClaim {
            pool_id: pool.pool_id,
            depth: pool.depth,
            pool_root: roots[roots.len() - 10], // concurrent-deposit older root still in ring buffer!
            ticket_nonce: spend_ticket_nonce(&pool.pool_id),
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
            pool.verify_open_claim(&PoolOpenClaim { depth: pool.depth - 1, ..claim }, false),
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
            pool_id: pool.pool_id,
            nullifier: claim.nullifier,
            chan_nym: claim.chan_nym,
            channel_pda: claim.channel_pda,
            spent_slot: 123_456,
            bump: 253,
        };
        let seeds = PoolNullifierRecord::pda_seeds(&pool.pool_id, &claim.nullifier);
        assert_eq!(seeds[0], b"poolnull");
        assert_eq!(seeds[1], &pool.pool_id);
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
        let n = encode_qsag_spend_atomic_1tx(QSAG_PROFILE_EV80_1TX, 100_000_000, &fake_ev80_sig, &mut ix)
            .expect("encode Ev80-1TX");
        assert_eq!(n, 877);
        // 204 B Solana legacy tx envelope + 877 B ix = 1,081 B <= 1,232 B MTU!
        assert!(204 + n <= 1_232);

        let dec = decode_qsag_spend_atomic_1tx(&ix, QSAG_PROFILE_EV80_1TX).expect("decode");
        assert_eq!(dec.amount, 100_000_000);
        assert_eq!(dec.leaf, 42);
        assert_eq!(dec.sig, &fake_ev80_sig[..]);

        // Out-of-range leaf >= 1024 rejected.
        fake_ev80_sig[0..4].copy_from_slice(&(QSAG_MAX_LEAVES as u32).to_le_bytes());
        assert!(encode_qsag_spend_atomic_1tx(QSAG_PROFILE_EV80_1TX, 100_000_000, &fake_ev80_sig, &mut ix).is_none());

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
    }

    #[test]
    fn qsag_ev80_1tx_spend_funds_drgpool1_and_latches_belt_state() {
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

        let mut pool = AnonPoolState::new(
            pool_id,
            [0u8; 32],
            denomination,
            qsag_vault,
            ANON_POOL_DEPTH as u8,
            254,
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

        // Encode into exact 877 B `SPEND_ATOMIC_1TX` instruction and verify via `verify_jorts_ev80_wire`.
        let mut ix = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        let ix_len = encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            denomination,
            &raw_sig,
            &mut ix,
        )
        .unwrap();
        assert_eq!(ix_len, 877);
        let dec = decode_qsag_spend_atomic_1tx(&ix, QSAG_PROFILE_EV80_1TX).unwrap();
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
    fn zero_stack_in_place_pool_ops_match_struct_byte_for_byte_and_codecs_roundtrip() {
        let pool_id = [0x42u8; 32];
        let qsag_vault = [0x24u8; 32];
        let verifier = [0x91u8; 32];
        let denom = 50_000_000u64;

        let mut struct_pool = AnonPoolState::new(
            pool_id,
            [0u8; 32],
            denom,
            qsag_vault,
            ANON_POOL_FAST_DEPTH as u8,
            251,
        )
        .unwrap();
        let mut raw_buf = [0xFFu8; AnonPoolState::LEN];
        let init_root = AnonPoolState::init_in_place(
            &mut raw_buf,
            pool_id,
            [0u8; 32],
            denom,
            qsag_vault,
            ANON_POOL_FAST_DEPTH as u8,
            251,
            blake3_compress_pair,
        )
        .unwrap();
        assert_eq!(init_root, struct_pool.current_root());
        assert_eq!(
            AnonPoolState::current_root_from_bytes(&raw_buf),
            Some(init_root)
        );

        let mut struct_buf = [0u8; AnonPoolState::LEN];
        struct_pool.pack(&mut struct_buf).unwrap();
        assert_eq!(raw_buf, struct_buf);

        // Insert > RECENT_ROOTS_CAP leaves to exercise frontier & ring-buffer wraparound!
        let mut roots = Vec::new();
        roots.push(init_root);
        for i in 0u32..(RECENT_ROOTS_CAP as u32 + 12) {
            let mut leaf = [0u8; 32];
            leaf[..4].copy_from_slice(&(i + 1).to_le_bytes());
            leaf[31] = 0x5C;
            let (idx_s, root_s) = struct_pool.insert_leaf(leaf).unwrap();
            let (idx_r, root_r) = AnonPoolState::insert_leaf_in_place_with(
                &mut raw_buf,
                leaf,
                blake3_compress_pair,
            )
            .unwrap();
            assert_eq!(idx_s, idx_r);
            assert_eq!(root_s, root_r);
            roots.push(root_r);
        }
        struct_pool.pack(&mut struct_buf).unwrap();
        assert_eq!(raw_buf, struct_buf);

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
        let hdr = AnonPoolState::verify_open_claim_in_place(&raw_buf, &claim, false).unwrap();
        assert_eq!(hdr.pool_id, pool_id);
        assert_eq!(hdr.depth, ANON_POOL_FAST_DEPTH as u8);
        assert_eq!(
            AnonPoolState::verify_open_claim_in_place(&raw_buf, &claim, true),
            Err(AnonPoolError::NullifierAlreadySpent)
        );
        assert_eq!(
            AnonPoolState::verify_open_claim_in_place(
                &raw_buf,
                &PoolOpenClaim {
                    depth: ANON_POOL_FAST_DEPTH as u8 - 1,
                    ..claim
                },
                false,
            ),
            Err(AnonPoolError::DepthMismatch)
        );
        assert_eq!(
            AnonPoolState::verify_open_claim_in_place(
                &raw_buf,
                &PoolOpenClaim {
                    pool_root: init_root,
                    ..claim
                },
                false,
            ),
            Err(AnonPoolError::UnknownRoot)
        );

        // PoolVaultState pack/unpack + zero guards.
        let vault = PoolVaultState {
            pool_id,
            verifier_authority: verifier,
            liability_lamports: denom * 3,
            total_deposits: 5,
            total_opens: 2,
            bump: 249,
        };
        let mut vbuf = [0u8; PoolVaultState::LEN];
        vault.pack(&mut vbuf).unwrap();
        assert_eq!(PoolVaultState::unpack(&vbuf), Some(vault));
        assert!(PoolVaultState {
            verifier_authority: [0; 32],
            ..vault
        }
        .pack(&mut vbuf)
        .is_none());

        // Instruction argument codecs roundtrip.
        let init_args = InitAnonPoolArgs {
            pool_id,
            payment_mint: [0u8; 32],
            denomination: denom,
            qsag_vault,
            verifier_authority: verifier,
            depth: ANON_POOL_DEPTH as u8,
        };
        let enc_init = init_args.encode_bytes();
        assert_eq!(enc_init[0], crate::protocol::ix::INIT_ANON_POOL);
        assert_eq!(InitAnonPoolArgs::decode(&enc_init[1..]), Some(init_args));

        let dep_args = DepositAnonPoolLeafArgs {
            funding_mode: DEPOSIT_MODE_QSAG_ATOMIC_1TX,
            id_leaf: [0x77; 32],
        };
        let enc_dep = dep_args.encode_bytes();
        assert_eq!(enc_dep[0], crate::protocol::ix::DEPOSIT_ANON_POOL_LEAF);
        assert_eq!(DepositAnonPoolLeafArgs::decode(&enc_dep[1..]), Some(dep_args));
        assert!(DepositAnonPoolLeafArgs::decode(&[2u8; 33]).is_none());

        let open_args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            [0xD4; 32],
            [0xE5; 32],
            [0xF6; 32],
        );
        let enc_open = open_args.encode_bytes();
        assert_eq!(enc_open[0], crate::protocol::ix::OPEN_ANON_POOL_CHANNEL);
        let dec_open = OpenAnonPoolChannelArgs::decode(&enc_open[1..]).unwrap();
        assert_eq!(dec_open, open_args);
        assert_eq!(dec_open.to_open_claim(), claim);
    }
}
