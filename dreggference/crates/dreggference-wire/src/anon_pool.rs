// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `#![no_std]` `DRGPOOL1` anonymous `sol_blake3` Merkle pool (`D = 20`, `1,048,576` leaves,
//! `255`-root ring buffer), `[b"poolnull", pool_id, nullifier]` single-use spend verifier, and `qsag`
//! `PQVAULT2` `SPEND_ATOMIC_1TX` (`Ev80-1TX` / `Cat1-1TX`) atomic pool-funding wire helpers.
//!
//! All hash operations accept an injectable [`Blake3PairFn`] so Solana SBF programs call native
//! `sol_blake3::hashv(&[left, right])` directly while host and `#![no_std]` callers use the
//! built-in bit-identical single-chunk root BLAKE3 compression [`blake3_compress_pair`].

#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(feature = "alloc")]
use alloc::collections::BTreeMap;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

#[cfg(not(target_os = "solana"))]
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
/// keeping `ANON_POOL_STATE_LEN = 8,920 B < 10,240 B` Solana PDA `create_account` ceiling, so up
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

#[inline]
const fn blake3_round(s: &mut [u32; 16], m: &[u32; 16]) {
    blake3_g(s, 0, 4, 8, 12, m[0], m[1]);
    blake3_g(s, 1, 5, 9, 13, m[2], m[3]);
    blake3_g(s, 2, 6, 10, 14, m[4], m[5]);
    blake3_g(s, 3, 7, 11, 15, m[6], m[7]);
    blake3_g(s, 0, 5, 10, 15, m[8], m[9]);
    blake3_g(s, 1, 6, 11, 12, m[10], m[11]);
    blake3_g(s, 2, 7, 8, 13, m[12], m[13]);
    blake3_g(s, 3, 4, 9, 14, m[14], m[15]);
}

const fn blake3_compress_single_block(cv: &[u32; 8], msg: &[u8], flags: u32) -> [u8; 32] {
    debug_assert!(msg.len() <= 64);
    let mut padded = [0u8; 64];
    let mut i = 0;
    while i < msg.len() {
        padded[i] = msg[i];
        i += 1;
    }
    let mut m = [0u32; 16];
    i = 0;
    while i < 16 {
        m[i] = u32::from_le_bytes([
            padded[4 * i],
            padded[4 * i + 1],
            padded[4 * i + 2],
            padded[4 * i + 3],
        ]);
        i += 1;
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
    let mut r = 0;
    while r < 7 {
        blake3_round(&mut s, &m);
        if r < 6 {
            let mut next = [0u32; 16];
            i = 0;
            while i < 16 {
                next[i] = m[BLAKE3_MSG_PERM[i]];
                i += 1;
            }
            m = next;
        }
        r += 1;
    }
    let mut out = [0u8; 32];
    i = 0;
    while i < 8 {
        let w = (s[i] ^ s[i + 8]).to_le_bytes();
        out[4 * i] = w[0];
        out[4 * i + 1] = w[1];
        out[4 * i + 2] = w[2];
        out[4 * i + 3] = w[3];
        i += 1;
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
pub const fn blake3_compress_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 32 {
        block[i] = left[i];
        block[32 + i] = right[i];
        i += 1;
    }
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
    AlreadyInitialized,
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

/// Byte offsets of the packed `DRGPOOL1` account ([`AnonPoolState`]).
pub mod pool_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const PAYMENT_MINT: usize = 40; // 32
    pub const DENOMINATION: usize = 72; // 8
    pub const QSAG_VAULT: usize = 80; // 32
    pub const DEPTH: usize = 112; // 1
    pub const ROOT_CURSOR: usize = 113; // 1
    pub const ROOT_COUNT: usize = 114; // 1
    pub const BUMP: usize = 115; // 1
    pub const NEXT_LEAF_INDEX: usize = 116; // 4
    pub const FRONTIER: usize = 120; // ANON_POOL_DEPTH * 32
    pub const RECENT_ROOTS: usize = FRONTIER + super::ANON_POOL_DEPTH * 32; // RECENT_ROOTS_CAP * 32
}

/// Exact packed `DRGPOOL1` account size (`8,920 B` at `RECENT_ROOTS_CAP = 255`, under the
/// `10,240 B` CPI `create_account` ceiling).
pub const ANON_POOL_STATE_LEN: usize = pool_off::RECENT_ROOTS + RECENT_ROOTS_CAP * 32;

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

/// Creation parameters of a `DRGPOOL1` pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolParams {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    /// Fixed deposit and channel-open denomination (prevents deposit/open amount correlation).
    pub denomination: u64,
    /// Authorized `qsag` `PQVAULT2` treasury PDA that funds pool spends via `SPEND_ATOMIC_1TX`.
    pub qsag_vault: [u8; 32],
    /// Tree depth `D` in `1..=ANON_POOL_DEPTH` (default `20`, fast `10`).
    pub depth: u8,
    pub bump: u8,
}

/// Compact header snapshot of an on-chain `DRGPOOL1` [`AnonPoolState`] (`120 B`, safe on SBF stack).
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

/// Zero-copy view of an on-chain `DRGPOOL1` incremental `sol_blake3` Merkle pool account
/// (`8,920 B`): header, `D`-level left-sibling frontier, and `255`-entry recent-root ring buffer.
///
/// Every accessor reads the account bytes in place, so SBF handlers never copy the `8.9 KB`
/// account onto their `4 KiB` stack frame. `D` is `&[u8]` for reads, `&mut [u8]` for inserts,
/// and `Box<[u8]>` on host coordinators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolState<D> {
    data: D,
}

#[inline]
fn arr32(b: &[u8], at: usize) -> &[u8; 32] {
    b[at..at + 32].try_into().unwrap()
}

impl<D: AsRef<[u8]>> AnonPoolState<D> {
    /// Validate a packed `DRGPOOL1` buffer and wrap it (no copy).
    ///
    /// Refuses wrong length/discriminator, zero `pool_id`, depth outside `1..=20`, zero
    /// denomination, `root_count` outside `1..=255`, `root_cursor >= root_count`, and
    /// `next_leaf_index > 2^depth`.
    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != ANON_POOL_STATE_LEN || b[pool_off::DISC..pool_off::DISC + 8] != POOL_DISC {
            return None;
        }
        if is_zero_32(arr32(b, pool_off::POOL_ID)) {
            return None;
        }
        let depth = b[pool_off::DEPTH];
        let root_cursor = b[pool_off::ROOT_CURSOR];
        let root_count = b[pool_off::ROOT_COUNT];
        if depth == 0
            || usize::from(depth) > ANON_POOL_DEPTH
            || root_count == 0
            || usize::from(root_count) > RECENT_ROOTS_CAP
            || root_cursor >= root_count
        {
            return None;
        }
        let s = Self { data };
        if s.denomination() == 0 || s.next_leaf_index() > s.capacity() {
            return None;
        }
        Some(s)
    }

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    /// Underlying packed `DRGPOOL1` account bytes (`ANON_POOL_STATE_LEN`).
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
    pub fn depth(&self) -> u8 {
        self.bytes()[pool_off::DEPTH]
    }

    /// Ring-buffer slot index of the most recent root (`0..root_count`).
    #[inline]
    pub fn root_cursor(&self) -> u8 {
        self.bytes()[pool_off::ROOT_CURSOR]
    }

    /// Number of valid roots currently held in the ring buffer (`1..=RECENT_ROOTS_CAP`).
    #[inline]
    pub fn root_count(&self) -> u8 {
        self.bytes()[pool_off::ROOT_COUNT]
    }

    #[inline]
    pub fn bump(&self) -> u8 {
        self.bytes()[pool_off::BUMP]
    }

    /// Next leaf index to insert (`0..=2^depth`).
    #[inline]
    pub fn next_leaf_index(&self) -> u32 {
        let b = self.bytes();
        u32::from_le_bytes(
            b[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
                .try_into()
                .unwrap(),
        )
    }

    /// Compact `120 B` header snapshot safe to copy across account borrow boundaries on SBF.
    #[inline]
    pub fn header(&self) -> AnonPoolHeader {
        AnonPoolHeader {
            pool_id: *self.pool_id(),
            payment_mint: *self.payment_mint(),
            denomination: self.denomination(),
            qsag_vault: *self.qsag_vault(),
            depth: self.depth(),
            root_cursor: self.root_cursor(),
            root_count: self.root_count(),
            bump: self.bump(),
            next_leaf_index: self.next_leaf_index(),
        }
    }

    /// Maximum leaf capacity (`2^depth`).
    #[inline]
    pub fn capacity(&self) -> u32 {
        1u32 << self.depth()
    }

    #[inline]
    fn recent_root(&self, slot: usize) -> &[u8; 32] {
        arr32(self.bytes(), pool_off::RECENT_ROOTS + slot * 32)
    }

    /// Most recently committed Merkle root.
    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        *self.recent_root(usize::from(self.root_cursor()))
    }

    /// Constant-time membership check of `root` in the `255`-entry `recent_roots` ring buffer.
    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        let count = usize::from(self.root_count()).min(RECENT_ROOTS_CAP);
        let mut found = false;
        for i in 0..count {
            found |= ct_eq_32(self.recent_root(i), root);
        }
        found
    }

    /// Check all on-chain `DRGPOOL1` invariants for opening a channel from the pool:
    /// * `claim.pool_id == pool_id` (non-zero) and `claim.depth == depth`;
    /// * `claim.ticket_nonce == spend_ticket_nonce(pool_id)` (a re-delegation proof can never
    ///   open a new funded channel from the pool);
    /// * `claim.pool_root` is in the `255`-root ring buffer;
    /// * `[b"poolnull", pool_id, claim.nullifier]` has NOT been spent (`!nullifier_spent`);
    /// * `claim.nullifier`, `claim.chan_nym`, and `claim.channel_pda` are non-zero;
    /// * `claim.amount == denomination`.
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
    /// Initialize an empty pool in place over a freshly created (zeroed) `ANON_POOL_STATE_LEN`-byte
    /// account buffer; refuses a wrong length or a buffer that already carries a discriminator.
    pub fn init(mut data: D, p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        if is_zero_32(&p.pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        if p.depth == 0 || usize::from(p.depth) > ANON_POOL_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        if p.denomination == 0 {
            return Err(AnonPoolError::InvalidDenomination);
        }
        let b = data.as_mut();
        if b.len() != ANON_POOL_STATE_LEN || b[pool_off::DISC..pool_off::DISC + 8] != [0u8; 8] {
            return Err(AnonPoolError::AlreadyInitialized);
        }
        b.fill(0);
        b[pool_off::DISC..pool_off::DISC + 8].copy_from_slice(&POOL_DISC);
        b[pool_off::POOL_ID..pool_off::POOL_ID + 32].copy_from_slice(&p.pool_id);
        b[pool_off::PAYMENT_MINT..pool_off::PAYMENT_MINT + 32].copy_from_slice(&p.payment_mint);
        b[pool_off::DENOMINATION..pool_off::DENOMINATION + 8]
            .copy_from_slice(&p.denomination.to_le_bytes());
        b[pool_off::QSAG_VAULT..pool_off::QSAG_VAULT + 32].copy_from_slice(&p.qsag_vault);
        b[pool_off::DEPTH] = p.depth;
        b[pool_off::ROOT_CURSOR] = 0;
        b[pool_off::ROOT_COUNT] = 1;
        b[pool_off::BUMP] = p.bump;
        b[pool_off::RECENT_ROOTS..pool_off::RECENT_ROOTS + 32]
            .copy_from_slice(&ANON_POOL_ZERO_HASHES[usize::from(p.depth)]);
        Ok(Self { data })
    }

    /// Insert one non-zero `id_leaf = BLAKE3_KEYED(IDLEAF, pk_hash || nk)` into the incremental
    /// frontier in place, advance the `255`-root ring buffer, and return `(leaf_index, new_root)`.
    ///
    /// `hash_pair` must be bit-identical to [`blake3_compress_pair`] (on SBF: `sol_blake3`); the
    /// empty-subtree roots come from [`ANON_POOL_ZERO_HASHES`].
    pub fn insert_leaf_with(
        &mut self,
        id_leaf: [u8; 32],
        hash_pair: Blake3PairFn,
    ) -> Result<(u32, [u8; 32]), AnonPoolError> {
        if is_zero_32(&id_leaf) {
            return Err(AnonPoolError::ZeroLeaf);
        }
        let idx = self.next_leaf_index();
        if idx >= self.capacity() {
            return Err(AnonPoolError::PoolFull);
        }
        let depth = usize::from(self.depth());
        let next_cursor = (usize::from(self.root_cursor()) + 1) % RECENT_ROOTS_CAP;
        let root_count = self.root_count();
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
        b[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
            .copy_from_slice(&(idx + 1).to_le_bytes());
        b[pool_off::ROOT_CURSOR] = next_cursor as u8;
        let r = pool_off::RECENT_ROOTS + next_cursor * 32;
        b[r..r + 32].copy_from_slice(&cur);
        if usize::from(root_count) < RECENT_ROOTS_CAP {
            b[pool_off::ROOT_COUNT] = root_count + 1;
        }
        Ok((idx, cur))
    }

    /// Host convenience insertion using [`blake3_compress_pair`].
    pub fn insert_leaf(&mut self, id_leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        self.insert_leaf_with(id_leaf, blake3_compress_pair)
    }
}

#[cfg(feature = "alloc")]
impl AnonPoolState<Box<[u8]>> {
    /// Allocate a zero-initialized `ANON_POOL_STATE_LEN`-byte buffer on the heap and initialize a
    /// `DRGPOOL1` pool in place without ever placing the `8.9 KB` account on the stack.
    pub fn new_boxed(p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; ANON_POOL_STATE_LEN].into_boxed_slice();
        Self::init(buf, p)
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

/// Murmur3-32 Solana SBPFv3 static syscall hash (identical to `solana_define_syscall::sys_hash`).
#[cfg(any(target_os = "solana", test))]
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
fn keccak256_hash(data: &[u8]) -> [u8; 32] {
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
        #[allow(unexpected_cfgs)]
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
        #[allow(unexpected_cfgs)]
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

/// Compute the exact `SPEND_ATOMIC_1TX` anonymous-pool funding digest (`Ev80-1TX` or `Cat1-1TX`)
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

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

        // Last 255 roots are valid; earlier evicted roots are rejected!
        assert_eq!(pool.root_count() as usize, RECENT_ROOTS_CAP);
        for old_root in &roots[..roots.len() - RECENT_ROOTS_CAP] {
            assert!(!pool.is_known_root(old_root), "evicted root must be rejected");
        }
        for recent_root in &roots[roots.len() - RECENT_ROOTS_CAP..] {
            assert!(pool.is_known_root(recent_root), "recent root must remain valid");
        }

        // Exact 8,920 B layout (< 10 KiB CPI `create_account` limit), re-init refusal, and A-P2-1 checks.
        assert_eq!(ANON_POOL_STATE_LEN, 8_920);
        assert!(ANON_POOL_STATE_LEN < 10_240);
        assert_eq!(
            AnonPoolState::init(&mut acct.clone()[..], &params).err(),
            Some(AnonPoolError::AlreadyInitialized)
        );
        // Malformed `root_cursor >= root_count` MUST fail load (A-P2-1)!
        let mut bad_cursor = acct.clone();
        bad_cursor[pool_off::ROOT_CURSOR] = 5;
        bad_cursor[pool_off::ROOT_COUNT] = 1;
        assert!(AnonPoolState::load(&bad_cursor[..]).is_none());
        let mut zero_count = acct.clone();
        zero_count[pool_off::ROOT_CURSOR] = 0;
        zero_count[pool_off::ROOT_COUNT] = 0;
        assert!(AnonPoolState::load(&zero_count[..]).is_none());
        let mut bad_disc = acct.clone();
        bad_disc[0] ^= 1;
        assert!(AnonPoolState::load(&bad_disc[..]).is_none());
        assert!(AnonPoolState::load(&acct[..acct.len() - 1]).is_none());
        let pool = AnonPoolState::load(&acct[..]).unwrap();
        assert_eq!(pool.current_root(), *roots.last().unwrap());
        assert_eq!(pool.next_leaf_index(), RECENT_ROOTS_CAP as u32 + 6);
        assert_eq!(pool.qsag_vault(), &params.qsag_vault);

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

        let mut acct = vec![0u8; ANON_POOL_STATE_LEN];
        let mut pool = AnonPoolState::init(
            &mut acct[..],
            &AnonPoolParams {
                pool_id,
                payment_mint: [0u8; 32],
                denomination,
                qsag_vault,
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
    fn zero_copy_pool_ops_match_boxed_byte_for_byte_and_codecs_roundtrip() {
        let pool_id = [0x42u8; 32];
        let qsag_vault = [0x24u8; 32];
        let verifier = [0x91u8; 32];
        let denom = 50_000_000u64;
        let params = AnonPoolParams {
            pool_id,
            payment_mint: [0u8; 32],
            denomination: denom,
            qsag_vault,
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

        // Insert > RECENT_ROOTS_CAP leaves to exercise frontier & ring-buffer wraparound!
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
        let ro_pool = AnonPoolState::load(&raw_buf[..]).unwrap();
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
