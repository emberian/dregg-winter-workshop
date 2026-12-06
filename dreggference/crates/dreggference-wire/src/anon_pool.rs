// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `#![no_std]` `DRGPOOL2` anonymous `sol_blake3` Merkle pool (`D = 20`, `1,048,576` leaves), its
//! two-tier root history, the `DRGPVLT3` pool vault with its `(k, M, max_per_vendor)`
//! `VERIFIED_OPEN` attester roster, the `[b"poolnull", pool_id, nullifier]` single-use spend record, and `qsag`
//! `PQVAULT2` `SPEND_ATOMIC_1TX` (`Ev80-1TX` / `Cat1-1TX`) pool-funding wire helpers.
//!
//! **Root history.** A prover's proof names one pool root, which must still be known when the
//! claim lands. A ring of recent roots alone lets anyone evict that root by depositing as many
//! leaves as the ring holds while a browser proves (`2-5 s`). The pool keeps every root of the last
//! [`RECENT_ROOTS_CAP`] deposits and, in a second ring, the root after every
//! [`CHECKPOINT_INTERVAL`]-th deposit for [`CHECKPOINT_ROOTS_CAP`] checkpoints: a prover whose leaf
//! is under a checkpoint names that root ([`AnonPoolState::checkpoint_root_covering`]), and evicting
//! it takes `64 * 64 = 4,096` full-denomination deposits.
//!
//! **Verified opens.** A `PoolDelegationBundle` (`~220 KiB`) cannot ride in a transaction, so
//! its zero-knowledge verification happens off-chain. The vault pins `M <= 32` verifier
//! attesters, each an enclave key tagged with its TEE vendor; an open must carry Ed25519
//! signatures over `VERIFIED_OPEN_DOMAIN || claim` from `k <= 5` distinct pinned attesters with
//! at most `max_per_vendor < k` from any one vendor, checked by Solana's `Ed25519SigVerify`
//! precompile in the preceding instruction ([`check_verified_open_attestation`]). Keys of one
//! vendor alone cannot forge an open, and the roster is refused unless a valid quorum survives
//! any one vendor going dark ([`check_roster_vendor_liveness`]); `M - k` dead, slow or lying
//! attesters stall nothing, since a client takes the first `k` valid diverse signatures.
//!
//! All hash operations accept an injectable [`Blake3PairFn`] so Solana SBF programs call native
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

/// Two-input 64-byte BLAKE3 compression (`BLAKE3(left || right)`), matching Solana
/// `sol_blake3::hashv(&[left, right])` and `panzk-passkey`'s in-circuit BLAKE3 gadget.
pub type Blake3PairFn = fn(&[u8; 32], &[u8; 32]) -> [u8; 32];

/// Account discriminator for [`AnonPoolState`] (`8` bytes).
pub const POOL_DISC: [u8; 8] = *b"DRGPOOL2";
/// Account discriminator for [`PoolVaultState`] (`8` bytes).
pub const POOL_VAULT_DISC: [u8; 8] = *b"DRGPVLT3";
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
/// Fast-ring capacity: the roots after each of the last `223` deposits and the one before them.
pub const RECENT_ROOTS_CAP: usize = 224;
/// Checkpoint-ring capacity: the roots after the last `64` deposits whose count is a multiple of
/// [`CHECKPOINT_INTERVAL`].
pub const CHECKPOINT_ROOTS_CAP: usize = 64;
/// Deposits between checkpoint roots.
pub const CHECKPOINT_INTERVAL: u32 = 64;
/// Maximum attesters `M` a pool vault pins (`(pubkey, vendor)` entries, `33 B` each).
pub const POOL_ATTESTERS_MAX: usize = 32;
/// Maximum open threshold `k`: the largest signature count whose attested open still fits the
/// `1,232 B` packet. The precompile costs `2 + 110 * k` bytes; as a v0 transaction with the
/// pool's static accounts in an address lookup table the attested open is `648 + 110 * k` B
/// (`k >= 2`), so `k = 5` is `1,198 B` and `k = 6` would be `1,308 B`. As a legacy transaction
/// only `k <= POOL_ATTEST_K_MAX_LEGACY_TX = 3` fits.
pub const POOL_ATTEST_K_MAX: usize = 5;
/// Largest `k` whose attested open fits the `1,232 B` packet as a legacy transaction (no lookup
/// table): `829 + 110 * k` B (`k >= 2`), so `k = 3` is `1,159 B` and `k = 4` would be `1,269 B`.
pub const POOL_ATTEST_K_MAX_LEGACY_TX: usize = 3;
/// Packed bytes of one roster entry: `pubkey (32) || vendor (1)`.
pub const POOL_ATTESTER_ENTRY_BYTES: usize = 33;
/// Domain prefix of the message each attester signs: `VERIFIED_OPEN_DOMAIN || claim.to_bytes()`.
pub const VERIFIED_OPEN_DOMAIN: &[u8; 25] = b"DRGPOOL2/VERIFIED_OPEN/v1";
/// Canonical [`PoolOpenClaim::to_bytes`] length (`201 B`).
pub const POOL_OPEN_CLAIM_BYTES: usize = 32 + 1 + 32 + 32 + 32 + 32 + 32 + 8;
/// Signed message length (`226 B`).
pub const VERIFIED_OPEN_MESSAGE_BYTES: usize = VERIFIED_OPEN_DOMAIN.len() + POOL_OPEN_CLAIM_BYTES;
/// Offset of the signed message inside the `OPEN_ANON_POOL_CHANNEL` instruction data (after the
/// opcode), where the attestation's offsets point.
pub const VERIFIED_OPEN_MESSAGE_OFFSET: u16 = 1;
/// Bytes of one `Ed25519SignatureOffsets` entry.
const ED25519_OFFSETS_BYTES: usize = 14;
/// Bytes of the precompile header (`num_signatures`, padding).
const ED25519_HEADER_BYTES: usize = 2;
/// Bytes one attester adds to the precompile: offsets entry, pubkey, signature.
pub const VERIFIED_OPEN_BYTES_PER_SIGNER: usize = ED25519_OFFSETS_BYTES + 32 + 64;
/// Exact `VERIFIED_OPEN` precompile instruction data for `k` signers: header, `k` offsets
/// entries, and `k` `(pubkey, signature)` pairs; the message is read from the open instruction
/// itself (`2 + 110 * k` B).
pub const fn verified_open_attestation_len(k: usize) -> usize {
    ED25519_HEADER_BYTES + k * VERIFIED_OPEN_BYTES_PER_SIGNER
}
/// `instruction_index` meaning "the precompile instruction itself".
const ED25519_THIS_IX: u16 = u16::MAX;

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
/// halving runtime BLAKE3 compression cost on SBF during `OPEN_ANON_POOL_CHANNEL`.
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
    /// A roster entry has a zero, repeated or non-strict key or a zero vendor; the roster is
    /// already complete; or, once complete, losing any one vendor leaves no valid quorum.
    InvalidAttesters,
    /// The `(k, M, max_per_vendor)` quorum policy is out of range: `1 <= k <= 5`,
    /// `k <= M <= 32`, and `1 <= max_per_vendor < k` (`max_per_vendor = 1` when `k = 1`).
    InvalidQuorumPolicy,
    /// The vault's roster has fewer than `M` entries yet: no deposit or open until it is complete.
    RosterIncomplete,
    /// The attestation instruction is not the `Ed25519SigVerify` precompile.
    AttestationNotPrecompile,
    /// The precompile data is not the canonical `k`-signature `VERIFIED_OPEN` layout, or a
    /// signature is non-canonical.
    MalformedAttestation,
    /// The signed message is not `VERIFIED_OPEN_DOMAIN || claim` inside the open instruction.
    AttestationMessageMismatch,
    /// A signer is not a pinned attester, or one attester signs twice.
    AttestationSigner,
    /// More than `max_per_vendor` of the `k` signers share one vendor.
    AttestationVendorCap,
}

/// Public claim checked when opening an unlinkable channel from `DRGPOOL2` via a verified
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

    /// The message every attester signs after verifying the claim's `PoolDelegationBundle`:
    /// `VERIFIED_OPEN_DOMAIN || self.to_bytes()` (`226 B`).
    pub fn verified_open_message(&self) -> [u8; VERIFIED_OPEN_MESSAGE_BYTES] {
        let mut out = [0u8; VERIFIED_OPEN_MESSAGE_BYTES];
        out[..VERIFIED_OPEN_DOMAIN.len()].copy_from_slice(VERIFIED_OPEN_DOMAIN);
        self.write_bytes(&mut out[VERIFIED_OPEN_DOMAIN.len()..]);
        out
    }
}

/// One verifier attester a pool trusts to check `PoolDelegationBundle`s off-chain: an Ed25519 key
/// held in an enclave, tagged with its TEE vendor (`vendor != 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolAttester {
    pub key: [u8; 32],
    pub vendor: u8,
}

impl PoolAttester {
    /// Packed `pubkey || vendor` (`33 B`).
    pub fn write(&self, dst: &mut [u8]) {
        dst[..32].copy_from_slice(&self.key);
        dst[32] = self.vendor;
    }

    /// Inverse of [`Self::write`] over the first `33 B` of `src`.
    pub fn read(src: &[u8]) -> Self {
        Self {
            key: src[..32].try_into().expect("32"),
            vendor: src[32],
        }
    }
}

/// A pool's `(k, M, max_per_vendor)` open quorum: an open needs `k` distinct attesters of the `M`
/// pinned, with at most `max_per_vendor` of the `k` from any one vendor. `max_per_vendor < k`
/// (for `k > 1`) means every open spans at least two vendors, so no single vendor's silicon can
/// forge one; [`check_roster_vendor_liveness`] means no single vendor's outage can freeze opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolQuorumPolicy {
    pub threshold_k: u8,
    pub num_attesters: u8,
    pub max_per_vendor: u8,
}

impl PoolQuorumPolicy {
    /// `1 <= k <= POOL_ATTEST_K_MAX`, `k + 1 <= M <= POOL_ATTESTERS_MAX` (an `M == k` pool can
    /// never satisfy vendor-outage liveness because losing any vendor leaves `< k` signers), and
    /// `1 <= max_per_vendor < k` (`max_per_vendor = 1` when `k = 1`).
    pub const fn validate(&self) -> Result<(), AnonPoolError> {
        let k = self.threshold_k as usize;
        let m = self.num_attesters as usize;
        let cap_ok = if k == 1 {
            self.max_per_vendor == 1
        } else {
            self.max_per_vendor >= 1 && self.max_per_vendor < self.threshold_k
        };
        if k == 0 || k > POOL_ATTEST_K_MAX || m <= k || m > POOL_ATTESTERS_MAX || !cap_ok {
            return Err(AnonPoolError::InvalidQuorumPolicy);
        }
        Ok(())
    }
}

/// With `vendor_at(i)` for `i < M`: every vendor contributes at most `max_per_vendor` signers to
/// an open, and after removing the largest such contribution (one vendor entirely dark, revoked
/// or censoring) at least `k` usable signers remain. `O(M^2)` byte compares, no stack tables.
pub fn check_roster_vendor_liveness(
    policy: &PoolQuorumPolicy,
    vendor_at: impl Fn(usize) -> u8,
) -> Result<(), AnonPoolError> {
    let m = usize::from(policy.num_attesters);
    let (mut total, mut worst) = (0usize, 0usize);
    for i in 0..m {
        let v = vendor_at(i);
        if (0..i).any(|j| vendor_at(j) == v) {
            continue;
        }
        let count = (i..m).filter(|&j| vendor_at(j) == v).count();
        let cap = count.min(usize::from(policy.max_per_vendor));
        total += cap;
        worst = worst.max(cap);
    }
    if total - worst < usize::from(policy.threshold_k) {
        return Err(AnonPoolError::InvalidAttesters);
    }
    Ok(())
}

/// Full roster check for host callers and tests: the policy is valid, `entries.len() == M`, every
/// key is non-zero, pairwise distinct and accepted by `check_point`, every vendor is non-zero, and
/// [`check_roster_vendor_liveness`] holds.
pub fn validate_pool_roster(
    policy: &PoolQuorumPolicy,
    entries: &[PoolAttester],
    check_point: fn(&[u8; 32]) -> bool,
) -> Result<(), AnonPoolError> {
    policy.validate()?;
    if entries.len() != usize::from(policy.num_attesters) {
        return Err(AnonPoolError::InvalidAttesters);
    }
    for (i, e) in entries.iter().enumerate() {
        if is_zero_32(&e.key) || e.vendor == 0 || !check_point(&e.key) {
            return Err(AnonPoolError::InvalidAttesters);
        }
        if entries[..i].iter().any(|p| p.key == e.key) {
            return Err(AnonPoolError::InvalidAttesters);
        }
    }
    check_roster_vendor_liveness(policy, |i| entries[i].vendor)
}

/// The instructions an open needs to prove its claim was attested: the `Ed25519SigVerify`
/// precompile instruction (as loaded from the instructions sysvar) and the open instruction itself,
/// which carries the signed message at [`VERIFIED_OPEN_MESSAGE_OFFSET`].
#[derive(Clone, Copy, Debug)]
pub struct OpenAttestation<'a> {
    pub ed25519_program_id: &'a [u8; 32],
    pub ed25519_ix_data: &'a [u8],
    pub open_ix_index: u16,
    pub open_ix_data: &'a [u8],
}

/// Encode into `out` the `VERIFIED_OPEN` precompile instruction data for `signers.len()` attester
/// signatures `(pubkey, signature)` over the message of the open instruction at transaction index
/// `open_ix_index`; returns the length written ([`verified_open_attestation_len`]).
pub fn encode_verified_open_attestation_into(
    signers: &[([u8; 32], [u8; 64])],
    open_ix_index: u16,
    out: &mut [u8],
) -> Result<usize, AnonPoolError> {
    let k = signers.len();
    let len = verified_open_attestation_len(k);
    if k == 0 || k > POOL_ATTEST_K_MAX || out.len() < len {
        return Err(AnonPoolError::MalformedAttestation);
    }
    out[0] = k as u8;
    out[1] = 0;
    let data0 = ED25519_HEADER_BYTES + k * ED25519_OFFSETS_BYTES;
    for (i, (pk, sig)) in signers.iter().enumerate() {
        let pk_at = data0 + i * 96;
        let fields = [
            (pk_at + 32) as u16,
            ED25519_THIS_IX,
            pk_at as u16,
            ED25519_THIS_IX,
            VERIFIED_OPEN_MESSAGE_OFFSET,
            VERIFIED_OPEN_MESSAGE_BYTES as u16,
            open_ix_index,
        ];
        let at = ED25519_HEADER_BYTES + i * ED25519_OFFSETS_BYTES;
        for (f_i, f) in fields.iter().enumerate() {
            out[at + 2 * f_i..at + 2 * f_i + 2].copy_from_slice(&f.to_le_bytes());
        }
        out[pk_at..pk_at + 32].copy_from_slice(pk);
        out[pk_at + 32..pk_at + 96].copy_from_slice(sig);
    }
    Ok(len)
}

/// Heap-allocating [`encode_verified_open_attestation_into`].
#[cfg(feature = "alloc")]
pub fn encode_verified_open_attestation(
    signers: &[([u8; 32], [u8; 64])],
    open_ix_index: u16,
) -> Result<Vec<u8>, AnonPoolError> {
    let mut out = alloc::vec![0u8; verified_open_attestation_len(signers.len())];
    encode_verified_open_attestation_into(signers, open_ix_index, &mut out)?;
    Ok(out)
}

/// Check that `att` proves the vault's `(k, M, max_per_vendor)` quorum signed `claim`: the
/// attestation instruction is the `Ed25519SigVerify` precompile (whose signatures the runtime
/// verified before the open ran, at no program compute) carrying exactly `k` signatures in the
/// canonical layout of [`encode_verified_open_attestation_into`], each with a canonical scalar and
/// a nonce point accepted by `check_point`, each over exactly `claim.verified_open_message()`
/// inside the open instruction, from `k` distinct pinned attesters of which at most
/// `max_per_vendor` share a vendor. Returns the signers' roster slots as a bitmask.
pub fn check_verified_open_attestation<D: AsRef<[u8]>>(
    vault: &PoolVaultState<D>,
    claim: &PoolOpenClaim,
    att: &OpenAttestation<'_>,
    check_point: fn(&[u8; 32]) -> bool,
) -> Result<u32, AnonPoolError> {
    if !vault.is_roster_complete() {
        return Err(AnonPoolError::RosterIncomplete);
    }
    if att.ed25519_program_id != &crate::protocol::ED25519_PROGRAM_ID {
        return Err(AnonPoolError::AttestationNotPrecompile);
    }
    let k = usize::from(vault.threshold_k());
    let cap = usize::from(vault.max_per_vendor());
    let d = att.ed25519_ix_data;
    if d.len() != verified_open_attestation_len(k) || usize::from(d[0]) != k || d[1] != 0 {
        return Err(AnonPoolError::MalformedAttestation);
    }
    let msg_at = usize::from(VERIFIED_OPEN_MESSAGE_OFFSET);
    if att.open_ix_data.get(msg_at..msg_at + VERIFIED_OPEN_MESSAGE_BYTES)
        != Some(&claim.verified_open_message()[..])
    {
        return Err(AnonPoolError::AttestationMessageMismatch);
    }
    let data0 = ED25519_HEADER_BYTES + k * ED25519_OFFSETS_BYTES;
    let mut slots = 0u32;
    let mut vendors = [0u8; POOL_ATTEST_K_MAX];
    for i in 0..k {
        let at = ED25519_HEADER_BYTES + i * ED25519_OFFSETS_BYTES;
        let field = |f: usize| u16::from_le_bytes([d[at + 2 * f], d[at + 2 * f + 1]]);
        let pk_at = data0 + i * 96;
        if field(0) != (pk_at + 32) as u16
            || field(1) != ED25519_THIS_IX
            || field(2) != pk_at as u16
            || field(3) != ED25519_THIS_IX
        {
            return Err(AnonPoolError::MalformedAttestation);
        }
        if field(4) != VERIFIED_OPEN_MESSAGE_OFFSET
            || usize::from(field(5)) != VERIFIED_OPEN_MESSAGE_BYTES
            || field(6) != att.open_ix_index
        {
            return Err(AnonPoolError::AttestationMessageMismatch);
        }
        let sig = &d[pk_at + 32..pk_at + 96];
        if !crate::protocol::scalar_is_canonical(sig[32..].try_into().expect("32"))
            || !check_point(sig[..32].try_into().expect("32"))
        {
            return Err(AnonPoolError::MalformedAttestation);
        }
        let slot = vault
            .slot_of(arr32(d, pk_at))
            .ok_or(AnonPoolError::AttestationSigner)?;
        if slots & (1u32 << slot) != 0 {
            return Err(AnonPoolError::AttestationSigner);
        }
        slots |= 1u32 << slot;
        let vendor = vault.attester(slot).vendor;
        if vendors[..i].iter().filter(|&&v| v == vendor).count() >= cap {
            return Err(AnonPoolError::AttestationVendorCap);
        }
        vendors[i] = vendor;
    }
    Ok(slots)
}

/// Why [`OpenQuorumBuilder::offer`] turned a signature away.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuorumReject {
    /// The key is not pinned in the vault's roster (a rogue or misconfigured peer).
    NotPinned,
    /// The key's signature is already held (a replay or echo of another response).
    Duplicate,
    /// The signature does not verify over this claim's `VERIFIED_OPEN` message, or is not in the
    /// strict form the open's on-chain check accepts (a lying or corrupted peer).
    BadSignature,
    /// The key's vendor already supplies `max_per_vendor` signers; the signature is honest but
    /// cannot join this quorum.
    VendorCapFull,
    /// `k` signatures are already held.
    Complete,
}

impl QuorumReject {
    /// The response is evidence against the peer that sent it (not merely surplus).
    pub const fn blames_peer(&self) -> bool {
        matches!(self, Self::NotPinned | Self::Duplicate | Self::BadSignature)
    }
}

/// Assembles the `k` attester signatures of one open as responses arrive, in any order: every
/// offer is checked on arrival exactly as the open's on-chain check and the `Ed25519SigVerify`
/// precompile will check it (pinned key, distinct signer, `max_per_vendor` cap, strict signature
/// over this claim's message), so one bad signature can never reach the transaction and fail it
/// for everyone. Accepting greedily is optimal: the per-vendor cap is a partition matroid, so the
/// first `k` acceptable signatures complete a quorum whenever any `k` among the offers can.
pub struct OpenQuorumBuilder<'v, D> {
    vault: &'v PoolVaultState<D>,
    message: [u8; VERIFIED_OPEN_MESSAGE_BYTES],
    signers: [([u8; 32], [u8; 64]); POOL_ATTEST_K_MAX],
    vendors: [u8; POOL_ATTEST_K_MAX],
    slots: u32,
    len: usize,
}

impl<'v, D: AsRef<[u8]>> OpenQuorumBuilder<'v, D> {
    /// Start a quorum for `claim` under `vault`'s policy; refuses an incomplete roster.
    pub fn new(vault: &'v PoolVaultState<D>, claim: &PoolOpenClaim) -> Result<Self, AnonPoolError> {
        if !vault.is_roster_complete() {
            return Err(AnonPoolError::RosterIncomplete);
        }
        Ok(Self {
            vault,
            message: claim.verified_open_message(),
            signers: [([0; 32], [0; 64]); POOL_ATTEST_K_MAX],
            vendors: [0; POOL_ATTEST_K_MAX],
            slots: 0,
            len: 0,
        })
    }

    /// The message every attester signs for this claim.
    pub fn message(&self) -> &[u8; VERIFIED_OPEN_MESSAGE_BYTES] {
        &self.message
    }

    /// Offer one `(pubkey, signature)`. `verify(pubkey, message, signature)` must be strict
    /// Ed25519 verification (`verify_strict`); `check_point` is the strict point check the open
    /// applies to the signature's nonce point. Returns the signer's roster slot when accepted.
    pub fn offer(
        &mut self,
        pubkey: &[u8; 32],
        signature: &[u8; 64],
        verify: impl Fn(&[u8; 32], &[u8], &[u8; 64]) -> bool,
        check_point: fn(&[u8; 32]) -> bool,
    ) -> Result<usize, QuorumReject> {
        let k = usize::from(self.vault.threshold_k());
        if self.len == k {
            return Err(QuorumReject::Complete);
        }
        let slot = self.vault.slot_of(pubkey).ok_or(QuorumReject::NotPinned)?;
        if self.slots & (1u32 << slot) != 0 {
            return Err(QuorumReject::Duplicate);
        }
        if !crate::protocol::scalar_is_canonical(signature[32..].try_into().expect("32"))
            || !check_point(signature[..32].try_into().expect("32"))
            || !verify(pubkey, &self.message, signature)
        {
            return Err(QuorumReject::BadSignature);
        }
        let vendor = self.vault.attester(slot).vendor;
        let same = self.vendors[..self.len]
            .iter()
            .filter(|&&v| v == vendor)
            .count();
        if same >= usize::from(self.vault.max_per_vendor()) {
            return Err(QuorumReject::VendorCapFull);
        }
        self.signers[self.len] = (*pubkey, *signature);
        self.vendors[self.len] = vendor;
        self.slots |= 1u32 << slot;
        self.len += 1;
        Ok(slot)
    }

    /// `k` signatures are held.
    pub fn is_complete(&self) -> bool {
        self.len == usize::from(self.vault.threshold_k())
    }

    /// Accepted signatures in arrival order.
    pub fn signers(&self) -> &[([u8; 32], [u8; 64])] {
        &self.signers[..self.len]
    }

    /// Accepted roster slots as a bitmask.
    pub fn slots(&self) -> u32 {
        self.slots
    }
}

/// Byte offsets of the packed `DRGPOOL2` account ([`AnonPoolState`]).
/// Ring slots and fill counts derive purely from `NEXT_LEAF_INDEX`.
pub mod pool_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const PAYMENT_MINT: usize = 40; // 32
    pub const DENOMINATION: usize = 72; // 8
    pub const QSAG_VAULT: usize = 80; // 32
    pub const DEPTH: usize = 112; // 1
    pub const BUMP: usize = 113; // 1
    pub const NEXT_LEAF_INDEX: usize = 114; // 4
    pub const FRONTIER: usize = 118; // ANON_POOL_DEPTH * 32
    pub const RECENT_ROOTS: usize = FRONTIER + super::ANON_POOL_DEPTH * 32; // RECENT_ROOTS_CAP * 32
    pub const CHECKPOINT_ROOTS: usize = RECENT_ROOTS + super::RECENT_ROOTS_CAP * 32; // CHECKPOINT_ROOTS_CAP * 32
}

/// Exact packed `DRGPOOL2` account size (`9,974 B`, under the `10,240 B` one `create_account` CPI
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
    /// Authorized `qsag` `PQVAULT2` treasury PDA that funds pool spends via `SPEND_ATOMIC_1TX`.
    pub qsag_vault: [u8; 32],
    /// Tree depth `D` in `1..=ANON_POOL_DEPTH` (default `20`, fast `10`).
    pub depth: u8,
    pub bump: u8,
}

/// Compact header snapshot of an on-chain `DRGPOOL2` [`AnonPoolState`] (`118 B`, safe on SBF stack).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolHeader {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub depth: u8,
    pub bump: u8,
    pub next_leaf_index: u32,
}

impl AnonPoolHeader {
    #[inline]
    pub const fn capacity(&self) -> u32 {
        1u32 << self.depth
    }

    /// Filled fast-ring slots: the empty root and every root since, up to [`RECENT_ROOTS_CAP`].
    #[inline]
    pub const fn root_count(&self) -> usize {
        let n = self.next_leaf_index as usize + 1;
        if n < RECENT_ROOTS_CAP {
            n
        } else {
            RECENT_ROOTS_CAP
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
/// (`9,974 B`): header, `D`-level left-sibling frontier, `224`-entry fast root ring, and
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
    /// Fast-ring slot of the root after `n` deposits.
    #[inline]
    const fn root_slot(n: u32) -> usize {
        n as usize % RECENT_ROOTS_CAP
    }

    /// Checkpoint-ring slot of checkpoint `j >= 1`.
    #[inline]
    const fn checkpoint_slot(j: u32) -> usize {
        (j as usize - 1) % CHECKPOINT_ROOTS_CAP
    }

    /// Validate the header of a packed `DRGPOOL2` buffer and wrap it (no copy, `O(1)` CU).
    ///
    /// Refuses wrong length/discriminator, zero `pool_id`, depth outside `1..=20`, zero
    /// denomination, and `next_leaf_index > 2^depth`. Deliberately skips the `O(LEN)` zero scan of
    /// unwritten ring slots to save SBF CU; off-chain callers requiring canonical zero-fill
    /// verification can use [`Self::load_strict`].
    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != ANON_POOL_STATE_LEN || b[pool_off::DISC..pool_off::DISC + 8] != POOL_DISC {
            return None;
        }
        if is_zero_32(arr32(b, pool_off::POOL_ID)) {
            return None;
        }
        let depth = b[pool_off::DEPTH];
        if depth == 0 || usize::from(depth) > ANON_POOL_DEPTH {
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
        for i in s.root_count()..RECENT_ROOTS_CAP {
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

    /// Underlying packed `DRGPOOL2` account bytes (`ANON_POOL_STATE_LEN = 9,974 B`).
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

    /// Compact `118 B` header snapshot safe to copy across account borrow boundaries on SBF.
    #[inline]
    pub fn header(&self) -> AnonPoolHeader {
        AnonPoolHeader {
            pool_id: *self.pool_id(),
            payment_mint: *self.payment_mint(),
            denomination: self.denomination(),
            qsag_vault: *self.qsag_vault(),
            depth: self.depth(),
            bump: self.bump(),
            next_leaf_index: self.next_leaf_index(),
        }
    }

    /// Maximum leaf capacity (`2^depth`).
    #[inline]
    pub fn capacity(&self) -> u32 {
        1u32 << self.depth()
    }

    /// Filled fast-ring slots (`1..=RECENT_ROOTS_CAP`), derived from `next_leaf_index`.
    #[inline]
    pub fn root_count(&self) -> usize {
        let n = self.next_leaf_index() as usize + 1;
        if n < RECENT_ROOTS_CAP {
            n
        } else {
            RECENT_ROOTS_CAP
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
        arr32(self.bytes(), pool_off::RECENT_ROOTS + slot * 32)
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
        *self.recent_root_at(Self::root_slot(self.next_leaf_index()))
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
        let mut idx = next % RECENT_ROOTS_CAP;
        let mut rem = fast_count;
        while rem > 0 {
            if Self::eq_root_words(self.recent_root_at(idx), r0, r1, r2, r3) {
                return true;
            }
            idx = if idx == 0 {
                RECENT_ROOTS_CAP - 1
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
    /// The claim's proof itself is checked off-chain; on-chain, [`check_verified_open_attestation`]
    /// binds the claim to that check.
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
    /// Initialize an empty `DRGPOOL2` pool in place over a freshly created (zeroed)
    /// `ANON_POOL_STATE_LEN`-byte account buffer; refuses a wrong length or a buffer that already
    /// carries a discriminator.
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
        b[pool_off::BUMP] = p.bump;
        b[pool_off::RECENT_ROOTS..pool_off::RECENT_ROOTS + 32]
            .copy_from_slice(&ANON_POOL_ZERO_HASHES[usize::from(p.depth)]);
        Ok(Self { data })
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
        let n = idx + 1;
        b[pool_off::NEXT_LEAF_INDEX..pool_off::NEXT_LEAF_INDEX + 4]
            .copy_from_slice(&n.to_le_bytes());
        let r = pool_off::RECENT_ROOTS + Self::root_slot(n) * 32;
        b[r..r + 32].copy_from_slice(&cur);
        if n % CHECKPOINT_INTERVAL == 0 {
            let c = pool_off::CHECKPOINT_ROOTS
                + Self::checkpoint_slot(n / CHECKPOINT_INTERVAL) * 32;
            b[c..c + 32].copy_from_slice(&cur);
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
    /// `DRGPOOL2` pool in place without ever placing the `9.97 KB` account on the stack.
    pub fn new_boxed(p: &AnonPoolParams) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; ANON_POOL_STATE_LEN].into_boxed_slice();
        Self::init(buf, p)
    }
}

/// Byte offsets of the packed `DRGPVLT3` pool vault account ([`PoolVaultState`]).
pub mod vault_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const LIABILITY: usize = 40; // 8
    pub const TOTAL_DEPOSITS: usize = 48; // 8
    pub const TOTAL_OPENS: usize = 56; // 8
    pub const BUMP: usize = 64; // 1
    pub const THRESHOLD_K: usize = 65; // 1
    pub const NUM_ATTESTERS: usize = 66; // 1
    pub const MAX_PER_VENDOR: usize = 67; // 1
    pub const ROSTER_LEN: usize = 68; // 1
    pub const PAD: usize = 69; // 3, zero
    pub const ROSTER: usize = 72; // POOL_ATTESTERS_MAX * 33
}

/// Exact packed `DRGPVLT3` account size (`1,128 B`): header plus [`POOL_ATTESTERS_MAX`] roster
/// slots; slots at or past the roster length are zero.
pub const POOL_VAULT_STATE_LEN: usize =
    vault_off::ROSTER + POOL_ATTESTERS_MAX * POOL_ATTESTER_ENTRY_BYTES;

/// Zero-copy view of the on-chain `[b"anonpool_vault", pool_id]` SOL escrow & accounting PDA
/// (`DRGPVLT3`, `1,128 B`, `#![no_std]`).
///
/// Tracks `liability_lamports` across every `DEPOSIT_ANON_POOL_LEAF` (`+denomination`) and
/// `OPEN_ANON_POOL_CHANNEL` (`-denomination`) so neither a malformed `qsag` co-execution nor a
/// rent-draining debit can violate pool SOL conservation, and pins the pool's
/// [`PoolQuorumPolicy`] and its roster of up to [`POOL_ATTESTERS_MAX`] [`PoolAttester`]s, any `k`
/// vendor-diverse of which vouch with `VERIFIED_OPEN` signatures that an open's `panzk-passkey`
/// `PoolDelegationBundle` verified off-chain.
///
/// The roster is written by `INIT_ANON_POOL` and, past what one transaction carries, by
/// `APPEND_POOL_ATTESTERS`; until it holds all `M` entries the pool takes no deposit and no open.
/// Every accessor reads the account in place, so SBF handlers never copy the roster onto their
/// stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolVaultState<D> {
    data: D,
}

impl<D: AsRef<[u8]>> PoolVaultState<D> {
    /// Validate the header of a packed `DRGPVLT3` buffer and wrap it (no copy, `O(1)`): length,
    /// discriminator, non-zero pool id, a valid [`PoolQuorumPolicy`], roster length at most `M`,
    /// and zero padding. Roster entries were validated when the program wrote them; off-chain
    /// callers wanting that re-checked use [`Self::load_strict`].
    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != POOL_VAULT_STATE_LEN
            || b[vault_off::DISC..vault_off::DISC + 8] != POOL_VAULT_DISC
            || is_zero_32(arr32(b, vault_off::POOL_ID))
            || b[vault_off::PAD..vault_off::ROSTER] != [0u8; 3]
        {
            return None;
        }
        let s = Self { data };
        if s.policy().validate().is_err() || s.roster_len() > s.num_attesters() {
            return None;
        }
        Some(s)
    }

    /// [`Self::load`] plus the full roster rules: every written entry has a non-zero key accepted
    /// by `check_point`, a non-zero vendor and a key distinct from every other; every unwritten
    /// slot is zero; a complete roster passes [`check_roster_vendor_liveness`].
    pub fn load_strict(data: D, check_point: fn(&[u8; 32]) -> bool) -> Option<Self> {
        let s = Self::load(data)?;
        let n = usize::from(s.roster_len());
        for i in 0..n {
            let e = s.attester(i);
            if is_zero_32(&e.key)
                || e.vendor == 0
                || !check_point(&e.key)
                || (0..i).any(|j| s.entry_key(j) == &e.key)
            {
                return None;
            }
        }
        let tail = vault_off::ROSTER + n * POOL_ATTESTER_ENTRY_BYTES;
        if s.bytes()[tail..].iter().any(|&b| b != 0) {
            return None;
        }
        if s.is_roster_complete()
            && check_roster_vendor_liveness(&s.policy(), |i| s.entry_vendor(i)).is_err()
        {
            return None;
        }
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

    /// Signatures an open needs (`k`).
    #[inline]
    pub fn threshold_k(&self) -> u8 {
        self.bytes()[vault_off::THRESHOLD_K]
    }

    /// Attesters the roster pins once complete (`M`).
    #[inline]
    pub fn num_attesters(&self) -> u8 {
        self.bytes()[vault_off::NUM_ATTESTERS]
    }

    /// Most signers of one open that may share a vendor.
    #[inline]
    pub fn max_per_vendor(&self) -> u8 {
        self.bytes()[vault_off::MAX_PER_VENDOR]
    }

    #[inline]
    pub fn policy(&self) -> PoolQuorumPolicy {
        PoolQuorumPolicy {
            threshold_k: self.threshold_k(),
            num_attesters: self.num_attesters(),
            max_per_vendor: self.max_per_vendor(),
        }
    }

    /// Roster entries written so far (`0..=M`).
    #[inline]
    pub fn roster_len(&self) -> u8 {
        self.bytes()[vault_off::ROSTER_LEN]
    }

    /// All `M` attesters are pinned: deposits and opens are live.
    #[inline]
    pub fn is_roster_complete(&self) -> bool {
        self.roster_len() == self.num_attesters()
    }

    #[inline]
    fn entry_key(&self, i: usize) -> &[u8; 32] {
        arr32(
            self.bytes(),
            vault_off::ROSTER + i * POOL_ATTESTER_ENTRY_BYTES,
        )
    }

    #[inline]
    fn entry_vendor(&self, i: usize) -> u8 {
        self.bytes()[vault_off::ROSTER + i * POOL_ATTESTER_ENTRY_BYTES + 32]
    }

    /// Roster slot `i < roster_len()`.
    #[inline]
    pub fn attester(&self, i: usize) -> PoolAttester {
        PoolAttester {
            key: *self.entry_key(i),
            vendor: self.entry_vendor(i),
        }
    }

    /// The written roster entries, zero-copy.
    pub fn attesters(&self) -> impl Iterator<Item = PoolAttester> + '_ {
        (0..usize::from(self.roster_len())).map(|i| self.attester(i))
    }

    /// Roster slot holding `key`, if it is pinned.
    pub fn slot_of(&self, key: &[u8; 32]) -> Option<usize> {
        (0..usize::from(self.roster_len())).find(|&i| self.entry_key(i) == key)
    }
}

impl<D: AsRef<[u8]> + AsMut<[u8]>> PoolVaultState<D> {
    /// Initialize an empty-roster vault in place over a freshly created (zeroed)
    /// [`POOL_VAULT_STATE_LEN`]-byte buffer; refuses a zero pool id, an invalid policy, a wrong
    /// length or a buffer that already carries a discriminator.
    pub fn init(
        mut data: D,
        pool_id: &[u8; 32],
        bump: u8,
        policy: &PoolQuorumPolicy,
    ) -> Result<Self, AnonPoolError> {
        if is_zero_32(pool_id) {
            return Err(AnonPoolError::ZeroPoolId);
        }
        policy.validate()?;
        let b = data.as_mut();
        if b.len() != POOL_VAULT_STATE_LEN || b[vault_off::DISC..vault_off::DISC + 8] != [0u8; 8] {
            return Err(AnonPoolError::AlreadyInitialized);
        }
        b.fill(0);
        b[vault_off::DISC..vault_off::DISC + 8].copy_from_slice(&POOL_VAULT_DISC);
        b[vault_off::POOL_ID..vault_off::POOL_ID + 32].copy_from_slice(pool_id);
        b[vault_off::BUMP] = bump;
        b[vault_off::THRESHOLD_K] = policy.threshold_k;
        b[vault_off::NUM_ATTESTERS] = policy.num_attesters;
        b[vault_off::MAX_PER_VENDOR] = policy.max_per_vendor;
        Ok(Self { data })
    }

    /// Append packed `pubkey || vendor` entries (`entries.len()` a multiple of `33`) to an
    /// incomplete roster. Every new key must be non-zero, accepted by `check_point` and distinct
    /// from every pinned and every other new key, every vendor non-zero, and the roster must not
    /// overflow `M`; the entry that completes the roster also requires
    /// [`check_roster_vendor_liveness`]. Validates everything before writing anything. Returns
    /// whether the roster is now complete.
    pub fn append_attesters(
        &mut self,
        entries: &[u8],
        check_point: fn(&[u8; 32]) -> bool,
    ) -> Result<bool, AnonPoolError> {
        let have = usize::from(self.roster_len());
        let m = usize::from(self.num_attesters());
        if entries.len() % POOL_ATTESTER_ENTRY_BYTES != 0 {
            return Err(AnonPoolError::InvalidAttesters);
        }
        let n = entries.len() / POOL_ATTESTER_ENTRY_BYTES;
        if have + n > m {
            return Err(AnonPoolError::InvalidAttesters);
        }
        let new_key = |j: usize| arr32(entries, j * POOL_ATTESTER_ENTRY_BYTES);
        for j in 0..n {
            let key = new_key(j);
            let vendor = entries[j * POOL_ATTESTER_ENTRY_BYTES + 32];
            if is_zero_32(key)
                || vendor == 0
                || !check_point(key)
                || (0..have).any(|i| self.entry_key(i) == key)
                || (0..j).any(|i| new_key(i) == key)
            {
                return Err(AnonPoolError::InvalidAttesters);
            }
        }
        let complete = have + n == m;
        if complete {
            let vendor_at = |i: usize| {
                if i < have {
                    self.entry_vendor(i)
                } else {
                    entries[(i - have) * POOL_ATTESTER_ENTRY_BYTES + 32]
                }
            };
            check_roster_vendor_liveness(&self.policy(), vendor_at)?;
        }
        let at = vault_off::ROSTER + have * POOL_ATTESTER_ENTRY_BYTES;
        let b = self.data.as_mut();
        b[at..at + entries.len()].copy_from_slice(entries);
        b[vault_off::ROSTER_LEN] = (have + n) as u8;
        Ok(complete)
    }

    /// Replace one existing pinned attester `old_key` in place with `new_entry`, re-checking
    /// strict Ed25519 key validity, roster uniqueness, and full multi-vendor liveness before
    /// writing. Requires a complete roster (`roster_len == M`).
    pub fn rotate_attester(
        &mut self,
        old_key: &[u8; 32],
        new_entry: PoolAttester,
        check_point: fn(&[u8; 32]) -> bool,
    ) -> Result<(), AnonPoolError> {
        if !self.is_roster_complete() {
            return Err(AnonPoolError::RosterIncomplete);
        }
        let m = usize::from(self.num_attesters());
        let idx = self.slot_of(old_key).ok_or(AnonPoolError::InvalidAttesters)?;
        if is_zero_32(&new_entry.key)
            || new_entry.vendor == 0
            || !check_point(&new_entry.key)
            || new_entry.key == *old_key
            || (0..m).any(|i| self.entry_key(i) == &new_entry.key)
        {
            return Err(AnonPoolError::InvalidAttesters);
        }
        let vendor_at = |i: usize| {
            if i == idx {
                new_entry.vendor
            } else {
                self.entry_vendor(i)
            }
        };
        check_roster_vendor_liveness(&self.policy(), vendor_at)?;
        let at = vault_off::ROSTER + idx * POOL_ATTESTER_ENTRY_BYTES;
        new_entry.write(&mut self.data.as_mut()[at..at + POOL_ATTESTER_ENTRY_BYTES]);
        Ok(())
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
    /// Heap-allocated vault initialized with `policy` and the whole roster `entries`
    /// (host mirrors and tests).
    pub fn new_boxed(
        pool_id: &[u8; 32],
        bump: u8,
        policy: &PoolQuorumPolicy,
        entries: &[PoolAttester],
        check_point: fn(&[u8; 32]) -> bool,
    ) -> Result<Self, AnonPoolError> {
        let buf = alloc::vec![0u8; POOL_VAULT_STATE_LEN].into_boxed_slice();
        let mut vault = Self::init(buf, pool_id, bump, policy)?;
        let packed = pack_pool_attesters(entries);
        if !vault.append_attesters(&packed, check_point)? {
            return Err(AnonPoolError::RosterIncomplete);
        }
        Ok(vault)
    }
}

/// Pack roster entries as consecutive `pubkey || vendor` records.
#[cfg(feature = "alloc")]
pub fn pack_pool_attesters(entries: &[PoolAttester]) -> Vec<u8> {
    let mut out = alloc::vec![0u8; entries.len() * POOL_ATTESTER_ENTRY_BYTES];
    for (e, dst) in entries
        .iter()
        .zip(out.chunks_exact_mut(POOL_ATTESTER_ENTRY_BYTES))
    {
        e.write(dst);
    }
    out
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

/// Instruction payload for `INIT_ANON_POOL` (opcode `17`, `112 + 33 * n` B body): the pool
/// parameters, the vault's [`PoolQuorumPolicy`], and the first `n <= M` roster entries (packed
/// `pubkey || vendor`, read in place). A roster larger than one transaction carries
/// ([`INIT_ANON_POOL_MAX_ATTESTERS`]) is completed by `APPEND_POOL_ATTESTERS`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitAnonPoolArgs<'a> {
    pub pool_id: [u8; 32],
    pub payment_mint: [u8; 32],
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub depth: u8,
    pub policy: PoolQuorumPolicy,
    pub attesters: &'a [u8],
}

/// Most roster entries one `INIT_ANON_POOL` transaction carries within `1,232 B`
/// (`412 + 33 * n` B with its five accounts and one signer).
pub const INIT_ANON_POOL_MAX_ATTESTERS: usize = 24;
/// Most roster entries one `APPEND_POOL_ATTESTERS` transaction carries within `1,232 B`
/// (`270 + 33 * n` B with its three accounts and one signer).
pub const APPEND_POOL_ATTESTERS_MAX_ATTESTERS: usize = 29;

impl<'a> InitAnonPoolArgs<'a> {
    /// Fixed body bytes before the roster entries.
    pub const FIXED_LEN: usize = 32 + 32 + 8 + 32 + 1 + 3;

    /// Body length (without the opcode).
    #[inline]
    pub fn body_len(&self) -> usize {
        Self::FIXED_LEN + self.attesters.len()
    }

    /// Opcode and body into `out[..1 + body_len()]`.
    pub fn encode_into(&self, out: &mut [u8]) -> Option<usize> {
        let n = 1 + self.body_len();
        if out.len() < n || self.attesters.len() % POOL_ATTESTER_ENTRY_BYTES != 0 {
            return None;
        }
        out[0] = crate::protocol::ix::INIT_ANON_POOL;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.payment_mint);
        out[65..73].copy_from_slice(&self.denomination.to_le_bytes());
        out[73..105].copy_from_slice(&self.qsag_vault);
        out[105] = self.depth;
        out[106] = self.policy.threshold_k;
        out[107] = self.policy.num_attesters;
        out[108] = self.policy.max_per_vendor;
        out[1 + Self::FIXED_LEN..n].copy_from_slice(self.attesters);
        Some(n)
    }

    #[cfg(feature = "alloc")]
    pub fn encode_vec(&self) -> Vec<u8> {
        let mut out = alloc::vec![0u8; 1 + self.body_len()];
        self.encode_into(&mut out)
            .expect("roster entries are whole 33 B records");
        out
    }

    /// Zero-copy decode; the roster entries borrow `body`.
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        if body.len() < Self::FIXED_LEN
            || (body.len() - Self::FIXED_LEN) % POOL_ATTESTER_ENTRY_BYTES != 0
        {
            return None;
        }
        Some(Self {
            pool_id: body[0..32].try_into().ok()?,
            payment_mint: body[32..64].try_into().ok()?,
            denomination: u64::from_le_bytes(body[64..72].try_into().ok()?),
            qsag_vault: body[72..104].try_into().ok()?,
            depth: body[104],
            policy: PoolQuorumPolicy {
                threshold_k: body[105],
                num_attesters: body[106],
                max_per_vendor: body[107],
            },
            attesters: &body[Self::FIXED_LEN..],
        })
    }
}

/// Instruction payload for `ROTATE_POOL_ATTESTER` (opcode `21`, `97 B` body):
/// `pool_id(32) || old_attester(32) || new_attester_key(32) || new_vendor(1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RotatePoolAttesterArgs {
    pub pool_id: [u8; 32],
    pub old_attester: [u8; 32],
    pub new_attester: PoolAttester,
}

impl RotatePoolAttesterArgs {
    pub const BODY_LEN: usize = 32 + 32 + POOL_ATTESTER_ENTRY_BYTES;

    #[cfg(feature = "alloc")]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = alloc::vec![0u8; 1 + Self::BODY_LEN];
        out[0] = crate::protocol::ix::ROTATE_POOL_ATTESTER;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.old_attester);
        self.new_attester
            .write(&mut out[65..65 + POOL_ATTESTER_ENTRY_BYTES]);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            pool_id: *arr32(body, 0),
            old_attester: *arr32(body, 32),
            new_attester: PoolAttester {
                key: *arr32(body, 64),
                vendor: body[96],
            },
        })
    }
}

/// Instruction payload for `APPEND_POOL_ATTESTERS` (opcode `20`, `32 + 33 * n` B body): more
/// packed `pubkey || vendor` roster entries for the incomplete vault of `pool_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AppendPoolAttestersArgs<'a> {
    pub pool_id: [u8; 32],
    pub attesters: &'a [u8],
}

impl<'a> AppendPoolAttestersArgs<'a> {
    #[cfg(feature = "alloc")]
    pub fn encode_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(33 + self.attesters.len());
        out.push(crate::protocol::ix::APPEND_POOL_ATTESTERS);
        out.extend_from_slice(&self.pool_id);
        out.extend_from_slice(self.attesters);
        out
    }

    /// Zero-copy decode; refuses an empty or ragged entry list.
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        let entries = body.get(32..)?;
        if entries.is_empty() || entries.len() % POOL_ATTESTER_ENTRY_BYTES != 0 {
            return None;
        }
        Some(Self {
            pool_id: body[..32].try_into().ok()?,
            attesters: entries,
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

/// Instruction payload for `OPEN_ANON_POOL_CHANNEL` (opcode `19`, `322 B` body). The body starts
/// with the attested message `VERIFIED_OPEN_DOMAIN || claim.to_bytes()`, so the attestation's
/// precompile reads it in place at [`VERIFIED_OPEN_MESSAGE_OFFSET`].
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
    pub const BODY_LEN: usize = VERIFIED_OPEN_MESSAGE_BYTES + 32 * 3;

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
        let m = 1 + VERIFIED_OPEN_MESSAGE_BYTES;
        out[1..m].copy_from_slice(&self.to_open_claim().verified_open_message());
        out[m..m + 32].copy_from_slice(&self.channel_nonce);
        out[m + 32..m + 64].copy_from_slice(&self.pk_chan);
        out[m + 64..m + 96].copy_from_slice(&self.refund_owner);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN
            || &body[..VERIFIED_OPEN_DOMAIN.len()] != VERIFIED_OPEN_DOMAIN
        {
            return None;
        }
        let claim = PoolOpenClaim::from_bytes(
            body[VERIFIED_OPEN_DOMAIN.len()..VERIFIED_OPEN_MESSAGE_BYTES]
                .try_into()
                .ok()?,
        );
        let m = VERIFIED_OPEN_MESSAGE_BYTES;
        Some(Self::from_claim_and_channel(
            &claim,
            body[m..m + 32].try_into().ok()?,
            body[m + 32..m + 64].try_into().ok()?,
            body[m + 64..m + 96].try_into().ok()?,
        ))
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
    use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
    use hfhss_wire::ed25519_strict::strict_point;

    /// `m` attester keys; slot `i` is in vendor `vendor_of(i)`.
    fn roster(m: usize, vendor_of: impl Fn(usize) -> u8) -> (Vec<SigningKey>, Vec<PoolAttester>) {
        let sks: Vec<SigningKey> = (0..m)
            .map(|i| SigningKey::from_bytes(&[0x31 + i as u8; 32]))
            .collect();
        let entries = sks
            .iter()
            .enumerate()
            .map(|(i, sk)| PoolAttester {
                key: sk.verifying_key().to_bytes(),
                vendor: vendor_of(i),
            })
            .collect();
        (sks, entries)
    }

    const POLICY_2_OF_3: PoolQuorumPolicy = PoolQuorumPolicy {
        threshold_k: 2,
        num_attesters: 3,
        max_per_vendor: 1,
    };

    /// The classic pool: three attesters in vendors `1`, `2`, `3`, any two of them open.
    fn attester_keys() -> (Vec<SigningKey>, PoolVaultState<Box<[u8]>>) {
        let (sks, entries) = roster(3, |i| i as u8 + 1);
        let vault =
            PoolVaultState::new_boxed(&[0x11; 32], 254, &POLICY_2_OF_3, &entries, strict_point)
                .unwrap();
        (sks, vault)
    }

    fn verify_strict(pk: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
        VerifyingKey::from_bytes(pk)
            .is_ok_and(|vk| vk.verify_strict(msg, &Signature::from_bytes(sig)).is_ok())
    }

    fn open_ix_data(claim: &PoolOpenClaim) -> Vec<u8> {
        OpenAnonPoolChannelArgs::from_claim_and_channel(claim, [0xD4; 32], [0xE5; 32], [0xF6; 32])
            .encode_bytes()
            .to_vec()
    }

    /// Solana's `Ed25519SigVerify` precompile over a transaction's instruction datas: every
    /// `(signature, pubkey, message)` triple, resolved through its offsets (`u16::MAX` = the
    /// precompile's own data), must verify.
    fn precompile_accepts(ix_datas: &[&[u8]], precompile_index: usize) -> bool {
        let d = ix_datas[precompile_index];
        if d.len() < 2 {
            return false;
        }
        let slice = |ix: u16, off: u16, len: usize| -> Option<&[u8]> {
            let src = if ix == u16::MAX {
                d
            } else {
                *ix_datas.get(usize::from(ix))?
            };
            src.get(usize::from(off)..usize::from(off) + len)
        };
        (0..usize::from(d[0])).all(|i| {
            let at = 2 + 14 * i;
            let f = |k: usize| u16::from_le_bytes([d[at + 2 * k], d[at + 2 * k + 1]]);
            let (Some(sig), Some(pk), Some(msg)) = (
                slice(f(1), f(0), 64),
                slice(f(3), f(2), 32),
                slice(f(6), f(4), usize::from(f(5))),
            ) else {
                return false;
            };
            let Ok(vk) = VerifyingKey::from_bytes(pk.try_into().unwrap()) else {
                return false;
            };
            vk.verify_strict(msg, &Signature::from_bytes(sig.try_into().unwrap()))
                .is_ok()
        })
    }

    /// Precompile data with attester slots `signers` signing `claim`, for an open instruction at
    /// transaction index `1` (the precompile at `0`).
    fn attest(sks: &[SigningKey], claim: &PoolOpenClaim, signers: &[usize]) -> Vec<u8> {
        let msg = claim.verified_open_message();
        let pairs: Vec<_> = signers
            .iter()
            .map(|&i| {
                (
                    sks[i].verifying_key().to_bytes(),
                    sks[i].sign(&msg).to_bytes(),
                )
            })
            .collect();
        encode_verified_open_attestation(&pairs, 1).unwrap()
    }

    fn attestation<'a>(precompile: &'a [u8], open: &'a [u8]) -> OpenAttestation<'a> {
        OpenAttestation {
            ed25519_program_id: &crate::protocol::ED25519_PROGRAM_ID,
            ed25519_ix_data: precompile,
            open_ix_index: 1,
            open_ix_data: open,
        }
    }

    fn check(
        vault: &PoolVaultState<Box<[u8]>>,
        claim: &PoolOpenClaim,
        att: &OpenAttestation<'_>,
    ) -> Result<u32, AnonPoolError> {
        check_verified_open_attestation(vault, claim, att, strict_point)
    }

    fn mask(slots: &[usize]) -> u32 {
        slots.iter().fold(0, |m, &s| m | (1 << s))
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

        // Exact 9,974 B layout (< 10,240 B one-CPI PDA allocation), re-init refusal, and strict encoding checks.
        assert_eq!(ANON_POOL_STATE_LEN, 9_974);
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
        let (_, entries) = roster(3, |i| i as u8 + 1);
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

        // Instruction argument codecs roundtrip (the vault itself is covered by
        // `zero_copy_vault_roster_init_append_and_strict_load`).
        let packed = pack_pool_attesters(&entries);
        let init_args = InitAnonPoolArgs {
            pool_id,
            payment_mint: [0u8; 32],
            denomination: denom,
            qsag_vault,
            depth: ANON_POOL_DEPTH as u8,
            policy: POLICY_2_OF_3,
            attesters: &packed,
        };
        let enc_init = init_args.encode_vec();
        assert_eq!(enc_init.len(), 1 + 108 + 99);
        assert_eq!(enc_init[0], crate::protocol::ix::INIT_ANON_POOL);
        assert_eq!(InitAnonPoolArgs::decode(&enc_init[1..]), Some(init_args));
        assert!(InitAnonPoolArgs::decode(&enc_init[1..enc_init.len() - 1]).is_none());
        let append = AppendPoolAttestersArgs {
            pool_id,
            attesters: &packed[33..],
        };
        let enc_append = append.encode_vec();
        assert_eq!(enc_append[0], crate::protocol::ix::APPEND_POOL_ATTESTERS);
        assert_eq!(
            AppendPoolAttestersArgs::decode(&enc_append[1..]),
            Some(append)
        );
        assert!(AppendPoolAttestersArgs::decode(&enc_append[1..33]).is_none());
        assert!(AppendPoolAttestersArgs::decode(&enc_append[1..enc_append.len() - 2]).is_none());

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
        // The attested message sits in place right after the opcode.
        let m = usize::from(VERIFIED_OPEN_MESSAGE_OFFSET);
        assert_eq!(
            &enc_open[m..m + VERIFIED_OPEN_MESSAGE_BYTES],
            &claim.verified_open_message()[..]
        );
        let mut wrong_domain = enc_open;
        wrong_domain[1] ^= 1;
        assert!(OpenAnonPoolChannelArgs::decode(&wrong_domain[1..]).is_none());
    }

    #[test]
    fn checkpoint_ring_outlasts_a_4095_deposit_eviction_flood() {
        let params = AnonPoolParams {
            pool_id: [0x11; 32],
            payment_mint: [0; 32],
            denomination: 1,
            qsag_vault: [0x22; 32],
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

    #[test]
    fn verified_open_attestation_layout_and_rejections() {
        let (sks, vault) = attester_keys();
        assert_eq!(VERIFIED_OPEN_MESSAGE_BYTES, 226);
        assert_eq!(verified_open_attestation_len(2), 222);
        assert_eq!(verified_open_attestation_len(POOL_ATTEST_K_MAX), 552);

        let claim = test_claim();
        let open = open_ix_data(&claim);
        for pair in [[0, 1], [0, 2], [1, 2], [2, 0]] {
            let pre = attest(&sks, &claim, &pair);
            assert!(precompile_accepts(&[&pre, &open], 0));
            assert_eq!(
                check(&vault, &claim, &attestation(&pre, &open)),
                Ok(mask(&pair))
            );
        }

        let good = attest(&sks, &claim, &[0, 1]);
        // One attester twice is not a quorum.
        let twice = attest(&sks, &claim, &[2, 2]);
        assert!(precompile_accepts(&[&twice, &open], 0));
        assert_eq!(
            check(&vault, &claim, &attestation(&twice, &open)),
            Err(AnonPoolError::AttestationSigner)
        );
        // A valid signature by a key outside the pinned set.
        let outsider = SigningKey::from_bytes(&[0x77; 32]);
        let msg = claim.verified_open_message();
        let foreign = encode_verified_open_attestation(
            &[
                (sks[0].verifying_key().to_bytes(), sks[0].sign(&msg).to_bytes()),
                (outsider.verifying_key().to_bytes(), outsider.sign(&msg).to_bytes()),
            ],
            1,
        )
        .unwrap();
        assert!(precompile_accepts(&[&foreign, &open], 0));
        assert_eq!(
            check(&vault, &claim, &attestation(&foreign, &open)),
            Err(AnonPoolError::AttestationSigner)
        );
        // Not the precompile.
        let other_program = [0x42u8; 32];
        let not_pre = OpenAttestation {
            ed25519_program_id: &other_program,
            ..attestation(&good, &open)
        };
        assert_eq!(
            check(&vault, &claim, &not_pre),
            Err(AnonPoolError::AttestationNotPrecompile)
        );
        // A relayer that changes the claim cannot reuse the signatures: the open instruction would
        // carry a message they do not sign (the precompile fails the transaction), and keeping the
        // signed bytes while claiming something else fails the message check.
        let forged = PoolOpenClaim {
            chan_nym: [0x52; 32],
            ..claim
        };
        let forged_open = open_ix_data(&forged);
        assert!(!precompile_accepts(&[&good, &forged_open], 0));
        assert_eq!(
            check(&vault, &forged, &attestation(&good, &open)),
            Err(AnonPoolError::AttestationMessageMismatch)
        );
        // Offsets reading the message from another instruction (where the attacker placed bytes
        // the attesters signed for a different claim) are refused.
        let mut elsewhere = good.clone();
        for i in 0..2 {
            let at = 2 + 14 * i + 12;
            elsewhere[at..at + 2].copy_from_slice(&2u16.to_le_bytes());
        }
        assert!(precompile_accepts(&[&elsewhere, &forged_open, &open], 0));
        assert_eq!(
            check(&vault, &forged, &attestation(&elsewhere, &forged_open)),
            Err(AnonPoolError::AttestationMessageMismatch)
        );
        // Signature read from another instruction, fewer or more than `k` signatures, a wrong
        // length, or a non-canonical scalar (`S + L`).
        let mut sig_elsewhere = good.clone();
        sig_elsewhere[2 + 2..2 + 4].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            check(&vault, &claim, &attestation(&sig_elsewhere, &open)),
            Err(AnonPoolError::MalformedAttestation)
        );
        let mut one = good.clone();
        one[0] = 1;
        assert_eq!(
            check(&vault, &claim, &attestation(&one, &open)),
            Err(AnonPoolError::MalformedAttestation)
        );
        let three = attest(&sks, &claim, &[0, 1, 2]);
        assert!(precompile_accepts(&[&three, &open], 0));
        assert_eq!(
            check(&vault, &claim, &attestation(&three, &open)),
            Err(AnonPoolError::MalformedAttestation)
        );
        assert_eq!(
            check(&vault, &claim, &attestation(&good[..221], &open)),
            Err(AnonPoolError::MalformedAttestation)
        );
        let mut high_s = good.clone();
        let s_at = 2 + 28 + 32 + 32;
        let mut carry = 0u16;
        let l_order: [u8; 32] = [
            0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9,
            0xde, 0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
        ];
        for k in 0..32 {
            let v = u16::from(high_s[s_at + k]) + u16::from(l_order[k]) + carry;
            high_s[s_at + k] = v as u8;
            carry = v >> 8;
        }
        if carry == 0 {
            assert_eq!(
                check(&vault, &claim, &attestation(&high_s, &open)),
                Err(AnonPoolError::MalformedAttestation)
            );
        }
        assert_eq!(
            encode_verified_open_attestation(&[], 1),
            Err(AnonPoolError::MalformedAttestation)
        );
        assert_eq!(
            encode_verified_open_attestation(&[([1; 32], [2; 64]); POOL_ATTEST_K_MAX + 1], 1),
            Err(AnonPoolError::MalformedAttestation)
        );
    }

    #[test]
    fn quorum_policy_and_roster_rules_refuse_n_of_n_and_single_vendor_pools() {
        let pol = |k: u8, m: u8, c: u8| PoolQuorumPolicy {
            threshold_k: k,
            num_attesters: m,
            max_per_vendor: c,
        };
        for ok in [
            pol(1, 2, 1),
            pol(2, 3, 1),
            pol(3, 7, 2),
            pol(5, 16, 2),
            pol(5, 32, 4),
        ] {
            assert_eq!(ok.validate(), Ok(()), "{ok:?}");
        }
        for bad in [
            pol(0, 3, 1),
            pol(6, 16, 2),
            pol(3, 2, 1),
            pol(2, 33, 1),
            pol(2, 3, 0),
            pol(2, 3, 2),
            pol(1, 3, 2),
            pol(5, 16, 5),
        ] {
            assert_eq!(
                bad.validate(),
                Err(AnonPoolError::InvalidQuorumPolicy),
                "{bad:?}"
            );
        }

        let with = |policy: PoolQuorumPolicy, vendor_of: &dyn Fn(usize) -> u8| {
            let (_, entries) = roster(usize::from(policy.num_attesters), vendor_of);
            validate_pool_roster(&policy, &entries, strict_point)
        };
        // The classic 2-of-3 across three vendors survives any one vendor going dark.
        assert_eq!(with(POLICY_2_OF_3, &|i| i as u8 + 1), Ok(()));
        // `k = M` is all-of-N: mathematically uncompletable under vendor-outage liveness,
        // so it is rejected immediately at policy validation (before creating a bricked PDA).
        assert_eq!(
            pol(3, 3, 2).validate(),
            Err(AnonPoolError::InvalidQuorumPolicy)
        );
        assert_eq!(
            with(pol(3, 3, 2), &|i| i as u8 + 1),
            Err(AnonPoolError::InvalidQuorumPolicy)
        );
        assert_eq!(
            pol(1, 1, 1).validate(),
            Err(AnonPoolError::InvalidQuorumPolicy)
        );
        assert_eq!(
            with(pol(1, 1, 1), &|_| 7),
            Err(AnonPoolError::InvalidQuorumPolicy)
        );
        // Keys all in one vendor (with valid M > k) fail vendor-liveness at roster check.
        assert_eq!(
            with(pol(1, 2, 1), &|_| 7),
            Err(AnonPoolError::InvalidAttesters)
        );
        assert_eq!(with(pol(1, 2, 1), &|i| i as u8 + 1), Ok(()));
        assert_eq!(
            with(pol(5, 16, 2), &|_| 1),
            Err(AnonPoolError::InvalidAttesters)
        );
        // Two vendors with `max_per_vendor = 2` give at most 2 usable signers after one goes dark.
        assert_eq!(
            with(pol(3, 8, 2), &|i| (i % 2) as u8 + 1),
            Err(AnonPoolError::InvalidAttesters)
        );
        // Four vendors of four: `4 * 2 - 2 = 6 >= 5`.
        assert_eq!(with(pol(5, 16, 2), &|i| (i % 4) as u8 + 1), Ok(()));
        // Zero vendor, zero, repeated or small-order key, wrong count.
        let (_, entries) = roster(3, |i| i as u8 + 1);
        let mut small_order = [0u8; 32];
        small_order[0] = 1;
        for (slot, bad) in [
            (
                0,
                PoolAttester {
                    vendor: 0,
                    ..entries[0]
                },
            ),
            (
                1,
                PoolAttester {
                    key: entries[0].key,
                    ..entries[1]
                },
            ),
            (
                2,
                PoolAttester {
                    key: [0; 32],
                    ..entries[2]
                },
            ),
            (
                2,
                PoolAttester {
                    key: small_order,
                    ..entries[2]
                },
            ),
        ] {
            let mut e = entries.clone();
            e[slot] = bad;
            assert_eq!(
                validate_pool_roster(&POLICY_2_OF_3, &e, strict_point),
                Err(AnonPoolError::InvalidAttesters)
            );
        }
        assert_eq!(
            validate_pool_roster(&POLICY_2_OF_3, &entries[..2], strict_point),
            Err(AnonPoolError::InvalidAttesters)
        );
    }

    #[test]
    fn zero_copy_vault_roster_init_append_and_strict_load() {
        assert_eq!(POOL_VAULT_STATE_LEN, 1_128);
        let pool_id = [0x42u8; 32];
        let policy = PoolQuorumPolicy {
            threshold_k: 5,
            num_attesters: 32,
            max_per_vendor: 2,
        };
        let (sks, entries) = roster(32, |i| (i % 4) as u8 + 1);
        let packed = pack_pool_attesters(&entries);
        let mut buf = vec![0u8; POOL_VAULT_STATE_LEN];
        let mut vault = PoolVaultState::init(&mut buf[..], &pool_id, 249, &policy).unwrap();
        assert_eq!(vault.roster_len(), 0);
        assert!(!vault.is_roster_complete());
        // Ragged, overflowing, or internally repeated chunks are refused without writing.
        assert_eq!(
            vault.append_attesters(&packed[..40], strict_point),
            Err(AnonPoolError::InvalidAttesters)
        );
        let mut dup = packed[..66].to_vec();
        dup.copy_within(0..32, 33);
        assert_eq!(
            vault.append_attesters(&dup, strict_point),
            Err(AnonPoolError::InvalidAttesters)
        );
        assert_eq!(vault.roster_len(), 0);
        // Init carries 24, an append the other 8.
        let split = INIT_ANON_POOL_MAX_ATTESTERS * POOL_ATTESTER_ENTRY_BYTES;
        assert_eq!(
            vault.append_attesters(&packed[..split], strict_point),
            Ok(false)
        );
        assert_eq!(vault.roster_len(), 24);
        // Opens are refused while the roster is incomplete.
        let claim = test_claim();
        let open = open_ix_data(&claim);
        let pre = attest(&sks, &claim, &[0, 1, 2, 3, 4]);
        assert_eq!(
            check_verified_open_attestation(
                &vault,
                &claim,
                &attestation(&pre, &open),
                strict_point
            ),
            Err(AnonPoolError::RosterIncomplete)
        );
        assert!(OpenQuorumBuilder::new(&vault, &claim).is_err());
        // A key already pinned by the first chunk is refused in the second.
        let mut again = packed[split..].to_vec();
        again[..32].copy_from_slice(&entries[3].key);
        assert_eq!(
            vault.append_attesters(&again, strict_point),
            Err(AnonPoolError::InvalidAttesters)
        );
        assert_eq!(
            vault.append_attesters(&packed[split..], strict_point),
            Ok(true)
        );
        assert!(vault.is_roster_complete());
        assert_eq!(
            vault.append_attesters(&packed[..33], strict_point),
            Err(AnonPoolError::InvalidAttesters)
        );
        vault.set_liability_lamports(3 * 50_000_000);
        vault.set_total_deposits(5);
        vault.set_total_opens(2);
        assert_eq!(
            check_verified_open_attestation(
                &vault,
                &claim,
                &attestation(&pre, &open),
                strict_point
            ),
            Ok(mask(&[0, 1, 2, 3, 4]))
        );

        let ro = PoolVaultState::load_strict(&buf[..], strict_point).unwrap();
        assert_eq!(ro.pool_id(), &pool_id);
        assert_eq!(ro.policy(), policy);
        assert_eq!(
            (
                ro.liability_lamports(),
                ro.total_deposits(),
                ro.total_opens(),
                ro.bump()
            ),
            (150_000_000, 5, 2, 249)
        );
        assert_eq!(ro.attesters().collect::<Vec<_>>(), entries);
        assert_eq!(ro.slot_of(&entries[17].key), Some(17));
        assert_eq!(ro.slot_of(&[0x99; 32]), None);
        let boxed =
            PoolVaultState::new_boxed(&pool_id, 249, &policy, &entries, strict_point).unwrap();
        assert_eq!(&boxed.as_bytes()[72..], &buf[72..]);
        assert!(PoolVaultState::init(&mut buf[..], &pool_id, 249, &policy).is_err());

        // Tampering: a wrong discriminator, policy, padding, or roster length fails `load`; a
        // repeated key or a non-zero unwritten slot fails `load_strict`.
        let tamper = |at: usize, v: u8| {
            let mut b = buf.clone();
            b[at] = v;
            b
        };
        assert!(PoolVaultState::load(&tamper(7, b'2')[..]).is_none());
        assert!(PoolVaultState::load(&tamper(vault_off::THRESHOLD_K, 6)[..]).is_none());
        assert!(PoolVaultState::load(&tamper(vault_off::MAX_PER_VENDOR, 5)[..]).is_none());
        assert!(PoolVaultState::load(&tamper(vault_off::PAD + 1, 1)[..]).is_none());
        assert!(PoolVaultState::load(&tamper(vault_off::ROSTER_LEN, 33)[..]).is_none());
        let mut short = tamper(vault_off::ROSTER_LEN, 31);
        assert!(PoolVaultState::load(&short[..]).is_some());
        assert!(PoolVaultState::load_strict(&short[..], strict_point).is_none());
        short[vault_off::ROSTER + 31 * 33..].fill(0);
        assert!(PoolVaultState::load_strict(&short[..], strict_point).is_some());
        let mut rep = buf.clone();
        rep.copy_within(
            vault_off::ROSTER..vault_off::ROSTER + 32,
            vault_off::ROSTER + 33,
        );
        assert!(PoolVaultState::load(&rep[..]).is_some());
        assert!(PoolVaultState::load_strict(&rep[..], strict_point).is_none());
    }

    /// `k = 5` of `M = 16` (four vendors of four, at most two signers per vendor): eleven of the
    /// sixteen pinned attesters are dead, lying, replaying or vendor-surplus, a rogue outsider
    /// answers too, and the responses arrive liars-first. The quorum completes from the five
    /// honest diverse answers; nothing it accepts can fail the precompile or the on-chain check.
    #[test]
    fn k5_of_m16_quorum_completes_past_eleven_dead_or_lying_peers() {
        let policy = PoolQuorumPolicy {
            threshold_k: 5,
            num_attesters: 16,
            max_per_vendor: 2,
        };
        let (sks, entries) = roster(16, |i| (i % 4) as u8 + 1);
        let vault =
            PoolVaultState::new_boxed(&[0x11; 32], 254, &policy, &entries, strict_point).unwrap();
        let claim = test_claim();
        let msg = claim.verified_open_message();
        let other = PoolOpenClaim { amount: 8, ..claim }.verified_open_message();
        let pk = |i: usize| sks[i].verifying_key().to_bytes();
        let sign = |i: usize, m: &[u8]| sks[i].sign(m).to_bytes();
        let rogue = SigningKey::from_bytes(&[0xEE; 32]);

        // Slots 0..=3 dead (never answer). Vendor of slot i is i % 4 + 1.
        let mut garbage = sign(4, &msg);
        garbage[40] ^= 1;
        let offers: Vec<([u8; 32], [u8; 64], Result<usize, QuorumReject>)> = vec![
            // Lying: a corrupted signature, a signature over another claim, a high-S scalar.
            (pk(4), garbage, Err(QuorumReject::BadSignature)),
            (pk(5), sign(5, &other), Err(QuorumReject::BadSignature)),
            (pk(6), [0xFF; 64], Err(QuorumReject::BadSignature)),
            // A rogue outsider with a valid signature.
            (
                rogue.verifying_key().to_bytes(),
                rogue.sign(&msg).to_bytes(),
                Err(QuorumReject::NotPinned),
            ),
            // Honest: slots 8 (vendor 1), 12 (vendor 1).
            (pk(8), sign(8, &msg), Ok(8)),
            (pk(12), sign(12, &msg), Ok(12)),
            // Honest but vendor 1 is at its cap of two: surplus, not blame.
            (pk(4), sign(4, &msg), Err(QuorumReject::VendorCapFull)),
            // Replay of slot 8's response by another peer.
            (pk(8), sign(8, &msg), Err(QuorumReject::Duplicate)),
            // Slot 7 lies with slot 9's signature.
            (pk(7), sign(9, &msg), Err(QuorumReject::BadSignature)),
            // Honest: slots 9 (vendor 2), 10 (vendor 3), 15 (vendor 4) complete the quorum.
            (pk(9), sign(9, &msg), Ok(9)),
            (pk(10), sign(10, &msg), Ok(10)),
            (pk(15), sign(15, &msg), Ok(15)),
            // Late answers after completion change nothing.
            (pk(11), sign(11, &msg), Err(QuorumReject::Complete)),
        ];
        let mut q = OpenQuorumBuilder::new(&vault, &claim).unwrap();
        let mut blamed = 0;
        for (i, (pk, sig, want)) in offers.iter().enumerate() {
            let got = q.offer(pk, sig, verify_strict, strict_point);
            assert_eq!(&got, want, "offer {i}");
            blamed += usize::from(got.is_err_and(|r| r.blames_peer()));
        }
        assert_eq!(blamed, 6);
        assert!(q.is_complete());
        assert_eq!(q.slots(), mask(&[8, 9, 10, 12, 15]));
        let pre = encode_verified_open_attestation(q.signers(), 1).unwrap();
        assert_eq!(pre.len(), 552);
        let open = open_ix_data(&claim);
        assert!(precompile_accepts(&[&pre, &open], 0));
        assert_eq!(
            check(&vault, &claim, &attestation(&pre, &open)),
            Ok(mask(&[8, 9, 10, 12, 15]))
        );

        // On-chain: three signers of one vendor exceed `max_per_vendor = 2` even though every
        // signature verifies, and four of the five honest is not a quorum.
        let same_vendor = attest(&sks, &claim, &[0, 4, 8, 1, 2]);
        assert!(precompile_accepts(&[&same_vendor, &open], 0));
        assert_eq!(
            check(&vault, &claim, &attestation(&same_vendor, &open)),
            Err(AnonPoolError::AttestationVendorCap)
        );
        let four = attest(&sks, &claim, &[8, 9, 10, 15]);
        assert_eq!(
            check(&vault, &claim, &attestation(&four, &open)),
            Err(AnonPoolError::MalformedAttestation)
        );
    }

    #[test]
    fn rotate_attester_preserves_vendor_liveness_and_precomputed_spend_nonce_matches_blake3() {
        let pool_id = [0x9Bu8; 32];
        // Precomputed POOL_SPEND_NONCE_CV must match official blake3::keyed_hash bit-for-bit.
        let expected_key = *blake3::hash(POOL_SPEND_NONCE_DOMAIN).as_bytes();
        let mut msg = [0u8; 64];
        msg[..32].copy_from_slice(&pool_id);
        let expected = *blake3::keyed_hash(&expected_key, &msg).as_bytes();
        assert_eq!(spend_ticket_nonce(&pool_id), expected);

        let (keys, entries) = roster(3, &|i| i as u8 + 1);
        let mut vault = PoolVaultState::new_boxed(&pool_id, 250, &POLICY_2_OF_3, &entries, strict_point).unwrap();

        // Rotating vendor 2 -> fresh key on vendor 2 succeeds.
        let fresh_sk = SigningKey::from_bytes(&[0xEE; 32]);
        let fresh_pk = fresh_sk.verifying_key().to_bytes();
        vault
            .rotate_attester(
                &entries[1].key,
                PoolAttester {
                    key: fresh_pk,
                    vendor: 2,
                },
                strict_point,
            )
            .unwrap();
        assert!(vault.slot_of(&entries[1].key).is_none());
        assert_eq!(vault.slot_of(&fresh_pk), Some(1));

        // Rotating vendor 3 -> vendor 1 would leave 2 keys on vendor 1 + 1 on vendor 2, failing
        // vendor-outage liveness (removing vendor 1 leaves only 1 < k=2), so it MUST be rejected!
        let fresh2_sk = SigningKey::from_bytes(&[0xEF; 32]);
        let fresh2_pk = fresh2_sk.verifying_key().to_bytes();
        assert_eq!(
            vault.rotate_attester(
                &entries[2].key,
                PoolAttester {
                    key: fresh2_pk,
                    vendor: 1,
                },
                strict_point,
            ),
            Err(AnonPoolError::InvalidAttesters)
        );
        // Unknown old key or duplicate new key rejected.
        assert_eq!(
            vault.rotate_attester(
                &entries[1].key,
                PoolAttester {
                    key: fresh2_pk,
                    vendor: 3,
                },
                strict_point,
            ),
            Err(AnonPoolError::InvalidAttesters)
        );
        assert_eq!(
            vault.rotate_attester(
                &entries[0].key,
                PoolAttester {
                    key: fresh_pk,
                    vendor: 1,
                },
                strict_point,
            ),
            Err(AnonPoolError::InvalidAttesters)
        );

        // Wire codec roundtrip.
        let args = RotatePoolAttesterArgs {
            pool_id,
            old_attester: entries[2].key,
            new_attester: PoolAttester {
                key: fresh2_pk,
                vendor: 3,
            },
        };
        let enc = args.encode();
        assert_eq!(enc[0], crate::protocol::ix::ROTATE_POOL_ATTESTER);
        assert_eq!(RotatePoolAttesterArgs::decode(&enc[1..]), Some(args));
        let _ = keys;
    }
}
