//! Solana PQ treasury wire format on native `sol_keccak256`. All integer fields use little endian.
use qsag_core::{
    belt_latch::BELT_LATCH_MAX_STATE_BYTES,
    jorts_keccak::{
        CAT1_N, CAT1_PK_BYTES, CAT1_SIG_BYTES, EV80_N, EV80_PK_BYTES, EV80_SIG_BYTES,
        HostKeccak256, JORTS_KECCAK_MAX_LEAVES, JORTS_KECCAK_TREE_HEIGHT, Keccak256Oracle,
        PROFILE_ID_CAT1_1TX, PROFILE_ID_EV80_1TX, PROFILE_ID_STD128_JORTS,
        STD128_DUAL_PAYLOAD_BYTES, STD128_GUARD_SIG_BYTES, STD128_JORTS_SIG_BYTES, STD128_N,
        STD128_PK_BYTES,
    },
};

pub const VAULT_SEED: &[u8] = b"pq-treasury";
pub const STAGE_SEED: &[u8] = b"pq-stage";

// Opcodes
pub const INIT_PQ_TREASURY: u8 = 0;
pub const SPEND_ATOMIC_1TX: u8 = 1;
pub const OPEN_PQ_STAGE: u8 = 2;
pub const STAGE_PQ_PAYLOAD_CHUNK: u8 = 3;
pub const VERIFY_AND_SETTLE_STD128: u8 = 4;
pub const CLOSE_PQ_STAGE: u8 = 5;
/// `SPEND_ATOMIC_1TX` whose data starts with a `(pool_id, id_leaf)` pair the signature covers
/// ([`pool_spend_digest_1tx_with`]): `pool_id[32] || id_leaf[32] || amount_le8 || sig`. A program
/// that takes this spend as the funding of a deposit reads the pair from the instruction, and
/// nobody can replay the signature next to another pair. The treasury also requires the matching
/// deposit as the next top-level instruction, so the spend cannot strand funds without a note.
pub const SPEND_ATOMIC_1TX_POOL: u8 = 6;
/// Bytes of the `(pool_id, id_leaf)` pair leading a [`SPEND_ATOMIC_1TX_POOL`] instruction.
pub const POOL_BINDING_BYTES: usize = 64;

pub const MAX_CHUNK: usize = 960;

// Re-exported profile IDs & capacities
pub const VAULT_PROFILE_EV80_1TX: u8 = PROFILE_ID_EV80_1TX;
pub const VAULT_PROFILE_STD128: u8 = PROFILE_ID_STD128_JORTS;
pub const VAULT_PROFILE_CAT1_1TX: u8 = PROFILE_ID_CAT1_1TX;
pub const TREE_HEIGHT: usize = JORTS_KECCAK_TREE_HEIGHT;
pub const MAX_LEAVES: usize = JORTS_KECCAK_MAX_LEAVES;

// Vault PDA: magic[8] | profile[1] | domain[32] | pk_seed[32] | pk_root[32] | latch_len[2] | latch[253] = 360 B.
pub const VAULT_MAGIC: &[u8; 8] = b"PQVAULT2";
pub const VAULT_PROFILE: usize = 8;
pub const DOMAIN: usize = VAULT_PROFILE + 1;
pub const COMMITTEE_SEED: usize = DOMAIN + 32;
pub const COMMITTEE_ROOT: usize = COMMITTEE_SEED + 32;
pub const LATCH_LEN: usize = COMMITTEE_ROOT + 32;
pub const LATCH: usize = LATCH_LEN + 2;
pub const VAULT_BYTES: usize = LATCH + BELT_LATCH_MAX_STATE_BYTES;

// Stage PDA (Standard128 only): magic[8] | vault[32] | writer[32] | recipient[32] | phase[1] | written[2] | payload[4564] = 4,671 B.
pub const STAGE_MAGIC: &[u8; 8] = b"PQSTAGE2";
pub const STAGE_VAULT: usize = 8;
pub const STAGE_WRITER: usize = STAGE_VAULT + 32;
pub const STAGE_RECIPIENT: usize = STAGE_WRITER + 32;
pub const STAGE_PHASE: usize = STAGE_RECIPIENT + 32;
pub const STAGE_WRITTEN: usize = STAGE_PHASE + 1;
pub const STAGE_PAYLOAD: usize = STAGE_WRITTEN + 2;

// Standard128 dual-auth payload offsets inside STAGE_PAYLOAD:
// amount[8] | guard_pk_seed[32] | guard_pk_root[32] | jorts_sig[2408] | guard_sig[2084] = 4,564 B.
pub const STD128_AMOUNT: usize = 0;
pub const STD128_GUARD_SEED: usize = 8;
pub const STD128_GUARD_ROOT: usize = STD128_GUARD_SEED + STD128_N;
pub const STD128_JORTS_OFF: usize = STD128_GUARD_ROOT + STD128_N;
pub const STD128_GUARD_OFF: usize = STD128_JORTS_OFF + STD128_JORTS_SIG_BYTES;
pub const PAYLOAD_BYTES: usize = STD128_DUAL_PAYLOAD_BYTES;
pub const STAGE_BYTES: usize = STAGE_PAYLOAD + PAYLOAD_BYTES;

// Two-state stage flag: WRITING -> FROZEN (zero verification cursor!)
pub const WRITING: u8 = 0;
pub const FROZEN: u8 = 1;

// Program custom error codes
pub const ERR_FROZEN: u32 = 1;
pub const ERR_NOT_FROZEN: u32 = 2;
pub const ERR_LEAF: u32 = 3;
pub const ERR_JORTS: u32 = 4;
pub const ERR_GUARD: u32 = 5;
/// `SPEND_ATOMIC_1TX_POOL` is not immediately followed by its exact matching pool deposit.
pub const ERR_POOL_DEPOSIT: u32 = 6;

/// Public-key byte size (`2 * n`) for a vault profile ID.
#[inline]
pub const fn vault_pk_bytes(profile: u8) -> Option<usize> {
    match profile {
        VAULT_PROFILE_EV80_1TX => Some(EV80_PK_BYTES),
        VAULT_PROFILE_STD128 => Some(STD128_PK_BYTES),
        VAULT_PROFILE_CAT1_1TX => Some(CAT1_PK_BYTES),
        _ => None,
    }
}

/// Atomic 1-TX signature byte size (`Ev80-1TX` = 868 B, `Cat1-1TX` = 696 B).
#[inline]
pub const fn atomic_sig_bytes(profile: u8) -> Option<usize> {
    match profile {
        VAULT_PROFILE_EV80_1TX => Some(EV80_SIG_BYTES),
        VAULT_PROFILE_CAT1_1TX => Some(CAT1_SIG_BYTES),
        _ => None,
    }
}

const DOMAIN_TAG: &[u8; 18] = b"QSAG.SOL.DOMAIN.v2";
const SPEND1_TAG: &[u8; 18] = b"QSAG.SOL.SPEND1.v2";
const SPEND2_TAG: &[u8; 18] = b"QSAG.SOL.SPEND2.v2";
const POOL_SPEND1_TAG: &[u8; 23] = b"QSAG.SOL.POOL.SPEND1.v2";

/// Domain binding `(genesis, program_id, vault)` via `Keccak-256` (`0x01` pad).
pub fn migration_domain_with<H: Keccak256Oracle>(
    oracle: &H,
    genesis: &[u8; 32],
    program: &[u8; 32],
    vault: &[u8; 32],
) -> [u8; 32] {
    let mut frame = [0u8; 18 + 32 + 32 + 32];
    frame[..18].copy_from_slice(DOMAIN_TAG);
    frame[18..50].copy_from_slice(genesis);
    frame[50..82].copy_from_slice(program);
    frame[82..114].copy_from_slice(vault);
    oracle.keccak256(&frame)
}

/// Host helper for [`migration_domain_with`].
pub fn migration_domain(genesis: &[u8; 32], program: &[u8; 32], vault: &[u8; 32]) -> [u8; 32] {
    migration_domain_with(&HostKeccak256, genesis, program, vault)
}

/// Spend digest for 1-TX atomic profiles (`Ev80-1TX` default and `Cat1-1TX`).
#[allow(clippy::too_many_arguments)]
pub fn spend_digest_1tx_with<H: Keccak256Oracle>(
    oracle: &H,
    domain: &[u8; 32],
    vault: &[u8; 32],
    profile: u8,
    pk_seed: &[u8],
    pk_root: &[u8],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> [u8; 32] {
    let n = pk_seed.len();
    debug_assert_eq!(n, pk_root.len());
    debug_assert!(n == EV80_N || n == CAT1_N);
    let mut frame = [0u8; 18 + 1 + 32 + 32 + 2 * EV80_N + 32 + 8 + 4];
    let mut p = 0;
    frame[p..p + 18].copy_from_slice(SPEND1_TAG);
    p += 18;
    frame[p] = profile;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(vault);
    p += 32;
    frame[p..p + n].copy_from_slice(pk_seed);
    p += n;
    frame[p..p + n].copy_from_slice(pk_root);
    p += n;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    p += 4;
    oracle.keccak256(&frame[..p])
}

/// Spend digest of [`SPEND_ATOMIC_1TX_POOL`]: [`spend_digest_1tx_with`] under its own tag with
/// `binding = pool_id || id_leaf` between the committee key and the recipient.
#[allow(clippy::too_many_arguments)]
pub fn pool_spend_digest_1tx_with<H: Keccak256Oracle>(
    oracle: &H,
    domain: &[u8; 32],
    vault: &[u8; 32],
    profile: u8,
    pk_seed: &[u8],
    pk_root: &[u8],
    binding: &[u8; POOL_BINDING_BYTES],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> [u8; 32] {
    let n = pk_seed.len();
    debug_assert_eq!(n, pk_root.len());
    debug_assert!(n == EV80_N || n == CAT1_N);
    let mut frame = [0u8; 23 + 1 + 32 + 32 + 2 * EV80_N + POOL_BINDING_BYTES + 32 + 8 + 4];
    let mut p = 0;
    frame[p..p + 23].copy_from_slice(POOL_SPEND1_TAG);
    p += 23;
    frame[p] = profile;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(vault);
    p += 32;
    frame[p..p + n].copy_from_slice(pk_seed);
    p += n;
    frame[p..p + n].copy_from_slice(pk_root);
    p += n;
    frame[p..p + POOL_BINDING_BYTES].copy_from_slice(binding);
    p += POOL_BINDING_BYTES;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    p += 4;
    oracle.keccak256(&frame[..p])
}

/// Host helper for [`spend_digest_1tx_with`].
#[allow(clippy::too_many_arguments)]
pub fn spend_digest_1tx(
    domain: &[u8; 32],
    vault: &[u8; 32],
    profile: u8,
    pk_seed: &[u8],
    pk_root: &[u8],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> [u8; 32] {
    spend_digest_1tx_with(
        &HostKeccak256,
        domain,
        vault,
        profile,
        pk_seed,
        pk_root,
        recipient,
        amount,
        leaf,
    )
}

/// Dual-auth spend digest for `Standard128` (`JortsKeccak256-Std128` + `WOTS+C-Guard-Std128`).
#[allow(clippy::too_many_arguments)]
pub fn spend_digest_std128_with<H: Keccak256Oracle>(
    oracle: &H,
    domain: &[u8; 32],
    vault: &[u8; 32],
    pk_seed: &[u8; STD128_N],
    pk_root: &[u8; STD128_N],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
    guard_pk_seed: &[u8; STD128_N],
    guard_pk_root: &[u8; STD128_N],
) -> [u8; 32] {
    let mut frame = [0u8; 18 + 1 + 32 + 32 + 64 + 32 + 8 + 4 + 64];
    let mut p = 0;
    frame[p..p + 18].copy_from_slice(SPEND2_TAG);
    p += 18;
    frame[p] = VAULT_PROFILE_STD128;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(vault);
    p += 32;
    frame[p..p + 32].copy_from_slice(pk_seed);
    p += 32;
    frame[p..p + 32].copy_from_slice(pk_root);
    p += 32;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    p += 4;
    frame[p..p + 32].copy_from_slice(guard_pk_seed);
    p += 32;
    frame[p..p + 32].copy_from_slice(guard_pk_root);
    oracle.keccak256(&frame)
}

/// Host helper for [`spend_digest_std128_with`].
#[allow(clippy::too_many_arguments)]
pub fn spend_digest_std128(
    domain: &[u8; 32],
    vault: &[u8; 32],
    pk_seed: &[u8; STD128_N],
    pk_root: &[u8; STD128_N],
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
    guard_pk_seed: &[u8; STD128_N],
    guard_pk_root: &[u8; STD128_N],
) -> [u8; 32] {
    spend_digest_std128_with(
        &HostKeccak256,
        domain,
        vault,
        pk_seed,
        pk_root,
        recipient,
        amount,
        leaf,
        guard_pk_seed,
        guard_pk_root,
    )
}

const _: () = {
    assert!(STD128_GUARD_OFF + STD128_GUARD_SIG_BYTES == PAYLOAD_BYTES);
    assert!(PAYLOAD_BYTES == 4564);
    assert!(VAULT_BYTES == 360);
    assert!(STAGE_BYTES == 4671);
};
