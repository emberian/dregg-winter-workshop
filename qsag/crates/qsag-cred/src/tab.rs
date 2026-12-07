#![deny(warnings)]
#![forbid(unsafe_code)]

//! Post-quantum rolling [`Tab`] and [`Allowance`] payment channels for agent swarms.
//!
//! Replaces single-leaf one-time delegation with fan-out-safe post-quantum authentication,
//! linear budget conservation, single-permutation `TurboSHAKE256` PayWord micro-streaming,
//! collusion-proof early slack reclaim ([`EarlyCloseReceipt`]), and bounded-TTL expiry
//! reclaim for crashed or silent workers.
//!
//! # Cryptographic Primitives (Zero Ed25519, Zero Poseidon2)
//! 1. **64-Slot PRF-Seeded `[HKKTW26]` Constant-Sum `WOTS+C` Fan-Out Mini-Tree
//!    ([`TabAuthorityKey`]):** A 32-byte master seed deterministically derives 64 disjoint
//!    one-time `WOTS+C` (`v = 128`, `w = 4`, target sum `192`, verified by
//!    `qsag_verified::verified_wotsc256_*`) leaves under one 32-byte `authority_pk`,
//!    backed by a `used_slots: u64` bitmap so one-time key reuse is structurally prevented.
//!    Arbitrary tree chaining is supported via [`SignedSubTabGrant`].
//! 2. **Stateless NIST FIPS 204 `ML-DSA-44` ([`MlDsaAuthorityKey`]):** Reuses
//!    [`crate::fips204_ntt`] for unbounded stateless fan-out and payee/worker signing.
//! 3. **`TurboSHAKE256` (`Keccak-p[1600, 12]`) PayWord Micro-Stream:** Each sequential
//!    micropayment tick `k = 1..=max_ticks` reveals `preimage_k = H^{max_ticks - k}(pay_seed)`
//!    and verifies in one single-block 12-round permutation (`H(preimage_k) == last_hash`),
//!    domain-bound to `(tab_id, allowance_id)`.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use qsag_accel::keccak::{Shake256, cshake256_framed_32, keccak_p1600_12};
use qsag_asm::{KeccakState4x, keccak_f1600_x4, volatile_fill};
use qsag_core::wipe::{SecretBytes, ct_eq_bytes, ct_eq_bytes32, wipe_bytes, wipe_u64s};

use crate::fips204_ntt::{
    MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify,
};

// ============================================================================
// Constants & Domain Separators
// ============================================================================

/// Canonical 8-byte wire magic for serialized [`Tab`] snapshots (`"DTAB0001"`).
pub const TAB_WIRE_MAGIC: [u8; 8] = *b"DTAB0001";

/// Canonical 8-byte wire magic for serialized [`SignedAllowance`] grants (`"DALW0001"`).
pub const ALLOWANCE_WIRE_MAGIC: [u8; 8] = *b"DALW0001";

/// Canonical 8-byte wire magic for serialized [`AllowanceTick`] messages (`"DTIK0001"`).
pub const TICK_WIRE_MAGIC: [u8; 8] = *b"DTIK0001";

/// Canonical 8-byte wire magic for serialized [`PayeeVoucher`] claims (`"DVCH0001"`).
pub const VOUCHER_WIRE_MAGIC: [u8; 8] = *b"DVCH0001";

/// Canonical 8-byte wire magic for serialized [`EarlyCloseReceipt`]s (`"DECR0001"`).
pub const EARLY_CLOSE_WIRE_MAGIC: [u8; 8] = *b"DECR0001";

/// Canonical 8-byte wire magic for serialized [`SignedSubTabGrant`]s (`"DSUB0001"`).
pub const SUBTAB_WIRE_MAGIC: [u8; 8] = *b"DSUB0001";

/// Height of the 64-slot `WOTS+C` fan-out mini-tree (`2^6 = 64` disjoint one-time keys).
pub const FANOUT_TREE_HEIGHT: usize = 6;

/// Number of disjoint one-time `WOTS+C` signing slots per [`TabAuthorityKey`].
pub const FANOUT_SLOTS: usize = 1 << FANOUT_TREE_HEIGHT;

/// Number of base-4 chains in `[HKKTW26]` constant-sum `WOTS+C` (`v = 128`, sum `192`).
pub const WOTS_C_CHAINS: usize = 128;

/// Maximum chain steps per base-4 digit (`w - 1 = 3`).
pub const WOTS_C_STEPS: u8 = 3;

/// Maximum grind trials for finding a 256-bit digest whose 128 base-4 digits sum to 192.
pub const WOTS_C_MAX_GRIND: u32 = 1 << 20;

/// Maximum byte length of [`AllowanceScope::resource_prefix`].
pub const MAX_RESOURCE_PREFIX_LEN: usize = 256;

/// Maximum entries accepted while decoding a [`Tab`] snapshot from untrusted wire bytes.
pub const MAX_WIRE_ALLOWANCES: usize = 65_536;

/// Checkpoint stride inside [`AllowancePayer`] for amortized $O(1)$ tick emission.
const PAYER_CHECKPOINT_STRIDE: u32 = 64;

/// Fixed 8-byte single-block domain tags (`TurboSHAKE256` PayWord & `SHAKE256` `WOTS+C`).
const TAG_PAYWORD_STEP: [u8; 8] = *b"DTABPW01";
const TAG_WOTS_PRF: [u8; 8] = *b"DTABWPRF";
const TAG_WOTS_CHAIN: [u8; 8] = *b"DTABWCHN";
const TAG_WOTS_GRIND: [u8; 8] = *b"DTABWGRD";
const TAG_WOTS_LEAF: [u8; 8] = *b"DTABWLEF";
const TAG_WOTS_MERKLE: [u8; 8] = *b"DTABWMRK";
const TAG_WOTS_PK: [u8; 8] = *b"DTABWPK1";

/// Length-framed `cSHAKE256` domain customization tags.
const DOM_WOTS_SKSEED: &[u8] = b"QSAG.TAB.WOTSC.SKSEED/v1";
const DOM_WOTS_PKSEED: &[u8] = b"QSAG.TAB.WOTSC.PKSEED/v1";
const DOM_WOTS_SIGN_MSG: &[u8] = b"QSAG.TAB.WOTSC.SIGN/v1";
const DOM_MLDSA44_PARTY_ID: &[u8] = b"QSAG.TAB.MLDSA44.ID/v1";
const DOM_ALLOWANCE_ID: &[u8] = b"QSAG.TAB.ALLOWANCE.ID/v1";
const DOM_SUBTAB_ID: &[u8] = b"QSAG.TAB.SUBTAB.ID/v1";
const DOM_TOOLS_DIGEST: &[u8] = b"QSAG.TAB.TOOLS/v1";
const DOM_ALLOWANCE_GRANT: &[u8] = b"QSAG.TAB.GRANT.ALLOWANCE/v1";
const DOM_SUBTAB_GRANT: &[u8] = b"QSAG.TAB.GRANT.SUBTAB/v1";
const DOM_EARLY_CLOSE_PAYEE: &[u8] = b"QSAG.TAB.EARLY_CLOSE.PAYEE/v1";
const DOM_EARLY_CLOSE_WORKER: &[u8] = b"QSAG.TAB.EARLY_CLOSE.WORKER/v1";

/// 32-byte canonical digest.
pub type Digest32 = [u8; 32];
/// 32-byte unique [`Tab`] identifier.
pub type TabId = [u8; 32];
/// 32-byte unique [`Allowance`] identifier.
pub type AllowanceId = [u8; 32];
/// 32-byte canonical PQ principal, payee, or worker identifier.
pub type PartyId = [u8; 32];

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by [`Tab`], [`Allowance`], PayWord streaming, PQ auth, or wire codecs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabError {
    /// All 64 one-time `WOTS+C` slots of a [`TabAuthorityKey`] have been consumed.
    AuthoritySlotsExhausted,
    /// Attempted to reuse an already-consumed one-time `WOTS+C` slot (`0..64`).
    SlotAlreadyUsed(u8),
    /// Requested `WOTS+C` slot index is `>= 64`.
    InvalidSlot(u8),
    /// Constant-sum `WOTS+C` grinding exhausted `WOTS_C_MAX_GRIND` without finding a sum-192 digest.
    WotsGrindExhausted,
    /// Deterministic `ML-DSA-44` signing failed.
    MlDsaSignFailed,
    /// Signer verification key does not match the `Tab` principal key.
    PrincipalKeyMismatch,
    /// `AllowanceScope` is invalid (zero `unit_price`, zero `max_ticks`, or oversized prefix).
    InvalidScope,
    /// Requested `era_ttl` exceeds parent `Tab::era_expiry`, is already expired, or `era_ttl + claim_grace` overflows.
    InvalidExpiry,
    /// Checked `u64` arithmetic overflow while computing caps, payouts, or totals.
    BudgetOverflow,
    /// Granting this allowance or sub-tab would exceed `total_budget - settled_spent - locked_budget`.
    InsufficientBudget,
    /// Sequence counter exhausted or duplicate `AllowanceId` detected.
    DuplicateAllowanceId,
    /// Allowance ID does not exist in `Tab::active_allowances`.
    UnknownAllowance,
    /// Allowance has already been closed (early-reclaimed or expired-reclaimed); replay refused.
    AllowanceAlreadyClosed,
    /// Message `tab_id` does not match the target `Tab` or `Allowance`.
    TabIdMismatch,
    /// Message `allowance_id` does not match the target `Allowance`.
    AllowanceIdMismatch,
    /// Tick index is `0` or exceeds `scope.max_ticks`.
    TickExceedsMax,
    /// Incoming PayWord tick is `<= highest_tick` (stale or replayed tick).
    StaleOrReplayTick,
    /// PayWord preimage does not hash to the expected root or previous verified hash.
    InvalidPaywordPreimage,
    /// Allowance is expired at `era_now > scope.era_ttl`.
    AllowanceExpired,
    /// Voucher or early-close receipt arrived after `era_ttl + claim_grace`.
    ClaimWindowExpired,
    /// Attempted `reclaim_expired` at or before `era_ttl + claim_grace`.
    ExpiryGraceNotElapsed,
    /// `EarlyCloseReceipt::final_tick` is below an already-verified voucher on the `Tab`.
    FinalTickBelowClaimed,
    /// Payee verification key does not match `allowance.scope.payee_id`.
    PayeeKeyMismatch,
    /// Worker verification key does not match `allowance.worker_id`.
    WorkerKeyMismatch,
    /// Principal PQ signature on `SignedAllowance` or `SignedSubTabGrant` is invalid.
    InvalidPrincipalSignature,
    /// Payee PQ signature on `EarlyCloseReceipt` is invalid.
    InvalidPayeeSignature,
    /// Optional worker ack PQ signature on `EarlyCloseReceipt` is invalid.
    InvalidWorkerSignature,
    /// Request does not satisfy the allowance's monotone resource/tool/payee caveats.
    ScopeCaveatDenied,
    /// Sub-tab or delegation chain violates monotone budget, expiry, or scope attenuation.
    DelegationChainInvalid,
    /// Canonical binary wire encoding is malformed, truncated, has trailing bytes, or violates invariants.
    MalformedWire,
}

impl fmt::Display for TabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

// ============================================================================
// Low-Level Single-Block TurboSHAKE256 & 4-Way SIMD SHAKE256 Helpers
// ============================================================================

#[inline]
fn bytes32_to_u64x4(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]),
        u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]),
        u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]),
        u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]),
    ]
}

#[inline]
fn u64x4_to_bytes32(words: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&words[0].to_le_bytes());
    out[8..16].copy_from_slice(&words[1].to_le_bytes());
    out[16..24].copy_from_slice(&words[2].to_le_bytes());
    out[24..32].copy_from_slice(&words[3].to_le_bytes());
    out
}

/// One single-block `TurboSHAKE256` (`Keccak-p[1600, 12]`, `rate = 136`, domain sep `0x1F`)
/// PayWord hash step domain-bound to `(tab_id, allowance_id)`:
/// `H(x) = TurboSHAKE256("DTABPW01" || tab_id || allowance_id || x)[0..32]`.
///
/// The 104-byte preimage fits in one 136-byte rate block, so every step executes exactly
/// one 12-round `Keccak-p[1600, 12]` permutation (~50 ns, zero heap allocations).
#[inline]
pub fn payword_step(tab_id: &TabId, allowance_id: &AllowanceId, value: &Digest32) -> Digest32 {
    payword_iterate(tab_id, allowance_id, *value, 1)
}

/// Evaluate `H^{steps}(start)` for the `(tab_id, allowance_id)`-bound `TurboSHAKE256` PayWord chain.
pub fn payword_iterate(
    tab_id: &TabId,
    allowance_id: &AllowanceId,
    start: Digest32,
    steps: u32,
) -> Digest32 {
    if steps == 0 {
        return start;
    }
    let tag_w = u64::from_le_bytes(TAG_PAYWORD_STEP);
    let tab_w = bytes32_to_u64x4(tab_id);
    let alw_w = bytes32_to_u64x4(allowance_id);
    let mut cur = bytes32_to_u64x4(&start);
    let mut st = [0u64; 25];

    for _ in 0..steps {
        st[0] = tag_w;
        st[1] = tab_w[0];
        st[2] = tab_w[1];
        st[3] = tab_w[2];
        st[4] = tab_w[3];
        st[5] = alw_w[0];
        st[6] = alw_w[1];
        st[7] = alw_w[2];
        st[8] = alw_w[3];
        st[9] = cur[0];
        st[10] = cur[1];
        st[11] = cur[2];
        st[12] = cur[3];
        // Byte 104: TurboSHAKE256 default domain separator 0x1F; Byte 135: 0x80 rate pad.
        st[13] = 0x1Fu64;
        st[14] = 0;
        st[15] = 0;
        st[16] = 1u64 << 63;
        for lane in &mut st[17..25] {
            *lane = 0;
        }
        keccak_p1600_12(&mut st);
        cur = [st[0], st[1], st[2], st[3]];
    }

    let out = u64x4_to_bytes32(&cur);
    wipe_u64s(&mut st);
    wipe_u64s(&mut cur);
    out
}

/// Canonical 32-byte digest of a tool allowlist (sorts and deduplicates tool names).
pub fn tool_allowlist_digest(tools: &[&[u8]]) -> Digest32 {
    let mut sorted: Vec<&[u8]> = tools.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    cshake256_framed_32(DOM_TOOLS_DIGEST, &sorted)
}

/// Single-block 4-way `SHAKE256` (`80 B` input, 8-byte aligned):
/// `tag[8] || pk_seed[32] || meta_word[8] || payload32[32]`.
#[inline]
fn shake256_block80_x4(
    tag: [u8; 8],
    pk_seed_w: &[u64; 4],
    meta_words: [u64; 4],
    payloads: &[[u64; 4]; 4],
) -> [[u64; 4]; 4] {
    let mut st = KeccakState4x::default();
    st.0[0] = [u64::from_le_bytes(tag); 4];
    st.0[1] = [pk_seed_w[0]; 4];
    st.0[2] = [pk_seed_w[1]; 4];
    st.0[3] = [pk_seed_w[2]; 4];
    st.0[4] = [pk_seed_w[3]; 4];
    st.0[5] = meta_words;
    for w in 0..4 {
        st.0[6 + w] = [
            payloads[0][w],
            payloads[1][w],
            payloads[2][w],
            payloads[3][w],
        ];
    }
    st.0[10] = [0x1Fu64; 4];
    st.0[16] = [1u64 << 63; 4];
    keccak_f1600_x4(&mut st);
    let out = core::array::from_fn(|lane| {
        [
            st.0[0][lane],
            st.0[1][lane],
            st.0[2][lane],
            st.0[3][lane],
        ]
    });
    volatile_fill(&mut st.0, [0u64; 4]);
    out
}

/// Scalar single-block `SHAKE256` (`80 B` input): matches lane `i` of [`shake256_block80_x4`].
#[inline]
fn shake256_block80_scalar(
    tag: [u8; 8],
    pk_seed: &[u8; 32],
    meta: [u8; 8],
    payload: &[u8; 32],
) -> [u8; 32] {
    let mut sp = Shake256::new();
    sp.absorb(&tag);
    sp.absorb(pk_seed);
    sp.absorb(&meta);
    sp.absorb(payload);
    sp.finalize(0x1F);
    let mut out = [0u8; 32];
    sp.squeeze(&mut out);
    out
}

/// Single-block `SHAKE256` Merkle compression (`112 B` input).
#[inline]
fn wots_merkle_node(
    pk_seed: &[u8; 32],
    height: u8,
    index: u8,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let mut sp = Shake256::new();
    sp.absorb(&TAG_WOTS_MERKLE);
    sp.absorb(pk_seed);
    sp.absorb(&[height, index, 0, 0, 0, 0, 0, 0]);
    sp.absorb(left);
    sp.absorb(right);
    sp.finalize(0x1F);
    let mut out = [0u8; 32];
    sp.squeeze(&mut out);
    out
}

/// Compress 128 `WOTS+C` chain endpoints into a single 32-byte leaf digest.
fn wots_leaf_hash(pk_seed: &[u8; 32], slot: u8, endpoints: &[[u8; 32]; WOTS_C_CHAINS]) -> [u8; 32] {
    let mut sp = Shake256::new();
    sp.absorb(&TAG_WOTS_LEAF);
    sp.absorb(pk_seed);
    sp.absorb(&[slot, 0, 0, 0, 0, 0, 0, 0]);
    for ep in endpoints {
        sp.absorb(ep);
    }
    sp.finalize(0x1F);
    let mut out = [0u8; 32];
    sp.squeeze(&mut out);
    out
}

/// Bind `pk_seed` and the 64-leaf Merkle root into one compact 32-byte `authority_pk`.
#[inline]
fn wots_authority_pk(pk_seed: &[u8; 32], merkle_root: &[u8; 32]) -> [u8; 32] {
    let mut sp = Shake256::new();
    sp.absorb(&TAG_WOTS_PK);
    sp.absorb(pk_seed);
    sp.absorb(merkle_root);
    sp.finalize(0x1F);
    let mut out = [0u8; 32];
    sp.squeeze(&mut out);
    out
}

/// Domain-separated message digest fed into `WOTS+C` constant-sum grinding.
#[inline]
fn wots_signing_digest(domain: &[u8], msg_digest: &Digest32) -> Digest32 {
    cshake256_framed_32(DOM_WOTS_SIGN_MSG, &[domain, msg_digest])
}

/// Compute all 128 chain nodes at `target_steps[c]` (`0..=3`) for one `slot` using 4-way SIMD Keccak.
fn wots_eval_slot_chains(
    sk_seed: &[u8; 32],
    pk_seed: &[u8; 32],
    slot: u8,
    target_steps: &[u8; WOTS_C_CHAINS],
) -> Box<[[u8; 32]; WOTS_C_CHAINS]> {
    let pk_w = bytes32_to_u64x4(pk_seed);
    let mut sk_w = bytes32_to_u64x4(sk_seed);
    let sk_payloads = [sk_w, sk_w, sk_w, sk_w];
    let mut out = Box::new([[0u8; 32]; WOTS_C_CHAINS]);

    for base in (0..WOTS_C_CHAINS).step_by(4) {
        let meta_prf: [u64; 4] = core::array::from_fn(|lane| {
            u64::from_le_bytes([slot, (base + lane) as u8, 0, 0, 0, 0, 0, 0])
        });
        let mut nodes = shake256_block80_x4(TAG_WOTS_PRF, &pk_w, meta_prf, &sk_payloads);
        let mut saved = [[0u64; 4]; 4];
        for lane in 0..4 {
            if target_steps[base + lane] == 0 {
                saved[lane] = nodes[lane];
            }
        }
        let max_step = target_steps[base]
            .max(target_steps[base + 1])
            .max(target_steps[base + 2])
            .max(target_steps[base + 3]);
        for step in 0..max_step {
            let meta_step: [u64; 4] = core::array::from_fn(|lane| {
                u64::from_le_bytes([slot, (base + lane) as u8, step, 0, 0, 0, 0, 0])
            });
            nodes = shake256_block80_x4(TAG_WOTS_CHAIN, &pk_w, meta_step, &nodes);
            for lane in 0..4 {
                if target_steps[base + lane] == step + 1 {
                    saved[lane] = nodes[lane];
                }
            }
        }
        for lane in 0..4 {
            out[base + lane] = u64x4_to_bytes32(&saved[lane]);
        }
        for w in &mut nodes {
            wipe_u64s(w);
        }
        for w in &mut saved {
            wipe_u64s(w);
        }
    }

    wipe_u64s(&mut sk_w);
    out
}

/// Grind the smallest `ctr < WOTS_C_MAX_GRIND` whose 256-bit `SHAKE256` digest passes
/// `qsag_verified::verified_wotsc256_verify_sum` (sum of 128 base-4 digits == 192).
fn wots_grind_digits(
    pk_seed: &[u8; 32],
    slot: u8,
    sign_digest: &Digest32,
) -> Result<(u32, [u8; WOTS_C_CHAINS]), TabError> {
    let pk_w = bytes32_to_u64x4(pk_seed);
    let msg_w = bytes32_to_u64x4(sign_digest);
    let msg_payloads = [msg_w, msg_w, msg_w, msg_w];

    let mut ctr = 0u32;
    while ctr < WOTS_C_MAX_GRIND {
        let meta: [u64; 4] = core::array::from_fn(|lane| {
            let c = ctr.wrapping_add(lane as u32).to_le_bytes();
            u64::from_le_bytes([slot, 0, 0, 0, c[0], c[1], c[2], c[3]])
        });
        let digests = shake256_block80_x4(TAG_WOTS_GRIND, &pk_w, meta, &msg_payloads);
        for (lane, words) in digests.iter().enumerate() {
            let c = ctr.wrapping_add(lane as u32);
            if c >= WOTS_C_MAX_GRIND {
                break;
            }
            let h = u64x4_to_bytes32(words);
            if qsag_verified::verified_wotsc256_verify_sum(&h) {
                return Ok((c, qsag_verified::verified_wotsc256_extract_digits(&h)));
            }
        }
        ctr = ctr.saturating_add(4);
    }
    Err(TabError::WotsGrindExhausted)
}

/// Build all 7 levels (`64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1`) of the 64-slot Merkle tree.
fn wots_build_merkle_tree(
    pk_seed: &[u8; 32],
    leaves: &[[u8; 32]; FANOUT_SLOTS],
) -> Vec<Vec<[u8; 32]>> {
    let mut levels = Vec::with_capacity(FANOUT_TREE_HEIGHT + 1);
    levels.push(leaves.to_vec());
    for h in 0..FANOUT_TREE_HEIGHT {
        let prev = &levels[h];
        let mut next = Vec::with_capacity(prev.len() / 2);
        for idx in 0..(prev.len() / 2) {
            next.push(wots_merkle_node(
                pk_seed,
                h as u8,
                idx as u8,
                &prev[2 * idx],
                &prev[2 * idx + 1],
            ));
        }
        levels.push(next);
    }
    levels
}

// ============================================================================
// Post-Quantum Authentication: 64-Slot WOTS+C Fan-Out Mini-Tree & ML-DSA-44
// ============================================================================

/// Post-quantum signature scheme tag (`1` = 64-slot `WOTS+C`, `2` = FIPS 204 `ML-DSA-44`).
/// Strictly excludes Ed25519 and Poseidon2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PqScheme {
    /// 64-slot PRF-seeded pure-`SHAKE256` `[HKKTW26]` constant-sum `WOTS+C` fan-out mini-tree.
    WotsFanout64 = 1,
    /// Stateless NIST FIPS 204 `ML-DSA-44`.
    MlDsa44 = 2,
}

impl PqScheme {
    #[inline]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::WotsFanout64),
            2 => Some(Self::MlDsa44),
            _ => None,
        }
    }
}

/// Public verification key for a post-quantum `Tab` principal, payee, or worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqVerifierKey {
    /// Compact 32-byte Merkle root binding `(pk_seed, merkle_root)` of a 64-slot `WOTS+C` tree.
    WotsFanout64 { authority_pk: Digest32 },
    /// Standard NIST FIPS 204 `ML-DSA-44` encoded public key (`1,312` bytes).
    MlDsa44 { public_key: Vec<u8> },
}

impl PqVerifierKey {
    /// Construct an `ML-DSA-44` verification key, rejecting wrong byte lengths.
    pub fn mldsa44(public_key: Vec<u8>) -> Result<Self, TabError> {
        if public_key.len() != MlDsaLevel::MlDsa44.params().pk_bytes {
            return Err(TabError::MalformedWire);
        }
        Ok(Self::MlDsa44 { public_key })
    }

    #[inline]
    pub fn scheme(&self) -> PqScheme {
        match self {
            Self::WotsFanout64 { .. } => PqScheme::WotsFanout64,
            Self::MlDsa44 { .. } => PqScheme::MlDsa44,
        }
    }

    /// Canonical 32-byte [`PartyId`] bound into `AllowanceScope::payee_id`, `principal_id`,
    /// and `worker_id`.
    pub fn party_id(&self) -> PartyId {
        match self {
            Self::WotsFanout64 { authority_pk } => *authority_pk,
            Self::MlDsa44 { public_key } => cshake256_framed_32(DOM_MLDSA44_PARTY_ID, &[public_key]),
        }
    }

    /// Verify a post-quantum signature under `domain` over `msg_digest`.
    pub fn verify(&self, domain: &[u8], msg_digest: &Digest32, sig: &PqSignature) -> bool {
        match (self, sig) {
            (Self::WotsFanout64 { authority_pk }, PqSignature::WotsFanout64(wots_sig)) => {
                verify_wots_fanout64(authority_pk, domain, msg_digest, wots_sig)
            }
            (Self::MlDsa44 { public_key }, PqSignature::MlDsa44(sig_bytes)) => {
                if public_key.len() != MlDsaLevel::MlDsa44.params().pk_bytes
                    || sig_bytes.len() != MlDsaLevel::MlDsa44.params().sig_bytes
                {
                    return false;
                }
                ml_dsa_verify(MlDsaLevel::MlDsa44, public_key, msg_digest, domain, sig_bytes)
            }
            _ => false,
        }
    }
}

/// One-time `WOTS+C` signature opened at `slot in 0..64` with its 6-sibling Merkle path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsFanoutSig {
    /// Leaf index (`0..64`) inside the 64-slot fan-out mini-tree.
    pub slot: u8,
    /// Public per-tree salt bound into `authority_pk = SHAKE256("DTABWPK1" || pk_seed || root)`.
    pub pk_seed: Digest32,
    /// Grind counter producing a 256-bit digest with constant base-4 digit sum `192`.
    pub grind_counter: u32,
    /// 128 revealed `WOTS+C` chain nodes.
    pub chains: Box<[[u8; 32]; WOTS_C_CHAINS]>,
    /// Bottom-up 6-level Merkle authentication path (`levels[0..6]`).
    pub auth_path: [[u8; 32]; FANOUT_TREE_HEIGHT],
}

/// Post-quantum signature produced by [`TabAuthorityKey`] (`WotsFanout64`) or [`MlDsaAuthorityKey`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqSignature {
    WotsFanout64(WotsFanoutSig),
    MlDsa44(Vec<u8>),
}

/// Verify a [`WotsFanoutSig`] against a 32-byte `authority_pk`.
pub fn verify_wots_fanout64(
    authority_pk: &Digest32,
    domain: &[u8],
    msg_digest: &Digest32,
    sig: &WotsFanoutSig,
) -> bool {
    if usize::from(sig.slot) >= FANOUT_SLOTS {
        return false;
    }
    let sign_digest = wots_signing_digest(domain, msg_digest);
    let c = sig.grind_counter.to_le_bytes();
    let meta_grind = [sig.slot, 0, 0, 0, c[0], c[1], c[2], c[3]];
    let grind_hash = shake256_block80_scalar(TAG_WOTS_GRIND, &sig.pk_seed, meta_grind, &sign_digest);
    if !qsag_verified::verified_wotsc256_verify_sum(&grind_hash) {
        return false;
    }
    let digits = qsag_verified::verified_wotsc256_extract_digits(&grind_hash);

    // Complete each of the 128 base-4 chains from `digits[c]` to `WOTS_C_STEPS = 3`.
    let mut endpoints = [[0u8; 32]; WOTS_C_CHAINS];
    for c_idx in 0..WOTS_C_CHAINS {
        let d = digits[c_idx];
        if d > WOTS_C_STEPS {
            return false;
        }
        let mut node = sig.chains[c_idx];
        for step in d..WOTS_C_STEPS {
            node = shake256_block80_scalar(
                TAG_WOTS_CHAIN,
                &sig.pk_seed,
                [sig.slot, c_idx as u8, step, 0, 0, 0, 0, 0],
                &node,
            );
        }
        endpoints[c_idx] = node;
    }

    let mut cur = wots_leaf_hash(&sig.pk_seed, sig.slot, &endpoints);
    let mut idx = usize::from(sig.slot);
    for (h, sib) in sig.auth_path.iter().enumerate() {
        let parent_idx = (idx >> 1) as u8;
        cur = if (idx & 1) == 0 {
            wots_merkle_node(&sig.pk_seed, h as u8, parent_idx, &cur, sib)
        } else {
            wots_merkle_node(&sig.pk_seed, h as u8, parent_idx, sib, &cur)
        };
        idx >>= 1;
    }

    let recovered_pk = wots_authority_pk(&sig.pk_seed, &cur);
    ct_eq_bytes32(&recovered_pk, authority_pk)
}

/// Pure-`SHAKE256` 64-slot PRF-seeded `[HKKTW26]` constant-sum `WOTS+C` fan-out mini-tree signer.
///
/// Deliberately non-`Clone`: a 64-bit `used_slots` bitmap enforces that every forked worker
/// `slot in 0..64` receives a provably disjoint one-time `WOTS+C` leaf key. Secret seeds are
/// volatile-zeroized on `Drop`.
pub struct TabAuthorityKey {
    sk_seed: SecretBytes<32>,
    pk_seed: Digest32,
    merkle_levels: Vec<Vec<[u8; 32]>>,
    authority_pk: Digest32,
    used_slots: u64,
}

impl fmt::Debug for TabAuthorityKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TabAuthorityKey")
            .field("authority_pk", &self.authority_pk)
            .field("used_slots_count", &self.used_slots.count_ones())
            .field("sk_seed", &"[REDACTED]")
            .finish()
    }
}

impl TabAuthorityKey {
    /// Deterministically derive all 64 disjoint one-time `WOTS+C` leaves and their 6-level
    /// Merkle root from a 32-byte `master_seed`. `master_seed` is wiped immediately after
    /// deriving `sk_seed` and `pk_seed`.
    pub fn from_seed(master_seed: [u8; 32]) -> Self {
        let mut master_seed = SecretBytes::new(master_seed);
        let sk_seed = SecretBytes::new(cshake256_framed_32(DOM_WOTS_SKSEED, &[&master_seed.0]));
        let pk_seed = cshake256_framed_32(DOM_WOTS_PKSEED, &[&master_seed.0]);
        wipe_bytes(&mut master_seed.0);

        let all_end = [WOTS_C_STEPS; WOTS_C_CHAINS];
        let mut leaves = [[0u8; 32]; FANOUT_SLOTS];
        for (slot, leaf) in leaves.iter_mut().enumerate() {
            let endpoints = wots_eval_slot_chains(&sk_seed.0, &pk_seed, slot as u8, &all_end);
            *leaf = wots_leaf_hash(&pk_seed, slot as u8, &endpoints);
        }

        let merkle_levels = wots_build_merkle_tree(&pk_seed, &leaves);
        let merkle_root = merkle_levels[FANOUT_TREE_HEIGHT][0];
        let authority_pk = wots_authority_pk(&pk_seed, &merkle_root);

        Self {
            sk_seed,
            pk_seed,
            merkle_levels,
            authority_pk,
            used_slots: 0,
        }
    }

    /// Compact 32-byte authority public key committing to `(pk_seed, merkle_root)`.
    #[inline]
    pub fn authority_pk(&self) -> Digest32 {
        self.authority_pk
    }

    /// Underlying 32-byte Merkle root over the 64 `WOTS+C` leaf public keys.
    #[inline]
    pub fn merkle_root(&self) -> Digest32 {
        self.merkle_levels[FANOUT_TREE_HEIGHT][0]
    }

    /// Verification key corresponding to this authority key.
    #[inline]
    pub fn verifier_key(&self) -> PqVerifierKey {
        PqVerifierKey::WotsFanout64 {
            authority_pk: self.authority_pk,
        }
    }

    /// 64-bit bitmap of already-consumed one-time signing slots (bit `s` set iff slot `s` was used).
    #[inline]
    pub fn used_slots(&self) -> u64 {
        self.used_slots
    }

    /// Number of remaining unused one-time signing slots (`0..=64`).
    #[inline]
    pub fn remaining_slots(&self) -> u32 {
        self.used_slots.count_zeros()
    }

    /// Reserve and sign using the lowest unused slot `slot in 0..64`.
    pub fn sign_next_slot(
        &mut self,
        domain: &[u8],
        msg_digest: &Digest32,
    ) -> Result<WotsFanoutSig, TabError> {
        let slot = self.used_slots.trailing_ones();
        if slot >= FANOUT_SLOTS as u32 {
            return Err(TabError::AuthoritySlotsExhausted);
        }
        self.sign_slot(slot as u8, domain, msg_digest)
    }

    /// Sign using an explicit unused `slot in 0..64`, atomically marking bit `slot` in `used_slots`.
    /// Rejects any already-used slot with [`TabError::SlotAlreadyUsed`].
    pub fn sign_slot(
        &mut self,
        slot: u8,
        domain: &[u8],
        msg_digest: &Digest32,
    ) -> Result<WotsFanoutSig, TabError> {
        if usize::from(slot) >= FANOUT_SLOTS {
            return Err(TabError::InvalidSlot(slot));
        }
        let bit = 1u64 << u32::from(slot);
        if (self.used_slots & bit) != 0 {
            return Err(TabError::SlotAlreadyUsed(slot));
        }
        let sign_digest = wots_signing_digest(domain, msg_digest);
        let (grind_counter, digits) = wots_grind_digits(&self.pk_seed, slot, &sign_digest)?;
        // Mark slot spent before releasing chain nodes so partial failure never permits reuse.
        self.used_slots |= bit;
        let chains = wots_eval_slot_chains(&self.sk_seed.0, &self.pk_seed, slot, &digits);
        let auth_path: [[u8; 32]; FANOUT_TREE_HEIGHT] = core::array::from_fn(|h| {
            let sib_idx = (usize::from(slot) >> h) ^ 1;
            self.merkle_levels[h][sib_idx]
        });
        Ok(WotsFanoutSig {
            slot,
            pk_seed: self.pk_seed,
            grind_counter,
            chains,
            auth_path,
        })
    }
}

/// Stateless NIST FIPS 204 `ML-DSA-44` authority signer (zero signing state, unbounded fan-out).
pub struct MlDsaAuthorityKey {
    public_key: Vec<u8>,
    signing_key: MlDsaSigningKey,
}

impl fmt::Debug for MlDsaAuthorityKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MlDsaAuthorityKey")
            .field("party_id", &self.party_id())
            .field("signing_key", &"[REDACTED]")
            .finish()
    }
}

impl MlDsaAuthorityKey {
    /// Deterministically generate an `ML-DSA-44` keypair from a 32-byte seed.
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let mut seed_buf = SecretBytes::new(seed);
        let (public_key, signing_key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &seed_buf.0);
        wipe_bytes(&mut seed_buf.0);
        Self {
            public_key,
            signing_key,
        }
    }

    #[inline]
    pub fn verifier_key(&self) -> PqVerifierKey {
        PqVerifierKey::MlDsa44 {
            public_key: self.public_key.clone(),
        }
    }

    #[inline]
    pub fn party_id(&self) -> PartyId {
        self.verifier_key().party_id()
    }

    pub fn sign(&self, domain: &[u8], msg_digest: &Digest32) -> Result<Vec<u8>, TabError> {
        ml_dsa_sign_deterministic(&self.signing_key, msg_digest, domain)
            .ok_or(TabError::MlDsaSignFailed)
    }
}

/// Unified post-quantum signer supporting both 64-slot `WOTS+C` fan-out trees and stateless `ML-DSA-44`.
#[derive(Debug)]
pub enum TabSigner {
    WotsFanout64(TabAuthorityKey),
    MlDsa44(MlDsaAuthorityKey),
}

impl TabSigner {
    pub fn wots_fanout64(master_seed: [u8; 32]) -> Self {
        Self::WotsFanout64(TabAuthorityKey::from_seed(master_seed))
    }

    pub fn mldsa44(seed: [u8; 32]) -> Self {
        Self::MlDsa44(MlDsaAuthorityKey::from_seed(seed))
    }

    pub fn verifier_key(&self) -> PqVerifierKey {
        match self {
            Self::WotsFanout64(k) => k.verifier_key(),
            Self::MlDsa44(k) => k.verifier_key(),
        }
    }

    pub fn party_id(&self) -> PartyId {
        self.verifier_key().party_id()
    }

    pub fn sign(&mut self, domain: &[u8], msg_digest: &Digest32) -> Result<PqSignature, TabError> {
        match self {
            Self::WotsFanout64(k) => Ok(PqSignature::WotsFanout64(
                k.sign_next_slot(domain, msg_digest)?,
            )),
            Self::MlDsa44(k) => Ok(PqSignature::MlDsa44(k.sign(domain, msg_digest)?)),
        }
    }
}

// ============================================================================
// Monotone Scope Caveats, Allowances, Sub-Tab Grants & Settlement Types
// ============================================================================

/// Monotone Datalog-style scope caveats bound into every [`Allowance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowanceScope {
    /// Exact payee identity across the commerce-wallet boundary.
    pub payee_id: PartyId,
    /// Allowed resource prefix (attenuation requires `child.starts_with(parent)`).
    pub resource_prefix: Vec<u8>,
    /// 32-byte digest committing to the canonical sorted tool allowlist.
    pub tool_allowlist_digest: Digest32,
    /// Price per PayWord micropayment tick (`> 0`).
    pub unit_price: u64,
    /// Maximum ticks streamable under this allowance (`> 0`).
    pub max_ticks: u32,
    /// Short rolling expiry era (`era_ttl <= tab.era_expiry`).
    pub era_ttl: u64,
}

impl AllowanceScope {
    /// Validate scope invariants and return `cap_amount = unit_price * max_ticks` (checked `u64`).
    pub fn cap_amount(&self) -> Result<u64, TabError> {
        if self.unit_price == 0
            || self.max_ticks == 0
            || self.resource_prefix.len() > MAX_RESOURCE_PREFIX_LEN
        {
            return Err(TabError::InvalidScope);
        }
        self.unit_price
            .checked_mul(u64::from(self.max_ticks))
            .ok_or(TabError::BudgetOverflow)
    }

    /// Check whether `self` is a monotone attenuation (equal or strictly narrower) of `parent`.
    pub fn is_attenuation_of(&self, parent: &Self) -> bool {
        let (Ok(child_cap), Ok(parent_cap)) = (self.cap_amount(), parent.cap_amount()) else {
            return false;
        };
        ct_eq_bytes32(&self.payee_id, &parent.payee_id)
            && self.resource_prefix.starts_with(&parent.resource_prefix)
            && ct_eq_bytes32(&self.tool_allowlist_digest, &parent.tool_allowlist_digest)
            && self.unit_price <= parent.unit_price
            && child_cap <= parent_cap
            && self.era_ttl <= parent.era_ttl
    }

    /// Check whether a concrete API call satisfies every caveat in this scope.
    pub fn allows_request(
        &self,
        payee_id: &PartyId,
        resource: &[u8],
        tool_allowlist_digest: &Digest32,
        era_now: u64,
    ) -> Result<(), TabError> {
        if era_now > self.era_ttl {
            return Err(TabError::AllowanceExpired);
        }
        if !ct_eq_bytes32(&self.payee_id, payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        if !resource.starts_with(&self.resource_prefix)
            || !ct_eq_bytes32(&self.tool_allowlist_digest, tool_allowlist_digest)
        {
            return Err(TabError::ScopeCaveatDenied);
        }
        Ok(())
    }
}

/// Deterministic, collision-resistant [`AllowanceId`] derived before `pay_root` so the worker
/// can compute its domain-bound PayWord root without revealing `pay_seed`.
pub fn derive_allowance_id(
    tab_id: &TabId,
    seq: u64,
    worker_id: &PartyId,
    scope: &AllowanceScope,
) -> AllowanceId {
    cshake256_framed_32(
        DOM_ALLOWANCE_ID,
        &[
            tab_id,
            &seq.to_le_bytes(),
            worker_id,
            &scope.payee_id,
            &scope.resource_prefix,
            &scope.tool_allowlist_digest,
            &scope.unit_price.to_le_bytes(),
            &scope.max_ticks.to_le_bytes(),
            &scope.era_ttl.to_le_bytes(),
        ],
    )
}

/// Deterministic [`TabId`] for a child `Tab` delegated from a parent `Tab`.
pub fn derive_sub_tab_id(
    parent_tab_id: &TabId,
    seq: u64,
    child_principal_id: &PartyId,
    sub_budget: u64,
    era_expiry: u64,
) -> TabId {
    cshake256_framed_32(
        DOM_SUBTAB_ID,
        &[
            parent_tab_id,
            &seq.to_le_bytes(),
            child_principal_id,
            &sub_budget.to_le_bytes(),
            &era_expiry.to_le_bytes(),
        ],
    )
}

/// Unsigned linear budget slice granted from a [`Tab`] to a worker for a specific payee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Allowance {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    pub principal_id: PartyId,
    pub worker_id: PartyId,
    pub scope: AllowanceScope,
    /// Exact cap `scope.unit_price * scope.max_ticks`.
    pub cap_amount: u64,
    /// Post-`era_ttl` claim grace window (`[0, era_ttl + claim_grace]`).
    pub claim_grace: u64,
    /// PayWord chain root `H^{scope.max_ticks}(pay_seed)`.
    pub pay_root: Digest32,
    /// Monotonic sequence number within the parent [`Tab`].
    pub seq: u64,
}

impl Allowance {
    /// Checked `era_ttl + claim_grace` deadline for payee voucher submission / early close.
    #[inline]
    pub fn claim_deadline(&self) -> Result<u64, TabError> {
        self.scope
            .era_ttl
            .checked_add(self.claim_grace)
            .ok_or(TabError::InvalidExpiry)
    }

    /// Canonical 32-byte signing digest committing to every field of this allowance.
    pub fn signing_digest(&self) -> Digest32 {
        cshake256_framed_32(
            DOM_ALLOWANCE_GRANT,
            &[
                &self.tab_id,
                &self.allowance_id,
                &self.principal_id,
                &self.worker_id,
                &self.scope.payee_id,
                &self.scope.resource_prefix,
                &self.scope.tool_allowlist_digest,
                &self.scope.unit_price.to_le_bytes(),
                &self.scope.max_ticks.to_le_bytes(),
                &self.scope.era_ttl.to_le_bytes(),
                &self.cap_amount.to_le_bytes(),
                &self.claim_grace.to_le_bytes(),
                &self.pay_root,
                &self.seq.to_le_bytes(),
            ],
        )
    }

    /// Validate structural invariants of an [`Allowance`].
    pub fn validate(&self) -> Result<(), TabError> {
        let cap = self.scope.cap_amount()?;
        if cap != self.cap_amount {
            return Err(TabError::InvalidScope);
        }
        let _ = self.claim_deadline()?;
        let expected_id = derive_allowance_id(&self.tab_id, self.seq, &self.worker_id, &self.scope);
        if !ct_eq_bytes32(&expected_id, &self.allowance_id) {
            return Err(TabError::AllowanceIdMismatch);
        }
        Ok(())
    }
}

/// Post-quantum authenticated [`Allowance`] issued by a [`Tab`] principal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedAllowance {
    pub allowance: Allowance,
    pub principal_vk: PqVerifierKey,
    pub signature: PqSignature,
}

impl SignedAllowance {
    /// Verify structural invariants, key binding, and the principal's PQ signature.
    pub fn verify(&self) -> Result<(), TabError> {
        self.allowance.validate()?;
        if !ct_eq_bytes32(&self.principal_vk.party_id(), &self.allowance.principal_id) {
            return Err(TabError::PrincipalKeyMismatch);
        }
        let digest = self.allowance.signing_digest();
        if !self
            .principal_vk
            .verify(DOM_ALLOWANCE_GRANT, &digest, &self.signature)
        {
            return Err(TabError::InvalidPrincipalSignature);
        }
        Ok(())
    }

    /// Serialize to canonical `DALW0001` wire bytes.
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&ALLOWANCE_WIRE_MAGIC);
        encode_allowance(&self.allowance, &mut out);
        encode_verifier_key(&self.principal_vk, &mut out);
        encode_signature(&self.signature, &mut out);
        out
    }

    /// Decode from canonical `DALW0001` wire bytes and verify signature & invariants.
    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&ALLOWANCE_WIRE_MAGIC)?;
        let allowance = decode_allowance(&mut r)?;
        let principal_vk = decode_verifier_key(&mut r)?;
        let signature = decode_signature(&mut r)?;
        r.finish()?;
        let signed = Self {
            allowance,
            principal_vk,
            signature,
        };
        signed.verify()?;
        Ok(signed)
    }
}

/// Optional monotone scope ceiling carried by a [`SubTabGrant`] when a coordinator delegates a
/// child `Tab` to a sub-coordinator worker for recursive tree fan-out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabScopeCeiling {
    /// If `Some(id)`, every descendant allowance must bind `payee_id == id`.
    pub pinned_payee_id: Option<PartyId>,
    /// Every descendant allowance's `resource_prefix` must start with this prefix.
    pub resource_prefix: Vec<u8>,
}

/// Authenticated delegation of a budget slice from a parent [`Tab`] to a child [`Tab`] principal,
/// enabling arbitrary $64^d$ worker fan-out trees without reusing any one-time `WOTS+C` key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabGrant {
    pub parent_tab_id: TabId,
    pub child_tab_id: TabId,
    pub parent_principal_id: PartyId,
    pub child_principal_vk: PqVerifierKey,
    pub budget: u64,
    pub era_expiry: u64,
    pub scope_ceiling: SubTabScopeCeiling,
    pub seq: u64,
}

impl SubTabGrant {
    pub fn signing_digest(&self) -> Digest32 {
        let has_payee = [u8::from(self.scope_ceiling.pinned_payee_id.is_some())];
        let payee_bytes = self.scope_ceiling.pinned_payee_id.unwrap_or([0u8; 32]);
        let child_id = self.child_principal_vk.party_id();
        cshake256_framed_32(
            DOM_SUBTAB_GRANT,
            &[
                &self.parent_tab_id,
                &self.child_tab_id,
                &self.parent_principal_id,
                &child_id,
                &self.budget.to_le_bytes(),
                &self.era_expiry.to_le_bytes(),
                &has_payee,
                &payee_bytes,
                &self.scope_ceiling.resource_prefix,
                &self.seq.to_le_bytes(),
            ],
        )
    }

    pub fn validate(&self) -> Result<(), TabError> {
        if self.budget == 0 || self.scope_ceiling.resource_prefix.len() > MAX_RESOURCE_PREFIX_LEN {
            return Err(TabError::InvalidScope);
        }
        let child_id = self.child_principal_vk.party_id();
        let expected = derive_sub_tab_id(
            &self.parent_tab_id,
            self.seq,
            &child_id,
            self.budget,
            self.era_expiry,
        );
        if !ct_eq_bytes32(&expected, &self.child_tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        Ok(())
    }
}

/// Signed sub-`Tab` delegation hop for tree-chained fan-out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedSubTabGrant {
    pub grant: SubTabGrant,
    pub parent_vk: PqVerifierKey,
    pub signature: PqSignature,
}

impl SignedSubTabGrant {
    pub fn verify(&self) -> Result<(), TabError> {
        self.grant.validate()?;
        if !ct_eq_bytes32(&self.parent_vk.party_id(), &self.grant.parent_principal_id) {
            return Err(TabError::PrincipalKeyMismatch);
        }
        let digest = self.grant.signing_digest();
        if !self
            .parent_vk
            .verify(DOM_SUBTAB_GRANT, &digest, &self.signature)
        {
            return Err(TabError::InvalidPrincipalSignature);
        }
        Ok(())
    }

    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SUBTAB_WIRE_MAGIC);
        encode_subtab_grant(&self.grant, &mut out);
        encode_verifier_key(&self.parent_vk, &mut out);
        encode_signature(&self.signature, &mut out);
        out
    }

    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&SUBTAB_WIRE_MAGIC)?;
        let grant = decode_subtab_grant(&mut r)?;
        let parent_vk = decode_verifier_key(&mut r)?;
        let signature = decode_signature(&mut r)?;
        r.finish()?;
        let signed = Self {
            grant,
            parent_vk,
            signature,
        };
        signed.verify()?;
        Ok(signed)
    }
}

/// Verify an arbitrary-depth delegation chain from `root_principal_vk` through `sub_grants`
/// down to a leaf `signed_allowance`, enforcing monotone budget, expiry, and scope narrowing
/// at every hop.
pub fn verify_delegation_chain(
    root_principal_vk: &PqVerifierKey,
    root_tab_id: &TabId,
    root_budget: u64,
    root_era_expiry: u64,
    sub_grants: &[SignedSubTabGrant],
    signed_allowance: &SignedAllowance,
) -> Result<(), TabError> {
    signed_allowance.verify()?;

    let mut cur_vk = root_principal_vk;
    let mut cur_tab_id = *root_tab_id;
    let mut cur_budget = root_budget;
    let mut cur_expiry = root_era_expiry;
    let mut cur_payee_pin: Option<PartyId> = None;
    let mut cur_prefix: &[u8] = &[];

    for hop in sub_grants {
        hop.verify()?;
        if hop.parent_vk != *cur_vk {
            return Err(TabError::DelegationChainInvalid);
        }
        if !ct_eq_bytes32(&hop.grant.parent_tab_id, &cur_tab_id) {
            return Err(TabError::DelegationChainInvalid);
        }
        if hop.grant.budget > cur_budget || hop.grant.era_expiry > cur_expiry {
            return Err(TabError::DelegationChainInvalid);
        }
        if !hop.grant.scope_ceiling.resource_prefix.starts_with(cur_prefix) {
            return Err(TabError::DelegationChainInvalid);
        }
        if let Some(pinned) = cur_payee_pin {
            match hop.grant.scope_ceiling.pinned_payee_id {
                Some(child_pin) if ct_eq_bytes32(&pinned, &child_pin) => {}
                _ => return Err(TabError::DelegationChainInvalid),
            }
        }
        cur_vk = &hop.grant.child_principal_vk;
        cur_tab_id = hop.grant.child_tab_id;
        cur_budget = hop.grant.budget;
        cur_expiry = hop.grant.era_expiry;
        if hop.grant.scope_ceiling.pinned_payee_id.is_some() {
            cur_payee_pin = hop.grant.scope_ceiling.pinned_payee_id;
        }
        cur_prefix = &hop.grant.scope_ceiling.resource_prefix;
    }

    if signed_allowance.principal_vk != *cur_vk
        || !ct_eq_bytes32(&signed_allowance.allowance.tab_id, &cur_tab_id)
        || signed_allowance.allowance.cap_amount > cur_budget
        || signed_allowance.allowance.scope.era_ttl > cur_expiry
        || !signed_allowance
            .allowance
            .scope
            .resource_prefix
            .starts_with(cur_prefix)
    {
        return Err(TabError::DelegationChainInvalid);
    }
    if let Some(pinned) = cur_payee_pin
        && !ct_eq_bytes32(&signed_allowance.allowance.scope.payee_id, &pinned)
    {
        return Err(TabError::DelegationChainInvalid);
    }
    Ok(())
}

// ============================================================================
// PayWord Micro-Stream: AllowanceTick / PayTick, AllowancePayer & AllowancePayeeVerifier
// ============================================================================

/// One micropayment tick streamed from a worker to a payee (`0` PQ signatures per call).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllowanceTick {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    /// Monotone tick number (`1..=max_ticks`).
    pub tick: u32,
    /// 32-byte PayWord preimage `H^{max_ticks - tick}(pay_seed)`.
    pub preimage: Digest32,
}

/// Alias for [`AllowanceTick`].
pub type PayTick = AllowanceTick;

impl AllowanceTick {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + 32 + 32 + 4 + 32);
        out.extend_from_slice(&TICK_WIRE_MAGIC);
        out.extend_from_slice(&self.tab_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.tick.to_le_bytes());
        out.extend_from_slice(&self.preimage);
        out
    }

    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&TICK_WIRE_MAGIC)?;
        let tab_id = r.read_array32()?;
        let allowance_id = r.read_array32()?;
        let tick = r.read_u32()?;
        let preimage = r.read_array32()?;
        r.finish()?;
        Ok(Self {
            tab_id,
            allowance_id,
            tick,
            preimage,
        })
    }
}

/// Payee-submitted voucher recording its highest verified PayWord tick during `[0, era_ttl + claim_grace]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayeeVoucher {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    pub tick: u32,
    pub preimage: Digest32,
}

impl PayeeVoucher {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + 32 + 32 + 4 + 32);
        out.extend_from_slice(&VOUCHER_WIRE_MAGIC);
        out.extend_from_slice(&self.tab_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.tick.to_le_bytes());
        out.extend_from_slice(&self.preimage);
        out
    }

    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&VOUCHER_WIRE_MAGIC)?;
        let tab_id = r.read_array32()?;
        let allowance_id = r.read_array32()?;
        let tick = r.read_u32()?;
        let preimage = r.read_array32()?;
        r.finish()?;
        Ok(Self {
            tab_id,
            allowance_id,
            tick,
            preimage,
        })
    }
}

/// Collusion-proof early-close receipt carrying **the bound payee's mandatory PQ signature**
/// over `(tab_id, allowance_id, final_tick, final_preimage)` (plus optional worker ack).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EarlyCloseReceipt {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    pub final_tick: u32,
    pub final_preimage: Digest32,
    pub payee_vk: PqVerifierKey,
    pub payee_sig: PqSignature,
    pub worker_ack: Option<(PqVerifierKey, PqSignature)>,
}

impl EarlyCloseReceipt {
    /// Canonical 32-byte digest signed by the payee (under `DOM_EARLY_CLOSE_PAYEE`) and
    /// optionally co-signed by the worker (under `DOM_EARLY_CLOSE_WORKER`).
    pub fn signing_digest(
        tab_id: &TabId,
        allowance_id: &AllowanceId,
        final_tick: u32,
        final_preimage: &Digest32,
    ) -> Digest32 {
        cshake256_framed_32(
            DOM_EARLY_CLOSE_PAYEE,
            &[tab_id, allowance_id, &final_tick.to_le_bytes(), final_preimage],
        )
    }

    /// Attach an optional worker co-signature ack to an existing payee-signed receipt.
    pub fn attach_worker_ack(
        &mut self,
        worker_signer: &mut TabSigner,
        expected_worker_id: &PartyId,
    ) -> Result<(), TabError> {
        let vk = worker_signer.verifier_key();
        if !ct_eq_bytes32(&vk.party_id(), expected_worker_id) {
            return Err(TabError::WorkerKeyMismatch);
        }
        let digest = Self::signing_digest(
            &self.tab_id,
            &self.allowance_id,
            self.final_tick,
            &self.final_preimage,
        );
        let sig = worker_signer.sign(DOM_EARLY_CLOSE_WORKER, &digest)?;
        self.worker_ack = Some((vk, sig));
        Ok(())
    }

    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&EARLY_CLOSE_WIRE_MAGIC);
        out.extend_from_slice(&self.tab_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.final_tick.to_le_bytes());
        out.extend_from_slice(&self.final_preimage);
        encode_verifier_key(&self.payee_vk, &mut out);
        encode_signature(&self.payee_sig, &mut out);
        match &self.worker_ack {
            None => out.push(0),
            Some((vk, sig)) => {
                out.push(1);
                encode_verifier_key(vk, &mut out);
                encode_signature(sig, &mut out);
            }
        }
        out
    }

    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&EARLY_CLOSE_WIRE_MAGIC)?;
        let tab_id = r.read_array32()?;
        let allowance_id = r.read_array32()?;
        let final_tick = r.read_u32()?;
        let final_preimage = r.read_array32()?;
        let payee_vk = decode_verifier_key(&mut r)?;
        let payee_sig = decode_signature(&mut r)?;
        let worker_ack = match r.read_u8()? {
            0 => None,
            1 => {
                let wvk = decode_verifier_key(&mut r)?;
                let wsig = decode_signature(&mut r)?;
                Some((wvk, wsig))
            }
            _ => return Err(TabError::MalformedWire),
        };
        r.finish()?;
        Ok(Self {
            tab_id,
            allowance_id,
            final_tick,
            final_preimage,
            payee_vk,
            payee_sig,
            worker_ack,
        })
    }
}

/// Worker-side PayWord chain emitter (non-`Clone`, volatile-zeroized on `Drop`).
///
/// Caches checkpoints every `64` steps so sequential and skipped ticks emit in bounded time
/// without ever revealing `pay_seed` before `tick == max_ticks`.
pub struct AllowancePayer {
    tab_id: TabId,
    allowance_id: AllowanceId,
    max_ticks: u32,
    pay_root: Digest32,
    /// `checkpoints[j] = H^{j * PAYER_CHECKPOINT_STRIDE}(pay_seed)`, starting at `checkpoints[0] = pay_seed`.
    checkpoints: Vec<[u8; 32]>,
    next_tick: u32,
}

impl Drop for AllowancePayer {
    fn drop(&mut self) {
        for cp in &mut self.checkpoints {
            wipe_bytes(cp);
        }
    }
}

impl fmt::Debug for AllowancePayer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AllowancePayer")
            .field("tab_id", &self.tab_id)
            .field("allowance_id", &self.allowance_id)
            .field("max_ticks", &self.max_ticks)
            .field("next_tick", &self.next_tick)
            .field("checkpoints", &"[REDACTED]")
            .finish()
    }
}

impl AllowancePayer {
    /// Initialize a PayWord chain from a fresh secret `pay_seed` and return `(payer, pay_root)`.
    pub fn new(
        tab_id: TabId,
        allowance_id: AllowanceId,
        max_ticks: u32,
        pay_seed: [u8; 32],
    ) -> Result<(Self, Digest32), TabError> {
        if max_ticks == 0 {
            return Err(TabError::InvalidScope);
        }
        let mut seed_buf = SecretBytes::new(pay_seed);
        let cp_count = (max_ticks / PAYER_CHECKPOINT_STRIDE) as usize + 1;
        let mut checkpoints = Vec::with_capacity(cp_count);
        let mut cur = seed_buf.0;
        checkpoints.push(cur);

        let full_strides = max_ticks / PAYER_CHECKPOINT_STRIDE;
        let rem = max_ticks % PAYER_CHECKPOINT_STRIDE;
        for _ in 0..full_strides {
            cur = payword_iterate(&tab_id, &allowance_id, cur, PAYER_CHECKPOINT_STRIDE);
            checkpoints.push(cur);
        }
        let pay_root = payword_iterate(&tab_id, &allowance_id, cur, rem);
        wipe_bytes(&mut seed_buf.0);
        wipe_bytes(&mut cur);

        Ok((
            Self {
                tab_id,
                allowance_id,
                max_ticks,
                pay_root,
                checkpoints,
                next_tick: 1,
            },
            pay_root,
        ))
    }

    #[inline]
    pub fn pay_root(&self) -> Digest32 {
        self.pay_root
    }

    #[inline]
    pub fn ticks_emitted(&self) -> u32 {
        self.next_tick.saturating_sub(1)
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.max_ticks.saturating_sub(self.ticks_emitted())
    }

    /// Emit the next sequential tick `k = self.next_tick` (`1..=max_ticks`).
    pub fn next_tick(&mut self) -> Result<AllowanceTick, TabError> {
        let tick = self.next_tick;
        self.issue_tick(tick)
    }

    /// Emit tick `tick` (`self.next_tick <= tick <= self.max_ticks`), enabling multi-unit jumps.
    pub fn issue_tick(&mut self, tick: u32) -> Result<AllowanceTick, TabError> {
        if tick == 0 || tick > self.max_ticks {
            return Err(TabError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(TabError::StaleOrReplayTick);
        }
        let depth_from_seed = self.max_ticks - tick;
        let cp_idx = (depth_from_seed / PAYER_CHECKPOINT_STRIDE) as usize;
        let rem = depth_from_seed % PAYER_CHECKPOINT_STRIDE;
        let preimage = payword_iterate(&self.tab_id, &self.allowance_id, self.checkpoints[cp_idx], rem);
        self.next_tick = tick.saturating_add(1);
        Ok(AllowanceTick {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick,
            preimage,
        })
    }
}

/// Payee-side streaming PayWord verifier (`1` TurboSHAKE256 hash = ~50 ns per sequential tick).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowancePayeeVerifier {
    allowance: Allowance,
    highest_tick: u32,
    highest_preimage: Digest32,
    closed: bool,
}

impl AllowancePayeeVerifier {
    /// Authenticate a [`SignedAllowance`] and bind the verifier to `expected_payee_id`.
    pub fn from_signed_allowance(
        signed: &SignedAllowance,
        expected_payee_id: &PartyId,
        era_now: u64,
    ) -> Result<Self, TabError> {
        signed.verify()?;
        if !ct_eq_bytes32(&signed.allowance.scope.payee_id, expected_payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        if era_now > signed.allowance.scope.era_ttl {
            return Err(TabError::AllowanceExpired);
        }
        Ok(Self {
            highest_preimage: signed.allowance.pay_root,
            allowance: signed.allowance.clone(),
            highest_tick: 0,
            closed: false,
        })
    }

    #[inline]
    pub fn allowance(&self) -> &Allowance {
        &self.allowance
    }

    #[inline]
    pub fn highest_tick(&self) -> u32 {
        self.highest_tick
    }

    #[inline]
    pub fn highest_preimage(&self) -> Digest32 {
        self.highest_preimage
    }

    #[inline]
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Total amount owed to this payee so far (`highest_tick * unit_price`).
    pub fn accrued_payout(&self) -> Result<u64, TabError> {
        u64::from(self.highest_tick)
            .checked_mul(self.allowance.scope.unit_price)
            .ok_or(TabError::BudgetOverflow)
    }

    /// Verify a streamed [`AllowanceTick`] in $O(\text{tick} - \text{highest\_tick})$ hashes
    /// (`1` single-block `TurboSHAKE256` permutation for sequential calls) and check all scope caveats.
    /// Returns the number of newly paid ticks `delta = tick.tick - old_highest_tick`.
    pub fn verify_tick(
        &mut self,
        tick: &AllowanceTick,
        resource: &[u8],
        tool_allowlist_digest: &Digest32,
        era_now: u64,
    ) -> Result<u32, TabError> {
        if self.closed {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        if !ct_eq_bytes32(&tick.tab_id, &self.allowance.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        if !ct_eq_bytes32(&tick.allowance_id, &self.allowance.allowance_id) {
            return Err(TabError::AllowanceIdMismatch);
        }
        self.allowance.scope.allows_request(
            &self.allowance.scope.payee_id,
            resource,
            tool_allowlist_digest,
            era_now,
        )?;
        if tick.tick == 0 || tick.tick > self.allowance.scope.max_ticks {
            return Err(TabError::TickExceedsMax);
        }
        if tick.tick <= self.highest_tick {
            return Err(TabError::StaleOrReplayTick);
        }
        let delta = tick.tick - self.highest_tick;
        let reached = payword_iterate(
            &self.allowance.tab_id,
            &self.allowance.allowance_id,
            tick.preimage,
            delta,
        );
        if !ct_eq_bytes32(&reached, &self.highest_preimage) {
            return Err(TabError::InvalidPaywordPreimage);
        }
        self.highest_tick = tick.tick;
        self.highest_preimage = tick.preimage;
        Ok(delta)
    }

    /// Snapshot the payee's highest verified voucher for submission to [`Tab::settle_payee_voucher`].
    pub fn current_voucher(&self) -> PayeeVoucher {
        PayeeVoucher {
            tab_id: self.allowance.tab_id,
            allowance_id: self.allowance.allowance_id,
            tick: self.highest_tick,
            preimage: self.highest_preimage,
        }
    }

    /// Sign a collusion-proof [`EarlyCloseReceipt`] locking in `self.highest_tick` and marking this
    /// payee verifier closed so no later ticks can be accepted after early close.
    pub fn sign_early_close(
        &mut self,
        payee_signer: &mut TabSigner,
    ) -> Result<EarlyCloseReceipt, TabError> {
        if self.closed {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        let payee_vk = payee_signer.verifier_key();
        if !ct_eq_bytes32(&payee_vk.party_id(), &self.allowance.scope.payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        let digest = EarlyCloseReceipt::signing_digest(
            &self.allowance.tab_id,
            &self.allowance.allowance_id,
            self.highest_tick,
            &self.highest_preimage,
        );
        let payee_sig = payee_signer.sign(DOM_EARLY_CLOSE_PAYEE, &digest)?;
        self.closed = true;
        Ok(EarlyCloseReceipt {
            tab_id: self.allowance.tab_id,
            allowance_id: self.allowance.allowance_id,
            final_tick: self.highest_tick,
            final_preimage: self.highest_preimage,
            payee_vk,
            payee_sig,
            worker_ack: None,
        })
    }
}

// ============================================================================
// Tab State Machine (Linear Budget Conservation + Early & Expired Reclaim)
// ============================================================================

/// Active allowance state tracked inside [`Tab::active_allowances`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowanceRecord {
    pub allowance: Allowance,
    /// Highest verified PayWord tick submitted by the payee (`0..=max_ticks`).
    pub highest_claimed_tick: u32,
    /// Verified preimage matching `highest_claimed_tick` (`pay_root` when `0`).
    pub highest_claimed_preimage: Digest32,
}

/// How an allowance reached final settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CloseKind {
    EarlyPayeeSigned = 1,
    ExpiredReclaim = 2,
}

impl CloseKind {
    #[inline]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::EarlyPayeeSigned),
            2 => Some(Self::ExpiredReclaim),
            _ => None,
        }
    }
}

/// Immutable settlement record retained in [`Tab::closed_allowances`] to prevent replay/double-reclaim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedAllowanceRecord {
    pub final_tick: u32,
    pub payout: u64,
    pub slack_reclaimed: u64,
    pub kind: CloseKind,
}

/// Summary returned by [`Tab::reclaim_early`] and [`Tab::reclaim_expired`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReclaimSettlement {
    pub allowance_id: AllowanceId,
    pub final_tick: u32,
    pub payout: u64,
    pub slack_reclaimed: u64,
    pub kind: CloseKind,
}

/// Stateful post-quantum rolling budget ledger enforcing strict spend conservation:
/// `settled_spent + sum(active_allowances.cap_amount) <= total_budget`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tab {
    pub tab_id: TabId,
    pub principal_pk: PqVerifierKey,
    pub total_budget: u64,
    pub settled_spent: u64,
    pub active_allowances: BTreeMap<AllowanceId, AllowanceRecord>,
    pub closed_allowances: BTreeMap<AllowanceId, ClosedAllowanceRecord>,
    pub era_expiry: u64,
    pub next_seq: u64,
}

impl Tab {
    /// Open a new [`Tab`] with `total_budget` locked until `era_expiry`.
    pub fn new(
        tab_id: TabId,
        principal_pk: PqVerifierKey,
        total_budget: u64,
        era_expiry: u64,
    ) -> Self {
        Self {
            tab_id,
            principal_pk,
            total_budget,
            settled_spent: 0,
            active_allowances: BTreeMap::new(),
            closed_allowances: BTreeMap::new(),
            era_expiry,
            next_seq: 0,
        }
    }

    /// Open a child [`Tab`] backed by a verified [`SignedSubTabGrant`] from a parent [`Tab`].
    pub fn from_sub_tab_grant(grant: &SignedSubTabGrant) -> Result<Self, TabError> {
        grant.verify()?;
        Ok(Self::new(
            grant.grant.child_tab_id,
            grant.grant.child_principal_vk.clone(),
            grant.grant.budget,
            grant.grant.era_expiry,
        ))
    }

    /// Sum of `cap_amount` across all currently active allowances.
    pub fn locked_budget(&self) -> Result<u64, TabError> {
        let mut sum = 0u64;
        for rec in self.active_allowances.values() {
            sum = sum
                .checked_add(rec.allowance.cap_amount)
                .ok_or(TabError::BudgetOverflow)?;
        }
        Ok(sum)
    }

    /// Uncommitted budget immediately available for new grants (`total - settled - locked`).
    pub fn available_budget(&self) -> Result<u64, TabError> {
        let locked = self.locked_budget()?;
        let committed = self
            .settled_spent
            .checked_add(locked)
            .ok_or(TabError::BudgetOverflow)?;
        self.total_budget
            .checked_sub(committed)
            .ok_or(TabError::BudgetOverflow)
    }

    /// Preview the deterministic [`AllowanceId`] that the next [`Self::grant_allowance`] call
    /// will assign for `(worker_id, scope)` so the worker can derive `pay_root` locally.
    pub fn preview_next_allowance_id(
        &self,
        worker_id: &PartyId,
        scope: &AllowanceScope,
    ) -> AllowanceId {
        derive_allowance_id(&self.tab_id, self.next_seq, worker_id, scope)
    }

    /// Partition a linear budget slice `scope.unit_price * scope.max_ticks` into a signed
    /// [`SignedAllowance`] committing to `pay_root`.
    ///
    /// Enforces `settled_spent + sum(active.cap_amount) + req_cap <= total_budget` with checked
    /// `u64` arithmetic and consumes one disjoint `WOTS+C` slot (or signs stateless `ML-DSA-44`)
    /// only after every precondition succeeds.
    pub fn grant_allowance(
        &mut self,
        signer: &mut TabSigner,
        worker_id: PartyId,
        scope: AllowanceScope,
        claim_grace: u64,
        pay_root: Digest32,
        era_now: u64,
    ) -> Result<SignedAllowance, TabError> {
        if signer.verifier_key() != self.principal_pk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if era_now > self.era_expiry || era_now > scope.era_ttl || scope.era_ttl > self.era_expiry {
            return Err(TabError::InvalidExpiry);
        }
        let _ = scope
            .era_ttl
            .checked_add(claim_grace)
            .ok_or(TabError::InvalidExpiry)?;
        let cap_amount = scope.cap_amount()?;

        let locked = self.locked_budget()?;
        let new_committed = self
            .settled_spent
            .checked_add(locked)
            .and_then(|v| v.checked_add(cap_amount))
            .ok_or(TabError::BudgetOverflow)?;
        if new_committed > self.total_budget {
            return Err(TabError::InsufficientBudget);
        }

        let seq = self.next_seq;
        let next_seq = seq.checked_add(1).ok_or(TabError::DuplicateAllowanceId)?;
        let allowance_id = derive_allowance_id(&self.tab_id, seq, &worker_id, &scope);
        if self.active_allowances.contains_key(&allowance_id)
            || self.closed_allowances.contains_key(&allowance_id)
        {
            return Err(TabError::DuplicateAllowanceId);
        }

        let allowance = Allowance {
            tab_id: self.tab_id,
            allowance_id,
            principal_id: self.principal_pk.party_id(),
            worker_id,
            scope,
            cap_amount,
            claim_grace,
            pay_root,
            seq,
        };
        let digest = allowance.signing_digest();
        let signature = signer.sign(DOM_ALLOWANCE_GRANT, &digest)?;

        self.active_allowances.insert(
            allowance_id,
            AllowanceRecord {
                allowance: allowance.clone(),
                highest_claimed_tick: 0,
                highest_claimed_preimage: pay_root,
            },
        );
        self.next_seq = next_seq;

        Ok(SignedAllowance {
            allowance,
            principal_vk: self.principal_pk.clone(),
            signature,
        })
    }

    /// Delegate a dedicated budget slice `sub_budget` to a child [`Tab`] for recursive tree fan-out.
    ///
    /// Deducts `sub_budget` from this `Tab`'s budget immediately (`settled_spent += sub_budget`)
    /// so parent + child spending can never exceed the root `total_budget`.
    pub fn grant_sub_tab(
        &mut self,
        signer: &mut TabSigner,
        child_principal_vk: PqVerifierKey,
        sub_budget: u64,
        sub_era_expiry: u64,
        scope_ceiling: SubTabScopeCeiling,
        era_now: u64,
    ) -> Result<SignedSubTabGrant, TabError> {
        if signer.verifier_key() != self.principal_pk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if sub_budget == 0 || scope_ceiling.resource_prefix.len() > MAX_RESOURCE_PREFIX_LEN {
            return Err(TabError::InvalidScope);
        }
        if era_now > self.era_expiry || era_now > sub_era_expiry || sub_era_expiry > self.era_expiry
        {
            return Err(TabError::InvalidExpiry);
        }
        let locked = self.locked_budget()?;
        let new_committed = self
            .settled_spent
            .checked_add(locked)
            .and_then(|v| v.checked_add(sub_budget))
            .ok_or(TabError::BudgetOverflow)?;
        if new_committed > self.total_budget {
            return Err(TabError::InsufficientBudget);
        }

        let seq = self.next_seq;
        let next_seq = seq.checked_add(1).ok_or(TabError::DuplicateAllowanceId)?;
        let child_id = child_principal_vk.party_id();
        let child_tab_id =
            derive_sub_tab_id(&self.tab_id, seq, &child_id, sub_budget, sub_era_expiry);

        let grant = SubTabGrant {
            parent_tab_id: self.tab_id,
            child_tab_id,
            parent_principal_id: self.principal_pk.party_id(),
            child_principal_vk,
            budget: sub_budget,
            era_expiry: sub_era_expiry,
            scope_ceiling,
            seq,
        };
        let digest = grant.signing_digest();
        let signature = signer.sign(DOM_SUBTAB_GRANT, &digest)?;

        self.settled_spent = self
            .settled_spent
            .checked_add(sub_budget)
            .ok_or(TabError::BudgetOverflow)?;
        self.next_seq = next_seq;

        Ok(SignedSubTabGrant {
            grant,
            parent_vk: self.principal_pk.clone(),
            signature,
        })
    }

    /// Record a payee's PayWord voucher during `[0, era_ttl + claim_grace]`.
    ///
    /// Idempotent and max-tick-wins: valid lower or equal vouchers are still verified against
    /// `pay_root` (rejecting forged preimages) and leave `highest_claimed_tick` intact.
    pub fn settle_payee_voucher(
        &mut self,
        voucher: &PayeeVoucher,
        era_now: u64,
    ) -> Result<u32, TabError> {
        if !ct_eq_bytes32(&voucher.tab_id, &self.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        if self.closed_allowances.contains_key(&voucher.allowance_id) {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        let rec = self
            .active_allowances
            .get_mut(&voucher.allowance_id)
            .ok_or(TabError::UnknownAllowance)?;
        let deadline = rec.allowance.claim_deadline()?;
        if era_now > deadline {
            return Err(TabError::ClaimWindowExpired);
        }
        if voucher.tick > rec.allowance.scope.max_ticks {
            return Err(TabError::TickExceedsMax);
        }

        if voucher.tick > rec.highest_claimed_tick {
            let delta = voucher.tick - rec.highest_claimed_tick;
            let reached = payword_iterate(&self.tab_id, &voucher.allowance_id, voucher.preimage, delta);
            if !ct_eq_bytes32(&reached, &rec.highest_claimed_preimage) {
                return Err(TabError::InvalidPaywordPreimage);
            }
            rec.highest_claimed_tick = voucher.tick;
            rec.highest_claimed_preimage = voucher.preimage;
        } else {
            let reached =
                payword_iterate(&self.tab_id, &voucher.allowance_id, voucher.preimage, voucher.tick);
            if !ct_eq_bytes32(&reached, &rec.allowance.pay_root) {
                return Err(TabError::InvalidPaywordPreimage);
            }
        }
        Ok(rec.highest_claimed_tick)
    }

    /// Collusion-proof early slack reclaim (`era_now <= era_ttl + claim_grace`).
    ///
    /// Requires **payee `allowance.scope.payee_id`'s valid PQ signature** over
    /// `(tab_id, allowance_id, final_tick, final_preimage)` AND a valid PayWord preimage for
    /// `final_tick >= highest_claimed_tick`. A compromised worker cannot forge a `"final_tick = 0"`
    /// unilateral stitch receipt while spending at the payee, nor can a malicious payee overclaim
    /// without preimages from the worker.
    pub fn reclaim_early(
        &mut self,
        receipt: &EarlyCloseReceipt,
        era_now: u64,
    ) -> Result<ReclaimSettlement, TabError> {
        if !ct_eq_bytes32(&receipt.tab_id, &self.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        if self.closed_allowances.contains_key(&receipt.allowance_id) {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        let rec = self
            .active_allowances
            .get(&receipt.allowance_id)
            .ok_or(TabError::UnknownAllowance)?;
        let deadline = rec.allowance.claim_deadline()?;
        if era_now > deadline {
            return Err(TabError::ClaimWindowExpired);
        }
        if receipt.final_tick > rec.allowance.scope.max_ticks {
            return Err(TabError::TickExceedsMax);
        }
        if receipt.final_tick < rec.highest_claimed_tick {
            return Err(TabError::FinalTickBelowClaimed);
        }
        if !ct_eq_bytes32(&receipt.payee_vk.party_id(), &rec.allowance.scope.payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        let digest = EarlyCloseReceipt::signing_digest(
            &receipt.tab_id,
            &receipt.allowance_id,
            receipt.final_tick,
            &receipt.final_preimage,
        );
        if !receipt
            .payee_vk
            .verify(DOM_EARLY_CLOSE_PAYEE, &digest, &receipt.payee_sig)
        {
            return Err(TabError::InvalidPayeeSignature);
        }
        if let Some((worker_vk, worker_sig)) = &receipt.worker_ack {
            if !ct_eq_bytes32(&worker_vk.party_id(), &rec.allowance.worker_id) {
                return Err(TabError::WorkerKeyMismatch);
            }
            if !worker_vk.verify(DOM_EARLY_CLOSE_WORKER, &digest, worker_sig) {
                return Err(TabError::InvalidWorkerSignature);
            }
        }
        let reached = payword_iterate(
            &self.tab_id,
            &receipt.allowance_id,
            receipt.final_preimage,
            receipt.final_tick,
        );
        if !ct_eq_bytes32(&reached, &rec.allowance.pay_root) {
            return Err(TabError::InvalidPaywordPreimage);
        }

        let payout = u64::from(receipt.final_tick)
            .checked_mul(rec.allowance.scope.unit_price)
            .ok_or(TabError::BudgetOverflow)?;
        let slack_reclaimed = rec
            .allowance
            .cap_amount
            .checked_sub(payout)
            .ok_or(TabError::BudgetOverflow)?;
        let new_settled = self
            .settled_spent
            .checked_add(payout)
            .ok_or(TabError::BudgetOverflow)?;

        self.active_allowances.remove(&receipt.allowance_id);
        self.settled_spent = new_settled;
        self.closed_allowances.insert(
            receipt.allowance_id,
            ClosedAllowanceRecord {
                final_tick: receipt.final_tick,
                payout,
                slack_reclaimed,
                kind: CloseKind::EarlyPayeeSigned,
            },
        );
        Ok(ReclaimSettlement {
            allowance_id: receipt.allowance_id,
            final_tick: receipt.final_tick,
            payout,
            slack_reclaimed,
            kind: CloseKind::EarlyPayeeSigned,
        })
    }

    /// Bounded-TTL post-expiry reclaim (`era_now > era_ttl + claim_grace`).
    ///
    /// Deterministically settles `highest_claimed_tick * unit_price` to the payee and frees the
    /// remaining slack back to `Tab` with **zero worker interaction**.
    pub fn reclaim_expired(
        &mut self,
        allowance_id: &AllowanceId,
        era_now: u64,
    ) -> Result<ReclaimSettlement, TabError> {
        if self.closed_allowances.contains_key(allowance_id) {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        let rec = self
            .active_allowances
            .get(allowance_id)
            .ok_or(TabError::UnknownAllowance)?;
        let deadline = rec.allowance.claim_deadline()?;
        if era_now <= deadline {
            return Err(TabError::ExpiryGraceNotElapsed);
        }

        let final_tick = rec.highest_claimed_tick;
        let payout = u64::from(final_tick)
            .checked_mul(rec.allowance.scope.unit_price)
            .ok_or(TabError::BudgetOverflow)?;
        let slack_reclaimed = rec
            .allowance
            .cap_amount
            .checked_sub(payout)
            .ok_or(TabError::BudgetOverflow)?;
        let new_settled = self
            .settled_spent
            .checked_add(payout)
            .ok_or(TabError::BudgetOverflow)?;

        self.active_allowances.remove(allowance_id);
        self.settled_spent = new_settled;
        self.closed_allowances.insert(
            *allowance_id,
            ClosedAllowanceRecord {
                final_tick,
                payout,
                slack_reclaimed,
                kind: CloseKind::ExpiredReclaim,
            },
        );
        Ok(ReclaimSettlement {
            allowance_id: *allowance_id,
            final_tick,
            payout,
            slack_reclaimed,
            kind: CloseKind::ExpiredReclaim,
        })
    }

    /// Serialize this [`Tab`] snapshot into canonical `DTAB0001` wire bytes.
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&TAB_WIRE_MAGIC);
        out.extend_from_slice(&self.tab_id);
        encode_verifier_key(&self.principal_pk, &mut out);
        out.extend_from_slice(&self.total_budget.to_le_bytes());
        out.extend_from_slice(&self.settled_spent.to_le_bytes());
        out.extend_from_slice(&self.era_expiry.to_le_bytes());
        out.extend_from_slice(&self.next_seq.to_le_bytes());
        out.extend_from_slice(&(self.active_allowances.len() as u32).to_le_bytes());
        for (aid, rec) in &self.active_allowances {
            out.extend_from_slice(aid);
            encode_allowance(&rec.allowance, &mut out);
            out.extend_from_slice(&rec.highest_claimed_tick.to_le_bytes());
            out.extend_from_slice(&rec.highest_claimed_preimage);
        }
        out.extend_from_slice(&(self.closed_allowances.len() as u32).to_le_bytes());
        for (aid, closed) in &self.closed_allowances {
            out.extend_from_slice(aid);
            out.extend_from_slice(&closed.final_tick.to_le_bytes());
            out.extend_from_slice(&closed.payout.to_le_bytes());
            out.extend_from_slice(&closed.slack_reclaimed.to_le_bytes());
            out.push(closed.kind as u8);
        }
        out
    }

    /// Decode a [`Tab`] snapshot from canonical `DTAB0001` wire bytes and re-validate every
    /// conservation, ordering, expiry, and PayWord chain invariant.
    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&TAB_WIRE_MAGIC)?;
        let tab_id = r.read_array32()?;
        let principal_pk = decode_verifier_key(&mut r)?;
        let principal_id = principal_pk.party_id();
        let total_budget = r.read_u64()?;
        let settled_spent = r.read_u64()?;
        let era_expiry = r.read_u64()?;
        let next_seq = r.read_u64()?;

        let active_count = r.read_u32()? as usize;
        if active_count > MAX_WIRE_ALLOWANCES {
            return Err(TabError::MalformedWire);
        }
        let mut active_allowances = BTreeMap::new();
        let mut prev_active_id: Option<AllowanceId> = None;
        let mut locked = 0u64;
        for _ in 0..active_count {
            let aid = r.read_array32()?;
            if let Some(prev) = prev_active_id
                && aid <= prev
            {
                return Err(TabError::MalformedWire);
            }
            prev_active_id = Some(aid);
            let allowance = decode_allowance(&mut r)?;
            let highest_claimed_tick = r.read_u32()?;
            let highest_claimed_preimage = r.read_array32()?;

            allowance.validate()?;
            if !ct_eq_bytes32(&allowance.tab_id, &tab_id)
                || !ct_eq_bytes32(&allowance.allowance_id, &aid)
                || !ct_eq_bytes32(&allowance.principal_id, &principal_id)
                || allowance.scope.era_ttl > era_expiry
                || allowance.seq >= next_seq
                || highest_claimed_tick > allowance.scope.max_ticks
            {
                return Err(TabError::MalformedWire);
            }
            let reached = payword_iterate(
                &tab_id,
                &aid,
                highest_claimed_preimage,
                highest_claimed_tick,
            );
            if !ct_eq_bytes32(&reached, &allowance.pay_root) {
                return Err(TabError::InvalidPaywordPreimage);
            }
            locked = locked
                .checked_add(allowance.cap_amount)
                .ok_or(TabError::BudgetOverflow)?;
            active_allowances.insert(
                aid,
                AllowanceRecord {
                    allowance,
                    highest_claimed_tick,
                    highest_claimed_preimage,
                },
            );
        }

        let committed = settled_spent
            .checked_add(locked)
            .ok_or(TabError::BudgetOverflow)?;
        if committed > total_budget {
            return Err(TabError::InsufficientBudget);
        }

        let closed_count = r.read_u32()? as usize;
        if closed_count > MAX_WIRE_ALLOWANCES {
            return Err(TabError::MalformedWire);
        }
        let mut closed_allowances = BTreeMap::new();
        let mut prev_closed_id: Option<AllowanceId> = None;
        let mut closed_payout_sum = 0u64;
        for _ in 0..closed_count {
            let aid = r.read_array32()?;
            if let Some(prev) = prev_closed_id
                && aid <= prev
            {
                return Err(TabError::MalformedWire);
            }
            prev_closed_id = Some(aid);
            if active_allowances.contains_key(&aid) {
                return Err(TabError::MalformedWire);
            }
            let final_tick = r.read_u32()?;
            let payout = r.read_u64()?;
            let slack_reclaimed = r.read_u64()?;
            let _ = payout
                .checked_add(slack_reclaimed)
                .ok_or(TabError::BudgetOverflow)?;
            closed_payout_sum = closed_payout_sum
                .checked_add(payout)
                .ok_or(TabError::BudgetOverflow)?;
            if closed_payout_sum > settled_spent {
                return Err(TabError::MalformedWire);
            }
            let kind = CloseKind::from_byte(r.read_u8()?).ok_or(TabError::MalformedWire)?;
            closed_allowances.insert(
                aid,
                ClosedAllowanceRecord {
                    final_tick,
                    payout,
                    slack_reclaimed,
                    kind,
                },
            );
        }
        r.finish()?;

        Ok(Self {
            tab_id,
            principal_pk,
            total_budget,
            settled_spent,
            active_allowances,
            closed_allowances,
            era_expiry,
            next_seq,
        })
    }
}

// ============================================================================
// Canonical Binary Wire Codec Primitives
// ============================================================================

struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    #[inline]
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], TabError> {
        let end = self.pos.checked_add(len).ok_or(TabError::MalformedWire)?;
        if end > self.buf.len() {
            return Err(TabError::MalformedWire);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    #[inline]
    fn expect_magic(&mut self, magic: &[u8; 8]) -> Result<(), TabError> {
        let got = self.read_slice(8)?;
        if !ct_eq_bytes(got, magic) {
            return Err(TabError::MalformedWire);
        }
        Ok(())
    }

    #[inline]
    fn read_u8(&mut self) -> Result<u8, TabError> {
        Ok(self.read_slice(1)?[0])
    }

    #[inline]
    fn read_u16(&mut self) -> Result<u16, TabError> {
        let s = self.read_slice(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    #[inline]
    fn read_u32(&mut self) -> Result<u32, TabError> {
        let s = self.read_slice(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline]
    fn read_u64(&mut self) -> Result<u64, TabError> {
        let s = self.read_slice(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    #[inline]
    fn read_array32(&mut self) -> Result<[u8; 32], TabError> {
        let s = self.read_slice(32)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(s);
        Ok(out)
    }

    #[inline]
    fn finish(&self) -> Result<(), TabError> {
        if self.pos != self.buf.len() {
            return Err(TabError::MalformedWire);
        }
        Ok(())
    }
}

fn encode_verifier_key(vk: &PqVerifierKey, out: &mut Vec<u8>) {
    match vk {
        PqVerifierKey::WotsFanout64 { authority_pk } => {
            out.push(PqScheme::WotsFanout64 as u8);
            out.extend_from_slice(authority_pk);
        }
        PqVerifierKey::MlDsa44 { public_key } => {
            out.push(PqScheme::MlDsa44 as u8);
            out.extend_from_slice(&(public_key.len() as u16).to_le_bytes());
            out.extend_from_slice(public_key);
        }
    }
}

fn decode_verifier_key(r: &mut WireReader<'_>) -> Result<PqVerifierKey, TabError> {
    match PqScheme::from_byte(r.read_u8()?).ok_or(TabError::MalformedWire)? {
        PqScheme::WotsFanout64 => Ok(PqVerifierKey::WotsFanout64 {
            authority_pk: r.read_array32()?,
        }),
        PqScheme::MlDsa44 => {
            let len = usize::from(r.read_u16()?);
            if len != MlDsaLevel::MlDsa44.params().pk_bytes {
                return Err(TabError::MalformedWire);
            }
            let pk = r.read_slice(len)?.to_vec();
            Ok(PqVerifierKey::MlDsa44 { public_key: pk })
        }
    }
}

fn encode_signature(sig: &PqSignature, out: &mut Vec<u8>) {
    match sig {
        PqSignature::WotsFanout64(s) => {
            out.push(PqScheme::WotsFanout64 as u8);
            out.push(s.slot);
            out.extend_from_slice(&s.pk_seed);
            out.extend_from_slice(&s.grind_counter.to_le_bytes());
            for node in s.chains.iter() {
                out.extend_from_slice(node);
            }
            for sib in &s.auth_path {
                out.extend_from_slice(sib);
            }
        }
        PqSignature::MlDsa44(bytes) => {
            out.push(PqScheme::MlDsa44 as u8);
            out.extend_from_slice(&(bytes.len() as u16).to_le_bytes());
            out.extend_from_slice(bytes);
        }
    }
}

fn decode_signature(r: &mut WireReader<'_>) -> Result<PqSignature, TabError> {
    match PqScheme::from_byte(r.read_u8()?).ok_or(TabError::MalformedWire)? {
        PqScheme::WotsFanout64 => {
            let slot = r.read_u8()?;
            if usize::from(slot) >= FANOUT_SLOTS {
                return Err(TabError::MalformedWire);
            }
            let pk_seed = r.read_array32()?;
            let grind_counter = r.read_u32()?;
            let mut chains = Box::new([[0u8; 32]; WOTS_C_CHAINS]);
            for node in chains.iter_mut() {
                *node = r.read_array32()?;
            }
            let mut auth_path = [[0u8; 32]; FANOUT_TREE_HEIGHT];
            for sib in &mut auth_path {
                *sib = r.read_array32()?;
            }
            Ok(PqSignature::WotsFanout64(WotsFanoutSig {
                slot,
                pk_seed,
                grind_counter,
                chains,
                auth_path,
            }))
        }
        PqScheme::MlDsa44 => {
            let len = usize::from(r.read_u16()?);
            if len != MlDsaLevel::MlDsa44.params().sig_bytes {
                return Err(TabError::MalformedWire);
            }
            Ok(PqSignature::MlDsa44(r.read_slice(len)?.to_vec()))
        }
    }
}

fn encode_allowance(a: &Allowance, out: &mut Vec<u8>) {
    out.extend_from_slice(&a.tab_id);
    out.extend_from_slice(&a.allowance_id);
    out.extend_from_slice(&a.principal_id);
    out.extend_from_slice(&a.worker_id);
    out.extend_from_slice(&a.scope.payee_id);
    out.extend_from_slice(&(a.scope.resource_prefix.len() as u16).to_le_bytes());
    out.extend_from_slice(&a.scope.resource_prefix);
    out.extend_from_slice(&a.scope.tool_allowlist_digest);
    out.extend_from_slice(&a.scope.unit_price.to_le_bytes());
    out.extend_from_slice(&a.scope.max_ticks.to_le_bytes());
    out.extend_from_slice(&a.scope.era_ttl.to_le_bytes());
    out.extend_from_slice(&a.cap_amount.to_le_bytes());
    out.extend_from_slice(&a.claim_grace.to_le_bytes());
    out.extend_from_slice(&a.pay_root);
    out.extend_from_slice(&a.seq.to_le_bytes());
}

fn decode_allowance(r: &mut WireReader<'_>) -> Result<Allowance, TabError> {
    let tab_id = r.read_array32()?;
    let allowance_id = r.read_array32()?;
    let principal_id = r.read_array32()?;
    let worker_id = r.read_array32()?;
    let payee_id = r.read_array32()?;
    let prefix_len = usize::from(r.read_u16()?);
    if prefix_len > MAX_RESOURCE_PREFIX_LEN {
        return Err(TabError::MalformedWire);
    }
    let resource_prefix = r.read_slice(prefix_len)?.to_vec();
    let tool_allowlist_digest = r.read_array32()?;
    let unit_price = r.read_u64()?;
    let max_ticks = r.read_u32()?;
    let era_ttl = r.read_u64()?;
    let cap_amount = r.read_u64()?;
    let claim_grace = r.read_u64()?;
    let pay_root = r.read_array32()?;
    let seq = r.read_u64()?;
    Ok(Allowance {
        tab_id,
        allowance_id,
        principal_id,
        worker_id,
        scope: AllowanceScope {
            payee_id,
            resource_prefix,
            tool_allowlist_digest,
            unit_price,
            max_ticks,
            era_ttl,
        },
        cap_amount,
        claim_grace,
        pay_root,
        seq,
    })
}

fn encode_subtab_grant(g: &SubTabGrant, out: &mut Vec<u8>) {
    out.extend_from_slice(&g.parent_tab_id);
    out.extend_from_slice(&g.child_tab_id);
    out.extend_from_slice(&g.parent_principal_id);
    encode_verifier_key(&g.child_principal_vk, out);
    out.extend_from_slice(&g.budget.to_le_bytes());
    out.extend_from_slice(&g.era_expiry.to_le_bytes());
    match g.scope_ceiling.pinned_payee_id {
        None => out.push(0),
        Some(p) => {
            out.push(1);
            out.extend_from_slice(&p);
        }
    }
    out.extend_from_slice(&(g.scope_ceiling.resource_prefix.len() as u16).to_le_bytes());
    out.extend_from_slice(&g.scope_ceiling.resource_prefix);
    out.extend_from_slice(&g.seq.to_le_bytes());
}

fn decode_subtab_grant(r: &mut WireReader<'_>) -> Result<SubTabGrant, TabError> {
    let parent_tab_id = r.read_array32()?;
    let child_tab_id = r.read_array32()?;
    let parent_principal_id = r.read_array32()?;
    let child_principal_vk = decode_verifier_key(r)?;
    let budget = r.read_u64()?;
    let era_expiry = r.read_u64()?;
    let pinned_payee_id = match r.read_u8()? {
        0 => None,
        1 => Some(r.read_array32()?),
        _ => return Err(TabError::MalformedWire),
    };
    let prefix_len = usize::from(r.read_u16()?);
    if prefix_len > MAX_RESOURCE_PREFIX_LEN {
        return Err(TabError::MalformedWire);
    }
    let resource_prefix = r.read_slice(prefix_len)?.to_vec();
    let seq = r.read_u64()?;
    Ok(SubTabGrant {
        parent_tab_id,
        child_tab_id,
        parent_principal_id,
        child_principal_vk,
        budget,
        era_expiry,
        scope_ceiling: SubTabScopeCeiling {
            pinned_payee_id,
            resource_prefix,
        },
        seq,
    })
}

// ============================================================================
// Unit & Adversarial Test Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_tools() -> Digest32 {
        tool_allowlist_digest(&[b"read_doc", b"search_index", b"read_doc"])
    }

    fn make_scope(payee_id: PartyId, unit_price: u64, max_ticks: u32, era_ttl: u64) -> AllowanceScope {
        AllowanceScope {
            payee_id,
            resource_prefix: b"/v1/inference/".to_vec(),
            tool_allowlist_digest: test_tools(),
            unit_price,
            max_ticks,
            era_ttl,
        }
    }

    #[test]
    fn tab_wots_fanout64_matches_scalar_shake256_and_enforces_bitmap_disjointness() {
        // Cross-check 4-way SIMD single-block SHAKE256 against FIPS 202 scalar Shake256.
        let pk_seed = [0x3Cu8; 32];
        let pk_w = bytes32_to_u64x4(&pk_seed);
        let payloads_bytes: [[u8; 32]; 4] = core::array::from_fn(|i| [0x10 + i as u8; 32]);
        let payloads_w: [[u64; 4]; 4] = core::array::from_fn(|i| bytes32_to_u64x4(&payloads_bytes[i]));
        let metas_bytes: [[u8; 8]; 4] = core::array::from_fn(|i| [7, i as u8, 2, 0, 1, 2, 3, 4]);
        let metas_w: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(metas_bytes[i]));
        let simd_out = shake256_block80_x4(TAG_WOTS_CHAIN, &pk_w, metas_w, &payloads_w);
        for i in 0..4 {
            let scalar = shake256_block80_scalar(
                TAG_WOTS_CHAIN,
                &pk_seed,
                metas_bytes[i],
                &payloads_bytes[i],
            );
            assert_eq!(u64x4_to_bytes32(&simd_out[i]), scalar);
        }

        // Exhaust all 64 disjoint one-time WOTS+C slots under one 32 B authority_pk.
        let mut auth = TabAuthorityKey::from_seed([0xA5; 32]);
        let pk = auth.authority_pk();
        assert_eq!(auth.used_slots(), 0);
        assert_eq!(auth.remaining_slots(), 64);

        let mut prev_slot = None;
        for slot in 0..FANOUT_SLOTS {
            let msg = [slot as u8; 32];
            let sig = auth.sign_next_slot(DOM_ALLOWANCE_GRANT, &msg).unwrap();
            assert_eq!(sig.slot, slot as u8);
            assert!(verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &sig));
            // Wrong domain, wrong message, wrong slot, or flipped chain byte must fail.
            assert!(!verify_wots_fanout64(&pk, DOM_SUBTAB_GRANT, &msg, &sig));
            let mut bad_msg = msg;
            bad_msg[0] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &bad_msg, &sig));
            let mut bad_sig = sig.clone();
            bad_sig.chains[0][0] ^= 0x80;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad_sig));
            let mut bad_path = sig.clone();
            bad_path.auth_path[3][17] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad_path));
            if let Some(prev) = prev_slot {
                assert_ne!(prev, sig.slot);
            }
            prev_slot = Some(sig.slot);
        }

        assert_eq!(auth.used_slots(), u64::MAX);
        assert_eq!(auth.remaining_slots(), 0);
        // Reusing any slot or requesting a 65th signature is refused.
        assert_eq!(
            auth.sign_slot(17, DOM_ALLOWANCE_GRANT, &[0x99; 32]),
            Err(TabError::SlotAlreadyUsed(17))
        );
        assert_eq!(
            auth.sign_next_slot(DOM_ALLOWANCE_GRANT, &[0x99; 32]),
            Err(TabError::AuthoritySlotsExhausted)
        );
        assert_eq!(
            auth.sign_slot(64, DOM_ALLOWANCE_GRANT, &[0x99; 32]),
            Err(TabError::InvalidSlot(64))
        );
    }

    #[test]
    fn tab_mldsa44_stateless_auth_roundtrip_and_domain_separation() {
        let mut signer = TabSigner::mldsa44([0x42; 32]);
        let vk = signer.verifier_key();
        let digest = [0x19; 32];
        let sig = signer.sign(DOM_ALLOWANCE_GRANT, &digest).unwrap();
        assert!(vk.verify(DOM_ALLOWANCE_GRANT, &digest, &sig));
        assert!(!vk.verify(DOM_EARLY_CLOSE_PAYEE, &digest, &sig));
        let mut bad_digest = digest;
        bad_digest[31] ^= 1;
        assert!(!vk.verify(DOM_ALLOWANCE_GRANT, &bad_digest, &sig));
        if let PqSignature::MlDsa44(mut raw) = sig {
            raw[10] ^= 0x01;
            assert!(!vk.verify(DOM_ALLOWANCE_GRANT, &digest, &PqSignature::MlDsa44(raw)));
        } else {
            panic!("expected ML-DSA-44 signature");
        }
    }

    #[test]
    fn tab_ten_worker_parallel_fanout_budget_conservation_and_overgrant_rejected() {
        let mut coord_signer = TabSigner::wots_fanout64([0x11; 32]);
        let tab_id = [0x01; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 10_000, 100);

        let mut payees: Vec<TabSigner> = (0..10u8)
            .map(|i| {
                if i % 2 == 0 {
                    TabSigner::mldsa44([0x20 + i; 32])
                } else {
                    TabSigner::wots_fanout64([0x20 + i; 32])
                }
            })
            .collect();

        let mut payers = Vec::new();
        let mut verifiers = Vec::new();
        let mut used_wots_slots = Vec::new();

        // Fan out 10 parallel allowances of 1,000 units each (unit_price=10, max_ticks=100).
        for i in 0..10usize {
            let worker_id = [0x80 + i as u8; 32];
            let scope = make_scope(payees[i].party_id(), 10, 100, 50);
            let aid = tab.preview_next_allowance_id(&worker_id, &scope);
            let (payer, pay_root) =
                AllowancePayer::new(tab_id, aid, scope.max_ticks, [0x50 + i as u8; 32]).unwrap();
            let signed = tab
                .grant_allowance(&mut coord_signer, worker_id, scope, 10, pay_root, 1)
                .unwrap();
            if let PqSignature::WotsFanout64(ref ws) = signed.signature {
                used_wots_slots.push(ws.slot);
            }
            let verifier =
                AllowancePayeeVerifier::from_signed_allowance(&signed, &payees[i].party_id(), 1)
                    .unwrap();
            payers.push(payer);
            verifiers.push(verifier);
        }

        // All 10 workers got strictly disjoint WOTS+C slots 0..10.
        assert_eq!(used_wots_slots, (0u8..10).collect::<Vec<u8>>());
        assert_eq!(tab.locked_budget().unwrap(), 10_000);
        assert_eq!(tab.available_budget().unwrap(), 0);

        // An 11th grant of even 1 unit is rejected and does NOT burn slot 10!
        let extra_scope = make_scope(payees[0].party_id(), 1, 1, 50);
        assert_eq!(
            tab.grant_allowance(&mut coord_signer, [0xEE; 32], extra_scope, 10, [0xAA; 32], 1),
            Err(TabError::InsufficientBudget)
        );
        if let TabSigner::WotsFanout64(ref k) = coord_signer {
            assert_eq!(k.used_slots(), (1u64 << 10) - 1);
        }

        // Each worker i streams (i + 1) * 7 ticks to payee i, then early-closes with payee sig.
        let mut expected_spent = 0u64;
        for i in 0..10usize {
            let spend_ticks = ((i + 1) * 7) as u32;
            let tick = payers[i].issue_tick(spend_ticks).unwrap();
            let delta = verifiers[i]
                .verify_tick(&tick, b"/v1/inference/chat", &test_tools(), 5)
                .unwrap();
            assert_eq!(delta, spend_ticks);
            let receipt = verifiers[i].sign_early_close(&mut payees[i]).unwrap();
            let settlement = tab.reclaim_early(&receipt, 6).unwrap();
            let payout = u64::from(spend_ticks) * 10;
            assert_eq!(settlement.payout, payout);
            assert_eq!(settlement.slack_reclaimed, 1_000 - payout);
            expected_spent += payout;
            assert!(tab.settled_spent + tab.locked_budget().unwrap() <= tab.total_budget);
        }

        assert_eq!(tab.settled_spent, expected_spent);
        assert_eq!(tab.locked_budget().unwrap(), 0);
        assert_eq!(tab.available_budget().unwrap(), 10_000 - expected_spent);
    }

    #[test]
    fn tab_payword_sequential_skipped_ticks_and_scope_caveats() {
        let mut coord_signer = TabSigner::mldsa44([0x31; 32]);
        let payee_signer = TabSigner::mldsa44([0x32; 32]);
        let tab_id = [0x02; 32];
        let worker_id = [0x77; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 5_000, 200);

        // Max ticks 150 crosses multiple checkpoint strides (64, 128).
        let scope = make_scope(payee_signer.party_id(), 5, 150, 80);
        let aid = tab.preview_next_allowance_id(&worker_id, &scope);
        let seed = [0x9A; 32];
        let (mut payer, pay_root) = AllowancePayer::new(tab_id, aid, 150, seed).unwrap();

        // Cross-check fast payword_iterate against repeated single payword_step.
        let mut naive = seed;
        for _ in 0..150 {
            naive = payword_step(&tab_id, &aid, &naive);
        }
        assert_eq!(pay_root, naive);

        let signed = tab
            .grant_allowance(&mut coord_signer, worker_id, scope, 20, pay_root, 10)
            .unwrap();

        // Wrong payee rejected immediately.
        assert_eq!(
            AllowancePayeeVerifier::from_signed_allowance(&signed, &[0xFF; 32], 10),
            Err(TabError::PayeeKeyMismatch)
        );
        // Expired era rejected immediately.
        assert_eq!(
            AllowancePayeeVerifier::from_signed_allowance(&signed, &payee_signer.party_id(), 81),
            Err(TabError::AllowanceExpired)
        );

        let mut verifier =
            AllowancePayeeVerifier::from_signed_allowance(&signed, &payee_signer.party_id(), 10)
                .unwrap();

        // Sequential ticks 1, 2, 3 (each verified in 1 TurboSHAKE256 permutation).
        let t1 = payer.next_tick().unwrap();
        assert_eq!(t1.tick, 1);
        assert_eq!(
            verifier
                .verify_tick(&t1, b"/v1/inference/embed", &test_tools(), 10)
                .unwrap(),
            1
        );
        // Replaying tick 1 must be rejected.
        assert_eq!(
            verifier.verify_tick(&t1, b"/v1/inference/embed", &test_tools(), 10),
            Err(TabError::StaleOrReplayTick)
        );
        // Wrong resource prefix and wrong tool digest must be rejected.
        let t2 = payer.next_tick().unwrap();
        assert_eq!(
            verifier.verify_tick(&t2, b"/v2/admin/delete", &test_tools(), 10),
            Err(TabError::ScopeCaveatDenied)
        );
        assert_eq!(
            verifier.verify_tick(&t2, b"/v1/inference/embed", &[0x00; 32], 10),
            Err(TabError::ScopeCaveatDenied)
        );
        assert_eq!(
            verifier.verify_tick(&t2, b"/v1/inference/embed", &test_tools(), 81),
            Err(TabError::AllowanceExpired)
        );
        // Tampered preimage must be rejected.
        let mut bad_t2 = t2;
        bad_t2.preimage[0] ^= 1;
        assert_eq!(
            verifier.verify_tick(&bad_t2, b"/v1/inference/embed", &test_tools(), 10),
            Err(TabError::InvalidPaywordPreimage)
        );
        // Valid tick 2 succeeds.
        assert_eq!(
            verifier
                .verify_tick(&t2, b"/v1/inference/embed", &test_tools(), 10)
                .unwrap(),
            1
        );

        // Skipped ticks across checkpoint boundaries: 2 -> 65 -> 130 -> 150.
        for (target, expected_delta) in [(65u32, 63u32), (130, 65), (150, 20)] {
            let t = payer.issue_tick(target).unwrap();
            assert_eq!(
                verifier
                    .verify_tick(&t, b"/v1/inference/completions", &test_tools(), 50)
                    .unwrap(),
                expected_delta
            );
        }
        assert_eq!(verifier.highest_tick(), 150);
        assert_eq!(verifier.accrued_payout().unwrap(), 750);
        assert_eq!(payer.remaining_ticks(), 0);
        assert_eq!(payer.next_tick(), Err(TabError::TickExceedsMax));
    }

    #[test]
    fn tab_compromised_worker_unilateral_zero_stitch_rejected() {
        let mut coord_signer = TabSigner::wots_fanout64([0x61; 32]);
        let mut payee_signer = TabSigner::mldsa44([0x62; 32]);
        let mut malicious_worker_signer = TabSigner::wots_fanout64([0x63; 32]);
        let mut malicious_worker_mldsa = TabSigner::mldsa44([0x64; 32]);

        let tab_id = [0x03; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 1_000, 100);
        let scope = make_scope(payee_signer.party_id(), 100, 10, 40);
        let aid = tab.preview_next_allowance_id(&malicious_worker_signer.party_id(), &scope);
        let (mut payer, pay_root) = AllowancePayer::new(tab_id, aid, 10, [0x65; 32]).unwrap();
        let signed = tab
            .grant_allowance(
                &mut coord_signer,
                malicious_worker_signer.party_id(),
                scope,
                10,
                pay_root,
                1,
            )
            .unwrap();

        let mut verifier =
            AllowancePayeeVerifier::from_signed_allowance(&signed, &payee_signer.party_id(), 1)
                .unwrap();

        // Compromised worker spends ALL 10 ticks (full cap = 1,000) at payee!
        let full_tick = payer.issue_tick(10).unwrap();
        verifier
            .verify_tick(&full_tick, b"/v1/inference/run", &test_tools(), 2)
            .unwrap();
        assert_eq!(verifier.accrued_payout().unwrap(), 1_000);

        // Attack 1: Worker tries to sign a unilateral "final_tick = 0" stitch receipt with its own key.
        let fake_digest = EarlyCloseReceipt::signing_digest(&tab_id, &aid, 0, &pay_root);
        let worker_forged_sig = malicious_worker_signer
            .sign(DOM_EARLY_CLOSE_PAYEE, &fake_digest)
            .unwrap();
        let forged_receipt_1 = EarlyCloseReceipt {
            tab_id,
            allowance_id: aid,
            final_tick: 0,
            final_preimage: pay_root,
            payee_vk: malicious_worker_signer.verifier_key(),
            payee_sig: worker_forged_sig,
            worker_ack: None,
        };
        assert_eq!(
            tab.reclaim_early(&forged_receipt_1, 3),
            Err(TabError::PayeeKeyMismatch)
        );

        // Attack 2: Worker puts the real payee_vk in the receipt but supplies a signature from its own key.
        let worker_forged_sig_2 = malicious_worker_mldsa
            .sign(DOM_EARLY_CLOSE_PAYEE, &fake_digest)
            .unwrap();
        let forged_receipt_2 = EarlyCloseReceipt {
            tab_id,
            allowance_id: aid,
            final_tick: 0,
            final_preimage: pay_root,
            payee_vk: payee_signer.verifier_key(),
            payee_sig: worker_forged_sig_2,
            worker_ack: None,
        };
        assert_eq!(
            tab.reclaim_early(&forged_receipt_2, 3),
            Err(TabError::InvalidPayeeSignature)
        );

        // Attack 3: Payee tries to close with a corrupted optional worker_ack -> rejected (no silent ignore).
        let malicious_worker_id = malicious_worker_signer.party_id();
        let mut honest_receipt = verifier.sign_early_close(&mut payee_signer).unwrap();
        let mut bad_ack_receipt = honest_receipt.clone();
        bad_ack_receipt
            .attach_worker_ack(&mut malicious_worker_signer, &malicious_worker_id)
            .unwrap();
        if let Some((_, PqSignature::WotsFanout64(ref mut ws))) = bad_ack_receipt.worker_ack {
            ws.chains[5][0] ^= 0xFF;
        }
        assert_eq!(
            tab.reclaim_early(&bad_ack_receipt, 3),
            Err(TabError::InvalidWorkerSignature)
        );

        // Attack 4: Even if a payee signed an early-close receipt at final_tick = 0 without checking,
        // once a higher voucher is already settled on Tab, lower final_tick is rejected.
        let voucher = verifier.current_voucher();
        assert_eq!(tab.settle_payee_voucher(&voucher, 3).unwrap(), 10);
        let stale_zero_sig = payee_signer
            .sign(DOM_EARLY_CLOSE_PAYEE, &fake_digest)
            .unwrap();
        let stale_zero_receipt = EarlyCloseReceipt {
            tab_id,
            allowance_id: aid,
            final_tick: 0,
            final_preimage: pay_root,
            payee_vk: payee_signer.verifier_key(),
            payee_sig: stale_zero_sig,
            worker_ack: None,
        };
        assert_eq!(
            tab.reclaim_early(&stale_zero_receipt, 3),
            Err(TabError::FinalTickBelowClaimed)
        );

        // Honest receipt with valid optional worker ack settles the exact 1,000 owed to payee (0 slack).
        honest_receipt
            .attach_worker_ack(&mut malicious_worker_signer, &malicious_worker_id)
            .unwrap();
        let settled = tab.reclaim_early(&honest_receipt, 4).unwrap();
        assert_eq!(settled.final_tick, 10);
        assert_eq!(settled.payout, 1_000);
        assert_eq!(settled.slack_reclaimed, 0);
        assert_eq!(tab.settled_spent, 1_000);
        assert_eq!(tab.available_budget().unwrap(), 0);
    }

    #[test]
    fn tab_malicious_payee_overclaim_without_preimage_rejected() {
        let mut coord_signer = TabSigner::mldsa44([0x71; 32]);
        let mut malicious_payee = TabSigner::mldsa44([0x72; 32]);
        let tab_id = [0x04; 32];
        let worker_id = [0x73; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 1_000, 100);
        let scope = make_scope(malicious_payee.party_id(), 100, 10, 40);
        let aid = tab.preview_next_allowance_id(&worker_id, &scope);
        let (_payer, pay_root) = AllowancePayer::new(tab_id, aid, 10, [0x74; 32]).unwrap();
        let _signed = tab
            .grant_allowance(&mut coord_signer, worker_id, scope, 10, pay_root, 1)
            .unwrap();

        // Worker has spent 0 ticks; malicious payee signs an EarlyCloseReceipt claiming final_tick = 10
        // with a fabricated preimage. Tab rejects it!
        let fake_preimage = [0xDE; 32];
        let digest = EarlyCloseReceipt::signing_digest(&tab_id, &aid, 10, &fake_preimage);
        let sig = malicious_payee.sign(DOM_EARLY_CLOSE_PAYEE, &digest).unwrap();
        let overclaim = EarlyCloseReceipt {
            tab_id,
            allowance_id: aid,
            final_tick: 10,
            final_preimage: fake_preimage,
            payee_vk: malicious_payee.verifier_key(),
            payee_sig: sig,
            worker_ack: None,
        };
        assert_eq!(
            tab.reclaim_early(&overclaim, 5),
            Err(TabError::InvalidPaywordPreimage)
        );
    }

    #[test]
    fn tab_replay_double_reclaim_and_voucher_idempotency() {
        let mut coord_signer = TabSigner::wots_fanout64([0x81; 32]);
        let mut payee_signer = TabSigner::wots_fanout64([0x82; 32]);
        let tab_id = [0x05; 32];
        let worker_id = [0x83; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 2_000, 100);
        let scope = make_scope(payee_signer.party_id(), 50, 20, 40);
        let aid = tab.preview_next_allowance_id(&worker_id, &scope);
        let (mut payer, pay_root) = AllowancePayer::new(tab_id, aid, 20, [0x84; 32]).unwrap();
        let signed = tab
            .grant_allowance(&mut coord_signer, worker_id, scope, 10, pay_root, 1)
            .unwrap();
        let mut verifier =
            AllowancePayeeVerifier::from_signed_allowance(&signed, &payee_signer.party_id(), 1)
                .unwrap();

        // Emit tick 5, then tick 12; test voucher max-tick-wins and idempotency.
        let t5 = payer.issue_tick(5).unwrap();
        verifier.verify_tick(&t5, b"/v1/inference/a", &test_tools(), 2).unwrap();
        let v5 = verifier.current_voucher();

        let t12 = payer.issue_tick(12).unwrap();
        verifier.verify_tick(&t12, b"/v1/inference/a", &test_tools(), 3).unwrap();
        let v12 = verifier.current_voucher();

        // Submit v12 first, then re-submit v5 (lower) and v12 (equal): highest stays 12.
        assert_eq!(tab.settle_payee_voucher(&v12, 4).unwrap(), 12);
        assert_eq!(tab.settle_payee_voucher(&v5, 4).unwrap(), 12);
        assert_eq!(tab.settle_payee_voucher(&v12, 4).unwrap(), 12);
        // Invalid lower voucher must still be rejected!
        let mut bad_v5 = v5;
        bad_v5.preimage[3] ^= 1;
        assert_eq!(
            tab.settle_payee_voucher(&bad_v5, 4),
            Err(TabError::InvalidPaywordPreimage)
        );

        // Early close at tick 12 succeeds once.
        let receipt = verifier.sign_early_close(&mut payee_signer).unwrap();
        // Payee verifier itself refuses a second early-close or further ticks.
        assert_eq!(
            verifier.sign_early_close(&mut payee_signer),
            Err(TabError::AllowanceAlreadyClosed)
        );
        let s1 = tab.reclaim_early(&receipt, 5).unwrap();
        assert_eq!(s1.payout, 600);
        assert_eq!(s1.slack_reclaimed, 400);

        // Replaying early close, expired reclaim, or voucher after closure is rejected.
        assert_eq!(
            tab.reclaim_early(&receipt, 5),
            Err(TabError::AllowanceAlreadyClosed)
        );
        assert_eq!(
            tab.reclaim_expired(&aid, 51),
            Err(TabError::AllowanceAlreadyClosed)
        );
        assert_eq!(
            tab.settle_payee_voucher(&v12, 5),
            Err(TabError::AllowanceAlreadyClosed)
        );
    }

    #[test]
    fn tab_crashed_worker_slack_reclaimed_after_era_ttl_plus_grace() {
        let mut coord_signer = TabSigner::wots_fanout64([0x91; 32]);
        let payee_signer = TabSigner::mldsa44([0x92; 32]);
        let tab_id = [0x06; 32];
        let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 2_000, 100);

        // Worker A crashes after 3 ticks; Worker B crashes immediately after 0 ticks (total silence).
        let scope_a = make_scope(payee_signer.party_id(), 100, 10, 30);
        let aid_a = tab.preview_next_allowance_id(&[0xA1; 32], &scope_a);
        let (mut payer_a, root_a) = AllowancePayer::new(tab_id, aid_a, 10, [0x93; 32]).unwrap();
        let signed_a = tab
            .grant_allowance(&mut coord_signer, [0xA1; 32], scope_a, 5, root_a, 1)
            .unwrap();

        let scope_b = make_scope(payee_signer.party_id(), 100, 10, 30);
        let aid_b = tab.preview_next_allowance_id(&[0xB1; 32], &scope_b);
        let (_crashed_payer_b, root_b) = AllowancePayer::new(tab_id, aid_b, 10, [0x94; 32]).unwrap();
        let _signed_b = tab
            .grant_allowance(&mut coord_signer, [0xB1; 32], scope_b, 5, root_b, 1)
            .unwrap();

        assert_eq!(tab.available_budget().unwrap(), 0);

        // Worker A streams 3 ticks before crashing; payee submits voucher during grace window [31..=35].
        let mut verifier_a =
            AllowancePayeeVerifier::from_signed_allowance(&signed_a, &payee_signer.party_id(), 1)
                .unwrap();
        let t3 = payer_a.issue_tick(3).unwrap();
        verifier_a
            .verify_tick(&t3, b"/v1/inference/gen", &test_tools(), 10)
            .unwrap();
        let voucher_a = verifier_a.current_voucher();
        assert_eq!(tab.settle_payee_voucher(&voucher_a, 35).unwrap(), 3);

        // Voucher after deadline (35) is rejected.
        assert_eq!(
            tab.settle_payee_voucher(&voucher_a, 36),
            Err(TabError::ClaimWindowExpired)
        );
        // Reclaim BEFORE or AT deadline (35) is rejected.
        assert_eq!(
            tab.reclaim_expired(&aid_a, 35),
            Err(TabError::ExpiryGraceNotElapsed)
        );
        assert_eq!(
            tab.reclaim_expired(&aid_b, 35),
            Err(TabError::ExpiryGraceNotElapsed)
        );

        // At era = era_ttl + claim_grace + 1 = 36, BOTH crashed workers' unspent slack is freed
        // with zero worker interaction!
        let sa = tab.reclaim_expired(&aid_a, 36).unwrap();
        assert_eq!(sa.kind, CloseKind::ExpiredReclaim);
        assert_eq!(sa.final_tick, 3);
        assert_eq!(sa.payout, 300);
        assert_eq!(sa.slack_reclaimed, 700);

        let sb = tab.reclaim_expired(&aid_b, 36).unwrap();
        assert_eq!(sb.kind, CloseKind::ExpiredReclaim);
        assert_eq!(sb.final_tick, 0);
        assert_eq!(sb.payout, 0);
        assert_eq!(sb.slack_reclaimed, 1_000);

        assert_eq!(tab.settled_spent, 300);
        assert_eq!(tab.locked_budget().unwrap(), 0);
        assert_eq!(tab.available_budget().unwrap(), 1_700);
        // Double expired-reclaim rejected.
        assert_eq!(
            tab.reclaim_expired(&aid_a, 37),
            Err(TabError::AllowanceAlreadyClosed)
        );
    }

    #[test]
    fn tab_multi_level_delegation_tree_chaining() {
        let mut root_signer = TabSigner::wots_fanout64([0xB1; 32]);
        let mut mid_signer = TabSigner::wots_fanout64([0xB2; 32]);
        let payee_signer = TabSigner::mldsa44([0xB3; 32]);

        let root_tab_id = [0x10; 32];
        let mut root_tab = Tab::new(root_tab_id, root_signer.verifier_key(), 5_000, 100);

        // Root coordinator delegates a 1,500-unit sub-Tab pinned to `/v1/` and payee_signer.
        let sub_grant = root_tab
            .grant_sub_tab(
                &mut root_signer,
                mid_signer.verifier_key(),
                1_500,
                60,
                SubTabScopeCeiling {
                    pinned_payee_id: Some(payee_signer.party_id()),
                    resource_prefix: b"/v1/".to_vec(),
                },
                1,
            )
            .unwrap();
        assert_eq!(root_tab.available_budget().unwrap(), 3_500);

        // Wire roundtrip of DSUB0001 sub-tab grant.
        let sub_wire = sub_grant.to_wire();
        assert_eq!(&sub_wire[..8], &SUBTAB_WIRE_MAGIC);
        let sub_decoded = SignedSubTabGrant::from_wire(&sub_wire).unwrap();
        assert_eq!(sub_decoded, sub_grant);

        // Mid-coordinator opens child Tab and fans out a narrower leaf allowance to sub-worker.
        let mut child_tab = Tab::from_sub_tab_grant(&sub_decoded).unwrap();
        let leaf_scope = make_scope(payee_signer.party_id(), 10, 50, 40);
        let worker_id = [0xC1; 32];
        let aid = child_tab.preview_next_allowance_id(&worker_id, &leaf_scope);
        let (_payer, pay_root) = AllowancePayer::new(child_tab.tab_id, aid, 50, [0xB4; 32]).unwrap();
        let leaf_signed = child_tab
            .grant_allowance(&mut mid_signer, worker_id, leaf_scope, 5, pay_root, 2)
            .unwrap();

        // Full 2-hop chain verifies cleanly against root principal.
        verify_delegation_chain(
            &root_signer.verifier_key(),
            &root_tab_id,
            5_000,
            100,
            &[sub_decoded.clone()],
            &leaf_signed,
        )
        .unwrap();

        // Scope escalation (wider prefix `/`) is rejected by chain verification!
        let bad_scope = AllowanceScope {
            payee_id: payee_signer.party_id(),
            resource_prefix: b"/".to_vec(),
            tool_allowlist_digest: test_tools(),
            unit_price: 10,
            max_ticks: 10,
            era_ttl: 40,
        };
        let bad_aid = child_tab.preview_next_allowance_id(&[0xC2; 32], &bad_scope);
        let (_p2, bad_root) =
            AllowancePayer::new(child_tab.tab_id, bad_aid, 10, [0xB5; 32]).unwrap();
        let escalated = child_tab
            .grant_allowance(&mut mid_signer, [0xC2; 32], bad_scope, 5, bad_root, 2)
            .unwrap();
        assert_eq!(
            verify_delegation_chain(
                &root_signer.verifier_key(),
                &root_tab_id,
                5_000,
                100,
                &[sub_decoded],
                &escalated,
            ),
            Err(TabError::DelegationChainInvalid)
        );
    }

    #[test]
    fn tab_canonical_wire_codecs_dtab0001_dalw0001_and_tamper_rejection() {
        for use_mldsa in [false, true] {
            let mut coord_signer = if use_mldsa {
                TabSigner::mldsa44([0xD1; 32])
            } else {
                TabSigner::wots_fanout64([0xD1; 32])
            };
            let mut payee_signer = if use_mldsa {
                TabSigner::wots_fanout64([0xD2; 32])
            } else {
                TabSigner::mldsa44([0xD2; 32])
            };

            let tab_id = [0xDD; 32];
            let mut tab = Tab::new(tab_id, coord_signer.verifier_key(), 4_000, 100);

            // Grant two allowances: close one early, leave one active with a submitted voucher.
            let scope1 = make_scope(payee_signer.party_id(), 10, 50, 40);
            let aid1 = tab.preview_next_allowance_id(&[0xE1; 32], &scope1);
            let (mut p1, r1) = AllowancePayer::new(tab_id, aid1, 50, [0xD3; 32]).unwrap();
            let s1 = tab
                .grant_allowance(&mut coord_signer, [0xE1; 32], scope1, 5, r1, 1)
                .unwrap();

            // DALW0001 roundtrip + tamper tests.
            let alw_wire = s1.to_wire();
            assert_eq!(&alw_wire[..8], &ALLOWANCE_WIRE_MAGIC);
            assert_eq!(SignedAllowance::from_wire(&alw_wire).unwrap(), s1);
            let mut trailing = alw_wire.clone();
            trailing.push(0x00);
            assert_eq!(SignedAllowance::from_wire(&trailing), Err(TabError::MalformedWire));
            assert_eq!(
                SignedAllowance::from_wire(&alw_wire[..alw_wire.len() - 1]),
                Err(TabError::MalformedWire)
            );
            let mut bad_magic = alw_wire.clone();
            bad_magic[7] ^= 1;
            assert_eq!(SignedAllowance::from_wire(&bad_magic), Err(TabError::MalformedWire));
            let mut flipped_sig = alw_wire.clone();
            let last = flipped_sig.len() - 1;
            flipped_sig[last] ^= 0x01;
            assert!(SignedAllowance::from_wire(&flipped_sig).is_err());

            let mut v1 = AllowancePayeeVerifier::from_signed_allowance(&s1, &payee_signer.party_id(), 1)
                .unwrap();
            let tick = p1.issue_tick(15).unwrap();
            let tick_wire = tick.to_wire();
            assert_eq!(&tick_wire[..8], &TICK_WIRE_MAGIC);
            assert_eq!(AllowanceTick::from_wire(&tick_wire).unwrap(), tick);
            v1.verify_tick(&tick, b"/v1/inference/x", &test_tools(), 2).unwrap();

            let voucher = v1.current_voucher();
            let vch_wire = voucher.to_wire();
            assert_eq!(&vch_wire[..8], &VOUCHER_WIRE_MAGIC);
            assert_eq!(PayeeVoucher::from_wire(&vch_wire).unwrap(), voucher);

            let receipt = v1.sign_early_close(&mut payee_signer).unwrap();
            let rcpt_wire = receipt.to_wire();
            assert_eq!(&rcpt_wire[..8], &EARLY_CLOSE_WIRE_MAGIC);
            assert_eq!(EarlyCloseReceipt::from_wire(&rcpt_wire).unwrap(), receipt);
            tab.reclaim_early(&receipt, 3).unwrap();

            let scope2 = make_scope(payee_signer.party_id(), 20, 40, 50);
            let aid2 = tab.preview_next_allowance_id(&[0xE2; 32], &scope2);
            let (mut p2, r2) = AllowancePayer::new(tab_id, aid2, 40, [0xD4; 32]).unwrap();
            let s2 = tab
                .grant_allowance(&mut coord_signer, [0xE2; 32], scope2, 10, r2, 3)
                .unwrap();
            let mut v2 = AllowancePayeeVerifier::from_signed_allowance(&s2, &payee_signer.party_id(), 3)
                .unwrap();
            let t2 = p2.issue_tick(7).unwrap();
            v2.verify_tick(&t2, b"/v1/inference/y", &test_tools(), 4).unwrap();
            tab.settle_payee_voucher(&v2.current_voucher(), 4).unwrap();

            // DTAB0001 roundtrip + tamper tests.
            let tab_wire = tab.to_wire();
            assert_eq!(&tab_wire[..8], &TAB_WIRE_MAGIC);
            assert_eq!(Tab::from_wire(&tab_wire).unwrap(), tab);

            let mut tab_trailing = tab_wire.clone();
            tab_trailing.push(0x42);
            assert_eq!(Tab::from_wire(&tab_trailing), Err(TabError::MalformedWire));

            // Inflating settled_spent past total_budget in serialized DTAB0001 must fail decode!
            let pk_wire_len = if use_mldsa {
                1 + 2 + MlDsaLevel::MlDsa44.params().pk_bytes
            } else {
                1 + 32
            };
            let settled_off = 8 + 32 + pk_wire_len + 8;
            let mut inflated = tab_wire.clone();
            inflated[settled_off..settled_off + 8].copy_from_slice(&3_999u64.to_le_bytes());
            assert_eq!(Tab::from_wire(&inflated), Err(TabError::InsufficientBudget));
        }
    }
}
