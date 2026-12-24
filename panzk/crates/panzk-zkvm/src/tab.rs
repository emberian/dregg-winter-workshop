#![deny(warnings)]
#![forbid(unsafe_code)]

//! Post-quantum rolling [`Tab`] and [`Allowance`] payment channels for agent swarms, settled by a
//! neutral [`TabEscrowState`] adjudicator.
//!
//! # Roles
//! - **[`Tab`]** is the payer-side *issuer*. It allocates disjoint budget intervals, signs
//!   [`SignedAllowance`]s, [`SignedSubTabGrant`]s and rolled leases. It has **no settlement
//!   authority**: it cannot pay, reclaim, or drop a voucher.
//! - **[`TabEscrowState`]** is the neutral settlement state machine (the escrow-note predicate).
//!   It holds the funds, reads time only from its consensus clock ([`TabEscrowState::advance_era`]),
//!   registers allowances permissionlessly (first registration of a budget interval wins), accepts
//!   payee vouchers and payee-signed cooperative closes for as long as an allowance is open, and
//!   only reclaims an allowance through a two-phase expiry: [`TabEscrowState::initiate_expiry_reclaim`]
//!   after `era_ttl + claim_grace`, then [`TabEscrowState::finalize_expiry_reclaim`] no earlier than
//!   `MIN_CLAIM_GRACE_ERAS` eras after the publicly visible initiation, during which the payee can
//!   still land its voucher.
//!
//! # Budget partitions (cross-payee double-spend)
//! Every allowance and sub-tab carries an escrow-committed interval
//! `[budget_offset, budget_offset + size) ⊆ [0, escrow budget)`. The escrow keeps an append-only
//! interval registry and rejects any registration that overlaps an earlier one, so the sum of all
//! registered caps never exceeds the escrow budget no matter how many sibling allowances a
//! stateless signer emits. A payee verifies the signature and interval containment offline and
//! registers (or observes the registration of) its allowance before serving one tick; two
//! principal-signed allowances with overlapping intervals are equivocation evidence that slashes
//! the escrow's `slashing_reserve` ([`TabEscrowState::slash_equivocation`]).
//!
//! # Cryptographic primitives (no Ed25519, no Poseidon2)
//! 1. **Two-level `[HKKTW26]` constant-sum `WOTS+C` hypertree ([`TabAuthorityKey`]):** a top tree
//!    of 64 one-time leaves certifies 64 subtrees of 64 one-time leaves each (4,096 signatures per
//!    32-byte `authority_pk`). Top leaf `j` only ever signs the fixed public key of subtree `j`, so
//!    re-deriving that certificate is the identical deterministic signature. Subtree slots are
//!    reserved through a durable [`WotsSlotStore`] **before** any chain node is released.
//! 2. **Stateless NIST FIPS 204 `ML-DSA-44` ([`MlDsaAuthorityKey`])** via [`dsig_mldsa`].
//! 3. **`Keccak-256` PayWord micro-stream (the shared [`dregg_tab`] core):** tick `k` reveals
//!    `H^{max_ticks - k}(pay_seed)` domain-bound to `(tab_id, payword_domain)`; payee-side
//!    verification is capped at [`TickVerifyLimits::max_step_ticks`] hashes per message. Ticks
//!    ([`TabTickFrame`], `DTIK0001`) and vouchers ([`TabTickVoucher`], `DVCH0001`) are the same
//!    bytes the inference node, the GPU worker, and the on-chain `sol_keccak256` claim consume.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use dregg_authmesh::word::{self, GrantWords};
use dregg_authmesh::{GrantScope, Meter, PrincipalId};
use dregg_tab::{CheckpointedTabPayer, TabTickVerifier, TabVoucherError};
pub use dregg_tab::{
    AllowanceId, DEFAULT_MAX_STEP_TICKS, Digest32, MAX_ALLOWANCE_TICKS, TAB_TICK_WIRE_MAGIC,
    TAB_VOUCHER_WIRE_MAGIC, TabId, TabTickFrame, TabTickVoucher, payword_iterate, payword_step,
};
use dsig_mldsa::ct::ct_eq_bytes;
use dsig_mldsa::keccak::{KeccakState4x, Shake256, cshake256_framed_32, keccak_f1600_x4};
use dsig_mldsa::wipe::{SecretBytes, volatile_fill};
use dsig_mldsa::{
    MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify,
};

// ============================================================================
// Constants & Domain Separators
// ============================================================================

/// Canonical 8-byte wire magic for serialized payer-side [`Tab`] issuer snapshots.
pub const TAB_WIRE_MAGIC: [u8; 8] = *b"DTAB0002";

/// Canonical 8-byte wire magic for serialized [`SignedAllowance`] grants.
pub const ALLOWANCE_WIRE_MAGIC: [u8; 8] = *b"DALW0002";

/// Canonical 8-byte wire magic for serialized [`EarlyCloseReceipt`]s.
pub const EARLY_CLOSE_WIRE_MAGIC: [u8; 8] = *b"DECR0002";

/// Canonical 8-byte wire magic for serialized [`SignedSubTabGrant`]s.
pub const SUBTAB_WIRE_MAGIC: [u8; 8] = *b"DSUB0002";

/// Canonical 8-byte wire magic for serialized [`TabEscrowState`] snapshots.
pub const ESCROW_WIRE_MAGIC: [u8; 8] = *b"DESC0001";

/// Height of each 64-leaf `WOTS+C` tree in the two-level hypertree.
pub const FANOUT_TREE_HEIGHT: usize = 6;

/// One-time `WOTS+C` leaves per tree (top tree and every subtree).
pub const FANOUT_SLOTS: usize = 1 << FANOUT_TREE_HEIGHT;

/// Number of subtrees certified by the top tree.
pub const FANOUT_SUBTREES: usize = FANOUT_SLOTS;

/// Total one-time message signatures available under one [`TabAuthorityKey`] (`64 * 64`).
pub const FANOUT_TOTAL_SIGNATURES: usize = FANOUT_SUBTREES * FANOUT_SLOTS;

/// Number of base-4 chains in `[HKKTW26]` constant-sum `WOTS+C` (`v = 128`, sum `192`).
pub const WOTS_C_CHAINS: usize = 128;

/// Maximum chain steps per base-4 digit (`w - 1 = 3`).
pub const WOTS_C_STEPS: u8 = 3;

/// Maximum grind trials for finding a 256-bit digest whose 128 base-4 digits sum to 192.
pub const WOTS_C_MAX_GRIND: u32 = 1 << 20;

/// Maximum byte length of a resource prefix.
pub const MAX_RESOURCE_PREFIX_LEN: usize = 256;

/// Maximum number of tool names in a tool allowlist.
pub const MAX_TOOLS: usize = 64;

/// Maximum byte length of one tool name.
pub const MAX_TOOL_NAME_LEN: usize = 64;

/// Maximum entries accepted per map while decoding snapshots from untrusted wire bytes.
pub const MAX_WIRE_ALLOWANCES: usize = 65_536;

/// Maximum sub-tab nesting depth below a root escrow.
pub const MAX_SUBTAB_DEPTH: u8 = 8;

/// Minimum post-`era_ttl` claim grace and minimum challenge window after a reclaim initiation.
pub const MIN_CLAIM_GRACE_ERAS: u64 = 1;

/// Fixed 8-byte single-block `SHAKE256` `WOTS+C` domain tags.
const TAG_WOTS_PRF: [u8; 8] = *b"DTABWPRF";
const TAG_WOTS_CHAIN: [u8; 8] = *b"DTABWCHN";
const TAG_WOTS_GRIND: [u8; 8] = *b"DTABWGRD";
const TAG_WOTS_LEAF: [u8; 8] = *b"DTABWLEF";
const TAG_WOTS_MERKLE: [u8; 8] = *b"DTABWMRK";
const TAG_WOTS_PK: [u8; 8] = *b"DTABWPK1";

/// Length-framed `cSHAKE256` domain customization tags.
const DOM_WOTS_SKSEED: &[u8] = b"QSAG.TAB.WOTSC.SKSEED/v2";
const DOM_WOTS_PKSEED: &[u8] = b"QSAG.TAB.WOTSC.PKSEED/v2";
const DOM_WOTS_SIGN_MSG: &[u8] = b"QSAG.TAB.WOTSC.SIGN/v1";
const DOM_WOTS_SUBTREE_CERT: &[u8] = b"QSAG.TAB.WOTSC.SUBTREE.CERT/v1";
const DOM_WOTS_TREE_ID: &[u8] = b"QSAG.TAB.WOTSC.TREE.ID/v1";
const DOM_MLDSA44_PARTY_ID: &[u8] = b"QSAG.TAB.MLDSA44.ID/v1";
const DOM_TAB_ID: &[u8] = b"QSAG.TAB.ESCROW.ID/v1";
const DOM_ALLOWANCE_ID: &[u8] = b"QSAG.TAB.ALLOWANCE.ID/v2";
const DOM_PAYWORD_DOMAIN: &[u8] = b"QSAG.TAB.PAYWORD.DOMAIN/v1";
const DOM_SUBTAB_ID: &[u8] = b"QSAG.TAB.SUBTAB.ID/v2";
const DOM_TOOLS_DIGEST: &[u8] = b"QSAG.TAB.TOOLS/v1";
const DOM_CEILING_DIGEST: &[u8] = b"QSAG.TAB.CEILING/v1";
const DOM_ALLOWANCE_GRANT: &[u8] = b"QSAG.TAB.GRANT.ALLOWANCE/v2";
const DOM_SUBTAB_GRANT: &[u8] = b"QSAG.TAB.GRANT.SUBTAB/v2";
const DOM_EARLY_CLOSE_PAYEE: &[u8] = b"QSAG.TAB.EARLY_CLOSE.PAYEE/v1";
const DOM_EARLY_CLOSE_WORKER: &[u8] = b"QSAG.TAB.EARLY_CLOSE.WORKER/v1";
const DOM_PROGRESS_MILESTONE: &[u8] = b"QSAG.TAB.LEASE.PROGRESS/v1";
const DOM_REVOCATION: &[u8] = b"QSAG.TAB.ESCROW.REVOKE/v1";
const DOM_SUBTAB_RELEASE: &[u8] = b"QSAG.TAB.ESCROW.SUBTAB.RELEASE/v1";

/// 32-byte canonical PQ principal, payee, or worker identifier.
pub type PartyId = [u8; 32];

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by [`Tab`], [`TabEscrowState`], PayWord streaming, PQ auth, or wire codecs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabError {
    /// Every one-time `WOTS+C` slot of the requested tree (or of every subtree) is consumed.
    AuthoritySlotsExhausted,
    /// Attempted to reuse an already-reserved one-time `WOTS+C` slot.
    SlotAlreadyUsed(u8),
    /// Requested `WOTS+C` slot or subtree index is `>= 64`.
    InvalidSlot(u8),
    /// The durable [`WotsSlotStore`] failed to persist or read a reservation.
    SlotStoreFailure,
    /// Constant-sum `WOTS+C` grinding exhausted `WOTS_C_MAX_GRIND` without finding a sum-192 digest.
    WotsGrindExhausted,
    /// Deterministic `ML-DSA-44` signing failed.
    MlDsaSignFailed,
    /// Signer verification key does not match the `Tab` / escrow principal key.
    PrincipalKeyMismatch,
    /// Scope or ceiling is malformed (zero price/ticks, oversized prefix, non-canonical tools).
    InvalidScope,
    /// Expiry ordering violated or an expiry sum overflows `u64`.
    InvalidExpiry,
    /// `claim_grace < MIN_CLAIM_GRACE_ERAS`.
    ClaimGraceTooShort,
    /// Checked `u64` arithmetic overflow while computing caps, payouts, intervals, or totals.
    BudgetOverflow,
    /// The issuer's remaining unallocated budget interval cannot hold the requested size.
    InsufficientBudget,
    /// Budget interval registered in an escrow is empty or leaves its `[0, budget)`.
    BudgetPartitionOutOfRange,
    /// Budget interval overlaps an interval already registered in the escrow.
    BudgetPartitionOverlap,
    /// Sequence counter exhausted or duplicate allowance / sub-tab identifier.
    DuplicateAllowanceId,
    /// Allowance ID is not open in the escrow.
    UnknownAllowance,
    /// Sub-tab ID is not open in the escrow.
    UnknownSubTab,
    /// The allowance is not registered in the escrow (exactly as signed).
    NotRegistered,
    /// Allowance has already been closed; replay refused.
    AllowanceAlreadyClosed,
    /// Message `tab_id` does not match the target escrow or allowance.
    TabIdMismatch,
    /// Message `allowance_id` (or PayWord domain) does not match the target allowance.
    AllowanceIdMismatch,
    /// Tick index is `0` or exceeds `scope.max_ticks`.
    TickExceedsMax,
    /// One tick message would require more than `max_step_ticks` PayWord hashes to verify.
    TickStepTooLarge,
    /// Incoming PayWord tick is `<= highest_tick` (stale or replayed tick).
    StaleOrReplayTick,
    /// PayWord preimage does not hash to the expected root or previous verified hash.
    InvalidPaywordPreimage,
    /// Allowance is expired at `era > scope.era_ttl`.
    AllowanceExpired,
    /// Consensus era supplied to the escrow moved backwards.
    ConsensusEraRegression,
    /// Expiry reclaim requested at or before `era_ttl + claim_grace` (or sub-tab expiry + grace).
    ExpiryGraceNotElapsed,
    /// Expiry reclaim already initiated for this allowance.
    ReclaimAlreadyInitiated,
    /// Expiry reclaim finalization requested without a prior initiation.
    ReclaimNotInitiated,
    /// Expiry reclaim finalization requested before the post-initiation challenge window closed.
    ChallengeWindowOpen,
    /// Cooperative close `final_tick` is below an already-settled voucher.
    FinalTickBelowClaimed,
    /// Payee verification key does not match the expected payee identity.
    PayeeKeyMismatch,
    /// Worker verification key does not match `allowance.worker_id`.
    WorkerKeyMismatch,
    /// Principal PQ signature is invalid.
    InvalidPrincipalSignature,
    /// Payee PQ signature on `EarlyCloseReceipt` is invalid.
    InvalidPayeeSignature,
    /// Optional worker ack PQ signature on `EarlyCloseReceipt` is invalid.
    InvalidWorkerSignature,
    /// Request does not satisfy the allowance's resource / tool caveats.
    ScopeCaveatDenied,
    /// Sub-tab or delegation chain violates monotone budget, expiry, or scope attenuation.
    DelegationChainInvalid,
    /// An identifier on the delegation chain is in the revocation set.
    Revoked,
    /// Rolling-lease progress milestone is missing, mis-bound, non-independent, or rejected.
    ProgressCheckpointInvalid,
    /// The previous lease has already been rolled once.
    LeaseAlreadyRolled,
    /// Rolling-lease request violates its [`RollingLeasePolicy`].
    LeasePolicyViolation,
    /// Sub-tab still has open allowances or open nested sub-tabs.
    SubTabNotQuiescent,
    /// Equivocation evidence is not two distinct overlapping principal-signed allowances.
    EquivocationEvidenceInvalid,
    /// Canonical binary wire encoding is malformed, truncated, has trailing bytes, or violates invariants.
    MalformedWire,
    /// A local silo spend would exceed the silo's slice cap.
    SiloSliceExceeded,
    /// No open slice for this silo in the partitioned counter book.
    UnknownSilo,
    /// The silo already holds (or held) a slice of this book.
    DuplicateSilo,
    /// A silo settlement claims more than the slice cap.
    SettlementExceedsCap,
}

impl From<TabVoucherError> for TabError {
    fn from(e: TabVoucherError) -> Self {
        match e {
            TabVoucherError::InvalidConfig => Self::InvalidScope,
            TabVoucherError::BudgetOverflow => Self::BudgetOverflow,
            TabVoucherError::MalformedWire | TabVoucherError::MerklePathRequired => Self::MalformedWire,
            TabVoucherError::TabIdMismatch => Self::TabIdMismatch,
            TabVoucherError::AllowanceIdMismatch => Self::AllowanceIdMismatch,
            TabVoucherError::TickExceedsMax => Self::TickExceedsMax,
            TabVoucherError::StaleOrReplayTick => Self::StaleOrReplayTick,
            TabVoucherError::TickStepTooLarge => Self::TickStepTooLarge,
            TabVoucherError::InvalidPaywordPreimage => Self::InvalidPaywordPreimage,
            TabVoucherError::AlreadyClosed => Self::AllowanceAlreadyClosed,
        }
    }
}

impl fmt::Display for TabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

// ============================================================================
// Low-Level 4-Way SIMD SHAKE256 Helpers
// ============================================================================

#[inline]
fn bytes32_to_u64x4(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| {
        let mut w = [0u8; 8];
        w.copy_from_slice(&bytes[8 * i..8 * i + 8]);
        u64::from_le_bytes(w)
    })
}

#[inline]
fn u64x4_to_bytes32(words: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, w) in words.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Canonical 32-byte digest of a tool allowlist (sorts and deduplicates tool names).
pub fn tool_allowlist_digest(tools: &[&[u8]]) -> Digest32 {
    let mut sorted: Vec<&[u8]> = tools.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    cshake256_framed_32(DOM_TOOLS_DIGEST, &sorted)
}

/// Sort, deduplicate and bound-check a tool allowlist into canonical owned form.
pub fn canonical_tool_allowlist(tools: &[&[u8]]) -> Result<Vec<Vec<u8>>, TabError> {
    let mut sorted: Vec<&[u8]> = tools.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let out: Vec<Vec<u8>> = sorted.into_iter().map(<[u8]>::to_vec).collect();
    validate_tool_list(&out)?;
    Ok(out)
}

fn validate_tool_list(tools: &[Vec<u8>]) -> Result<(), TabError> {
    if tools.len() > MAX_TOOLS {
        return Err(TabError::InvalidScope);
    }
    for (i, t) in tools.iter().enumerate() {
        if t.is_empty() || t.len() > MAX_TOOL_NAME_LEN {
            return Err(TabError::InvalidScope);
        }
        if i > 0 && tools[i - 1] >= *t {
            return Err(TabError::InvalidScope);
        }
    }
    Ok(())
}

fn tool_list_digest(tools: &[Vec<u8>]) -> Digest32 {
    let frames: Vec<&[u8]> = tools.iter().map(Vec::as_slice).collect();
    cshake256_framed_32(DOM_TOOLS_DIGEST, &frames)
}

/// `child ⊆ parent` for canonical (strictly increasing) tool lists.
fn sorted_subset(child: &[Vec<u8>], parent: &[Vec<u8>]) -> bool {
    child.iter().all(|t| parent.binary_search(t).is_ok())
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

/// Bind `pk_seed` and a 64-leaf Merkle root into one compact 32-byte tree public key.
#[inline]
fn wots_tree_pk(pk_seed: &[u8; 32], merkle_root: &[u8; 32]) -> [u8; 32] {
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

/// Fixed message signed by top-tree leaf `subtree` to certify subtree public key `subtree_pk`.
#[inline]
fn subtree_cert_digest(subtree: u8, subtree_pk: &Digest32) -> Digest32 {
    cshake256_framed_32(DOM_WOTS_SUBTREE_CERT, &[&[subtree], subtree_pk])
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
            volatile_fill(w, 0);
        }
        for w in &mut saved {
            volatile_fill(w, 0);
        }
    }

    volatile_fill(&mut sk_w, 0);
    out
}

/// The 128 base-4 digits of a `WOTS+C` digest, most significant pair of each byte first.
fn wotsc256_digits(digest: &[u8; 32]) -> [u8; 128] {
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Whether those digits sum to the constant 192.
fn wotsc256_sum_is_target(digest: &[u8; 32]) -> bool {
    wotsc256_digits(digest).iter().map(|&d| u32::from(d)).sum::<u32>() == 192
}

/// Grind the smallest `ctr < WOTS_C_MAX_GRIND` whose 256-bit `SHAKE256` digest passes
/// `wotsc256_sum_is_target` (sum of 128 base-4 digits == 192).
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
            if wotsc256_sum_is_target(&h) {
                return Ok((c, wotsc256_digits(&h)));
            }
        }
        ctr = ctr.saturating_add(4);
    }
    Err(TabError::WotsGrindExhausted)
}

/// Build all 7 levels (`64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1`) of a 64-leaf Merkle tree.
fn wots_build_merkle_tree(pk_seed: &[u8; 32], leaves: &[[u8; 32]; FANOUT_SLOTS]) -> Vec<Vec<[u8; 32]>> {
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
// Durable One-Time Slot Reservation
// ============================================================================

/// Durable reservation ledger for one-time `WOTS+C` slots, keyed by a 32-byte tree identifier.
///
/// Every implementation must make a reservation durable **before** returning it: a slot that
/// was returned once must never be returned again, across crashes, restarts, `fork()`, or
/// concurrent processes sharing the same store. [`TabAuthorityKey`] reserves through this trait
/// before it releases any chain node.
pub trait WotsSlotStore: Send {
    /// Durably reserve and return the lowest unreserved slot (`0..64`) of `tree_id`, or
    /// [`TabError::AuthoritySlotsExhausted`] if all 64 are reserved.
    fn reserve_next_slot(&mut self, tree_id: &Digest32) -> Result<u8, TabError>;
    /// Durably reserve an explicit `slot` of `tree_id`.
    fn reserve_slot(&mut self, tree_id: &Digest32, slot: u8) -> Result<(), TabError>;
    /// Bitmap of reserved slots of `tree_id` (bit `s` set iff slot `s` is reserved).
    fn used_slots(&self, tree_id: &Digest32) -> Result<u64, TabError>;
}

/// Volatile in-memory slot store for unit tests. It forgets every reservation when dropped, so it
/// must never back a long-lived signing identity.
#[cfg(test)]
#[derive(Debug, Default)]
pub struct InMemorySlotStore {
    trees: BTreeMap<Digest32, u64>,
}

#[cfg(test)]
impl WotsSlotStore for InMemorySlotStore {
    fn reserve_next_slot(&mut self, tree_id: &Digest32) -> Result<u8, TabError> {
        let used = self.trees.entry(*tree_id).or_insert(0);
        let slot = used.trailing_ones();
        if slot >= FANOUT_SLOTS as u32 {
            return Err(TabError::AuthoritySlotsExhausted);
        }
        *used |= 1u64 << slot;
        Ok(slot as u8)
    }

    fn reserve_slot(&mut self, tree_id: &Digest32, slot: u8) -> Result<(), TabError> {
        if usize::from(slot) >= FANOUT_SLOTS {
            return Err(TabError::InvalidSlot(slot));
        }
        let used = self.trees.entry(*tree_id).or_insert(0);
        let bit = 1u64 << u32::from(slot);
        if (*used & bit) != 0 {
            return Err(TabError::SlotAlreadyUsed(slot));
        }
        *used |= bit;
        Ok(())
    }

    fn used_slots(&self, tree_id: &Digest32) -> Result<u64, TabError> {
        Ok(self.trees.get(tree_id).copied().unwrap_or(0))
    }
}

/// Crash- and process-safe file-backed slot store.
///
/// Each reservation is one file `<dir>/<hex(tree_id)>/slot-NN` created with exclusive
/// `create_new` (`O_EXCL`), then `fsync`ed together with its directory before the slot is
/// returned. Two processes racing for one slot cannot both create the file, and a reservation
/// that was returned survives power loss.
#[derive(Debug, Clone)]
pub struct FileSlotStore {
    dir: std::path::PathBuf,
}

impl FileSlotStore {
    /// Open (creating if needed) a slot-store directory.
    pub fn open(dir: impl Into<std::path::PathBuf>) -> Result<Self, TabError> {
        let dir = dir.into();
        std::fs::create_dir_all(&dir).map_err(|_| TabError::SlotStoreFailure)?;
        Ok(Self { dir })
    }

    fn tree_dir(&self, tree_id: &Digest32) -> std::path::PathBuf {
        let mut name = std::string::String::with_capacity(64);
        for b in tree_id {
            name.push(char::from(b"0123456789abcdef"[usize::from(b >> 4)]));
            name.push(char::from(b"0123456789abcdef"[usize::from(b & 0xF)]));
        }
        self.dir.join(name)
    }

    fn sync_dir(path: &std::path::Path) -> Result<(), TabError> {
        std::fs::File::open(path)
            .and_then(|d| d.sync_all())
            .map_err(|_| TabError::SlotStoreFailure)
    }
}

impl WotsSlotStore for FileSlotStore {
    fn reserve_next_slot(&mut self, tree_id: &Digest32) -> Result<u8, TabError> {
        // Skip persisted slots without syncing the parent for each one. The bitmap
        // is only a hint. Exclusive creation still decides every contested slot.
        let mut used = self.used_slots(tree_id)?;
        loop {
            let slot = used.trailing_ones() as u8;
            if usize::from(slot) >= FANOUT_SLOTS {
                return Err(TabError::AuthoritySlotsExhausted);
            }
            match self.reserve_slot(tree_id, slot) {
                Ok(()) => return Ok(slot),
                Err(TabError::SlotAlreadyUsed(_)) => used |= 1u64 << slot,
                Err(e) => return Err(e),
            }
        }
    }

    fn reserve_slot(&mut self, tree_id: &Digest32, slot: u8) -> Result<(), TabError> {
        use std::io::Write;
        if usize::from(slot) >= FANOUT_SLOTS {
            return Err(TabError::InvalidSlot(slot));
        }
        let tree_dir = self.tree_dir(tree_id);
        std::fs::create_dir_all(&tree_dir).map_err(|_| TabError::SlotStoreFailure)?;
        Self::sync_dir(&self.dir)?;
        let path = tree_dir.join(std::format!("slot-{slot:02}"));
        let mut file = match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                return Err(TabError::SlotAlreadyUsed(slot));
            }
            Err(_) => return Err(TabError::SlotStoreFailure),
        };
        file.write_all(&[slot])
            .and_then(|()| file.sync_all())
            .map_err(|_| TabError::SlotStoreFailure)?;
        Self::sync_dir(&tree_dir)
    }

    fn used_slots(&self, tree_id: &Digest32) -> Result<u64, TabError> {
        let entries = match std::fs::read_dir(self.tree_dir(tree_id)) {
            Ok(e) => e,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(0),
            Err(_) => return Err(TabError::SlotStoreFailure),
        };
        let mut used = 0u64;
        for entry in entries {
            let entry = entry.map_err(|_| TabError::SlotStoreFailure)?;
            let name = entry.file_name();
            let Some(idx) = name.to_str().and_then(|s| s.strip_prefix("slot-")) else {
                continue;
            };
            let slot: u8 = idx.parse().map_err(|_| TabError::SlotStoreFailure)?;
            if usize::from(slot) >= FANOUT_SLOTS {
                return Err(TabError::SlotStoreFailure);
            }
            used |= 1u64 << u32::from(slot);
        }
        Ok(used)
    }
}

// ============================================================================
// Post-Quantum Authentication: WOTS+C Hypertree & ML-DSA-44
// ============================================================================

/// Post-quantum signature scheme tag (`1` = `WOTS+C` 64x64 hypertree, `2` = FIPS 204 `ML-DSA-44`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PqScheme {
    /// Two-level pure-`SHAKE256` `[HKKTW26]` constant-sum `WOTS+C` hypertree (64 x 64 leaves).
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

/// Public verification key for a post-quantum principal, payee, worker, or progress verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqVerifierKey {
    /// Top-tree public key of a `WOTS+C` hypertree.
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

    /// Canonical 32-byte [`PartyId`].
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

/// One-time `WOTS+C` signature opened at `slot in 0..64` of one tree with its Merkle path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsLeafSig {
    /// Leaf index (`0..64`).
    pub slot: u8,
    /// Public per-tree salt bound into the tree public key.
    pub pk_seed: Digest32,
    /// Grind counter producing a 256-bit digest with constant base-4 digit sum `192`.
    pub grind_counter: u32,
    /// 128 revealed `WOTS+C` chain nodes.
    pub chains: Box<[[u8; 32]; WOTS_C_CHAINS]>,
    /// Bottom-up 6-level Merkle authentication path.
    pub auth_path: [[u8; 32]; FANOUT_TREE_HEIGHT],
}

/// Hypertree signature: top leaf `subtree` certifies `subtree_pk`; `leaf` signs the message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsFanoutSig {
    /// Subtree index (`0..64`), equal to `subtree_cert.slot`.
    pub subtree: u8,
    /// Public key of the signing subtree.
    pub subtree_pk: Digest32,
    /// Top-tree one-time signature over [`subtree_cert_digest`]`(subtree, subtree_pk)`.
    pub subtree_cert: WotsLeafSig,
    /// Subtree one-time signature over the message.
    pub leaf: WotsLeafSig,
}

/// Post-quantum signature produced by [`TabAuthorityKey`] or [`MlDsaAuthorityKey`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PqSignature {
    WotsFanout64(WotsFanoutSig),
    MlDsa44(Vec<u8>),
}

/// Verify one [`WotsLeafSig`] against a 32-byte tree public key.
fn verify_wots_leaf(tree_pk: &Digest32, domain: &[u8], msg_digest: &Digest32, sig: &WotsLeafSig) -> bool {
    if usize::from(sig.slot) >= FANOUT_SLOTS {
        return false;
    }
    let sign_digest = wots_signing_digest(domain, msg_digest);
    let c = sig.grind_counter.to_le_bytes();
    let meta_grind = [sig.slot, 0, 0, 0, c[0], c[1], c[2], c[3]];
    let grind_hash = shake256_block80_scalar(TAG_WOTS_GRIND, &sig.pk_seed, meta_grind, &sign_digest);
    if !wotsc256_sum_is_target(&grind_hash) {
        return false;
    }
    let digits = wotsc256_digits(&grind_hash);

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

    let recovered_pk = wots_tree_pk(&sig.pk_seed, &cur);
    ct_eq_bytes(&recovered_pk, tree_pk)
}

/// Verify a [`WotsFanoutSig`] hypertree signature against a 32-byte `authority_pk`.
pub fn verify_wots_fanout64(
    authority_pk: &Digest32,
    domain: &[u8],
    msg_digest: &Digest32,
    sig: &WotsFanoutSig,
) -> bool {
    if usize::from(sig.subtree) >= FANOUT_SUBTREES || sig.subtree_cert.slot != sig.subtree {
        return false;
    }
    let cert_msg = subtree_cert_digest(sig.subtree, &sig.subtree_pk);
    verify_wots_leaf(authority_pk, DOM_WOTS_SUBTREE_CERT, &cert_msg, &sig.subtree_cert)
        && verify_wots_leaf(&sig.subtree_pk, domain, msg_digest, &sig.leaf)
}

/// One 64-leaf `WOTS+C` tree with secret seed (volatile-zeroized on drop).
struct WotsTree {
    sk_seed: SecretBytes<32>,
    pk_seed: Digest32,
    merkle_levels: Vec<Vec<[u8; 32]>>,
    pk: Digest32,
}

impl WotsTree {
    /// Derive tree `(level, index)` from `master_seed` (`level 0` = top tree, `level 1` = subtree).
    fn derive(master_seed: &[u8; 32], level: u8, index: u8) -> Self {
        let label = [level, index];
        let sk_seed = SecretBytes::new(cshake256_framed_32(DOM_WOTS_SKSEED, &[master_seed, &label]));
        let pk_seed = cshake256_framed_32(DOM_WOTS_PKSEED, &[master_seed, &label]);
        let all_end = [WOTS_C_STEPS; WOTS_C_CHAINS];
        let mut leaves = [[0u8; 32]; FANOUT_SLOTS];
        for (slot, leaf) in leaves.iter_mut().enumerate() {
            let endpoints = wots_eval_slot_chains(&sk_seed.0, &pk_seed, slot as u8, &all_end);
            *leaf = wots_leaf_hash(&pk_seed, slot as u8, &endpoints);
        }
        let merkle_levels = wots_build_merkle_tree(&pk_seed, &leaves);
        let pk = wots_tree_pk(&pk_seed, &merkle_levels[FANOUT_TREE_HEIGHT][0]);
        Self {
            sk_seed,
            pk_seed,
            merkle_levels,
            pk,
        }
    }

    /// Sign at `slot`. Callers must have durably reserved `slot` (or, for the top tree, sign only
    /// the fixed certificate message of subtree `slot`, which re-derives an identical signature).
    fn sign_at(&self, slot: u8, domain: &[u8], msg_digest: &Digest32) -> Result<WotsLeafSig, TabError> {
        if usize::from(slot) >= FANOUT_SLOTS {
            return Err(TabError::InvalidSlot(slot));
        }
        let sign_digest = wots_signing_digest(domain, msg_digest);
        let (grind_counter, digits) = wots_grind_digits(&self.pk_seed, slot, &sign_digest)?;
        let chains = wots_eval_slot_chains(&self.sk_seed.0, &self.pk_seed, slot, &digits);
        let auth_path: [[u8; 32]; FANOUT_TREE_HEIGHT] = core::array::from_fn(|h| {
            let sib_idx = (usize::from(slot) >> h) ^ 1;
            self.merkle_levels[h][sib_idx]
        });
        Ok(WotsLeafSig {
            slot,
            pk_seed: self.pk_seed,
            grind_counter,
            chains,
            auth_path,
        })
    }
}

/// Two-level `[HKKTW26]` constant-sum `WOTS+C` hypertree signer (4,096 one-time signatures).
///
/// Deliberately non-`Clone`. Message slots are reserved through the owned durable
/// [`WotsSlotStore`] (keyed by [`Self::subtree_id`]) before any chain node is computed, so a
/// restart or a second process sharing the store can never re-sign a slot. When subtree `j` is
/// exhausted the key rotates to subtree `j + 1` under the same `authority_pk`.
pub struct TabAuthorityKey {
    master_seed: SecretBytes<32>,
    top: WotsTree,
    subtrees: BTreeMap<u8, WotsTree>,
    store: Box<dyn WotsSlotStore>,
}

impl fmt::Debug for TabAuthorityKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TabAuthorityKey")
            .field("authority_pk", &self.top.pk)
            .field("master_seed", &"[REDACTED]")
            .finish()
    }
}

impl TabAuthorityKey {
    /// Derive the top tree from `master_seed` and attach a durable slot store.
    pub fn from_seed(master_seed: [u8; 32], store: Box<dyn WotsSlotStore>) -> Self {
        let mut seed = SecretBytes::new(master_seed);
        let top = WotsTree::derive(&seed.0, 0, 0);
        let kept = SecretBytes::new(seed.0);
        volatile_fill(&mut seed.0, 0);
        Self {
            master_seed: kept,
            top,
            subtrees: BTreeMap::new(),
            store,
        }
    }

    /// Compact 32-byte authority public key (top-tree public key).
    #[inline]
    pub fn authority_pk(&self) -> Digest32 {
        self.top.pk
    }

    /// Verification key corresponding to this authority key.
    #[inline]
    pub fn verifier_key(&self) -> PqVerifierKey {
        PqVerifierKey::WotsFanout64 {
            authority_pk: self.top.pk,
        }
    }

    /// Slot-store key of subtree `subtree` under this authority.
    pub fn subtree_id(&self, subtree: u8) -> Digest32 {
        cshake256_framed_32(DOM_WOTS_TREE_ID, &[&self.top.pk, &[subtree]])
    }

    /// Reserved-slot bitmap of subtree `subtree` as recorded by the durable store.
    pub fn used_slots(&self, subtree: u8) -> Result<u64, TabError> {
        self.store.used_slots(&self.subtree_id(subtree))
    }

    /// Remaining unreserved one-time message signatures across all 64 subtrees.
    pub fn remaining_signatures(&self) -> Result<u32, TabError> {
        let mut total = 0u32;
        for j in 0..FANOUT_SUBTREES as u8 {
            total += self.used_slots(j)?.count_zeros();
        }
        Ok(total)
    }

    /// Release the durable slot store (e.g. to hand it to a restarted signer).
    pub fn into_slot_store(self) -> Box<dyn WotsSlotStore> {
        self.store
    }

    fn subtree(&mut self, j: u8) -> &WotsTree {
        let seed = &self.master_seed.0;
        self.subtrees
            .entry(j)
            .or_insert_with(|| WotsTree::derive(seed, 1, j))
    }

    fn sign_reserved(
        &mut self,
        j: u8,
        slot: u8,
        domain: &[u8],
        msg_digest: &Digest32,
    ) -> Result<WotsFanoutSig, TabError> {
        let (subtree_pk, leaf) = {
            let tree = self.subtree(j);
            (tree.pk, tree.sign_at(slot, domain, msg_digest)?)
        };
        let cert_msg = subtree_cert_digest(j, &subtree_pk);
        let subtree_cert = self.top.sign_at(j, DOM_WOTS_SUBTREE_CERT, &cert_msg)?;
        Ok(WotsFanoutSig {
            subtree: j,
            subtree_pk,
            subtree_cert,
            leaf,
        })
    }

    /// Durably reserve the lowest free slot of the lowest non-exhausted subtree, then sign.
    pub fn sign_next_slot(&mut self, domain: &[u8], msg_digest: &Digest32) -> Result<WotsFanoutSig, TabError> {
        for j in 0..FANOUT_SUBTREES as u8 {
            let tree_id = self.subtree_id(j);
            match self.store.reserve_next_slot(&tree_id) {
                Ok(slot) => return self.sign_reserved(j, slot, domain, msg_digest),
                Err(TabError::AuthoritySlotsExhausted) => continue,
                Err(e) => return Err(e),
            }
        }
        Err(TabError::AuthoritySlotsExhausted)
    }

    /// Durably reserve explicit `(subtree, slot)`, then sign. Rejects reserved slots.
    pub fn sign_slot(
        &mut self,
        subtree: u8,
        slot: u8,
        domain: &[u8],
        msg_digest: &Digest32,
    ) -> Result<WotsFanoutSig, TabError> {
        if usize::from(subtree) >= FANOUT_SUBTREES {
            return Err(TabError::InvalidSlot(subtree));
        }
        if usize::from(slot) >= FANOUT_SLOTS {
            return Err(TabError::InvalidSlot(slot));
        }
        let tree_id = self.subtree_id(subtree);
        self.store.reserve_slot(&tree_id, slot)?;
        self.sign_reserved(subtree, slot, domain, msg_digest)
    }
}

/// Stateless NIST FIPS 204 `ML-DSA-44` signer (zero signing state, unbounded fan-out).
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
        volatile_fill(&mut seed_buf.0, 0);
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

    /// The `ML-DSA-44` signature of `message` itself, of any length, under the context string
    /// `ctx`: the form an Authmesh principal's tag takes.
    pub fn sign_message(&self, ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, TabError> {
        ml_dsa_sign_deterministic(&self.signing_key, message, ctx).ok_or(TabError::MlDsaSignFailed)
    }
}

/// Unified post-quantum signer.
#[derive(Debug)]
pub enum TabSigner {
    WotsFanout64(TabAuthorityKey),
    MlDsa44(MlDsaAuthorityKey),
}

impl TabSigner {
    /// `WOTS+C` hypertree signer backed by a durable slot store.
    pub fn wots_fanout64(master_seed: [u8; 32], store: Box<dyn WotsSlotStore>) -> Self {
        Self::WotsFanout64(TabAuthorityKey::from_seed(master_seed, store))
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
            Self::WotsFanout64(k) => Ok(PqSignature::WotsFanout64(k.sign_next_slot(domain, msg_digest)?)),
            Self::MlDsa44(k) => Ok(PqSignature::MlDsa44(k.sign(domain, msg_digest)?)),
        }
    }
}

// ============================================================================
// Monotone Scope Caveats & Sub-Tab Ceilings
// ============================================================================

/// One concrete API call a payee is about to serve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequestContext<'a> {
    /// Requested resource path.
    pub resource: &'a [u8],
    /// Exact tool being invoked.
    pub tool_name: &'a [u8],
}

/// Monotone scope caveats bound into every [`Allowance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowanceScope {
    /// Exact payee identity.
    pub payee_id: PartyId,
    /// Allowed resource prefix.
    pub resource_prefix: Vec<u8>,
    /// Canonical (strictly increasing) tool allowlist; the call's tool must be a member.
    pub tool_allowlist: Vec<Vec<u8>>,
    /// Price per PayWord tick (`> 0`).
    pub unit_price: u64,
    /// Maximum ticks streamable under this allowance (`1..=MAX_ALLOWANCE_TICKS`).
    pub max_ticks: u32,
    /// Last era in which ticks may be served.
    pub era_ttl: u64,
}

impl AllowanceScope {
    /// Build a scope, canonicalizing the tool allowlist.
    pub fn new(
        payee_id: PartyId,
        resource_prefix: &[u8],
        tools: &[&[u8]],
        unit_price: u64,
        max_ticks: u32,
        era_ttl: u64,
    ) -> Result<Self, TabError> {
        let scope = Self {
            payee_id,
            resource_prefix: resource_prefix.to_vec(),
            tool_allowlist: canonical_tool_allowlist(tools)?,
            unit_price,
            max_ticks,
            era_ttl,
        };
        scope.cap_amount()?;
        Ok(scope)
    }

    /// Validate scope invariants and return `cap_amount = unit_price * max_ticks` (checked `u64`).
    pub fn cap_amount(&self) -> Result<u64, TabError> {
        if self.unit_price == 0
            || self.max_ticks == 0
            || self.max_ticks > MAX_ALLOWANCE_TICKS
            || self.resource_prefix.len() > MAX_RESOURCE_PREFIX_LEN
        {
            return Err(TabError::InvalidScope);
        }
        validate_tool_list(&self.tool_allowlist)?;
        self.unit_price
            .checked_mul(u64::from(self.max_ticks))
            .ok_or(TabError::BudgetOverflow)
    }

    /// Canonical digest of the tool allowlist.
    pub fn tool_digest(&self) -> Digest32 {
        tool_list_digest(&self.tool_allowlist)
    }

    /// Whether `self` stays inside `ceiling` (payee pin, prefix narrowing, tool subset, price cap).
    pub fn is_attenuation_of(&self, ceiling: &SubTabScopeCeiling) -> bool {
        if self.cap_amount().is_err() || ceiling.validate().is_err() {
            return false;
        }
        if let Some(pin) = &ceiling.pinned_payee_id
            && !ct_eq_bytes(pin, &self.payee_id)
        {
            return false;
        }
        if let Some(tools) = &ceiling.tool_allowlist
            && !sorted_subset(&self.tool_allowlist, tools)
        {
            return false;
        }
        self.resource_prefix.starts_with(&ceiling.resource_prefix)
            && self.unit_price <= ceiling.max_unit_price
    }

    /// Check one concrete call against every caveat, for the payee identity the verifier expects.
    pub fn allows_request(
        &self,
        expected_payee_id: &PartyId,
        request: &RequestContext<'_>,
        era_now: u64,
    ) -> Result<(), TabError> {
        if !word::live(era_now, self.era_ttl) {
            return Err(TabError::AllowanceExpired);
        }
        if !ct_eq_bytes(&self.payee_id, expected_payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        if !request.resource.starts_with(&self.resource_prefix)
            || self
                .tool_allowlist
                .binary_search_by(|t| t.as_slice().cmp(request.tool_name))
                .is_err()
        {
            return Err(TabError::ScopeCaveatDenied);
        }
        Ok(())
    }
}

/// Monotone scope ceiling carried by a sub-tab and enforced on every descendant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabScopeCeiling {
    /// If `Some(id)`, every descendant allowance must bind `payee_id == id`.
    pub pinned_payee_id: Option<PartyId>,
    /// Every descendant resource prefix must start with this prefix.
    pub resource_prefix: Vec<u8>,
    /// If `Some(tools)`, every descendant tool allowlist must be a subset of `tools`.
    pub tool_allowlist: Option<Vec<Vec<u8>>>,
    /// Every descendant `unit_price` must be at most this value.
    pub max_unit_price: u64,
}

impl SubTabScopeCeiling {
    /// The root ceiling: no pin, empty prefix, any tool, any price.
    pub fn unrestricted() -> Self {
        Self {
            pinned_payee_id: None,
            resource_prefix: Vec::new(),
            tool_allowlist: None,
            max_unit_price: u64::MAX,
        }
    }

    pub fn validate(&self) -> Result<(), TabError> {
        if self.resource_prefix.len() > MAX_RESOURCE_PREFIX_LEN {
            return Err(TabError::InvalidScope);
        }
        if let Some(tools) = &self.tool_allowlist {
            validate_tool_list(tools)?;
        }
        Ok(())
    }

    /// Whether `self` is equal to or narrower than `parent` in every component.
    pub fn is_attenuation_of(&self, parent: &Self) -> bool {
        if self.validate().is_err() || parent.validate().is_err() {
            return false;
        }
        let pin_ok = match (&parent.pinned_payee_id, &self.pinned_payee_id) {
            (None, _) => true,
            (Some(p), Some(c)) => ct_eq_bytes(p, c),
            (Some(_), None) => false,
        };
        let tools_ok = match (&parent.tool_allowlist, &self.tool_allowlist) {
            (None, _) => true,
            (Some(p), Some(c)) => sorted_subset(c, p),
            (Some(_), None) => false,
        };
        pin_ok
            && tools_ok
            && self.resource_prefix.starts_with(&parent.resource_prefix)
            && self.max_unit_price <= parent.max_unit_price
    }

    /// Canonical digest of every ceiling component.
    pub fn digest(&self) -> Digest32 {
        let has_pin = [u8::from(self.pinned_payee_id.is_some())];
        let pin = self.pinned_payee_id.unwrap_or([0u8; 32]);
        let has_tools = [u8::from(self.tool_allowlist.is_some())];
        let tools = self
            .tool_allowlist
            .as_deref()
            .map(tool_list_digest)
            .unwrap_or([0u8; 32]);
        cshake256_framed_32(
            DOM_CEILING_DIGEST,
            &[
                &has_pin,
                &pin,
                &self.resource_prefix,
                &has_tools,
                &tools,
                &self.max_unit_price.to_le_bytes(),
            ],
        )
    }
}

// ============================================================================
// Escrow Terms, Identifiers & Revocation
// ============================================================================

/// Opening terms of a root escrow; [`Self::tab_id`] is the deterministic escrow identifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TabEscrowTerms {
    pub principal_vk: PqVerifierKey,
    pub escrow_nonce: Digest32,
    pub total_budget: u64,
    pub slashing_reserve: u64,
    pub open_era: u64,
    pub era_expiry: u64,
}

impl TabEscrowTerms {
    #[inline]
    pub fn tab_id(&self) -> TabId {
        derive_tab_id(
            &self.principal_vk,
            &self.escrow_nonce,
            self.total_budget,
            self.slashing_reserve,
            self.open_era,
            self.era_expiry,
        )
    }
}

/// Deterministic root escrow identifier binding every opening term.
pub fn derive_tab_id(
    principal_vk: &PqVerifierKey,
    escrow_nonce: &Digest32,
    total_budget: u64,
    slashing_reserve: u64,
    open_era: u64,
    era_expiry: u64,
) -> TabId {
    cshake256_framed_32(
        DOM_TAB_ID,
        &[
            &principal_vk.party_id(),
            escrow_nonce,
            &total_budget.to_le_bytes(),
            &slashing_reserve.to_le_bytes(),
            &open_era.to_le_bytes(),
            &era_expiry.to_le_bytes(),
        ],
    )
}

/// PayWord chain domain of an allowance. It binds every field fixed before the worker chooses
/// `pay_seed`, so the worker can compute `pay_root` before the allowance identifier exists.
pub fn derive_payword_domain(
    tab_id: &TabId,
    principal_id: &PartyId,
    seq: u64,
    worker_id: &PartyId,
    payee_id: &PartyId,
    budget_offset: u64,
    lease_epoch: u64,
) -> Digest32 {
    cshake256_framed_32(
        DOM_PAYWORD_DOMAIN,
        &[
            tab_id,
            principal_id,
            &seq.to_le_bytes(),
            worker_id,
            payee_id,
            &budget_offset.to_le_bytes(),
            &lease_epoch.to_le_bytes(),
        ],
    )
}

fn allowance_digest(domain: &[u8], a: &Allowance, id: Option<&AllowanceId>) -> Digest32 {
    let tools = a.scope.tool_digest();
    let unit_price = a.scope.unit_price.to_le_bytes();
    let max_ticks = a.scope.max_ticks.to_le_bytes();
    let era_ttl = a.scope.era_ttl.to_le_bytes();
    let cap = a.cap_amount.to_le_bytes();
    let grace = a.claim_grace.to_le_bytes();
    let seq = a.seq.to_le_bytes();
    let offset = a.budget_offset.to_le_bytes();
    let epoch = a.lease_epoch.to_le_bytes();
    let mut frames: Vec<&[u8]> = Vec::with_capacity(16);
    if let Some(id) = id {
        frames.push(id);
    }
    frames.extend_from_slice(&[
        &a.tab_id,
        &a.principal_id,
        &a.worker_id,
        &a.scope.payee_id,
        &a.scope.resource_prefix,
        &tools,
        &unit_price,
        &max_ticks,
        &era_ttl,
        &cap,
        &grace,
        &a.pay_root,
        &seq,
        &offset,
        &epoch,
    ]);
    cshake256_framed_32(domain, &frames)
}

/// Deterministic [`AllowanceId`] binding every field of `allowance` except `allowance_id` itself:
/// `(tab_id, principal_id, worker_id, payee_id, resource_prefix, tools, unit_price, max_ticks,
/// era_ttl, cap_amount, claim_grace, pay_root, seq, budget_offset, lease_epoch)`.
pub fn derive_allowance_id(allowance: &Allowance) -> AllowanceId {
    allowance_digest(DOM_ALLOWANCE_ID, allowance, None)
}

fn subtab_digest(domain: &[u8], g: &SubTabGrant, id: Option<&TabId>) -> Digest32 {
    let child = g.child_principal_vk.party_id();
    let ceiling = g.scope_ceiling.digest();
    let budget = g.budget.to_le_bytes();
    let offset = g.budget_offset.to_le_bytes();
    let expiry = g.era_expiry.to_le_bytes();
    let grace = g.claim_grace.to_le_bytes();
    let seq = g.seq.to_le_bytes();
    let mut frames: Vec<&[u8]> = Vec::with_capacity(10);
    if let Some(id) = id {
        frames.push(id);
    }
    frames.extend_from_slice(&[
        &g.parent_tab_id,
        &g.parent_principal_id,
        &child,
        &budget,
        &offset,
        &expiry,
        &grace,
        &ceiling,
        &seq,
    ]);
    cshake256_framed_32(domain, &frames)
}

/// Deterministic child [`TabId`] binding every field of `grant` except `child_tab_id` itself.
pub fn derive_sub_tab_id(grant: &SubTabGrant) -> TabId {
    subtab_digest(DOM_SUBTAB_ID, grant, None)
}

/// Revocation predicate consulted by delegation-chain verification and escrow registration.
pub trait RevocationCheck {
    fn is_revoked(&self, id: &Digest32) -> bool;
}

/// Era-stamped revocation set (allowance IDs, sub-tab IDs, or party IDs).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EraRevocationSet {
    /// Consensus era at which this set was observed.
    pub era: u64,
    revoked: BTreeSet<Digest32>,
}

impl EraRevocationSet {
    pub fn new(era: u64) -> Self {
        Self {
            era,
            revoked: BTreeSet::new(),
        }
    }

    pub fn revoke(&mut self, id: Digest32) {
        self.revoked.insert(id);
    }
}

impl RevocationCheck for EraRevocationSet {
    fn is_revoked(&self, id: &Digest32) -> bool {
        self.revoked.contains(id)
    }
}

/// Principal-signed revocation notice for one escrow; affects future registrations only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRevocation {
    pub escrow_id: TabId,
    pub revoked_id: Digest32,
    pub signature: PqSignature,
}

impl SignedRevocation {
    pub fn signing_digest(escrow_id: &TabId, revoked_id: &Digest32) -> Digest32 {
        cshake256_framed_32(DOM_REVOCATION, &[escrow_id, revoked_id])
    }

    pub fn sign(signer: &mut TabSigner, escrow_id: TabId, revoked_id: Digest32) -> Result<Self, TabError> {
        let digest = Self::signing_digest(&escrow_id, &revoked_id);
        Ok(Self {
            escrow_id,
            revoked_id,
            signature: signer.sign(DOM_REVOCATION, &digest)?,
        })
    }
}

// ============================================================================
// Allowances & Sub-Tab Grants
// ============================================================================

/// Unsigned budget slice `[budget_offset, budget_offset + cap_amount)` of an escrow, granted to a
/// worker for one payee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Allowance {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    pub principal_id: PartyId,
    pub worker_id: PartyId,
    pub scope: AllowanceScope,
    /// Exact cap `scope.unit_price * scope.max_ticks`.
    pub cap_amount: u64,
    /// Eras after `era_ttl` before an expiry reclaim may be initiated (`>= MIN_CLAIM_GRACE_ERAS`).
    pub claim_grace: u64,
    /// PayWord chain root `H^{scope.max_ticks}(pay_seed)`.
    pub pay_root: Digest32,
    /// Issuer sequence number.
    pub seq: u64,
    /// Start of this allowance's escrow budget interval.
    pub budget_offset: u64,
    /// Rolling-lease generation (`0` for a fresh grant).
    pub lease_epoch: u64,
}

impl Allowance {
    /// Checked `era_ttl + claim_grace`.
    #[inline]
    pub fn claim_deadline(&self) -> Result<u64, TabError> {
        self.scope
            .era_ttl
            .checked_add(self.claim_grace)
            .ok_or(TabError::InvalidExpiry)
    }

    /// Checked end of the budget interval.
    #[inline]
    pub fn budget_end(&self) -> Result<u64, TabError> {
        self.budget_offset
            .checked_add(self.cap_amount)
            .ok_or(TabError::BudgetOverflow)
    }

    /// PayWord chain domain for this allowance.
    pub fn payword_domain(&self) -> Digest32 {
        derive_payword_domain(
            &self.tab_id,
            &self.principal_id,
            self.seq,
            &self.worker_id,
            &self.scope.payee_id,
            self.budget_offset,
            self.lease_epoch,
        )
    }

    /// Canonical 32-byte signing digest committing to every field of this allowance.
    pub fn signing_digest(&self) -> Digest32 {
        allowance_digest(DOM_ALLOWANCE_GRANT, self, Some(&self.allowance_id))
    }

    /// Validate structural invariants.
    pub fn validate(&self) -> Result<(), TabError> {
        let cap = self.scope.cap_amount()?;
        if cap != self.cap_amount {
            return Err(TabError::InvalidScope);
        }
        if self.claim_grace < MIN_CLAIM_GRACE_ERAS {
            return Err(TabError::ClaimGraceTooShort);
        }
        self.claim_deadline()?;
        self.budget_end()?;
        if !ct_eq_bytes(&derive_allowance_id(self), &self.allowance_id) {
            return Err(TabError::AllowanceIdMismatch);
        }
        Ok(())
    }
}

/// Post-quantum authenticated [`Allowance`].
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
        if !ct_eq_bytes(&self.principal_vk.party_id(), &self.allowance.principal_id) {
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

    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&ALLOWANCE_WIRE_MAGIC);
        encode_allowance(&self.allowance, &mut out);
        encode_verifier_key(&self.principal_vk, &mut out);
        encode_signature(&self.signature, &mut out);
        out
    }

    /// Decode and verify signature & invariants.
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

/// Delegation of the interval `[budget_offset, budget_offset + budget)` of a parent escrow to a
/// child principal, opening a child escrow with its own ceiling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabGrant {
    pub parent_tab_id: TabId,
    pub child_tab_id: TabId,
    pub parent_principal_id: PartyId,
    pub child_principal_vk: PqVerifierKey,
    pub budget: u64,
    pub budget_offset: u64,
    pub era_expiry: u64,
    /// Eras after `era_expiry` before the parent may reclaim unspent sub-tab budget.
    pub claim_grace: u64,
    pub scope_ceiling: SubTabScopeCeiling,
    pub seq: u64,
}

impl SubTabGrant {
    pub fn signing_digest(&self) -> Digest32 {
        subtab_digest(DOM_SUBTAB_GRANT, self, Some(&self.child_tab_id))
    }

    /// Checked `era_expiry + claim_grace`.
    pub fn claim_deadline(&self) -> Result<u64, TabError> {
        self.era_expiry
            .checked_add(self.claim_grace)
            .ok_or(TabError::InvalidExpiry)
    }

    /// Checked end of the budget interval.
    pub fn budget_end(&self) -> Result<u64, TabError> {
        self.budget_offset
            .checked_add(self.budget)
            .ok_or(TabError::BudgetOverflow)
    }

    pub fn validate(&self) -> Result<(), TabError> {
        if self.budget == 0 {
            return Err(TabError::InvalidScope);
        }
        self.scope_ceiling.validate()?;
        if self.claim_grace < MIN_CLAIM_GRACE_ERAS {
            return Err(TabError::ClaimGraceTooShort);
        }
        self.claim_deadline()?;
        self.budget_end()?;
        if !ct_eq_bytes(&derive_sub_tab_id(self), &self.child_tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        Ok(())
    }
}

/// Signed sub-tab delegation hop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedSubTabGrant {
    pub grant: SubTabGrant,
    pub parent_vk: PqVerifierKey,
    pub signature: PqSignature,
}

impl SignedSubTabGrant {
    pub fn verify(&self) -> Result<(), TabError> {
        self.grant.validate()?;
        if !ct_eq_bytes(&self.parent_vk.party_id(), &self.grant.parent_principal_id) {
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

/// The operations of a tab grant: spending (`PanZk.Authmesh.TabGrant.spendMask`).
pub const TAB_SPEND_MASK: u64 = 1;

/// The Authmesh principal a tree's grants are from: the compact index of its root's party id
/// (itself a digest of the root's verifying key). Every grant of one check has this root, so
/// attenuation's root clause holds by construction.
fn tree_root(root: &PartyId) -> PrincipalId {
    u64::from_le_bytes(root[..8].try_into().expect("eight bytes"))
}

/// The words of the grant of the budget interval `[offset, offset + cap)`, good until `expiry`
/// (`PanZk.Authmesh.TabGrant.intervalGrant`).
fn interval_grant(root: PrincipalId, offset: u64, cap: u64, expiry: u64) -> GrantWords {
    GrantWords { root, scope: GrantScope::Any, ops_mask: TAB_SPEND_MASK, offset, cap, expiry_era: expiry }
}

/// Whether the interval `[offset, offset + cap)` good until `expiry` lies in a parent escrow of
/// budget `[0, budget)` good until `parent_expiry`: its grant attenuates the parent's
/// (`attenuates64`; `withinParent_iff`: the interval fits the budget and the expiry is no later).
fn within_parent(root: PrincipalId, offset: u64, cap: u64, expiry: u64, budget: u64, parent_expiry: u64) -> bool {
    word::attenuates(&interval_grant(root, offset, cap, expiry), &interval_grant(root, 0, budget, parent_expiry))
}

fn allowance_revoked(a: &Allowance, revocation: &dyn RevocationCheck) -> bool {
    revocation.is_revoked(&a.allowance_id)
        || revocation.is_revoked(&a.worker_id)
        || revocation.is_revoked(&a.scope.payee_id)
}

/// Offline verification of an arbitrary-depth delegation chain from a root escrow through
/// `sub_grants` to a leaf `signed_allowance`. At every hop it checks signatures, that the child's
/// Authmesh grant attenuates its parent escrow's (the interval inside `[0, budget)` and an expiry
/// no later: `within_parent`, `PanZk.Authmesh.TabGrant.withinParent_iff`), the tab's own ceiling
/// attenuation ([`SubTabScopeCeiling::is_attenuation_of`], [`AllowanceScope::is_attenuation_of`]),
/// and the revocation set. Sibling disjointness is not visible in one chain; it is enforced by escrow
/// registration ([`TabEscrowState::register_allowance`]).
pub fn verify_delegation_chain(
    root_principal_vk: &PqVerifierKey,
    root_tab_id: &TabId,
    root_budget: u64,
    root_era_expiry: u64,
    sub_grants: &[SignedSubTabGrant],
    signed_allowance: &SignedAllowance,
    revocation: &dyn RevocationCheck,
) -> Result<(), TabError> {
    signed_allowance.verify()?;

    let root_ceiling = SubTabScopeCeiling::unrestricted();
    let root = tree_root(&root_principal_vk.party_id());
    let mut cur_vk = root_principal_vk;
    let mut cur_tab_id = *root_tab_id;
    let mut cur_budget = root_budget;
    let mut cur_expiry = root_era_expiry;
    let mut cur_ceiling = &root_ceiling;

    for hop in sub_grants {
        hop.verify()?;
        let g = &hop.grant;
        if revocation.is_revoked(&g.child_tab_id)
            || revocation.is_revoked(&g.child_principal_vk.party_id())
        {
            return Err(TabError::Revoked);
        }
        if hop.parent_vk != *cur_vk || !ct_eq_bytes(&g.parent_tab_id, &cur_tab_id) {
            return Err(TabError::DelegationChainInvalid);
        }
        if !within_parent(root, g.budget_offset, g.budget, g.era_expiry, cur_budget, cur_expiry)
            || !g.scope_ceiling.is_attenuation_of(cur_ceiling)
        {
            return Err(TabError::DelegationChainInvalid);
        }
        cur_vk = &g.child_principal_vk;
        cur_tab_id = g.child_tab_id;
        cur_budget = g.budget;
        cur_expiry = g.era_expiry;
        cur_ceiling = &g.scope_ceiling;
    }

    let a = &signed_allowance.allowance;
    if allowance_revoked(a, revocation) {
        return Err(TabError::Revoked);
    }
    if signed_allowance.principal_vk != *cur_vk || !ct_eq_bytes(&a.tab_id, &cur_tab_id) {
        return Err(TabError::DelegationChainInvalid);
    }
    if !within_parent(root, a.budget_offset, a.cap_amount, a.scope.era_ttl, cur_budget, cur_expiry)
        || !a.scope.is_attenuation_of(cur_ceiling)
    {
        return Err(TabError::DelegationChainInvalid);
    }
    Ok(())
}

// ============================================================================
// PayWord Micro-Stream: Receipts, Payer & Payee Verifier over the shared `dregg_tab` core
// ============================================================================

/// Cooperative-close receipt carrying **the bound payee's mandatory PQ signature** over
/// `(tab_id, allowance_id, final_tick, final_preimage)` (plus optional worker ack).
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

    /// Attach an optional worker co-signature ack.
    pub fn attach_worker_ack(
        &mut self,
        worker_signer: &mut TabSigner,
        expected_worker_id: &PartyId,
    ) -> Result<(), TabError> {
        let vk = worker_signer.verifier_key();
        if !ct_eq_bytes(&vk.party_id(), expected_worker_id) {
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

/// Worker-side PayWord chain emitter: the shared [`CheckpointedTabPayer`] (non-`Clone`,
/// volatile-zeroized on `Drop`), which refuses to emit until bound to the granted [`Allowance`].
#[derive(Debug)]
pub struct AllowancePayer {
    chain: CheckpointedTabPayer,
    bound: bool,
}

impl AllowancePayer {
    /// Build a PayWord chain over `chain_id` (the allowance's [`Allowance::payword_domain`])
    /// from a fresh secret `pay_seed`; returns `(payer, pay_root)`.
    pub fn new(
        tab_id: TabId,
        chain_id: Digest32,
        max_ticks: u32,
        pay_seed: [u8; 32],
    ) -> Result<(Self, Digest32), TabError> {
        let mut seed_buf = SecretBytes::new(pay_seed);
        let built = CheckpointedTabPayer::new(tab_id, [0u8; 32], chain_id, max_ticks, seed_buf.0);
        volatile_fill(&mut seed_buf.0, 0);
        let (chain, pay_root) = built?;
        Ok((Self { chain, bound: false }, pay_root))
    }

    /// Bind to the granted allowance once its identifier exists.
    pub fn bind_allowance(&mut self, allowance: &Allowance) -> Result<(), TabError> {
        if !ct_eq_bytes(&allowance.tab_id, &self.chain.tab_id())
            || !ct_eq_bytes(&allowance.payword_domain(), &self.chain.chain_id())
            || !ct_eq_bytes(&allowance.pay_root, &self.chain.pay_root())
            || allowance.scope.max_ticks != self.chain.max_ticks()
        {
            return Err(TabError::AllowanceIdMismatch);
        }
        self.chain.rebind_allowance(allowance.allowance_id);
        self.bound = true;
        Ok(())
    }

    #[inline]
    pub fn pay_root(&self) -> Digest32 {
        self.chain.pay_root()
    }

    #[inline]
    pub fn ticks_emitted(&self) -> u32 {
        self.chain.ticks_emitted()
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.chain.remaining_ticks()
    }

    /// Emit the next sequential tick.
    pub fn next_tick(&mut self) -> Result<TabTickFrame, TabError> {
        if !self.bound {
            return Err(TabError::UnknownAllowance);
        }
        Ok(self.chain.next_tick()?)
    }

    /// Emit tick `tick` (`next unissued tick <= tick <= max_ticks`).
    pub fn issue_tick(&mut self, tick: u32) -> Result<TabTickFrame, TabError> {
        if !self.bound {
            return Err(TabError::UnknownAllowance);
        }
        Ok(self.chain.issue_tick(tick)?)
    }
}

/// Payee-side work limits applied before any PayWord hashing of an unauthenticated tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TickVerifyLimits {
    /// Maximum `tick - highest_tick` hashed for one message (`>= 1`).
    pub max_step_ticks: u32,
}

impl Default for TickVerifyLimits {
    fn default() -> Self {
        Self {
            max_step_ticks: DEFAULT_MAX_STEP_TICKS,
        }
    }
}

/// Payee-side streaming PayWord verifier: the allowance's scope caveats in front of the shared
/// [`TabTickVerifier`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowancePayeeVerifier {
    allowance: Allowance,
    expected_payee_id: PartyId,
    stream: TabTickVerifier,
}

impl AllowancePayeeVerifier {
    /// Authenticate `signed` for `expected_payee_id` and require that the neutral `escrow`
    /// holding its funds has registered it exactly as signed (so no overlapping sibling can be
    /// paid from the same budget interval) and that it is still servable at the escrow's era.
    pub fn from_registered_allowance(
        signed: &SignedAllowance,
        expected_payee_id: &PartyId,
        escrow: &TabEscrowState,
        limits: TickVerifyLimits,
    ) -> Result<Self, TabError> {
        signed.verify()?;
        if limits.max_step_ticks == 0 {
            return Err(TabError::InvalidScope);
        }
        if !ct_eq_bytes(&signed.allowance.scope.payee_id, expected_payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        if signed.principal_vk != *escrow.principal_vk() {
            return Err(TabError::PrincipalKeyMismatch);
        }
        match escrow.open_allowance(&signed.allowance.allowance_id) {
            Some(rec) if rec.allowance == signed.allowance => {}
            _ => return Err(TabError::NotRegistered),
        }
        if escrow.consensus_era() > signed.allowance.scope.era_ttl {
            return Err(TabError::AllowanceExpired);
        }
        let a = &signed.allowance;
        let stream = TabTickVerifier::new(
            a.tab_id,
            a.allowance_id,
            a.payword_domain(),
            a.pay_root,
            a.scope.max_ticks,
            a.scope.unit_price,
            limits.max_step_ticks,
        )?;
        Ok(Self {
            allowance: a.clone(),
            expected_payee_id: *expected_payee_id,
            stream,
        })
    }

    #[inline]
    pub fn allowance(&self) -> &Allowance {
        &self.allowance
    }

    #[inline]
    pub fn highest_tick(&self) -> u32 {
        self.stream.highest_tick()
    }

    #[inline]
    pub fn highest_preimage(&self) -> Digest32 {
        self.stream.highest_preimage()
    }

    #[inline]
    pub fn is_closed(&self) -> bool {
        self.stream.is_closed()
    }

    /// Total amount owed to this payee so far (`highest_tick * unit_price`).
    pub fn accrued_payout(&self) -> Result<u64, TabError> {
        Ok(self.stream.accrued_payout()?)
    }

    /// Verify a streamed tick for the call `request` at `era_now`. The frame's identifiers, all
    /// caveats, and the `max_step_ticks` work cap are checked before any hashing. Returns newly
    /// paid ticks.
    pub fn verify_tick(
        &mut self,
        tick: &TabTickFrame,
        request: &RequestContext<'_>,
        era_now: u64,
    ) -> Result<u32, TabError> {
        if self.stream.is_closed() {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        if !ct_eq_bytes(&tick.tab_id, &self.allowance.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        if !ct_eq_bytes(&tick.allowance_id, &self.allowance.allowance_id) {
            return Err(TabError::AllowanceIdMismatch);
        }
        self.allowance
            .scope
            .allows_request(&self.expected_payee_id, request, era_now)?;
        Ok(self.stream.verify_tick(tick)?)
    }

    /// Snapshot the highest verified voucher for [`TabEscrowState::settle_payee_voucher`].
    pub fn current_voucher(&self) -> TabTickVoucher {
        self.stream.current_voucher()
    }

    /// Sign a cooperative-close receipt at the highest verified tick and stop accepting ticks.
    pub fn sign_early_close(&mut self, payee_signer: &mut TabSigner) -> Result<EarlyCloseReceipt, TabError> {
        if self.stream.is_closed() {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        let payee_vk = payee_signer.verifier_key();
        if !ct_eq_bytes(&payee_vk.party_id(), &self.expected_payee_id) {
            return Err(TabError::PayeeKeyMismatch);
        }
        let final_tick = self.stream.highest_tick();
        let final_preimage = self.stream.highest_preimage();
        let digest = EarlyCloseReceipt::signing_digest(
            &self.allowance.tab_id,
            &self.allowance.allowance_id,
            final_tick,
            &final_preimage,
        );
        let payee_sig = payee_signer.sign(DOM_EARLY_CLOSE_PAYEE, &digest)?;
        self.stream.close();
        Ok(EarlyCloseReceipt {
            tab_id: self.allowance.tab_id,
            allowance_id: self.allowance.allowance_id,
            final_tick,
            final_preimage,
            payee_vk,
            payee_sig,
            worker_ack: None,
        })
    }
}

// ============================================================================
// Rolling Micro-Leases
// ============================================================================

/// Rolling micro-lease policy: each lease exposes at most `lease_slice` of budget for
/// `lease_eras` eras, and the next lease is issued only against an independent progress milestone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RollingLeasePolicy {
    /// Budget exposed per lease (`1..=total_budget`).
    pub lease_slice: u64,
    /// Serving window of one lease in eras (`>= 1`).
    pub lease_eras: u64,
    /// Claim grace of each rolled lease (`>= MIN_CLAIM_GRACE_ERAS`).
    pub claim_grace: u64,
}

impl RollingLeasePolicy {
    pub fn validate(&self, total_budget: u64) -> Result<(), TabError> {
        if self.lease_slice == 0
            || self.lease_slice > total_budget
            || self.lease_eras == 0
            || self.claim_grace < MIN_CLAIM_GRACE_ERAS
        {
            return Err(TabError::LeasePolicyViolation);
        }
        Ok(())
    }
}

/// Progress attestation over a finished lease, signed by a verifier that is neither the worker
/// nor the payee of that lease.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgressMilestone {
    pub tab_id: TabId,
    pub prev_allowance_id: AllowanceId,
    pub prev_lease_epoch: u64,
    pub worker_id: PartyId,
    pub payee_id: PartyId,
    /// Application digest of the verified milestone (e.g. a checkpoint or test-run commitment).
    pub milestone_digest: Digest32,
    pub verifier_vk: PqVerifierKey,
    pub signature: PqSignature,
}

impl ProgressMilestone {
    pub fn signing_digest(
        tab_id: &TabId,
        prev_allowance_id: &AllowanceId,
        prev_lease_epoch: u64,
        worker_id: &PartyId,
        payee_id: &PartyId,
        milestone_digest: &Digest32,
    ) -> Digest32 {
        cshake256_framed_32(
            DOM_PROGRESS_MILESTONE,
            &[
                tab_id,
                prev_allowance_id,
                &prev_lease_epoch.to_le_bytes(),
                worker_id,
                payee_id,
                milestone_digest,
            ],
        )
    }

    /// Sign a milestone over the finished lease `prev`.
    pub fn sign(verifier: &mut TabSigner, prev: &Allowance, milestone_digest: Digest32) -> Result<Self, TabError> {
        let digest = Self::signing_digest(
            &prev.tab_id,
            &prev.allowance_id,
            prev.lease_epoch,
            &prev.worker_id,
            &prev.scope.payee_id,
            &milestone_digest,
        );
        Ok(Self {
            tab_id: prev.tab_id,
            prev_allowance_id: prev.allowance_id,
            prev_lease_epoch: prev.lease_epoch,
            worker_id: prev.worker_id,
            payee_id: prev.scope.payee_id,
            milestone_digest,
            verifier_vk: verifier.verifier_key(),
            signature: verifier.sign(DOM_PROGRESS_MILESTONE, &digest)?,
        })
    }

    /// Whether the milestone's own PQ signature verifies.
    pub fn signature_valid(&self) -> bool {
        let digest = Self::signing_digest(
            &self.tab_id,
            &self.prev_allowance_id,
            self.prev_lease_epoch,
            &self.worker_id,
            &self.payee_id,
            &self.milestone_digest,
        );
        self.verifier_vk
            .verify(DOM_PROGRESS_MILESTONE, &digest, &self.signature)
    }
}

/// Independent progress predicate consulted before a lease is rolled.
pub trait ProgressVerifier {
    fn verify_progress(&self, prev: &Allowance, milestone: &ProgressMilestone) -> Result<(), TabError>;
}

/// Independent attestation by one pinned verifier. The work digest is opaque here.
/// The signer decides what counts as progress and may attest to the same digest
/// in multiple epochs. Metered renewal needs a verifier that checks usage as well.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedMilestoneVerifier {
    pub verifier_id: PartyId,
}

impl ProgressVerifier for SignedMilestoneVerifier {
    fn verify_progress(&self, _prev: &Allowance, milestone: &ProgressMilestone) -> Result<(), TabError> {
        if !ct_eq_bytes(&milestone.verifier_vk.party_id(), &self.verifier_id)
            || !milestone.signature_valid()
        {
            return Err(TabError::ProgressCheckpointInvalid);
        }
        Ok(())
    }
}

// ============================================================================
// Payer-Side Tab Issuer
// ============================================================================

/// Payer-side issuer: allocates disjoint budget intervals and signs grants. It has no settlement
/// authority; all money moves through [`TabEscrowState`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tab {
    tab_id: TabId,
    principal_pk: PqVerifierKey,
    total_budget: u64,
    era_expiry: u64,
    scope_ceiling: SubTabScopeCeiling,
    next_offset: u64,
    next_seq: u64,
    rolled: BTreeSet<AllowanceId>,
}

impl Tab {
    /// Issuer for the root escrow opened with `terms`.
    pub fn new(terms: &TabEscrowTerms) -> Self {
        Self {
            tab_id: terms.tab_id(),
            principal_pk: terms.principal_vk.clone(),
            total_budget: terms.total_budget,
            era_expiry: terms.era_expiry,
            scope_ceiling: SubTabScopeCeiling::unrestricted(),
            next_offset: 0,
            next_seq: 0,
            rolled: BTreeSet::new(),
        }
    }

    /// Issuer for the child escrow opened by a verified sub-tab grant.
    pub fn from_sub_tab_grant(grant: &SignedSubTabGrant) -> Result<Self, TabError> {
        grant.verify()?;
        Ok(Self {
            tab_id: grant.grant.child_tab_id,
            principal_pk: grant.grant.child_principal_vk.clone(),
            total_budget: grant.grant.budget,
            era_expiry: grant.grant.era_expiry,
            scope_ceiling: grant.grant.scope_ceiling.clone(),
            next_offset: 0,
            next_seq: 0,
            rolled: BTreeSet::new(),
        })
    }

    #[inline]
    pub fn tab_id(&self) -> TabId {
        self.tab_id
    }

    #[inline]
    pub fn principal_vk(&self) -> &PqVerifierKey {
        &self.principal_pk
    }

    #[inline]
    pub fn total_budget(&self) -> u64 {
        self.total_budget
    }

    /// Unallocated budget interval `[next_offset, total_budget)`.
    #[inline]
    pub fn available_budget(&self) -> u64 {
        self.total_budget.saturating_sub(self.next_offset)
    }

    /// Adopt the escrow's current capacity (after top-ups) and skip intervals it already holds.
    pub fn sync_capacity(&mut self, escrow: &TabEscrowState) -> Result<(), TabError> {
        if !ct_eq_bytes(&escrow.escrow_id(), &self.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        self.total_budget = escrow.total_budget();
        self.next_offset = self.next_offset.max(escrow.next_free_offset());
        Ok(())
    }

    /// PayWord domain the next fresh grant to `(worker_id, payee_id)` will carry.
    pub fn preview_next_payword_domain(&self, worker_id: &PartyId, payee_id: &PartyId) -> Digest32 {
        derive_payword_domain(
            &self.tab_id,
            &self.principal_pk.party_id(),
            self.next_seq,
            worker_id,
            payee_id,
            self.next_offset,
            0,
        )
    }

    /// PayWord domain the lease rolled from `prev` will carry.
    pub fn preview_roll_payword_domain(&self, prev: &Allowance) -> Digest32 {
        derive_payword_domain(
            &self.tab_id,
            &self.principal_pk.party_id(),
            self.next_seq,
            &prev.worker_id,
            &prev.scope.payee_id,
            self.next_offset,
            prev.lease_epoch.saturating_add(1),
        )
    }

    /// The next free interval of `size` units: a charge of `size` on the escrow's slice
    /// `[0, total_budget)` of which `[0, next_offset)` is allocated (`chargeFits64_iff`).
    fn alloc_interval(&self, size: u64) -> Result<(u64, u64, u64, u64), TabError> {
        let offset = self.next_offset;
        let mut meter = Meter::at(offset);
        if !meter.charge_within(self.total_budget, size) {
            return Err(TabError::InsufficientBudget);
        }
        let end = meter.spent();
        let seq = self.next_seq;
        let next_seq = seq.checked_add(1).ok_or(TabError::DuplicateAllowanceId)?;
        Ok((offset, end, seq, next_seq))
    }

    #[allow(clippy::too_many_arguments)]
    fn issue(
        &mut self,
        signer: &mut TabSigner,
        worker_id: PartyId,
        scope: AllowanceScope,
        claim_grace: u64,
        pay_root: Digest32,
        era_now: u64,
        lease_epoch: u64,
    ) -> Result<SignedAllowance, TabError> {
        if signer.verifier_key() != self.principal_pk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if claim_grace < MIN_CLAIM_GRACE_ERAS {
            return Err(TabError::ClaimGraceTooShort);
        }
        // Good at `era_now`, and expiring no later than the escrow: the escrow's grant is still
        // live at the allowance's last era (`live64_iff`).
        if !word::live(era_now, scope.era_ttl) || !word::live(scope.era_ttl, self.era_expiry) {
            return Err(TabError::InvalidExpiry);
        }
        scope.era_ttl.checked_add(claim_grace).ok_or(TabError::InvalidExpiry)?;
        let cap_amount = scope.cap_amount()?;
        if !scope.is_attenuation_of(&self.scope_ceiling) {
            return Err(TabError::DelegationChainInvalid);
        }
        let (offset, end, seq, next_seq) = self.alloc_interval(cap_amount)?;
        let mut allowance = Allowance {
            tab_id: self.tab_id,
            allowance_id: [0u8; 32],
            principal_id: self.principal_pk.party_id(),
            worker_id,
            scope,
            cap_amount,
            claim_grace,
            pay_root,
            seq,
            budget_offset: offset,
            lease_epoch,
        };
        allowance.allowance_id = derive_allowance_id(&allowance);
        allowance.validate()?;
        let signature = signer.sign(DOM_ALLOWANCE_GRANT, &allowance.signing_digest())?;
        self.next_offset = end;
        self.next_seq = next_seq;
        Ok(SignedAllowance {
            allowance,
            principal_vk: self.principal_pk.clone(),
            signature,
        })
    }

    /// Sign a fresh allowance over the next free interval of size `scope.cap_amount()`.
    pub fn grant_allowance(
        &mut self,
        signer: &mut TabSigner,
        worker_id: PartyId,
        scope: AllowanceScope,
        claim_grace: u64,
        pay_root: Digest32,
        era_now: u64,
    ) -> Result<SignedAllowance, TabError> {
        self.issue(signer, worker_id, scope, claim_grace, pay_root, era_now, 0)
    }

    /// Sign a sub-tab grant over the next free interval of size `sub_budget`.
    #[allow(clippy::too_many_arguments)]
    pub fn grant_sub_tab(
        &mut self,
        signer: &mut TabSigner,
        child_principal_vk: PqVerifierKey,
        sub_budget: u64,
        sub_era_expiry: u64,
        sub_claim_grace: u64,
        scope_ceiling: SubTabScopeCeiling,
        era_now: u64,
    ) -> Result<SignedSubTabGrant, TabError> {
        if signer.verifier_key() != self.principal_pk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if sub_budget == 0 {
            return Err(TabError::InvalidScope);
        }
        if sub_claim_grace < MIN_CLAIM_GRACE_ERAS {
            return Err(TabError::ClaimGraceTooShort);
        }
        if !word::live(era_now, sub_era_expiry) || !word::live(sub_era_expiry, self.era_expiry) {
            return Err(TabError::InvalidExpiry);
        }
        if !scope_ceiling.is_attenuation_of(&self.scope_ceiling) {
            return Err(TabError::DelegationChainInvalid);
        }
        let (offset, end, seq, next_seq) = self.alloc_interval(sub_budget)?;
        let mut grant = SubTabGrant {
            parent_tab_id: self.tab_id,
            child_tab_id: [0u8; 32],
            parent_principal_id: self.principal_pk.party_id(),
            child_principal_vk,
            budget: sub_budget,
            budget_offset: offset,
            era_expiry: sub_era_expiry,
            claim_grace: sub_claim_grace,
            scope_ceiling,
            seq,
        };
        grant.child_tab_id = derive_sub_tab_id(&grant);
        grant.validate()?;
        let signature = signer.sign(DOM_SUBTAB_GRANT, &grant.signing_digest())?;
        self.next_offset = end;
        self.next_seq = next_seq;
        Ok(SignedSubTabGrant {
            grant,
            parent_vk: self.principal_pk.clone(),
            signature,
        })
    }

    /// Roll lease `prev` into lease epoch `prev.lease_epoch + 1`, exposing at most
    /// `policy.lease_slice` for `policy.lease_eras` eras starting at `era_now`.
    ///
    /// Requires `era_now > prev.scope.era_ttl` (no two leases of one lineage are servable in the
    /// same era), a milestone over `prev` from a verifier that is neither `prev`'s worker nor its
    /// payee and that `verifier` accepts, and that `prev` was never rolled before.
    #[allow(clippy::too_many_arguments)]
    pub fn roll_allowance(
        &mut self,
        signer: &mut TabSigner,
        prev: &SignedAllowance,
        milestone: &ProgressMilestone,
        verifier: &dyn ProgressVerifier,
        policy: &RollingLeasePolicy,
        pay_root: Digest32,
        era_now: u64,
    ) -> Result<SignedAllowance, TabError> {
        policy.validate(self.total_budget)?;
        prev.verify()?;
        let p = &prev.allowance;
        if !ct_eq_bytes(&p.tab_id, &self.tab_id) {
            return Err(TabError::TabIdMismatch);
        }
        if prev.principal_vk != self.principal_pk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if self.rolled.contains(&p.allowance_id) {
            return Err(TabError::LeaseAlreadyRolled);
        }
        // The previous lease's grant has expired (`live64`), so no two leases are servable at once.
        if word::live(era_now, p.scope.era_ttl) {
            return Err(TabError::LeasePolicyViolation);
        }
        if !ct_eq_bytes(&milestone.tab_id, &p.tab_id)
            || !ct_eq_bytes(&milestone.prev_allowance_id, &p.allowance_id)
            || milestone.prev_lease_epoch != p.lease_epoch
            || !ct_eq_bytes(&milestone.worker_id, &p.worker_id)
            || !ct_eq_bytes(&milestone.payee_id, &p.scope.payee_id)
        {
            return Err(TabError::ProgressCheckpointInvalid);
        }
        let verifier_party = milestone.verifier_vk.party_id();
        if ct_eq_bytes(&verifier_party, &p.worker_id) || ct_eq_bytes(&verifier_party, &p.scope.payee_id) {
            return Err(TabError::ProgressCheckpointInvalid);
        }
        verifier.verify_progress(p, milestone)?;

        let ticks = (policy.lease_slice / p.scope.unit_price).min(u64::from(MAX_ALLOWANCE_TICKS));
        if ticks == 0 {
            return Err(TabError::LeasePolicyViolation);
        }
        let era_ttl = era_now
            .checked_add(policy.lease_eras - 1)
            .ok_or(TabError::InvalidExpiry)?;
        let scope = AllowanceScope {
            payee_id: p.scope.payee_id,
            resource_prefix: p.scope.resource_prefix.clone(),
            tool_allowlist: p.scope.tool_allowlist.clone(),
            unit_price: p.scope.unit_price,
            max_ticks: ticks as u32,
            era_ttl,
        };
        let epoch = p.lease_epoch.checked_add(1).ok_or(TabError::BudgetOverflow)?;
        let rolled = self.issue(signer, p.worker_id, scope, policy.claim_grace, pay_root, era_now, epoch)?;
        self.rolled.insert(p.allowance_id);
        Ok(rolled)
    }

    /// Serialize into canonical `DTAB0002` wire bytes.
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&TAB_WIRE_MAGIC);
        out.extend_from_slice(&self.tab_id);
        encode_verifier_key(&self.principal_pk, &mut out);
        out.extend_from_slice(&self.total_budget.to_le_bytes());
        out.extend_from_slice(&self.era_expiry.to_le_bytes());
        encode_ceiling(&self.scope_ceiling, &mut out);
        out.extend_from_slice(&self.next_offset.to_le_bytes());
        out.extend_from_slice(&self.next_seq.to_le_bytes());
        out.extend_from_slice(&(self.rolled.len() as u32).to_le_bytes());
        for id in &self.rolled {
            out.extend_from_slice(id);
        }
        out
    }

    /// Decode from canonical `DTAB0002` wire bytes.
    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&TAB_WIRE_MAGIC)?;
        let tab_id = r.read_array32()?;
        let principal_pk = decode_verifier_key(&mut r)?;
        let total_budget = r.read_u64()?;
        let era_expiry = r.read_u64()?;
        let scope_ceiling = decode_ceiling(&mut r)?;
        let next_offset = r.read_u64()?;
        let next_seq = r.read_u64()?;
        if next_offset > total_budget {
            return Err(TabError::MalformedWire);
        }
        let count = r.read_u32()? as usize;
        if count > MAX_WIRE_ALLOWANCES {
            return Err(TabError::MalformedWire);
        }
        let mut rolled = BTreeSet::new();
        let mut prev: Option<AllowanceId> = None;
        for _ in 0..count {
            let id = r.read_array32()?;
            if prev.is_some_and(|p| id <= p) {
                return Err(TabError::MalformedWire);
            }
            prev = Some(id);
            rolled.insert(id);
        }
        r.finish()?;
        Ok(Self {
            tab_id,
            principal_pk,
            total_budget,
            era_expiry,
            scope_ceiling,
            next_offset,
            next_seq,
            rolled,
        })
    }
}

// ============================================================================
// Neutral Escrow Adjudicator
// ============================================================================

/// Open allowance held by the escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EscrowAllowanceRecord {
    pub allowance: Allowance,
    /// Highest verified PayWord tick submitted by the payee (`0..=max_ticks`).
    pub highest_claimed_tick: u32,
    /// Verified preimage matching `highest_claimed_tick` (`pay_root` when `0`).
    pub highest_claimed_preimage: Digest32,
    /// Consensus era at which an expiry reclaim was publicly initiated.
    pub reclaim_initiated_era: Option<u64>,
}

/// How an allowance reached final settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CloseKind {
    /// Payee-signed cooperative close.
    CooperativePayeeSigned = 1,
    /// Two-phase expiry reclaim at the highest voucher on record.
    ExpiredReclaim = 2,
}

impl CloseKind {
    #[inline]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::CooperativePayeeSigned),
            2 => Some(Self::ExpiredReclaim),
            _ => None,
        }
    }
}

/// Immutable settlement record retained to refuse replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedAllowanceRecord {
    pub budget_offset: u64,
    pub cap_amount: u64,
    pub final_tick: u32,
    pub payout: u64,
    pub slack_reclaimed: u64,
    pub kind: CloseKind,
}

/// Summary returned by allowance settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReclaimSettlement {
    pub allowance_id: AllowanceId,
    pub final_tick: u32,
    pub payout: u64,
    pub slack_reclaimed: u64,
    pub kind: CloseKind,
}

/// What occupies a registered budget interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum IntervalKind {
    Allowance = 1,
    SubTab = 2,
}

impl IntervalKind {
    #[inline]
    const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::Allowance),
            2 => Some(Self::SubTab),
            _ => None,
        }
    }
}

/// Append-only registry entry `[offset, end)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisteredInterval {
    pub end: u64,
    pub node_id: Digest32,
    pub kind: IntervalKind,
}

/// Open sub-tab: its grant and its child escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabEscrowRecord {
    pub grant: SubTabGrant,
    pub child: Box<TabEscrowState>,
}

/// How a sub-tab was returned to its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SubTabCloseKind {
    /// Permissionless reclaim after `era_expiry + claim_grace`.
    ExpiredReclaim = 1,
    /// Early release co-signed by the child principal.
    CoSignedRelease = 2,
}

impl SubTabCloseKind {
    #[inline]
    const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::ExpiredReclaim),
            2 => Some(Self::CoSignedRelease),
            _ => None,
        }
    }
}

/// Settlement record of a closed sub-tab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedSubTabRecord {
    pub budget_offset: u64,
    pub budget: u64,
    /// Total paid to payees inside the sub-tab (recursively).
    pub child_paid: u64,
    /// `budget - child_paid`, returned to the parent.
    pub refunded: u64,
    pub kind: SubTabCloseKind,
}

/// Summary returned by sub-tab reclaim / release.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubTabSettlement {
    pub child_tab_id: TabId,
    pub child_paid: u64,
    pub refunded: u64,
    pub kind: SubTabCloseKind,
}

/// Child-principal signature releasing a quiescent sub-tab before its expiry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubTabRelease {
    pub child_tab_id: TabId,
    pub signature: PqSignature,
}

impl SubTabRelease {
    pub fn signing_digest(child_tab_id: &TabId) -> Digest32 {
        cshake256_framed_32(DOM_SUBTAB_RELEASE, &[child_tab_id])
    }

    pub fn sign(child_signer: &mut TabSigner, child_tab_id: TabId) -> Result<Self, TabError> {
        let digest = Self::signing_digest(&child_tab_id);
        Ok(Self {
            child_tab_id,
            signature: child_signer.sign(DOM_SUBTAB_RELEASE, &digest)?,
        })
    }
}

/// Two principal-signed allowances of one escrow whose budget intervals overlap. `victim` is the
/// one the escrow refused (it is not registered).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivocationEvidence {
    pub first: SignedAllowance,
    pub victim: SignedAllowance,
}

/// Payment out of the slashing reserve to the victim's payee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlashSettlement {
    pub victim_allowance_id: AllowanceId,
    pub beneficiary_payee_id: PartyId,
    pub amount: u64,
}

/// Neutral escrow settlement state machine.
///
/// Time enters only through [`Self::advance_era`] (the consensus clock of the embedding);
/// no settlement method takes a caller-supplied era. Conservation invariant
/// ([`Self::check_invariants`]):
/// `settled_payout + released_slack + locked_budget = registered_volume <= total_budget`, where
/// the registry is append-only and pairwise disjoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TabEscrowState {
    escrow_id: TabId,
    principal_vk: PqVerifierKey,
    total_budget: u64,
    slashing_reserve: u64,
    era_expiry: u64,
    scope_ceiling: SubTabScopeCeiling,
    depth: u8,
    consensus_era: u64,
    settled_payout: u64,
    released_slack: u64,
    slashed: u64,
    registry: BTreeMap<u64, RegisteredInterval>,
    open: BTreeMap<AllowanceId, EscrowAllowanceRecord>,
    closed: BTreeMap<AllowanceId, ClosedAllowanceRecord>,
    sub_tabs: BTreeMap<TabId, SubTabEscrowRecord>,
    closed_sub_tabs: BTreeMap<TabId, ClosedSubTabRecord>,
    revoked: BTreeSet<Digest32>,
    slashed_victims: BTreeSet<AllowanceId>,
}

impl RevocationCheck for TabEscrowState {
    fn is_revoked(&self, id: &Digest32) -> bool {
        self.revoked.contains(id)
    }
}

impl TabEscrowState {
    /// Open a root escrow; its identifier is `terms.tab_id()` and its clock starts at `open_era`.
    pub fn open(terms: &TabEscrowTerms) -> Result<Self, TabError> {
        if terms.total_budget == 0 {
            return Err(TabError::InvalidScope);
        }
        if terms.open_era > terms.era_expiry {
            return Err(TabError::InvalidExpiry);
        }
        Ok(Self::empty(
            terms.tab_id(),
            terms.principal_vk.clone(),
            terms.total_budget,
            terms.slashing_reserve,
            terms.era_expiry,
            SubTabScopeCeiling::unrestricted(),
            0,
            terms.open_era,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn empty(
        escrow_id: TabId,
        principal_vk: PqVerifierKey,
        total_budget: u64,
        slashing_reserve: u64,
        era_expiry: u64,
        scope_ceiling: SubTabScopeCeiling,
        depth: u8,
        consensus_era: u64,
    ) -> Self {
        Self {
            escrow_id,
            principal_vk,
            total_budget,
            slashing_reserve,
            era_expiry,
            scope_ceiling,
            depth,
            consensus_era,
            settled_payout: 0,
            released_slack: 0,
            slashed: 0,
            registry: BTreeMap::new(),
            open: BTreeMap::new(),
            closed: BTreeMap::new(),
            sub_tabs: BTreeMap::new(),
            closed_sub_tabs: BTreeMap::new(),
            revoked: BTreeSet::new(),
            slashed_victims: BTreeSet::new(),
        }
    }

    #[inline]
    pub fn escrow_id(&self) -> TabId {
        self.escrow_id
    }

    #[inline]
    pub fn principal_vk(&self) -> &PqVerifierKey {
        &self.principal_vk
    }

    #[inline]
    pub fn total_budget(&self) -> u64 {
        self.total_budget
    }

    #[inline]
    pub fn slashing_reserve(&self) -> u64 {
        self.slashing_reserve
    }

    #[inline]
    pub fn era_expiry(&self) -> u64 {
        self.era_expiry
    }

    #[inline]
    pub fn consensus_era(&self) -> u64 {
        self.consensus_era
    }

    /// Total paid to payees (including payouts inside closed sub-tabs).
    #[inline]
    pub fn settled_payout(&self) -> u64 {
        self.settled_payout
    }

    /// Unspent budget released back to the principal (slack and sub-tab refunds).
    #[inline]
    pub fn released_slack(&self) -> u64 {
        self.released_slack
    }

    /// Paid out of the slashing reserve.
    #[inline]
    pub fn slashed(&self) -> u64 {
        self.slashed
    }

    /// Budget held by open allowances and open sub-tabs.
    pub fn locked_budget(&self) -> Result<u64, TabError> {
        let mut sum = 0u64;
        for rec in self.open.values() {
            sum = sum.checked_add(rec.allowance.cap_amount).ok_or(TabError::BudgetOverflow)?;
        }
        for st in self.sub_tabs.values() {
            sum = sum.checked_add(st.grant.budget).ok_or(TabError::BudgetOverflow)?;
        }
        Ok(sum)
    }

    /// Sum of all registered interval lengths.
    pub fn registered_volume(&self) -> Result<u64, TabError> {
        let mut sum = 0u64;
        for (start, iv) in &self.registry {
            sum = sum
                .checked_add(iv.end.checked_sub(*start).ok_or(TabError::BudgetOverflow)?)
                .ok_or(TabError::BudgetOverflow)?;
        }
        Ok(sum)
    }

    /// End of the highest registered interval (`0` if none).
    pub fn next_free_offset(&self) -> u64 {
        self.registry.values().next_back().map_or(0, |iv| iv.end)
    }

    pub fn open_allowance(&self, allowance_id: &AllowanceId) -> Option<&EscrowAllowanceRecord> {
        self.open.get(allowance_id)
    }

    pub fn closed_allowance(&self, allowance_id: &AllowanceId) -> Option<&ClosedAllowanceRecord> {
        self.closed.get(allowance_id)
    }

    pub fn closed_sub_tab(&self, child_tab_id: &TabId) -> Option<&ClosedSubTabRecord> {
        self.closed_sub_tabs.get(child_tab_id)
    }

    /// Child escrow of an open sub-tab.
    pub fn sub_tab(&self, child_tab_id: &TabId) -> Option<&TabEscrowState> {
        self.sub_tabs.get(child_tab_id).map(|s| s.child.as_ref())
    }

    /// Mutable child escrow of an open sub-tab (registrations, vouchers and closes inside it).
    pub fn sub_tab_mut(&mut self, child_tab_id: &TabId) -> Option<&mut TabEscrowState> {
        self.sub_tabs.get_mut(child_tab_id).map(|s| s.child.as_mut())
    }

    /// No open allowances and no open sub-tabs.
    pub fn is_quiescent(&self) -> bool {
        self.open.is_empty() && self.sub_tabs.is_empty()
    }

    /// Advance the consensus clock (monotone), propagating to every child escrow.
    pub fn advance_era(&mut self, consensus_era: u64) -> Result<(), TabError> {
        if consensus_era < self.consensus_era {
            return Err(TabError::ConsensusEraRegression);
        }
        self.consensus_era = consensus_era;
        for st in self.sub_tabs.values_mut() {
            st.child.advance_era(consensus_era)?;
        }
        Ok(())
    }

    /// Deposit `amount` into a root escrow, extending its budget interval space.
    pub fn top_up(&mut self, amount: u64) -> Result<(), TabError> {
        if self.depth != 0 {
            return Err(TabError::DelegationChainInvalid);
        }
        self.total_budget = self.total_budget.checked_add(amount).ok_or(TabError::BudgetOverflow)?;
        Ok(())
    }

    /// Apply a principal-signed revocation (blocks future registrations only).
    pub fn revoke(&mut self, notice: &SignedRevocation) -> Result<(), TabError> {
        if !ct_eq_bytes(&notice.escrow_id, &self.escrow_id) {
            return Err(TabError::TabIdMismatch);
        }
        let digest = SignedRevocation::signing_digest(&notice.escrow_id, &notice.revoked_id);
        if !self.principal_vk.verify(DOM_REVOCATION, &digest, &notice.signature) {
            return Err(TabError::InvalidPrincipalSignature);
        }
        self.revoked.insert(notice.revoked_id);
        Ok(())
    }

    /// `[offset, offset + size)` is a positive debit of the escrow's slice `[0, total_budget)`
    /// after `offset` (`debit64_ne_zero_iff`: `0 < size` and `offset + size <= total_budget`) and
    /// overlaps no registered interval.
    fn check_interval_free(&self, offset: u64, size: u64) -> Result<u64, TabError> {
        let mut meter = Meter::at(offset);
        if !meter.debit_within(self.total_budget, size) {
            return Err(TabError::BudgetPartitionOutOfRange);
        }
        let end = meter.spent();
        // Registered intervals are disjoint, so only the last one starting before `end` can overlap.
        if let Some((_, prev)) = self.registry.range(..end).next_back()
            && prev.end > offset
        {
            return Err(TabError::BudgetPartitionOverlap);
        }
        Ok(end)
    }

    /// Permissionlessly register a principal-signed allowance. The first registration of a budget
    /// interval wins; any later allowance overlapping it is refused.
    pub fn register_allowance(&mut self, signed: &SignedAllowance) -> Result<(), TabError> {
        signed.verify()?;
        let a = &signed.allowance;
        if !ct_eq_bytes(&a.tab_id, &self.escrow_id) {
            return Err(TabError::TabIdMismatch);
        }
        if signed.principal_vk != self.principal_vk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if self.open.contains_key(&a.allowance_id) || self.closed.contains_key(&a.allowance_id) {
            return Err(TabError::DuplicateAllowanceId);
        }
        if allowance_revoked(a, self) {
            return Err(TabError::Revoked);
        }
        if !a.scope.is_attenuation_of(&self.scope_ceiling) {
            return Err(TabError::DelegationChainInvalid);
        }
        if !word::live(self.consensus_era, a.scope.era_ttl) || !word::live(a.scope.era_ttl, self.era_expiry) {
            return Err(TabError::InvalidExpiry);
        }
        let end = self.check_interval_free(a.budget_offset, a.cap_amount)?;
        self.registry.insert(
            a.budget_offset,
            RegisteredInterval {
                end,
                node_id: a.allowance_id,
                kind: IntervalKind::Allowance,
            },
        );
        self.open.insert(
            a.allowance_id,
            EscrowAllowanceRecord {
                allowance: a.clone(),
                highest_claimed_tick: 0,
                highest_claimed_preimage: a.pay_root,
                reclaim_initiated_era: None,
            },
        );
        Ok(())
    }

    /// Register a principal-signed sub-tab grant, opening its child escrow over the interval.
    pub fn register_sub_tab(&mut self, signed: &SignedSubTabGrant) -> Result<(), TabError> {
        signed.verify()?;
        let g = &signed.grant;
        if !ct_eq_bytes(&g.parent_tab_id, &self.escrow_id) {
            return Err(TabError::TabIdMismatch);
        }
        if signed.parent_vk != self.principal_vk {
            return Err(TabError::PrincipalKeyMismatch);
        }
        if self.revoked.contains(&g.child_tab_id) || self.revoked.contains(&g.child_principal_vk.party_id()) {
            return Err(TabError::Revoked);
        }
        if self.depth >= MAX_SUBTAB_DEPTH || !g.scope_ceiling.is_attenuation_of(&self.scope_ceiling) {
            return Err(TabError::DelegationChainInvalid);
        }
        if !word::live(self.consensus_era, g.era_expiry) || !word::live(g.era_expiry, self.era_expiry) {
            return Err(TabError::InvalidExpiry);
        }
        if self.sub_tabs.contains_key(&g.child_tab_id) || self.closed_sub_tabs.contains_key(&g.child_tab_id) {
            return Err(TabError::DuplicateAllowanceId);
        }
        let end = self.check_interval_free(g.budget_offset, g.budget)?;
        let child = Self::empty(
            g.child_tab_id,
            g.child_principal_vk.clone(),
            g.budget,
            0,
            g.era_expiry,
            g.scope_ceiling.clone(),
            self.depth + 1,
            self.consensus_era,
        );
        self.registry.insert(
            g.budget_offset,
            RegisteredInterval {
                end,
                node_id: g.child_tab_id,
                kind: IntervalKind::SubTab,
            },
        );
        self.sub_tabs.insert(
            g.child_tab_id,
            SubTabEscrowRecord {
                grant: g.clone(),
                child: Box::new(child),
            },
        );
        Ok(())
    }

    fn open_record_mut(&mut self, tab_id: &TabId, allowance_id: &AllowanceId) -> Result<&mut EscrowAllowanceRecord, TabError> {
        if !ct_eq_bytes(tab_id, &self.escrow_id) {
            return Err(TabError::TabIdMismatch);
        }
        if self.closed.contains_key(allowance_id) {
            return Err(TabError::AllowanceAlreadyClosed);
        }
        self.open.get_mut(allowance_id).ok_or(TabError::UnknownAllowance)
    }

    /// Record a payee voucher. Accepted for as long as the allowance is open, including during a
    /// pending expiry reclaim's challenge window. Max-tick-wins and idempotent; lower vouchers are
    /// still verified against `pay_root`.
    pub fn settle_payee_voucher(&mut self, voucher: &TabTickVoucher) -> Result<u32, TabError> {
        let escrow_id = self.escrow_id;
        let rec = self.open_record_mut(&voucher.tab_id, &voucher.allowance_id)?;
        if voucher.tick > rec.allowance.scope.max_ticks {
            return Err(TabError::TickExceedsMax);
        }
        let domain = rec.allowance.payword_domain();
        if voucher.tick > rec.highest_claimed_tick {
            let delta = voucher.tick - rec.highest_claimed_tick;
            let reached = payword_iterate(&escrow_id, &domain, voucher.preimage, delta);
            if !ct_eq_bytes(&reached, &rec.highest_claimed_preimage) {
                return Err(TabError::InvalidPaywordPreimage);
            }
            rec.highest_claimed_tick = voucher.tick;
            rec.highest_claimed_preimage = voucher.preimage;
        } else {
            let reached = payword_iterate(&escrow_id, &domain, voucher.preimage, voucher.tick);
            if !ct_eq_bytes(&reached, &rec.allowance.pay_root) {
                return Err(TabError::InvalidPaywordPreimage);
            }
        }
        Ok(rec.highest_claimed_tick)
    }

    fn close_allowance(&mut self, allowance_id: &AllowanceId, final_tick: u32, kind: CloseKind) -> Result<ReclaimSettlement, TabError> {
        let rec = self.open.get(allowance_id).ok_or(TabError::UnknownAllowance)?;
        let payout = u64::from(final_tick)
            .checked_mul(rec.allowance.scope.unit_price)
            .ok_or(TabError::BudgetOverflow)?;
        let slack_reclaimed = rec
            .allowance
            .cap_amount
            .checked_sub(payout)
            .ok_or(TabError::BudgetOverflow)?;
        let settled = self.settled_payout.checked_add(payout).ok_or(TabError::BudgetOverflow)?;
        let released = self
            .released_slack
            .checked_add(slack_reclaimed)
            .ok_or(TabError::BudgetOverflow)?;
        let closed = ClosedAllowanceRecord {
            budget_offset: rec.allowance.budget_offset,
            cap_amount: rec.allowance.cap_amount,
            final_tick,
            payout,
            slack_reclaimed,
            kind,
        };
        self.open.remove(allowance_id);
        self.settled_payout = settled;
        self.released_slack = released;
        self.closed.insert(*allowance_id, closed);
        Ok(ReclaimSettlement {
            allowance_id: *allowance_id,
            final_tick,
            payout,
            slack_reclaimed,
            kind,
        })
    }

    /// Close an allowance on the bound payee's signed receipt at `final_tick >= highest voucher`.
    /// Accepted at any era while the allowance is open.
    pub fn settle_cooperative_close(&mut self, receipt: &EarlyCloseReceipt) -> Result<ReclaimSettlement, TabError> {
        let escrow_id = self.escrow_id;
        let rec = self.open_record_mut(&receipt.tab_id, &receipt.allowance_id)?;
        let rec = &*rec;
        if receipt.final_tick > rec.allowance.scope.max_ticks {
            return Err(TabError::TickExceedsMax);
        }
        if receipt.final_tick < rec.highest_claimed_tick {
            return Err(TabError::FinalTickBelowClaimed);
        }
        if !ct_eq_bytes(&receipt.payee_vk.party_id(), &rec.allowance.scope.payee_id) {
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
            if !ct_eq_bytes(&worker_vk.party_id(), &rec.allowance.worker_id) {
                return Err(TabError::WorkerKeyMismatch);
            }
            if !worker_vk.verify(DOM_EARLY_CLOSE_WORKER, &digest, worker_sig) {
                return Err(TabError::InvalidWorkerSignature);
            }
        }
        let reached = payword_iterate(
            &escrow_id,
            &rec.allowance.payword_domain(),
            receipt.final_preimage,
            receipt.final_tick,
        );
        if !ct_eq_bytes(&reached, &rec.allowance.pay_root) {
            return Err(TabError::InvalidPaywordPreimage);
        }
        self.close_allowance(&receipt.allowance_id, receipt.final_tick, CloseKind::CooperativePayeeSigned)
    }

    /// Phase 1 of expiry reclaim (permissionless): only once the consensus era exceeds
    /// `era_ttl + claim_grace`. Returns the earliest era at which phase 2 may finalize.
    pub fn initiate_expiry_reclaim(&mut self, allowance_id: &AllowanceId) -> Result<u64, TabError> {
        let era = self.consensus_era;
        let escrow_id = self.escrow_id;
        let rec = self.open_record_mut(&escrow_id, allowance_id)?;
        if era <= rec.allowance.claim_deadline()? {
            return Err(TabError::ExpiryGraceNotElapsed);
        }
        if rec.reclaim_initiated_era.is_some() {
            return Err(TabError::ReclaimAlreadyInitiated);
        }
        let earliest = era.checked_add(MIN_CLAIM_GRACE_ERAS).ok_or(TabError::InvalidExpiry)?;
        rec.reclaim_initiated_era = Some(era);
        Ok(earliest)
    }

    /// Phase 2 of expiry reclaim (permissionless): settles the highest voucher on record once the
    /// era exceeds `era_ttl + claim_grace` and at least `MIN_CLAIM_GRACE_ERAS` eras passed since
    /// the initiation.
    pub fn finalize_expiry_reclaim(&mut self, allowance_id: &AllowanceId) -> Result<ReclaimSettlement, TabError> {
        let era = self.consensus_era;
        let escrow_id = self.escrow_id;
        let rec = self.open_record_mut(&escrow_id, allowance_id)?;
        let initiated = rec.reclaim_initiated_era.ok_or(TabError::ReclaimNotInitiated)?;
        if era <= rec.allowance.claim_deadline()? {
            return Err(TabError::ExpiryGraceNotElapsed);
        }
        let open_until = initiated.checked_add(MIN_CLAIM_GRACE_ERAS).ok_or(TabError::InvalidExpiry)?;
        if era < open_until {
            return Err(TabError::ChallengeWindowOpen);
        }
        let final_tick = rec.highest_claimed_tick;
        self.close_allowance(allowance_id, final_tick, CloseKind::ExpiredReclaim)
    }

    fn close_sub_tab(&mut self, child_tab_id: &TabId, kind: SubTabCloseKind) -> Result<SubTabSettlement, TabError> {
        let st = self.sub_tabs.get(child_tab_id).ok_or(TabError::UnknownSubTab)?;
        if !st.child.is_quiescent() {
            return Err(TabError::SubTabNotQuiescent);
        }
        let child_paid = st.child.settled_payout;
        let refunded = st.grant.budget.checked_sub(child_paid).ok_or(TabError::BudgetOverflow)?;
        let settled = self.settled_payout.checked_add(child_paid).ok_or(TabError::BudgetOverflow)?;
        let released = self.released_slack.checked_add(refunded).ok_or(TabError::BudgetOverflow)?;
        let record = ClosedSubTabRecord {
            budget_offset: st.grant.budget_offset,
            budget: st.grant.budget,
            child_paid,
            refunded,
            kind,
        };
        self.sub_tabs.remove(child_tab_id);
        self.settled_payout = settled;
        self.released_slack = released;
        self.closed_sub_tabs.insert(*child_tab_id, record);
        Ok(SubTabSettlement {
            child_tab_id: *child_tab_id,
            child_paid,
            refunded,
            kind,
        })
    }

    /// Return a quiescent sub-tab's unspent `budget - child_paid` after `era_expiry + claim_grace`.
    pub fn reclaim_sub_tab(&mut self, child_tab_id: &TabId) -> Result<SubTabSettlement, TabError> {
        let st = self.sub_tabs.get(child_tab_id).ok_or(TabError::UnknownSubTab)?;
        if self.consensus_era <= st.grant.claim_deadline()? {
            return Err(TabError::ExpiryGraceNotElapsed);
        }
        self.close_sub_tab(child_tab_id, SubTabCloseKind::ExpiredReclaim)
    }

    /// Return a quiescent sub-tab's unspent budget early on the child principal's signature.
    pub fn release_sub_tab_cosigned(&mut self, release: &SubTabRelease) -> Result<SubTabSettlement, TabError> {
        let st = self.sub_tabs.get(&release.child_tab_id).ok_or(TabError::UnknownSubTab)?;
        let digest = SubTabRelease::signing_digest(&release.child_tab_id);
        if !st
            .grant
            .child_principal_vk
            .verify(DOM_SUBTAB_RELEASE, &digest, &release.signature)
        {
            return Err(TabError::InvalidPrincipalSignature);
        }
        self.close_sub_tab(&release.child_tab_id, SubTabCloseKind::CoSignedRelease)
    }

    /// Pay the payee of a refused overlapping allowance out of the slashing reserve
    /// (`min(victim cap, remaining reserve)`, once per victim).
    pub fn slash_equivocation(&mut self, evidence: &EquivocationEvidence) -> Result<SlashSettlement, TabError> {
        let (a, b) = (&evidence.first, &evidence.victim);
        a.verify()?;
        b.verify()?;
        for s in [a, b] {
            if !ct_eq_bytes(&s.allowance.tab_id, &self.escrow_id) || s.principal_vk != self.principal_vk {
                return Err(TabError::EquivocationEvidenceInvalid);
            }
        }
        let (fa, fb) = (&a.allowance, &b.allowance);
        let overlap = fa.budget_offset < fb.budget_end()? && fb.budget_offset < fa.budget_end()?;
        if ct_eq_bytes(&fa.allowance_id, &fb.allowance_id)
            || !overlap
            || self.open.contains_key(&fb.allowance_id)
            || self.closed.contains_key(&fb.allowance_id)
            || self.slashed_victims.contains(&fb.allowance_id)
        {
            return Err(TabError::EquivocationEvidenceInvalid);
        }
        let remaining = self.slashing_reserve.saturating_sub(self.slashed);
        let amount = remaining.min(fb.cap_amount);
        self.slashed += amount;
        self.slashed_victims.insert(fb.allowance_id);
        Ok(SlashSettlement {
            victim_allowance_id: fb.allowance_id,
            beneficiary_payee_id: fb.scope.payee_id,
            amount,
        })
    }

    /// Check every conservation and registry invariant (recursively over child escrows).
    pub fn check_invariants(&self) -> Result<(), TabError> {
        let bad = TabError::MalformedWire;
        let mut prev_end = 0u64;
        let mut volume = 0u64;
        for (start, iv) in &self.registry {
            if *start < prev_end || iv.end <= *start || iv.end > self.total_budget {
                return Err(bad);
            }
            prev_end = iv.end;
            volume = volume.checked_add(iv.end - start).ok_or(TabError::BudgetOverflow)?;
            let size = iv.end - start;
            let matches = match iv.kind {
                IntervalKind::Allowance => {
                    self.open.get(&iv.node_id).is_some_and(|r| {
                        r.allowance.budget_offset == *start && r.allowance.cap_amount == size
                    }) || self
                        .closed
                        .get(&iv.node_id)
                        .is_some_and(|c| c.budget_offset == *start && c.cap_amount == size)
                }
                IntervalKind::SubTab => {
                    self.sub_tabs
                        .get(&iv.node_id)
                        .is_some_and(|s| s.grant.budget_offset == *start && s.grant.budget == size)
                        || self
                            .closed_sub_tabs
                            .get(&iv.node_id)
                            .is_some_and(|c| c.budget_offset == *start && c.budget == size)
                }
            };
            if !matches {
                return Err(bad);
            }
        }
        if self.registry.len()
            != self.open.len() + self.closed.len() + self.sub_tabs.len() + self.closed_sub_tabs.len()
        {
            return Err(bad);
        }
        let locked = self.locked_budget()?;
        let accounted = self
            .settled_payout
            .checked_add(self.released_slack)
            .and_then(|v| v.checked_add(locked))
            .ok_or(TabError::BudgetOverflow)?;
        if accounted != volume || volume > self.total_budget {
            return Err(bad);
        }
        let mut paid = 0u64;
        let mut released = 0u64;
        for c in self.closed.values() {
            if c.payout.checked_add(c.slack_reclaimed) != Some(c.cap_amount) {
                return Err(bad);
            }
            paid = paid.checked_add(c.payout).ok_or(TabError::BudgetOverflow)?;
            released = released.checked_add(c.slack_reclaimed).ok_or(TabError::BudgetOverflow)?;
        }
        for c in self.closed_sub_tabs.values() {
            if c.child_paid.checked_add(c.refunded) != Some(c.budget) {
                return Err(bad);
            }
            paid = paid.checked_add(c.child_paid).ok_or(TabError::BudgetOverflow)?;
            released = released.checked_add(c.refunded).ok_or(TabError::BudgetOverflow)?;
        }
        if paid != self.settled_payout || released != self.released_slack || self.slashed > self.slashing_reserve {
            return Err(bad);
        }
        for rec in self.open.values() {
            if rec.highest_claimed_tick > rec.allowance.scope.max_ticks
                || rec.reclaim_initiated_era.is_some_and(|e| e > self.consensus_era)
            {
                return Err(bad);
            }
        }
        for (id, st) in &self.sub_tabs {
            let c = &st.child;
            if c.escrow_id != *id
                || c.total_budget != st.grant.budget
                || c.consensus_era != self.consensus_era
                || c.depth != self.depth + 1
                || c.slashing_reserve != 0
            {
                return Err(bad);
            }
            c.check_invariants()?;
        }
        Ok(())
    }

    /// Serialize into canonical `DESC0001` wire bytes.
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&ESCROW_WIRE_MAGIC);
        encode_escrow_body(self, &mut out);
        out
    }

    /// Decode from `DESC0001` wire bytes and re-validate every signature-independent invariant,
    /// including PayWord chains of every open record.
    pub fn from_wire(bytes: &[u8]) -> Result<Self, TabError> {
        let mut r = WireReader::new(bytes);
        r.expect_magic(&ESCROW_WIRE_MAGIC)?;
        let escrow = decode_escrow_body(&mut r, 0)?;
        r.finish()?;
        escrow.check_invariants()?;
        Ok(escrow)
    }
}

// ============================================================================
// Canonical Binary Wire Codec Primitives
// ============================================================================

pub(crate) struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    #[inline]
    pub(crate) fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    pub(crate) fn read_slice(&mut self, len: usize) -> Result<&'a [u8], TabError> {
        let end = self.pos.checked_add(len).ok_or(TabError::MalformedWire)?;
        if end > self.buf.len() {
            return Err(TabError::MalformedWire);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    #[inline]
    pub(crate) fn expect_magic(&mut self, magic: &[u8; 8]) -> Result<(), TabError> {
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
    pub(crate) fn read_u32(&mut self) -> Result<u32, TabError> {
        let s = self.read_slice(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline]
    pub(crate) fn read_u64(&mut self) -> Result<u64, TabError> {
        let s = self.read_slice(8)?;
        let mut w = [0u8; 8];
        w.copy_from_slice(s);
        Ok(u64::from_le_bytes(w))
    }

    #[inline]
    pub(crate) fn read_array32(&mut self) -> Result<[u8; 32], TabError> {
        let s = self.read_slice(32)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(s);
        Ok(out)
    }

    fn read_count(&mut self) -> Result<usize, TabError> {
        let n = self.read_u32()? as usize;
        if n > MAX_WIRE_ALLOWANCES {
            return Err(TabError::MalformedWire);
        }
        Ok(n)
    }

    /// Read an identifier that must be strictly greater than the previous one.
    fn read_sorted_id(&mut self, prev: &mut Option<Digest32>) -> Result<Digest32, TabError> {
        let id = self.read_array32()?;
        if prev.is_some_and(|p| id <= p) {
            return Err(TabError::MalformedWire);
        }
        *prev = Some(id);
        Ok(id)
    }

    #[inline]
    pub(crate) fn finish(&self) -> Result<(), TabError> {
        if self.pos != self.buf.len() {
            return Err(TabError::MalformedWire);
        }
        Ok(())
    }
}

pub(crate) fn encode_verifier_key(vk: &PqVerifierKey, out: &mut Vec<u8>) {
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

pub(crate) fn decode_verifier_key(r: &mut WireReader<'_>) -> Result<PqVerifierKey, TabError> {
    match PqScheme::from_byte(r.read_u8()?).ok_or(TabError::MalformedWire)? {
        PqScheme::WotsFanout64 => Ok(PqVerifierKey::WotsFanout64 {
            authority_pk: r.read_array32()?,
        }),
        PqScheme::MlDsa44 => {
            let len = usize::from(r.read_u16()?);
            if len != MlDsaLevel::MlDsa44.params().pk_bytes {
                return Err(TabError::MalformedWire);
            }
            Ok(PqVerifierKey::MlDsa44 {
                public_key: r.read_slice(len)?.to_vec(),
            })
        }
    }
}

fn encode_leaf_sig(s: &WotsLeafSig, out: &mut Vec<u8>) {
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

fn decode_leaf_sig(r: &mut WireReader<'_>) -> Result<WotsLeafSig, TabError> {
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
    Ok(WotsLeafSig {
        slot,
        pk_seed,
        grind_counter,
        chains,
        auth_path,
    })
}

pub(crate) fn encode_signature(sig: &PqSignature, out: &mut Vec<u8>) {
    match sig {
        PqSignature::WotsFanout64(s) => {
            out.push(PqScheme::WotsFanout64 as u8);
            out.push(s.subtree);
            out.extend_from_slice(&s.subtree_pk);
            encode_leaf_sig(&s.subtree_cert, out);
            encode_leaf_sig(&s.leaf, out);
        }
        PqSignature::MlDsa44(bytes) => {
            out.push(PqScheme::MlDsa44 as u8);
            out.extend_from_slice(&(bytes.len() as u16).to_le_bytes());
            out.extend_from_slice(bytes);
        }
    }
}

pub(crate) fn decode_signature(r: &mut WireReader<'_>) -> Result<PqSignature, TabError> {
    match PqScheme::from_byte(r.read_u8()?).ok_or(TabError::MalformedWire)? {
        PqScheme::WotsFanout64 => {
            let subtree = r.read_u8()?;
            if usize::from(subtree) >= FANOUT_SUBTREES {
                return Err(TabError::MalformedWire);
            }
            let subtree_pk = r.read_array32()?;
            let subtree_cert = decode_leaf_sig(r)?;
            let leaf = decode_leaf_sig(r)?;
            Ok(PqSignature::WotsFanout64(WotsFanoutSig {
                subtree,
                subtree_pk,
                subtree_cert,
                leaf,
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

fn encode_prefix(prefix: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(&(prefix.len() as u16).to_le_bytes());
    out.extend_from_slice(prefix);
}

fn decode_prefix(r: &mut WireReader<'_>) -> Result<Vec<u8>, TabError> {
    let len = usize::from(r.read_u16()?);
    if len > MAX_RESOURCE_PREFIX_LEN {
        return Err(TabError::MalformedWire);
    }
    Ok(r.read_slice(len)?.to_vec())
}

fn encode_tool_list(tools: &[Vec<u8>], out: &mut Vec<u8>) {
    out.push(tools.len() as u8);
    for t in tools {
        out.push(t.len() as u8);
        out.extend_from_slice(t);
    }
}

fn decode_tool_list(r: &mut WireReader<'_>) -> Result<Vec<Vec<u8>>, TabError> {
    let n = usize::from(r.read_u8()?);
    let mut tools = Vec::with_capacity(n);
    for _ in 0..n {
        let len = usize::from(r.read_u8()?);
        tools.push(r.read_slice(len)?.to_vec());
    }
    validate_tool_list(&tools).map_err(|_| TabError::MalformedWire)?;
    Ok(tools)
}

fn encode_ceiling(c: &SubTabScopeCeiling, out: &mut Vec<u8>) {
    match &c.pinned_payee_id {
        None => out.push(0),
        Some(p) => {
            out.push(1);
            out.extend_from_slice(p);
        }
    }
    encode_prefix(&c.resource_prefix, out);
    match &c.tool_allowlist {
        None => out.push(0),
        Some(t) => {
            out.push(1);
            encode_tool_list(t, out);
        }
    }
    out.extend_from_slice(&c.max_unit_price.to_le_bytes());
}

fn decode_ceiling(r: &mut WireReader<'_>) -> Result<SubTabScopeCeiling, TabError> {
    let pinned_payee_id = match r.read_u8()? {
        0 => None,
        1 => Some(r.read_array32()?),
        _ => return Err(TabError::MalformedWire),
    };
    let resource_prefix = decode_prefix(r)?;
    let tool_allowlist = match r.read_u8()? {
        0 => None,
        1 => Some(decode_tool_list(r)?),
        _ => return Err(TabError::MalformedWire),
    };
    let max_unit_price = r.read_u64()?;
    Ok(SubTabScopeCeiling {
        pinned_payee_id,
        resource_prefix,
        tool_allowlist,
        max_unit_price,
    })
}

fn encode_allowance(a: &Allowance, out: &mut Vec<u8>) {
    out.extend_from_slice(&a.tab_id);
    out.extend_from_slice(&a.allowance_id);
    out.extend_from_slice(&a.principal_id);
    out.extend_from_slice(&a.worker_id);
    out.extend_from_slice(&a.scope.payee_id);
    encode_prefix(&a.scope.resource_prefix, out);
    encode_tool_list(&a.scope.tool_allowlist, out);
    out.extend_from_slice(&a.scope.unit_price.to_le_bytes());
    out.extend_from_slice(&a.scope.max_ticks.to_le_bytes());
    out.extend_from_slice(&a.scope.era_ttl.to_le_bytes());
    out.extend_from_slice(&a.cap_amount.to_le_bytes());
    out.extend_from_slice(&a.claim_grace.to_le_bytes());
    out.extend_from_slice(&a.pay_root);
    out.extend_from_slice(&a.seq.to_le_bytes());
    out.extend_from_slice(&a.budget_offset.to_le_bytes());
    out.extend_from_slice(&a.lease_epoch.to_le_bytes());
}

fn decode_allowance(r: &mut WireReader<'_>) -> Result<Allowance, TabError> {
    let tab_id = r.read_array32()?;
    let allowance_id = r.read_array32()?;
    let principal_id = r.read_array32()?;
    let worker_id = r.read_array32()?;
    let payee_id = r.read_array32()?;
    let resource_prefix = decode_prefix(r)?;
    let tool_allowlist = decode_tool_list(r)?;
    let unit_price = r.read_u64()?;
    let max_ticks = r.read_u32()?;
    let era_ttl = r.read_u64()?;
    let cap_amount = r.read_u64()?;
    let claim_grace = r.read_u64()?;
    let pay_root = r.read_array32()?;
    let seq = r.read_u64()?;
    let budget_offset = r.read_u64()?;
    let lease_epoch = r.read_u64()?;
    Ok(Allowance {
        tab_id,
        allowance_id,
        principal_id,
        worker_id,
        scope: AllowanceScope {
            payee_id,
            resource_prefix,
            tool_allowlist,
            unit_price,
            max_ticks,
            era_ttl,
        },
        cap_amount,
        claim_grace,
        pay_root,
        seq,
        budget_offset,
        lease_epoch,
    })
}

fn encode_subtab_grant(g: &SubTabGrant, out: &mut Vec<u8>) {
    out.extend_from_slice(&g.parent_tab_id);
    out.extend_from_slice(&g.child_tab_id);
    out.extend_from_slice(&g.parent_principal_id);
    encode_verifier_key(&g.child_principal_vk, out);
    out.extend_from_slice(&g.budget.to_le_bytes());
    out.extend_from_slice(&g.budget_offset.to_le_bytes());
    out.extend_from_slice(&g.era_expiry.to_le_bytes());
    out.extend_from_slice(&g.claim_grace.to_le_bytes());
    encode_ceiling(&g.scope_ceiling, out);
    out.extend_from_slice(&g.seq.to_le_bytes());
}

fn decode_subtab_grant(r: &mut WireReader<'_>) -> Result<SubTabGrant, TabError> {
    let parent_tab_id = r.read_array32()?;
    let child_tab_id = r.read_array32()?;
    let parent_principal_id = r.read_array32()?;
    let child_principal_vk = decode_verifier_key(r)?;
    let budget = r.read_u64()?;
    let budget_offset = r.read_u64()?;
    let era_expiry = r.read_u64()?;
    let claim_grace = r.read_u64()?;
    let scope_ceiling = decode_ceiling(r)?;
    let seq = r.read_u64()?;
    Ok(SubTabGrant {
        parent_tab_id,
        child_tab_id,
        parent_principal_id,
        child_principal_vk,
        budget,
        budget_offset,
        era_expiry,
        claim_grace,
        scope_ceiling,
        seq,
    })
}

fn encode_escrow_body(e: &TabEscrowState, out: &mut Vec<u8>) {
    out.extend_from_slice(&e.escrow_id);
    encode_verifier_key(&e.principal_vk, out);
    out.extend_from_slice(&e.total_budget.to_le_bytes());
    out.extend_from_slice(&e.slashing_reserve.to_le_bytes());
    out.extend_from_slice(&e.era_expiry.to_le_bytes());
    encode_ceiling(&e.scope_ceiling, out);
    out.push(e.depth);
    out.extend_from_slice(&e.consensus_era.to_le_bytes());
    out.extend_from_slice(&e.settled_payout.to_le_bytes());
    out.extend_from_slice(&e.released_slack.to_le_bytes());
    out.extend_from_slice(&e.slashed.to_le_bytes());

    out.extend_from_slice(&(e.registry.len() as u32).to_le_bytes());
    for (start, iv) in &e.registry {
        out.extend_from_slice(&start.to_le_bytes());
        out.extend_from_slice(&iv.end.to_le_bytes());
        out.extend_from_slice(&iv.node_id);
        out.push(iv.kind as u8);
    }
    out.extend_from_slice(&(e.open.len() as u32).to_le_bytes());
    for rec in e.open.values() {
        encode_allowance(&rec.allowance, out);
        out.extend_from_slice(&rec.highest_claimed_tick.to_le_bytes());
        out.extend_from_slice(&rec.highest_claimed_preimage);
        match rec.reclaim_initiated_era {
            None => out.push(0),
            Some(era) => {
                out.push(1);
                out.extend_from_slice(&era.to_le_bytes());
            }
        }
    }
    out.extend_from_slice(&(e.closed.len() as u32).to_le_bytes());
    for (id, c) in &e.closed {
        out.extend_from_slice(id);
        out.extend_from_slice(&c.budget_offset.to_le_bytes());
        out.extend_from_slice(&c.cap_amount.to_le_bytes());
        out.extend_from_slice(&c.final_tick.to_le_bytes());
        out.extend_from_slice(&c.payout.to_le_bytes());
        out.extend_from_slice(&c.slack_reclaimed.to_le_bytes());
        out.push(c.kind as u8);
    }
    out.extend_from_slice(&(e.sub_tabs.len() as u32).to_le_bytes());
    for st in e.sub_tabs.values() {
        encode_subtab_grant(&st.grant, out);
        encode_escrow_body(&st.child, out);
    }
    out.extend_from_slice(&(e.closed_sub_tabs.len() as u32).to_le_bytes());
    for (id, c) in &e.closed_sub_tabs {
        out.extend_from_slice(id);
        out.extend_from_slice(&c.budget_offset.to_le_bytes());
        out.extend_from_slice(&c.budget.to_le_bytes());
        out.extend_from_slice(&c.child_paid.to_le_bytes());
        out.extend_from_slice(&c.refunded.to_le_bytes());
        out.push(c.kind as u8);
    }
    for set in [&e.revoked, &e.slashed_victims] {
        out.extend_from_slice(&(set.len() as u32).to_le_bytes());
        for id in set {
            out.extend_from_slice(id);
        }
    }
}

fn decode_escrow_body(r: &mut WireReader<'_>, depth: u8) -> Result<TabEscrowState, TabError> {
    let bad = TabError::MalformedWire;
    if depth > MAX_SUBTAB_DEPTH {
        return Err(bad);
    }
    let escrow_id = r.read_array32()?;
    let principal_vk = decode_verifier_key(r)?;
    let principal_id = principal_vk.party_id();
    let total_budget = r.read_u64()?;
    let slashing_reserve = r.read_u64()?;
    let era_expiry = r.read_u64()?;
    let scope_ceiling = decode_ceiling(r)?;
    if r.read_u8()? != depth || (depth > 0 && slashing_reserve != 0) {
        return Err(bad);
    }
    let consensus_era = r.read_u64()?;
    let mut e = TabEscrowState::empty(
        escrow_id,
        principal_vk,
        total_budget,
        slashing_reserve,
        era_expiry,
        scope_ceiling,
        depth,
        consensus_era,
    );
    e.settled_payout = r.read_u64()?;
    e.released_slack = r.read_u64()?;
    e.slashed = r.read_u64()?;

    let mut prev_start: Option<u64> = None;
    for _ in 0..r.read_count()? {
        let start = r.read_u64()?;
        if prev_start.is_some_and(|p| start <= p) {
            return Err(bad);
        }
        prev_start = Some(start);
        let end = r.read_u64()?;
        let node_id = r.read_array32()?;
        let kind = IntervalKind::from_byte(r.read_u8()?).ok_or(bad)?;
        e.registry.insert(start, RegisteredInterval { end, node_id, kind });
    }

    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let allowance = decode_allowance(r)?;
        if prev.is_some_and(|p| allowance.allowance_id <= p) {
            return Err(bad);
        }
        prev = Some(allowance.allowance_id);
        allowance.validate()?;
        if !ct_eq_bytes(&allowance.tab_id, &escrow_id) || !ct_eq_bytes(&allowance.principal_id, &principal_id) {
            return Err(bad);
        }
        let highest_claimed_tick = r.read_u32()?;
        let highest_claimed_preimage = r.read_array32()?;
        let reclaim_initiated_era = match r.read_u8()? {
            0 => None,
            1 => Some(r.read_u64()?),
            _ => return Err(bad),
        };
        if highest_claimed_tick > allowance.scope.max_ticks {
            return Err(bad);
        }
        let reached = payword_iterate(
            &escrow_id,
            &allowance.payword_domain(),
            highest_claimed_preimage,
            highest_claimed_tick,
        );
        if !ct_eq_bytes(&reached, &allowance.pay_root) {
            return Err(TabError::InvalidPaywordPreimage);
        }
        e.open.insert(
            allowance.allowance_id,
            EscrowAllowanceRecord {
                allowance,
                highest_claimed_tick,
                highest_claimed_preimage,
                reclaim_initiated_era,
            },
        );
    }

    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let id = r.read_sorted_id(&mut prev)?;
        let budget_offset = r.read_u64()?;
        let cap_amount = r.read_u64()?;
        let final_tick = r.read_u32()?;
        let payout = r.read_u64()?;
        let slack_reclaimed = r.read_u64()?;
        let kind = CloseKind::from_byte(r.read_u8()?).ok_or(bad)?;
        e.closed.insert(
            id,
            ClosedAllowanceRecord {
                budget_offset,
                cap_amount,
                final_tick,
                payout,
                slack_reclaimed,
                kind,
            },
        );
    }

    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let grant = decode_subtab_grant(r)?;
        if prev.is_some_and(|p| grant.child_tab_id <= p) {
            return Err(bad);
        }
        prev = Some(grant.child_tab_id);
        grant.validate()?;
        if !ct_eq_bytes(&grant.parent_tab_id, &escrow_id) || !ct_eq_bytes(&grant.parent_principal_id, &principal_id) {
            return Err(bad);
        }
        let child = decode_escrow_body(r, depth + 1)?;
        if child.escrow_id != grant.child_tab_id
            || child.principal_vk != grant.child_principal_vk
            || child.scope_ceiling != grant.scope_ceiling
            || child.era_expiry != grant.era_expiry
        {
            return Err(bad);
        }
        e.sub_tabs.insert(
            grant.child_tab_id,
            SubTabEscrowRecord {
                grant,
                child: Box::new(child),
            },
        );
    }

    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let id = r.read_sorted_id(&mut prev)?;
        let budget_offset = r.read_u64()?;
        let budget = r.read_u64()?;
        let child_paid = r.read_u64()?;
        let refunded = r.read_u64()?;
        let kind = SubTabCloseKind::from_byte(r.read_u8()?).ok_or(bad)?;
        e.closed_sub_tabs.insert(
            id,
            ClosedSubTabRecord {
                budget_offset,
                budget,
                child_paid,
                refunded,
                kind,
            },
        );
    }

    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let id = r.read_sorted_id(&mut prev)?;
        e.revoked.insert(id);
    }
    let mut prev: Option<Digest32> = None;
    for _ in 0..r.read_count()? {
        let id = r.read_sorted_id(&mut prev)?;
        e.slashed_victims.insert(id);
    }
    Ok(e)
}

// ============================================================================
// Partitioned Bounded Counters: Tier 0 by Partition
// ============================================================================

/// 32-byte identifier of a silo holding a slice of a [`PartitionedCounterBook`].
pub type SiloId = [u8; 32];

/// One silo's bounded counter over a slice of a partitioned escrow.
///
/// [`Self::spend_local_silo`] reads and writes this counter only: no parent remainder, no other
/// silo, no registration round-trip. Its cap was taken out of the parent's unallocated budget
/// when the slice was split, so every silo spending up to its own cap keeps the sum of spends
/// within the parent budget whatever the other silos do (Lean
/// `Qsag.Cred.BoundedCounterSplit.Book.byzantine_payout_le_budget`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiloCounter {
    parent_id: TabId,
    silo_id: SiloId,
    cap: u64,
    spent: u64,
}

impl SiloCounter {
    #[inline]
    pub fn parent_id(&self) -> TabId {
        self.parent_id
    }

    #[inline]
    pub fn silo_id(&self) -> SiloId {
        self.silo_id
    }

    #[inline]
    pub fn cap(&self) -> u64 {
        self.cap
    }

    #[inline]
    pub fn spent(&self) -> u64 {
        self.spent
    }

    #[inline]
    pub fn remaining(&self) -> u64 {
        self.cap - self.spent
    }

    /// Spend `delta` against this slice (Lean `Slice.spendLocal`): a charge on the slice's
    /// Authmesh meter, refused unless `spent + delta <= cap` (`chargeFits64_iff`). Returns the
    /// slice's remaining allowance.
    pub fn spend_local_silo(&mut self, delta: u64) -> Result<u64, TabError> {
        let mut meter = Meter::at(self.spent);
        if !meter.charge_within(self.cap, delta) {
            return Err(TabError::SiloSliceExceeded);
        }
        self.spent = meter.spent();
        Ok(self.remaining())
    }
}

/// A slice as the parent book records it (Lean `Slice.live` / `Slice.closed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiloSlice {
    Live { cap: u64 },
    Closed { cap: u64, settled_spent: u64 },
}

/// The parent side of an escrow budget partitioned into silo slices (Lean
/// `Qsag.Cred.BoundedCounterSplit.Book`).
///
/// Invariant ([`Self::check_invariants`]): `remaining_parent + Σ live caps + Σ settled spends
/// = budget`. [`Self::split_silo_counters`] carves slices out of `remaining_parent`;
/// [`Self::reclaim_silo_slice`] closes one, settling `settled_spent <= cap` and returning exactly
/// `cap - settled_spent`. A silo id is never reissued, so a closed slice cannot be reopened.
///
/// The book partitions one budget it alone controls, for example the budget of a registered
/// sub-tab ([`TabEscrowState::register_sub_tab`]), whose own unspent remainder returns to its
/// parent through [`TabEscrowState::reclaim_sub_tab`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartitionedCounterBook {
    parent_id: TabId,
    budget: u64,
    remaining_parent: u64,
    slices: BTreeMap<SiloId, SiloSlice>,
}

impl PartitionedCounterBook {
    /// A book over `budget`, nothing split yet.
    pub fn new(parent_id: TabId, budget: u64) -> Self {
        Self { parent_id, budget, remaining_parent: budget, slices: BTreeMap::new() }
    }

    #[inline]
    pub fn parent_id(&self) -> TabId {
        self.parent_id
    }

    #[inline]
    pub fn budget(&self) -> u64 {
        self.budget
    }

    /// Unallocated parent budget.
    #[inline]
    pub fn remaining_parent(&self) -> u64 {
        self.remaining_parent
    }

    pub fn slice(&self, silo_id: &SiloId) -> Option<SiloSlice> {
        self.slices.get(silo_id).copied()
    }

    /// Split fresh slices `(silo_id, cap)` out of the unallocated budget, all or nothing
    /// (Lean `Book.splitMany`). Caps are positive, silo ids distinct and never used before, and
    /// `Σ cap <= remaining_parent`.
    pub fn split_silo_counters(&mut self, requests: &[(SiloId, u64)]) -> Result<Vec<SiloCounter>, TabError> {
        let mut total = 0u64;
        let mut seen = BTreeSet::new();
        for (silo_id, cap) in requests {
            if *cap == 0 {
                return Err(TabError::InvalidScope);
            }
            if self.slices.contains_key(silo_id) || !seen.insert(*silo_id) {
                return Err(TabError::DuplicateSilo);
            }
            total = total.checked_add(*cap).ok_or(TabError::BudgetOverflow)?;
        }
        if total > self.remaining_parent {
            return Err(TabError::InsufficientBudget);
        }
        self.remaining_parent -= total;
        Ok(requests
            .iter()
            .map(|&(silo_id, cap)| {
                self.slices.insert(silo_id, SiloSlice::Live { cap });
                SiloCounter { parent_id: self.parent_id, silo_id, cap, spent: 0 }
            })
            .collect())
    }

    /// Close `silo_id`'s live slice, settling `settled_spent` (its final counter, cooperative or
    /// adjudicated after expiry) and returning `cap - settled_spent` to the parent (Lean
    /// `Book.reclaim`). A settlement above the cap is refused, so a lying silo is paid at most its
    /// cap. Returns the amount returned.
    pub fn reclaim_silo_slice(&mut self, silo_id: &SiloId, settled_spent: u64) -> Result<u64, TabError> {
        let slice = self.slices.get_mut(silo_id).ok_or(TabError::UnknownSilo)?;
        let SiloSlice::Live { cap } = *slice else {
            return Err(TabError::UnknownSilo);
        };
        if settled_spent > cap {
            return Err(TabError::SettlementExceedsCap);
        }
        let returned = cap - settled_spent;
        *slice = SiloSlice::Closed { cap, settled_spent };
        self.remaining_parent += returned;
        Ok(returned)
    }

    /// Settled spend of closed slices.
    pub fn settled_spent(&self) -> u64 {
        self.slices
            .values()
            .map(|s| match s {
                SiloSlice::Live { .. } => 0,
                SiloSlice::Closed { settled_spent, .. } => *settled_spent,
            })
            .sum()
    }

    /// Caps of live slices.
    pub fn outstanding(&self) -> u64 {
        self.slices
            .values()
            .map(|s| match s {
                SiloSlice::Live { cap } => *cap,
                SiloSlice::Closed { .. } => 0,
            })
            .sum()
    }

    /// Check `remaining_parent + outstanding + settled_spent = budget` and every closed slice
    /// within its cap.
    pub fn check_invariants(&self) -> Result<(), TabError> {
        let mut committed = 0u64;
        for s in self.slices.values() {
            let c = match *s {
                SiloSlice::Live { cap } => cap,
                SiloSlice::Closed { cap, settled_spent } => {
                    if settled_spent > cap {
                        return Err(TabError::SettlementExceedsCap);
                    }
                    settled_spent
                }
            };
            committed = committed.checked_add(c).ok_or(TabError::BudgetOverflow)?;
        }
        if self.remaining_parent.checked_add(committed) != Some(self.budget) {
            return Err(TabError::BudgetOverflow);
        }
        Ok(())
    }
}

// ============================================================================
// Unit & Adversarial Test Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const RES: &[u8] = b"/v1/inference/chat";

    fn wots(seed: u8) -> TabSigner {
        TabSigner::wots_fanout64([seed; 32], Box::new(InMemorySlotStore::default()))
    }

    fn make_scope(payee_id: PartyId, unit_price: u64, max_ticks: u32, era_ttl: u64) -> AllowanceScope {
        AllowanceScope::new(
            payee_id,
            b"/v1/inference/",
            &[b"read_doc", b"search_index", b"read_doc"],
            unit_price,
            max_ticks,
            era_ttl,
        )
        .unwrap()
    }

    fn req(resource: &[u8]) -> RequestContext<'_> {
        RequestContext {
            resource,
            tool_name: b"read_doc",
        }
    }

    fn open(signer: &TabSigner, budget: u64, reserve: u64, expiry: u64) -> (Tab, TabEscrowState) {
        let terms = TabEscrowTerms {
            principal_vk: signer.verifier_key(),
            escrow_nonce: [0x5A; 32],
            total_budget: budget,
            slashing_reserve: reserve,
            open_era: 0,
            era_expiry: expiry,
        };
        (Tab::new(&terms), TabEscrowState::open(&terms).unwrap())
    }

    /// Issue from `tab`, bind the worker's PayWord chain, and register in `escrow`.
    fn grant_registered(
        tab: &mut Tab,
        escrow: &mut TabEscrowState,
        signer: &mut TabSigner,
        worker_id: PartyId,
        scope: AllowanceScope,
        claim_grace: u64,
        seed: u8,
    ) -> (AllowancePayer, SignedAllowance) {
        let chain = tab.preview_next_payword_domain(&worker_id, &scope.payee_id);
        let (mut payer, root) = AllowancePayer::new(tab.tab_id(), chain, scope.max_ticks, [seed; 32]).unwrap();
        let signed = tab
            .grant_allowance(signer, worker_id, scope, claim_grace, root, escrow.consensus_era())
            .unwrap();
        payer.bind_allowance(&signed.allowance).unwrap();
        escrow.register_allowance(&signed).unwrap();
        (payer, signed)
    }

    /// Re-sign `base` after `mutate`, recomputing cap and identifier (an adversarial signer).
    fn forge(signer: &mut TabSigner, base: &SignedAllowance, mutate: impl FnOnce(&mut Allowance)) -> SignedAllowance {
        let mut a = base.allowance.clone();
        mutate(&mut a);
        if let Ok(cap) = a.scope.cap_amount() {
            a.cap_amount = cap;
        }
        a.allowance_id = derive_allowance_id(&a);
        let signature = signer.sign(DOM_ALLOWANCE_GRANT, &a.signing_digest()).unwrap();
        SignedAllowance {
            allowance: a,
            principal_vk: signer.verifier_key(),
            signature,
        }
    }

    fn verifier(signed: &SignedAllowance, payee: &PartyId, escrow: &TabEscrowState) -> AllowancePayeeVerifier {
        AllowancePayeeVerifier::from_registered_allowance(signed, payee, escrow, TickVerifyLimits::default()).unwrap()
    }

    #[test]
    fn tab_wots_hypertree_rotates_after_64_and_rejects_tampering() {
        let pk_seed = [0x3Cu8; 32];
        let pk_w = bytes32_to_u64x4(&pk_seed);
        let payloads_bytes: [[u8; 32]; 4] = core::array::from_fn(|i| [0x10 + i as u8; 32]);
        let payloads_w: [[u64; 4]; 4] = core::array::from_fn(|i| bytes32_to_u64x4(&payloads_bytes[i]));
        let metas_bytes: [[u8; 8]; 4] = core::array::from_fn(|i| [7, i as u8, 2, 0, 1, 2, 3, 4]);
        let metas_w: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(metas_bytes[i]));
        let simd_out = shake256_block80_x4(TAG_WOTS_CHAIN, &pk_w, metas_w, &payloads_w);
        for i in 0..4 {
            let scalar = shake256_block80_scalar(TAG_WOTS_CHAIN, &pk_seed, metas_bytes[i], &payloads_bytes[i]);
            assert_eq!(u64x4_to_bytes32(&simd_out[i]), scalar);
        }

        let mut key = TabAuthorityKey::from_seed([0xA5; 32], Box::new(InMemorySlotStore::default()));
        let pk = key.authority_pk();
        assert_eq!(key.remaining_signatures().unwrap(), FANOUT_TOTAL_SIGNATURES as u32);
        for i in 0..=FANOUT_SLOTS {
            let msg = [i as u8; 32];
            let sig = key.sign_next_slot(DOM_ALLOWANCE_GRANT, &msg).unwrap();
            assert_eq!((usize::from(sig.subtree), usize::from(sig.leaf.slot)), (i / 64, i % 64));
            assert!(verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &sig));
            if i % 63 != 0 && i != FANOUT_SLOTS {
                continue;
            }
            assert!(!verify_wots_fanout64(&pk, DOM_SUBTAB_GRANT, &msg, &sig));
            let mut bad_msg = msg;
            bad_msg[0] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &bad_msg, &sig));
            let mut bad = sig.clone();
            bad.leaf.chains[0][0] ^= 0x80;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad));
            let mut bad = sig.clone();
            bad.leaf.auth_path[3][17] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad));
            let mut bad = sig.clone();
            bad.subtree_cert.chains[9][1] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad));
            let mut bad = sig.clone();
            bad.subtree ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad));
            let mut bad = sig.clone();
            bad.subtree_pk[0] ^= 1;
            assert!(!verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &msg, &bad));
        }
        assert_eq!(key.used_slots(0).unwrap(), u64::MAX);
        assert_eq!(key.used_slots(1).unwrap(), 1);
        assert_eq!(key.remaining_signatures().unwrap(), (FANOUT_TOTAL_SIGNATURES - FANOUT_SLOTS - 1) as u32);
        assert_eq!(key.sign_slot(0, 17, DOM_ALLOWANCE_GRANT, &[9; 32]), Err(TabError::SlotAlreadyUsed(17)));
        assert_eq!(key.sign_slot(0, 64, DOM_ALLOWANCE_GRANT, &[9; 32]), Err(TabError::InvalidSlot(64)));
        assert_eq!(key.sign_slot(64, 0, DOM_ALLOWANCE_GRANT, &[9; 32]), Err(TabError::InvalidSlot(64)));
    }

    #[test]
    fn file_slots_fill_sparse_holes_across_handles() {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(std::format!("tab-slot-store-{}-{nanos}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let mut first = FileSlotStore::open(&dir).unwrap();
        let tree = [8; 32];
        for slot in [0, 2, 63] {
            first.reserve_slot(&tree, slot).unwrap();
        }
        let mut second = FileSlotStore::open(&dir).unwrap();
        assert_eq!(second.reserve_next_slot(&tree), Ok(1));
        let fill = |mut store: FileSlotStore| {
            let mut acquired = 0u64;
            loop {
                match store.reserve_next_slot(&tree) {
                    Ok(slot) => acquired |= 1u64 << slot,
                    Err(TabError::AuthoritySlotsExhausted) => return acquired,
                    Err(e) => panic!("reservation failed: {e:?}"),
                }
            }
        };
        std::thread::scope(|scope| {
            let other = scope.spawn(|| fill(second));
            let left = fill(first);
            let right = other.join().unwrap();
            assert_eq!(left & right, 0);
            assert_eq!(left | right, (1u64 << 63) - 8);
        });
        let mut reopened = FileSlotStore::open(&dir).unwrap();
        assert_eq!(reopened.used_slots(&tree), Ok(u64::MAX));
        assert_eq!(reopened.reserve_next_slot(&tree), Err(TabError::AuthoritySlotsExhausted));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn tab_wots_restart_never_reuses_a_persisted_slot() {
        // Same seed, same durable store across a "restart": the second process continues at slot 1.
        let mut first = TabAuthorityKey::from_seed([0xC7; 32], Box::new(InMemorySlotStore::default()));
        let pk = first.authority_pk();
        let a = first.sign_next_slot(DOM_ALLOWANCE_GRANT, &[1; 32]).unwrap();
        let store = first.into_slot_store();
        let mut restarted = TabAuthorityKey::from_seed([0xC7; 32], store);
        let b = restarted.sign_next_slot(DOM_ALLOWANCE_GRANT, &[2; 32]).unwrap();
        assert_eq!((a.subtree, a.leaf.slot, b.subtree, b.leaf.slot), (0, 0, 0, 1));
        assert!(verify_wots_fanout64(&pk, DOM_ALLOWANCE_GRANT, &[2; 32], &b));
        assert_eq!(restarted.sign_slot(0, 0, DOM_ALLOWANCE_GRANT, &[3; 32]), Err(TabError::SlotAlreadyUsed(0)));

        // File store: two independent handles on one directory never hand out the same slot,
        // and a key rebuilt over the directory continues after the persisted reservations.
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(std::format!("tab-slots-{}-{nanos}", std::process::id()));
        let tree = [0x42u8; 32];
        let mut h1 = FileSlotStore::open(&dir).unwrap();
        let mut h2 = FileSlotStore::open(&dir).unwrap();
        assert_eq!(h1.reserve_next_slot(&tree), Ok(0));
        assert_eq!(h2.reserve_next_slot(&tree), Ok(1));
        assert_eq!(h1.reserve_slot(&tree, 1), Err(TabError::SlotAlreadyUsed(1)));
        assert_eq!(h2.used_slots(&tree), Ok(0b11));
        assert_eq!(h1.reserve_slot(&tree, 64), Err(TabError::InvalidSlot(64)));

        let mut k1 = TabAuthorityKey::from_seed([0xC8; 32], Box::new(FileSlotStore::open(&dir).unwrap()));
        let s1 = k1.sign_next_slot(DOM_ALLOWANCE_GRANT, &[4; 32]).unwrap();
        drop(k1);
        let mut k2 = TabAuthorityKey::from_seed([0xC8; 32], Box::new(FileSlotStore::open(&dir).unwrap()));
        let s2 = k2.sign_next_slot(DOM_ALLOWANCE_GRANT, &[5; 32]).unwrap();
        assert_eq!((s1.leaf.slot, s2.leaf.slot), (0, 1));
        assert_eq!(k2.used_slots(0), Ok(0b11));
        std::fs::remove_dir_all(&dir).unwrap();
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
        let PqSignature::MlDsa44(mut raw) = sig else {
            panic!("expected ML-DSA-44 signature");
        };
        raw[10] ^= 0x01;
        assert!(!vk.verify(DOM_ALLOWANCE_GRANT, &digest, &PqSignature::MlDsa44(raw)));
    }

    #[test]
    fn tab_ten_worker_fanout_escrow_conservation_and_overgrant_rejected() {
        let mut coord = wots(0x11);
        let (mut tab, mut escrow) = open(&coord, 10_000, 0, 100);
        escrow.advance_era(1).unwrap();
        let mut payees: Vec<TabSigner> = (0..10u8)
            .map(|i| if i % 2 == 0 { TabSigner::mldsa44([0x20 + i; 32]) } else { wots(0x20 + i) })
            .collect();
        let mut payers = Vec::new();
        let mut verifiers = Vec::new();
        for (i, payee) in payees.iter().enumerate() {
            let scope = make_scope(payee.party_id(), 10, 100, 50);
            let (payer, signed) =
                grant_registered(&mut tab, &mut escrow, &mut coord, [0x80 + i as u8; 32], scope, 10, 0x50 + i as u8);
            assert_eq!(signed.allowance.budget_offset, 1_000 * i as u64);
            verifiers.push(verifier(&signed, &payee.party_id(), &escrow));
            payers.push(payer);
        }
        assert_eq!(tab.available_budget(), 0);
        assert_eq!(escrow.locked_budget().unwrap(), 10_000);
        let extra = make_scope(payees[0].party_id(), 1, 1, 50);
        assert_eq!(
            tab.grant_allowance(&mut coord, [0xEE; 32], extra, 10, [0xAA; 32], 1),
            Err(TabError::InsufficientBudget)
        );
        if let TabSigner::WotsFanout64(ref k) = coord {
            assert_eq!(k.used_slots(0).unwrap(), (1u64 << 10) - 1);
        }

        let mut expected = 0u64;
        for i in 0..10usize {
            let ticks = ((i + 1) * 7) as u32;
            let tick = payers[i].issue_tick(ticks).unwrap();
            assert_eq!(verifiers[i].verify_tick(&tick, &req(RES), 5).unwrap(), ticks);
            let receipt = verifiers[i].sign_early_close(&mut payees[i]).unwrap();
            let s = escrow.settle_cooperative_close(&receipt).unwrap();
            assert_eq!(s.payout, u64::from(ticks) * 10);
            assert_eq!(s.slack_reclaimed, 1_000 - s.payout);
            expected += s.payout;
            escrow.check_invariants().unwrap();
        }
        assert_eq!(escrow.settled_payout(), expected);
        assert_eq!(escrow.released_slack(), 10_000 - expected);
        assert_eq!(escrow.locked_budget().unwrap(), 0);
    }

    #[test]
    fn tab_payword_caveats_expected_payee_registration_and_tick_dos_cap() {
        let mut coord = TabSigner::mldsa44([0x31; 32]);
        let payee = TabSigner::mldsa44([0x32; 32]);
        let (mut tab, mut escrow) = open(&coord, 2_000_000, 0, 200);
        escrow.advance_era(10).unwrap();
        let scope = make_scope(payee.party_id(), 5, 150, 80);
        let (mut payer, signed) = grant_registered(&mut tab, &mut escrow, &mut coord, [0x77; 32], scope, 20, 0x9A);

        let domain = signed.allowance.payword_domain();
        let mut naive = [0x9A; 32];
        for _ in 0..150 {
            naive = payword_step(&tab.tab_id(), &domain, &naive);
        }
        assert_eq!(naive, signed.allowance.pay_root);

        let limits = TickVerifyLimits { max_step_ticks: 64 };
        assert_eq!(
            AllowancePayeeVerifier::from_registered_allowance(&signed, &[0xFF; 32], &escrow, limits),
            Err(TabError::PayeeKeyMismatch)
        );
        let mut late = escrow.clone();
        late.advance_era(81).unwrap();
        assert_eq!(
            AllowancePayeeVerifier::from_registered_allowance(&signed, &payee.party_id(), &late, limits),
            Err(TabError::AllowanceExpired)
        );
        // A validly signed allowance the escrow never registered is not served.
        let scope_u = make_scope(payee.party_id(), 5, 10, 80);
        let unregistered = tab.grant_allowance(&mut coord, [0x78; 32], scope_u, 20, [0; 32], 10).unwrap();
        assert_eq!(
            AllowancePayeeVerifier::from_registered_allowance(&unregistered, &payee.party_id(), &escrow, limits),
            Err(TabError::NotRegistered)
        );

        let mut v = AllowancePayeeVerifier::from_registered_allowance(&signed, &payee.party_id(), &escrow, limits).unwrap();
        let t1 = payer.next_tick().unwrap();
        assert_eq!(v.verify_tick(&t1, &req(b"/v1/inference/embed"), 10), Ok(1));
        assert_eq!(v.verify_tick(&t1, &req(b"/v1/inference/embed"), 10), Err(TabError::StaleOrReplayTick));
        let t2 = payer.next_tick().unwrap();
        assert_eq!(v.verify_tick(&t2, &req(b"/v2/admin/delete"), 10), Err(TabError::ScopeCaveatDenied));
        let shell = RequestContext {
            resource: b"/v1/inference/embed",
            tool_name: b"shell_exec",
        };
        assert_eq!(v.verify_tick(&t2, &shell, 10), Err(TabError::ScopeCaveatDenied));
        assert_eq!(v.verify_tick(&t2, &req(b"/v1/inference/embed"), 81), Err(TabError::AllowanceExpired));
        let mut bad_t2 = t2;
        bad_t2.preimage[0] ^= 1;
        assert_eq!(v.verify_tick(&bad_t2, &req(RES), 10), Err(TabError::InvalidPaywordPreimage));
        assert_eq!(v.verify_tick(&t2, &req(RES), 10), Ok(1));

        let t65 = payer.issue_tick(65).unwrap();
        assert_eq!(v.verify_tick(&t65, &req(RES), 50), Ok(63));
        // Garbage 65-step jump is refused before any hashing.
        let garbage = TabTickFrame {
            tick: 130,
            preimage: [0xEE; 32],
            ..t65
        };
        assert_eq!(v.verify_tick(&garbage, &req(RES), 50), Err(TabError::TickStepTooLarge));
        let t129 = payer.issue_tick(129).unwrap();
        assert_eq!(v.verify_tick(&t129, &req(RES), 50), Ok(64));
        let t150 = payer.issue_tick(150).unwrap();
        assert_eq!(v.verify_tick(&t150, &req(RES), 50), Ok(21));
        assert_eq!(v.accrued_payout(), Ok(750));
        assert_eq!(payer.next_tick(), Err(TabError::TickExceedsMax));

        // u32::MAX tick DoS: a maximal allowance plus a garbage tick costs zero hashes.
        let big = make_scope(payee.party_id(), 1, MAX_ALLOWANCE_TICKS, 80);
        let (_p, big_signed) = grant_registered(&mut tab, &mut escrow, &mut coord, [0x79; 32], big, 20, 0x9B);
        let mut vb = verifier(&big_signed, &payee.party_id(), &escrow);
        let mut dos = TabTickFrame {
            tab_id: tab.tab_id(),
            allowance_id: big_signed.allowance.allowance_id,
            tick: u32::MAX,
            preimage: [0x13; 32],
        };
        assert_eq!(vb.verify_tick(&dos, &req(RES), 11), Err(TabError::TickExceedsMax));
        dos.tick = MAX_ALLOWANCE_TICKS;
        assert_eq!(vb.verify_tick(&dos, &req(RES), 11), Err(TabError::TickStepTooLarge));
        assert_eq!(vb.highest_tick(), 0);
        assert!(make_scope(payee.party_id(), 1, 1, 80).cap_amount().is_ok());
        assert_eq!(
            AllowanceScope::new(payee.party_id(), b"/", &[b"t"], 1, MAX_ALLOWANCE_TICKS + 1, 80),
            Err(TabError::InvalidScope)
        );
    }

    #[test]
    fn tab_compromised_worker_unilateral_zero_stitch_rejected() {
        let mut coord = wots(0x61);
        let mut payee = TabSigner::mldsa44([0x62; 32]);
        let mut worker = wots(0x63);
        let mut worker_mldsa = TabSigner::mldsa44([0x64; 32]);
        let (mut tab, mut escrow) = open(&coord, 1_000, 0, 100);
        escrow.advance_era(1).unwrap();
        let scope = make_scope(payee.party_id(), 100, 10, 40);
        let (mut payer, signed) = grant_registered(&mut tab, &mut escrow, &mut coord, worker.party_id(), scope, 10, 0x65);
        let aid = signed.allowance.allowance_id;
        let tab_id = tab.tab_id();
        let pay_root = signed.allowance.pay_root;
        let mut v = verifier(&signed, &payee.party_id(), &escrow);
        let full = payer.issue_tick(10).unwrap();
        v.verify_tick(&full, &req(RES), 2).unwrap();
        assert_eq!(v.accrued_payout(), Ok(1_000));

        let zero = EarlyCloseReceipt::signing_digest(&tab_id, &aid, 0, &pay_root);
        let forged_1 = EarlyCloseReceipt {
            tab_id,
            allowance_id: aid,
            final_tick: 0,
            final_preimage: pay_root,
            payee_vk: worker.verifier_key(),
            payee_sig: worker.sign(DOM_EARLY_CLOSE_PAYEE, &zero).unwrap(),
            worker_ack: None,
        };
        assert_eq!(escrow.settle_cooperative_close(&forged_1), Err(TabError::PayeeKeyMismatch));
        let forged_2 = EarlyCloseReceipt {
            payee_vk: payee.verifier_key(),
            payee_sig: worker_mldsa.sign(DOM_EARLY_CLOSE_PAYEE, &zero).unwrap(),
            ..forged_1.clone()
        };
        assert_eq!(escrow.settle_cooperative_close(&forged_2), Err(TabError::InvalidPayeeSignature));

        let worker_id = worker.party_id();
        let mut honest = v.sign_early_close(&mut payee).unwrap();
        let mut bad_ack = honest.clone();
        bad_ack.attach_worker_ack(&mut worker, &worker_id).unwrap();
        if let Some((_, PqSignature::WotsFanout64(ref mut ws))) = bad_ack.worker_ack {
            ws.leaf.chains[5][0] ^= 0xFF;
        }
        assert_eq!(escrow.settle_cooperative_close(&bad_ack), Err(TabError::InvalidWorkerSignature));

        assert_eq!(escrow.settle_payee_voucher(&v.current_voucher()), Ok(10));
        let stale_zero = EarlyCloseReceipt {
            payee_vk: payee.verifier_key(),
            payee_sig: payee.sign(DOM_EARLY_CLOSE_PAYEE, &zero).unwrap(),
            ..forged_1
        };
        assert_eq!(escrow.settle_cooperative_close(&stale_zero), Err(TabError::FinalTickBelowClaimed));

        honest.attach_worker_ack(&mut worker, &worker_id).unwrap();
        let s = escrow.settle_cooperative_close(&honest).unwrap();
        assert_eq!((s.final_tick, s.payout, s.slack_reclaimed), (10, 1_000, 0));
        escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_malicious_payee_overclaim_without_preimage_rejected() {
        let mut coord = TabSigner::mldsa44([0x71; 32]);
        let mut payee = TabSigner::mldsa44([0x72; 32]);
        let (mut tab, mut escrow) = open(&coord, 1_000, 0, 100);
        let scope = make_scope(payee.party_id(), 100, 10, 40);
        let (_payer, signed) = grant_registered(&mut tab, &mut escrow, &mut coord, [0x73; 32], scope, 10, 0x74);
        let aid = signed.allowance.allowance_id;
        let fake = [0xDE; 32];
        let digest = EarlyCloseReceipt::signing_digest(&tab.tab_id(), &aid, 10, &fake);
        let overclaim = EarlyCloseReceipt {
            tab_id: tab.tab_id(),
            allowance_id: aid,
            final_tick: 10,
            final_preimage: fake,
            payee_vk: payee.verifier_key(),
            payee_sig: payee.sign(DOM_EARLY_CLOSE_PAYEE, &digest).unwrap(),
            worker_ack: None,
        };
        assert_eq!(escrow.settle_cooperative_close(&overclaim), Err(TabError::InvalidPaywordPreimage));
        let voucher = TabTickVoucher {
            tab_id: tab.tab_id(),
            allowance_id: aid,
            tick: 10,
            preimage: fake,
        };
        assert_eq!(escrow.settle_payee_voucher(&voucher), Err(TabError::InvalidPaywordPreimage));
    }

    #[test]
    fn tab_replay_double_close_and_voucher_idempotency() {
        let mut coord = wots(0x81);
        let mut payee = wots(0x82);
        let (mut tab, mut escrow) = open(&coord, 2_000, 0, 100);
        let scope = make_scope(payee.party_id(), 50, 20, 40);
        let (mut payer, signed) = grant_registered(&mut tab, &mut escrow, &mut coord, [0x83; 32], scope, 10, 0x84);
        let aid = signed.allowance.allowance_id;
        let mut v = verifier(&signed, &payee.party_id(), &escrow);
        v.verify_tick(&payer.issue_tick(5).unwrap(), &req(RES), 2).unwrap();
        let v5 = v.current_voucher();
        v.verify_tick(&payer.issue_tick(12).unwrap(), &req(RES), 3).unwrap();
        let v12 = v.current_voucher();
        assert_eq!(escrow.settle_payee_voucher(&v12), Ok(12));
        assert_eq!(escrow.settle_payee_voucher(&v5), Ok(12));
        assert_eq!(escrow.settle_payee_voucher(&v12), Ok(12));
        let mut bad_v5 = v5;
        bad_v5.preimage[3] ^= 1;
        assert_eq!(escrow.settle_payee_voucher(&bad_v5), Err(TabError::InvalidPaywordPreimage));
        let receipt = v.sign_early_close(&mut payee).unwrap();
        assert_eq!(v.sign_early_close(&mut payee), Err(TabError::AllowanceAlreadyClosed));
        let s = escrow.settle_cooperative_close(&receipt).unwrap();
        assert_eq!((s.payout, s.slack_reclaimed), (600, 400));
        assert_eq!(escrow.settle_cooperative_close(&receipt), Err(TabError::AllowanceAlreadyClosed));
        escrow.advance_era(60).unwrap();
        assert_eq!(escrow.initiate_expiry_reclaim(&aid), Err(TabError::AllowanceAlreadyClosed));
        assert_eq!(escrow.settle_payee_voucher(&v12), Err(TabError::AllowanceAlreadyClosed));
        assert_eq!(escrow.register_allowance(&signed), Err(TabError::DuplicateAllowanceId));
    }

    #[test]
    fn tab_hostile_payer_cannot_steal_voucher_via_clock_or_reclaim() {
        let mut coord = TabSigner::mldsa44([0x91; 32]);
        let payee = TabSigner::mldsa44([0x92; 32]);
        let (mut tab, mut escrow) = open(&coord, 2_000, 0, 100);
        escrow.advance_era(1).unwrap();

        // Zero claim grace is refused by the issuer and, when forged, by the escrow.
        let scope = make_scope(payee.party_id(), 100, 10, 30);
        assert_eq!(
            tab.grant_allowance(&mut coord, [0xA1; 32], scope.clone(), 0, [0; 32], 1),
            Err(TabError::ClaimGraceTooShort)
        );
        let (mut payer, signed) = grant_registered(&mut tab, &mut escrow, &mut coord, [0xA1; 32], scope, 5, 0x93);
        let aid = signed.allowance.allowance_id;
        let no_grace = forge(&mut coord, &signed, |a| {
            a.claim_grace = 0;
            a.budget_offset = 1_000;
        });
        assert_eq!(escrow.register_allowance(&no_grace), Err(TabError::ClaimGraceTooShort));

        let mut v = verifier(&signed, &payee.party_id(), &escrow);
        v.verify_tick(&payer.issue_tick(7).unwrap(), &req(RES), 2).unwrap();
        let voucher = v.current_voucher();

        // Within era_ttl + claim_grace = 35 no reclaim can even be initiated.
        escrow.advance_era(35).unwrap();
        assert_eq!(escrow.initiate_expiry_reclaim(&aid), Err(TabError::ExpiryGraceNotElapsed));
        assert_eq!(escrow.finalize_expiry_reclaim(&aid), Err(TabError::ReclaimNotInitiated));

        // A payer who seizes the clock and jumps it to u64::MAX still cannot finalize a zero payout:
        // the challenge window cannot close, the voucher still lands, and the payee closes at 700.
        let mut hostile = escrow.clone();
        hostile.advance_era(u64::MAX).unwrap();
        assert_eq!(hostile.advance_era(5), Err(TabError::ConsensusEraRegression));
        assert_eq!(hostile.initiate_expiry_reclaim(&aid), Err(TabError::InvalidExpiry));
        assert_eq!(hostile.finalize_expiry_reclaim(&aid), Err(TabError::ReclaimNotInitiated));
        assert_eq!(hostile.settle_payee_voucher(&voucher), Ok(7));
        let mut payee_signer = TabSigner::mldsa44([0x92; 32]);
        let receipt = v.clone().sign_early_close(&mut payee_signer).unwrap();
        assert_eq!(hostile.settle_cooperative_close(&receipt).map(|s| s.payout), Ok(700));

        // Neutral clock: initiation at 36 opens a challenge window during which the voucher lands.
        escrow.advance_era(36).unwrap();
        assert_eq!(escrow.initiate_expiry_reclaim(&aid), Ok(37));
        assert_eq!(escrow.initiate_expiry_reclaim(&aid), Err(TabError::ReclaimAlreadyInitiated));
        assert_eq!(escrow.finalize_expiry_reclaim(&aid), Err(TabError::ChallengeWindowOpen));
        assert_eq!(escrow.settle_payee_voucher(&voucher), Ok(7));
        escrow.advance_era(37).unwrap();
        let s = escrow.finalize_expiry_reclaim(&aid).unwrap();
        assert_eq!((s.kind, s.final_tick, s.payout, s.slack_reclaimed), (CloseKind::ExpiredReclaim, 7, 700, 300));
        escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_sibling_reclaim_after_restart_preserves_voucher_and_interval() {
        let mut issuer = TabSigner::mldsa44([1; 32]);
        let a = TabSigner::mldsa44([2; 32]).party_id();
        let b = TabSigner::mldsa44([3; 32]).party_id();
        let (mut tab, mut escrow) = open(&issuer, 100, 0, 100);
        escrow.advance_era(1).unwrap();
        let (_, first) = grant_registered(&mut tab, &mut escrow, &mut issuer, [4; 32], make_scope(a, 10, 6, 80), 5, 5);
        let mut before_b = tab.clone();
        let (mut payer, second) =
            grant_registered(&mut tab, &mut escrow, &mut issuer, [6; 32], make_scope(b, 10, 4, 30), 5, 7);
        assert_eq!((first.allowance.budget_offset, second.allowance.budget_offset), (0, 60));
        let id = second.allowance.allowance_id;
        let mut payee = verifier(&second, &b, &escrow);
        payee.verify_tick(&payer.issue_tick(3).unwrap(), &req(RES), 2).unwrap();
        let voucher = payee.current_voucher();

        // The caller stopped waiting. B still holds a claim on its registered interval.
        escrow.advance_era(35).unwrap();
        assert_eq!(escrow.initiate_expiry_reclaim(&id), Err(TabError::ExpiryGraceNotElapsed));
        escrow.advance_era(36).unwrap();
        assert_eq!(escrow.initiate_expiry_reclaim(&id), Ok(37));
        let mut escrow = TabEscrowState::from_wire(&escrow.to_wire()).unwrap();
        assert_eq!(escrow.locked_budget(), Ok(100));
        assert_eq!(escrow.finalize_expiry_reclaim(&id), Err(TabError::ChallengeWindowOpen));
        assert_eq!(escrow.settle_payee_voucher(&voucher), Ok(3));
        assert_eq!(escrow.settle_payee_voucher(&voucher), Ok(3));
        escrow.advance_era(37).unwrap();
        let settled = escrow.finalize_expiry_reclaim(&id).unwrap();
        assert_eq!((settled.payout, settled.slack_reclaimed), (30, 10));
        assert_eq!(escrow.locked_budget(), Ok(60));

        // Released slack cannot be reissued from a stale issuer snapshot.
        let replacement = before_b
            .grant_allowance(&mut issuer, [8; 32], make_scope(b, 10, 1, 80), 5, [9; 32], 37)
            .unwrap();
        assert_eq!(escrow.register_allowance(&replacement), Err(TabError::BudgetPartitionOverlap));
        before_b.sync_capacity(&escrow).unwrap();
        assert_eq!(before_b.available_budget(), 0);
        escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_sibling_double_grant_refused_by_partition_and_slashed() {
        let mut coord = TabSigner::mldsa44([0xA1; 32]);
        let p1 = TabSigner::mldsa44([0xA2; 32]);
        let p2 = TabSigner::mldsa44([0xA3; 32]);
        let (mut tab_a, mut escrow) = open(&coord, 1_000, 600, 100);
        // A stateless equivocating signer runs two issuers over the same escrow.
        let mut tab_b = tab_a.clone();
        let mut tab_c = tab_a.clone();
        let a1 = tab_a
            .grant_allowance(&mut coord, [0xB1; 32], make_scope(p1.party_id(), 10, 100, 50), 5, [1; 32], 0)
            .unwrap();
        let a2 = tab_b
            .grant_allowance(&mut coord, [0xB2; 32], make_scope(p2.party_id(), 10, 100, 50), 5, [2; 32], 0)
            .unwrap();
        tab_c
            .grant_allowance(&mut coord, [0xB3; 32], make_scope(p2.party_id(), 10, 50, 50), 5, [3; 32], 0)
            .unwrap();
        let a3 = tab_c
            .grant_allowance(&mut coord, [0xB3; 32], make_scope(p2.party_id(), 10, 20, 50), 5, [4; 32], 0)
            .unwrap();
        assert_eq!((a1.allowance.budget_offset, a2.allowance.budget_offset, a3.allowance.budget_offset), (0, 0, 500));

        escrow.register_allowance(&a1).unwrap();
        assert_eq!(escrow.register_allowance(&a2), Err(TabError::BudgetPartitionOverlap));
        assert_eq!(escrow.register_allowance(&a3), Err(TabError::BudgetPartitionOverlap));
        assert_eq!(
            AllowancePayeeVerifier::from_registered_allowance(&a2, &p2.party_id(), &escrow, TickVerifyLimits::default()),
            Err(TabError::NotRegistered)
        );
        // Out-of-range interval: refused offline and by the escrow.
        let beyond = forge(&mut coord, &a1, |a| a.budget_offset = 900);
        let none = EraRevocationSet::new(0);
        assert_eq!(
            verify_delegation_chain(escrow.principal_vk(), &escrow.escrow_id(), 1_000, 100, &[], &beyond, &none),
            Err(TabError::DelegationChainInvalid)
        );
        assert_eq!(escrow.register_allowance(&beyond), Err(TabError::BudgetPartitionOutOfRange));
        assert!(escrow.registered_volume().unwrap() <= escrow.total_budget());

        let slash = escrow
            .slash_equivocation(&EquivocationEvidence {
                first: a1.clone(),
                victim: a2.clone(),
            })
            .unwrap();
        assert_eq!((slash.beneficiary_payee_id, slash.amount), (p2.party_id(), 600));
        assert_eq!(
            escrow.slash_equivocation(&EquivocationEvidence {
                first: a1.clone(),
                victim: a2.clone(),
            }),
            Err(TabError::EquivocationEvidenceInvalid)
        );
        assert_eq!(
            escrow.slash_equivocation(&EquivocationEvidence {
                first: a2,
                victim: a1.clone(),
            }),
            Err(TabError::EquivocationEvidenceInvalid)
        );
        let s3 = escrow
            .slash_equivocation(&EquivocationEvidence { first: a1, victim: a3 })
            .unwrap();
        assert_eq!(s3.amount, 0);
        assert_eq!(escrow.slashed(), 600);
        escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_crashed_workers_two_phase_reclaim() {
        let mut coord = wots(0x95);
        let payee = TabSigner::mldsa44([0x96; 32]);
        let (mut tab, mut escrow) = open(&coord, 2_000, 0, 100);
        escrow.advance_era(1).unwrap();
        let (mut pa, sa) =
            grant_registered(&mut tab, &mut escrow, &mut coord, [0xA1; 32], make_scope(payee.party_id(), 100, 10, 30), 5, 0x93);
        let (_pb, sb) =
            grant_registered(&mut tab, &mut escrow, &mut coord, [0xB1; 32], make_scope(payee.party_id(), 100, 10, 30), 5, 0x94);
        let (ida, idb) = (sa.allowance.allowance_id, sb.allowance.allowance_id);
        let mut va = verifier(&sa, &payee.party_id(), &escrow);
        va.verify_tick(&pa.issue_tick(3).unwrap(), &req(RES), 10).unwrap();
        escrow.advance_era(35).unwrap();
        assert_eq!(escrow.settle_payee_voucher(&va.current_voucher()), Ok(3));
        escrow.advance_era(36).unwrap();
        escrow.initiate_expiry_reclaim(&ida).unwrap();
        escrow.initiate_expiry_reclaim(&idb).unwrap();
        escrow.advance_era(37).unwrap();
        let s_a = escrow.finalize_expiry_reclaim(&ida).unwrap();
        let s_b = escrow.finalize_expiry_reclaim(&idb).unwrap();
        assert_eq!((s_a.final_tick, s_a.payout, s_a.slack_reclaimed), (3, 300, 700));
        assert_eq!((s_b.final_tick, s_b.payout, s_b.slack_reclaimed), (0, 0, 1_000));
        assert_eq!((escrow.settled_payout(), escrow.released_slack()), (300, 1_700));
        assert_eq!(escrow.finalize_expiry_reclaim(&ida), Err(TabError::AllowanceAlreadyClosed));
        escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_delegation_tree_ceiling_revocation_and_sub_tab_reclaim() {
        let mut root = wots(0xB1);
        let mut mid = TabSigner::mldsa44([0xB2; 32]);
        let payee = TabSigner::mldsa44([0xB3; 32]);
        let (mut root_tab, mut root_escrow) = open(&root, 5_000, 0, 100);
        root_escrow.advance_era(1).unwrap();
        let ceiling = SubTabScopeCeiling {
            pinned_payee_id: Some(payee.party_id()),
            resource_prefix: b"/v1/".to_vec(),
            tool_allowlist: Some(canonical_tool_allowlist(&[b"read_doc", b"search_index"]).unwrap()),
            max_unit_price: 50,
        };
        assert_eq!(
            root_tab.grant_sub_tab(&mut root, mid.verifier_key(), 1_500, 60, 0, ceiling.clone(), 1),
            Err(TabError::ClaimGraceTooShort)
        );
        let sub = root_tab
            .grant_sub_tab(&mut root, mid.verifier_key(), 1_500, 60, 5, ceiling.clone(), 1)
            .unwrap();
        let idle_sub = root_tab
            .grant_sub_tab(&mut root, mid.verifier_key(), 500, 60, 5, ceiling, 1)
            .unwrap();
        let wire = sub.to_wire();
        assert_eq!(&wire[..8], &SUBTAB_WIRE_MAGIC);
        assert_eq!(SignedSubTabGrant::from_wire(&wire).unwrap(), sub);
        root_escrow.register_sub_tab(&sub).unwrap();
        root_escrow.register_sub_tab(&idle_sub).unwrap();
        assert_eq!(root_tab.available_budget(), 3_000);
        let child_id = sub.grant.child_tab_id;

        let mut child_tab = Tab::from_sub_tab_grant(&sub).unwrap();
        let child = root_escrow.sub_tab_mut(&child_id).unwrap();
        let mut pending_child = child.clone();
        let (mut payer, leaf) =
            grant_registered(&mut child_tab, child, &mut mid, [0xC1; 32], make_scope(payee.party_id(), 10, 50, 40), 5, 0xB4);
        let mut revoked = EraRevocationSet::new(1);
        verify_delegation_chain(&root.verifier_key(), &root_tab.tab_id(), 5_000, 100, &[sub.clone()], &leaf, &revoked).unwrap();
        let notice = SignedRevocation::sign(&mut mid, child_id, payee.party_id()).unwrap();
        pending_child.revoke(&notice).unwrap();
        assert_eq!(
            verify_delegation_chain(
                &root.verifier_key(), &root_tab.tab_id(), 5_000, 100, &[sub.clone()], &leaf, &pending_child,
            ),
            Err(TabError::Revoked)
        );
        assert_eq!(pending_child.register_allowance(&leaf), Err(TabError::Revoked));
        revoked.revoke(leaf.allowance.allowance_id);
        assert_eq!(
            verify_delegation_chain(&root.verifier_key(), &root_tab.tab_id(), 5_000, 100, &[sub.clone()], &leaf, &revoked),
            Err(TabError::Revoked)
        );

        // Escalations: the issuer refuses them, and when forged anyway both the offline chain
        // check and the child escrow refuse them.
        let wide = AllowanceScope::new(payee.party_id(), b"/", &[b"read_doc"], 10, 10, 40).unwrap();
        assert_eq!(
            child_tab.grant_allowance(&mut mid, [0xC2; 32], wide, 5, [0; 32], 1),
            Err(TabError::DelegationChainInvalid)
        );
        let none = EraRevocationSet::new(1);
        let escalations = [
            forge(&mut mid, &leaf, |a| a.scope.resource_prefix = b"/".to_vec()),
            forge(&mut mid, &leaf, |a| {
                a.scope.tool_allowlist = canonical_tool_allowlist(&[b"read_doc", b"shell_exec"]).unwrap()
            }),
            forge(&mut mid, &leaf, |a| {
                a.scope.unit_price = 60;
                a.scope.max_ticks = 5;
            }),
            forge(&mut mid, &leaf, |a| a.scope.payee_id = [0xEE; 32]),
        ];
        for (i, bad) in escalations.iter().enumerate() {
            let bad = forge(&mut mid, bad, |a| a.budget_offset = 600 + 100 * i as u64);
            assert_eq!(
                verify_delegation_chain(&root.verifier_key(), &root_tab.tab_id(), 5_000, 100, &[sub.clone()], &bad, &none),
                Err(TabError::DelegationChainInvalid)
            );
            assert_eq!(
                root_escrow.sub_tab_mut(&child_id).unwrap().register_allowance(&bad),
                Err(TabError::DelegationChainInvalid)
            );
        }

        // Escrow-level revocation blocks new registrations only.
        let outsider = TabSigner::mldsa44([0xB9; 32]);
        let notice = SignedRevocation::sign(&mut root, root_escrow.escrow_id(), outsider.party_id()).unwrap();
        let mut forged_notice = notice.clone();
        forged_notice.revoked_id = [0x01; 32];
        assert_eq!(root_escrow.revoke(&forged_notice), Err(TabError::InvalidPrincipalSignature));
        root_escrow.revoke(&notice).unwrap();
        let chain = root_tab.preview_next_payword_domain(&[0xD1; 32], &outsider.party_id());
        let (_p, out_root) = AllowancePayer::new(root_tab.tab_id(), chain, 10, [0xBA; 32]).unwrap();
        let to_outsider = root_tab
            .grant_allowance(&mut root, [0xD1; 32], make_scope(outsider.party_id(), 1, 10, 40), 5, out_root, 1)
            .unwrap();
        assert_eq!(
            verify_delegation_chain(&root.verifier_key(), &root_tab.tab_id(), 5_000, 100, &[], &to_outsider, &root_escrow),
            Err(TabError::Revoked)
        );
        assert_eq!(root_escrow.register_allowance(&to_outsider), Err(TabError::Revoked));

        // Leaf spends 12 ticks; the sub-tab cannot be reclaimed before expiry + grace or while open.
        let mut v = verifier(&leaf, &payee.party_id(), root_escrow.sub_tab(&child_id).unwrap());
        v.verify_tick(&payer.issue_tick(12).unwrap(), &req(RES), 2).unwrap();
        root_escrow
            .sub_tab_mut(&child_id)
            .unwrap()
            .settle_payee_voucher(&v.current_voucher())
            .unwrap();
        root_escrow.advance_era(50).unwrap();
        assert_eq!(root_escrow.reclaim_sub_tab(&child_id), Err(TabError::ExpiryGraceNotElapsed));
        root_escrow.advance_era(66).unwrap();
        assert_eq!(root_escrow.reclaim_sub_tab(&child_id), Err(TabError::SubTabNotQuiescent));
        let leaf_id = leaf.allowance.allowance_id;
        root_escrow.sub_tab_mut(&child_id).unwrap().initiate_expiry_reclaim(&leaf_id).unwrap();
        root_escrow.advance_era(67).unwrap();
        let paid = root_escrow.sub_tab_mut(&child_id).unwrap().finalize_expiry_reclaim(&leaf_id).unwrap();
        assert_eq!(paid.payout, 120);
        let back = root_escrow.reclaim_sub_tab(&child_id).unwrap();
        assert_eq!((back.child_paid, back.refunded, back.kind), (120, 1_380, SubTabCloseKind::ExpiredReclaim));
        assert_eq!(root_escrow.reclaim_sub_tab(&child_id), Err(TabError::UnknownSubTab));

        // The idle sub-tab is released early only on the child principal's signature.
        let idle_id = idle_sub.grant.child_tab_id;
        let wrong = SubTabRelease::sign(&mut root, idle_id).unwrap();
        assert_eq!(root_escrow.release_sub_tab_cosigned(&wrong), Err(TabError::InvalidPrincipalSignature));
        let release = SubTabRelease::sign(&mut mid, idle_id).unwrap();
        let idle = root_escrow.release_sub_tab_cosigned(&release).unwrap();
        assert_eq!((idle.child_paid, idle.refunded), (0, 500));
        assert_eq!((root_escrow.settled_payout(), root_escrow.released_slack()), (120, 1_880));
        root_escrow.check_invariants().unwrap();
    }

    #[test]
    fn tab_rolling_lease_requires_independent_attestation_and_bounds_exposure() {
        let mut coord = TabSigner::mldsa44([0xE1; 32]);
        let mut worker = TabSigner::mldsa44([0xE2; 32]);
        let mut payee = TabSigner::mldsa44([0xE3; 32]);
        let mut auditor = TabSigner::mldsa44([0xE4; 32]);
        let (mut tab, mut escrow) = open(&coord, 1_000, 0, 1_000);
        escrow.advance_era(1).unwrap();
        let policy = RollingLeasePolicy {
            lease_slice: 100,
            lease_eras: 60,
            claim_grace: 2,
        };
        assert_eq!(
            RollingLeasePolicy { lease_slice: 1_001, ..policy }.validate(1_000),
            Err(TabError::LeasePolicyViolation)
        );
        let scope = AllowanceScope::new(payee.party_id(), b"/v1/", &[b"read_doc"], 1, 100, 60).unwrap();
        let (_payer, mut prev) = grant_registered(&mut tab, &mut escrow, &mut coord, worker.party_id(), scope, 2, 0xE5);
        let pinned = SignedMilestoneVerifier {
            verifier_id: auditor.party_id(),
        };
        let digest = [0x77; 32];

        let ms = ProgressMilestone::sign(&mut auditor, &prev.allowance, digest).unwrap();
        assert_eq!(
            tab.roll_allowance(&mut coord, &prev, &ms, &pinned, &policy, [0; 32], 60),
            Err(TabError::LeasePolicyViolation)
        );
        // Worker or payee self-attestation (the colluding pair) never rolls a lease.
        for colluder in [&mut worker, &mut payee] {
            let self_ms = ProgressMilestone::sign(colluder, &prev.allowance, digest).unwrap();
            let lax = SignedMilestoneVerifier {
                verifier_id: self_ms.verifier_vk.party_id(),
            };
            assert_eq!(
                tab.roll_allowance(&mut coord, &prev, &self_ms, &lax, &policy, [0; 32], 61),
                Err(TabError::ProgressCheckpointInvalid)
            );
        }
        let other = SignedMilestoneVerifier { verifier_id: [0x01; 32] };
        assert_eq!(
            tab.roll_allowance(&mut coord, &prev, &ms, &other, &policy, [0; 32], 61),
            Err(TabError::ProgressCheckpointInvalid)
        );
        let mut tampered = ms.clone();
        tampered.milestone_digest[0] ^= 1;
        assert_eq!(
            tab.roll_allowance(&mut coord, &prev, &tampered, &pinned, &policy, [0; 32], 61),
            Err(TabError::ProgressCheckpointInvalid)
        );

        let mut era = 61u64;
        for epoch in 1..=9u64 {
            escrow.advance_era(era).unwrap();
            let chain = tab.preview_roll_payword_domain(&prev.allowance);
            let (_p, root) = AllowancePayer::new(tab.tab_id(), chain, 100, [epoch as u8; 32]).unwrap();
            let ms = ProgressMilestone::sign(&mut auditor, &prev.allowance, digest).unwrap();
            let next = tab.roll_allowance(&mut coord, &prev, &ms, &pinned, &policy, root, era).unwrap();
            assert_eq!(next.allowance.lease_epoch, epoch);
            assert_eq!(next.allowance.cap_amount, policy.lease_slice);
            assert_eq!(next.allowance.scope.era_ttl, era + 59);
            assert_eq!(next.allowance.payword_domain(), chain);
            escrow.register_allowance(&next).unwrap();
            assert_eq!(
                tab.roll_allowance(&mut coord, &prev, &ms, &pinned, &policy, root, era),
                Err(TabError::LeaseAlreadyRolled)
            );
            prev = next;
            era += 60;
        }
        // Budget space is exhausted after 10 slices until the escrow is topped up.
        escrow.advance_era(era).unwrap();
        let ms = ProgressMilestone::sign(&mut auditor, &prev.allowance, digest).unwrap();
        assert_eq!(
            tab.roll_allowance(&mut coord, &prev, &ms, &pinned, &policy, [0; 32], era),
            Err(TabError::InsufficientBudget)
        );
        escrow.top_up(100).unwrap();
        tab.sync_capacity(&escrow).unwrap();
        let last = tab.roll_allowance(&mut coord, &prev, &ms, &pinned, &policy, [0; 32], era).unwrap();
        escrow.register_allowance(&last).unwrap();
        assert_eq!(last.allowance.lease_epoch, 10);
        escrow.check_invariants().unwrap();
        assert_eq!(escrow.registered_volume().unwrap(), 1_100);
    }

    #[test]
    fn tab_allowance_id_binds_every_field() {
        let mut coord = TabSigner::mldsa44([0xF1; 32]);
        let (mut tab, _escrow) = open(&coord, 1_000, 0, 100);
        let signed = tab
            .grant_allowance(&mut coord, [0xF2; 32], make_scope([0xF3; 32], 10, 10, 50), 5, [0xF4; 32], 0)
            .unwrap();
        let base = signed.allowance;
        let mutations: [fn(&mut Allowance); 8] = [
            |a| a.pay_root[0] ^= 1,
            |a| a.claim_grace += 1,
            |a| a.budget_offset += 1,
            |a| a.principal_id[0] ^= 1,
            |a| a.lease_epoch += 1,
            |a| a.tab_id[0] ^= 1,
            |a| a.scope.payee_id[0] ^= 1,
            |a| a.seq += 1,
        ];
        for m in mutations {
            let mut a = base.clone();
            m(&mut a);
            assert_ne!(derive_allowance_id(&a), base.allowance_id);
            assert_eq!(a.validate(), Err(TabError::AllowanceIdMismatch));
        }
    }

    #[test]
    fn tab_canonical_wire_codecs_and_tamper_rejection() {
        for use_mldsa in [false, true] {
            let mut coord = if use_mldsa { TabSigner::mldsa44([0xD1; 32]) } else { wots(0xD1) };
            let mut payee = if use_mldsa { wots(0xD2) } else { TabSigner::mldsa44([0xD2; 32]) };
            let mid = TabSigner::mldsa44([0xD5; 32]);
            let (mut tab, mut escrow) = open(&coord, 4_000, 100, 100);
            escrow.advance_era(1).unwrap();
            let (mut p1, s1) =
                grant_registered(&mut tab, &mut escrow, &mut coord, [0xE1; 32], make_scope(payee.party_id(), 10, 50, 40), 5, 0xD3);
            let w = s1.to_wire();
            assert_eq!(&w[..8], &ALLOWANCE_WIRE_MAGIC);
            assert_eq!(SignedAllowance::from_wire(&w).unwrap(), s1);
            let mut trailing = w.clone();
            trailing.push(0);
            assert_eq!(SignedAllowance::from_wire(&trailing), Err(TabError::MalformedWire));
            assert_eq!(SignedAllowance::from_wire(&w[..w.len() - 1]), Err(TabError::MalformedWire));
            let mut flipped = w.clone();
            let last = flipped.len() - 1;
            flipped[last] ^= 1;
            assert!(SignedAllowance::from_wire(&flipped).is_err());

            let mut v1 = verifier(&s1, &payee.party_id(), &escrow);
            let tick = p1.issue_tick(15).unwrap();
            assert_eq!(TabTickFrame::from_wire_bytes(&tick.to_wire_bytes()).unwrap(), tick);
            v1.verify_tick(&tick, &req(RES), 2).unwrap();
            let voucher = v1.current_voucher();
            assert_eq!(TabTickVoucher::from_wire_bytes(&voucher.to_wire_bytes()).unwrap(), voucher);
            let receipt = v1.sign_early_close(&mut payee).unwrap();
            assert_eq!(EarlyCloseReceipt::from_wire(&receipt.to_wire()).unwrap(), receipt);
            escrow.settle_cooperative_close(&receipt).unwrap();

            let (mut p2, s2) =
                grant_registered(&mut tab, &mut escrow, &mut coord, [0xE2; 32], make_scope(payee.party_id(), 20, 40, 50), 10, 0xD4);
            let mut v2 = verifier(&s2, &payee.party_id(), &escrow);
            v2.verify_tick(&p2.issue_tick(7).unwrap(), &req(RES), 4).unwrap();
            escrow.settle_payee_voucher(&v2.current_voucher()).unwrap();
            escrow.advance_era(61).unwrap();
            escrow.initiate_expiry_reclaim(&s2.allowance.allowance_id).unwrap();
            let sub = tab
                .grant_sub_tab(&mut coord, mid.verifier_key(), 300, 90, 3, SubTabScopeCeiling::unrestricted(), 61)
                .unwrap();
            escrow.register_sub_tab(&sub).unwrap();

            let tab_wire = tab.to_wire();
            assert_eq!(&tab_wire[..8], &TAB_WIRE_MAGIC);
            assert_eq!(Tab::from_wire(&tab_wire).unwrap(), tab);

            let ew = escrow.to_wire();
            assert_eq!(&ew[..8], &ESCROW_WIRE_MAGIC);
            assert_eq!(TabEscrowState::from_wire(&ew).unwrap(), escrow);
            let mut ew_trailing = ew.clone();
            ew_trailing.push(0x42);
            assert_eq!(TabEscrowState::from_wire(&ew_trailing), Err(TabError::MalformedWire));
            let mut inflated = escrow.clone();
            inflated.settled_payout += 1;
            assert_eq!(TabEscrowState::from_wire(&inflated.to_wire()), Err(TabError::MalformedWire));
            let mut overlapping = escrow.clone();
            overlapping.registry.insert(
                5,
                RegisteredInterval {
                    end: 6,
                    node_id: [0; 32],
                    kind: IntervalKind::Allowance,
                },
            );
            assert_eq!(TabEscrowState::from_wire(&overlapping.to_wire()), Err(TabError::MalformedWire));
            let mut forged_claim = escrow.clone();
            if let Some(rec) = forged_claim.open.get_mut(&s2.allowance.allowance_id) {
                rec.highest_claimed_tick = 40;
            }
            assert_eq!(TabEscrowState::from_wire(&forged_claim.to_wire()), Err(TabError::InvalidPaywordPreimage));
        }
    }

    fn silo(n: u8) -> SiloId {
        [n; 32]
    }

    #[test]
    fn partitioned_counters_spend_locally_and_never_overspend() {
        let mut book = PartitionedCounterBook::new([9; 32], 1_000);
        let mut counters = book.split_silo_counters(&[(silo(1), 400), (silo(2), 350), (silo(3), 200)]).unwrap();
        assert_eq!(book.remaining_parent(), 50);
        book.check_invariants().unwrap();

        // Local spends: no book access at all.
        assert_eq!(counters[0].spend_local_silo(150), Ok(250));
        assert_eq!(counters[1].spend_local_silo(350), Ok(0));
        assert_eq!(counters[1].spend_local_silo(1), Err(TabError::SiloSliceExceeded));
        assert_eq!(counters[2].spend_local_silo(u64::MAX), Err(TabError::SiloSliceExceeded));
        assert_eq!(counters[0].spent() + counters[1].spent() + counters[2].spent(), 500);

        // Exact sub-slice reclaim.
        assert_eq!(book.reclaim_silo_slice(&silo(1), counters[0].spent()), Ok(250));
        assert_eq!(book.remaining_parent(), 300);
        assert_eq!(book.reclaim_silo_slice(&silo(1), 0), Err(TabError::UnknownSilo));
        book.check_invariants().unwrap();

        // A Byzantine silo claiming past its cap is refused; settled at most its cap.
        assert_eq!(book.reclaim_silo_slice(&silo(3), 201), Err(TabError::SettlementExceedsCap));
        assert_eq!(book.reclaim_silo_slice(&silo(3), 200), Ok(0));
        assert!(book.settled_spent() + book.outstanding() + book.remaining_parent() == book.budget());
        book.check_invariants().unwrap();
    }

    #[test]
    fn partitioned_split_is_all_or_nothing_and_ids_are_never_reissued() {
        let mut book = PartitionedCounterBook::new([9; 32], 100);
        assert_eq!(
            book.split_silo_counters(&[(silo(1), 60), (silo(2), 41)]),
            Err(TabError::InsufficientBudget)
        );
        assert_eq!(book.remaining_parent(), 100);
        assert_eq!(book.split_silo_counters(&[(silo(1), 10), (silo(1), 10)]), Err(TabError::DuplicateSilo));
        assert_eq!(book.split_silo_counters(&[(silo(1), 0)]), Err(TabError::InvalidScope));
        book.split_silo_counters(&[(silo(1), 60)]).unwrap();
        book.reclaim_silo_slice(&silo(1), 5).unwrap();
        assert_eq!(book.split_silo_counters(&[(silo(1), 10)]), Err(TabError::DuplicateSilo));
        assert_eq!(book.remaining_parent(), 95);
        book.check_invariants().unwrap();
    }
}
