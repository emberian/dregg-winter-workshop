// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` `DRGPOOL5` multi-asset variable-amount shielded note, deployment-bound
//! `111 B` nullifier, `2-in / 3-out` overflow-free conservation, `app_tag` dispatch (standard
//! notes, shielded `PayWord` channels with shielded `refund_precommit`, and stateful partial-fill
//! `ShieldedCoReceipt` notes), zero-copy depth-12 4-ary `TurboSHAKE256` pool state (`10,096 B`),
//! and single-source witness builder matching `PanZk.Pool.Pool5Spend.pool5SpendCircuit`.
//!
//! # One-Block `135-Byte` Multi-Asset Variable-Amount Note
//! ```text
//! "DRGPN5\x01" (7 B) || asset_id (32 B) || amount (8 B LE) || owner_root (32 B)
//! || app_tag (32 B) || salt (24 B) = 135 B EXACT (1 single Keccak-p[1600,12] permutation!)
//! ```
//!
//! # Deployment-Bound `111-Byte` Nullifier
//! ```text
//! pool_scope = keccak256("DRGPOOL5/SCOPE/v1" || program_id || cluster_genesis || pool_id)
//! nf = TurboSHAKE256_0x1F("DRGNF5\x01" || sk_spend (32 B) || cm (32 B) || leaf_idx (8 B LE) || pool_scope (32 B))[0..32]
//! ```

pub mod refresh;

#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(all(feature = "alloc", not(target_has_atomic = "ptr")))]
use alloc::rc::Rc as Shared;
#[cfg(all(feature = "alloc", target_has_atomic = "ptr"))]
use alloc::sync::Arc as Shared;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::{keccak_p12, round, State, RC12};

use crate::anon_pool::{
    keccak256_hash, CHECKPOINT_INTERVAL, CHECKPOINT_ROOTS_CAP, ZK_RECEIPT_TIER,
    ZK_RECEIPT_TIER_STANDARD128,
};
use crate::statement::{encode_public_io_words, single_statement_root};
use crate::pool5_payword::Pool5PayWordChannelTerms;
pub use crate::pool5_joinsplit::*;
#[cfg(feature = "alloc")]
use crate::pool_spend::QuadStep;
use crate::pool_spend::{quad_node_hash, POOL_HASH_DOMAIN, POOL_NODE_TAG};

/// Account discriminator for a `DRGPOOL5` multi-asset 4-ary `TurboSHAKE256` pool (`8 B`).
pub const POOL5_DISC: [u8; 8] = *b"DRGPOOL5";
/// Account discriminator for a per-asset `DRGPOOL5` vault (`8 B`).
pub const POOL5_VAULT_DISC: [u8; 8] = *b"DRGPVLT5";

/// PDA seed prefix for a `DRGPOOL5` pool state account: `[SEED_POOL5, pool_id]`.
pub const SEED_POOL5: &[u8] = b"drgpool5";
/// PDA seed prefix for a per-asset `DRGPOOL5` vault: `[SEED_POOL5_VAULT, pool_id, asset_mint]`.
pub const SEED_POOL5_VAULT: &[u8] = b"drgpool5_vault";
/// PDA seed prefix for an SPL / Token-2022 vault token account: `[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint]`.
pub const SEED_POOL5_TOKEN_VAULT: &[u8] = b"drgpool5_tok";

/// Exact `7 B` domain tag of a `135 B` `DRGPOOL5` note commitment (`"DRGPN5\x01"`).
pub const POOL5_NOTE_TAG: &[u8; 7] = b"DRGPN5\x01";
/// Exact `7 B` domain tag of a `111 B` `DRGPOOL5` nullifier (`"DRGNF5\x01"`).
pub const POOL5_NULLIFIER_TAG: &[u8; 7] = b"DRGNF5\x01";
/// Exact `14 B` domain tag of pure-hash `pk_prf` (`"DRGPOOL5/PK/v1"`).
pub const POOL5_PK_TAG: &[u8; 14] = b"DRGPOOL5/PK/v1";
/// Exact `9 B` domain tag of two-branch `owner_root` (`"DRGOWN/v1"`).
pub const POOL5_OWNER_TAG: &[u8; 9] = b"DRGOWN/v1";
/// Exact `17 B` domain prefix of deployment-bound `pool_scope` (`"DRGPOOL5/SCOPE/v1"`).
pub const POOL5_SCOPE_DOMAIN: &[u8; 17] = b"DRGPOOL5/SCOPE/v1";
/// Exact `17 B` domain prefix of deterministic on-chain `SPEND_POOL5_PRIVATE` recipient binding.
pub const POOL5_SPEND_BIND_DOMAIN: &[u8; 17] = b"DRGPOOL5/SPEND/v1";
/// Domain prefix of a shielded `PayWord` channel `app_tag`.
pub const POOL5_PAYWORD_APP_DOMAIN: &[u8; 10] = b"DRGPAYW/v1";
/// Domain prefix of a stateful partial-fill `ShieldedCoReceipt` `app_tag`.
pub const POOL5_CORECEIPT_APP_DOMAIN: &[u8; 11] = b"DRGCOREC/v1";
/// Domain prefix for deriving a shielded refund note owner root from `refund_precommit`.
pub const POOL5_REFUND_OWNER_DOMAIN: &[u8; 13] = b"DRGREFOWN5/v1";

/// Exact preimage byte length of a `DRGPOOL5` note (`135 B` = 1 `TurboSHAKE256` rate block).
pub const POOL5_NOTE_PREIMAGE_LEN: usize = 7 + 32 + 8 + 32 + 32 + 24;
/// Exact preimage byte length of a `DRGPOOL5` nullifier (`111 B` <= `135 B`).
pub const POOL5_NULLIFIER_PREIMAGE_LEN: usize = 7 + 32 + 32 + 8 + 32;

/// Maximum depth of the 4-ary `DRGPOOL5` tree (`4^12 = 16,777,216` notes).
pub const POOL5_QUAD_DEPTH: usize = 12;
/// Upper bound for recursive spends. The frozen program's layout still uses twelve.
pub const POOL5_QUAD_MAX_DEPTH: usize = 20;
pub const POOL5_QUAD_START_CAP: u64 = 1 << (2 * POOL5_QUAD_DEPTH);
pub const POOL5_QUAD_CAP: u64 = 1 << (2 * POOL5_QUAD_MAX_DEPTH);
/// Fast root-ring capacity of `DRGPOOL5` (`208` recent roots + `64` checkpoint roots).
pub const POOL5_RECENT_ROOTS_CAP: usize = 208;

/// Standard shielded asset note `app_tag` (all zero).
pub const APP_TAG_STANDARD: [u8; 32] = [0u8; 32];

/// Number of public `u64` words in the `2-in / 3-out` `DRGPOOL5` spend statement (`37` words):
/// `pool_root(4) || pool_scope(4) || nf0(4) || nf1(4) || cm_out0(4) || cm_out1(4) || cm_out2(4)
///  || pub_asset(4) || pub_out(1) || binding(4)`.
pub const POOL5_SPEND_PUB_WORDS: usize = 37;
/// Canonical verifier public-I/O block length for `POOL5_SPEND_PUB_WORDS` (`2 + 10 * 37 = 372 B`).
pub const POOL5_SPEND_PUB_IO_BYTES: usize = 2 + 10 * POOL5_SPEND_PUB_WORDS;

const _: () = {
    assert!(POOL5_NOTE_PREIMAGE_LEN == 135);
    assert!(POOL5_NULLIFIER_PREIMAGE_LEN == 111);
    assert!(POOL5_NULLIFIER_PREIMAGE_LEN <= 135);
};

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

#[inline]
fn arr32(b: &[u8], at: usize) -> &[u8; 32] {
    b[at..at + 32].try_into().unwrap()
}

/// Compile-time single-block `TurboSHAKE256` (`0x1F`) over `tag || body` (`<= 135 B`).
const fn turboshake_one_block_const(tag: &[u8], body: &[u8]) -> [u8; 32] {
    let len = tag.len() + body.len();
    assert!(len <= 135);
    let mut blk = [0u8; 200];
    let mut i = 0usize;
    while i < tag.len() {
        blk[i] = tag[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < body.len() {
        blk[tag.len() + j] = body[j];
        j += 1;
    }
    blk[len] ^= POOL_HASH_DOMAIN;
    blk[135] ^= 0x80;

    let mut st: State = [0u64; 25];
    let mut lane = 0usize;
    while lane < 25 {
        let off = lane * 8;
        st[lane] = u64::from_le_bytes([
            blk[off],
            blk[off + 1],
            blk[off + 2],
            blk[off + 3],
            blk[off + 4],
            blk[off + 5],
            blk[off + 6],
            blk[off + 7],
        ]);
        lane += 1;
    }
    let mut r = 0usize;
    while r < 12 {
        round(&mut st, RC12[r]);
        r += 1;
    }
    let mut out = [0u8; 32];
    let mut w = 0usize;
    while w < 4 {
        let b = st[w].to_le_bytes();
        let off = w * 8;
        out[off] = b[0];
        out[off + 1] = b[1];
        out[off + 2] = b[2];
        out[off + 3] = b[3];
        out[off + 4] = b[4];
        out[off + 5] = b[5];
        out[off + 6] = b[6];
        out[off + 7] = b[7];
        w += 1;
    }
    out
}

const fn quad_node_hash_const(children: &[[u8; 32]; 4]) -> [u8; 32] {
    let mut body = [0u8; 128];
    let mut c = 0usize;
    while c < 4 {
        let mut i = 0usize;
        while i < 32 {
            body[c * 32 + i] = children[c][i];
            i += 1;
        }
        c += 1;
    }
    turboshake_one_block_const(POOL_NODE_TAG, &body)
}

/// Compile-time empty-subtree roots `zeros[0..=POOL5_QUAD_DEPTH]` of the 4-ary `TurboSHAKE256`
/// tree (`zeros[0..=10]` are bit-identical to `crate::pool_spend::POOL_QUAD_ZERO_HASHES`).
pub const POOL5_QUAD_ZERO_HASHES: [[u8; 32]; POOL5_QUAD_MAX_DEPTH + 1] = {
    let mut zeros = [[0u8; 32]; POOL5_QUAD_MAX_DEPTH + 1];
    let mut lvl = 1usize;
    while lvl <= POOL5_QUAD_MAX_DEPTH {
        zeros[lvl] = quad_node_hash_const(&[zeros[lvl - 1]; 4]);
        lvl += 1;
    }
    zeros
};

/// Absorb `tag || body` (`<= 135 B`) into a single `TurboSHAKE256` (`0x1F`) state.
#[inline]
pub(crate) fn absorb_one_block(tag: &[u8], body: &[u8]) -> State {
    let len = tag.len() + body.len();
    assert!(len <= 135);
    let mut blk = [0u8; 200];
    blk[..tag.len()].copy_from_slice(tag);
    blk[tag.len()..len].copy_from_slice(body);
    blk[len] ^= POOL_HASH_DOMAIN;
    blk[135] ^= 0x80;
    let mut st: State = [0u64; 25];
    for (limb, chunk) in st.iter_mut().zip(blk.chunks_exact(8)) {
        *limb = u64::from_le_bytes(chunk.try_into().expect("8"));
    }
    st
}

#[inline]
fn limbs_to_32(st: &State, first: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[first + i].to_le_bytes());
    }
    out
}

#[inline]
fn tshake_one_block_32(tag: &[u8], body: &[u8]) -> [u8; 32] {
    let mut st = absorb_one_block(tag, body);
    keccak_p12(&mut st);
    limbs_to_32(&st, 0)
}

/// Pure-hash shielded spend public key (`46 B`, 1-block `TurboSHAKE256`, `0x1F`):
/// `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]`.
///
/// Bit-identical to `panzk_passkey::prf_custody::derive_pk_prf` and `PanZk.Pool.Pool5Spend.pkPrf5`.
pub fn pool5_pk_prf(sk_spend: &[u8; 32]) -> [u8; 32] {
    tshake_one_block_32(POOL5_PK_TAG, sk_spend)
}

/// Two-branch `DRGPOOL5` ownership root (`73 B`, 1-block `TurboSHAKE256`, `0x1F`):
/// `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)[0..32]`.
///
/// Bit-identical to `panzk_passkey::prf_custody::compute_owner_root` and `PanZk.Pool.Pool5Spend.ownerRoot5`.
pub fn pool5_owner_root(pk_prf: &[u8; 32], guardian_policy_root: &[u8; 32]) -> [u8; 32] {
    let mut body = [0u8; 64];
    body[..32].copy_from_slice(pk_prf);
    body[32..64].copy_from_slice(guardian_policy_root);
    tshake_one_block_32(POOL5_OWNER_TAG, &body)
}

/// Deployment-bound `32 B` `DRGPOOL5` pool scope binding `(program_id, cluster_genesis, pool_id)`:
/// `keccak256("DRGPOOL5/SCOPE/v1" || program_id || cluster_genesis || pool_id)`.
pub fn pool5_scope(
    program_id: &[u8; 32],
    cluster_genesis: &[u8; 32],
    pool_id: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 17 + 32 + 32 + 32];
    buf[0..17].copy_from_slice(POOL5_SCOPE_DOMAIN);
    buf[17..49].copy_from_slice(program_id);
    buf[49..81].copy_from_slice(cluster_genesis);
    buf[81..113].copy_from_slice(pool_id);
    keccak256_hash(&buf)
}

/// Deterministic `32 B` `SPEND_POOL5_PRIVATE` recipient & memo binding computed identically by
/// the prover and on-chain in `spend_pool5_private`, preventing relayer recipient substitution:
/// `keccak256("DRGPOOL5/SPEND/v1" || program_id || pool_id || recipient || recipient_tok || decimals || memo_hash)`.
pub fn pool5_spend_binding(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
    decimals: u8,
    memo_hash: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 17 + 32 * 5 + 1];
    let mut p = 0usize;
    buf[p..p + 17].copy_from_slice(POOL5_SPEND_BIND_DOMAIN);
    p += 17;
    buf[p..p + 32].copy_from_slice(program_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(recipient);
    p += 32;
    buf[p..p + 32].copy_from_slice(recipient_tok);
    p += 32;
    buf[p] = decimals;
    p += 1;
    buf[p..p + 32].copy_from_slice(memo_hash);
    keccak256_hash(&buf)
}

/// Exact `135-Byte` single-rate-block multi-asset variable-amount `DRGPOOL5` shielded note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DrgPool5Note {
    /// SPL / Token-2022 mint address, or `NATIVE_SOL_MINT` (`[0u8; 32]`) for native SOL.
    pub asset_id: [u8; 32],
    /// Variable atomic units (`u64`, zero wraparound in conservation).
    pub amount: u64,
    /// Two-branch ownership commitment (`pk_prf` fast path + `(t, N)` guardian policy).
    pub owner_root: [u8; 32],
    /// Dispatch tag: `[0; 32]` for standard asset notes, `DRGPAYW/v1` for shielded `PayWord`
    /// channels, or `DRGCOREC/v1` for stateful partial-fill `ShieldedCoReceipt` notes.
    pub app_tag: [u8; 32],
    /// `192`-bit blinding salt (`24 B`).
    pub salt: [u8; 24],
}

impl DrgPool5Note {
    /// Construct a standard shielded asset note (`app_tag == [0u8; 32]`).
    pub const fn standard(
        asset_id: [u8; 32],
        amount: u64,
        owner_root: [u8; 32],
        salt: [u8; 24],
    ) -> Self {
        Self {
            asset_id,
            amount,
            owner_root,
            app_tag: APP_TAG_STANDARD,
            salt,
        }
    }

    /// Canonical `128 B` body (excluding the `7 B` `"DRGPN5\x01"` tag).
    pub fn body_bytes(&self) -> [u8; 128] {
        let mut body = [0u8; 128];
        body[0..32].copy_from_slice(&self.asset_id);
        body[32..40].copy_from_slice(&self.amount.to_le_bytes());
        body[40..72].copy_from_slice(&self.owner_root);
        body[72..104].copy_from_slice(&self.app_tag);
        body[104..128].copy_from_slice(&self.salt);
        body
    }

    /// Canonical `135 B` exact single-block preimage:
    /// `"DRGPN5\x01" || asset_id || amount_le8 || owner_root || app_tag || salt`.
    pub fn preimage(&self) -> [u8; POOL5_NOTE_PREIMAGE_LEN] {
        let mut pre = [0u8; POOL5_NOTE_PREIMAGE_LEN];
        pre[0..7].copy_from_slice(POOL5_NOTE_TAG);
        pre[7..135].copy_from_slice(&self.body_bytes());
        pre
    }

    /// Decode a `DrgPool5Note` from its `135 B` preimage.
    pub fn from_preimage(pre: &[u8; POOL5_NOTE_PREIMAGE_LEN]) -> Option<Self> {
        if &pre[0..7] != POOL5_NOTE_TAG {
            return None;
        }
        Some(Self {
            asset_id: pre[7..39].try_into().ok()?,
            amount: u64::from_le_bytes(pre[39..47].try_into().ok()?),
            owner_root: pre[47..79].try_into().ok()?,
            app_tag: pre[79..111].try_into().ok()?,
            salt: pre[111..135].try_into().ok()?,
        })
    }

    /// Single-permutation `256`-bit `TurboSHAKE256` (`0x1F`) note commitment (`0` extra sponge rounds!).
    pub fn commitment(&self) -> [u8; 32] {
        tshake_one_block_32(POOL5_NOTE_TAG, &self.body_bytes())
    }

    /// Classify this note's dispatch role from `app_tag`.
    #[inline]
    pub fn is_standard(&self) -> bool {
        is_zero_32(&self.app_tag)
    }
}

/// Deployment-bound `111 B` single-block `DRGPOOL5` nullifier:
/// `TurboSHAKE256_0x1F("DRGNF5\x01" || sk_spend || cm || leaf_idx_le8 || pool_scope)[0..32]`.
pub fn pool5_nullifier(
    sk_spend: &[u8; 32],
    cm: &[u8; 32],
    leaf_idx: u64,
    pool_scope: &[u8; 32],
) -> [u8; 32] {
    let mut body = [0u8; 104];
    body[0..32].copy_from_slice(sk_spend);
    body[32..64].copy_from_slice(cm);
    body[64..72].copy_from_slice(&leaf_idx.to_le_bytes());
    body[72..104].copy_from_slice(pool_scope);
    tshake_one_block_32(POOL5_NULLIFIER_TAG, &body)
}

/// Bit `63` of an input's leaf-index word marks a dummy input.
///
/// Every `DRGPOOL5` spend circuit (`Pool5Spend`, `Pool5JoinSplit`, `Pool5JoinSplitEvm`) holds one
/// leaf-index word per input and checks it with one row
/// (`PanZk.Pool.Pool5Spend.leafIdxRow`): a real input's word is its tree position, below
/// `4^depth`; a dummy's word has bit `63` set and no other bit from `2 * depth` up. The nullifier
/// and the `DRGLINK/BUS/v1` link of an input hash that word, so a dummy's nullifier is that of an
/// index no tree slot has and equals a live note's only through a nullifier collision
/// (`pool5_dummy_nullifier_collision`). The low `2 * depth` bits are the input's path position.
pub const POOL5_DUMMY_INDEX_BIT: u64 = 1 << 63;

/// The leaf-index word an input carries: its tree position `leaf_idx`, with
/// [`POOL5_DUMMY_INDEX_BIT`] set for a dummy.
#[inline]
pub const fn pool5_input_index(leaf_idx: u64, is_dummy: bool) -> u64 {
    if is_dummy {
        leaf_idx | POOL5_DUMMY_INDEX_BIT
    } else {
        leaf_idx
    }
}

// -------------------------------------------------------------------------------------------------
// `app_tag` Dispatch: Standard Notes, Shielded `PayWord` Channels, Stateful `ShieldedCoReceipt`s
// -------------------------------------------------------------------------------------------------

/// Dispatch classification for a `DRGPOOL5` note's `app_tag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool5AppTag {
    /// Standard shielded multi-asset value note (`app_tag == [0u8; 32]`).
    Standard,
    /// Shielded `PayWord` streaming channel; the `app_tag` is exactly
    /// [`Pool5PayWordChannelTerms::app_tag`], the one the settlement circuit recomputes.
    ShieldedPayWord(Pool5PayWordChannelTerms),
    /// Stateful partial-fill `ShieldedCoReceipt` note (`app_tag == DRGCOREC/v1(...)`).
    ShieldedCoReceipt { app_tag: [u8; 32] },
}

impl Pool5AppTag {
    /// Resolve the `32 B` `app_tag` committed in [`DrgPool5Note::app_tag`].
    pub fn to_bytes(&self) -> [u8; 32] {
        match self {
            Self::Standard => APP_TAG_STANDARD,
            Self::ShieldedPayWord(t) => t.app_tag(),
            Self::ShieldedCoReceipt { app_tag } => *app_tag,
        }
    }

    /// Verify that `note.app_tag` matches this dispatch classification (and is non-zero for typed
    /// non-standard notes).
    pub fn matches_note(&self, note: &DrgPool5Note) -> bool {
        let expected = self.to_bytes();
        match self {
            Self::Standard => is_zero_32(&note.app_tag),
            Self::ShieldedPayWord(_) | Self::ShieldedCoReceipt { .. } => {
                !is_zero_32(&expected) && ct_eq_32(&note.app_tag, &expected)
            }
        }
    }
}

// -------------------------------------------------------------------------------------------------
// `2-in / 3-out` Multi-Asset Variable-Amount Conservation & Public Statement
// -------------------------------------------------------------------------------------------------

/// Errors raised by `DRGPOOL5` note, pool, conservation, and vault checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool5Error {
    ZeroPoolId,
    ZeroClusterGenesis,
    InvalidDepth,
    InvalidSpendGate,
    AlreadyInitialized,
    ZeroLeaf,
    PoolFull,
    UnknownRoot,
    NullifierAlreadySpent,
    ZeroNullifier,
    DuplicateNullifier,
    Overflow,
    ConservationViolation,
    AssetMismatch,
    PublicAssetMismatch,
    /// Typed note (`app_tag != [0; 32]`) cannot be spent or consolidated through standard `sk_spend` circuits.
    NonStandardNoteInSpend,
    OwnerRootMismatch,
    LeafIndexOutOfRange,
    MerklePathMismatch,
    InsufficientVaultFunds,
    PoolIdMismatch,
    MintMismatch,
    /// A pool verifying-key digest is all-zero.
    ZeroVkDigest,
    /// Two pool verifying-key digests are equal, so a receipt for one circuit would be accepted
    /// as a proof of the other circuit's statement.
    VkDigestsNotDistinct,
}

/// Check the verifying-key digests pinned at pool initialisation, in the order `(spend,
/// coreceipt_fill, payword, joinsplit, association)`: each nonzero and pairwise distinct. The five
/// circuits prove disjoint statements; a pool that aliases any pair accepts one circuit's receipts
/// for another instruction.
pub fn check_pool5_vk_digests(digests: [&[u8; 32]; 5]) -> Result<(), Pool5Error> {
    for d in digests {
        if is_zero_32(d) {
            return Err(Pool5Error::ZeroVkDigest);
        }
    }
    for i in 0..digests.len() {
        for j in i + 1..digests.len() {
            if ct_eq_32(digests[i], digests[j]) {
                return Err(Pool5Error::VkDigestsNotDistinct);
            }
        }
    }
    Ok(())
}

/// Public statement of one `2-in / 3-out` `DRGPOOL5` shielded spend (`37` `u64` words), matching
/// `PanZk.Pool.Pool5Spend.pool5SpendCircuit` public I/O layout word-for-word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5SpendPublic {
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out: [[u8; 32]; 3],
    pub pub_asset: [u8; 32],
    pub pub_out: u64,
    pub binding: [u8; 32],
}

impl Pool5SpendPublic {
    /// Canonical `37` public `u64` words in the exact order of `pool5SpendCircuit.pubIoWords`.
    pub fn public_words(&self) -> [u64; POOL5_SPEND_PUB_WORDS] {
        let mut out = [0u64; POOL5_SPEND_PUB_WORDS];
        let mut put32 = |base: usize, src: &[u8; 32]| {
            for i in 0..4 {
                out[base + i] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().unwrap());
            }
        };
        put32(0, &self.pool_root);
        put32(4, &self.pool_scope);
        put32(8, &self.nf0);
        put32(12, &self.nf1);
        put32(16, &self.cm_out[0]);
        put32(20, &self.cm_out[1]);
        put32(24, &self.cm_out[2]);
        put32(28, &self.pub_asset);
        put32(33, &self.binding);
        out[32] = self.pub_out;
        out
    }

    /// Verifier canonical public-I/O encoding: `count_le16 || (idx_le16 || val_le64) * 37`.
    pub fn public_io(&self) -> [u8; POOL5_SPEND_PUB_IO_BYTES] {
        encode_public_io_words(&self.public_words())
    }

    /// Verifier `PQVERF02` statements root for this single `DRGPOOL5` spend statement:
    /// `keccak256(1_le16 || keccak256(self.public_io()))`.
    pub fn statements_root(&self) -> [u8; 32] {
        single_statement_root(&self.public_io())
    }
}

/// Overflow-free `2-in / 3-out` multi-asset conservation check (`in0 + in1 == out0 + out1 + out2 + pub_out`):
///
/// * Dummy inputs contribute `0` regardless of their `note.amount`.
/// * Every real (non-dummy) input and every output MUST carry `tx_asset_id`.
/// * If `pub_out > 0`, `pub_asset` MUST equal `tx_asset_id`.
/// * If `pub_out == 0`, `pub_asset` MUST be `[0u8; 32]`.
/// * Every addition is checked overflow-free over 64-bit unsigned integers (`addNoOverflowRows`).
pub fn check_pool5_conservation(
    tx_asset_id: &[u8; 32],
    in_notes: &[(&DrgPool5Note, bool); 2],
    out_notes: &[&DrgPool5Note; 3],
    pub_asset: &[u8; 32],
    pub_out: u64,
) -> Result<u64, Pool5Error> {
    let eff0 = if in_notes[0].1 {
        0u64
    } else {
        if !ct_eq_32(&in_notes[0].0.asset_id, tx_asset_id) {
            return Err(Pool5Error::AssetMismatch);
        }
        in_notes[0].0.amount
    };
    let eff1 = if in_notes[1].1 {
        0u64
    } else {
        if !ct_eq_32(&in_notes[1].0.asset_id, tx_asset_id) {
            return Err(Pool5Error::AssetMismatch);
        }
        in_notes[1].0.amount
    };
    for out in out_notes {
        if !ct_eq_32(&out.asset_id, tx_asset_id) {
            return Err(Pool5Error::AssetMismatch);
        }
    }
    if pub_out > 0 {
        if !ct_eq_32(pub_asset, tx_asset_id) {
            return Err(Pool5Error::PublicAssetMismatch);
        }
    } else if !is_zero_32(pub_asset) {
        return Err(Pool5Error::PublicAssetMismatch);
    }

    let in_sum = eff0.checked_add(eff1).ok_or(Pool5Error::Overflow)?;
    let out01 = out_notes[0]
        .amount
        .checked_add(out_notes[1].amount)
        .ok_or(Pool5Error::Overflow)?;
    let out012 = out01
        .checked_add(out_notes[2].amount)
        .ok_or(Pool5Error::Overflow)?;
    let total_out = out012.checked_add(pub_out).ok_or(Pool5Error::Overflow)?;
    if in_sum != total_out {
        return Err(Pool5Error::ConservationViolation);
    }
    Ok(in_sum)
}

// -------------------------------------------------------------------------------------------------
// Zero-Copy On-Chain `DRGPOOL5` State (`10,096 B`, Depth `12`) & Per-Asset Vault (`DRGPVLT5`)
// -------------------------------------------------------------------------------------------------

/// Byte offsets of the packed `DRGPOOL5` multi-asset 4-ary Merkle pool account (`10,128 B`).
pub mod pool5_off {
    pub const DISC: usize = 0; // 8
    pub const POOL_ID: usize = 8; // 32
    pub const CLUSTER_GENESIS: usize = 40; // 32
    pub const VERIFIER_PROGRAM: usize = 72; // 32
    pub const SPEND_VK_DIGEST: usize = 104; // 32
    pub const CORECEIPT_FILL_VK_DIGEST: usize = 136; // 32
    pub const PAYWORD_VK_DIGEST: usize = 168; // 32
    pub const JOINSPLIT_VK_DIGEST: usize = 200; // 32
    pub const DEPTH: usize = 232; // 1
    pub const BUMP: usize = 233; // 1
    pub const MIN_SECURITY_TIER: usize = 234; // 1 (1 = Everyday80, 2 = Standard128)
    pub const RESERVED: usize = 235; // 1 (zero)
    pub const NEXT_LEAF_INDEX: usize = 236; // 4 (u32)
    pub const FRONTIER: usize = 240; // POOL5_QUAD_DEPTH * 96 = 1,152 B
    pub const RECENT_ROOTS: usize = FRONTIER + super::POOL5_QUAD_DEPTH * 96; // 208 * 32 = 6,656 B
    pub const CHECKPOINT_ROOTS: usize = RECENT_ROOTS + super::POOL5_RECENT_ROOTS_CAP * 32; // 64 * 32 = 2,048 B
    /// Key digest of the association circuit (`VERIFY_POOL5_ASSOCIATION`, opcode `121`), after the
    /// roots so every earlier offset is the same as in a pool without it.
    pub const ASSOCIATION_VK_DIGEST: usize = CHECKPOINT_ROOTS + super::CHECKPOINT_ROOTS_CAP * 32; // 32
}

/// Exact packed `DRGPOOL5` account size (`10,128 B`, under the `10,240 B` `create_account` CPI cap).
pub const POOL5_STATE_LEN: usize = pool5_off::ASSOCIATION_VK_DIGEST + 32;

const _: () = {
    assert!(POOL5_STATE_LEN == 10_128);
    assert!(POOL5_STATE_LEN <= 10_240);
};

/// Initialization parameters of a `DRGPOOL5` multi-asset shielded pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5Params {
    pub pool_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
    pub verifier_program: [u8; 32],
    pub spend_vk_digest: [u8; 32],
    pub coreceipt_fill_vk_digest: [u8; 32],
    pub payword_vk_digest: [u8; 32],
    /// Verifying-key digest of the gasless `2-in / 2-out` `Pool5JoinSplit` circuit (opcode `103`).
    pub joinsplit_vk_digest: [u8; 32],
    /// Verifying-key digest of the association circuit at the depth of the association sets this
    /// pool's publishers keep (opcode `121`).
    pub association_vk_digest: [u8; 32],
    pub depth: u8,
    pub bump: u8,
    /// Minimum accepted `PQVERF02` receipt tier (`1` = `Everyday80`, `2` = `Standard128`).
    pub min_security_tier: u8,
}

impl Pool5Params {
    /// The pinned key digests in [`check_pool5_vk_digests`] order.
    pub fn vk_digests(&self) -> [&[u8; 32]; 5] {
        [
            &self.spend_vk_digest,
            &self.coreceipt_fill_vk_digest,
            &self.payword_vk_digest,
            &self.joinsplit_vk_digest,
            &self.association_vk_digest,
        ]
    }
}

/// Zero-copy view over a `DRGPOOL5` multi-asset 4-ary `TurboSHAKE256` pool account (`10,128 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5State<D> {
    data: D,
}

impl<D: AsRef<[u8]>> Pool5State<D> {
    #[inline]
    fn bytes(&self) -> &[u8] {
        self.data.as_ref()
    }

    pub fn load(data: D) -> Option<Self> {
        let b = data.as_ref();
        if b.len() != POOL5_STATE_LEN
            || b[pool5_off::DISC..pool5_off::DISC + 8] != POOL5_DISC
            || is_zero_32(arr32(b, pool5_off::POOL_ID))
            || is_zero_32(arr32(b, pool5_off::CLUSTER_GENESIS))
            || is_zero_32(arr32(b, pool5_off::VERIFIER_PROGRAM))
            || check_pool5_vk_digests([
                arr32(b, pool5_off::SPEND_VK_DIGEST),
                arr32(b, pool5_off::CORECEIPT_FILL_VK_DIGEST),
                arr32(b, pool5_off::PAYWORD_VK_DIGEST),
                arr32(b, pool5_off::JOINSPLIT_VK_DIGEST),
                arr32(b, pool5_off::ASSOCIATION_VK_DIGEST),
            ])
            .is_err()
            || b[pool5_off::RESERVED] != 0
        {
            return None;
        }
        let tier = b[pool5_off::MIN_SECURITY_TIER];
        if tier != ZK_RECEIPT_TIER && tier != ZK_RECEIPT_TIER_STANDARD128 {
            return None;
        }
        let depth = b[pool5_off::DEPTH];
        if depth == 0 || usize::from(depth) > POOL5_QUAD_DEPTH {
            return None;
        }
        let s = Self { data };
        if s.next_leaf_index() > s.capacity() {
            return None;
        }
        Some(s)
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes()
    }

    #[inline]
    pub fn pool_id(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::POOL_ID)
    }

    #[inline]
    pub fn cluster_genesis(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::CLUSTER_GENESIS)
    }

    #[inline]
    pub fn verifier_program(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::VERIFIER_PROGRAM)
    }

    #[inline]
    pub fn spend_vk_digest(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::SPEND_VK_DIGEST)
    }

    #[inline]
    pub fn coreceipt_fill_vk_digest(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::CORECEIPT_FILL_VK_DIGEST)
    }

    #[inline]
    pub fn payword_vk_digest(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::PAYWORD_VK_DIGEST)
    }

    #[inline]
    pub fn joinsplit_vk_digest(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::JOINSPLIT_VK_DIGEST)
    }

    #[inline]
    pub fn association_vk_digest(&self) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::ASSOCIATION_VK_DIGEST)
    }

    #[inline]
    pub fn depth(&self) -> u8 {
        self.bytes()[pool5_off::DEPTH]
    }

    #[inline]
    pub fn bump(&self) -> u8 {
        self.bytes()[pool5_off::BUMP]
    }

    /// Minimum accepted `PQVERF02` security tier (`1` = `Everyday80`, `2` = `Standard128`).
    #[inline]
    pub fn min_security_tier(&self) -> u8 {
        self.bytes()[pool5_off::MIN_SECURITY_TIER]
    }

    #[inline]
    pub fn next_leaf_index(&self) -> u32 {
        let b = self.bytes();
        u32::from_le_bytes(
            b[pool5_off::NEXT_LEAF_INDEX..pool5_off::NEXT_LEAF_INDEX + 4]
                .try_into()
                .unwrap(),
        )
    }

    #[inline]
    pub fn capacity(&self) -> u32 {
        1u32 << (2 * self.depth())
    }

    #[inline]
    pub fn pool_scope(&self, program_id: &[u8; 32]) -> [u8; 32] {
        pool5_scope(program_id, self.cluster_genesis(), self.pool_id())
    }

    #[inline]
    fn root_slot(n: u32) -> usize {
        n as usize % POOL5_RECENT_ROOTS_CAP
    }

    #[inline]
    const fn checkpoint_slot(j: u32) -> usize {
        (j as usize - 1) % CHECKPOINT_ROOTS_CAP
    }

    #[inline]
    pub fn root_count(&self) -> usize {
        let n = self.next_leaf_index() as usize + 1;
        if n < POOL5_RECENT_ROOTS_CAP {
            n
        } else {
            POOL5_RECENT_ROOTS_CAP
        }
    }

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
        arr32(self.bytes(), pool5_off::RECENT_ROOTS + slot * 32)
    }

    #[inline]
    fn checkpoint_root_at(&self, slot: usize) -> &[u8; 32] {
        arr32(self.bytes(), pool5_off::CHECKPOINT_ROOTS + slot * 32)
    }

    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        *self.recent_root_at(Self::root_slot(self.next_leaf_index()))
    }

    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        if is_zero_32(root) {
            return false;
        }
        let next = self.next_leaf_index() as usize;
        let fast_count = self.root_count();
        let mut idx = next % POOL5_RECENT_ROOTS_CAP;
        let mut rem = fast_count;
        while rem > 0 {
            if ct_eq_32(self.recent_root_at(idx), root) {
                return true;
            }
            idx = if idx == 0 {
                POOL5_RECENT_ROOTS_CAP - 1
            } else {
                idx - 1
            };
            rem -= 1;
        }
        let ckpt_count = self.checkpoint_count();
        if ckpt_count > 0 {
            let made = (self.next_leaf_index() / CHECKPOINT_INTERVAL) as usize;
            let mut cidx = made.wrapping_sub(1) & (CHECKPOINT_ROOTS_CAP - 1);
            let mut crem = ckpt_count;
            while crem > 0 {
                if ct_eq_32(self.checkpoint_root_at(cidx), root) {
                    return true;
                }
                cidx = cidx.wrapping_sub(1) & (CHECKPOINT_ROOTS_CAP - 1);
                crem -= 1;
            }
        }
        false
    }
}

impl<D: AsRef<[u8]> + AsMut<[u8]>> Pool5State<D> {
    pub fn init(mut data: D, p: &Pool5Params) -> Result<Self, Pool5Error> {
        if is_zero_32(&p.pool_id) {
            return Err(Pool5Error::ZeroPoolId);
        }
        if is_zero_32(&p.cluster_genesis) {
            return Err(Pool5Error::ZeroClusterGenesis);
        }
        if is_zero_32(&p.verifier_program) {
            return Err(Pool5Error::InvalidSpendGate);
        }
        check_pool5_vk_digests(p.vk_digests())?;
        if p.depth == 0 || usize::from(p.depth) > POOL5_QUAD_DEPTH {
            return Err(Pool5Error::InvalidDepth);
        }
        if p.min_security_tier != ZK_RECEIPT_TIER
            && p.min_security_tier != ZK_RECEIPT_TIER_STANDARD128
        {
            return Err(Pool5Error::InvalidSpendGate);
        }
        let b = data.as_mut();
        if b.len() != POOL5_STATE_LEN || b[pool5_off::DISC..pool5_off::DISC + 8] != [0u8; 8] {
            return Err(Pool5Error::AlreadyInitialized);
        }
        b.fill(0);
        b[pool5_off::DISC..pool5_off::DISC + 8].copy_from_slice(&POOL5_DISC);
        b[pool5_off::POOL_ID..pool5_off::POOL_ID + 32].copy_from_slice(&p.pool_id);
        b[pool5_off::CLUSTER_GENESIS..pool5_off::CLUSTER_GENESIS + 32]
            .copy_from_slice(&p.cluster_genesis);
        b[pool5_off::VERIFIER_PROGRAM..pool5_off::VERIFIER_PROGRAM + 32]
            .copy_from_slice(&p.verifier_program);
        b[pool5_off::SPEND_VK_DIGEST..pool5_off::SPEND_VK_DIGEST + 32]
            .copy_from_slice(&p.spend_vk_digest);
        b[pool5_off::CORECEIPT_FILL_VK_DIGEST..pool5_off::CORECEIPT_FILL_VK_DIGEST + 32]
            .copy_from_slice(&p.coreceipt_fill_vk_digest);
        b[pool5_off::PAYWORD_VK_DIGEST..pool5_off::PAYWORD_VK_DIGEST + 32]
            .copy_from_slice(&p.payword_vk_digest);
        b[pool5_off::JOINSPLIT_VK_DIGEST..pool5_off::JOINSPLIT_VK_DIGEST + 32]
            .copy_from_slice(&p.joinsplit_vk_digest);
        b[pool5_off::ASSOCIATION_VK_DIGEST..pool5_off::ASSOCIATION_VK_DIGEST + 32]
            .copy_from_slice(&p.association_vk_digest);
        b[pool5_off::DEPTH] = p.depth;
        b[pool5_off::BUMP] = p.bump;
        b[pool5_off::MIN_SECURITY_TIER] = p.min_security_tier;
        b[pool5_off::RECENT_ROOTS..pool5_off::RECENT_ROOTS + 32]
            .copy_from_slice(&POOL5_QUAD_ZERO_HASHES[usize::from(p.depth)]);
        Ok(Self { data })
    }

    fn commit_root(&mut self, n: u32, root: &[u8; 32]) {
        let r = pool5_off::RECENT_ROOTS + Self::root_slot(n) * 32;
        let b = self.data.as_mut();
        b[pool5_off::NEXT_LEAF_INDEX..pool5_off::NEXT_LEAF_INDEX + 4]
            .copy_from_slice(&n.to_le_bytes());
        b[r..r + 32].copy_from_slice(root);
        if n % CHECKPOINT_INTERVAL == 0 {
            let c = pool5_off::CHECKPOINT_ROOTS + Self::checkpoint_slot(n / CHECKPOINT_INTERVAL) * 32;
            b[c..c + 32].copy_from_slice(root);
        }
    }

    /// Insert one non-zero note commitment into the depth-`D` 4-ary `TurboSHAKE256` frontier.
    pub fn insert_leaf(&mut self, cm: [u8; 32]) -> Result<(u32, [u8; 32]), Pool5Error> {
        if is_zero_32(&cm) {
            return Err(Pool5Error::ZeroLeaf);
        }
        let idx = self.next_leaf_index();
        if idx >= self.capacity() {
            return Err(Pool5Error::PoolFull);
        }
        let depth = usize::from(self.depth());
        let b = self.data.as_mut();
        let mut cur = cm;
        let mut pos = idx;
        for lvl in 0..depth {
            let p = (pos & 3) as usize;
            let f = pool5_off::FRONTIER + lvl * 96;
            let mut children = [POOL5_QUAD_ZERO_HASHES[lvl]; 4];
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
}

#[cfg(feature = "alloc")]
impl Pool5State<Box<[u8]>> {
    pub fn new_boxed(p: &Pool5Params) -> Result<Self, Pool5Error> {
        let buf = alloc::vec![0u8; POOL5_STATE_LEN].into_boxed_slice();
        Self::init(buf, p)
    }
}

/// Per-asset `DRGPOOL5` accounting & custody vault PDA (`DRGPVLT5`, `104 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5AssetVault {
    pub pool_id: [u8; 32],
    /// `NATIVE_SOL_MINT` (`[0u8; 32]`) for native SOL, or an SPL / Token-2022 mint.
    pub asset_mint: [u8; 32],
    /// Net shielded liability currently backed by this vault (excluding rent reserve).
    pub liability: u64,
    /// Cumulative deposits + flash settlements into this asset vault.
    pub total_inflow: u64,
    /// Cumulative public withdrawals + flash disbursements out of this asset vault.
    pub total_outflow: u64,
    /// Token decimals (`0` for native SOL).
    pub decimals: u8,
    pub bump: u8,
    pub token_vault_bump: u8,
}

impl Pool5AssetVault {
    pub const LEN: usize = 8 + 32 + 32 + 8 + 8 + 8 + 1 + 1 + 1 + 5; // 104 B (8-byte aligned)

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&POOL5_VAULT_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.asset_mint);
        dst[72..80].copy_from_slice(&self.liability.to_le_bytes());
        dst[80..88].copy_from_slice(&self.total_inflow.to_le_bytes());
        dst[88..96].copy_from_slice(&self.total_outflow.to_le_bytes());
        dst[96] = self.decimals;
        dst[97] = self.bump;
        dst[98] = self.token_vault_bump;
        dst[99..104].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN
            || src[0..8] != POOL5_VAULT_DISC
            || is_zero_32(arr32(src, 8))
            || src[99..104] != [0u8; 5]
        {
            return None;
        }
        Some(Self {
            pool_id: *arr32(src, 8),
            asset_mint: *arr32(src, 40),
            liability: u64::from_le_bytes(src[72..80].try_into().ok()?),
            total_inflow: u64::from_le_bytes(src[80..88].try_into().ok()?),
            total_outflow: u64::from_le_bytes(src[88..96].try_into().ok()?),
            decimals: src[96],
            bump: src[97],
            token_vault_bump: src[98],
        })
    }

    pub fn credit(&mut self, amount: u64) -> Result<(), Pool5Error> {
        let liability = self
            .liability
            .checked_add(amount)
            .ok_or(Pool5Error::Overflow)?;
        self.total_inflow = self
            .total_inflow
            .checked_add(amount)
            .ok_or(Pool5Error::Overflow)?;
        self.liability = liability;
        Ok(())
    }

    pub fn debit(&mut self, amount: u64) -> Result<(), Pool5Error> {
        let liability = self
            .liability
            .checked_sub(amount)
            .ok_or(Pool5Error::InsufficientVaultFunds)?;
        self.total_outflow = self
            .total_outflow
            .checked_add(amount)
            .ok_or(Pool5Error::Overflow)?;
        self.liability = liability;
        Ok(())
    }
}

// -------------------------------------------------------------------------------------------------
// Sparse Host `DRGPOOL5` Tree & Single-Source `pool5SpendCircuit` Witness Builder (`alloc`)
// -------------------------------------------------------------------------------------------------

/// One row of four child hashes. At height one the hashes are commitments
/// themselves. Only populated, non-leaf children need their own row.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
struct Pool5Branch {
    hashes: [[u8; 32]; 4],
    children: [Option<Shared<Pool5Branch>>; 4],
}

#[cfg(feature = "alloc")]
impl Pool5Branch {
    fn append(
        slot: &mut Option<Shared<Self>>,
        height: usize,
        index: u64,
        cm: [u8; 32],
    ) -> [u8; 32] {
        let level = height - 1;
        let branch = Shared::make_mut(slot.get_or_insert_with(|| {
            Shared::new(Self {
                hashes: [POOL5_QUAD_ZERO_HASHES[level]; 4],
                children: Default::default(),
            })
        }));
        let child = ((index >> (2 * level)) & 3) as usize;
        branch.hashes[child] = if level == 0 {
            cm
        } else {
            Self::append(&mut branch.children[child], level, index, cm)
        };
        quad_node_hash(&branch.hashes)
    }
}

#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
struct SparseQuad {
    depth: usize,
    next_leaf_index: u64,
    root: [u8; 32],
    branch: Option<Shared<Pool5Branch>>,
}

#[cfg(feature = "alloc")]
impl SparseQuad {
    pub fn new(depth: usize) -> Option<Self> {
        if depth == 0 || depth > POOL5_QUAD_DEPTH {
            return None;
        }
        Some(Self {
            depth,
            next_leaf_index: 0,
            root: POOL5_QUAD_ZERO_HASHES[depth],
            branch: None,
        })
    }

    fn node(&self, level: usize, index: u64) -> [u8; 32] {
        if level == self.depth {
            return self.root;
        }
        let mut branch = self.branch.as_deref();
        for digit in (1..self.depth - level).rev() {
            let child = ((index >> (2 * digit)) & 3) as usize;
            branch = branch.and_then(|row| row.children[child].as_deref());
        }
        branch.map_or(POOL5_QUAD_ZERO_HASHES[level], |row| {
            row.hashes[(index & 3) as usize]
        })
    }


    pub fn insert(&mut self, cm: [u8; 32]) -> Option<(u64, [u8; 32])> {
        if is_zero_32(&cm) || self.next_leaf_index >= 1u64 << (2 * self.depth) {
            return None;
        }
        let idx = self.next_leaf_index;
        self.next_leaf_index += 1;
        self.root = Pool5Branch::append(&mut self.branch, self.depth, idx, cm);
        Some((idx, self.root))
    }

    fn node_at_prefix(&self, prefix_len: u64, level: usize, index: u64) -> [u8; 32] {
        let p = prefix_len;
        let start = index << (2 * level);
        if start >= p {
            return POOL5_QUAD_ZERO_HASHES[level];
        }
        let end = (index + 1) << (2 * level);
        if end <= p || prefix_len == self.next_leaf_index {
            return self.node(level, index);
        }
        let children =
            core::array::from_fn(|i| self.node_at_prefix(prefix_len, level - 1, index * 4 + i as u64));
        quad_node_hash(&children)
    }

    pub fn opening_at(&self, index: u64, prefix_len: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        if prefix_len > self.next_leaf_index || index >= prefix_len {
            return None;
        }
        let depth = if self.depth == POOL5_QUAD_MAX_DEPTH && prefix_len < POOL5_QUAD_START_CAP { POOL5_QUAD_DEPTH } else { self.depth };
        let mut path = Vec::with_capacity(depth);
        let mut pos = index;
        for lvl in 0..depth {
            let group = pos >> 2;
            let position = (pos & 3) as u8;
            let mut siblings = [[0u8; 32]; 3];
            let mut s = 0usize;
            for i in 0..4u64 {
                if i != u64::from(position) {
                    siblings[s] = self.node_at_prefix(prefix_len, lvl, group * 4 + i);
                    s += 1;
                }
            }
            path.push(QuadStep { position, siblings });
            pos = group;
        }
        Some((path, self.node_at_prefix(prefix_len, depth, 0)))
    }


}

/// Sparse host mirror of a `DRGPOOL5` 4-ary `TurboSHAKE256` tree (`depth` in `1..=12`).
/// Snapshots share their root. An append copies at most one row per level,
/// retaining every untouched subtree and updating unique rows in place.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SparsePool5Tree(SparseQuad);

#[cfg(feature = "alloc")]
impl SparsePool5Tree {
    pub fn new(depth: usize) -> Option<Self> { SparseQuad::new(depth).map(Self) }
    pub fn depth(&self) -> usize { self.0.depth }
    pub fn len(&self) -> u32 { self.0.next_leaf_index as u32 }
    pub fn is_empty(&self) -> bool { self.len() == 0 }
    pub fn root(&self) -> [u8; 32] { self.0.root }
    pub fn insert(&mut self, cm: [u8; 32]) -> Option<(u32, [u8; 32])> {
        self.0.insert(cm).map(|(i,h)| (i as u32,h))
    }
    pub fn opening_at(&self, index: u32, prefix_len: u32) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.0.opening_at(index.into(), prefix_len.into())
    }
    pub fn opening(&self, index: u32) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.opening_at(index, self.len())
    }
}

/// Note commitment tree interface shared by fixed-depth (`SparsePool5Tree`) and
/// dynamic-depth (`DynamicPool5Tree`) host trees.
#[cfg(feature = "alloc")]
pub trait Pool5NoteTree {
    fn opening(&self, index: u64) -> Option<(Vec<QuadStep>, [u8; 32])>;
    fn opening_at(&self, index: u64, prefix_len: u64) -> Option<(Vec<QuadStep>, [u8; 32])>;
}

#[cfg(feature = "alloc")]
impl Pool5NoteTree for SparsePool5Tree {
    fn opening(&self, index: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.0.opening_at(index, self.0.next_leaf_index)
    }
    fn opening_at(&self, index: u64, prefix_len: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.0.opening_at(index, prefix_len)
    }
}

/// A persistent note tree with two proof depths. At the first full root,
/// extend the left edge with canonical empty right subtrees. Positions and
/// nullifiers of already issued notes are unchanged. Historical openings
/// use the original depth of the selected prefix.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct DynamicPool5Tree(SparseQuad);

#[cfg(feature = "alloc")]
impl Default for DynamicPool5Tree {
    fn default() -> Self {
        Self(SparseQuad::new(POOL5_QUAD_DEPTH).expect("fixed starting depth"))
    }
}

#[cfg(feature = "alloc")]
impl DynamicPool5Tree {
    pub fn depth(&self) -> usize { self.0.depth }
    pub fn len(&self) -> u64 { self.0.next_leaf_index }
    pub fn is_empty(&self) -> bool { self.len() == 0 }
    pub fn root(&self) -> [u8; 32] { self.0.root }

    /// Construct a genuine persistent tree populated with `count` identical
    /// `leaf` commitments in `O(depth)` time via DAG sharing. Every index
    /// `0..count` has a real opening, and subsequent `insert` calls copy-on-write
    /// only along the newly written right edge.
    pub fn from_uniform_prefix(count: u64, leaf: [u8; 32]) -> Option<Self> {
        if count > POOL5_QUAD_CAP || (count > 0 && is_zero_32(&leaf)) {
            return None;
        }
        if count == 0 {
            return Some(Self::default());
        }
        let depth = if count < POOL5_QUAD_START_CAP {
            POOL5_QUAD_DEPTH
        } else {
            POOL5_QUAD_MAX_DEPTH
        };
        let mut full_hash = [[0u8; 32]; POOL5_QUAD_MAX_DEPTH + 1];
        let mut full_branch: [Option<Shared<Pool5Branch>>; POOL5_QUAD_MAX_DEPTH + 1] =
            Default::default();
        full_hash[0] = leaf;
        for h in 1..=depth {
            let hashes = [full_hash[h - 1]; 4];
            full_hash[h] = quad_node_hash(&hashes);
            let children = core::array::from_fn(|_| full_branch[h - 1].clone());
            full_branch[h] = Some(Shared::new(Pool5Branch { hashes, children }));
        }
        fn build(
            height: usize,
            rem: u64,
            full_hash: &[[u8; 32]; POOL5_QUAD_MAX_DEPTH + 1],
            full_branch: &[Option<Shared<Pool5Branch>>; POOL5_QUAD_MAX_DEPTH + 1],
        ) -> ([u8; 32], Option<Shared<Pool5Branch>>) {
            if rem == 0 {
                return (POOL5_QUAD_ZERO_HASHES[height], None);
            }
            let cap = 1u64 << (2 * height);
            if rem == cap {
                return (full_hash[height], full_branch[height].clone());
            }
            let level = height - 1;
            let stride = 1u64 << (2 * level);
            let full_c = (rem >> (2 * level)) as usize;
            let part = rem & (stride - 1);
            let mut hashes = [POOL5_QUAD_ZERO_HASHES[level]; 4];
            let mut children: [Option<Shared<Pool5Branch>>; 4] = Default::default();
            for i in 0..full_c {
                hashes[i] = full_hash[level];
                children[i] = full_branch[level].clone();
            }
            if part > 0 {
                let (h, b) = build(level, part, full_hash, full_branch);
                hashes[full_c] = h;
                children[full_c] = b;
            }
            (quad_node_hash(&hashes), Some(Shared::new(Pool5Branch { hashes, children })))
        }
        let (root, branch) = build(depth, count, &full_hash, &full_branch);
        Some(Self(SparseQuad {
            depth,
            next_leaf_index: count,
            root,
            branch,
        }))
    }

    pub fn insert(&mut self, cm: [u8; 32]) -> Option<(u64, [u8; 32])> {
        let (pos, _) = self.0.insert(cm)?;
        if self.len() == POOL5_QUAD_START_CAP {
            while self.0.depth < POOL5_QUAD_MAX_DEPTH {
                let mut row = Pool5Branch {
                    hashes: [POOL5_QUAD_ZERO_HASHES[self.0.depth]; 4],
                    children: Default::default(),
                };
                row.hashes[0] = self.0.root;
                row.children[0] = self.0.branch.take();
                self.0.root = quad_node_hash(&row.hashes);
                self.0.branch = Some(Shared::new(row));
                self.0.depth += 1;
            }
        }
        Some((pos, self.root()))
    }
    pub fn opening_at(&self, index: u64, prefix: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.0.opening_at(index, prefix)
    }
    pub fn opening(&self, index: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.opening_at(index, self.len())
    }
}

#[cfg(feature = "alloc")]
impl Pool5NoteTree for DynamicPool5Tree {
    fn opening(&self, index: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.opening(index)
    }
    fn opening_at(&self, index: u64, prefix_len: u64) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.opening_at(index, prefix_len)
    }
}

/// One input note witness for the `2-in / 3-out` `DRGPOOL5` spend circuit.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5InputWitness {
    pub note: DrgPool5Note,
    /// A dummy input carries a zero-value note and no tree membership.
    pub is_dummy: bool,
    /// Tree position (`< 4^depth`), whose base-4 digits are the path positions. The trace's
    /// leaf-index word and the nullifier use [`pool5_input_index`] of it.
    pub leaf_idx: u64,
    pub sk_spend: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub path: Vec<QuadStep>,
}

/// Complete witness of a `2-in / 3-out` `DRGPOOL5` spend matching
/// `PanZk.Pool.Pool5Spend.pool5SpendCircuit`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5SpendWitness {
    pub depth: usize,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub tx_asset_id: [u8; 32],
    pub in_notes: [Pool5InputWitness; 2],
    pub out_notes: [DrgPool5Note; 3],
    /// What leaves the notes. The public asset is `tx_asset_id` when this is not zero, and zero when it is.
    pub pub_out: u64,
    pub binding: [u8; 32],
}

/// Exact word-count formulas matching `PanZk.Pool.Pool5Spend`.
pub const fn pool5_in_stride(depth: usize) -> usize {
    1_322 + 345 * depth
}

pub const POOL5_OUT_STRIDE: usize = 337;

pub const fn pool5_spend_words(depth: usize) -> usize {
    58 + 2 * pool5_in_stride(depth) + 3 * POOL5_OUT_STRIDE
}

/// Witness trace words of the production depth-12 `DRGPOOL5` `2-in / 3-out` circuit (`11,993` words).
pub const POOL5_DEPTH12_WORDS: usize = pool5_spend_words(POOL5_QUAD_DEPTH);

#[cfg(feature = "alloc")]
#[inline]
fn carry_nonzero_mask(diff: u64) -> (u64, u64) {
    if diff == 0 {
        (0, 0)
    } else {
        (u64::MAX << diff.trailing_zeros(), u64::MAX)
    }
}

#[cfg(feature = "alloc")]
impl Pool5SpendWitness {
    /// Validate every constraint and materialize both the public [`Pool5SpendPublic`] statement and
    /// the exact `pool5_spend_words(self.depth)` witness word vector matching
    /// `PanZk.Pool.Pool5Spend.pool5SpendCircuit`.
    pub fn build_statement_and_trace(&self) -> Result<(Pool5SpendPublic, Vec<u64>), Pool5Error> {
        if self.depth == 0 || self.depth > POOL5_QUAD_MAX_DEPTH {
            return Err(Pool5Error::InvalidDepth);
        }
        let pub_asset = if self.pub_out > 0 {
            self.tx_asset_id
        } else {
            [0u8; 32]
        };

        let in_sum = check_pool5_conservation(
            &self.tx_asset_id,
            &[
                (&self.in_notes[0].note, self.in_notes[0].is_dummy),
                (&self.in_notes[1].note, self.in_notes[1].is_dummy),
            ],
            &[&self.out_notes[0], &self.out_notes[1], &self.out_notes[2]],
            &pub_asset,
            self.pub_out,
        )?;

        let mut w = alloc::vec![0u64; pool5_spend_words(self.depth)];
        let put32 = |w: &mut [u64], at: usize, v: &[u8; 32]| {
            for i in 0..4 {
                w[at + i] = u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap());
            }
        };
        let put24 = |w: &mut [u64], at: usize, v: &[u8; 24]| {
            for i in 0..3 {
                w[at + i] = u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap());
            }
        };
        let trace_hash = |w: &mut [u64], base: usize, tag: &[u8], body: &[u8]| -> State {
            let mut st = absorb_one_block(tag, body);
            w[base..base + 25].copy_from_slice(&st);
            for (k, &rc) in RC12.iter().enumerate() {
                round(&mut st, rc);
                w[base + 25 * (k + 1)..base + 25 * (k + 2)].copy_from_slice(&st);
            }
            st
        };

        put32(&mut w, 0, &self.pool_root);
        put32(&mut w, 4, &self.pool_scope);
        put32(&mut w, 28, &pub_asset);
        w[32] = self.pub_out;
        put32(&mut w, 33, &self.binding);

        put32(&mut w, 37, &self.tx_asset_id);
        // The mask of `pub_out != 0`, with its carry in the last word (Lean `flagCarry`).
        let (flag_carry, flag) = carry_nonzero_mask(self.pub_out);
        w[41] = flag;
        w[pool5_spend_words(self.depth) - 1] = flag_carry;
        let eff0 = if self.in_notes[0].is_dummy { 0 } else { self.in_notes[0].note.amount };
        let eff1 = if self.in_notes[1].is_dummy { 0 } else { self.in_notes[1].note.amount };
        w[42] = eff0;
        w[43] = eff1;
        w[44] = in_sum;
        let out01 = self.out_notes[0].amount + self.out_notes[1].amount;
        let out012 = out01 + self.out_notes[2].amount;
        w[45] = out01;
        w[46] = out012;

        let stride = pool5_in_stride(self.depth);
        let mut nfs = [[0u8; 32]; 2];
        let max_idx = 1u64 << (2 * self.depth);

        for (i, inp) in self.in_notes.iter().enumerate() {
            if inp.path.len() != self.depth {
                return Err(Pool5Error::MerklePathMismatch);
            }
            if inp.leaf_idx >= max_idx {
                return Err(Pool5Error::LeafIndexOutOfRange);
            }
            if !inp.is_dummy && !inp.note.is_standard() {
                return Err(Pool5Error::NonStandardNoteInSpend);
            }
            if inp.is_dummy && inp.note.amount != 0 {
                return Err(Pool5Error::ConservationViolation);
            }
            let index_word = pool5_input_index(inp.leaf_idx, inp.is_dummy);
            let b = 47 + stride * i;
            w[b] = if inp.is_dummy { u64::MAX } else { 0 };
            put32(&mut w, b + 1, &inp.sk_spend);
            put32(&mut w, b + 5, &inp.guardian_policy_root);
            put32(&mut w, b + 9, &inp.note.asset_id);
            w[b + 13] = inp.note.amount;
            put32(&mut w, b + 14, &inp.note.app_tag);
            put24(&mut w, b + 18, &inp.note.salt);
            w[b + 21] = index_word;

            // 1. pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)
            let st_pk = trace_hash(&mut w, b + 22, POOL5_PK_TAG, &inp.sk_spend);
            let pk_prf = limbs_to_32(&st_pk, 0);

            // 2. owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)
            let mut own_body = [0u8; 64];
            own_body[..32].copy_from_slice(&pk_prf);
            own_body[32..].copy_from_slice(&inp.guardian_policy_root);
            let st_own = trace_hash(&mut w, b + 347, POOL5_OWNER_TAG, &own_body);
            let owner_root = limbs_to_32(&st_own, 0);
            if !ct_eq_32(&owner_root, &inp.note.owner_root) {
                return Err(Pool5Error::OwnerRootMismatch);
            }

            // 3. cm_in = TurboSHAKE256("DRGPN5\x01" || note_body)
            let note_body = inp.note.body_bytes();
            let st_cm = trace_hash(&mut w, b + 672, POOL5_NOTE_TAG, &note_body);
            let cm_in = limbs_to_32(&st_cm, 0);

            // 4. nf = TurboSHAKE256("DRGNF5\x01" || sk_spend || cm_in || index_word || pool_scope)
            let mut nf_body = [0u8; 104];
            nf_body[0..32].copy_from_slice(&inp.sk_spend);
            nf_body[32..64].copy_from_slice(&cm_in);
            nf_body[64..72].copy_from_slice(&index_word.to_le_bytes());
            nf_body[72..104].copy_from_slice(&self.pool_scope);
            let st_nf = trace_hash(&mut w, b + 997, POOL5_NULLIFIER_TAG, &nf_body);
            let nf = limbs_to_32(&st_nf, 0);
            nfs[i] = nf;
            put32(&mut w, 8 + 4 * i, &nf);

            // 5. depth 4-ary Merkle levels, verifying exact base-4 digit match with leaf_idx.
            let mut cur = cm_in;
            for (t, step) in inp.path.iter().enumerate() {
                let expected_pos = ((inp.leaf_idx >> (2 * t)) & 3) as u8;
                if step.position != expected_pos {
                    return Err(Pool5Error::MerklePathMismatch);
                }
                let lv = b + 1_322 + 345 * t;
                let children = step.children(&cur);
                w[lv + usize::from(expected_pos)] = u64::MAX;
                let mut body = [0u8; 128];
                for (p, c) in children.iter().enumerate() {
                    put32(&mut w, lv + 4 + 4 * p, c);
                    body[32 * p..32 * p + 32].copy_from_slice(c);
                }
                let st_nd = trace_hash(&mut w, lv + 20, POOL_NODE_TAG, &body);
                cur = limbs_to_32(&st_nd, 0);
            }
            if !inp.is_dummy && !ct_eq_32(&cur, &self.pool_root) {
                return Err(Pool5Error::MerklePathMismatch);
            }
        }

        if ct_eq_32(&nfs[0], &nfs[1]) {
            return Err(Pool5Error::DuplicateNullifier);
        }

        let mut cm_out = [[0u8; 32]; 3];
        let out_base_0 = 47 + 2 * stride;
        for (j, note) in self.out_notes.iter().enumerate() {
            let o = out_base_0 + POOL5_OUT_STRIDE * j;
            w[o] = note.amount;
            put32(&mut w, o + 1, &note.owner_root);
            put32(&mut w, o + 5, &note.app_tag);
            put24(&mut w, o + 9, &note.salt);
            let st = trace_hash(&mut w, o + 12, POOL5_NOTE_TAG, &note.body_bytes());
            let cm = limbs_to_32(&st, 0);
            cm_out[j] = cm;
            put32(&mut w, 16 + 4 * j, &cm);
        }

        // 6. `neqNfRows` (`nf0 != nf1`, 10 words at `47 + 2 * stride + 3 * POOL5_OUT_STRIDE`):
        let neq_base = out_base_0 + 3 * POOL5_OUT_STRIDE;
        let mut ms = [0u64; 4];
        for k in 0..4 {
            let (c, m) = carry_nonzero_mask(w[8 + k] ^ w[12 + k]);
            w[neq_base + 2 * k] = c;
            w[neq_base + 2 * k + 1] = m;
            ms[k] = m;
        }
        w[neq_base + 8] = (!ms[0]) & (!ms[1]);
        w[neq_base + 9] = (!ms[2]) & (!ms[3]);

        let stmt = Pool5SpendPublic {
            pool_root: self.pool_root,
            pool_scope: self.pool_scope,
            nf0: nfs[0],
            nf1: nfs[1],
            cm_out,
            pub_asset,
            pub_out: self.pub_out,
            binding: self.binding,
        };
        Ok((stmt, w))
    }
}

// -------------------------------------------------------------------------------------------------
// Single-Source `8-to-1` `DRGPOOL5` Dust Consolidation (`PanZk.Pool.Pool5Consolidate`)
// -------------------------------------------------------------------------------------------------

/// Number of input note slots in `PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit` (`8`).
pub const POOL5_CONSOLIDATE_INPUTS: usize = 8;

/// Off-chain banked key families. Each retains the same 48 public words, with
/// nullifiers beyond the selected capacity constrained to zero in the circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsolidateWidth {
    Two,
    Four,
    Eight,
}

impl ConsolidateWidth {
    pub const fn for_inputs(count: usize) -> Option<Self> {
        match count {
            2 => Some(Self::Two),
            3..=4 => Some(Self::Four),
            5..=8 => Some(Self::Eight),
            _ => None,
        }
    }

    pub const fn capacity(self) -> usize {
        match self {
            Self::Two => 2,
            Self::Four => 4,
            Self::Eight => 8,
        }
    }

    /// Lean `slotWords`: each omitted slot keeps only its 18 zero opening
    /// words, dropping the extra amount word and all hash and path words.
    pub const fn trace_words(self, depth: usize) -> usize {
        pool5_consolidate_words(depth)
            - (POOL5_CONSOLIDATE_INPUTS - self.capacity()) * (976 + 345 * depth)
    }
}

/// Number of public `u64` words in `pool5ConsolidateCircuit` (`48` words):
/// `pool_root(4) || pool_scope(4) || nf0..nf7(32) || cm_out(4) || binding(4)`.
pub const POOL5_CONSOLIDATE_PUB_WORDS: usize = 48;

/// Canonical verifier public-I/O block length for `POOL5_CONSOLIDATE_PUB_WORDS` (`482 B`).
pub const POOL5_CONSOLIDATE_PUB_IO_BYTES: usize = 2 + 10 * POOL5_CONSOLIDATE_PUB_WORDS;

/// Exact witness trace length of `pool5ConsolidateCircuit(depth)` (`14,857` words at `d = 2`).
pub const fn pool5_consolidate_words(depth: usize) -> usize {
    9_337 + 2_760 * depth
}

const _: () = {
    assert!(pool5_consolidate_words(2) == 14_857);
};

/// Public statement (`48` `u64` words) of `PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5ConsolidatePublic {
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub nfs: [[u8; 32]; POOL5_CONSOLIDATE_INPUTS],
    pub cm_out: [u8; 32],
    pub binding: [u8; 32],
}

impl Pool5ConsolidatePublic {
    /// Canonical `48` public `u64` words matching `Pool5ConsolidatePubWires.toPubIo`.
    pub fn public_words(&self) -> [u64; POOL5_CONSOLIDATE_PUB_WORDS] {
        fn push32(out: &mut [u64; POOL5_CONSOLIDATE_PUB_WORDS], cur: &mut usize, src: &[u8; 32]) {
            for i in 0..4 {
                out[*cur] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().unwrap());
                *cur += 1;
            }
        }
        let mut out = [0u64; POOL5_CONSOLIDATE_PUB_WORDS];
        let mut cur = 0usize;
        push32(&mut out, &mut cur, &self.pool_root);
        push32(&mut out, &mut cur, &self.pool_scope);
        for nf in &self.nfs {
            push32(&mut out, &mut cur, nf);
        }
        push32(&mut out, &mut cur, &self.cm_out);
        push32(&mut out, &mut cur, &self.binding);
        debug_assert_eq!(cur, POOL5_CONSOLIDATE_PUB_WORDS);
        out
    }

    /// Canonical verifier public-I/O encoding: `count_le16 || (idx_le16 || val_le64) * 48`.
    pub fn public_io(&self) -> [u8; POOL5_CONSOLIDATE_PUB_IO_BYTES] {
        encode_public_io_words(&self.public_words())
    }

    /// Verifier `PQVERF02` statements root (`keccak256(1_le16 || keccak256(public_io))`).
    pub fn statements_root(&self) -> [u8; 32] {
        single_statement_root(&self.public_io())
    }
}

/// One masked input slot for `8-to-1` `DRGPOOL5` dust consolidation.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5ConsolidateInput {
    /// `true` for a real note authenticated in `pool_root`; `false` for a dummy padding slot
    /// (contributes `0` and emits an all-zero nullifier without burning a real nullifier).
    pub active: bool,
    /// Per-slot diversified guardian root whose `pool5_owner_root(pk_prf, guardian_policy_root)`
    /// matches `note.owner_root` when active.
    pub guardian_policy_root: [u8; 32],
    pub note: DrgPool5Note,
    pub leaf_idx: u64,
    pub path: Vec<QuadStep>,
}

#[cfg(feature = "alloc")]
impl Pool5ConsolidateInput {
    /// Construct an inactive dummy padding slot (`active = false`, `amount = 0`, `leaf_idx = 0`).
    pub fn dummy(depth: usize, owner_root: [u8; 32], salt: [u8; 24]) -> Self {
        Self {
            active: false,
            guardian_policy_root: [0u8; 32],
            note: DrgPool5Note::standard([0u8; 32], 0, owner_root, salt),
            leaf_idx: 0,
            path: alloc::vec![
                QuadStep {
                    position: 0,
                    siblings: [[0u8; 32]; 3],
                };
                depth
            ],
        }
    }
}

/// Complete witness of an `8-to-1` `DRGPOOL5` dust consolidation matching
/// `PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit` (`SlabDsl` / `SlabM`).
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5ConsolidateWitness {
    pub depth: usize,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub tx_asset_id: [u8; 32],
    pub sk_spend: [u8; 32],
    /// Diversified guardian root of the single consolidated output note.
    pub out_guardian_policy_root: [u8; 32],
    pub inputs: [Pool5ConsolidateInput; POOL5_CONSOLIDATE_INPUTS],
    pub out_salt: [u8; 24],
    pub binding: [u8; 32],
}

#[cfg(feature = "alloc")]
impl Pool5ConsolidateWitness {
    /// Validate asset uniformity, ownership, membership, and overflow-free 8-way conservation,
    /// materializing `(Pool5ConsolidatePublic, consolidated_note, witness_trace)` with zero magic
    /// word offsets matching `PanZk.Pool.Pool5Consolidate.pool5ConsolidateM`.
    pub fn build_statement_and_trace(
        &self,
    ) -> Result<(Pool5ConsolidatePublic, DrgPool5Note, Vec<u64>), Pool5Error> {
        self.build_for_width(ConsolidateWidth::Eight)
    }

    /// Synthesize a trace for the selected banked key. Refuse any active input
    /// outside its capacity before doing work on the shared key or the tree.
    pub fn build_for_width(
        &self,
        width: ConsolidateWidth,
    ) -> Result<(Pool5ConsolidatePublic, DrgPool5Note, Vec<u64>), Pool5Error> {
        if self.inputs[width.capacity()..].iter().any(|inp| inp.active) {
            return Err(Pool5Error::ConservationViolation);
        }
        if self.depth == 0 || self.depth > POOL5_QUAD_DEPTH {
            return Err(Pool5Error::InvalidDepth);
        }
        let pk_prf = pool5_pk_prf(&self.sk_spend);
        let out_owner_root = pool5_owner_root(&pk_prf, &self.out_guardian_policy_root);
        let max_idx = 1u64 << (2 * self.depth);

        let mut eff = [0u64; POOL5_CONSOLIDATE_INPUTS];
        let mut nfs = [[0u8; 32]; POOL5_CONSOLIDATE_INPUTS];

        for (i, inp) in self.inputs[..width.capacity()].iter().enumerate() {
            if inp.path.len() != self.depth {
                return Err(Pool5Error::MerklePathMismatch);
            }
            if inp.leaf_idx >= max_idx {
                return Err(Pool5Error::LeafIndexOutOfRange);
            }
            if inp.active {
                let slot_owner_root = pool5_owner_root(&pk_prf, &inp.guardian_policy_root);
                if !ct_eq_32(&inp.note.asset_id, &self.tx_asset_id) {
                    return Err(Pool5Error::AssetMismatch);
                }
                if !inp.note.is_standard() {
                    return Err(Pool5Error::NonStandardNoteInSpend);
                }
                if !ct_eq_32(&inp.note.owner_root, &slot_owner_root) {
                    return Err(Pool5Error::OwnerRootMismatch);
                }
                eff[i] = inp.note.amount;
                let cm = inp.note.commitment();
                nfs[i] = pool5_nullifier(&self.sk_spend, &cm, inp.leaf_idx, &self.pool_scope);
            }
        }
        for i in 0..POOL5_CONSOLIDATE_INPUTS {
            if !self.inputs[i].active {
                continue;
            }
            for j in (i + 1)..POOL5_CONSOLIDATE_INPUTS {
                if self.inputs[j].active && ct_eq_32(&nfs[i], &nfs[j]) {
                    return Err(Pool5Error::DuplicateNullifier);
                }
            }
        }

        // Balanced overflow-free 8-way sum (`addNoOverflowW` tree).
        let s01 = eff[0].checked_add(eff[1]).ok_or(Pool5Error::Overflow)?;
        let s23 = eff[2].checked_add(eff[3]).ok_or(Pool5Error::Overflow)?;
        let s45 = eff[4].checked_add(eff[5]).ok_or(Pool5Error::Overflow)?;
        let s67 = eff[6].checked_add(eff[7]).ok_or(Pool5Error::Overflow)?;
        let s03 = s01.checked_add(s23).ok_or(Pool5Error::Overflow)?;
        let s47 = s45.checked_add(s67).ok_or(Pool5Error::Overflow)?;
        let total_amt = s03.checked_add(s47).ok_or(Pool5Error::Overflow)?;

        let out_note =
            DrgPool5Note::standard(self.tx_asset_id, total_amt, out_owner_root, self.out_salt);
        let cm_out = out_note.commitment();
        let stmt = Pool5ConsolidatePublic {
            pool_root: self.pool_root,
            pool_scope: self.pool_scope,
            nfs,
            cm_out,
            binding: self.binding,
        };

        // Sequential `SlabM` cursor — zero hardcoded magic offsets!
        let mut w = Vec::with_capacity(width.trace_words(self.depth));
        let push32 = |w: &mut Vec<u64>, v: &[u8; 32]| {
            for i in 0..4 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push24 = |w: &mut Vec<u64>, v: &[u8; 24]| {
            for i in 0..3 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push_hash = |w: &mut Vec<u64>, tag: &[u8], body: &[u8]| -> [u8; 32] {
            let mut st = absorb_one_block(tag, body);
            w.extend_from_slice(&st);
            for &rc in &RC12 {
                round(&mut st, rc);
                w.extend_from_slice(&st);
            }
            limbs_to_32(&st, 0)
        };

        // 1. Public statement (`48` words):
        w.extend_from_slice(&stmt.public_words());

        // 2. Shared private spend key & asset (`8 + 325 = 333` words):
        push32(&mut w, &self.sk_spend);
        push32(&mut w, &self.tx_asset_id);
        let pk_out = push_hash(&mut w, POOL5_PK_TAG, &self.sk_spend);
        debug_assert_eq!(pk_out, pk_prf);

        // 3. Masked input slots followed by zero openings (`consolidateSlot`).
        for (i, inp) in self.inputs[..width.capacity()].iter().enumerate() {
            w.push(if inp.active { u64::MAX } else { 0 });
            push32(&mut w, &inp.guardian_policy_root);
            push32(&mut w, &inp.note.asset_id);
            w.push(inp.note.amount);
            push32(&mut w, &inp.note.app_tag);
            push24(&mut w, &inp.note.salt);
            w.push(inp.leaf_idx);
            w.push(eff[i]);

            let mut own_body = [0u8; 64];
            own_body[0..32].copy_from_slice(&pk_prf);
            own_body[32..64].copy_from_slice(&inp.guardian_policy_root);
            let slot_owner_root = push_hash(&mut w, POOL5_OWNER_TAG, &own_body);

            // Circuit feeds this slot's derived `slot_owner_root` into the note commitment sponge.
            let slot_note = DrgPool5Note {
                owner_root: slot_owner_root,
                ..inp.note
            };
            let cm_in = push_hash(&mut w, POOL5_NOTE_TAG, &slot_note.body_bytes());

            let mut nf_body = [0u8; 104];
            nf_body[0..32].copy_from_slice(&self.sk_spend);
            nf_body[32..64].copy_from_slice(&cm_in);
            nf_body[64..72].copy_from_slice(&inp.leaf_idx.to_le_bytes());
            nf_body[72..104].copy_from_slice(&self.pool_scope);
            let nf_calc = push_hash(&mut w, POOL5_NULLIFIER_TAG, &nf_body);
            if inp.active {
                debug_assert_eq!(nf_calc, nfs[i]);
            }

            let mut cur = cm_in;
            for (t, step) in inp.path.iter().enumerate() {
                let expected_pos = ((inp.leaf_idx >> (2 * t)) & 3) as u8;
                if step.position != expected_pos {
                    return Err(Pool5Error::MerklePathMismatch);
                }
                for p in 0..4u8 {
                    w.push(if p == expected_pos { u64::MAX } else { 0 });
                }
                let children = step.children(&cur);
                let mut nd_body = [0u8; 128];
                for (p, child) in children.iter().enumerate() {
                    push32(&mut w, child);
                    nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
                }
                cur = push_hash(&mut w, POOL_NODE_TAG, &nd_body);
            }
            if inp.active && !ct_eq_32(&cur, &self.pool_root) {
                return Err(Pool5Error::MerklePathMismatch);
            }
        }

        w.resize(w.len() + 18 * (POOL5_CONSOLIDATE_INPUTS - width.capacity()), 0);

        // 4. Balanced overflow-free addition tree (`7` words):
        w.extend_from_slice(&[s01, s23, s45, s67, s03, s47, total_amt]);

        // 5. Consolidated `135 B` standard output note (`outGuard`, `outOwner`, `outAppTag = 0`, `outSalt`, `cmOut`):
        push32(&mut w, &self.out_guardian_policy_root);
        let mut out_own_body = [0u8; 64];
        out_own_body[0..32].copy_from_slice(&pk_prf);
        out_own_body[32..64].copy_from_slice(&self.out_guardian_policy_root);
        let out_owner_calc = push_hash(&mut w, POOL5_OWNER_TAG, &out_own_body);
        debug_assert_eq!(out_owner_calc, out_owner_root);
        w.extend_from_slice(&[0u64; 4]);
        push24(&mut w, &self.out_salt);
        let cm_out_calc = push_hash(&mut w, POOL5_NOTE_TAG, &out_note.body_bytes());
        debug_assert_eq!(cm_out_calc, cm_out);

        // 6. Active pairwise distinctness (`assertPairwiseActiveNeq`, 28 * 12 = 336 words):
        for i in 0..POOL5_CONSOLIDATE_INPUTS {
            let en_i = if self.inputs[i].active { u64::MAX } else { 0 };
            for j in (i + 1)..POOL5_CONSOLIDATE_INPUTS {
                let en_j = if self.inputs[j].active { u64::MAX } else { 0 };
                w.push(en_i & en_j);
                let mut ms = [0u64; 4];
                for k in 0..4 {
                    let wi = u64::from_le_bytes(nfs[i][8 * k..8 * k + 8].try_into().unwrap());
                    let wj = u64::from_le_bytes(nfs[j][8 * k..8 * k + 8].try_into().unwrap());
                    let (c, m) = carry_nonzero_mask(wi ^ wj);
                    w.push(c);
                    w.push(m);
                    ms[k] = m;
                }
                let z01 = (!ms[0]) & (!ms[1]);
                let z23 = (!ms[2]) & (!ms[3]);
                w.push(z01);
                w.push(z23);
                w.push(z01 & z23);
            }
        }

        debug_assert_eq!(w.len(), width.trace_words(self.depth));
        Ok((stmt, out_note, w))
    }
}

/// Synthesize the single-source `PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit`
/// public statement, consolidated output note, and exact witness trace.
#[cfg(feature = "alloc")]
pub fn synthesize_pool5_consolidate_witness(
    wit: &Pool5ConsolidateWitness,
) -> Result<(Pool5ConsolidatePublic, DrgPool5Note, Vec<u64>), Pool5Error> {
    wit.build_statement_and_trace()
}

/// Single-source Lean-emitted depth-2 `8-to-1` `DRGPOOL5` dust consolidation `WPRG` v1 circuit
/// (`14,857` words, `14,961` AND rows, `48` public words), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_CONSOLIDATE_D2_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_consolidate_d2.wprg.gz");

#[cfg(feature = "std")]
fn inflate_pool5_vk(gz: &[u8], capacity: usize) -> (Vec<u8>, [u8; 32]) {
    use std::io::Read;
    let mut dec = flate2::read::GzDecoder::new(gz);
    let mut wprg = Vec::with_capacity(capacity);
    dec.read_to_end(&mut wprg)
        .expect("embedded Lean Pool5 WPRG gzip must decompress");
    dsig_solana_wire::prover::encode_vk_payload(&wprg, &[], &[])
}

/// The banked depth-2 spend key (`crate::pool5_banked`), the one the wallet proves under.
#[cfg(feature = "std")]
pub fn pool5_spend_d2_vk() -> &'static (Vec<u8>, [u8; 32]) {
    crate::pool5_banked::banked_vk(crate::pool5_banked::BankedCircuit::Spend, 2)
        .expect("dreggference-wire ships the banked spend key at depth 2")
}

/// The banked depth-12 spend key, the one a Solana pool registers for opcode `98`.
#[cfg(feature = "std")]
pub fn pool5_spend_d12_vk() -> &'static (Vec<u8>, [u8; 32]) {
    crate::pool5_banked::banked_vk(crate::pool5_banked::BankedCircuit::Spend, POOL5_QUAD_DEPTH)
        .expect("dreggference-wire ships the banked spend key at depth 12")
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `pool5ConsolidateCircuit 2`.
#[cfg(feature = "std")]
pub fn pool5_consolidate_d2_vk() -> &'static (Vec<u8>, [u8; 32]) {
    static VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> = std::sync::OnceLock::new();
    VK.get_or_init(|| inflate_pool5_vk(POOL5_CONSOLIDATE_D2_WPRG_GZ, 3_300_000))
}

/// Only depth 2 has a registered consolidation key. A valid depth-12 witness
/// does not make that depth provable by this helper.
/// Synthesize the `8-to-1` `DRGPOOL5` consolidation witness, generate a `dsig-solana-wire` HVZK
/// proof (`Everyday80` or `Standard128`), and locally self-verify it against the pinned Lean VK.
#[cfg(feature = "std")]
pub fn prove_pool5_consolidate(
    wit: &Pool5ConsolidateWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(Pool5ConsolidatePublic, DrgPool5Note, dsig_solana_wire::prover::ProvedSlab), Pool5Error>
{
    if wit.depth != 2 {
        return Err(Pool5Error::InvalidDepth);
    }
    if is_zero_32(entropy) {
        return Err(Pool5Error::InvalidSpendGate);
    }
    let (stmt, out_note, trace) = synthesize_pool5_consolidate_witness(wit)?;
    let (vk_payload, vk_digest) = pool5_consolidate_d2_vk();
    let pub_raw = stmt.public_words();
    let mut pub_words = [(0u16, 0u64); POOL5_CONSOLIDATE_PUB_WORDS];
    for (i, &word) in pub_raw.iter().enumerate() {
        pub_words[i] = (i as u16, word);
    }
    let proved = dsig_solana_wire::prover::prove_solana_slab_with_tier(
        vk_payload,
        &trace,
        &pub_words,
        tier,
        entropy,
    );
    if proved.vk_digest != *vk_digest || proved.statements_root != stmt.statements_root() {
        return Err(Pool5Error::InvalidSpendGate);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk_payload, &proved, tier)
        .map_err(|_| Pool5Error::ConservationViolation)?;
    Ok((stmt, out_note, proved))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pool_spend::{POOL_QUAD_DEPTH, POOL_QUAD_ZERO_HASHES};
    use dsig_field::keccak::turboshake256;

    #[test]
    fn rejected_vault_updates_preserve_all_counters() {
        let mut v = Pool5AssetVault {
            pool_id: [1; 32],
            asset_mint: [2; 32],
            liability: 0,
            total_inflow: 0,
            total_outflow: 0,
            decimals: 0,
            bump: 1,
            token_vault_bump: 0,
        };
        v.credit(u64::MAX).unwrap();
        v.debit(u64::MAX - 10).unwrap();
        let before = v;
        assert_eq!(v.credit(1), Err(Pool5Error::Overflow));
        assert_eq!(v, before);
        assert_eq!(v.debit(11), Err(Pool5Error::InsufficientVaultFunds));
        assert_eq!(v, before);
        v.debit(10).unwrap();
        assert_eq!(v.liability, 0);
        assert_eq!(v.total_outflow, v.total_inflow);

        // Even an inconsistent imported state must stay unchanged on error.
        let mut inconsistent = Pool5AssetVault { liability: 1, ..v };
        let before = inconsistent;
        assert_eq!(inconsistent.debit(1), Err(Pool5Error::Overflow));
        assert_eq!(inconsistent, before);
    }

    #[test]
    fn note_135b_and_nullifier_111b_match_reference_turboshake256() {
        let sk_spend = [0x11u8; 32];
        let guard_root = [0x22u8; 32];
        let pk_prf = pool5_pk_prf(&sk_spend);
        let owner_root = pool5_owner_root(&pk_prf, &guard_root);

        let note = DrgPool5Note {
            asset_id: [0x33u8; 32],
            amount: 1_234_567_890,
            owner_root,
            app_tag: [0x44u8; 32],
            salt: [0x55u8; 24],
        };
        let pre = note.preimage();
        assert_eq!(pre.len(), 135);
        assert_eq!(DrgPool5Note::from_preimage(&pre), Some(note));

        let mut ref_cm = [0u8; 32];
        turboshake256(&pre, POOL_HASH_DOMAIN, &mut ref_cm);
        assert_eq!(note.commitment(), ref_cm);

        let scope = pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0xCC; 32]);
        let scope_other_genesis = pool5_scope(&[0xAA; 32], &[0xBD; 32], &[0xCC; 32]);
        assert_ne!(scope, scope_other_genesis);

        let nf = pool5_nullifier(&sk_spend, &ref_cm, 42, &scope);
        let mut nf_pre = [0u8; 111];
        nf_pre[0..7].copy_from_slice(POOL5_NULLIFIER_TAG);
        nf_pre[7..39].copy_from_slice(&sk_spend);
        nf_pre[39..71].copy_from_slice(&ref_cm);
        nf_pre[71..79].copy_from_slice(&42u64.to_le_bytes());
        nf_pre[79..111].copy_from_slice(&scope);
        let mut ref_nf = [0u8; 32];
        turboshake256(&nf_pre, POOL_HASH_DOMAIN, &mut ref_nf);
        assert_eq!(nf, ref_nf);
        assert_ne!(nf, pool5_nullifier(&sk_spend, &ref_cm, 42, &scope_other_genesis));
    }

    #[test]
    fn pool5_zero_hashes_extend_pool4_and_match_onchain_frontier() {
        for l in 0..=POOL_QUAD_DEPTH {
            assert_eq!(POOL5_QUAD_ZERO_HASHES[l], POOL_QUAD_ZERO_HASHES[l]);
        }
        for l in 0..POOL5_QUAD_DEPTH {
            assert_eq!(
                POOL5_QUAD_ZERO_HASHES[l + 1],
                quad_node_hash(&[POOL5_QUAD_ZERO_HASHES[l]; 4])
            );
        }

        let params = Pool5Params {
            pool_id: [0x10; 32],
            cluster_genesis: [0x20; 32],
            verifier_program: [0x30; 32],
            spend_vk_digest: [0x40; 32],
            coreceipt_fill_vk_digest: [0x50; 32],
            payword_vk_digest: [0x60; 32],
            joinsplit_vk_digest: [0x70; 32],
            association_vk_digest: [0x80; 32],
            depth: POOL5_QUAD_DEPTH as u8,
            bump: 254,
            min_security_tier: ZK_RECEIPT_TIER_STANDARD128,
        };
        let mut onchain = Pool5State::new_boxed(&params).unwrap();
        let mut sparse = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        assert_eq!(onchain.current_root(), sparse.root());
        for i in 1..=20u8 {
            let cm = [i; 32];
            let (idx_a, root_a) = onchain.insert_leaf(cm).unwrap();
            let (idx_b, root_b) = sparse.insert(cm).unwrap();
            assert_eq!(idx_a, idx_b);
            assert_eq!(root_a, root_b);
            assert!(onchain.is_known_root(&root_a));
        }
    }

    #[test]
    fn sparse_pool5_snapshots_preserve_roots_and_historical_openings() {
        // Pool4 uses the same node hash and the original flat node map.
        // Extend its paths with empty siblings for the two extra Pool5 levels.
        use crate::pool_spend::{quad_path_root, SparseQuadPoolTree};
        for depth in [1, 2, 4, POOL5_QUAD_DEPTH] {
            let common = depth.min(POOL_QUAD_DEPTH);
            let mut reference = SparseQuadPoolTree::new(common).unwrap();
            let mut tree = SparsePool5Tree::new(depth).unwrap();
            let mut leaves = Vec::new();
            let n = 259.min(1u32 << (2 * depth));
            for i in 0..n {
                let mut cm = [7; 32];
                cm[..4].copy_from_slice(&i.to_le_bytes());
                leaves.push(cm);
                let (pos, mut root) = reference.insert(cm).unwrap();
                for &zero in &POOL5_QUAD_ZERO_HASHES[common..depth] {
                    root = quad_node_hash(&[root, zero, zero, zero]);
                }
                assert_eq!(tree.insert(cm), Some((pos, root)));
            }
            let before = tree.clone();
            assert!(Shared::ptr_eq(
                before.0.branch.as_ref().unwrap(),
                tree.0.branch.as_ref().unwrap()
            ));
            assert_eq!(tree.insert([0; 32]), None);
            if n == 1 << (2 * depth) {
                assert_eq!(tree.insert([1; 32]), None);
            } else {
                tree.insert([1; 32]).unwrap();
                assert_ne!(tree.root(), before.root());
            }
            assert_eq!(before.len(), n);
            assert_eq!(before.opening(n), None);
            assert_eq!(before.opening_at(0, n + 1), None);
            for prefix in (1..=n).filter(|&p| p <= 18 || p == n || p % 64 <= 1) {
                for index in [0, prefix / 2, prefix - 1] {
                    let (mut path, _) = reference.opening_at(index, prefix).unwrap();
                    for &zero in &POOL5_QUAD_ZERO_HASHES[common..depth] {
                        path.push(QuadStep { position: 0, siblings: [zero; 3] });
                    }
                    let expected = Some((path.clone(), quad_path_root(&leaves[index as usize], &path)));
                    assert_eq!(before.opening_at(index, prefix), expected);
                    assert_eq!(tree.opening_at(index, prefix), expected);
                }
            }
        }
    }

    #[test]
    fn sparse_pool5_branches_share_only_untouched_rows() {
        let mut tree = SparsePool5Tree::new(2).unwrap();
        for i in 1..=5 {
            tree.insert([i; 32]).unwrap();
        }
        let mut draft = tree.clone();
        draft.insert([6; 32]).unwrap();
        let original = &tree.0.branch.as_ref().unwrap().children;
        let changed = &draft.0.branch.as_ref().unwrap().children;
        let shared = |i: usize| {
            Shared::ptr_eq(original[i].as_ref().unwrap(), changed[i].as_ref().unwrap())
        };
        assert!(shared(0));
        assert!(!shared(1));
        assert_eq!(tree.0.node(0, 5), [0; 32]);
        assert_eq!(draft.0.node(0, 5), [6; 32]);
        assert_eq!(draft.opening_at(4, 5), tree.opening(4));
    }

    #[test]
    fn conservation_blocks_u64_wraparound_and_asset_mixing() {
        let sol = [0u8; 32];
        let usdc = [0x07u8; 32];
        let own = [0x88u8; 32];
        let n0 = DrgPool5Note::standard(sol, u64::MAX, own, [1; 24]);
        let n1 = DrgPool5Note::standard(sol, 1, own, [2; 24]);
        let o0 = DrgPool5Note::standard(sol, 0, own, [3; 24]);
        let o1 = DrgPool5Note::standard(sol, 0, own, [4; 24]);
        let o2 = DrgPool5Note::standard(sol, 0, own, [5; 24]);
        // Overflow in inputs must be rejected (zero 64-bit wraparound!).
        assert_eq!(
            check_pool5_conservation(&sol, &[(&n0, false), (&n1, false)], &[&o0, &o1, &o2], &[0; 32], 0),
            Err(Pool5Error::Overflow)
        );
        // Dummy input with u64::MAX is ignored (effective 0), so real n1 (1) == o0(1) succeeds!
        let o0_one = DrgPool5Note::standard(sol, 1, own, [3; 24]);
        assert_eq!(
            check_pool5_conservation(&sol, &[(&n0, true), (&n1, false)], &[&o0_one, &o1, &o2], &[0; 32], 0),
            Ok(1)
        );
        // Cross-asset output mismatch rejected.
        let o_bad_asset = DrgPool5Note::standard(usdc, 1, own, [6; 24]);
        assert_eq!(
            check_pool5_conservation(&sol, &[(&n0, true), (&n1, false)], &[&o_bad_asset, &o1, &o2], &[0; 32], 0),
            Err(Pool5Error::AssetMismatch)
        );
        // Public withdrawal requires pub_asset == tx_asset_id.
        assert_eq!(
            check_pool5_conservation(&usdc, &[(&DrgPool5Note::standard(usdc, 50, own, [1; 24]), false), (&n0, true)], &[&DrgPool5Note::standard(usdc, 30, own, [2; 24]), &DrgPool5Note::standard(usdc, 0, own, [3; 24]), &DrgPool5Note::standard(usdc, 0, own, [4; 24])], &sol, 20),
            Err(Pool5Error::PublicAssetMismatch)
        );
        // A spend that moves nothing out publishes no asset.
        assert_eq!(
            check_pool5_conservation(&usdc, &[(&DrgPool5Note::standard(usdc, 50, own, [1; 24]), false), (&n0, true)], &[&DrgPool5Note::standard(usdc, 50, own, [2; 24]), &DrgPool5Note::standard(usdc, 0, own, [3; 24]), &DrgPool5Note::standard(usdc, 0, own, [4; 24])], &usdc, 0),
            Err(Pool5Error::PublicAssetMismatch)
        );
    }

    #[test]
    fn init_rejects_zero_or_equal_vk_digests() {
        let good = Pool5Params {
            pool_id: [0x10; 32],
            cluster_genesis: [0x20; 32],
            verifier_program: [0x30; 32],
            spend_vk_digest: [0x40; 32],
            coreceipt_fill_vk_digest: [0x50; 32],
            payword_vk_digest: [0x60; 32],
            joinsplit_vk_digest: [0x70; 32],
            association_vk_digest: [0x80; 32],
            depth: 2,
            bump: 254,
            min_security_tier: ZK_RECEIPT_TIER,
        };
        assert!(Pool5State::new_boxed(&good).is_ok());
        let same = Pool5Params { coreceipt_fill_vk_digest: good.spend_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&same).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let same_pw_spend = Pool5Params { payword_vk_digest: good.spend_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&same_pw_spend).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let same_pw_fill = Pool5Params { payword_vk_digest: good.coreceipt_fill_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&same_pw_fill).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let zero_spend = Pool5Params { spend_vk_digest: [0; 32], ..good };
        assert_eq!(Pool5State::new_boxed(&zero_spend).err(), Some(Pool5Error::ZeroVkDigest));
        let zero_fill = Pool5Params { coreceipt_fill_vk_digest: [0; 32], ..good };
        assert_eq!(Pool5State::new_boxed(&zero_fill).err(), Some(Pool5Error::ZeroVkDigest));
        let zero_payword = Pool5Params { payword_vk_digest: [0; 32], ..good };
        assert_eq!(Pool5State::new_boxed(&zero_payword).err(), Some(Pool5Error::ZeroVkDigest));
        let zero_js = Pool5Params { joinsplit_vk_digest: [0; 32], ..good };
        assert_eq!(Pool5State::new_boxed(&zero_js).err(), Some(Pool5Error::ZeroVkDigest));
        let js_spend = Pool5Params { joinsplit_vk_digest: good.spend_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&js_spend).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let js_pw = Pool5Params { joinsplit_vk_digest: good.payword_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&js_pw).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let js_fill = Pool5Params { joinsplit_vk_digest: good.coreceipt_fill_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&js_fill).err(), Some(Pool5Error::VkDigestsNotDistinct));
        let zero_assoc = Pool5Params { association_vk_digest: [0; 32], ..good };
        assert_eq!(Pool5State::new_boxed(&zero_assoc).err(), Some(Pool5Error::ZeroVkDigest));
        let assoc_js = Pool5Params { association_vk_digest: good.joinsplit_vk_digest, ..good };
        assert_eq!(Pool5State::new_boxed(&assoc_js).err(), Some(Pool5Error::VkDigestsNotDistinct));
    }

    #[test]
    fn payword_app_tag_and_witness_builder_roundtrip() {
        let sk0 = [0x12u8; 32];
        let g0 = [0x34u8; 32];
        let own0 = pool5_owner_root(&pool5_pk_prf(&sk0), &g0);
        let asset = [0xAAu8; 32];
        let chan_secret = [0x53u8; 32];
        let pw_terms = Pool5PayWordChannelTerms::open_from_seed(
            &[0x51; 32],
            4,
            100,
            1_000,
            [0x52; 32],
            own0,
        )
        .unwrap();
        let in_note0 = DrgPool5Note::standard(asset, 1000, own0, [0x01; 24]);
        let dummy_note = DrgPool5Note::standard([0xFF; 32], 0, own0, [0x02; 24]);

        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (idx0, root) = tree.insert(in_note0.commitment()).unwrap();
        let (path0, root0) = tree.opening(idx0).unwrap();
        assert_eq!(root, root0);

        let dummy_path = alloc::vec![
            QuadStep {
                position: 0,
                siblings: [[0u8; 32]; 3],
            };
            POOL5_QUAD_DEPTH
        ];
        let out_payword = pw_terms.channel_note(asset, 400, &chan_secret, [0x03; 24]);
        assert_eq!(out_payword.app_tag, pw_terms.app_tag());
        assert_eq!(out_payword.owner_root, pw_terms.note_owner_root(&chan_secret));
        assert!(Pool5AppTag::ShieldedPayWord(pw_terms).matches_note(&out_payword));
        let out_change = DrgPool5Note::standard(asset, 550, own0, [0x04; 24]);
        let out_relayer = DrgPool5Note::standard(asset, 10, [0x99; 32], [0x05; 24]);
        let scope = pool5_scope(&[0x77; 32], &[0x88; 32], &[0x99; 32]);

        let wit = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            in_notes: [
                Pool5InputWitness {
                    note: in_note0,
                    is_dummy: false,
                    leaf_idx: u64::from(idx0),
                    sk_spend: sk0,
                    guardian_policy_root: g0,
                    path: path0,
                },
                Pool5InputWitness {
                    note: dummy_note,
                    is_dummy: true,
                    leaf_idx: 0,
                    sk_spend: sk0,
                    guardian_policy_root: g0,
                    path: dummy_path,
                },
            ],
            out_notes: [out_payword, out_change, out_relayer],
            pub_out: 40,
            binding: [0xEE; 32],
        };
        let (stmt, trace) = wit.build_statement_and_trace().unwrap();
        assert_eq!(trace.len(), POOL5_DEPTH12_WORDS);
        assert_eq!(stmt.pub_asset, asset);
        assert_eq!(stmt.pub_out, 40);
        assert_eq!(stmt.cm_out[0], out_payword.commitment());
        assert_eq!(stmt.cm_out[1], out_change.commitment());
        assert_eq!(stmt.cm_out[2], out_relayer.commitment());
        assert_eq!(stmt.nf0, pool5_nullifier(&sk0, &in_note0.commitment(), u64::from(idx0), &scope));
        // The refund note is a standard note owned by the payer's refund root.
        let refund = pw_terms.payer_refund_note(asset, 120, [0x09; 24]);
        assert_eq!(refund.owner_root, pw_terms.payer_refund_owner_root);
        assert!(refund.is_standard());
    }

    /// Number of satisfied rows if the banked spend key accepts the entire witness.
    #[cfg(feature = "std")]
    fn check_spend_rows(depth: usize, trace: &[u64]) -> Option<usize> {
        // Each negative case reuses the key of a successful check at this depth.
        // A malformed witness must not count as a rejected row.
        use crate::pool5_banked::{banked_rows_hold, banked_witness, BankedCircuit::Spend};
        let rows = banked_rows_hold(Spend, depth, trace);
        if rows.is_none() {
            banked_witness(Spend, depth, trace).expect("forged spend trace still fits the key");
        }
        rows
    }

    #[cfg(feature = "std")]
    #[test]
    fn banked_lean_pool5_spend_d12_rows_hold() {
        let sk0 = [0x12u8; 32];
        let sk1 = [0x21u8; 32];
        let g0 = [0x34u8; 32];
        let g1 = [0x43u8; 32];
        let own0 = pool5_owner_root(&pool5_pk_prf(&sk0), &g0);
        let own1 = pool5_owner_root(&pool5_pk_prf(&sk1), &g1);
        let asset = [0xAAu8; 32];
        let scope = pool5_scope(&[0x77; 32], &[0x88; 32], &[0x99; 32]);

        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for k in 1..=5u8 {
            tree.insert([k; 32]).unwrap();
        }
        let n0 = DrgPool5Note::standard(asset, 1_000, own0, [0x01; 24]);
        let n1 = DrgPool5Note::standard(asset, 2_500, own1, [0x02; 24]);
        let (idx0, _) = tree.insert(n0.commitment()).unwrap();
        let (idx1, root) = tree.insert(n1.commitment()).unwrap();
        let (path0, _) = tree.opening(idx0).unwrap();
        let (path1, _) = tree.opening(idx1).unwrap();

        // Case 1: 2 real inputs, 3 outputs, pub_out = 0 (hidden pub_asset = 0).
        let wit_private = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            in_notes: [
                Pool5InputWitness {
                    note: n0,
                    is_dummy: false,
                    leaf_idx: u64::from(idx0),
                    sk_spend: sk0,
                    guardian_policy_root: g0,
                    path: path0.clone(),
                },
                Pool5InputWitness {
                    note: n1,
                    is_dummy: false,
                    leaf_idx: u64::from(idx1),
                    sk_spend: sk1,
                    guardian_policy_root: g1,
                    path: path1,
                },
            ],
            out_notes: [
                DrgPool5Note::standard(asset, 2_000, own0, [0x03; 24]),
                DrgPool5Note::standard(asset, 1_490, own1, [0x04; 24]),
                DrgPool5Note::standard(asset, 10, [0x55; 32], [0x05; 24]),
            ],
            pub_out: 0,
            binding: [0xEE; 32],
        };
        let (stmt1, trace1) = wit_private.build_statement_and_trace().unwrap();
        assert_eq!(stmt1.pub_asset, [0u8; 32]);
        let rows1 = check_spend_rows(POOL5_QUAD_DEPTH, &trace1).expect("banked spend rows hold");

        // Case 2: 1 real + 1 dummy input (distinct asset, zero amount: a dummy carries no value), pub_out = 400.
        let dummy_path = alloc::vec![
            QuadStep { position: 0, siblings: [[0u8; 32]; 3] };
            POOL5_QUAD_DEPTH
        ];
        let wit_dummy_pub = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            in_notes: [
                Pool5InputWitness {
                    note: n0,
                    is_dummy: false,
                    leaf_idx: u64::from(idx0),
                    sk_spend: sk0,
                    guardian_policy_root: g0,
                    path: path0,
                },
                Pool5InputWitness {
                    note: DrgPool5Note::standard([0xFF; 32], 0, own1, [0x06; 24]),
                    is_dummy: true,
                    leaf_idx: 0,
                    sk_spend: sk1,
                    guardian_policy_root: g1,
                    path: dummy_path,
                },
            ],
            out_notes: [
                DrgPool5Note::standard(asset, 500, own0, [0x07; 24]),
                DrgPool5Note::standard(asset, 95, own0, [0x08; 24]),
                DrgPool5Note::standard(asset, 5, [0x55; 32], [0x09; 24]),
            ],
            pub_out: 400,
            binding: [0xDD; 32],
        };
        let (stmt2, trace2) = wit_dummy_pub.build_statement_and_trace().unwrap();
        assert_eq!(stmt2.pub_asset, asset);
        let rows2 = check_spend_rows(POOL5_QUAD_DEPTH, &trace2).expect("banked spend rows hold");
        assert_eq!(rows1, rows2);

        // Negative tooth: mutating `nf1 = nf0` in depth-12 trace MUST violate Lean WPRG rows!
        let mut forged_d12 = trace1.clone();
        for k in 0..4 {
            forged_d12[12 + k] = forged_d12[8 + k];
        }
        assert!(
            check_spend_rows(POOL5_QUAD_DEPTH, &forged_d12).is_none(),
            "depth-12 banked Pool5Spend rows must reject nf0 == nf1"
        );

        // Negative tooth: standard Pool5Spend MUST reject non-zero app_tag (1-Note-1-Nullifier Law)!
        let mut typed_wit = wit_dummy_pub;
        typed_wit.in_notes[0].note.app_tag = [0xAB; 32];
        assert_eq!(
            typed_wit.build_statement_and_trace(),
            Err(Pool5Error::NonStandardNoteInSpend)
        );
    }

    #[cfg(feature = "std")]
    #[test]
    fn pool5_consolidate_d2_lean_wprg_parity_and_negative_teeth() {
        let vk = dsig_solana_wire::wprg::VkView::parse(&pool5_consolidate_d2_vk().0)
            .expect("valid Lean consolidation key");
        assert!(vk.slbc.is_none());
        let wprg = &vk.wprg;
        assert_eq!(wprg.num_and_rows, 14_961);
        let first_failure = |words: &[u64]| {
            assert_eq!(words.len(), wprg.num_words);
            (0..wprg.num_and_rows).find_map(|r| {
                let [a, b, c] = wprg.eval_row(r, words);
                ((a & b) != c).then_some((r, [a, b, c]))
            })
        };

        let sk = [0x17u8; 32];
        let pk_prf = pool5_pk_prf(&sk);
        let out_guard = [0x99u8; 32];
        let out_owner = pool5_owner_root(&pk_prf, &out_guard);
        let asset_a = [0xA1u8; 32];
        let asset_b = [0xB2u8; 32];
        let scope = pool5_scope(&[0x77; 32], &[0x88; 32], &[0x99; 32]);

        let mut tree = SparsePool5Tree::new(2).unwrap();
        let amounts = [100u64, 250, 50, 700, 125];
        let mut notes = Vec::new();
        let mut guards = Vec::new();
        let mut idxs = Vec::new();
        for (i, &amt) in amounts.iter().enumerate() {
            // Distinct diversified guardian roots per input note!
            let g = [0x28u8 + i as u8; 32];
            let own = pool5_owner_root(&pk_prf, &g);
            let n = DrgPool5Note::standard(asset_a, amt, own, [0x10 + i as u8; 24]);
            let (idx, _) = tree.insert(n.commitment()).unwrap();
            notes.push(n);
            guards.push(g);
            idxs.push(idx);
        }
        let guard = guards[0];
        let owner = pool5_owner_root(&pk_prf, &guard);
        let foreign_note = DrgPool5Note::standard(asset_b, 999, owner, [0xEE; 24]);
        let (foreign_idx, root) = tree.insert(foreign_note.commitment()).unwrap();

        let inputs: [Pool5ConsolidateInput; 8] = core::array::from_fn(|i| {
            if i < notes.len() {
                let (path, _) = tree.opening(idxs[i]).unwrap();
                Pool5ConsolidateInput {
                    active: true,
                    guardian_policy_root: guards[i],
                    note: notes[i],
                    leaf_idx: u64::from(idxs[i]),
                    path,
                }
            } else {
                Pool5ConsolidateInput::dummy(2, out_owner, [0x90 + i as u8; 24])
            }
        });

        let wit = Pool5ConsolidateWitness {
            depth: 2,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset_a,
            sk_spend: sk,
            out_guardian_policy_root: out_guard,
            inputs: inputs.clone(),
            out_salt: [0xF1; 24],
            binding: [0xCC; 32],
        };
        let (stmt, out_note, trace) = synthesize_pool5_consolidate_witness(&wit).unwrap();
        assert_eq!(out_note.amount, 1_225);
        assert_eq!(out_note.asset_id, asset_a);
        assert_eq!(out_note.owner_root, out_owner);
        assert_eq!(stmt.cm_out, out_note.commitment());
        // Dummy slots 5..8 must emit all-zero nullifiers without burning any real nullifier!
        for k in 0..5 {
            assert_ne!(stmt.nfs[k], [0u8; 32]);
        }
        for k in 5..8 {
            assert_eq!(stmt.nfs[k], [0u8; 32]);
        }
        assert_eq!(first_failure(&trace), None);

        // The builder rejects a duplicate active note in slots 0 and 1.
        let mut dup_inputs = inputs.clone();
        dup_inputs[1] = dup_inputs[0].clone();
        let dup_cons_wit = Pool5ConsolidateWitness {
            inputs: dup_inputs,
            ..wit.clone()
        };
        assert_eq!(
            synthesize_pool5_consolidate_witness(&dup_cons_wit),
            Err(Pool5Error::DuplicateNullifier)
        );
        let mut dup_nf_trace = trace.clone();
        for k in 0..4 {
            dup_nf_trace[12 + k] = dup_nf_trace[8 + k];
        }
        // Changing only the public nf1 first breaks slot 1's gated equality to its
        // computed nullifier, before the pairwise distinctness rows.
        assert_eq!(first_failure(&dup_nf_trace), Some((3010, [u64::MAX, trace[8] ^ trace[12], 0])));

        // Negative tooth 0: typed note (`app_tag != [0; 32]`) rejected by 8-to-1 consolidation!
        let mut typed_inputs = inputs.clone();
        typed_inputs[0].note.app_tag = [0xCD; 32];
        let typed_cons_wit = Pool5ConsolidateWitness {
            inputs: typed_inputs,
            ..wit.clone()
        };
        assert_eq!(
            synthesize_pool5_consolidate_witness(&typed_cons_wit),
            Err(Pool5Error::NonStandardNoteInSpend)
        );
        // Also verify mutating app_tag word in an active slot directly violates Lean WPRG rows!
        let mut forged_app_trace = trace.clone();
        // Offset of slot 0 appTag: 48 pub + 8 (sk,asset) + 325 (pk sponge) + 10 (en,guard,asset,amt) = 391
        forged_app_trace[391] ^= 1;
        assert_eq!(first_failure(&forged_app_trace), Some((331, [u64::MAX, 1, 0])));

        // Negative tooth 1: cross-asset consolidation rejected!
        let mut cross_inputs = inputs.clone();
        let (foreign_path, _) = tree.opening(foreign_idx).unwrap();
        cross_inputs[5] = Pool5ConsolidateInput {
            active: true,
            guardian_policy_root: guard,
            note: foreign_note,
            leaf_idx: u64::from(foreign_idx),
            path: foreign_path,
        };
        let cross_wit = Pool5ConsolidateWitness {
            inputs: cross_inputs,
            ..wit.clone()
        };
        assert_eq!(
            synthesize_pool5_consolidate_witness(&cross_wit),
            Err(Pool5Error::AssetMismatch)
        );

        // Negative tooth 2: 64-bit overflow rejected!
        let mut ov_tree = SparsePool5Tree::new(2).unwrap();
        let n_max = DrgPool5Note::standard(asset_a, u64::MAX, owner, [0xD1; 24]);
        let n_one = DrgPool5Note::standard(asset_a, 1, owner, [0xD2; 24]);
        let (i0, _) = ov_tree.insert(n_max.commitment()).unwrap();
        let (i1, ov_root) = ov_tree.insert(n_one.commitment()).unwrap();
        let (p0, _) = ov_tree.opening(i0).unwrap();
        let (p1, _) = ov_tree.opening(i1).unwrap();
        let mut ov_inputs: [Pool5ConsolidateInput; 8] =
            core::array::from_fn(|k| Pool5ConsolidateInput::dummy(2, owner, [k as u8; 24]));
        ov_inputs[0] = Pool5ConsolidateInput {
            active: true,
            guardian_policy_root: guard,
            note: n_max,
            leaf_idx: u64::from(i0),
            path: p0,
        };
        ov_inputs[1] = Pool5ConsolidateInput {
            active: true,
            guardian_policy_root: guard,
            note: n_one,
            leaf_idx: u64::from(i1),
            path: p1,
        };
        let ov_wit = Pool5ConsolidateWitness {
            pool_root: ov_root,
            inputs: ov_inputs,
            ..wit.clone()
        };
        assert_eq!(
            synthesize_pool5_consolidate_witness(&ov_wit),
            Err(Pool5Error::Overflow)
        );

        // Negative tooth 3: mutating public cm_out in trace violates Lean WPRG rows!
        let mut bad_trace = trace;
        bad_trace[40] ^= 1;
        assert_eq!(first_failure(&bad_trace), Some((14_593, [0, 0, 1])));

        // Real Standard128 prove + self-verify roundtrip of 8-to-1 consolidation!
        let (p_stmt, p_note, proved) = prove_pool5_consolidate(
            &wit,
            dsig_solana_wire::pcs::SolanaSecurityTier::Standard128,
            &[0x5E; 32],
        )
        .unwrap();
        assert_eq!(p_stmt, stmt);
        assert_eq!(p_note, out_note);
        assert_eq!(proved.security_tier, ZK_RECEIPT_TIER_STANDARD128);

        // Negative tooth C1: Pool5Spend rejects duplicate input nullifiers (`nf0 == nf1`)!
        // Keep each diversified note with its own guardian root and Merkle opening.
        let spend_input = |i: usize| Pool5InputWitness {
            note: inputs[i].note,
            is_dummy: !inputs[i].active,
            leaf_idx: inputs[i].leaf_idx,
            sk_spend: sk,
            guardian_policy_root: inputs[i].guardian_policy_root,
            path: inputs[i].path.clone(),
        };
        let mut spend_dup = Pool5SpendWitness {
            depth: 2,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset_a,
            in_notes: [spend_input(0), spend_input(0)],
            out_notes: [
                DrgPool5Note::standard(asset_a, 200, owner, [0xE1; 24]),
                DrgPool5Note::standard(asset_a, 0, owner, [0xE2; 24]),
                DrgPool5Note::standard(asset_a, 0, owner, [0xE3; 24]),
            ],
            pub_out: 0,
            binding: [0xDD; 32],
        };
        assert_eq!(spend_dup.build_statement_and_trace(), Err(Pool5Error::DuplicateNullifier));
        // Honest distinct inputs satisfy the banked depth-2 spend rows, while mutating nf1 = nf0 in
        // the trace violates them.
        spend_dup.in_notes[1] = spend_input(1);
        spend_dup.out_notes[0].amount = 350;
        let (_, spend_trace) = spend_dup.build_statement_and_trace().unwrap();
        check_spend_rows(2, &spend_trace).expect("banked spend rows hold");
        let mut forged_spend_trace = spend_trace.clone();
        for k in 0..4 {
            forged_spend_trace[12 + k] = forged_spend_trace[8 + k];
        }
        assert!(
            check_spend_rows(2, &forged_spend_trace).is_none(),
            "banked Pool5Spend rows must reject nf0 == nf1"
        );
    }

    /// A dummy input's leaf-index word has bit 63 set (`leafIdxRow`), so a dummy input never
    /// publishes the nullifier of a live note. The d2 spend program accepts an honest trace
    /// with a real zero-value input and an honest trace with a dummy; it refuses the first trace
    /// with only that input's dummy flag raised, whose nullifier would be the live note's.
    #[cfg(feature = "std")]
    #[test]
    fn pool5_spend_d2_dummy_publishes_no_live_nullifier() {

        let sk = [0x5Au8; 32];
        let guard = [0x6Bu8; 32];
        let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let asset = [0xA5u8; 32];
        let scope = pool5_scope(&[0x17; 32], &[0x28; 32], &[0x39; 32]);
        let funded = DrgPool5Note::standard(asset, 700, owner, [0x01; 24]);
        let empty = DrgPool5Note::standard(asset, 0, owner, [0x02; 24]);
        let mut tree = SparsePool5Tree::new(2).unwrap();
        let (i0, _) = tree.insert(funded.commitment()).unwrap();
        let (i1, root) = tree.insert(empty.commitment()).unwrap();
        let (p0, _) = tree.opening(i0).unwrap();
        let (p1, _) = tree.opening(i1).unwrap();
        let input = |note: DrgPool5Note, is_dummy: bool, idx: u32, path: Vec<QuadStep>| {
            Pool5InputWitness {
                note,
                is_dummy,
                leaf_idx: u64::from(idx),
                sk_spend: sk,
                guardian_policy_root: guard,
                path,
            }
        };
        let wit = Pool5SpendWitness {
            depth: 2,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            in_notes: [input(funded, false, i0, p0.clone()), input(empty, false, i1, p1.clone())],
            out_notes: [
                DrgPool5Note::standard(asset, 700, owner, [0x03; 24]),
                DrgPool5Note::standard(asset, 0, owner, [0x04; 24]),
                DrgPool5Note::standard(asset, 0, owner, [0x05; 24]),
            ],
            pub_out: 0,
            binding: [0x0B; 32],
        };
        let (stmt, trace) = wit.build_statement_and_trace().unwrap();
        check_spend_rows(2, &trace).expect("banked spend rows hold");
        let live_nf = pool5_nullifier(&sk, &empty.commitment(), u64::from(i1), &scope);
        assert_eq!(stmt.nf1, live_nf);

        // The live zero-value note presented as a dummy: same opening, same leaf index.
        let b1 = 47 + pool5_in_stride(2);
        assert_eq!(trace[b1], 0);
        let mut as_dummy = trace.clone();
        as_dummy[b1] = u64::MAX;
        assert!(
            check_spend_rows(2, &as_dummy).is_none(),
            "a dummy input at a tree index must violate the leaf-index row"
        );

        // An honest dummy with the same note: its index word carries bit 63, and its nullifier is
        // not the live note's.
        let mut dummy_wit = wit.clone();
        dummy_wit.in_notes[1] = input(empty, true, i1, p1);
        let (dummy_stmt, dummy_trace) = dummy_wit.build_statement_and_trace().unwrap();
        check_spend_rows(2, &dummy_trace).expect("banked spend rows hold");
        assert_eq!(dummy_trace[b1 + 21], u64::from(i1) | POOL5_DUMMY_INDEX_BIT);
        assert_ne!(dummy_stmt.nf1, live_nf);

        // A dummy carries no value.
        let mut valued = dummy_wit.clone();
        valued.in_notes[1].note.amount = 1;
        assert_eq!(valued.build_statement_and_trace(), Err(Pool5Error::ConservationViolation));
    }

    #[test]
    fn pool5_state_load_enforces_vk_distinctness_invariant() {
        let params = Pool5Params {
            pool_id: [0x11; 32],
            cluster_genesis: [0x22; 32],
            verifier_program: [0x33; 32],
            spend_vk_digest: [0x44; 32],
            coreceipt_fill_vk_digest: [0x55; 32],
            payword_vk_digest: [0x66; 32],
            joinsplit_vk_digest: [0x77; 32],
            association_vk_digest: [0x88; 32],
            depth: POOL5_QUAD_DEPTH as u8,
            bump: 254,
            min_security_tier: ZK_RECEIPT_TIER_STANDARD128,
        };
        let mut raw = alloc::vec![0u8; POOL5_STATE_LEN];
        Pool5State::init(&mut raw[..], &params).expect("valid Pool5State::init");
        assert!(Pool5State::load(&raw[..]).is_some());

        // Pairwise aliasing any two VK digests in serialized state MUST be rejected by `Pool5State::load`.
        let vk_offsets = [
            pool5_off::SPEND_VK_DIGEST,
            pool5_off::CORECEIPT_FILL_VK_DIGEST,
            pool5_off::PAYWORD_VK_DIGEST,
            pool5_off::JOINSPLIT_VK_DIGEST,
            pool5_off::ASSOCIATION_VK_DIGEST,
        ];
        for i in 0..vk_offsets.len() {
            for j in (i + 1)..vk_offsets.len() {
                let mut corrupted = raw.clone();
                let src = corrupted[vk_offsets[i]..vk_offsets[i] + 32].to_vec();
                corrupted[vk_offsets[j]..vk_offsets[j] + 32].copy_from_slice(&src);
                assert!(
                    Pool5State::load(&corrupted[..]).is_none(),
                    "Pool5State::load must reject aliased VK digests ({i}, {j})"
                );
            }
        }
    }
}

#[cfg(all(test, feature = "alloc"))]
mod growing_quad_tests {
    use super::*;
    use crate::pool_spend::quad_path_root;

    #[test]
    fn quad_promotes_left_and_preserves_old_openings() {
        // Only the rightmost inserted paths are needed for this sparse prefix.
        let mut t = DynamicPool5Tree::default();
        t.0.next_leaf_index = POOL5_QUAD_START_CAP - 2;
        let (a, old) = t.insert([1;32]).unwrap();
        let snap = t.clone();
        let (b, wide) = t.insert([2;32]).unwrap();
        assert_eq!(t.depth(),20);
        assert_eq!(t.opening_at(a,b),snap.opening(a));
        assert_eq!(quad_path_root(&[1;32], &snap.opening(a).unwrap().0),old);
        let (path,root) = t.opening(a).unwrap();
        assert_eq!(root,wide);
        assert_eq!(quad_path_root(&[1;32], &path),wide);
        for (i,s) in path.iter().enumerate().skip(12) {
            assert_eq!(s.position,0);
            assert_eq!(s.siblings,[POOL5_QUAD_ZERO_HASHES[i];3]);
        }
        for idx in [1u64<<32,POOL5_QUAD_CAP-1] {
            t.0.next_leaf_index = idx;
            assert_eq!(t.insert([3;32]).unwrap().0,idx);
            assert_eq!(quad_path_root(&[3;32], &t.opening(idx).unwrap().0),t.root());
        }
        assert!(t.insert([4;32]).is_none());

        // Genuine DAG-backed uniform prefix across 4^12 preserves every earlier opening.
        let mut p = DynamicPool5Tree::from_uniform_prefix(POOL5_QUAD_START_CAP - 2, [17; 32]).unwrap();
        assert_eq!(p.depth(), POOL5_QUAD_DEPTH);
        let (p0, r0) = p.opening(0).unwrap();
        assert_eq!(p0.len(), POOL5_QUAD_DEPTH);
        assert_eq!(quad_path_root(&[17; 32], &p0), r0);
        let (i1, r1) = p.insert([19; 32]).unwrap();
        assert_eq!(i1, POOL5_QUAD_START_CAP - 2);
        assert_eq!(p.depth(), POOL5_QUAD_DEPTH);
        let (i2, r2) = p.insert([23; 32]).unwrap();
        assert_eq!(i2, POOL5_QUAD_START_CAP - 1);
        assert_eq!(p.depth(), POOL5_QUAD_MAX_DEPTH);
        // Retained pre-growth depth-12 opening matches r1; live depth-20 opening matches r2.
        let (hist_p, hist_r) = p.opening_at(i1, POOL5_QUAD_START_CAP - 1).unwrap();
        assert_eq!(hist_p.len(), POOL5_QUAD_DEPTH);
        assert_eq!(hist_r, r1);
        assert_eq!(quad_path_root(&[19; 32], &hist_p), r1);
        let (wide_p, wide_r) = p.opening(i1).unwrap();
        assert_eq!(wide_p.len(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(wide_r, r2);
        assert_eq!(quad_path_root(&[19; 32], &wide_p), r2);
        let (i3, r3) = p.insert([29; 32]).unwrap();
        assert_eq!(i3, POOL5_QUAD_START_CAP);
        let (post_p, post_r) = p.opening(i3).unwrap();
        assert_eq!(post_p.len(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(post_r, r3);
        assert_eq!(quad_path_root(&[29; 32], &post_p), r3);
    }
}
