// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Keyless `ZkSpineVault` treasury and the optimistic `SpineTip` bridge that feeds it: a spine
//! (a `dsig-sheetpan` receipt chain run by an operatorless agent) holds lamports on Solana and
//! pays its outbox out, with no private key anywhere able to move them.
//!
//! **Vault.** `[SEED_ZK_SPINE_VAULT, spine_id, agent_bushel_id_le8, agent_instance_id_le8,
//! rules_digest]` holds the spine's lamports and pins, for its whole life, the proof verifier
//! program, the digest of the outbox circuit's verifying key, the challenge window and the two
//! bond sizes ([`SpineVaultRules`]). `rules_digest` puts those rules in the address, so nobody can
//! create the vault of someone else's spine under other rules first. Anyone funds the vault with
//! a plain lamport transfer. The only way lamports leave it is a proven outbox payout.
//!
//! **Tips.** A tip extends the finalized chain by one block ([`SpineTipFields`]). An asserter
//! escrows [`SpineVaultRules::asserter_bond_lamports`] with it; after
//! [`SpineVaultRules::challenge_window_slots`] with no open challenge anyone finalizes it, the
//! bond goes back, and the block's declared `payouts_total` becomes vault liability. The tip
//! root is the hash of its fields ([`spine_tip_root`]); the program checks that when the tip is
//! posted, so a dispute is only ever about what the posted commitments open to.
//!
//! **Block layout.** A block is [`SPINE_LANES`] lanes ([`SpineLane`]), the last one
//! ([`SPINE_SEAL_LANE`]) the seal, mirroring `dsig_sheetpan::block::SEAL_LANE`. Each lane names
//! the verifying key and statements root of its object proof (both zero for a filler), the
//! nullifier it inserts into the spine's sorted-gap nullifier tree, the tree state after that
//! insertion, and the lamports it adds to the outbox. The seal names the outbox root and its
//! state is the block's `nft_root`. Two commitments cover the lanes: `lane_vk_commitment`, a
//! depth-[`SPINE_LANE_DEPTH`] binary Merkle root (one lane opens in `192 B`), and
//! `receipts_commitment`, the sequential fold of the lane leaves from the previous tip root.
//!
//! **Faults** ([`FaultKind`]). A bonded challenger names one; the asserter (or anyone) answers in
//! one transaction before the deadline, or the tip is slashed and cancelled:
//! 1. [`FaultKind::ReceiptHeaderFold`]: the 64 lanes, staged in a `DRGSCN01` evidence account,
//!    must reproduce both commitments, satisfy the filler and seal rules, and sum to
//!    `payouts_total` ([`verify_header_fold`]).
//! 2. [`FaultKind::NullifierGapInsertion`]: one step of the nullifier chain. Lane `i`'s nullifier
//!    lies strictly inside a live gap of the tree state before it, and splitting that gap and
//!    appending the upper half yields lane `i`'s state ([`verify_nft_gap_step`]).
//! 3. [`FaultKind::ObjectLaneProof`]: the lane's object proof. The answer opens the lane and
//!    consumes a verified proof stage of the pinned verifier for exactly the lane's key and
//!    statements root (a filler lane answers with its opening alone).
//!
//! An unanswered fault pays [`SPINE_FINDER_BPS`] of the asserter's bond to the challenger and the
//! rest into the vault, so challenging one's own bad tip loses 90% of the bond. An answered
//! fault pays the challenger's bond to the asserter.
//!
//! **Nullifier tree.** A binary `keccak256` Merkle tree of depth [`SPINE_NFT_DEPTH`] over gap
//! leaves `(lo, hi)` (32-byte keys, compared big-endian) that partition `(0, 2^256 - 1)`: genesis
//! holds `(0, 2^256 - 1)` in slot `0` and empty `(0, 0)` slots after it; the state is
//! `keccak(root || next_free)`. This is the gap discipline of
//! `dsig_sheetpan::sorted_gap_nft` with Solana-native 32-byte `sol_keccak256` hashing, so one
//! insertion step is checked on-chain in about `4 * 33` hashes.
//!
//! **Outbox payouts** ([`OutboxPayoutClaim`]). The outbox is append-only across blocks, a 4-ary
//! `TurboSHAKE256` tree in the [`crate::pool_spend`] layout whose leaf for a payout is
//! `pool_note(payout_seed, 0).leaf`, where `payout_seed` hashes the vault, recipient, amount and
//! payout nonce. A payout's statement is the pool-spend statement layout: the outbox root, the
//! note's nullifier and a binding of every claim field, so the pinned outbox circuit may be the
//! Lean-emitted pool-spend circuit itself. The nullifier is determined by the payout, and by the
//! collision resistance of the note hash a proof for it opens exactly that payout's leaf.
//! `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]` marks the payout paid.

#[cfg(feature = "alloc")]
use alloc::{collections::BTreeMap, vec::Vec};

use crate::anon_pool::{keccak256_hash, zk_statements_root};
use crate::pool_spend::{pool_note, PoolNote};

// =================================================================================================
// Seeds, discriminators, opcodes, sizes
// =================================================================================================

pub const SEED_ZK_SPINE_VAULT: &[u8] = b"zk_spine_vault";
pub const SEED_SPINE_TIP: &[u8] = b"spine_tip";
pub const SEED_SPINE_CHALLENGE: &[u8] = b"spine_challenge";
pub const SEED_SPINE_PAYOUT_NF: &[u8] = b"spine_payout_nf";

pub const SPINE_VAULT_DISC: [u8; 8] = *b"DRGSPV01";
pub const SPINE_TIP_DISC: [u8; 8] = *b"DRGSPT02";
pub const SPINE_CHALLENGE_DISC: [u8; 8] = *b"DRGSPC01";
pub const SPINE_PAYOUT_DISC: [u8; 8] = *b"DRGSPN01";

/// Lanes of a block (`dsig_sheetpan::stmt::BATCH_LANES`).
pub const SPINE_LANES: usize = 64;
/// The seal lane (`dsig_sheetpan::block::SEAL_LANE`).
pub const SPINE_SEAL_LANE: usize = SPINE_LANES - 1;
/// Depth of the lane Merkle tree.
pub const SPINE_LANE_DEPTH: usize = 6;
/// Depth of the nullifier tree (`2^32` slots).
pub const SPINE_NFT_DEPTH: usize = 32;
/// Finalized outbox roots a payout may name.
pub const SPINE_OUTBOX_RING: usize = 8;
/// Share of a slashed asserter bond paid to the challenger (`10%`).
pub const SPINE_FINDER_BPS: u64 = 1_000;
/// Fewest slots a vault's challenge (and answer) window may be
/// (`crate::protocol::MIN_DISPUTE_WINDOW_SLOTS`).
pub const MIN_SPINE_WINDOW_SLOTS: u64 = crate::protocol::MIN_DISPUTE_WINDOW_SLOTS;

/// Largest key of the nullifier tree.
pub const NFT_KEY_MAX: [u8; 32] = [0xFF; 32];

/// Instruction opcodes (`80..=89`).
pub mod ix {
    pub const INIT_ZK_SPINE_VAULT: u8 = 80;
    pub const ASSERT_SPINE_TIP: u8 = 81;
    pub const CHALLENGE_SPINE_TIP: u8 = 82;
    pub const RESPOND_SPINE_HEADER_FOLD: u8 = 83;
    pub const RESPOND_SPINE_NFT_GAP: u8 = 84;
    pub const RESPOND_SPINE_OBJECT_ZK: u8 = 85;
    pub const SLASH_UNANSWERED_SPINE_TIP: u8 = 86;
    pub const FINALIZE_SPINE_TIP: u8 = 87;
    pub const CLAIM_ZK_SPINE_OUTBOX: u8 = 88;
    pub const CLOSE_SPINE_CHALLENGE: u8 = 89;
}

/// Account lists.
pub mod accounts {
    /// `INIT_ZK_SPINE_VAULT`: `[creator (signer, w), vault (w), system]`.
    pub const INIT_LEN: usize = 3;
    pub const INIT_SYSTEM: usize = 2;
    /// `ASSERT_SPINE_TIP`: `[asserter (signer, w), vault (w), tip (w), system]`.
    pub const ASSERT_LEN: usize = 4;
    pub const ASSERT_SYSTEM: usize = 3;
    /// `CHALLENGE_SPINE_TIP`: `[challenger (signer, w), vault, tip (w), challenge (w), system]`.
    pub const CHALLENGE_LEN: usize = 5;
    pub const CHALLENGE_SYSTEM: usize = 4;
    /// `RESPOND_SPINE_HEADER_FOLD` / `RESPOND_SPINE_NFT_GAP`:
    /// `[responder (signer), vault, tip (w), challenge (w), asserter (w), challenger (w), evidence]`.
    pub const RESPOND_EVIDENCE_LEN: usize = 7;
    /// `RESPOND_SPINE_OBJECT_ZK`: `[responder (signer, w), vault, tip (w), challenge (w),
    /// asserter (w), challenger (w), zk_stage (w), zk_verifier]`; the responder wrote the stage.
    pub const RESPOND_OBJECT_LEN: usize = 8;
    pub const RESPONDER: usize = 0;
    pub const VAULT: usize = 1;
    pub const TIP: usize = 2;
    pub const CHALLENGE: usize = 3;
    pub const ASSERTER: usize = 4;
    pub const CHALLENGER: usize = 5;
    pub const EVIDENCE: usize = 6;
    pub const ZK_STAGE: usize = 6;
    pub const ZK_VERIFIER: usize = 7;
    /// `SLASH_UNANSWERED_SPINE_TIP` (anyone, after the deadline):
    /// `[vault (w), tip (w), challenge (w), asserter (w), challenger (w)]`.
    pub const SLASH_LEN: usize = 5;
    pub const SLASH_VAULT: usize = 0;
    pub const SLASH_TIP: usize = 1;
    pub const SLASH_CHALLENGE: usize = 2;
    pub const SLASH_ASSERTER: usize = 3;
    pub const SLASH_CHALLENGER: usize = 4;
    /// `CLOSE_SPINE_CHALLENGE` (anyone, once the tip is cancelled):
    /// `[tip (w), challenge (w), asserter (w), challenger (w)]`.
    pub const CLOSE_CHALLENGE_LEN: usize = 4;
    /// `FINALIZE_SPINE_TIP` (anyone, after the window): `[vault (w), tip (w), asserter (w)]`.
    pub const FINALIZE_LEN: usize = 3;
    /// `CLAIM_ZK_SPINE_OUTBOX`: `[fee_payer (signer, w), zk_stage (w), vault (w),
    /// payout_nf (w), recipient (w), zk_verifier, system]`; the fee payer wrote the stage.
    pub const CLAIM_LEN: usize = 7;
    pub const CLAIM_FEE_PAYER: usize = 0;
    pub const CLAIM_ZK_STAGE: usize = 1;
    pub const CLAIM_VAULT: usize = 2;
    pub const CLAIM_PAYOUT_NF: usize = 3;
    pub const CLAIM_RECIPIENT: usize = 4;
    pub const CLAIM_ZK_VERIFIER: usize = 5;
    pub const CLAIM_SYSTEM: usize = 6;
}

/// Why a spine instruction is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpineError {
    /// Rules degenerate, or a vault, tip, challenge or payout account malformed.
    InvalidAccount,
    /// A tip at the wrong height, with a tip root that is not its fields' hash, while another tip
    /// is pending, or whose payouts the vault cannot cover.
    InvalidTip,
    /// Outside the window the instruction is allowed in.
    Window,
    /// The fault is out of range or of another kind than the answer.
    InvalidFault,
    /// The answer does not prove the fault absent.
    InvalidResponse,
    /// The payout carries no verified receipt for its statement.
    UnprovenPayout,
    /// The payout exceeds the vault's finalized liability or its spendable lamports.
    LiabilityExceeded,
    Overflow,
}

// =================================================================================================
// Hashing
// =================================================================================================

const RULES_DOMAIN: &[u8] = b"DRGSPV01/RULES/v1";
const TIP_DOMAIN: &[u8] = b"DRGSPT01/TIP/v1";
const FOLD_DOMAIN: &[u8] = b"DRGSPT01/FOLD/v1";
const LANE_DOMAIN: &[u8] = b"DRGSPT01/LANE/v1";
const LANE_NODE_DOMAIN: &[u8] = b"DRGSPT01/NODE/v1";
const NFT_LEAF_DOMAIN: &[u8] = b"DRGSPNFT/LEAF/v1";
const NFT_NODE_DOMAIN: &[u8] = b"DRGSPNFT/NODE/v1";
const NFT_STATE_DOMAIN: &[u8] = b"DRGSPNFT/STATE/v1";
const PAYOUT_SEED_DOMAIN: &[u8] = b"DRGSPV01/PAYOUT/v1";
const PAYOUT_BINDING_DOMAIN: &[u8] = b"DRGSPV01/PAYBIND/v1";

/// `keccak256(parts[0] || parts[1] || ...)` over at most `256` bytes, `sol_keccak256` on-chain.
fn keccak_cat(parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = [0u8; 256];
    let mut at = 0usize;
    for p in parts {
        buf[at..at + p.len()].copy_from_slice(p);
        at += p.len();
    }
    keccak256_hash(&buf[..at])
}

#[inline]
fn ct_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut d = 0u8;
    for i in 0..32 {
        d |= a[i] ^ b[i];
    }
    d == 0
}

#[inline]
fn is_zero(a: &[u8; 32]) -> bool {
    ct_eq(a, &[0u8; 32])
}

fn rd32(b: &[u8], at: usize) -> [u8; 32] {
    b[at..at + 32].try_into().expect("32")
}

fn rd64(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8"))
}

fn rd32u(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4"))
}

// =================================================================================================
// Rules and vault
// =================================================================================================

/// Everything a vault pins at creation, immutable afterwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineVaultRules {
    pub spine_id: [u8; 32],
    pub agent_bushel_id: u64,
    pub agent_instance_id: u64,
    /// The proof verifier program (`dsig-solana-sbf`) whose receipts the vault accepts.
    pub verifier_program: [u8; 32],
    /// The verifier's digest of the outbox circuit's verifying key.
    pub outbox_vk_digest: [u8; 32],
    /// Slots a tip stays open to challenge, and slots an asserter has to answer one.
    pub challenge_window_slots: u64,
    pub asserter_bond_lamports: u64,
    pub challenger_bond_lamports: u64,
    /// The tip root of height `0`.
    pub genesis_tip_root: [u8; 32],
}

impl SpineVaultRules {
    pub const LEN: usize = 32 + 8 + 8 + 32 + 32 + 8 + 8 + 8 + 32;

    pub fn validate(&self) -> Result<(), SpineError> {
        if is_zero(&self.spine_id)
            || is_zero(&self.verifier_program)
            || is_zero(&self.outbox_vk_digest)
            || is_zero(&self.genesis_tip_root)
            || self.challenge_window_slots < MIN_SPINE_WINDOW_SLOTS
            || self.asserter_bond_lamports < crate::protocol::BPS_DENOM / SPINE_FINDER_BPS
            || self.challenger_bond_lamports == 0
        {
            return Err(SpineError::InvalidAccount);
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.spine_id);
        o[32..40].copy_from_slice(&self.agent_bushel_id.to_le_bytes());
        o[40..48].copy_from_slice(&self.agent_instance_id.to_le_bytes());
        o[48..80].copy_from_slice(&self.verifier_program);
        o[80..112].copy_from_slice(&self.outbox_vk_digest);
        o[112..120].copy_from_slice(&self.challenge_window_slots.to_le_bytes());
        o[120..128].copy_from_slice(&self.asserter_bond_lamports.to_le_bytes());
        o[128..136].copy_from_slice(&self.challenger_bond_lamports.to_le_bytes());
        o[136..168].copy_from_slice(&self.genesis_tip_root);
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            spine_id: rd32(b, 0),
            agent_bushel_id: rd64(b, 32),
            agent_instance_id: rd64(b, 40),
            verifier_program: rd32(b, 48),
            outbox_vk_digest: rd32(b, 80),
            challenge_window_slots: rd64(b, 112),
            asserter_bond_lamports: rd64(b, 120),
            challenger_bond_lamports: rd64(b, 128),
            genesis_tip_root: rd32(b, 136),
        })
    }

    /// The vault address's last seed: `keccak(RULES_DOMAIN || rules)`.
    pub fn digest(&self) -> [u8; 32] {
        keccak_cat(&[RULES_DOMAIN, &self.to_bytes()])
    }
}

/// `INIT_ZK_SPINE_VAULT` body: the rules, then lamports the creator deposits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitSpineVaultArgs {
    pub rules: SpineVaultRules,
    pub initial_deposit: u64,
}

impl InitSpineVaultArgs {
    pub const BODY_LEN: usize = SpineVaultRules::LEN + 8;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::INIT_ZK_SPINE_VAULT;
        o[1..1 + SpineVaultRules::LEN].copy_from_slice(&self.rules.to_bytes());
        o[1 + SpineVaultRules::LEN..].copy_from_slice(&self.initial_deposit.to_le_bytes());
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            rules: SpineVaultRules::from_bytes(&body[..SpineVaultRules::LEN])?,
            initial_deposit: rd64(body, SpineVaultRules::LEN),
        })
    }
}

/// The `DRGSPV01` vault account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkSpineVault {
    pub rules: SpineVaultRules,
    pub finalized_height: u64,
    pub finalized_tip_root: [u8; 32],
    pub finalized_outbox_root: [u8; 32],
    /// The nullifier-tree state ([`nft_state_digest`]) after the finalized block.
    pub finalized_nft_root: [u8; 32],
    /// The last [`SPINE_OUTBOX_RING`] finalized outbox roots, newest at
    /// `finalized_height % SPINE_OUTBOX_RING`.
    pub outbox_ring: [[u8; 32]; SPINE_OUTBOX_RING],
    /// Sequence number of the next tip; tips are numbered from `1`.
    pub next_tip_seq: u64,
    /// Sequence number of the pending tip, `0` if none.
    pub pending_tip_seq: u64,
    /// Finalized payouts not yet paid.
    pub outbox_liability: u64,
    pub total_paid_out: u64,
    pub total_slashed_in: u64,
    pub bump: u8,
}

impl ZkSpineVault {
    pub const LEN: usize =
        8 + SpineVaultRules::LEN + 8 + 32 * 3 + 32 * SPINE_OUTBOX_RING + 8 * 5 + 1;

    /// A fresh vault at height `0`.
    pub fn genesis(rules: SpineVaultRules, bump: u8) -> Self {
        Self {
            rules,
            finalized_height: 0,
            finalized_tip_root: rules.genesis_tip_root,
            finalized_outbox_root: [0u8; 32],
            finalized_nft_root: nft_genesis_state(),
            outbox_ring: [[0u8; 32]; SPINE_OUTBOX_RING],
            next_tip_seq: 1,
            pending_tip_seq: 0,
            outbox_liability: 0,
            total_paid_out: 0,
            total_slashed_in: 0,
            bump,
        }
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_VAULT_DISC);
        let mut at = 8;
        d[at..at + SpineVaultRules::LEN].copy_from_slice(&self.rules.to_bytes());
        at += SpineVaultRules::LEN;
        d[at..at + 8].copy_from_slice(&self.finalized_height.to_le_bytes());
        at += 8;
        for r in [&self.finalized_tip_root, &self.finalized_outbox_root, &self.finalized_nft_root] {
            d[at..at + 32].copy_from_slice(r);
            at += 32;
        }
        for r in &self.outbox_ring {
            d[at..at + 32].copy_from_slice(r);
            at += 32;
        }
        for v in [
            self.next_tip_seq,
            self.pending_tip_seq,
            self.outbox_liability,
            self.total_paid_out,
            self.total_slashed_in,
        ] {
            d[at..at + 8].copy_from_slice(&v.to_le_bytes());
            at += 8;
        }
        d[at] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_VAULT_DISC {
            return None;
        }
        let rules = SpineVaultRules::from_bytes(&src[8..8 + SpineVaultRules::LEN])?;
        let mut at = 8 + SpineVaultRules::LEN;
        let finalized_height = rd64(src, at);
        at += 8;
        let finalized_tip_root = rd32(src, at);
        let finalized_outbox_root = rd32(src, at + 32);
        let finalized_nft_root = rd32(src, at + 64);
        at += 96;
        let mut outbox_ring = [[0u8; 32]; SPINE_OUTBOX_RING];
        for r in outbox_ring.iter_mut() {
            *r = rd32(src, at);
            at += 32;
        }
        let v = |k: usize| rd64(src, at + 8 * k);
        Some(Self {
            rules,
            finalized_height,
            finalized_tip_root,
            finalized_outbox_root,
            finalized_nft_root,
            outbox_ring,
            next_tip_seq: v(0),
            pending_tip_seq: v(1),
            outbox_liability: v(2),
            total_paid_out: v(3),
            total_slashed_in: v(4),
            bump: src[at + 40],
        })
    }

    /// Whether `root` is one of the finalized outbox roots a payout may name.
    pub fn knows_outbox_root(&self, root: &[u8; 32]) -> bool {
        !is_zero(root) && self.outbox_ring.iter().any(|r| ct_eq(r, root))
    }

    /// Admit a tip at the next height: no tip is pending, and the vault's spendable lamports
    /// cover its payouts on top of the liability already finalized.
    pub fn admit_tip(&self, fields: &SpineTipFields, spendable: u64) -> Result<(), SpineError> {
        let next = self.finalized_height.checked_add(1).ok_or(SpineError::Overflow)?;
        if self.pending_tip_seq != 0
            || fields.height != next
            || !ct_eq(&fields.prev_tip_root, &self.finalized_tip_root)
            || is_zero(&fields.outbox_root)
        {
            return Err(SpineError::InvalidTip);
        }
        let owed = self
            .outbox_liability
            .checked_add(fields.payouts_total)
            .ok_or(SpineError::Overflow)?;
        if owed > spendable {
            return Err(SpineError::InvalidTip);
        }
        Ok(())
    }

    /// Promote the pending tip `tip`.
    pub fn finalize(&mut self, tip: &SpineTipAssertion) -> Result<(), SpineError> {
        if self.pending_tip_seq != tip.seq || tip.height != self.finalized_height + 1 {
            return Err(SpineError::InvalidTip);
        }
        self.finalized_height = tip.height;
        self.finalized_tip_root = tip.fields.tip_root;
        self.finalized_outbox_root = tip.fields.outbox_root;
        self.finalized_nft_root = tip.fields.nft_root;
        self.outbox_ring[(tip.height % SPINE_OUTBOX_RING as u64) as usize] = tip.fields.outbox_root;
        self.outbox_liability = self
            .outbox_liability
            .checked_add(tip.fields.payouts_total)
            .ok_or(SpineError::Overflow)?;
        self.pending_tip_seq = 0;
        Ok(())
    }

    /// Book a payout of `amount` against the finalized liability.
    pub fn book_payout(&mut self, amount: u64) -> Result<(), SpineError> {
        self.outbox_liability =
            self.outbox_liability.checked_sub(amount).ok_or(SpineError::LiabilityExceeded)?;
        self.total_paid_out = self.total_paid_out.checked_add(amount).ok_or(SpineError::Overflow)?;
        Ok(())
    }
}

// =================================================================================================
// Tips
// =================================================================================================

/// What an asserter posts. `prev_tip_root` is the vault's finalized tip root and `height` the
/// next height; `tip_root` must be [`spine_tip_root`] of the rest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineTipFields {
    pub height: u64,
    pub prev_tip_root: [u8; 32],
    pub tip_root: [u8; 32],
    pub outbox_root: [u8; 32],
    pub nft_root: [u8; 32],
    pub receipts_commitment: [u8; 32],
    pub lane_vk_commitment: [u8; 32],
    pub payouts_total: u64,
}

impl SpineTipFields {
    pub const LEN: usize = 8 + 32 * 6 + 8;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..8].copy_from_slice(&self.height.to_le_bytes());
        for (k, r) in [
            &self.prev_tip_root,
            &self.tip_root,
            &self.outbox_root,
            &self.nft_root,
            &self.receipts_commitment,
            &self.lane_vk_commitment,
        ]
        .into_iter()
        .enumerate()
        {
            o[8 + 32 * k..40 + 32 * k].copy_from_slice(r);
        }
        o[200..208].copy_from_slice(&self.payouts_total.to_le_bytes());
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            height: rd64(b, 0),
            prev_tip_root: rd32(b, 8),
            tip_root: rd32(b, 40),
            outbox_root: rd32(b, 72),
            nft_root: rd32(b, 104),
            receipts_commitment: rd32(b, 136),
            lane_vk_commitment: rd32(b, 168),
            payouts_total: rd64(b, 200),
        })
    }

    /// Whether `tip_root` is the hash of the other fields.
    pub fn root_matches(&self) -> bool {
        ct_eq(
            &self.tip_root,
            &spine_tip_root(
                &self.prev_tip_root,
                self.height,
                &self.receipts_commitment,
                &self.lane_vk_commitment,
                &self.outbox_root,
                &self.nft_root,
                self.payouts_total,
            ),
        )
    }
}

/// `keccak(TIP_DOMAIN || prev_tip_root || height || receipts_commitment || lane_vk_commitment ||
/// outbox_root || nft_root || payouts_total)`.
pub fn spine_tip_root(
    prev_tip_root: &[u8; 32],
    height: u64,
    receipts_commitment: &[u8; 32],
    lane_vk_commitment: &[u8; 32],
    outbox_root: &[u8; 32],
    nft_root: &[u8; 32],
    payouts_total: u64,
) -> [u8; 32] {
    keccak_cat(&[
        TIP_DOMAIN,
        prev_tip_root,
        &height.to_le_bytes(),
        receipts_commitment,
        lane_vk_commitment,
        outbox_root,
        nft_root,
        &payouts_total.to_le_bytes(),
    ])
}

/// `ASSERT_SPINE_TIP` body: the tip's fields (`prev_tip_root` is taken from the vault and the
/// encoded one must equal it).
pub fn encode_assert_tip(fields: &SpineTipFields) -> [u8; 1 + SpineTipFields::LEN] {
    let mut o = [0u8; 1 + SpineTipFields::LEN];
    o[0] = ix::ASSERT_SPINE_TIP;
    o[1..].copy_from_slice(&fields.to_bytes());
    o
}

/// Tip lifecycle.
pub mod tip_status {
    pub const PENDING: u8 = 0;
    /// Slashed: never finalizes; remaining challenges close with a refund.
    pub const CANCELLED: u8 = 1;
}

/// The `DRGSPT02` pending tip `[SEED_SPINE_TIP, vault, seq_le8]`.
///
/// Challenges of distinct faults are distinct accounts and each is counted in `open_challenges`;
/// answering, slashing or closing one settles that one alone, and the tip finalizes only once
/// none is open. Every answer moves `challenge_deadline_slot` to at least a full window after
/// the answer ([`Self::extend_after_answer`]), so what an answer reveals (a staged lane, a gap
/// witness, a consumed proof) can itself be challenged before the tip finalizes. Each extension
/// costs the challenger whose fault was answered its bond, paid to the asserter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineTipAssertion {
    pub vault: [u8; 32],
    pub seq: u64,
    pub asserter: [u8; 32],
    pub height: u64,
    pub fields: SpineTipFields,
    pub asserted_slot: u64,
    /// The last slot a challenge may be opened in: `asserted_slot + challenge_window_slots`,
    /// raised by every answer.
    pub challenge_deadline_slot: u64,
    /// Lamports of asserter bond the account holds above its rent.
    pub bond_lamports: u64,
    pub open_challenges: u32,
    pub status: u8,
    pub bump: u8,
}

impl SpineTipAssertion {
    pub const LEN: usize = 8 + 32 + 8 + 32 + 8 + SpineTipFields::LEN + 8 + 8 + 8 + 4 + 1 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_TIP_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..48].copy_from_slice(&self.seq.to_le_bytes());
        d[48..80].copy_from_slice(&self.asserter);
        d[80..88].copy_from_slice(&self.height.to_le_bytes());
        let f = 88 + SpineTipFields::LEN;
        d[88..f].copy_from_slice(&self.fields.to_bytes());
        d[f..f + 8].copy_from_slice(&self.asserted_slot.to_le_bytes());
        d[f + 8..f + 16].copy_from_slice(&self.challenge_deadline_slot.to_le_bytes());
        d[f + 16..f + 24].copy_from_slice(&self.bond_lamports.to_le_bytes());
        d[f + 24..f + 28].copy_from_slice(&self.open_challenges.to_le_bytes());
        d[f + 28] = self.status;
        d[f + 29] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_TIP_DISC {
            return None;
        }
        let f = 88 + SpineTipFields::LEN;
        let t = Self {
            vault: rd32(src, 8),
            seq: rd64(src, 40),
            asserter: rd32(src, 48),
            height: rd64(src, 80),
            fields: SpineTipFields::from_bytes(&src[88..f])?,
            asserted_slot: rd64(src, f),
            challenge_deadline_slot: rd64(src, f + 8),
            bond_lamports: rd64(src, f + 16),
            open_challenges: rd32u(src, f + 24),
            status: src[f + 28],
            bump: src[f + 29],
        };
        (t.status <= tip_status::CANCELLED && t.fields.height == t.height).then_some(t)
    }

    /// The `challenge_deadline_slot` of a tip asserted at `asserted_slot`.
    pub fn first_deadline(rules: &SpineVaultRules, asserted_slot: u64) -> Option<u64> {
        asserted_slot.checked_add(rules.challenge_window_slots)
    }

    /// An answer landed at `now`: a challenge may be opened for a full window after it.
    pub fn extend_after_answer(&mut self, rules: &SpineVaultRules, now: u64) -> Result<(), SpineError> {
        let reopen_until = now.checked_add(rules.challenge_window_slots).ok_or(SpineError::Overflow)?;
        self.challenge_deadline_slot = self.challenge_deadline_slot.max(reopen_until);
        Ok(())
    }

    /// Whether the tip may be finalized at `now`: pending, no challenge open, and its challenge
    /// deadline passed.
    pub fn finalizable(&self, now: u64) -> Result<(), SpineError> {
        if self.status != tip_status::PENDING {
            return Err(SpineError::InvalidTip);
        }
        if self.open_challenges != 0 || now <= self.challenge_deadline_slot {
            return Err(SpineError::Window);
        }
        Ok(())
    }
}

/// The finder and vault shares of a slashed bond: `10%` and the rest.
pub fn spine_slash_split(bond: u64) -> (u64, u64) {
    let finder = ((bond as u128 * SPINE_FINDER_BPS as u128) / crate::protocol::BPS_DENOM as u128) as u64;
    (finder, bond - finder)
}

// =================================================================================================
// Faults and challenges
// =================================================================================================

/// The fault a challenge names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultKind {
    /// The lanes do not reproduce `receipts_commitment`, `lane_vk_commitment` and
    /// `payouts_total`, or break the filler or seal rules.
    ReceiptHeaderFold,
    /// Step `step_idx` (`0..64`) of the nullifier chain is not a sorted-gap insertion.
    NullifierGapInsertion { step_idx: u8 },
    /// Lane `lane_idx` (`0..63`) has no verified object proof.
    ObjectLaneProof { lane_idx: u8 },
}

impl FaultKind {
    pub const HEADER_FOLD: u8 = 1;
    pub const NFT_GAP: u8 = 2;
    pub const OBJECT_LANE: u8 = 3;

    /// `(kind, index)`, the challenge account's last seed.
    pub fn code(&self) -> [u8; 2] {
        match *self {
            Self::ReceiptHeaderFold => [Self::HEADER_FOLD, 0],
            Self::NullifierGapInsertion { step_idx } => [Self::NFT_GAP, step_idx],
            Self::ObjectLaneProof { lane_idx } => [Self::OBJECT_LANE, lane_idx],
        }
    }

    pub fn from_code(code: [u8; 2]) -> Option<Self> {
        match code {
            [Self::HEADER_FOLD, 0] => Some(Self::ReceiptHeaderFold),
            [Self::NFT_GAP, i] if (i as usize) < SPINE_LANES => {
                Some(Self::NullifierGapInsertion { step_idx: i })
            }
            [Self::OBJECT_LANE, i] if (i as usize) < SPINE_SEAL_LANE => {
                Some(Self::ObjectLaneProof { lane_idx: i })
            }
            _ => None,
        }
    }
}

/// The `DRGSPC01` challenge `[SEED_SPINE_CHALLENGE, tip, fault.code()]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineChallenge {
    pub tip: [u8; 32],
    pub challenger: [u8; 32],
    pub fault: FaultKind,
    pub opened_slot: u64,
    pub respond_deadline_slot: u64,
    /// Lamports of challenger bond the account holds above its rent.
    pub bond_lamports: u64,
    pub bump: u8,
}

impl SpineChallenge {
    pub const LEN: usize = 8 + 32 + 32 + 2 + 8 + 8 + 8 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_CHALLENGE_DISC);
        d[8..40].copy_from_slice(&self.tip);
        d[40..72].copy_from_slice(&self.challenger);
        d[72..74].copy_from_slice(&self.fault.code());
        d[74..82].copy_from_slice(&self.opened_slot.to_le_bytes());
        d[82..90].copy_from_slice(&self.respond_deadline_slot.to_le_bytes());
        d[90..98].copy_from_slice(&self.bond_lamports.to_le_bytes());
        d[98] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_CHALLENGE_DISC {
            return None;
        }
        Some(Self {
            tip: rd32(src, 8),
            challenger: rd32(src, 40),
            fault: FaultKind::from_code([src[72], src[73]])?,
            opened_slot: rd64(src, 74),
            respond_deadline_slot: rd64(src, 82),
            bond_lamports: rd64(src, 90),
            bump: src[98],
        })
    }
}

/// `CHALLENGE_SPINE_TIP` body: `fault.code()`.
pub fn encode_challenge(fault: FaultKind) -> [u8; 3] {
    let c = fault.code();
    [ix::CHALLENGE_SPINE_TIP, c[0], c[1]]
}

// =================================================================================================
// Lanes
// =================================================================================================

/// One lane of a block.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpineLane {
    /// Verifying-key digest of the lane's object proof; zero for a filler and for the seal.
    pub vk_digest: [u8; 32],
    /// Statements root of the object proof; zero for a filler, the outbox root for the seal.
    pub statements_root: [u8; 32],
    /// Nullifier the lane inserts, zero for none.
    pub nullifier: [u8; 32],
    /// Nullifier-tree state after this lane; the seal's is the block's `nft_root`.
    pub post_nft_state: [u8; 32],
    /// Lamports the lane adds to the outbox; zero for a filler and for the seal.
    pub payout_lamports: u64,
}

impl SpineLane {
    pub const LEN: usize = 32 * 4 + 8;
    /// A lane and its Merkle path.
    pub const OPENING_LEN: usize = Self::LEN + 32 * SPINE_LANE_DEPTH;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.vk_digest);
        o[32..64].copy_from_slice(&self.statements_root);
        o[64..96].copy_from_slice(&self.nullifier);
        o[96..128].copy_from_slice(&self.post_nft_state);
        o[128..136].copy_from_slice(&self.payout_lamports.to_le_bytes());
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        Some(Self {
            vk_digest: rd32(b, 0),
            statements_root: rd32(b, 32),
            nullifier: rd32(b, 64),
            post_nft_state: rd32(b, 96),
            payout_lamports: rd64(b, 128),
        })
    }

    /// `keccak(LANE_DOMAIN || lane_idx || lane)`.
    pub fn leaf(&self, lane_idx: u8) -> [u8; 32] {
        keccak_cat(&[LANE_DOMAIN, &[lane_idx], &self.to_bytes()])
    }

    /// The filler rule for an object lane: no key means no statement and no payout.
    pub fn filler_ok(&self) -> bool {
        !is_zero(&self.vk_digest) || (is_zero(&self.statements_root) && self.payout_lamports == 0)
    }

    /// The seal rule: no key, no payout, it names the outbox and carries the block's tree state.
    pub fn seal_ok(&self, outbox_root: &[u8; 32], nft_root: &[u8; 32]) -> bool {
        is_zero(&self.vk_digest)
            && self.payout_lamports == 0
            && ct_eq(&self.statements_root, outbox_root)
            && ct_eq(&self.post_nft_state, nft_root)
    }
}

fn lane_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[LANE_NODE_DOMAIN, l, r])
}

/// The lane Merkle root a leaf at `lane_idx` reaches along `path` (leaf to root).
pub fn lane_root_from_path(leaf: &[u8; 32], lane_idx: u8, path: &[[u8; 32]; SPINE_LANE_DEPTH]) -> [u8; 32] {
    let mut cur = *leaf;
    let mut idx = lane_idx as usize;
    for sib in path {
        cur = if idx & 1 == 0 { lane_node(&cur, sib) } else { lane_node(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// A lane with its Merkle path under `lane_vk_commitment`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneOpening {
    pub lane: SpineLane,
    pub path: [[u8; 32]; SPINE_LANE_DEPTH],
}

impl LaneOpening {
    pub fn to_bytes(&self) -> [u8; SpineLane::OPENING_LEN] {
        let mut o = [0u8; SpineLane::OPENING_LEN];
        o[..SpineLane::LEN].copy_from_slice(&self.lane.to_bytes());
        for (k, s) in self.path.iter().enumerate() {
            o[SpineLane::LEN + 32 * k..SpineLane::LEN + 32 * (k + 1)].copy_from_slice(s);
        }
        o
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != SpineLane::OPENING_LEN {
            return None;
        }
        let mut path = [[0u8; 32]; SPINE_LANE_DEPTH];
        for (k, s) in path.iter_mut().enumerate() {
            *s = rd32(b, SpineLane::LEN + 32 * k);
        }
        Some(Self { lane: SpineLane::from_bytes(&b[..SpineLane::LEN])?, path })
    }

    /// Whether this opens lane `lane_idx` under `commitment`.
    pub fn opens(&self, lane_idx: u8, commitment: &[u8; 32]) -> bool {
        ct_eq(&lane_root_from_path(&self.lane.leaf(lane_idx), lane_idx, &self.path), commitment)
    }
}

/// `RESPOND_SPINE_OBJECT_ZK` body: the lane's opening.
pub fn encode_respond_object(opening: &LaneOpening) -> [u8; 1 + SpineLane::OPENING_LEN] {
    let mut o = [0u8; 1 + SpineLane::OPENING_LEN];
    o[0] = ix::RESPOND_SPINE_OBJECT_ZK;
    o[1..].copy_from_slice(&opening.to_bytes());
    o
}

/// Streams lane leaves into both lane commitments with `O(depth)` state: the fold of
/// `receipts_commitment` and a binary Merkle stack for `lane_vk_commitment`.
#[derive(Clone, Copy, Debug)]
pub struct LaneAccumulator {
    fold: [u8; 32],
    /// `stack[l]` holds a pending left subtree of `2^l` leaves when bit `l` of `count` is set.
    stack: [[u8; 32]; SPINE_LANE_DEPTH],
    count: usize,
}

impl LaneAccumulator {
    pub fn new(prev_tip_root: &[u8; 32]) -> Self {
        Self { fold: *prev_tip_root, stack: [[0u8; 32]; SPINE_LANE_DEPTH], count: 0 }
    }

    /// Absorb the next lane's leaf; `None` past [`SPINE_LANES`].
    pub fn push(&mut self, leaf: &[u8; 32]) -> Option<()> {
        if self.count >= SPINE_LANES {
            return None;
        }
        self.fold = keccak_cat(&[FOLD_DOMAIN, &self.fold, leaf]);
        let mut cur = *leaf;
        let mut level = 0;
        while self.count >> level & 1 == 1 {
            cur = lane_node(&self.stack[level], &cur);
            level += 1;
        }
        if level < SPINE_LANE_DEPTH {
            self.stack[level] = cur;
        } else {
            self.stack[0] = cur; // the root, read by `finish`
        }
        self.count += 1;
        Some(())
    }

    /// `(receipts_commitment, lane_vk_commitment)` once all [`SPINE_LANES`] lanes are in.
    pub fn finish(&self) -> Option<([u8; 32], [u8; 32])> {
        (self.count == SPINE_LANES).then_some((self.fold, self.stack[0]))
    }
}

/// The two lane commitments of `leaves` (lane leaf hashes in lane order) after `prev_tip_root`:
/// `(receipts_commitment, lane_vk_commitment)`.
pub fn lane_commitments(
    prev_tip_root: &[u8; 32],
    leaves: &[[u8; 32]; SPINE_LANES],
) -> ([u8; 32], [u8; 32]) {
    let mut acc = LaneAccumulator::new(prev_tip_root);
    for leaf in leaves {
        acc.push(leaf).expect("64 lanes");
    }
    acc.finish().expect("64 lanes")
}

/// Fault 1 evidence: the [`SPINE_LANES`] lanes in order.
pub const HEADER_FOLD_EVIDENCE_LEN: usize = SPINE_LANES * SpineLane::LEN;

/// Fault 1: `evidence` (the lanes in order) reproduces both lane commitments of `tip`, its
/// lanes obey the filler and seal rules, and their payouts sum to `payouts_total`.
pub fn verify_header_fold(tip: &SpineTipFields, evidence: &[u8]) -> Result<(), SpineError> {
    if evidence.len() != HEADER_FOLD_EVIDENCE_LEN {
        return Err(SpineError::InvalidResponse);
    }
    let mut acc = LaneAccumulator::new(&tip.prev_tip_root);
    let mut total = 0u64;
    for i in 0..SPINE_LANES {
        let lane = SpineLane::from_bytes(&evidence[i * SpineLane::LEN..(i + 1) * SpineLane::LEN])
            .ok_or(SpineError::InvalidResponse)?;
        let ok = if i == SPINE_SEAL_LANE {
            lane.seal_ok(&tip.outbox_root, &tip.nft_root)
        } else {
            lane.filler_ok()
        };
        if !ok {
            return Err(SpineError::InvalidResponse);
        }
        total = total.checked_add(lane.payout_lamports).ok_or(SpineError::InvalidResponse)?;
        acc.push(&lane.leaf(i as u8)).ok_or(SpineError::InvalidResponse)?;
    }
    let (receipts, lanes) = acc.finish().ok_or(SpineError::InvalidResponse)?;
    if total != tip.payouts_total
        || !ct_eq(&receipts, &tip.receipts_commitment)
        || !ct_eq(&lanes, &tip.lane_vk_commitment)
    {
        return Err(SpineError::InvalidResponse);
    }
    Ok(())
}

/// Fault 3 without a proof: lane `lane_idx` opens under the tip and is a filler. A lane with a
/// key returns its `(vk_digest, statements_root)`, which a verified receipt must then match.
pub fn object_lane_obligation(
    tip: &SpineTipFields,
    lane_idx: u8,
    opening: &LaneOpening,
) -> Result<Option<([u8; 32], [u8; 32])>, SpineError> {
    if lane_idx as usize >= SPINE_SEAL_LANE
        || !opening.opens(lane_idx, &tip.lane_vk_commitment)
        || !opening.lane.filler_ok()
    {
        return Err(SpineError::InvalidResponse);
    }
    if is_zero(&opening.lane.vk_digest) {
        return Ok(None);
    }
    Ok(Some((opening.lane.vk_digest, opening.lane.statements_root)))
}

// =================================================================================================
// Nullifier tree
// =================================================================================================

/// A gap leaf `(lo, hi)`; `(0, 0)` is an empty slot.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GapLeaf {
    pub lo: [u8; 32],
    pub hi: [u8; 32],
}

impl GapLeaf {
    pub const EMPTY: Self = Self { lo: [0u8; 32], hi: [0u8; 32] };
    pub const GENESIS: Self = Self { lo: [0u8; 32], hi: NFT_KEY_MAX };

    pub fn hash(&self) -> [u8; 32] {
        keccak_cat(&[NFT_LEAF_DOMAIN, &self.lo, &self.hi])
    }
}

pub fn nft_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    keccak_cat(&[NFT_NODE_DOMAIN, l, r])
}

/// `keccak(NFT_STATE_DOMAIN || root || next_free_le8)`.
pub fn nft_state_digest(root: &[u8; 32], next_free: u64) -> [u8; 32] {
    keccak_cat(&[NFT_STATE_DOMAIN, root, &next_free.to_le_bytes()])
}

/// State of the genesis tree: [`GapLeaf::GENESIS`] in slot `0`, empty slots after it.
pub fn nft_genesis_state() -> [u8; 32] {
    let mut zero = GapLeaf::EMPTY.hash();
    let mut cur = GapLeaf::GENESIS.hash();
    for _ in 0..SPINE_NFT_DEPTH {
        cur = nft_node(&cur, &zero);
        zero = nft_node(&zero, &zero);
    }
    nft_state_digest(&cur, 1)
}

/// `a < b` as big-endian integers.
fn key_lt(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a < b
}

/// One insertion: the tree before it, the live gap the nullifier falls in and its path, and the
/// path of the first free slot in the tree after the gap is split.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NftGapWitness {
    pub pre_root: [u8; 32],
    pub pre_next_free: u64,
    pub low_slot: u64,
    pub low: GapLeaf,
    pub low_path: [[u8; 32]; SPINE_NFT_DEPTH],
    pub append_path: [[u8; 32]; SPINE_NFT_DEPTH],
}

impl NftGapWitness {
    pub const LEN: usize = 32 + 8 + 8 + 64 + 2 * 32 * SPINE_NFT_DEPTH;

    #[cfg(feature = "alloc")]
    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.pre_root);
        o[32..40].copy_from_slice(&self.pre_next_free.to_le_bytes());
        o[40..48].copy_from_slice(&self.low_slot.to_le_bytes());
        o[48..80].copy_from_slice(&self.low.lo);
        o[80..112].copy_from_slice(&self.low.hi);
        for (k, s) in self.low_path.iter().chain(self.append_path.iter()).enumerate() {
            o[112 + 32 * k..144 + 32 * k].copy_from_slice(s);
        }
        o
    }

    #[cfg(feature = "alloc")]
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        let mut low_path = [[0u8; 32]; SPINE_NFT_DEPTH];
        let mut append_path = [[0u8; 32]; SPINE_NFT_DEPTH];
        for k in 0..SPINE_NFT_DEPTH {
            low_path[k] = rd32(b, 112 + 32 * k);
            append_path[k] = rd32(b, 112 + 32 * (SPINE_NFT_DEPTH + k));
        }
        Some(Self {
            pre_root: rd32(b, 0),
            pre_next_free: rd64(b, 32),
            low_slot: rd64(b, 40),
            low: GapLeaf { lo: rd32(b, 48), hi: rd32(b, 80) },
            low_path,
            append_path,
        })
    }

    /// The tree state after inserting `nf`, if this witnesses a valid insertion from `pre_state`.
    #[cfg(feature = "alloc")]
    pub fn apply(&self, pre_state: &[u8; 32], nf: &[u8; 32]) -> Option<[u8; 32]> {
        nft_gap_apply(&self.to_bytes(), pre_state, nf)
    }
}

/// The root a leaf hash at `slot` reaches along the path packed in `path` (`32 B` siblings, leaf
/// to root).
fn nft_root_from_packed(leaf: &[u8; 32], slot: u64, path: &[u8]) -> [u8; 32] {
    let mut cur = *leaf;
    let mut idx = slot;
    for sib in path.chunks_exact(32) {
        let sib: &[u8; 32] = sib.try_into().expect("32");
        cur = if idx & 1 == 0 { nft_node(&cur, sib) } else { nft_node(sib, &cur) };
        idx >>= 1;
    }
    cur
}

/// [`NftGapWitness::apply`] over the witness's encoding, reading its paths in place.
pub fn nft_gap_apply(w: &[u8], pre_state: &[u8; 32], nf: &[u8; 32]) -> Option<[u8; 32]> {
    if w.len() != NftGapWitness::LEN {
        return None;
    }
    let (pre_root, pre_next_free, low_slot) = (rd32(w, 0), rd64(w, 32), rd64(w, 40));
    let (lo, hi) = (rd32(w, 48), rd32(w, 80));
    let low_path = &w[112..112 + 32 * SPINE_NFT_DEPTH];
    let append_path = &w[112 + 32 * SPINE_NFT_DEPTH..];
    if !ct_eq(&nft_state_digest(&pre_root, pre_next_free), pre_state)
        || low_slot >= pre_next_free
        || pre_next_free >= 1u64 << SPINE_NFT_DEPTH
        || !key_lt(&lo, nf)
        || !key_lt(nf, &hi)
        || !ct_eq(&nft_root_from_packed(&GapLeaf { lo, hi }.hash(), low_slot, low_path), &pre_root)
    {
        return None;
    }
    let split = GapLeaf { lo, hi: *nf }.hash();
    let mid_root = nft_root_from_packed(&split, low_slot, low_path);
    if !ct_eq(&nft_root_from_packed(&GapLeaf::EMPTY.hash(), pre_next_free, append_path), &mid_root) {
        return None;
    }
    let upper = GapLeaf { lo: *nf, hi }.hash();
    let post_root = nft_root_from_packed(&upper, pre_next_free, append_path);
    Some(nft_state_digest(&post_root, pre_next_free + 1))
}

/// Fault 2 evidence: lane `step_idx`'s opening, lane `step_idx - 1`'s (zeros for step `0`), and
/// for a nonzero nullifier the [`NftGapWitness`].
pub const NFT_GAP_EVIDENCE_LEN: usize = 2 * SpineLane::OPENING_LEN + NftGapWitness::LEN;
/// Fault 2 evidence for a lane that inserts nothing.
pub const NFT_GAP_EVIDENCE_NOOP_LEN: usize = 2 * SpineLane::OPENING_LEN;

/// Fault 2: step `step_idx` of `tip`'s nullifier chain is an insertion of lane `step_idx`'s
/// nullifier (or, for a zero nullifier, leaves the state unchanged), from the previous lane's
/// state (the vault's `finalized_nft_root` for step `0`); the seal's state is `nft_root`.
pub fn verify_nft_gap_step(
    tip: &SpineTipFields,
    finalized_nft_root: &[u8; 32],
    step_idx: u8,
    evidence: &[u8],
) -> Result<(), SpineError> {
    let bad = SpineError::InvalidResponse;
    if step_idx as usize >= SPINE_LANES || evidence.len() < NFT_GAP_EVIDENCE_NOOP_LEN {
        return Err(bad);
    }
    let cur = LaneOpening::from_bytes(&evidence[..SpineLane::OPENING_LEN]).ok_or(bad)?;
    if !cur.opens(step_idx, &tip.lane_vk_commitment) {
        return Err(bad);
    }
    let pre_state = if step_idx == 0 {
        *finalized_nft_root
    } else {
        let prev =
            LaneOpening::from_bytes(&evidence[SpineLane::OPENING_LEN..NFT_GAP_EVIDENCE_NOOP_LEN])
                .ok_or(bad)?;
        if !prev.opens(step_idx - 1, &tip.lane_vk_commitment) {
            return Err(bad);
        }
        prev.lane.post_nft_state
    };
    if step_idx as usize == SPINE_SEAL_LANE && !ct_eq(&cur.lane.post_nft_state, &tip.nft_root) {
        return Err(bad);
    }
    let post = if is_zero(&cur.lane.nullifier) {
        if evidence.len() != NFT_GAP_EVIDENCE_NOOP_LEN {
            return Err(bad);
        }
        pre_state
    } else {
        if evidence.len() != NFT_GAP_EVIDENCE_LEN {
            return Err(bad);
        }
        nft_gap_apply(&evidence[NFT_GAP_EVIDENCE_NOOP_LEN..], &pre_state, &cur.lane.nullifier)
            .ok_or(bad)?
    };
    if !ct_eq(&post, &cur.lane.post_nft_state) {
        return Err(bad);
    }
    Ok(())
}

// =================================================================================================
// Outbox payouts
// =================================================================================================

/// One outbox payout, as claimed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutboxPayoutClaim {
    /// The vault address.
    pub vault: [u8; 32],
    /// A finalized outbox root of the vault.
    pub outbox_root: [u8; 32],
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub payout_nonce: [u8; 32],
}

impl OutboxPayoutClaim {
    pub const LEN: usize = 32 * 4 + 8;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[0..32].copy_from_slice(&self.vault);
        o[32..64].copy_from_slice(&self.outbox_root);
        o[64..96].copy_from_slice(&self.recipient);
        o[96..104].copy_from_slice(&self.amount_lamports.to_le_bytes());
        o[104..136].copy_from_slice(&self.payout_nonce);
        o
    }

    /// `keccak(PAYOUT_SEED_DOMAIN || vault || recipient || amount || payout_nonce)`: the note seed
    /// of the payout's outbox leaf. It does not depend on the outbox root, so a payout keeps its
    /// leaf in every later root of the append-only outbox.
    pub fn payout_seed(&self) -> [u8; 32] {
        keccak_cat(&[
            PAYOUT_SEED_DOMAIN,
            &self.vault,
            &self.recipient,
            &self.amount_lamports.to_le_bytes(),
            &self.payout_nonce,
        ])
    }

    /// The payout's outbox note: `leaf` goes in the outbox, `nullifier` is public in its proof.
    pub fn note(&self) -> PoolNote {
        pool_note(&self.payout_seed(), &[0u8; 32])
    }

    /// `keccak(PAYOUT_BINDING_DOMAIN || program_id || self)`.
    pub fn binding(&self, program_id: &[u8; 32]) -> [u8; 32] {
        keccak_cat(&[PAYOUT_BINDING_DOMAIN, program_id, &self.to_bytes()])
    }

    /// The statements root a verified outbox proof for this payout carries: the pool-spend
    /// statement layout over `(outbox_root, note nullifier, binding)`.
    pub fn statements_root(&self, program_id: &[u8; 32]) -> [u8; 32] {
        zk_statements_root(&self.outbox_root, &self.note().nullifier, &self.binding(program_id))
    }
}

/// `CLAIM_ZK_SPINE_OUTBOX` body: `outbox_root || amount_le8 || payout_nonce` (vault and recipient
/// are accounts).
pub fn encode_claim_outbox(claim: &OutboxPayoutClaim) -> [u8; 1 + 72] {
    let mut o = [0u8; 73];
    o[0] = ix::CLAIM_ZK_SPINE_OUTBOX;
    o[1..33].copy_from_slice(&claim.outbox_root);
    o[33..41].copy_from_slice(&claim.amount_lamports.to_le_bytes());
    o[41..73].copy_from_slice(&claim.payout_nonce);
    o
}

/// Inverse of [`encode_claim_outbox`]'s body: `(outbox_root, amount, payout_nonce)`.
pub fn decode_claim_outbox(body: &[u8]) -> Option<([u8; 32], u64, [u8; 32])> {
    (body.len() == 72).then(|| (rd32(body, 0), rd64(body, 32), rd32(body, 40)))
}

/// The `DRGSPN01` paid-payout marker `[SEED_SPINE_PAYOUT_NF, vault, payout_nonce]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpinePayoutRecord {
    pub vault: [u8; 32],
    pub payout_nonce: [u8; 32],
    pub recipient: [u8; 32],
    pub amount_lamports: u64,
    pub paid_slot: u64,
    pub bump: u8,
}

impl SpinePayoutRecord {
    pub const LEN: usize = 8 + 32 * 3 + 8 + 8 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&SPINE_PAYOUT_DISC);
        d[8..40].copy_from_slice(&self.vault);
        d[40..72].copy_from_slice(&self.payout_nonce);
        d[72..104].copy_from_slice(&self.recipient);
        d[104..112].copy_from_slice(&self.amount_lamports.to_le_bytes());
        d[112..120].copy_from_slice(&self.paid_slot.to_le_bytes());
        d[120] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != SPINE_PAYOUT_DISC {
            return None;
        }
        Some(Self {
            vault: rd32(src, 8),
            payout_nonce: rd32(src, 40),
            recipient: rd32(src, 72),
            amount_lamports: rd64(src, 104),
            paid_slot: rd64(src, 112),
            bump: src[120],
        })
    }
}

// =================================================================================================
// Host: building blocks, nullifier trees and fault evidence
// =================================================================================================

/// Sparse mirror of the spine's nullifier tree.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SpineNftTree {
    /// Live leaves by slot.
    leaves: Vec<GapLeaf>,
    /// Nonempty nodes by `(level, index)`; level `0` holds leaf hashes.
    nodes: BTreeMap<(usize, u64), [u8; 32]>,
    zeros: [[u8; 32]; SPINE_NFT_DEPTH + 1],
}

#[cfg(feature = "alloc")]
impl Default for SpineNftTree {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "alloc")]
impl SpineNftTree {
    /// The genesis tree.
    pub fn new() -> Self {
        let mut zeros = [[0u8; 32]; SPINE_NFT_DEPTH + 1];
        zeros[0] = GapLeaf::EMPTY.hash();
        for l in 0..SPINE_NFT_DEPTH {
            zeros[l + 1] = nft_node(&zeros[l], &zeros[l]);
        }
        let mut t = Self { leaves: Vec::new(), nodes: BTreeMap::new(), zeros };
        t.leaves.push(GapLeaf::GENESIS);
        t.set(0, GapLeaf::GENESIS);
        t
    }

    fn node(&self, level: usize, idx: u64) -> [u8; 32] {
        self.nodes.get(&(level, idx)).copied().unwrap_or(self.zeros[level])
    }

    fn set(&mut self, slot: u64, leaf: GapLeaf) {
        let mut cur = leaf.hash();
        let mut idx = slot;
        self.nodes.insert((0, idx), cur);
        for level in 0..SPINE_NFT_DEPTH {
            let sib = self.node(level, idx ^ 1);
            cur = if idx & 1 == 0 { nft_node(&cur, &sib) } else { nft_node(&sib, &cur) };
            idx >>= 1;
            self.nodes.insert((level + 1, idx), cur);
        }
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(SPINE_NFT_DEPTH, 0)
    }

    pub fn next_free(&self) -> u64 {
        self.leaves.len() as u64
    }

    pub fn state(&self) -> [u8; 32] {
        nft_state_digest(&self.root(), self.next_free())
    }

    pub fn path(&self, slot: u64) -> [[u8; 32]; SPINE_NFT_DEPTH] {
        core::array::from_fn(|level| self.node(level, (slot >> level) ^ 1))
    }

    pub fn contains(&self, nf: &[u8; 32]) -> bool {
        self.leaves.iter().skip(1).any(|l| l.lo == *nf)
    }

    /// Insert `nf`, returning the witness of the step; `None` if it is zero, the maximum key, or
    /// already present.
    pub fn insert(&mut self, nf: &[u8; 32]) -> Option<NftGapWitness> {
        let (slot, low) = self
            .leaves
            .iter()
            .enumerate()
            .find(|(_, l)| key_lt(&l.lo, nf) && key_lt(nf, &l.hi))
            .map(|(s, l)| (s as u64, *l))?;
        let pre_root = self.root();
        let pre_next_free = self.next_free();
        let low_path = self.path(slot);
        self.leaves[slot as usize] = GapLeaf { lo: low.lo, hi: *nf };
        self.set(slot, GapLeaf { lo: low.lo, hi: *nf });
        let append_path = self.path(pre_next_free);
        self.leaves.push(GapLeaf { lo: *nf, hi: low.hi });
        self.set(pre_next_free, GapLeaf { lo: *nf, hi: low.hi });
        Some(NftGapWitness { pre_root, pre_next_free, low_slot: slot, low, low_path, append_path })
    }
}

/// An object lane as the spine produced it.
#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpineObject {
    pub vk_digest: [u8; 32],
    pub statements_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub payout_lamports: u64,
}

/// A whole block, built against the finalized tip and nullifier tree, with everything a
/// defender needs to answer any fault.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SpineBlock {
    pub fields: SpineTipFields,
    pub lanes: [SpineLane; SPINE_LANES],
    /// The gap witness of every lane that inserts a nullifier.
    pub gap_witnesses: [Option<NftGapWitness>; SPINE_LANES],
    leaves: [[u8; 32]; SPINE_LANES],
}

#[cfg(feature = "alloc")]
impl SpineBlock {
    /// Build height `height` after `prev_tip_root` from up to [`SPINE_SEAL_LANE`] object lanes
    /// (the rest are fillers) and the seal nullifier, inserting the nullifiers into `nft` (which
    /// must be the finalized tree). `None` if there are too many objects or a nullifier repeats.
    pub fn build(
        height: u64,
        prev_tip_root: &[u8; 32],
        objects: &[SpineObject],
        seal_nullifier: &[u8; 32],
        outbox_root: &[u8; 32],
        nft: &mut SpineNftTree,
    ) -> Option<Self> {
        if objects.len() > SPINE_SEAL_LANE {
            return None;
        }
        let mut lanes = [SpineLane::default(); SPINE_LANES];
        let mut gap_witnesses = [None; SPINE_LANES];
        let mut payouts_total = 0u64;
        for i in 0..SPINE_LANES {
            let (mut lane, nf) = if i == SPINE_SEAL_LANE {
                let lane = SpineLane { statements_root: *outbox_root, ..SpineLane::default() };
                (lane, *seal_nullifier)
            } else if let Some(o) = objects.get(i) {
                let lane = SpineLane {
                    vk_digest: o.vk_digest,
                    statements_root: o.statements_root,
                    payout_lamports: o.payout_lamports,
                    ..SpineLane::default()
                };
                (lane, o.nullifier)
            } else {
                (SpineLane::default(), [0u8; 32])
            };
            if i != SPINE_SEAL_LANE && !lane.filler_ok() {
                return None;
            }
            if !is_zero(&nf) {
                gap_witnesses[i] = Some(nft.insert(&nf)?);
            }
            lane.nullifier = nf;
            lane.post_nft_state = nft.state();
            payouts_total = payouts_total.checked_add(lane.payout_lamports)?;
            lanes[i] = lane;
        }
        let leaves: [[u8; 32]; SPINE_LANES] = core::array::from_fn(|i| lanes[i].leaf(i as u8));
        let (receipts_commitment, lane_vk_commitment) = lane_commitments(prev_tip_root, &leaves);
        let nft_root = lanes[SPINE_SEAL_LANE].post_nft_state;
        let tip_root = spine_tip_root(
            prev_tip_root,
            height,
            &receipts_commitment,
            &lane_vk_commitment,
            outbox_root,
            &nft_root,
            payouts_total,
        );
        let fields = SpineTipFields {
            height,
            prev_tip_root: *prev_tip_root,
            tip_root,
            outbox_root: *outbox_root,
            nft_root,
            receipts_commitment,
            lane_vk_commitment,
            payouts_total,
        };
        Some(Self { fields, lanes, gap_witnesses, leaves })
    }

    /// Lane `i` with its Merkle path.
    pub fn opening(&self, i: usize) -> LaneOpening {
        let mut level = self.leaves;
        let mut n = SPINE_LANES;
        let mut idx = i;
        let mut path = [[0u8; 32]; SPINE_LANE_DEPTH];
        for p in path.iter_mut() {
            *p = level[idx ^ 1];
            for j in 0..n / 2 {
                level[j] = lane_node(&level[2 * j], &level[2 * j + 1]);
            }
            n /= 2;
            idx >>= 1;
        }
        LaneOpening { lane: self.lanes[i], path }
    }

    /// Fault 1 evidence.
    pub fn header_fold_evidence(&self) -> Vec<u8> {
        self.lanes.iter().flat_map(|l| l.to_bytes()).collect()
    }

    /// Fault 2 evidence for step `i`.
    pub fn nft_gap_evidence(&self, i: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(NFT_GAP_EVIDENCE_LEN);
        out.extend_from_slice(&self.opening(i).to_bytes());
        if i == 0 {
            out.extend_from_slice(&[0u8; SpineLane::OPENING_LEN]);
        } else {
            out.extend_from_slice(&self.opening(i - 1).to_bytes());
        }
        if let Some(w) = &self.gap_witnesses[i] {
            out.extend_from_slice(&w.to_bytes());
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rules() -> SpineVaultRules {
        SpineVaultRules {
            spine_id: [0x51; 32],
            agent_bushel_id: 7,
            agent_instance_id: 9,
            verifier_program: [0xE7; 32],
            outbox_vk_digest: [0x5C; 32],
            challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
            asserter_bond_lamports: 1_000_000_000,
            challenger_bond_lamports: 100_000_000,
            genesis_tip_root: [0x60; 32],
        }
    }

    fn objects() -> Vec<SpineObject> {
        (0..5u8)
            .map(|i| SpineObject {
                vk_digest: if i == 2 { [0; 32] } else { [0xA0 + i; 32] },
                statements_root: if i == 2 { [0; 32] } else { [0xB0 + i; 32] },
                nullifier: [0x30 + i * 7; 32],
                payout_lamports: if i == 2 { 0 } else { 1_000 * (i as u64 + 1) },
            })
            .collect()
    }

    fn block() -> (SpineBlock, [u8; 32]) {
        let mut nft = SpineNftTree::new();
        let genesis = nft.state();
        let b = SpineBlock::build(1, &[0x60; 32], &objects(), &[0x99; 32], &[0x0B; 32], &mut nft)
            .unwrap();
        (b, genesis)
    }

    #[test]
    fn codecs_round_trip_at_their_lengths() {
        let r = rules();
        assert_eq!(SpineVaultRules::from_bytes(&r.to_bytes()), Some(r));
        let args = InitSpineVaultArgs { rules: r, initial_deposit: 5 };
        assert_eq!(InitSpineVaultArgs::decode(&args.encode()[1..]), Some(args));

        let mut v = ZkSpineVault::genesis(r, 254);
        v.outbox_ring[3] = [7; 32];
        v.total_slashed_in = 11;
        let mut buf = [0u8; ZkSpineVault::LEN];
        v.pack(&mut buf).unwrap();
        assert_eq!(ZkSpineVault::unpack(&buf), Some(v));

        let (b, _) = block();
        let t = SpineTipAssertion {
            vault: [1; 32],
            seq: 3,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 77,
            challenge_deadline_slot: 99,
            bond_lamports: 1_000,
            open_challenges: 2,
            status: tip_status::PENDING,
            bump: 251,
        };
        let mut buf = [0u8; SpineTipAssertion::LEN];
        t.pack(&mut buf).unwrap();
        assert_eq!(SpineTipAssertion::unpack(&buf), Some(t));

        let c = SpineChallenge {
            tip: [3; 32],
            challenger: [4; 32],
            fault: FaultKind::NullifierGapInsertion { step_idx: 63 },
            opened_slot: 1,
            respond_deadline_slot: 2,
            bond_lamports: 3,
            bump: 4,
        };
        let mut buf = [0u8; SpineChallenge::LEN];
        c.pack(&mut buf).unwrap();
        assert_eq!(SpineChallenge::unpack(&buf), Some(c));

        let w = b.gap_witnesses[0].unwrap();
        assert_eq!(NftGapWitness::from_bytes(&w.to_bytes()), Some(w));
        assert_eq!(LaneOpening::from_bytes(&b.opening(5).to_bytes()), Some(b.opening(5)));
    }

    #[test]
    fn fault_codes_cover_exactly_the_lanes_each_fault_can_name() {
        assert_eq!(FaultKind::from_code([1, 0]), Some(FaultKind::ReceiptHeaderFold));
        assert_eq!(FaultKind::from_code([1, 1]), None);
        assert!(FaultKind::from_code([2, 63]).is_some());
        assert_eq!(FaultKind::from_code([2, 64]), None);
        assert!(FaultKind::from_code([3, 62]).is_some());
        assert_eq!(FaultKind::from_code([3, 63]), None, "the seal has no object proof");
        assert_eq!(FaultKind::from_code([0, 0]), None);
    }

    #[test]
    fn rules_refuse_degenerate_values_and_move_the_address_seed() {
        let r = rules();
        assert_eq!(r.validate(), Ok(()));
        for bad in [
            SpineVaultRules { verifier_program: [0; 32], ..r },
            SpineVaultRules { outbox_vk_digest: [0; 32], ..r },
            SpineVaultRules { genesis_tip_root: [0; 32], ..r },
            SpineVaultRules { challenge_window_slots: MIN_SPINE_WINDOW_SLOTS - 1, ..r },
            SpineVaultRules { asserter_bond_lamports: 9, ..r },
            SpineVaultRules { challenger_bond_lamports: 0, ..r },
        ] {
            assert_eq!(bad.validate(), Err(SpineError::InvalidAccount));
            assert_ne!(bad.digest(), r.digest());
        }
    }

    #[test]
    fn an_honest_block_answers_every_fault() {
        let (b, genesis) = block();
        assert!(b.fields.root_matches());
        assert_eq!(b.fields.payouts_total, 1_000 + 2_000 + 4_000 + 5_000);
        assert_eq!(verify_header_fold(&b.fields, &b.header_fold_evidence()), Ok(()));
        for i in 0..SPINE_LANES {
            assert_eq!(
                verify_nft_gap_step(&b.fields, &genesis, i as u8, &b.nft_gap_evidence(i)),
                Ok(()),
                "step {i}"
            );
        }
        for i in 0..SPINE_SEAL_LANE {
            let ob = object_lane_obligation(&b.fields, i as u8, &b.opening(i)).unwrap();
            let lane = b.lanes[i];
            assert_eq!(ob.is_some(), lane.vk_digest != [0; 32], "lane {i}");
        }
    }

    #[test]
    fn a_fraudulent_block_cannot_answer_the_fault_it_commits() {
        let (b, genesis) = block();
        // Payouts above what the lanes add up to.
        let inflated = SpineTipFields { payouts_total: b.fields.payouts_total + 1, ..b.fields };
        assert_eq!(
            verify_header_fold(&inflated, &b.header_fold_evidence()),
            Err(SpineError::InvalidResponse)
        );
        // Another outbox than the seal names.
        let other_outbox = SpineTipFields { outbox_root: [0x0C; 32], ..b.fields };
        assert!(verify_header_fold(&other_outbox, &b.header_fold_evidence()).is_err());
        // A tampered lane breaks both commitments.
        let mut ev = b.header_fold_evidence();
        ev[3 * SpineLane::LEN + 128] ^= 1;
        assert!(verify_header_fold(&b.fields, &ev).is_err());

        // Step 1 re-inserting step 0's nullifier: no live gap holds it.
        let mut nft = SpineNftTree::new();
        let dup = [SpineObject { nullifier: [0x44; 32], ..objects()[0] }; 2];
        assert!(SpineBlock::build(1, &[0x60; 32], &dup, &[0x99; 32], &[0x0B; 32], &mut nft).is_none());
        let mut t = SpineNftTree::new();
        t.insert(&[0x44; 32]).unwrap();
        assert!(t.contains(&[0x44; 32]));
        assert!(t.clone().insert(&[0x44; 32]).is_none());
        let state = t.state();
        let w = t.insert(&[0x45; 32]).unwrap();
        assert_eq!(w.low.lo, [0x44; 32]);
        assert!(w.apply(&state, &[0x45; 32]).is_some());
        assert_eq!(w.apply(&state, &[0x44; 32]), None, "a key already present lies in no gap");

        // A step whose witness starts from another state than the previous lane's.
        let mut ev = b.nft_gap_evidence(1);
        ev[SpineLane::OPENING_LEN + 96] ^= 1;
        assert!(verify_nft_gap_step(&b.fields, &genesis, 1, &ev).is_err());
        // Step 0 against a finalized state other than the one it was built on.
        assert!(verify_nft_gap_step(&b.fields, &[0x77; 32], 0, &b.nft_gap_evidence(0)).is_err());

        // A filler that pays out has no answer.
        let mut fake = b.opening(2);
        fake.lane.payout_lamports = 1;
        assert!(object_lane_obligation(&b.fields, 2, &fake).is_err());
        // An opening of another lane.
        assert!(object_lane_obligation(&b.fields, 1, &b.opening(0)).is_err());
    }

    #[test]
    fn tip_admission_and_finalization_track_height_and_liability() {
        let (b, _) = block();
        let mut v = ZkSpineVault::genesis(rules(), 1);
        assert_eq!(v.finalized_nft_root, nft_genesis_state());
        let total = b.fields.payouts_total;
        assert_eq!(v.admit_tip(&b.fields, total - 1), Err(SpineError::InvalidTip));
        assert_eq!(v.admit_tip(&b.fields, total), Ok(()));
        assert!(v.admit_tip(&SpineTipFields { height: 2, ..b.fields }, total).is_err());
        assert!(v.admit_tip(&SpineTipFields { prev_tip_root: [1; 32], ..b.fields }, total).is_err());

        let tip = SpineTipAssertion {
            vault: [1; 32],
            seq: 1,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 100,
            challenge_deadline_slot: SpineTipAssertion::first_deadline(&rules(), 100).unwrap(),
            bond_lamports: 1,
            open_challenges: 0,
            status: tip_status::PENDING,
            bump: 0,
        };
        v.pending_tip_seq = 1;
        assert_eq!(v.admit_tip(&b.fields, total), Err(SpineError::InvalidTip));
        let r = rules();
        assert_eq!(tip.finalizable(100 + r.challenge_window_slots), Err(SpineError::Window));
        assert_eq!(tip.finalizable(101 + r.challenge_window_slots), Ok(()));
        assert_eq!(
            SpineTipAssertion { open_challenges: 1, ..tip }.finalizable(u64::MAX),
            Err(SpineError::Window)
        );
        v.finalize(&tip).unwrap();
        assert_eq!((v.finalized_height, v.pending_tip_seq, v.outbox_liability), (1, 0, total));
        assert!(v.knows_outbox_root(&[0x0B; 32]));
        assert!(!v.knows_outbox_root(&[0; 32]));
        assert_eq!(v.book_payout(total + 1), Err(SpineError::LiabilityExceeded));
        v.book_payout(total).unwrap();
        assert_eq!((v.outbox_liability, v.total_paid_out), (0, total));
    }

    #[test]
    fn an_answer_near_the_deadline_reopens_a_full_challenge_window() {
        let r = rules();
        let w = r.challenge_window_slots;
        let (b, _) = block();
        let mut tip = SpineTipAssertion {
            vault: [1; 32],
            seq: 1,
            asserter: [2; 32],
            height: 1,
            fields: b.fields,
            asserted_slot: 100,
            challenge_deadline_slot: SpineTipAssertion::first_deadline(&r, 100).unwrap(),
            bond_lamports: 1,
            open_challenges: 1,
            status: tip_status::PENDING,
            bump: 0,
        };
        // An answer on the last slot of the original window.
        let answered_at = 100 + w;
        tip.extend_after_answer(&r, answered_at).unwrap();
        tip.open_challenges -= 1;
        assert_eq!(tip.challenge_deadline_slot, answered_at + w);
        assert_eq!(tip.finalizable(100 + w + 1), Err(SpineError::Window), "the old window no longer finalizes it");
        assert_eq!(tip.finalizable(answered_at + w), Err(SpineError::Window));
        assert_eq!(tip.finalizable(answered_at + w + 1), Ok(()));
        // An early answer never shortens a later deadline.
        tip.extend_after_answer(&r, 101).unwrap();
        assert_eq!(tip.challenge_deadline_slot, answered_at + w);
        assert_eq!(tip.extend_after_answer(&r, u64::MAX), Err(SpineError::Overflow));
    }

    #[test]
    fn slash_split_is_ten_ninety_and_conserves_the_bond() {
        assert_eq!(spine_slash_split(1_000_000_000), (100_000_000, 900_000_000));
        assert_eq!(spine_slash_split(19), (1, 18));
        assert_eq!(spine_slash_split(u64::MAX).0 + spine_slash_split(u64::MAX).1, u64::MAX);
    }

    #[test]
    fn a_payout_statement_is_the_pool_spend_layout_over_its_note() {
        use crate::anon_pool::PoolOpenClaim;
        let claim = OutboxPayoutClaim {
            vault: [1; 32],
            outbox_root: [2; 32],
            recipient: [3; 32],
            amount_lamports: 4,
            payout_nonce: [5; 32],
        };
        let program = [9u8; 32];
        let note = claim.note();
        assert_eq!(note, pool_note(&claim.payout_seed(), &[0; 32]));
        // The same three public values as a pool open: the circuit cannot tell them apart.
        let pool_claim = PoolOpenClaim {
            pool_id: [0; 32],
            depth: 10,
            pool_root: claim.outbox_root,
            ticket_nonce: [0; 32],
            nullifier: note.nullifier,
            chan_nym: [0; 32],
            channel_pda: [0; 32],
            amount: 0,
        };
        assert_eq!(
            zk_statements_root(&pool_claim.pool_root, &pool_claim.nullifier, &claim.binding(&program)),
            claim.statements_root(&program)
        );
        let base = claim.statements_root(&program);
        for other in [
            OutboxPayoutClaim { vault: [0x11; 32], ..claim },
            OutboxPayoutClaim { outbox_root: [0x12; 32], ..claim },
            OutboxPayoutClaim { recipient: [0x13; 32], ..claim },
            OutboxPayoutClaim { amount_lamports: 5, ..claim },
            OutboxPayoutClaim { payout_nonce: [0x15; 32], ..claim },
        ] {
            assert_ne!(other.statements_root(&program), base);
        }
        assert_ne!(claim.statements_root(&[8; 32]), base);
        // The leaf does not depend on the outbox root, so it survives later blocks.
        assert_eq!(OutboxPayoutClaim { outbox_root: [0x12; 32], ..claim }.note(), note);
        let enc = encode_claim_outbox(&claim);
        assert_eq!(
            decode_claim_outbox(&enc[1..]),
            Some((claim.outbox_root, claim.amount_lamports, claim.payout_nonce))
        );
    }
}
