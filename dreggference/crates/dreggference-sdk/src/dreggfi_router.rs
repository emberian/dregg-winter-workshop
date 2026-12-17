// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Interchain DreggFi Coordinator, Anti-Correlation Privacy Planner, Multi-Venue External
//! Liquidity Router, Gasless Relayer, and Sublinear `DRGDISC2` FMD Client Wallet SDK.
//!
//! # Architecture
//! 1. **[`DreggFiPrivacyPlanner`]:** Eliminates cross-chain exact-amount and exact-timing
//!    correlation by decomposing shielded proceeds into canonical power-of-2 note buckets
//!    (keeping odd dust inside shielded change) and splitting residual unnetted solver fills into
//!    randomized partial-fill tranches across multiple liquidity venues over jittered batch
//!    windows drawn from OS `/dev/urandom` CSPRNG entropy.
//! 2. **[`InterchainCoWNetter`]:** Runs 3-custodian secret-shared uniform-price dark batch
//!    clearing (`dsig_dark_coord::dark_fba` + [`DarkFbaSettlement`]) *first*, matching opposing
//!    shielded intents internally with **zero** public DEX footprint before touching any external
//!    AMM or OTC desk.
//! 3. **External Liquidity Venues:** Routes strictly the unnetted residual across external venues
//!    returning typed [`VenueEvidence`] (`ConfirmedOnChain` / `AttestedPqTlsnOtc` vs. explicit
//!    test-only [`SimulatedSolanaAmmVenue`] / [`SimulatedEvmVaultVenue`] carrying
//!    `VenueEvidence::SimulatedForTesting`, rejected unless the coordinator is explicitly
//!    constructed in [`CoordinatorExecutionMode::SimulationMode`]), plus [`PqTlsnOtcAdapter`]
//!    (general `(t, N)` post-quantum notary-committee `pqtlsn/statement` v1 attested quotes with
//!    unique per-execution receipts and `DRGLINK/BUS/v1` binding).
//! 4. **1-Tap FaceID-PRF Client & Gasless Relayer ([`DreggFiClientWallet`],
//!    [`GaslessInterchainRelayer`]):** Derives post-quantum spend/viewing/`ML-KEM-1024` keys from
//!    32-byte WebAuthn `prf` secrets, submits gasless cross-chain `ShieldedCoReceipt` swaps paying
//!    relayer fees strictly via in-circuit shielded notes, and synchronizes Chain B proceeds via
//!    linear `DRGDISC2` scanning with 2-byte ephemeral blinded FMD hints (`~99.9985%` ML-KEM
//!    decapsulation avoidance) + pool-scope & leaf-inclusion verification.

pub mod inference_funding;
pub mod ledger;
#[cfg(unix)]
pub mod local_market;
pub mod rfq;

use std::collections::{BTreeMap, HashSet};
use std::time::Instant;

use dregg_onion::hornet::{
    generate_worker_keypair, open_worker_payload_anonymous, seal_worker_payload_anonymous,
    AffineBackwardPacket, AffineSurbEnvelope, AffineSurbMode, AffineSurbState, ClientCircuit,
    CompactForwardPacket, RelayNode, TickDedupSet, WorkerKeypair, WorkerPublicKey,
    AFFINE_SURB_LEN_1MAC, AFFINE_SURB_LEN_2MAC, HOPS, SURB_E2E_TAG_LEN,
};
use dreggference_wire::coreceipt_flash::{
    bus_port_commitment, coreceipt_fill_bus_words_80b, coreceipt_fill_key,
    CoReceiptFlashError, FlashBeginCoReceiptFillArgs, FlashSettleCoReceiptFillArgs,
    PartialFillCoReceipt, ShieldedCoReceiptTerms,
    SCHEMA_CORECEIPT_FILL_V1, SCHEMA_PQTLSN_ORACLE_V1,
};
use dreggference_wire::interchain::{evm_pool_scope, layerless_spine_scope, pqtlsn_rail_scope};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_scope, DrgPool5Note, Pool5Error, SparsePool5Tree,
    POOL5_NOTE_PREIMAGE_LEN, POOL5_RECENT_ROOTS_CAP,
};
use dreggference_wire::anon_pool::{CHECKPOINT_INTERVAL, CHECKPOINT_ROOTS_CAP};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_vk, prove_pool5_joinsplit, verify_pool5_joinsplit, Pool5JoinSplitInput,
    Pool5JoinSplitPublic, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
};
use dsig_binfield::BinZkProfile;
use dsig_dark_coord::dark_fba::{self, Custodian, Order as DarkOrder, OwnerKey};
use dsig_dark_coord::pq_adaptor_sig::{PqPublicKey, PqSecretKey};
use dsig_dark_coord::pq_ptlc::{
    detect_and_clear_conservation_cycles, execute_ptlc_path_backward,
    settle_conservation_cycle_with_ptlc_ring, setup_unbounded_ptlc_path_with_rng,
    ConservationCycleClear, ConservationIntentEdge, PtlcEscrowTerms, PtlcHopDescriptor,
    PtlcHopLinkCrs, PtlcPathSettlementReport,
};
use dsig_field::keccak::{turboshake256, Keccak256};
use dsig_field::rng::XofRng;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_realcrypto::mlkem1024::{CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES};
use panzk_passkey::prf_custody::{
    compute_ephemeral_hint_tag, seal_note_discovery, seal_note_discovery_with_host_entropy,
    FaceIdPrfCustody, GuardianPolicy, NoteDiscoveryEnvelope, PrfDirectoryEntry,
    MAX_NOTE_DISCOVERY_PLAINTEXT, NOTE_DISCOVERY_MAGIC,
};
use panzk_zktls::json::{extract_json_path, JsonKind, JsonPathSegment};
use panzk_zktls::pqtlsn_bridge::{
    jorts_ev80_verify, pq_seat_key_hash, verify_pqtlsn_session_exchange, PqGroupPolicy,
    PqSeatScheme, PqTlsnCommittee, PqTlsnSeatEndorsement, PqTlsnSessionExchangeReceipt,
    PqTlsnSessionPolicy, PqTlsnWireStatement, JORTS_EV80_PK_LEN, PQTLSN_STATEMENT_MLDSA_CONTEXT,
};
use panzk_zktls::threshold_notary::ExchangeWire;
use panzk_zkvm::bushel_host::PrincipalId;
use panzk_zkvm::co_receipt::pqtlsn_statement_commit48;
use panzk_zkvm::dark_batch::{
    dark_clearing_vector, verify_dark_fba_settlement, DarkAuction, DarkBatchError,
    DarkFbaSettlement, DarkFillOpening, DarkSettled, DarkSettlementTerms, Flows,
};
use solana_address::Address;
use zeroize::Zeroizing;

use crate::coreceipt_flash::build_atomic_flash_fill_instructions;

/// Canonical wire magic for a pool-scope-bound `DRGPOOL5` note-discovery payload inside a
/// `DRGDISC2` envelope (`DRGPM5\x02\0 || pool_scope(32) || note_preimage(135) || leaf_idx(8)`).
pub const DREGGFI_MEMO_MAGIC: &[u8; 8] = b"DRGPM5\x02\0";
/// Fixed prefix bytes of a `DRGPM5` v2 memo payload: `magic(8) || pool_scope(32) || note_preimage(135) || leaf_idx(8)`.
pub const DREGGFI_MEMO_FIXED_LEN: usize = 8 + 32 + POOL5_NOTE_PREIMAGE_LEN + 8;

const DOMAIN_CHAIN_TAG: &[u8] = b"DREGGFI/CHAIN-TAG/v1";
const DOMAIN_EVM_SETTLE: &[u8] = b"DREGGFI/EVM-SETTLE/v1";
const DOMAIN_INTENT_UNLINK: &[u8] = b"DREGGFI/INTENT-UNLINK/v1";
const DOMAIN_TURBOSHAKE: u8 = 0x1F;

/// Errors returned by interchain routing, dark CoW netting, relayer validation, external venues,
/// and `DRGDISC2` FMD wallet synchronization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DreggFiRouterError {
    OsEntropyUnavailable(String),
    InvalidConfig(&'static str),
    Pool5(Pool5Error),
    Flash(CoReceiptFlashError),
    DarkBatch(DarkBatchError),
    DarkCoord(String),
    Passkey(String),
    ZkTls(String),
    RelayerRejected(String),
    VenueRejected(String),
    ConservationViolation(String),
    TamperDetected(String),
    Onion(String),
}

impl From<Pool5Error> for DreggFiRouterError {
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

impl From<CoReceiptFlashError> for DreggFiRouterError {
    fn from(e: CoReceiptFlashError) -> Self {
        Self::Flash(e)
    }
}

impl From<DarkBatchError> for DreggFiRouterError {
    fn from(e: DarkBatchError) -> Self {
        Self::DarkBatch(e)
    }
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn keccak256_hash(data: &[u8]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(data);
    h.finalize()
}

fn tshake32(parts: &[&[u8]]) -> [u8; 32] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, DOMAIN_TURBOSHAKE, &mut out);
    out
}

/// Draw `N` fresh non-zero CSPRNG bytes from the operating system (`/dev/urandom`).
pub fn draw_os_bytes<const N: usize>() -> Result<[u8; N], DreggFiRouterError> {
    let mut out = [0u8; N];
    XofRng::from_os()
        .map_err(|e| DreggFiRouterError::OsEntropyUnavailable(e.to_string()))?
        .fill(&mut out);
    if out.iter().all(|&b| b == 0) {
        out[0] = 1;
    }
    Ok(out)
}

/// Construct a fresh [`XofRng`] seeded from OS `/dev/urandom` CSPRNG entropy.
pub fn os_xof_rng() -> Result<XofRng, DreggFiRouterError> {
    XofRng::from_os().map_err(|e| DreggFiRouterError::OsEntropyUnavailable(e.to_string()))
}

// =================================================================================================
// 1. Multichain Settlement Domains & Shielded Pool State (`DRGPOOL5` Multi-Chain Ledger)
// =================================================================================================

/// Target settlement domain for an interchain DreggFi pool or external venue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChainDomain {
    Solana {
        cluster_genesis: [u8; 32],
        program_id: [u8; 32],
        pool_id: [u8; 32],
    },
    Evm {
        chain_id: u64,
        vault_address: [u8; 20],
        pool_id: [u8; 32],
    },
    /// Layerless Spine bridge deployment, scoped exactly like `DreggFiSpineBridge.spineScope`.
    LayerlessSpine {
        spine_id: [u8; 32],
        genesis_tip_root: [u8; 32],
    },
    /// Off-chain `pqtlsn` fiat/OTC rail, scoped by the 32-byte notary-committee digest
    /// (see [`pqtlsn_committee_scope_digest`]) and the attested server identity.
    OffchainPqTlsn {
        committee_digest: [u8; 32],
        server_id: [u8; 32],
    },
}

/// Canonical `32 B` committee digest used in [`ChainDomain::OffchainPqTlsn`] scopes:
/// `keccak256(PqTlsnCommittee::digest())` (the committee's 50-byte `(t, N)` + seat-pin commitment).
pub fn pqtlsn_committee_scope_digest(committee: &PqTlsnCommittee) -> [u8; 32] {
    keccak256_hash(&committee.digest())
}

impl ChainDomain {
    /// Deployment-bound `32 B` `pool_scope` preventing cross-chain nullifier replay.
    pub fn pool_scope(&self) -> [u8; 32] {
        match self {
            Self::Solana {
                cluster_genesis,
                program_id,
                pool_id,
            } => pool5_scope(program_id, cluster_genesis, pool_id),
            Self::Evm {
                chain_id,
                vault_address,
                pool_id,
            } => evm_pool_scope(*chain_id, vault_address, pool_id),
            Self::LayerlessSpine {
                spine_id,
                genesis_tip_root,
            } => layerless_spine_scope(spine_id, genesis_tip_root),
            Self::OffchainPqTlsn {
                committee_digest,
                server_id,
            } => pqtlsn_rail_scope(committee_digest, server_id),
        }
    }

    /// Canonical `32 B` chain-domain identifier bound into gasless spend commitments.
    pub fn domain_tag(&self) -> [u8; 32] {
        let scope = self.pool_scope();
        let kind: u8 = match self {
            Self::Solana { .. } => 1,
            Self::Evm { .. } => 2,
            Self::LayerlessSpine { .. } => 3,
            Self::OffchainPqTlsn { .. } => 4,
        };
        tshake32(&[DOMAIN_CHAIN_TAG, &[kind], &scope])
    }

    /// Program or vault binding identifier (`32 B`) for `pool5_spend_binding`.
    pub fn binding_program_id(&self) -> [u8; 32] {
        match self {
            Self::Solana { program_id, .. } => *program_id,
            Self::Evm {
                chain_id,
                vault_address,
                ..
            } => {
                let mut out = [0u8; 32];
                out[0..8].copy_from_slice(&chain_id.to_le_bytes());
                out[12..32].copy_from_slice(vault_address);
                out
            }
            Self::LayerlessSpine { spine_id, .. } => *spine_id,
            Self::OffchainPqTlsn { server_id, .. } => *server_id,
        }
    }

    /// Pool identifier (`32 B`) for `pool5_spend_binding`.
    pub fn pool_id(&self) -> [u8; 32] {
        match self {
            Self::Solana { pool_id, .. } | Self::Evm { pool_id, .. } => *pool_id,
            Self::LayerlessSpine {
                genesis_tip_root, ..
            } => *genesis_tip_root,
            Self::OffchainPqTlsn {
                committee_digest, ..
            } => *committee_digest,
        }
    }
}

/// Index a pair of ordinary Pool5 leaves and their two encrypted discovery
/// frames. The two offsets can differ when other deposits omit frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuctionDelivery {
    pub first_leaf: u32,
    pub first_memo: usize,
    pub memo_hash: [u8; 32],
}

/// Live in-memory `DRGPOOL5` multi-asset shielded pool ledger on one [`ChainDomain`]:
/// tracks the 4-ary `TurboSHAKE256` Merkle tree, bounded root ring + checkpoint history matching
/// on-chain [`dreggference_wire::pool5::Pool5State`], leaf commitments for exact inclusion checks,
/// spent nullifier guard set, per-asset vault liabilities, and published `DRGDISC2` envelopes.
#[derive(Clone)]
pub struct ChainShieldedPool {
    chain: ChainDomain,
    pool_scope: [u8; 32],
    tree: SparsePool5Tree,
    /// Bounded recent-root ring matching `Pool5State::RECENT_ROOTS` (`POOL5_RECENT_ROOTS_CAP = 64`).
    recent_roots: Vec<[u8; 32]>,
    recent_root_head: usize,
    /// Bounded checkpoint roots recorded every `CHECKPOINT_INTERVAL` (`256`) leaves (`CHECKPOINT_ROOTS_CAP = 64`).
    checkpoint_roots: Vec<[u8; 32]>,
    checkpoint_head: usize,
    /// Leaf commitments indexed by `leaf_idx` for exact `O(1)` membership verification during scan/spend.
    leaf_commitments: Vec<[u8; 32]>,
    spent_nullifiers: HashSet<[u8; 32]>,
    // Public append history, keyed by the consumed channel nullifier.
    // None records a full payout with no refund leaf. Never store an opening.
    payword_refunds: BTreeMap<[u8; 32], Option<(u32, usize)>>,
    // Durable local checkpoint room for a retained operator's later exit.
    // Channel marker -> commitment to approving key and signed effect.
    retained_exits: BTreeMap<[u8; 32], [u8; 32]>,
    consumed_auction_locks: HashSet<[u8; 32]>,
    vault_balances: BTreeMap<[u8; 32], u64>,
    published_memos: Vec<Vec<u8>>,
}

/// The refusal an admission code of D12Room.step64 names; zero admits.
/// The codes and their order are listed in D12Room.lean.
fn admitted(code: u8) -> Result<(), DreggFiRouterError> {
    use DreggFiRouterError as E;
    Err(match code {
        0 => return Ok(()),
        1 => E::InvalidConfig("credited amount must be positive"),
        2 => E::TamperDetected("spend statement pool_scope does not match this pool".into()),
        3 => Pool5Error::UnknownRoot.into(),
        4 => Pool5Error::ZeroNullifier.into(),
        5 => Pool5Error::DuplicateNullifier.into(),
        6 => Pool5Error::NullifierAlreadySpent.into(),
        7 => Pool5Error::PoolFull.into(),
        8 => Pool5Error::InsufficientVaultFunds.into(),
        9 => Pool5Error::ZeroLeaf.into(),
        10 => Pool5Error::Overflow.into(),
        11 => Pool5Error::AssetMismatch.into(),
        13 => E::TamperDetected("released exit ticket is not held".into()),
        14 => E::RelayerRejected("a PayWord collection has one or two outputs".into()),
        _ => E::InvalidConfig("unknown ledger admission code"),
    })
}

impl ChainShieldedPool {
    /// Initialize an empty depth-`depth` (`1..=12`) 4-ary `TurboSHAKE256` shielded pool.
    pub fn new(chain: ChainDomain, depth: usize) -> Result<Self, DreggFiRouterError> {
        let tree = SparsePool5Tree::new(depth).ok_or(Pool5Error::InvalidDepth)?;
        let initial_root = tree.root();
        Ok(Self {
            chain,
            pool_scope: chain.pool_scope(),
            tree,
            recent_roots: vec![initial_root],
            recent_root_head: 0,
            checkpoint_roots: Vec::new(),
            checkpoint_head: 0,
            leaf_commitments: Vec::new(),
            spent_nullifiers: HashSet::new(),
            payword_refunds: BTreeMap::new(),
            retained_exits: BTreeMap::new(),
            consumed_auction_locks: HashSet::new(),
            vault_balances: BTreeMap::new(),
            published_memos: Vec::new(),
        })
    }

    fn record_root(&mut self, next_leaf_index: u32, root: [u8; 32]) {
        if self.recent_roots.len() < POOL5_RECENT_ROOTS_CAP {
            self.recent_roots.push(root);
            self.recent_root_head = self.recent_roots.len() - 1;
        } else {
            self.recent_root_head = (self.recent_root_head + 1) % POOL5_RECENT_ROOTS_CAP;
            self.recent_roots[self.recent_root_head] = root;
        }
        if next_leaf_index > 0 && next_leaf_index % CHECKPOINT_INTERVAL == 0 {
            if self.checkpoint_roots.len() < CHECKPOINT_ROOTS_CAP {
                self.checkpoint_roots.push(root);
                self.checkpoint_head = self.checkpoint_roots.len() - 1;
            } else {
                self.checkpoint_head = (self.checkpoint_head + 1) % CHECKPOINT_ROOTS_CAP;
                self.checkpoint_roots[self.checkpoint_head] = root;
            }
        }
    }

    pub fn chain(&self) -> ChainDomain {
        self.chain
    }

    pub fn pool_scope(&self) -> [u8; 32] {
        self.pool_scope
    }

    pub fn depth(&self) -> usize {
        self.tree.depth()
    }

    pub fn current_root(&self) -> [u8; 32] {
        self.tree.root()
    }

    pub fn known_roots(&self) -> &[[u8; 32]] {
        &self.recent_roots
    }

    pub fn checkpoint_roots(&self) -> &[[u8; 32]] {
        &self.checkpoint_roots
    }

    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        if *root == [0u8; 32] {
            return false;
        }
        self.recent_roots.iter().any(|r| ct_eq_32(r, root))
            || self.checkpoint_roots.iter().any(|r| ct_eq_32(r, root))
    }

    pub fn leaf_commitment(&self, leaf_idx: u64) -> Option<[u8; 32]> {
        usize::try_from(leaf_idx)
            .ok()
            .and_then(|idx| self.leaf_commitments.get(idx).copied())
    }

    pub fn is_nullifier_spent(&self, nf: &[u8; 32]) -> bool {
        self.spent_nullifiers.contains(nf)
    }

    fn payword_opening(
        &self,
        terms: &dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
        channel: &DrgPool5Note,
        index: u64,
        secret: &[u8; 32],
    ) -> Option<([u8; 32], [u8; 32])> {
        let cm = self.leaf_commitment(index)?;
        if terms.note_owner_root(secret) != channel.owner_root
            || terms.app_tag() != channel.app_tag
            || cm != channel.commitment()
        {
            return None;
        }
        let nf = pool5_nullifier(&terms.channel_key(secret), &cm, index, &self.pool_scope);
        Some((cm, nf))
    }

    /// A leaf remains in the append-only tree after it is consumed. Check
    /// its channel-specific nullifier before offering work or resuming a lease.
    pub fn live_payword_leaf(
        &self,
        terms: &dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
        channel: &DrgPool5Note,
        index: u64,
        secret: &[u8; 32],
    ) -> Option<[u8; 32]> {
        let (cm, nf) = self.payword_opening(terms, channel, index, secret)?;
        (!self.is_nullifier_spent(&nf)).then_some(cm)
    }

    pub fn spent_nullifier_count(&self) -> usize {
        self.spent_nullifiers.len()
    }

    pub fn vault_balance(&self, asset_id: &[u8; 32]) -> u64 {
        self.vault_balances.get(asset_id).copied().unwrap_or(0)
    }

    pub fn vault_balances(&self) -> &BTreeMap<[u8; 32], u64> {
        &self.vault_balances
    }

    pub fn tree(&self) -> &SparsePool5Tree {
        &self.tree
    }

    pub fn published_memos(&self) -> &[Vec<u8>] {
        &self.published_memos
    }

    pub fn publish_memo(&mut self, envelope_bytes: Vec<u8>) {
        self.published_memos.push(envelope_bytes);
    }

    /// Positions of this pool's tree, `1 << (2 * depth)`.
    fn capacity(&self) -> u64 {
        1u64 << (2 * self.tree.depth())
    }

    /// Atomically deposit public funds into this chain's shielded vault and insert the `135 B` note.
    /// D12Room.step64 admits the amount, the tree capacity and the vault balance before any
    /// mutation, so `Err` leaves the pool byte-for-byte unchanged.
    pub fn deposit_note(
        &mut self,
        note: DrgPool5Note,
    ) -> Result<(u32, [u8; 32]), DreggFiRouterError> {
        let bal = self.vault_balance(&note.asset_id);
        let cm = note.commitment();
        let positive = note.amount > 0;
        let facts = self.credit_facts(1, bal, true, positive, note.amount.into(), cm != [0; 32]);
        admitted(ledger::admit(&facts))?;
        self.vault_balances.insert(note.asset_id, bal + note.amount);
        let leaf_idx = self.append_leaf(cm);
        Ok((leaf_idx, self.current_root()))
    }

    /// Apply a verified gasless `Pool5JoinSplit` statement: check scope, root, and nullifier
    /// freshness, debit `public_withdraw_amount + relayer_fee` of `pub_asset`, burn both
    /// nullifiers, and insert `cm_out0`/`cm_out1`. Every check runs before any mutation, so an
    /// `Err` leaves the pool untouched.
    pub fn apply_joinsplit_transition(
        &mut self,
        stmt: &Pool5JoinSplitPublic,
    ) -> Result<([u32; 2], [u8; 32]), DreggFiRouterError> {
        let pub_out = stmt
            .public_withdraw_amount
            .checked_add(stmt.relayer_fee)
            .ok_or(Pool5Error::Overflow)?;
        let indices = self.apply_verified_outputs(
            ledger::Kind::Spend, stmt.pool_scope, stmt.pool_root, &[stmt.nf0, stmt.nf1],
            stmt.pub_asset, pub_out, &[stmt.cm_out0, stmt.cm_out1], None,
        )?;
        Ok((indices.try_into().expect("two outputs"), self.current_root()))
    }

    /// Apply a previously verified three-output Pool5 spend. As with JoinSplit,
    /// the host must verify the proof and bind its intended payout first.
    pub fn apply_spend_transition(
        &mut self,
        stmt: &dreggference_wire::pool5::Pool5SpendPublic,
    ) -> Result<([u32; 3], [u8; 32]), DreggFiRouterError> {
        self.apply_spend_releasing(stmt, None)
    }

    /// The same spend, also releasing the retained exit ticket of
    /// `release`. Whether the ticket is held is part of the admission; the
    /// caller authorizes its use.
    fn apply_spend_releasing(
        &mut self,
        stmt: &dreggference_wire::pool5::Pool5SpendPublic,
        release: Option<[u8; 32]>,
    ) -> Result<([u32; 3], [u8; 32]), DreggFiRouterError> {
        let indices = self.apply_verified_outputs(
            ledger::Kind::Spend, stmt.pool_scope, stmt.pool_root, &[stmt.nf0, stmt.nf1],
            stmt.pub_asset, stmt.pub_out, &stmt.cm_out, release,
        )?;
        Ok((indices.try_into().expect("three outputs"), self.current_root()))
    }

    /// Check an independent depth-12 PayWord proof against this Solana pool
    /// and the caller's actual account and memo bindings. Consume one channel
    /// and issue its nonzero shielded outputs without a public vault debit.
    /// Returns the first inserted index and the number of new leaves.
    /// Store the proof-bound envelopes alongside the leaves. Only recipients
    /// can check the plaintext and independently authenticate their opening.
    #[allow(clippy::too_many_arguments)]
    pub fn settle_payword(
        &mut self,
        stmt: &dreggference_wire::pool5_payword::Pool5PayWordSettlePublic,
        proof: &ProvedSlab,
        min_tier: SolanaSecurityTier,
        now_slot: u64,
        recipient: [u8; 32],
        recipient_tok: [u8; 32],
        envelopes: Vec<Vec<u8>>,
    ) -> Result<(u32, usize), DreggFiRouterError> {
        use dreggference_wire::pool5_payword::{pool5_payword_binding, pool5_payword_d12_vk};
        let ChainDomain::Solana { program_id, pool_id, .. } = self.chain else {
            return Err(DreggFiRouterError::InvalidConfig("expected a Solana PayWord pool"));
        };
        if self.depth() != dreggference_wire::pool5::POOL5_QUAD_DEPTH {
            return Err(Pool5Error::InvalidDepth.into());
        }
        stmt.check_onchain_invariants(now_slot)
            .map_err(|e| DreggFiRouterError::RelayerRejected(format!("{e:?}")))?;
        let pay = stmt.payee_proceeds_cm;
        let refund = stmt.payer_refund_cm;
        let n = usize::from(pay != [0; 32]) + usize::from(refund != [0; 32]);
        use dreggference_wire::pool5_discovery::{v3_envelope, TREE_POOL5_L1};
        let framed = match envelopes.as_slice() {
            [single] => NoteDiscoveryEnvelope::decode(single).is_ok(),
            [first, second] => v3_envelope(first, TREE_POOL5_L1, 0).is_some()
                && v3_envelope(second, TREE_POOL5_L1, 1).is_some(),
            _ => false,
        };
        if envelopes.len() != n || !framed {
            return Err(DreggFiRouterError::InvalidConfig("expected one delivery per PayWord output"));
        }
        let frames: Vec<_> = envelopes.iter().map(Vec::as_slice).collect();
        let memo_hash = dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash(&frames);
        let binding = pool5_payword_binding(
            &program_id, &pool_id, &self.pool_scope, stmt.expiry_slot, stmt.settle_mode,
            &recipient, &recipient_tok, &memo_hash,
        );
        let (vk, digest) = pool5_payword_d12_vk();
        if stmt.binding != binding || stmt.pool_scope != self.pool_scope
            || proof.vk_digest != *digest || proof.batch_count != 1
            || proof.statements_root != stmt.statements_root()
        {
            return Err(DreggFiRouterError::TamperDetected("PayWord settlement binding".into()));
        }
        dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, proof, min_tier)
            .map_err(|e| DreggFiRouterError::RelayerRejected(format!("{e:?}")))?;
        self.apply_verified_payword(stmt, envelopes)
    }

    /// The ledger effect of a PayWord settlement whose proof, binding and
    /// envelope framing `settle_payword` has already checked: burn the
    /// channel, append its nonzero outputs (refund last), index the refund
    /// and store the envelopes.
    fn apply_verified_payword(
        &mut self,
        stmt: &dreggference_wire::pool5_payword::Pool5PayWordSettlePublic,
        envelopes: Vec<Vec<u8>>,
    ) -> Result<(u32, usize), DreggFiRouterError> {
        let refund = stmt.payer_refund_cm;
        let outputs: Vec<_> = [stmt.payee_proceeds_cm, refund]
            .into_iter()
            .filter(|cm| *cm != [0; 32])
            .collect();
        let n = outputs.len();
        let first = self.tree.len();
        self.apply_verified_outputs(
            ledger::Kind::Collect, stmt.pool_scope, stmt.pool_root, &[stmt.nf], [0; 32], 0,
            &outputs, None,
        )?;
        // The refund is last for both tick settlement and timeout. Index
        // only after the nullifier and all output leaves have been applied.
        let position = (refund != [0; 32]).then(|| {
            (first + (n - 1) as u32, self.published_memos.len() + n - 1)
        });
        self.payword_refunds.insert(stmt.nf, position);
        self.published_memos.extend(envelopes);
        Ok((first, n))
    }

    /// The facts D12Room.step64 decides a credit of `n` notes on, totalling
    /// `amount`, to an asset whose vault holds `bal`.
    fn credit_facts(
        &self,
        n: usize,
        bal: u64,
        same: bool,
        positive: bool,
        amount: u128,
        cms: bool,
    ) -> ledger::Facts {
        ledger::Facts {
            kind: ledger::Kind::Credit,
            scope: true,
            root: true,
            nonzero: true,
            distinct: true,
            unspent: true,
            cms,
            same,
            positive,
            held: true,
            leaves: self.tree.len(),
            cap: self.capacity(),
            n,
            bal,
            amount,
        }
    }

    /// Burn `nullifiers`, append `outputs` and pay `pub_out` of `asset`,
    /// releasing the ticket of `release`, once D12Room.step64 admits the
    /// append. Everything is decided before any mutation.
    #[allow(clippy::too_many_arguments)]
    fn apply_verified_outputs(
        &mut self,
        kind: ledger::Kind,
        scope: [u8; 32],
        root: [u8; 32],
        nullifiers: &[[u8; 32]],
        asset: [u8; 32],
        pub_out: u64,
        outputs: &[[u8; 32]],
        release: Option<[u8; 32]>,
    ) -> Result<Vec<u32>, DreggFiRouterError> {
        let bal = self.vault_balance(&asset);
        admitted(ledger::admit(&ledger::Facts {
            kind,
            scope: ct_eq_32(&scope, &self.pool_scope),
            root: self.is_known_root(&root),
            nonzero: !nullifiers.contains(&[0; 32]),
            distinct: !nullifiers
                .iter()
                .enumerate()
                .any(|(i, nf)| nullifiers[..i].contains(nf)),
            unspent: !nullifiers.iter().any(|nf| self.spent_nullifiers.contains(nf)),
            cms: !outputs.contains(&[0; 32]),
            same: true,
            positive: true,
            held: release.is_none_or(|c| self.retained_exits.contains_key(&c)),
            leaves: self.tree.len(),
            cap: self.capacity(),
            n: outputs.len(),
            bal,
            amount: pub_out.into(),
        }))?;
        if let Some(c) = release {
            self.retained_exits.remove(&c);
        }
        if pub_out > 0 {
            self.vault_balances.insert(asset, bal - pub_out);
        }
        self.spent_nullifiers.extend(nullifiers);
        Ok(outputs.iter().map(|&cm| self.append_leaf(cm)).collect())
    }

    /// Append one admitted leaf. D12Room.step64 has checked the capacity
    /// and that the commitment is nonzero, the only refusals of the tree.
    fn append_leaf(&mut self, cm: [u8; 32]) -> u32 {
        let (idx, root) = self.tree.insert(cm).expect("admitted leaf");
        self.leaf_commitments.push(cm);
        self.record_root(self.tree.len(), root);
        idx
    }

    /// Consume a single `ShieldedCoReceipt` nullifier, release `sold_amount` from the sell vault
    /// (for flash settlement or cross-chain accounting), and optionally insert a chained
    /// `RemainderCoReceiptNote` commitment. All checks run before any mutation.
    pub fn consume_coreceipt_note(
        &mut self,
        pool_root: &[u8; 32],
        nullifier: [u8; 32],
        sell_asset: &[u8; 32],
        sold_amount: u64,
        remainder_note: Option<DrgPool5Note>,
    ) -> Result<(Option<u32>, [u8; 32]), DreggFiRouterError> {
        let remainder: Vec<_> = remainder_note.iter().map(DrgPool5Note::commitment).collect();
        let indices = self.apply_verified_outputs(
            ledger::Kind::Spend, self.pool_scope, *pool_root, &[nullifier], *sell_asset,
            sold_amount, &remainder, None,
        )?;
        Ok((indices.first().copied(), self.current_root()))
    }

    /// Clear an externally funded book into ordered [goods, quote] pairs.
    /// This in-memory host assumes authenticated, exclusively reserved inbound
    /// funds, asset IDs, terms, owners and time. The certificate binds only the
    /// book and allocation. The host must consume the external reservations
    /// atomically with this call and prevent recovery against those same locks.
    /// Each recipient gets both slots even when one amount is zero.
    /// The host must authenticate the recipient descriptors at admission.
    /// Prepare every delivery before publishing any leaves or consuming locks.
    /// D12Room.auction64 admits the settlement (distinct assets, nonzero,
    /// distinct and unconsumed locks, nonzero commitments, capacity, both
    /// vault balances) before anything changes.
    #[allow(clippy::too_many_arguments)]
    pub fn settle_funded_auction(
        &mut self,
        salt: [u8; 32],
        terms: dark_fba::funded::Terms,
        locks: &[dark_fba::funded::FundedOrder],
        cert: &dark_fba::DarkFbaClearingCert,
        now: u64,
        assets: [[u8; 32]; 2],
        recipients: &[WalletPublicDescriptor],
    ) -> Result<Vec<AuctionDelivery>, DreggFiRouterError> {
        use dreggference_wire::pool5_discovery::{TREE_LAYERLESS_SPINE, TREE_POOL5_L1};
        use dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash;
        if recipients.len() != locks.len() {
            return Err(DreggFiRouterError::InvalidConfig("expected a recipient per lock"));
        }
        if locks.iter().any(|lock| lock.held.owner == [0; 32]) {
            return Err(DreggFiRouterError::InvalidConfig("missing lock owner"));
        }
        let tree = match self.chain {
            ChainDomain::LayerlessSpine { .. } => TREE_LAYERLESS_SPINE,
            _ => TREE_POOL5_L1,
        };
        let issued = dark_fba::funded::FundedBatch::freeze(cert.batch_address, salt, terms, locks)
            .and_then(|mut book| book.settle(cert, now))
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
        let mut deliveries = Vec::with_capacity(issued.len());
        let mut memos = Vec::with_capacity(issued.len() * 2);
        let mut commitments = Vec::with_capacity(issued.len() * 2);
        let mut totals = [0u128; 2];
        let mut rng = os_xof_rng()?;
        for (holding, recipient) in issued.into_iter().zip(recipients) {
            let amounts = [holding.goods, holding.quote];
            let notes = [0, 1].map(|i| {
                let mut salt = [0; 24];
                rng.fill(&mut salt);
                DrgPool5Note::standard(assets[i], amounts[i], holding.owner, salt)
            });
            for (i, note) in notes.iter().enumerate() {
                totals[i] += u128::from(note.amount);
                commitments.push(note.commitment());
            }
            let first_leaf = self.tree.len() + commitments.len() as u32 - 2;
            let first_memo = self.published_memos.len() + memos.len();
            let first = seal_dreggfi_joinsplit_memo(recipient, &self.pool_scope, &notes, tree, 0)?;
            let second = seal_dreggfi_joinsplit_memo(recipient, &self.pool_scope, &notes, tree, 1)?;
            let memo_hash = pool5_joinsplit_memo_hash(&[&first, &second]);
            deliveries.push(AuctionDelivery { first_leaf, first_memo, memo_hash });
            memos.extend([first, second]);
        }
        let keys: Vec<[u8; 32]> = locks.iter().map(|lock| lock.held.key).collect();
        let balances = assets.map(|asset| self.vault_balance(&asset));
        admitted(ledger::admit_auction(&ledger::AuctionFacts {
            assets: assets[0] != assets[1],
            nonzero: !keys.contains(&[0; 32]),
            distinct: !keys.iter().enumerate().any(|(i, key)| keys[..i].contains(key)),
            unspent: !keys.iter().any(|key| self.consumed_auction_locks.contains(key)),
            cms: !commitments.contains(&[0; 32]),
            // Every note above is built with one of the two assets.
            same: true,
            leaves: self.tree.len(),
            cap: self.capacity(),
            n: commitments.len(),
            balances,
            totals,
        }))?;
        for cm in commitments {
            self.append_leaf(cm);
        }
        // Admitted: each new balance is below 2^64.
        for ((asset, bal), total) in assets.into_iter().zip(balances).zip(totals) {
            self.vault_balances.insert(asset, bal + total as u64);
        }
        self.consumed_auction_locks.extend(keys);
        self.published_memos.extend(memos);
        Ok(deliveries)
    }

    /// Atomically credit incoming settlement proceeds into this chain's shielded vault and insert
    /// all bucketed shielded output notes. D12Room.step64 admits the notes' asset, their positive
    /// amounts, their total, the tree capacity and the vault balance before anything changes, so
    /// `Err` leaves the pool byte-for-byte unchanged. A credit of no notes is refused.
    pub fn settle_shielded_proceeds(
        &mut self,
        buy_asset: &[u8; 32],
        notes: &[DrgPool5Note],
    ) -> Result<Vec<(u32, DrgPool5Note)>, DreggFiRouterError> {
        let bal = self.vault_balance(buy_asset);
        admitted(ledger::admit(&self.credit_facts(
            notes.len(),
            bal,
            notes.iter().all(|note| ct_eq_32(&note.asset_id, buy_asset)),
            notes.iter().all(|note| note.amount > 0),
            notes.iter().map(|note| u128::from(note.amount)).sum(),
            notes.iter().all(|note| note.commitment() != [0; 32]),
        )))?;
        let total: u64 = notes.iter().map(|note| note.amount).sum();
        self.vault_balances.insert(*buy_asset, bal + total);
        Ok(notes.iter().map(|&note| (self.append_leaf(note.commitment()), note)).collect())
    }
}

// =================================================================================================
// 2. Anti-Correlation Denomination & Batch Window Planner (`DreggFiPrivacyPlanner`)
// =================================================================================================

/// External liquidity venue class used for residual unnetted solver fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExternalVenueKind {
    /// Atomic Solana `DRGPOOL5` flash-fill into an on-chain AMM/CLOB pool.
    SolanaAmm,
    /// EVM multichain AMM pool settling into an EVM shielded vault.
    EvmAmm,
    /// Post-quantum `(t, N)` `pqtlsn/statement` v1 attested fiat or OTC liquidity quote.
    PqTlsnOtc,
}

/// Configuration for canonical power-of-2 bucket splitting, randomized partial-fill tranching,
/// and jittered batch release windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DenominationPolicy {
    /// Atomic base unit of canonical power-of-2 buckets (`2^k * min_bucket_unit`).
    pub min_bucket_unit: u64,
    /// Maximum number of canonical output notes emitted per bucketed proceeds split.
    pub max_buckets: usize,
    /// Probability (in basis points, `0..=10_000`) to randomly sub-split a `2^k` bucket into
    /// two `2^(k-1)` buckets to defeat cardinality & amount fingerprinting.
    pub randomized_subsplit_bps: u16,
    /// Minimum external partial-fill tranches when residual liquidity allows.
    pub min_tranches: usize,
    /// Maximum external partial-fill tranches per residual execution.
    pub max_tranches: usize,
    /// Lower bound (ms) of randomized jittered batch execution window.
    pub min_batch_delay_ms: u64,
    /// Upper bound (ms) of randomized jittered batch execution window.
    pub max_batch_delay_ms: u64,
    /// Slot duration in milliseconds used to map jitter delays onto settlement slots.
    pub slot_duration_ms: u64,
}

impl DenominationPolicy {
    pub fn validate(&self) -> Result<(), DreggFiRouterError> {
        if self.min_bucket_unit == 0
            || self.max_buckets == 0
            || self.randomized_subsplit_bps > 10_000
            || self.min_tranches == 0
            || self.max_tranches < self.min_tranches
            || self.max_batch_delay_ms < self.min_batch_delay_ms
            || self.slot_duration_ms == 0
        {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid DenominationPolicy parameters",
            ));
        }
        Ok(())
    }
}

/// Result of canonical power-of-2 denomination splitting.
/// Exact invariant: `sum(buckets) + shielded_change == total_amount`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalBucketSplit {
    /// Power-of-2 multiples of `min_bucket_unit` (`2^k * min_bucket_unit`) in shuffled order.
    pub buckets: Vec<u64>,
    /// Odd dust kept strictly inside the shielded pool (`0` when `total_amount` fits buckets).
    pub shielded_change: u64,
    pub total_amount: u64,
    pub min_bucket_unit: u64,
}

impl CanonicalBucketSplit {
    /// Verify exact conservation and power-of-2 alignment of every canonical bucket.
    pub fn verify(&self) -> Result<(), DreggFiRouterError> {
        if self.min_bucket_unit == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "zero min_bucket_unit in CanonicalBucketSplit",
            ));
        }
        let mut acc: u128 = u128::from(self.shielded_change);
        for &b in &self.buckets {
            if b == 0 || b % self.min_bucket_unit != 0 {
                return Err(DreggFiRouterError::ConservationViolation(
                    "bucket is not a positive multiple of min_bucket_unit".into(),
                ));
            }
            let mult = b / self.min_bucket_unit;
            if !mult.is_power_of_two() {
                return Err(DreggFiRouterError::ConservationViolation(
                    "bucket multiplier is not a power of two".into(),
                ));
            }
            acc = acc
                .checked_add(u128::from(b))
                .ok_or_else(|| DreggFiRouterError::ConservationViolation("bucket sum overflow".into()))?;
        }
        if acc != u128::from(self.total_amount) {
            return Err(DreggFiRouterError::ConservationViolation(format!(
                "bucket split sum {acc} != total_amount {}",
                self.total_amount
            )));
        }
        Ok(())
    }
}

/// One randomized external partial-fill tranche scheduled inside a jittered batch window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlannedExternalTranche {
    pub tranche_index: usize,
    pub venue_index: usize,
    pub venue_kind: ExternalVenueKind,
    pub sell_amount: u64,
    pub delay_ms: u64,
    pub target_slot: u64,
}

/// Quantitative cross-chain amount- & timing-correlation exposure report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CorrelationExposureReport {
    /// Percentage (in bps) of original order volume touching public external venues.
    pub public_dex_footprint_bps: u16,
    /// Percentage (in bps) of original order volume eliminated from public DEXs via Dark CoW.
    pub cow_privacy_reduction_bps: u16,
    /// Count of external venue swaps whose amount equals the user's original order size (`0` ideal).
    pub exact_amount_matches: usize,
    /// Number of randomized partial-fill tranches dispatched to external venues.
    pub distinct_tranches: usize,
    /// Number of distinct external venues used for residual execution.
    pub distinct_venues: usize,
    pub min_delay_ms: u64,
    pub max_delay_ms: u64,
    pub all_tranches_bucket_aligned: bool,
}

/// Complete residual execution plan after Dark CoW internal netting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidualRoutingPlan {
    pub original_order_amount: u64,
    pub dark_cow_netted_amount: u64,
    pub residual_external_amount: u64,
    pub tranches: Vec<PlannedExternalTranche>,
    pub unroutable_shielded_change: u64,
    pub exposure: CorrelationExposureReport,
}

/// Anti-correlation planner eliminating cross-chain exact-amount and exact-timing fingerprinting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DreggFiPrivacyPlanner {
    policy: DenominationPolicy,
}

impl DreggFiPrivacyPlanner {
    pub fn new(policy: DenominationPolicy) -> Result<Self, DreggFiRouterError> {
        policy.validate()?;
        Ok(Self { policy })
    }

    pub fn policy(&self) -> DenominationPolicy {
        self.policy
    }

    /// Decompose `total_amount` into canonical power-of-2 buckets (`2^k * min_bucket_unit`) plus
    /// shielded change using OS `/dev/urandom` CSPRNG entropy.
    pub fn split_into_canonical_buckets(
        &self,
        total_amount: u64,
    ) -> Result<CanonicalBucketSplit, DreggFiRouterError> {
        let mut rng = os_xof_rng()?;
        self.split_into_canonical_buckets_with_rng(total_amount, &mut rng)
    }

    /// Decompose `total_amount` into canonical power-of-2 buckets with a caller-provided [`XofRng`].
    pub fn split_into_canonical_buckets_with_rng(
        &self,
        total_amount: u64,
        rng: &mut XofRng,
    ) -> Result<CanonicalBucketSplit, DreggFiRouterError> {
        let u = self.policy.min_bucket_unit;
        let units = total_amount / u;
        let mut shielded_change = total_amount % u;
        let mut buckets: Vec<u64> = Vec::new();
        for bit in (0..64u32).rev() {
            if (units >> bit) & 1 == 1 {
                let bucket = (1u64 << bit)
                    .checked_mul(u)
                    .ok_or(Pool5Error::Overflow)?;
                buckets.push(bucket);
            }
        }
        // Trim smallest trailing bits into shielded change if binary representation exceeds max_buckets.
        while buckets.len() > self.policy.max_buckets {
            if let Some(smallest) = buckets.pop() {
                shielded_change = shielded_change
                    .checked_add(smallest)
                    .ok_or(Pool5Error::Overflow)?;
            }
        }
        // Randomized power-of-2 sub-splitting (defeats exact-amount and cardinality fingerprinting).
        let mut attempts = 0usize;
        let max_attempts = self.policy.max_buckets.saturating_mul(4);
        while buckets.len() < self.policy.max_buckets && attempts < max_attempts {
            attempts += 1;
            let splittable: Vec<usize> = buckets
                .iter()
                .enumerate()
                .filter_map(|(i, &b)| (b % 2 == 0 && b / 2 >= u).then_some(i))
                .collect();
            if splittable.is_empty() {
                break;
            }
            let force_anti_single = buckets.len() == 1 && buckets[0] == total_amount;
            let roll = (rng.next_u64() % 10_000) as u16;
            if force_anti_single || roll < self.policy.randomized_subsplit_bps {
                let pick = splittable[(rng.next_u64() as usize) % splittable.len()];
                let half = buckets[pick] / 2;
                buckets[pick] = half;
                buckets.push(half);
            } else {
                break;
            }
        }
        // Fisher-Yates shuffle so note order never leaks magnitude progression.
        for i in (1..buckets.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            buckets.swap(i, j);
        }
        let split = CanonicalBucketSplit {
            buckets,
            shielded_change,
            total_amount,
            min_bucket_unit: u,
        };
        split.verify()?;
        Ok(split)
    }

    /// Schedule randomized partial-fill tranches across `available_venues` (`(venue_idx, kind,
    /// max_sell_capacity)`) inside a jittered batch window using OS `/dev/urandom` CSPRNG entropy.
    pub fn plan_residual_execution(
        &self,
        original_order_amount: u64,
        dark_cow_netted_amount: u64,
        residual_external_amount: u64,
        min_lot: u64,
        base_slot: u64,
        available_venues: &[(usize, ExternalVenueKind, u64)],
    ) -> Result<ResidualRoutingPlan, DreggFiRouterError> {
        let mut rng = os_xof_rng()?;
        self.plan_residual_execution_with_rng(
            original_order_amount,
            dark_cow_netted_amount,
            residual_external_amount,
            min_lot,
            base_slot,
            available_venues,
            &mut rng,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn plan_residual_execution_with_rng(
        &self,
        original_order_amount: u64,
        dark_cow_netted_amount: u64,
        residual_external_amount: u64,
        min_lot: u64,
        base_slot: u64,
        available_venues: &[(usize, ExternalVenueKind, u64)],
        rng: &mut XofRng,
    ) -> Result<ResidualRoutingPlan, DreggFiRouterError> {
        if dark_cow_netted_amount
            .checked_add(residual_external_amount)
            .ok_or(Pool5Error::Overflow)?
            > original_order_amount
        {
            return Err(DreggFiRouterError::ConservationViolation(
                "netted + residual exceeds original_order_amount".into(),
            ));
        }
        let cow_bps = if original_order_amount == 0 {
            0
        } else {
            ((u128::from(dark_cow_netted_amount) * 10_000) / u128::from(original_order_amount))
                as u16
        };
        // CoReceipt permits a final fill below min_lot only if it closes the order.
        // Bucket dust or an unplanned balance makes every tranche a partial fill.
        let u = self.policy.min_bucket_unit;
        let split = self.split_into_canonical_buckets_with_rng(residual_external_amount, rng)?;
        let routable = residual_external_amount - split.shielded_change;
        let closes_order = routable == original_order_amount - dark_cow_netted_amount;
        if routable == 0 || (!closes_order && routable < min_lot) {
            return Ok(ResidualRoutingPlan {
                original_order_amount,
                dark_cow_netted_amount,
                residual_external_amount,
                tranches: Vec::new(),
                unroutable_shielded_change: residual_external_amount,
                exposure: CorrelationExposureReport {
                    public_dex_footprint_bps: 0,
                    cow_privacy_reduction_bps: cow_bps,
                    exact_amount_matches: 0,
                    distinct_tranches: 0,
                    distinct_venues: 0,
                    min_delay_ms: 0,
                    max_delay_ms: 0,
                    all_tranches_bucket_aligned: true,
                },
            });
        }
        if available_venues.is_empty() {
            return Err(DreggFiRouterError::VenueRejected(
                "no external liquidity venues available for residual fill".into(),
            ));
        }

        let mut raw_chunks = split.buckets;
        let unroutable_shielded_change = split.shielded_change;
        // Enforce >= min_tranches when residual allows splitting without violating min_lot or u.
        let floor_chunk = min_lot.max(u);
        while raw_chunks.len() < self.policy.min_tranches {
            let Some((idx, &val)) = raw_chunks
                .iter()
                .enumerate()
                .filter(|(_, &v)| v % 2 == 0 && v / 2 >= floor_chunk && (v / 2) % u == 0)
                .max_by_key(|(_, &v)| v)
            else {
                break;
            };
            let half = val / 2;
            raw_chunks[idx] = half;
            raw_chunks.push(half);
        }

        // Coalesce chunks smaller than `min_lot` (or exceeding `max_tranches`) while preserving u-alignment.
        raw_chunks.sort_unstable();
        while raw_chunks.len() > 1
            && (raw_chunks.len() > self.policy.max_tranches || raw_chunks[0] < min_lot)
        {
            let small = raw_chunks.remove(0);
            raw_chunks[0] = raw_chunks[0]
                .checked_add(small)
                .ok_or(Pool5Error::Overflow)?;
            raw_chunks.sort_unstable();
        }
        for i in (1..raw_chunks.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            raw_chunks.swap(i, j);
        }

        // Shuffled round-robin venue assignment respecting per-venue capacity limits.
        let mut remaining_cap: Vec<(usize, ExternalVenueKind, u64)> = available_venues.to_vec();
        for i in (1..remaining_cap.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            remaining_cap.swap(i, j);
        }

        let span_ms = self.policy.max_batch_delay_ms - self.policy.min_batch_delay_ms;
        let mut tranches = Vec::with_capacity(raw_chunks.len());
        let mut venue_cursor = 0usize;
        for (idx, chunk) in raw_chunks.into_iter().enumerate() {
            let mut chosen = None;
            for offset in 0..remaining_cap.len() {
                let slot = (venue_cursor + offset) % remaining_cap.len();
                if remaining_cap[slot].2 >= chunk {
                    remaining_cap[slot].2 -= chunk;
                    chosen = Some((remaining_cap[slot].0, remaining_cap[slot].1));
                    venue_cursor = (slot + 1) % remaining_cap.len();
                    break;
                }
            }
            let Some((venue_index, venue_kind)) = chosen else {
                return Err(DreggFiRouterError::VenueRejected(
                    "insufficient aggregate external venue capacity for residual tranche".into(),
                ));
            };
            let jitter = if span_ms == 0 {
                0
            } else if span_ms == u64::MAX {
                rng.next_u64()
            } else {
                rng.next_u64() % (span_ms + 1)
            };
            let delay_ms = self
                .policy
                .min_batch_delay_ms
                .checked_add(jitter)
                .ok_or(Pool5Error::Overflow)?;
            let target_slot = base_slot
                .checked_add(delay_ms / self.policy.slot_duration_ms)
                .ok_or(Pool5Error::Overflow)?;
            tranches.push(PlannedExternalTranche {
                tranche_index: idx,
                venue_index,
                venue_kind,
                sell_amount: chunk,
                delay_ms,
                target_slot,
            });
        }
        tranches.sort_by_key(|t| (t.delay_ms, t.tranche_index));
        for (i, t) in tranches.iter_mut().enumerate() {
            t.tranche_index = i;
        }

        let routed_sum: u64 = tranches
            .iter()
            .try_fold(0u64, |acc, t| acc.checked_add(t.sell_amount))
            .ok_or(Pool5Error::Overflow)?;
        if routed_sum
            .checked_add(unroutable_shielded_change)
            .ok_or(Pool5Error::Overflow)?
            != residual_external_amount
        {
            return Err(DreggFiRouterError::ConservationViolation(
                "routed tranches + shielded change != residual_external_amount".into(),
            ));
        }

        let exact_amount_matches = tranches
            .iter()
            .filter(|t| t.sell_amount == original_order_amount)
            .count();
        let distinct_venues = tranches
            .iter()
            .map(|t| t.venue_index)
            .collect::<HashSet<_>>()
            .len();
        let min_delay_ms = tranches.iter().map(|t| t.delay_ms).min().unwrap_or(0);
        let max_delay_ms = tranches.iter().map(|t| t.delay_ms).max().unwrap_or(0);
        let all_tranches_bucket_aligned = tranches.iter().all(|t| t.sell_amount % u == 0);
        let pub_bps = if original_order_amount == 0 {
            0
        } else {
            ((u128::from(routed_sum) * 10_000) / u128::from(original_order_amount)) as u16
        };

        let distinct_tranches = tranches.len();
        Ok(ResidualRoutingPlan {
            original_order_amount,
            dark_cow_netted_amount,
            residual_external_amount,
            tranches,
            unroutable_shielded_change,
            exposure: CorrelationExposureReport {
                public_dex_footprint_bps: pub_bps,
                cow_privacy_reduction_bps: cow_bps,
                exact_amount_matches,
                distinct_tranches,
                distinct_venues,
                min_delay_ms,
                max_delay_ms,
                all_tranches_bucket_aligned,
            },
        })
    }
}

// =================================================================================================
// 3. Dark CoW Internal Netting Engine (`InterchainCoWNetter` over 3-Custodian `DarkFbaSettlement`)
// =================================================================================================

/// Shielded intent admitted into the 3-custodian secret-shared Dark CoW batch auction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkCoWOrder {
    pub order_id: [u8; 32],
    pub principal_id: PrincipalId,
    /// `false` = selling `good_asset` for `quote_asset`; `true` = buying `good_asset` with `quote_asset`.
    pub buy_good: bool,
    /// Discrete price tick in `0..dsig_dark_coord::dark_fba::K` (`0..64`).
    pub limit_tick: u8,
    /// Order quantity in discrete auction lots (`lot_size` units of `good_asset` per lot).
    pub lots: u16,
}

impl DarkCoWOrder {
    // Unfilled lots retain the original limit. Price improvement on filled lots
    // belongs to the maker and cannot increase the external routing budget.
    fn sell_budget(&self, terms: &DarkSettlementTerms, lots: u16) -> Result<u64, DreggFiRouterError> {
        let unit = if self.buy_good {
            terms.price(self.limit_tick).ok_or(DarkBatchError::PriceOverflow)?
        } else {
            terms.lot_size
        };
        Ok(u64::from(lots).checked_mul(unit).ok_or(Pool5Error::Overflow)?)
    }
}

/// Per-order result of Dark CoW uniform-price clearing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkCoWOrderResult {
    pub slot: u32,
    pub order_id: [u8; 32],
    pub principal_id: PrincipalId,
    pub buy_good: bool,
    pub submitted_lots: u16,
    pub netted_lots: u16,
    pub residual_lots: u16,
    /// Good-asset atomic units settled internally inside the shielded pool (`0` DEX footprint).
    pub netted_good_amount: u64,
    /// Quote-asset atomic units settled internally at the uniform clearing price.
    pub netted_quote_amount: u64,
    /// Residual unnetted sell-side amount routed to external venues.
    pub residual_sell_amount: u64,
}

/// Cryptographically verified outcome of one Dark CoW batch auction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkCoWBatchOutcome {
    pub settlement: Option<DarkFbaSettlement>,
    pub clearing_vector: Vec<u64>,
    pub expected_flows: Flows,
    pub verified_settled: Option<DarkSettled>,
    pub clearing_tick: Option<u8>,
    pub clearing_price_per_lot: Option<u64>,
    pub cleared_lots: u64,
    pub total_good_sell_submitted: u64,
    pub internal_netted_good: u64,
    pub residual_external_good: u64,
    pub netting_ratio_bps: u16,
    pub per_order: Vec<DarkCoWOrderResult>,
}

/// Three-custodian secret-shared Dark CoW batch netter backed directly by
/// `dsig_dark_coord::dark_fba` and `panzk_zkvm::dark_batch::verify_dark_fba_settlement`.
#[derive(Clone, Copy, Debug, Default)]
pub struct InterchainCoWNetter;

impl InterchainCoWNetter {
    /// Run 3-custodian secret-shared uniform-price dark clearing on `orders`, verify the
    /// [`DarkFbaSettlement`] proof + principal flow conservation, and return exact internal vs.
    /// residual amounts. Uses OS `/dev/urandom` CSPRNG entropy.
    pub fn clear_batch(
        &self,
        epoch: [u64; 2],
        terms: DarkSettlementTerms,
        orders: &[DarkCoWOrder],
    ) -> Result<DarkCoWBatchOutcome, DreggFiRouterError> {
        let mut rng = os_xof_rng()?;
        self.clear_batch_with_rng(epoch, terms, orders, &mut rng)
    }

    /// Run 3-custodian dark clearing using a caller-provided [`XofRng`].
    pub fn clear_batch_with_rng(
        &self,
        epoch: [u64; 2],
        terms: DarkSettlementTerms,
        orders: &[DarkCoWOrder],
        rng: &mut XofRng,
    ) -> Result<DarkCoWBatchOutcome, DreggFiRouterError> {
        if orders.is_empty() {
            return Err(DreggFiRouterError::InvalidConfig(
                "InterchainCoWNetter requires at least one order",
            ));
        }
        if terms.good_asset == terms.quote_asset || terms.lot_size == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid DarkSettlementTerms (distinct assets and positive lot_size required)",
            ));
        }
        let mut custodians: [Custodian; 3] = [
            Custodian::new(0).map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?,
            Custodian::new(1).map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?,
            Custodian::new(2).map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?,
        ];

        let mut manifest = Vec::with_capacity(orders.len().max(3));
        let mut owners = Vec::with_capacity(orders.len().max(3));
        let mut keys: Vec<OwnerKey> = Vec::with_capacity(orders.len().max(3));

        for (slot, o) in orders.iter().enumerate() {
            if o.lots == 0 || usize::from(o.limit_tick) >= dark_fba::K {
                return Err(DreggFiRouterError::InvalidConfig(
                    "dark CoW order requires positive lots and tick < 64",
                ));
            }
            // Require a representable order even if this batch happens to fill it.
            o.sell_budget(&terms, o.lots)?;
            let raw = DarkOrder {
                buy: o.buy_good,
                tick: o.limit_tick,
                quantity: o.lots,
            };
            let (m, packets, key) = dark_fba::submit(epoch, slot, raw, rng)
                .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &m, p)
                    .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            }
            manifest.push(m);
            owners.push(o.principal_id);
            keys.push(key);
        }
        // Pad admission table to >= 3 slots with resting zero-quantity dummy orders so small
        // batches keep an opaque resting slot that is never opened.
        let mut pad_principal: PrincipalId = 0xDEAD_0000_0001;
        while manifest.len() < 3 {
            let slot = manifest.len();
            let raw = DarkOrder {
                buy: false,
                tick: 0,
                quantity: 0,
            };
            let (m, packets, key) = dark_fba::submit(epoch, slot, raw, rng)
                .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &m, p)
                    .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            }
            manifest.push(m);
            owners.push(pad_principal);
            pad_principal += 1;
            keys.push(key);
        }

        let candidate = dark_fba::evaluate(epoch, custodians.each_ref(), rng)
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
        let outcome = candidate.public.outcome;

        let total_good_sell_submitted: u64 = orders
            .iter()
            .filter(|o| !o.buy_good)
            .try_fold(0u64, |acc, o| {
                let amt = u64::from(o.lots).checked_mul(terms.lot_size)?;
                acc.checked_add(amt)
            })
            .ok_or(Pool5Error::Overflow)?;

        if outcome.volume == 0 {
            let per_order = orders
                .iter()
                .enumerate()
                .map(|(slot, o)| {
                    Ok(DarkCoWOrderResult {
                        slot: slot as u32,
                        order_id: o.order_id,
                        principal_id: o.principal_id,
                        buy_good: o.buy_good,
                        submitted_lots: o.lots,
                        netted_lots: 0,
                        residual_lots: o.lots,
                        netted_good_amount: 0,
                        netted_quote_amount: 0,
                        residual_sell_amount: o.sell_budget(&terms, o.lots)?,
                    })
                })
                .collect::<Result<Vec<_>, DreggFiRouterError>>()?;
            return Ok(DarkCoWBatchOutcome {
                settlement: None,
                clearing_vector: Vec::new(),
                expected_flows: Flows::new(),
                verified_settled: None,
                clearing_tick: None,
                clearing_price_per_lot: None,
                cleared_lots: 0,
                total_good_sell_submitted,
                internal_netted_good: 0,
                residual_external_good: total_good_sell_submitted,
                netting_ratio_bps: 0,
                per_order,
            });
        }

        let mut proof_bytes = Vec::new();
        dark_fba::prove(&manifest, &candidate, rng)
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?
            .write_to(&mut proof_bytes)
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("proof write: {e}")))?;

        let clearing_price = terms
            .price(outcome.tick)
            .ok_or(DarkBatchError::PriceOverflow)?;
        let mut openings = Vec::new();
        let mut expected_flows = Flows::new();
        let mut per_order = Vec::with_capacity(orders.len());

        for (slot, o) in orders.iter().enumerate() {
            let (_, fill_lots) = keys[slot].open(candidate.public.notes[slot]);
            if fill_lots > 0 {
                openings.push(DarkFillOpening {
                    slot: slot as u32,
                    opening: keys[slot].opening(),
                });
                let sign: i128 = if o.buy_good { 1 } else { -1 };
                let lots_i = i128::from(fill_lots);
                *expected_flows
                    .entry((o.principal_id, terms.good_asset))
                    .or_insert(0) += sign * lots_i * i128::from(terms.lot_size);
                *expected_flows
                    .entry((o.principal_id, terms.quote_asset))
                    .or_insert(0) -= sign * lots_i * i128::from(clearing_price);
            }
            let residual_lots = o.lots.checked_sub(fill_lots).ok_or_else(|| {
                DreggFiRouterError::ConservationViolation("dark fill exceeds submitted lots".into())
            })?;
            let netted_good = u64::from(fill_lots)
                .checked_mul(terms.lot_size)
                .ok_or(Pool5Error::Overflow)?;
            let netted_quote = u64::from(fill_lots)
                .checked_mul(clearing_price)
                .ok_or(Pool5Error::Overflow)?;
            per_order.push(DarkCoWOrderResult {
                slot: slot as u32,
                order_id: o.order_id,
                principal_id: o.principal_id,
                buy_good: o.buy_good,
                submitted_lots: o.lots,
                netted_lots: fill_lots,
                residual_lots,
                netted_good_amount: netted_good,
                netted_quote_amount: netted_quote,
                residual_sell_amount: o.sell_budget(&terms, residual_lots)?,
            });
        }
        expected_flows.retain(|_, v| *v != 0);

        let settlement = DarkFbaSettlement {
            auction: DarkAuction {
                epoch,
                terms,
                manifest,
                owners,
            },
            public: candidate.public.clone(),
            proof: proof_bytes,
            openings,
        };
        let auction_id = settlement.auction.id();
        let clearing_vector = dark_clearing_vector(&auction_id, clearing_price, outcome);
        let verified_settled =
            verify_dark_fba_settlement(&settlement, &expected_flows, &clearing_vector)?;

        let internal_netted_good = outcome
            .volume
            .checked_mul(terms.lot_size)
            .ok_or(Pool5Error::Overflow)?;
        let residual_external_good = total_good_sell_submitted.saturating_sub(internal_netted_good);
        let netting_ratio_bps = if total_good_sell_submitted == 0 {
            0
        } else {
            ((u128::from(internal_netted_good) * 10_000) / u128::from(total_good_sell_submitted))
                as u16
        };

        Ok(DarkCoWBatchOutcome {
            settlement: Some(settlement),
            clearing_vector,
            expected_flows,
            verified_settled: Some(verified_settled),
            clearing_tick: Some(outcome.tick),
            clearing_price_per_lot: Some(clearing_price),
            cleared_lots: outcome.volume,
            total_good_sell_submitted,
            internal_netted_good,
            residual_external_good,
            netting_ratio_bps,
            per_order,
        })
    }

    /// Independently re-verify a [`DarkCoWBatchOutcome`]'s `DarkFbaSettlement` proof, uniform
    /// clearing vector, and exact principal flow conservation.
    pub fn verify_outcome(
        outcome: &DarkCoWBatchOutcome,
    ) -> Result<Option<DarkSettled>, DreggFiRouterError> {
        let Some(settlement) = outcome.settlement.as_ref() else {
            return Ok(None);
        };
        let settled = verify_dark_fba_settlement(
            settlement,
            &outcome.expected_flows,
            &outcome.clearing_vector,
        )?;
        Ok(Some(settled))
    }
}

// =================================================================================================
// 4. Multi-Venue External Liquidity Adapters (Solana AMM, EVM AMM, `pqtlsn` Attested Fiat/OTC)
// =================================================================================================

/// Quote returned by an [`ExternalLiquidityVenue`] for one residual partial-fill tranche.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalVenueQuote {
    pub venue_id: String,
    pub venue_kind: ExternalVenueKind,
    pub chain: ChainDomain,
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub sell_amount: u64,
    pub buy_out: u64,
    pub fee_paid: u64,
    pub max_sell_capacity: u64,
}

/// Provenance classification for an [`ExternalVenueExecution`] receipt.
///
/// Production routers ([`CoordinatorExecutionMode::ProductionConfirmedOnly`]) reject
/// [`VenueEvidence::SimulatedForTesting`] so test simulators can never mint shielded proceeds
/// in production deployments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VenueEvidence {
    /// Independently verifiable on-chain settlement confirmation (Solana/EVM finalized receipt).
    ConfirmedOnChain {
        tx_or_block_digest: [u8; 32],
        proof_digest: [u8; 32],
    },
    /// Post-quantum `(t, N)` notary-committee `pqtlsn/statement` v1 attested OTC execution bound
    /// uniquely to `(order_id, nullifier, buy_proceeds_cm, remainder_cm, now_slot)`.
    AttestedPqTlsnOtc {
        execution_id: [u8; 32],
        statement_digest: [u8; 32],
        commit48: [u8; 48],
    },
    /// Explicitly test-only in-memory ledger simulator (zero external chain confirmation).
    /// Rejected unless the coordinator is explicitly constructed in `SimulationMode`.
    SimulatedForTesting {
        label: &'static str,
    },
}

/// Cryptographic receipt of one executed external liquidity tranche.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalVenueExecution {
    pub venue_id: String,
    pub venue_kind: ExternalVenueKind,
    pub chain: ChainDomain,
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub sell_amount: u64,
    pub buy_delivered: u64,
    /// Venue-specific settlement binding (`C_bus` / Solana tx hash / EVM settlement digest / OTC `execution_id`).
    pub settlement_digest: [u8; 32],
    /// Optional 48-byte `DRGLINK/BUS/v1` commitment (`pqtlsn` oracle / LayerlessSpine link).
    pub bus_commit48: Option<[u8; 48]>,
    /// Serialized Solana v1 flash-fill transaction size (`<= 4,096 B`) when executed on Solana.
    pub solana_v1_tx_bytes: Option<usize>,
    /// Explicit settlement evidence provenance (`ConfirmedOnChain` / `AttestedPqTlsnOtc` vs. `SimulatedForTesting`).
    pub evidence: VenueEvidence,
}

// Keep the concrete type of each working copy paired with its destination. The
// coordinator can mix adapters without downcasts or a fallible restore codec.
mod venue_staging {
    use super::ExternalLiquidityVenue;

    pub trait Stage {
        fn stage(&mut self) -> Box<dyn StagedVenue + '_>;
    }

    pub trait StagedVenue {
        fn working(&mut self) -> &mut dyn ExternalLiquidityVenue;
        fn commit(self: Box<Self>);
    }

    impl<V: ExternalLiquidityVenue + Clone> Stage for V {
        fn stage(&mut self) -> Box<dyn StagedVenue + '_> {
            Box::new((self.clone(), self))
        }
    }

    impl<V: ExternalLiquidityVenue> StagedVenue for (V, &mut V) {
        fn working(&mut self) -> &mut dyn ExternalLiquidityVenue {
            &mut self.0
        }

        fn commit(self: Box<Self>) {
            let (working, destination) = *self;
            *destination = working;
        }
    }
}

/// Unified interface implemented by external liquidity venues routed for unnetted residuals.
///
/// Implementors must implement `Clone` with independent settlement state, including
/// balances, capacity and replay guards. Fills run on a working copy and must not
/// perform irreversible external writes. Only telemetry may be shared across copies.
pub trait ExternalLiquidityVenue: venue_staging::Stage {
    fn venue_id(&self) -> &str;
    fn venue_kind(&self) -> ExternalVenueKind;
    fn chain(&self) -> ChainDomain;
    fn max_sell_capacity(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> u64;
    fn quote(
        &self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        now_slot: u64,
    ) -> Result<ExternalVenueQuote, DreggFiRouterError>;
    #[allow(clippy::too_many_arguments)]
    fn execute_fill(
        &mut self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        min_buy_out: u64,
        now_slot: u64,
        pool_root: &[u8; 32],
        terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError>;
    fn reserves(&self) -> BTreeMap<[u8; 32], u64>;
}

fn cpmm_quote(
    reserve_in: u64,
    reserve_out: u64,
    sell_amount: u64,
    fee_bps: u16,
) -> Result<(u64, u64), DreggFiRouterError> {
    if sell_amount == 0 || reserve_in == 0 || reserve_out == 0 || fee_bps >= 10_000 {
        return Err(DreggFiRouterError::VenueRejected(
            "invalid constant-product pool reserves or amount".into(),
        ));
    }
    let fee = ((u128::from(sell_amount) * u128::from(fee_bps)) / 10_000) as u64;
    let in_net = u128::from(sell_amount - fee);
    let num = in_net
        .checked_mul(u128::from(reserve_out))
        .ok_or(Pool5Error::Overflow)?;
    let den = u128::from(reserve_in)
        .checked_add(in_net)
        .ok_or(Pool5Error::Overflow)?;
    let buy_out = u64::try_from(num / den).map_err(|_| Pool5Error::Overflow)?;
    if buy_out == 0 || buy_out >= reserve_out {
        return Err(DreggFiRouterError::VenueRejected(
            "constant-product pool insufficient output liquidity".into(),
        ));
    }
    Ok((buy_out, fee))
}

/// **Test-only simulated** constant-product Solana AMM venue.
///
/// Synthesizes and size-checks a `<= 4,096 B` Solana v1 atomic `DRGPOOL5` flash-fill transaction
/// bundle (preserving exact `pool_root`, terms predicates/linked context, real PDA derivations,
/// and per-asset decimals) against an in-memory reserve ledger without submitting or observing
/// an on-chain transaction. Always returns [`VenueEvidence::SimulatedForTesting`], which is
/// rejected by [`InterchainDreggFiCoordinator`] unless explicitly run in `SimulationMode`.
#[derive(Clone)]
pub struct SimulatedSolanaAmmVenue {
    pub venue_id: String,
    pub chain: ChainDomain,
    pub asset_a: [u8; 32],
    pub asset_b: [u8; 32],
    pub reserve_a: u64,
    pub reserve_b: u64,
    pub asset_a_decimals: u8,
    pub asset_b_decimals: u8,
    pub fee_bps: u16,
    pub program_id: Address,
    pub verifier_program: Address,
    pub solver_pubkey: Address,
    pub pool_id: [u8; 32],
}

impl SimulatedSolanaAmmVenue {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        venue_id: impl Into<String>,
        chain: ChainDomain,
        asset_a: [u8; 32],
        asset_b: [u8; 32],
        reserve_a: u64,
        reserve_b: u64,
        fee_bps: u16,
        program_id: Address,
        verifier_program: Address,
        solver_pubkey: Address,
        pool_id: [u8; 32],
    ) -> Result<Self, DreggFiRouterError> {
        Self::new_with_decimals(
            venue_id,
            chain,
            asset_a,
            asset_b,
            reserve_a,
            reserve_b,
            9,
            6,
            fee_bps,
            program_id,
            verifier_program,
            solver_pubkey,
            pool_id,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new_with_decimals(
        venue_id: impl Into<String>,
        chain: ChainDomain,
        asset_a: [u8; 32],
        asset_b: [u8; 32],
        reserve_a: u64,
        reserve_b: u64,
        asset_a_decimals: u8,
        asset_b_decimals: u8,
        fee_bps: u16,
        program_id: Address,
        verifier_program: Address,
        solver_pubkey: Address,
        pool_id: [u8; 32],
    ) -> Result<Self, DreggFiRouterError> {
        if ct_eq_32(&asset_a, &asset_b) || reserve_a == 0 || reserve_b == 0 || fee_bps >= 10_000 {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid SimulatedSolanaAmmVenue parameters",
            ));
        }
        Ok(Self {
            venue_id: venue_id.into(),
            chain,
            asset_a,
            asset_b,
            reserve_a,
            reserve_b,
            asset_a_decimals,
            asset_b_decimals,
            fee_bps,
            program_id,
            verifier_program,
            solver_pubkey,
            pool_id,
        })
    }

    fn pair_reserves(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> Option<(bool, u64, u64)> {
        if ct_eq_32(sell_asset, &self.asset_a) && ct_eq_32(buy_asset, &self.asset_b) {
            Some((true, self.reserve_a, self.reserve_b))
        } else if ct_eq_32(sell_asset, &self.asset_b) && ct_eq_32(buy_asset, &self.asset_a) {
            Some((false, self.reserve_b, self.reserve_a))
        } else {
            None
        }
    }
}

impl ExternalLiquidityVenue for SimulatedSolanaAmmVenue {
    fn venue_id(&self) -> &str {
        &self.venue_id
    }

    fn venue_kind(&self) -> ExternalVenueKind {
        ExternalVenueKind::SolanaAmm
    }

    fn chain(&self) -> ChainDomain {
        self.chain
    }

    fn max_sell_capacity(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> u64 {
        self.pair_reserves(sell_asset, buy_asset)
            .map(|(_, r_in, _)| r_in / 2)
            .unwrap_or(0)
    }

    fn quote(
        &self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        _now_slot: u64,
    ) -> Result<ExternalVenueQuote, DreggFiRouterError> {
        let Some((_, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "SimulatedSolanaAmmVenue pair mismatch".into(),
            ));
        };
        let (buy_out, fee_paid) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        Ok(ExternalVenueQuote {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::SolanaAmm,
            chain: self.chain,
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_out,
            fee_paid,
            max_sell_capacity: r_in / 2,
        })
    }

    fn execute_fill(
        &mut self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        min_buy_out: u64,
        now_slot: u64,
        pool_root: &[u8; 32],
        terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let Some((a_to_b, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "SimulatedSolanaAmmVenue pair mismatch".into(),
            ));
        };
        if *pool_root == [0u8; 32] {
            return Err(DreggFiRouterError::VenueRejected(
                "SimulatedSolanaAmmVenue requires non-zero pool_root".into(),
            ));
        }
        let (buy_out, _) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        if buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        // Precompute new reserves atomically BEFORE mutating self.
        let (next_a, next_b) = if a_to_b {
            (
                self.reserve_a.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?,
                self.reserve_b
                    .checked_sub(buy_out)
                    .ok_or(Pool5Error::InsufficientVaultFunds)?,
            )
        } else {
            (
                self.reserve_a
                    .checked_sub(buy_out)
                    .ok_or(Pool5Error::InsufficientVaultFunds)?,
                self.reserve_b.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?,
            )
        };

        // Synthesize and verify the Solana SIMD-0385 v1 atomic flash-fill bundle fits 4,096 B,
        // preserving exact pool_root, predicate/linked-context digests, real PDAs, and decimals.
        let r_bus = draw_os_bytes::<32>()?;
        let bus_words = coreceipt_fill_bus_words_80b(sell_asset, buy_asset, sell_amount, min_buy_out);
        let c_bus = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_words, &r_bus)
            .ok_or_else(|| DreggFiRouterError::VenueRejected("C_bus computation failed".into()))?;

        let mut tx_terms = *terms;
        tx_terms.sell_mint = *sell_asset;
        tx_terms.buy_mint = *buy_asset;
        let (sell_decimals, buy_decimals) = if a_to_b {
            (self.asset_a_decimals, self.asset_b_decimals)
        } else {
            (self.asset_b_decimals, self.asset_a_decimals)
        };
        let begin_args = FlashBeginCoReceiptFillArgs {
            pool_root: *pool_root,
            nullifier: *nullifier,
            terms: tx_terms,
            rem_sell_before: sell_amount,
            sold_amount: sell_amount,
            buy_delivered: buy_out,
            buy_proceeds_cm: *buy_proceeds_cm,
            remainder_cm: *remainder_cm,
            bus_port_commit: c_bus,
            sell_decimals,
            mmr_link: None,
        };
        let settle_args = FlashSettleCoReceiptFillArgs {
            buy_delivered: buy_out,
            buy_decimals,
        };
        let tok_prog = crate::token_2022_program_address();
        let ata_prog = Address::new_from_array([
            0x8c, 0x97, 0x25, 0x8f, 0x4e, 0x24, 0x89, 0xf1, 0xbb, 0x3d, 0x10, 0x29, 0x14, 0x8e,
            0x0d, 0x83, 0x0b, 0x5a, 0x13, 0x99, 0xda, 0xff, 0x10, 0x84, 0x04, 0x8e, 0x7b, 0xd8,
            0xdb, 0xe9, 0xf8, 0x59,
        ]); // Associated Token Account Program (`ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL`)
        let (solver_sell_tok, _) = Address::find_program_address(
            &[self.solver_pubkey.as_ref(), tok_prog.as_ref(), sell_asset],
            &ata_prog,
        );
        let (solver_buy_tok, _) = Address::find_program_address(
            &[self.solver_pubkey.as_ref(), tok_prog.as_ref(), buy_asset],
            &ata_prog,
        );
        let stage_salt = tshake32(&[b"SOL_STAGE_SALT", nullifier, &now_slot.to_le_bytes()]);
        let stage_pda = crate::pool_tab::zk_stage_pda(&self.verifier_program, &self.solver_pubkey, &stage_salt);
        let sell_spl = (*sell_asset != dreggference_wire::protocol::NATIVE_SOL_MINT)
            .then_some((&solver_sell_tok, &tok_prog));
        let buy_spl = (*buy_asset != dreggference_wire::protocol::NATIVE_SOL_MINT)
            .then_some((&solver_buy_tok, &tok_prog));
        let ixs = build_atomic_flash_fill_instructions(
            &self.program_id,
            &self.solver_pubkey,
            &self.verifier_program,
            &stage_pda,
            &self.pool_id,
            &begin_args,
            None,
            sell_spl,
            Vec::new(),
            &settle_args,
            buy_spl,
        )
        .ok_or_else(|| DreggFiRouterError::VenueRejected("failed to build Solana flash-fill ixs".into()))?;
        let v1_msg = solana_message::v1::Message::try_compile_with_config(
            &self.solver_pubkey,
            &ixs,
            solana_message::Hash::default(),
            solana_message::v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000),
        )
        .map_err(|e| DreggFiRouterError::VenueRejected(format!("Solana v1 tx compile: {e}")))?;
        let serialized_tx_bytes = 64 + solana_message::VersionedMessage::V1(v1_msg).serialize().len();
        if serialized_tx_bytes > solana_message::v1::MAX_TRANSACTION_SIZE {
            return Err(DreggFiRouterError::VenueRejected(
                "Solana flash-fill bundle exceeds 4,096 B v1 tx ceiling".into(),
            ));
        }

        self.reserve_a = next_a;
        self.reserve_b = next_b;

        Ok(ExternalVenueExecution {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::SolanaAmm,
            chain: self.chain,
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_delivered: buy_out,
            settlement_digest: c_bus,
            bus_commit48: None,
            solana_v1_tx_bytes: Some(serialized_tx_bytes),
            evidence: VenueEvidence::SimulatedForTesting {
                label: "simulated-solana-amm",
            },
        })
    }

    fn reserves(&self) -> BTreeMap<[u8; 32], u64> {
        let mut m = BTreeMap::new();
        m.insert(self.asset_a, self.reserve_a);
        m.insert(self.asset_b, self.reserve_b);
        m
    }
}

/// **Test-only simulated** constant-product EVM vault venue.
///
/// Tracks an in-memory EVM reserve pair and computes deterministic `keccak256` settlement digests
/// without submitting or observing an EVM transaction. Always returns
/// [`VenueEvidence::SimulatedForTesting`], rejected unless the coordinator runs in `SimulationMode`.
#[derive(Clone)]
pub struct SimulatedEvmVaultVenue {
    pub venue_id: String,
    pub chain_id: u64,
    pub vault_address: [u8; 20],
    pub pool_id: [u8; 32],
    pub pool_address: [u8; 20],
    pub asset_a: [u8; 32],
    pub asset_b: [u8; 32],
    pub reserve_a: u64,
    pub reserve_b: u64,
    pub fee_bps: u16,
}

impl SimulatedEvmVaultVenue {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        venue_id: impl Into<String>,
        chain_id: u64,
        vault_address: [u8; 20],
        pool_id: [u8; 32],
        pool_address: [u8; 20],
        asset_a: [u8; 32],
        asset_b: [u8; 32],
        reserve_a: u64,
        reserve_b: u64,
        fee_bps: u16,
    ) -> Result<Self, DreggFiRouterError> {
        if chain_id == 0
            || ct_eq_32(&asset_a, &asset_b)
            || reserve_a == 0
            || reserve_b == 0
            || fee_bps >= 10_000
        {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid SimulatedEvmVaultVenue parameters",
            ));
        }
        Ok(Self {
            venue_id: venue_id.into(),
            chain_id,
            vault_address,
            pool_id,
            pool_address,
            asset_a,
            asset_b,
            reserve_a,
            reserve_b,
            fee_bps,
        })
    }

    fn pair_reserves(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> Option<(bool, u64, u64)> {
        if ct_eq_32(sell_asset, &self.asset_a) && ct_eq_32(buy_asset, &self.asset_b) {
            Some((true, self.reserve_a, self.reserve_b))
        } else if ct_eq_32(sell_asset, &self.asset_b) && ct_eq_32(buy_asset, &self.asset_a) {
            Some((false, self.reserve_b, self.reserve_a))
        } else {
            None
        }
    }

    /// Deterministic EVM vault settlement digest binding chain, vault, pool, nullifier, proceeds,
    /// and amounts under `keccak256`.
    pub fn settlement_digest(
        &self,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        sell_amount: u64,
        buy_out: u64,
    ) -> [u8; 32] {
        let mut buf = Vec::with_capacity(DOMAIN_EVM_SETTLE.len() + 8 + 20 + 20 + 32 + 32 + 16);
        buf.extend_from_slice(DOMAIN_EVM_SETTLE);
        buf.extend_from_slice(&self.chain_id.to_le_bytes());
        buf.extend_from_slice(&self.vault_address);
        buf.extend_from_slice(&self.pool_address);
        buf.extend_from_slice(nullifier);
        buf.extend_from_slice(buy_proceeds_cm);
        buf.extend_from_slice(&sell_amount.to_le_bytes());
        buf.extend_from_slice(&buy_out.to_le_bytes());
        keccak256_hash(&buf)
    }
}

impl ExternalLiquidityVenue for SimulatedEvmVaultVenue {
    fn venue_id(&self) -> &str {
        &self.venue_id
    }

    fn venue_kind(&self) -> ExternalVenueKind {
        ExternalVenueKind::EvmAmm
    }

    fn chain(&self) -> ChainDomain {
        ChainDomain::Evm {
            chain_id: self.chain_id,
            vault_address: self.vault_address,
            pool_id: self.pool_id,
        }
    }

    fn max_sell_capacity(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> u64 {
        self.pair_reserves(sell_asset, buy_asset)
            .map(|(_, r_in, _)| r_in / 2)
            .unwrap_or(0)
    }

    fn quote(
        &self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        _now_slot: u64,
    ) -> Result<ExternalVenueQuote, DreggFiRouterError> {
        let Some((_, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "SimulatedEvmVaultVenue pair mismatch".into(),
            ));
        };
        let (buy_out, fee_paid) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        Ok(ExternalVenueQuote {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::EvmAmm,
            chain: self.chain(),
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_out,
            fee_paid,
            max_sell_capacity: r_in / 2,
        })
    }

    fn execute_fill(
        &mut self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        min_buy_out: u64,
        _now_slot: u64,
        _pool_root: &[u8; 32],
        _terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        _remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let Some((a_to_b, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "SimulatedEvmVaultVenue pair mismatch".into(),
            ));
        };
        let (buy_out, _) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        if buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        let (next_a, next_b) = if a_to_b {
            (
                self.reserve_a.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?,
                self.reserve_b
                    .checked_sub(buy_out)
                    .ok_or(Pool5Error::InsufficientVaultFunds)?,
            )
        } else {
            (
                self.reserve_a
                    .checked_sub(buy_out)
                    .ok_or(Pool5Error::InsufficientVaultFunds)?,
                self.reserve_b.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?,
            )
        };
        self.reserve_a = next_a;
        self.reserve_b = next_b;
        let digest = self.settlement_digest(nullifier, buy_proceeds_cm, sell_amount, buy_out);
        Ok(ExternalVenueExecution {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::EvmAmm,
            chain: self.chain(),
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_delivered: buy_out,
            settlement_digest: digest,
            bus_commit48: None,
            solana_v1_tx_bytes: None,
            evidence: VenueEvidence::SimulatedForTesting {
                label: "simulated-evm-vault",
            },
        })
    }

    fn reserves(&self) -> BTreeMap<[u8; 32], u64> {
        let mut m = BTreeMap::new();
        m.insert(self.asset_a, self.reserve_a);
        m.insert(self.asset_b, self.reserve_b);
        m
    }
}

/// Cryptographically attested `pqtlsn/statement` v1 fiat/OTC liquidity quote endorsed by a
/// general `(t, N)` post-quantum notary committee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnAttestedOtcQuote {
    pub wire_statement: PqTlsnWireStatement,
    pub endorsements: Vec<PqTlsnSeatEndorsement>,
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub rate_num: u64,
    pub rate_den: u64,
    pub max_sell_amount: u64,
    pub bus_salt: [u8; 32],
}

impl PqTlsnAttestedOtcQuote {
    /// Canonical `32 B` `context` commitment bound inside [`PqTlsnWireStatement::context`] so an
    /// attested HTTPS/OTC quote cannot be spliced onto a different asset pair, rate, or cap.
    pub fn quote_context_digest(
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        rate_num: u64,
        rate_den: u64,
        max_sell_amount: u64,
    ) -> [u8; 32] {
        tshake32(&[
            b"DREGGFI/PQTLSN-OTC-QUOTE/v1",
            sell_asset,
            buy_asset,
            &rate_num.to_le_bytes(),
            &rate_den.to_le_bytes(),
            &max_sell_amount.to_le_bytes(),
        ])
    }
}

/// External fiat / OTC liquidity adapter verifying `(t, N)` post-quantum `pqtlsn/statement` v1
/// notary-committee attestations, refusing classical TLS downgrades, and pinning `DRGLINK/BUS/v1`.
#[derive(Clone)]
pub struct PqTlsnOtcAdapter {
    pub venue_id: String,
    pub committee: PqTlsnCommittee,
    pub group_policy: PqGroupPolicy,
    pub expected_server_id: [u8; 32],
    pub expected_template: [u8; 32],
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    pub active_quote: PqTlsnAttestedOtcQuote,
    pub remaining_quote_sell: u64,
    inventory: BTreeMap<[u8; 32], u64>,
    executed_ids: HashSet<[u8; 32]>,
}

struct VerifiedOtcCommitments {
    c_bus32: [u8; 32],
    commit48: [u8; 48],
    stmt_digest: [u8; 32],
}

impl PqTlsnOtcAdapter {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        venue_id: impl Into<String>,
        committee: PqTlsnCommittee,
        group_policy: PqGroupPolicy,
        expected_server_id: [u8; 32],
        expected_template: [u8; 32],
        min_timestamp: u64,
        max_timestamp: u64,
        active_quote: PqTlsnAttestedOtcQuote,
        initial_inventory: BTreeMap<[u8; 32], u64>,
    ) -> Result<Self, DreggFiRouterError> {
        if active_quote.rate_num == 0 || active_quote.rate_den == 0 || active_quote.max_sell_amount == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "PqTlsnOtcAdapter quote requires positive rate and capacity",
            ));
        }
        let remaining_quote_sell = active_quote.max_sell_amount;
        let adapter = Self {
            venue_id: venue_id.into(),
            committee,
            group_policy,
            expected_server_id,
            expected_template,
            min_timestamp,
            max_timestamp,
            active_quote,
            remaining_quote_sell,
            inventory: initial_inventory,
            executed_ids: HashSet::new(),
        };
        adapter.verify_quote_attestation(&adapter.active_quote)?;
        Ok(adapter)
    }

    /// Cryptographically verify a `pqtlsn/statement` v1 OTC quote against `self.committee`,
    /// `self.group_policy` (refusing classical TLS downgrades), freshness window, context binding,
    /// and every seat's PQ signature (`ML-DSA-87`, `ML-DSA-44`, or `JortsEv80`).
    /// Returns `(pool5_c_bus32, spine_commit48)`.
    pub fn verify_quote_attestation(
        &self,
        quote: &PqTlsnAttestedOtcQuote,
    ) -> Result<([u8; 32], [u8; 48]), DreggFiRouterError> {
        let verified = self.verify_quote_commitments(quote)?;
        Ok((verified.c_bus32, verified.commit48))
    }

    fn verify_quote_commitments(
        &self,
        quote: &PqTlsnAttestedOtcQuote,
    ) -> Result<VerifiedOtcCommitments, DreggFiRouterError> {
        self.group_policy
            .admits(quote.wire_statement.group)
            .map_err(|e| DreggFiRouterError::ZkTls(format!("{e:?}")))?;

        let encoded = quote.wire_statement.to_bytes();
        PqTlsnWireStatement::from_bytes(&encoded)
            .map_err(|e| DreggFiRouterError::ZkTls(format!("malformed pqtlsn/statement: {e:?}")))?;

        if !ct_eq_32(&quote.wire_statement.server_id, &self.expected_server_id) {
            return Err(DreggFiRouterError::ZkTls("pqtlsn server_id mismatch".into()));
        }
        if !ct_eq_32(&quote.wire_statement.template, &self.expected_template) {
            return Err(DreggFiRouterError::ZkTls("pqtlsn template mismatch".into()));
        }
        if quote.wire_statement.time_unix < self.min_timestamp
            || quote.wire_statement.time_unix > self.max_timestamp
        {
            return Err(DreggFiRouterError::ZkTls(
                "pqtlsn quote timestamp outside freshness window".into(),
            ));
        }
        let expected_ctx = PqTlsnAttestedOtcQuote::quote_context_digest(
            &quote.sell_asset,
            &quote.buy_asset,
            quote.rate_num,
            quote.rate_den,
            quote.max_sell_amount,
        );
        if !ct_eq_32(&quote.wire_statement.context, &expected_ctx) {
            return Err(DreggFiRouterError::ZkTls(
                "pqtlsn statement context does not match OTC quote parameters".into(),
            ));
        }
        if quote.endorsements.len() < self.committee.threshold() {
            return Err(DreggFiRouterError::ZkTls(
                "pqtlsn endorsements below (t, N) committee threshold".into(),
            ));
        }
        let stmt_digest = quote.wire_statement.digest();
        let seats = self.committee.seats();
        let mut prev_seat: Option<usize> = None;
        for e in &quote.endorsements {
            if prev_seat.is_some_and(|p| e.seat <= p) {
                return Err(DreggFiRouterError::ZkTls(
                    "pqtlsn endorsements must have strictly ascending distinct seats".into(),
                ));
            }
            prev_seat = Some(e.seat);
            let Some(pin_seat) = seats.get(e.seat) else {
                return Err(DreggFiRouterError::ZkTls(
                    "pqtlsn seat index out of committee range".into(),
                ));
            };
            if pin_seat.scheme != e.scheme
                || e.public_key.len() != e.scheme.public_key_len()
                || e.signature.len() != e.scheme.signature_len()
                || pq_seat_key_hash(e.scheme, &e.public_key) != pin_seat.key_hash
            {
                return Err(DreggFiRouterError::ZkTls(
                    "pqtlsn seat key or scheme does not match committee pin".into(),
                ));
            }
            let sig_ok = match e.scheme {
                PqSeatScheme::MlDsa87 => quote
                    .wire_statement
                    .verify_mldsa87(&e.public_key, &e.signature),
                PqSeatScheme::MlDsa44 => dreggference_wire::mldsa44::mldsa44_verify(
                    &e.public_key,
                    &encoded,
                    PQTLSN_STATEMENT_MLDSA_CONTEXT,
                    &e.signature,
                ),
                PqSeatScheme::JortsEv80 { height } => {
                    let pk: &[u8; JORTS_EV80_PK_LEN] = e
                        .public_key
                        .as_slice()
                        .try_into()
                        .map_err(|_| DreggFiRouterError::ZkTls("invalid JortsEv80 pk".into()))?;
                    jorts_ev80_verify(pk, usize::from(height), &stmt_digest, &e.signature).is_some()
                }
            };
            if !sig_ok {
                return Err(DreggFiRouterError::ZkTls(format!(
                    "pqtlsn seat {} signature verification failed",
                    e.seat
                )));
            }
        }
        let c_bus32 = bus_port_commitment(SCHEMA_PQTLSN_ORACLE_V1, &stmt_digest, &quote.bus_salt)
            .ok_or_else(|| {
                DreggFiRouterError::ZkTls("pqtlsn bus_salt must be non-zero".into())
            })?;
        let commit48 = pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &quote.wire_statement.to_bytes());
        Ok(VerifiedOtcCommitments {
            c_bus32,
            commit48,
            stmt_digest,
        })
    }

    // Quote and evidence derive from the same authenticated snapshot. Never
    // cache across calls, since both the inventory and quote can change.
    fn verified_quote(
        &self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
    ) -> Result<(ExternalVenueQuote, VerifiedOtcCommitments), DreggFiRouterError> {
        let commitments = self.verify_quote_commitments(&self.active_quote)?;
        if !ct_eq_32(sell_asset, &self.active_quote.sell_asset)
            || !ct_eq_32(buy_asset, &self.active_quote.buy_asset)
        {
            return Err(DreggFiRouterError::VenueRejected(
                "PqTlsnOtcAdapter quote asset mismatch".into(),
            ));
        }
        if sell_amount == 0 || sell_amount > self.remaining_quote_sell {
            return Err(DreggFiRouterError::VenueRejected(
                "PqTlsnOtcAdapter quote capacity exceeded".into(),
            ));
        }
        let buy_u128 = (u128::from(sell_amount) * u128::from(self.active_quote.rate_num))
            / u128::from(self.active_quote.rate_den);
        let buy_out = u64::try_from(buy_u128).map_err(|_| Pool5Error::Overflow)?;
        let avail_buy = self.inventory.get(buy_asset).copied().unwrap_or(0);
        if buy_out == 0 || buy_out > avail_buy {
            return Err(DreggFiRouterError::VenueRejected(
                "PqTlsnOtcAdapter insufficient buy-asset inventory".into(),
            ));
        }
        let quote = ExternalVenueQuote {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::PqTlsnOtc,
            chain: self.chain(),
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_out,
            fee_paid: 0,
            max_sell_capacity: self.max_sell_capacity(sell_asset, buy_asset),
        };
        Ok((quote, commitments))
    }
}

impl ExternalLiquidityVenue for PqTlsnOtcAdapter {
    fn venue_id(&self) -> &str {
        &self.venue_id
    }

    fn venue_kind(&self) -> ExternalVenueKind {
        ExternalVenueKind::PqTlsnOtc
    }

    fn chain(&self) -> ChainDomain {
        ChainDomain::OffchainPqTlsn {
            committee_digest: pqtlsn_committee_scope_digest(&self.committee),
            server_id: self.expected_server_id,
        }
    }

    fn max_sell_capacity(&self, sell_asset: &[u8; 32], buy_asset: &[u8; 32]) -> u64 {
        if !ct_eq_32(sell_asset, &self.active_quote.sell_asset)
            || !ct_eq_32(buy_asset, &self.active_quote.buy_asset)
        {
            return 0;
        }
        let avail_buy = self.inventory.get(buy_asset).copied().unwrap_or(0);
        let max_by_inv = (u128::from(avail_buy) * u128::from(self.active_quote.rate_den))
            / u128::from(self.active_quote.rate_num);
        self.remaining_quote_sell
            .min(u64::try_from(max_by_inv).unwrap_or(u64::MAX))
    }

    fn quote(
        &self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        _now_slot: u64,
    ) -> Result<ExternalVenueQuote, DreggFiRouterError> {
        self.verified_quote(sell_asset, buy_asset, sell_amount)
            .map(|(quote, _)| quote)
    }

    fn execute_fill(
        &mut self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        min_buy_out: u64,
        now_slot: u64,
        pool_root: &[u8; 32],
        terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let (q, commitments) = self.verified_quote(sell_asset, buy_asset, sell_amount)?;
        let VerifiedOtcCommitments {
            c_bus32,
            commit48,
            stmt_digest,
        } = commitments;
        if q.buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        // Uniquely bind this OTC execution receipt to `(order_id, nullifier, buy_proceeds_cm,
        // remainder_cm, now_slot, pool_root, amounts, statement_digest)` so one quote attestation
        // can never be replayed as a duplicate execution receipt.
        let order_id = terms.app_tag();
        let execution_id = tshake32(&[
            b"DREGGFI/PQTLSN-OTC-EXEC/v2",
            self.venue_id.as_bytes(),
            &q.chain.pool_scope(),
            pool_root,
            &order_id,
            nullifier,
            sell_asset,
            buy_asset,
            &sell_amount.to_le_bytes(),
            &q.buy_out.to_le_bytes(),
            buy_proceeds_cm,
            remainder_cm,
            &now_slot.to_le_bytes(),
            &c_bus32,
            &stmt_digest,
        ]);
        if self.executed_ids.contains(&execution_id) {
            return Err(DreggFiRouterError::TamperDetected(
                "duplicate PqTlsnOtcAdapter execution_id rejected".into(),
            ));
        }

        // Precompute every state update atomically BEFORE mutating self.
        let next_remaining = self
            .remaining_quote_sell
            .checked_sub(sell_amount)
            .ok_or_else(|| DreggFiRouterError::VenueRejected("quote capacity underflow".into()))?;
        let next_sell_bal = self
            .inventory
            .get(sell_asset)
            .copied()
            .unwrap_or(0)
            .checked_add(sell_amount)
            .ok_or(Pool5Error::Overflow)?;
        let next_buy_bal = self
            .inventory
            .get(buy_asset)
            .copied()
            .unwrap_or(0)
            .checked_sub(q.buy_out)
            .ok_or(Pool5Error::InsufficientVaultFunds)?;

        self.remaining_quote_sell = next_remaining;
        self.inventory.insert(*sell_asset, next_sell_bal);
        self.inventory.insert(*buy_asset, next_buy_bal);
        self.executed_ids.insert(execution_id);

        Ok(ExternalVenueExecution {
            venue_id: q.venue_id,
            venue_kind: ExternalVenueKind::PqTlsnOtc,
            chain: q.chain,
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_delivered: q.buy_out,
            settlement_digest: execution_id,
            bus_commit48: Some(commit48),
            solana_v1_tx_bytes: None,
            evidence: VenueEvidence::AttestedPqTlsnOtc {
                execution_id,
                statement_digest: stmt_digest,
                commit48,
            },
        })
    }

    fn reserves(&self) -> BTreeMap<[u8; 32], u64> {
        self.inventory.clone()
    }
}

// =================================================================================================
// 5. 1-Tap FaceID-PRF Client Wallet, `DRGDISC2` Sublinear FMD Sync & Gasless Interchain Relayer
// =================================================================================================

/// Public shareable post-quantum wallet descriptor derived from [`DreggFiClientWallet`].
/// Contains ZERO secret keys (`sk_spend`, `nk_view`, `dk_mlkem1024` stay inside zeroizing memory).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalletPublicDescriptor {
    pub pk_prf: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub owner_root: [u8; 32],
    pub dir_id: [u8; 32],
    pub ek_1024: [u8; MLKEM1024_EK_BYTES],
}

impl WalletPublicDescriptor {
    /// Validate FIPS 203 `ek_1024`, `dir_id`, and two-branch `owner_root` consistency.
    pub fn verify(&self) -> Result<(), DreggFiRouterError> {
        let entry = PrfDirectoryEntry {
            dir_id: self.dir_id,
            pk_prf: self.pk_prf,
            ek_1024: self.ek_1024,
        };
        entry
            .verify()
            .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
        let expected_owner =
            panzk_passkey::prf_custody::compute_owner_root(&self.pk_prf, &self.guardian_policy_root);
        if !ct_eq_32(&expected_owner, &self.owner_root) {
            return Err(DreggFiRouterError::Passkey(
                "WalletPublicDescriptor owner_root mismatch".into(),
            ));
        }
        Ok(())
    }
}

/// Seal a standard JoinSplit output before an append position exists.
/// Call once per output. Bind the ordered framed pair with
/// [`dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash`].
pub fn seal_dreggfi_joinsplit_memo(
    recipient: &WalletPublicDescriptor,
    pool_scope: &[u8; 32],
    notes: &[DrgPool5Note; 2],
    tree: u8,
    slot: u8,
) -> Result<Vec<u8>, DreggFiRouterError> {
    use dreggference_wire::pool5_discovery::{frame_v3, v3_plaintext};

    recipient.verify()?;
    let pt = v3_plaintext(pool_scope, notes, tree, slot)
        .ok_or_else(|| DreggFiRouterError::Passkey("invalid JoinSplit discovery context".into()))?;
    if !ct_eq_32(&recipient.owner_root, &notes[slot as usize].owner_root) {
        return Err(DreggFiRouterError::Passkey("JoinSplit recipient mismatch".into()));
    }
    let env = seal_note_discovery(&recipient.ek_1024, &recipient.dir_id, &pt)
        .and_then(|env| env.encode())
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
    frame_v3(&env, tree, slot)
        .ok_or_else(|| DreggFiRouterError::Passkey("invalid JoinSplit discovery frame".into()))
}

/// Encode `DRGPM5\x02\0 || pool_scope(32) || note_preimage(135) || leaf_idx(8 LE) || app_metadata`
/// and seal it into a fixed `2,126 B` (`512 B`-bucket-padded) `DRGDISC2` FIPS 203 `ML-KEM-1024`
/// discovery envelope using fresh OS `/dev/urandom` encapsulation entropy.
///
/// Binding `pool_scope` inside the authenticated plaintext prevents cross-chain memo replay (`#16`).
pub fn seal_dreggfi_discovery_memo(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
    pool_scope: &[u8; 32],
    note: &DrgPool5Note,
    leaf_idx: u64,
    app_metadata: &[u8],
) -> Result<Vec<u8>, DreggFiRouterError> {
    let total = DREGGFI_MEMO_FIXED_LEN + app_metadata.len();
    if total > MAX_NOTE_DISCOVERY_PLAINTEXT {
        return Err(DreggFiRouterError::Passkey(
            "DRGDISC2 memo plaintext exceeds max length".into(),
        ));
    }
    let mut pt = Zeroizing::new(Vec::with_capacity(total));
    pt.extend_from_slice(DREGGFI_MEMO_MAGIC);
    pt.extend_from_slice(pool_scope);
    pt.extend_from_slice(&note.preimage());
    pt.extend_from_slice(&leaf_idx.to_le_bytes());
    pt.extend_from_slice(app_metadata);
    let env = seal_note_discovery(recipient_ek_1024, recipient_dir_id, &pt)
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
    env.encode()
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))
}

/// Seal a pool-scope-bound `DRGDISC2` discovery envelope mixing caller/host entropy with OS CSPRNG.
pub fn seal_dreggfi_discovery_memo_with_seed(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
    pool_scope: &[u8; 32],
    note: &DrgPool5Note,
    leaf_idx: u64,
    app_metadata: &[u8],
    encaps_seed: &[u8; 32],
) -> Result<Vec<u8>, DreggFiRouterError> {
    let total = DREGGFI_MEMO_FIXED_LEN + app_metadata.len();
    if total > MAX_NOTE_DISCOVERY_PLAINTEXT {
        return Err(DreggFiRouterError::Passkey(
            "DRGDISC2 memo plaintext exceeds max length".into(),
        ));
    }
    let mut pt = Zeroizing::new(Vec::with_capacity(total));
    pt.extend_from_slice(DREGGFI_MEMO_MAGIC);
    pt.extend_from_slice(pool_scope);
    pt.extend_from_slice(&note.preimage());
    pt.extend_from_slice(&leaf_idx.to_le_bytes());
    pt.extend_from_slice(app_metadata);
    let env = seal_note_discovery_with_host_entropy(recipient_ek_1024, recipient_dir_id, &pt, encaps_seed)
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
    env.encode()
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))
}

/// Generate a realistic `2,126 B` foreign decoy `DRGDISC2` wire envelope (indistinguishable from
/// an honest foreign recipient's `ML-KEM-1024` + keyed-MAC envelope under OS `/dev/urandom`).
pub fn generate_foreign_decoy_envelope(rng: &mut XofRng) -> Vec<u8> {
    let mut raw = vec![0u8; NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES];
    raw[0..8].copy_from_slice(NOTE_DISCOVERY_MAGIC);
    rng.fill(&mut raw[8..10]); // ephemeral 16-bit hint_tag
    rng.fill(&mut raw[10..10 + MLKEM1024_CT_BYTES]); // 1,568 B pseudorandom ML-KEM ciphertext
    let mac_off = 10 + MLKEM1024_CT_BYTES;
    rng.fill(&mut raw[mac_off..mac_off + 32]); // 32 B MAC tag
    let len_off = mac_off + 32;
    raw[len_off..len_off + 4].copy_from_slice(&(512u32).to_le_bytes());
    rng.fill(&mut raw[len_off + 4..]); // 512 B uniform padded ciphertext
    raw
}

/// Audit a slice of serialized `DRGDISC2` envelopes for uniform `2,126 B` padding and zero
/// cleartext `dir_id` leakage. Returns `(all_standard_2126b, zero_dir_id_leaked)`.
pub fn audit_discovery_envelopes_privacy(
    dir_id: &[u8; 32],
    envelopes: &[&[u8]],
) -> (bool, bool) {
    let all_bucketed = envelopes
        .iter()
        .all(|raw| raw.len() == NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    let zero_leaked = envelopes
        .iter()
        .all(|raw| !raw.windows(32).any(|w| w == dir_id.as_slice()));
    (all_bucketed, zero_leaked)
}

/// One incoming shielded note authenticated & decrypted via `DRGDISC2` FMD wallet sync.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscoveredInterchainNote {
    pub memo_index: usize,
    pub note: DrgPool5Note,
    pub leaf_idx: u64,
    pub commitment: [u8; 32],
    pub nullifier: [u8; 32],
    pub app_metadata: Vec<u8>,
}

/// Performance and privacy metrics from a **linear `O(N)` envelope scan** with 2-byte ephemeral
/// FMD probabilistic `ML-KEM-1024` decapsulation avoidance (`~99.9985%` decapsulation skip rate),
/// pool-scope binding, `(leaf_idx, commitment)` pool inclusion checks, and duplicate suppression.
#[derive(Clone, Debug, PartialEq)]
pub struct FmdWalletSyncReport {
    /// Absolute index of the first envelope left unexamined. Only None means complete.
    pub next_memo_index: Option<usize>,
    pub total_envelopes_scanned: usize,
    pub foreign_envelopes_scanned: usize,
    pub hint_skipped: usize,
    pub hint_matched: usize,
    pub mlkem_decapsulations: usize,
    pub false_positive_hints: usize,
    /// Envelopes rejected due to cross-pool scope mismatch, missing `(leaf_idx, cm)` pool membership, or duplicate replay.
    pub rejected_scope_or_inclusion_or_dup: usize,
    /// Total `ML-KEM-1024` ciphertext bytes hashed during linear hint filtering (`O(N * 1568 B)`).
    pub total_kem_bytes_hashed: u64,
    pub discovered_notes: Vec<DiscoveredInterchainNote>,
    /// Empirical decapsulation-avoidance skip rate across foreign envelopes (theoretical `65,535 / 65,536 = 99.998474%`).
    pub foreign_skip_rate_pct: f64,
    pub theoretical_skip_rate_pct: f64,
    pub total_elapsed_us: u128,
    pub us_per_envelope: f64,
}

/// 1-Tap FaceID-PRF post-quantum client wallet (`panzk_passkey::prf_custody::FaceIdPrfCustody`).
pub struct DreggFiClientWallet {
    custody: FaceIdPrfCustody,
    guardian_policy_root: [u8; 32],
}

/// Payer view of a lease at an authenticated snapshot. Settled ticks may
/// be lower than the last voucher issued. A spent refund is never new credit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PayWordStatus {
    Open,
    Exhausted,
    Refund { ticks: u64, output: DiscoveredInterchainNote, spent: bool },
}

impl DreggFiClientWallet {
    /// Recover directly from the channel opening and ledger, even when a
    /// worker publishes an unreadable envelope. No service journal required.
    pub fn payword_status(
        &self,
        pool: &ChainShieldedPool,
        terms: &dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
        channel: &DrgPool5Note,
        channel_idx: u64,
        secret: &[u8; 32],
    ) -> Result<PayWordStatus, DreggFiRouterError> {
        if terms.payer_refund_owner_root != self.owner_root() {
            return Err(DreggFiRouterError::InvalidConfig("wrong PayWord payer"));
        }
        let scope = pool.pool_scope();
        let (_, nf) = pool.payword_opening(terms, channel, channel_idx, secret)
            .ok_or(DreggFiRouterError::InvalidConfig("wrong PayWord opening"))?;
        if !pool.is_nullifier_spent(&nf) {
            return Ok(PayWordStatus::Open);
        }
        let Some(&(leaf, memo_index)) = pool.payword_refunds.get(&nf)
            .ok_or_else(|| DreggFiRouterError::TamperDetected("missing PayWord history".into()))?
            .as_ref()
        else {
            return Ok(PayWordStatus::Exhausted);
        };
        let leaf_idx = u64::from(leaf);
        let commitment = pool.leaf_commitment(leaf_idx)
            .ok_or_else(|| DreggFiRouterError::TamperDetected("missing refund leaf".into()))?;
        let (ticks, note) = terms.recover_refund(channel, &commitment)
            .ok_or_else(|| DreggFiRouterError::TamperDetected("refund opening mismatch".into()))?;
        let nullifier = self.compute_nullifier(&commitment, leaf_idx, &scope);
        Ok(PayWordStatus::Refund {
            ticks,
            output: DiscoveredInterchainNote {
                memo_index, note, leaf_idx, commitment, nullifier, app_metadata: Vec::new(),
            },
            spent: pool.is_nullifier_spent(&nullifier),
        })
    }


    /// Derive the full post-quantum key hierarchy from a 32-byte WebAuthn `prf` hardware output.
    pub fn from_webauthn_prf(
        prf_secret: [u8; 32],
        guardian_policy: Option<&GuardianPolicy>,
    ) -> Result<Self, DreggFiRouterError> {
        let guardian_policy_root = match guardian_policy {
            Some(p) => p
                .policy_root()
                .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?,
            None => [0u8; 32],
        };
        let custody = FaceIdPrfCustody::from_prf_secret(prf_secret)
            .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
        Ok(Self {
            custody,
            guardian_policy_root,
        })
    }

    /// Generate a fresh wallet from OS `/dev/urandom` CSPRNG (representing a fresh WebAuthn PRF).
    pub fn from_os_prf(
        guardian_policy: Option<&GuardianPolicy>,
    ) -> Result<Self, DreggFiRouterError> {
        let prf_secret = draw_os_bytes::<32>()?;
        Self::from_webauthn_prf(prf_secret, guardian_policy)
    }

    pub fn owner_root(&self) -> [u8; 32] {
        self.custody.owner_root(&self.guardian_policy_root)
    }

    pub fn dir_id(&self) -> [u8; 32] {
        self.custody.dir_id()
    }

    pub fn descriptor(&self) -> WalletPublicDescriptor {
        WalletPublicDescriptor {
            pk_prf: self.custody.pk_prf(),
            guardian_policy_root: self.guardian_policy_root,
            owner_root: self.owner_root(),
            dir_id: self.custody.dir_id(),
            ek_1024: *self.custody.mlkem1024_encapsulation_key(),
        }
    }

    pub fn compute_nullifier(
        &self,
        note_cm: &[u8; 32],
        leaf_idx: u64,
        pool_scope: &[u8; 32],
    ) -> [u8; 32] {
        pool5_nullifier(self.custody.sk_spend(), note_cm, leaf_idx, pool_scope)
    }

    /// Derive unlinkable per-intent ephemeral `(fill_secret, order_nonce)` mixing `sk_spend` with
    /// fresh OS `/dev/urandom` CSPRNG entropy.
    pub fn derive_unlinkable_order_secrets(
        &self,
        intent_seq: u64,
    ) -> Result<([u8; 32], [u8; 32]), DreggFiRouterError> {
        let os_rand = draw_os_bytes::<32>()?;
        let seq_le = intent_seq.to_le_bytes();
        let mut rng = XofRng::bound(
            os_rand,
            DOMAIN_INTENT_UNLINK,
            &[self.custody.sk_spend(), &seq_le],
            &[],
        );
        let mut fill_secret = [0u8; 32];
        let mut nonce = [0u8; 32];
        rng.fill(&mut fill_secret);
        rng.fill(&mut nonce);
        if fill_secret == [0u8; 32] {
            fill_secret[0] = 1;
        }
        if nonce == [0u8; 32] {
            nonce[0] = 1;
        }
        Ok((fill_secret, nonce))
    }

    /// Recover a V3 JoinSplit pair using the authenticated append record
    /// and a trusted snapshot from the same tree. The caller must verify
    /// finality and deduplicate by (tree, leaf index) across records.
    #[allow(clippy::too_many_arguments)]
    pub fn scan_joinsplit_memos(
        &self,
        pool_scope: &[u8; 32],
        tree: u8,
        root: &[u8; 32],
        first_index: u64,
        commitments: &[[u8; 32]; 2],
        paths: [&[dreggference_wire::pool_spend::QuadStep]; 2],
        memo_hash: &[u8; 32],
        envelopes: [&[u8]; 2],
    ) -> Result<Vec<DiscoveredInterchainNote>, DreggFiRouterError> {
        let opened = dreggference_wire::pool5_discovery::open_v3_pair(
            pool_scope, tree, root, first_index, commitments, paths, memo_hash, envelopes,
            |raw| self.custody.open_note_discovery(&NoteDiscoveryEnvelope::decode(raw).ok()?).ok(),
        )
        .map_err(|e| DreggFiRouterError::Passkey(e.into()))?;
        let owner = self.owner_root();
        Ok(opened.into_iter()
            .filter(|(_, _, note)| ct_eq_32(&note.owner_root, &owner))
            .map(|(memo_index, leaf_idx, note)| {
                let commitment = commitments[memo_index];
                DiscoveredInterchainNote {
                    memo_index,
                    note,
                    leaf_idx,
                    commitment,
                    nullifier: pool5_nullifier(self.custody.sk_spend(), &commitment, leaf_idx, pool_scope),
                    app_metadata: Vec::new(),
                }
            })
            .collect())
    }

    /// Linearly scan serialized `DRGDISC2` envelopes against an authenticated [`ChainShieldedPool`],
    /// using 2-byte ephemeral blinded FMD hints (`compute_ephemeral_hint_tag`) for probabilistic
    /// `ML-KEM-1024` decapsulation avoidance (`~99.9985%` skip rate on honest foreign envelopes).
    ///
    /// Security checks enforced on every decrypted memo (`#16`, `M-18`):
    /// 1. Authenticated `DRGPM5\x02\0` `memo_pool_scope == pool.pool_scope()` (blocks cross-chain replay);
    /// 2. Exact `(leaf_idx, commitment)` pool inclusion (`pool.leaf_commitment(leaf_idx) == Some(cm)`);
    /// 3. Deduplication by envelope digest AND `(pool_scope, leaf_idx, commitment, nullifier)`.
    pub fn scan_chain_memos_fmd(
        &self,
        pool: &ChainShieldedPool,
        envelopes: &[&[u8]],
    ) -> FmdWalletSyncReport {
        self.scan_chain_memos_fmd_with_budget(pool, envelopes, usize::MAX)
    }

    /// Bounded-decapsulation variant of [`Self::scan_chain_memos_fmd`] enforcing a hard cap on
    /// `ML-KEM-1024` decapsulations per scan to bound attacker hint-grinding CPU work (`#28`).
    /// For incremental scans retain a [`Self::begin_fmd_scan`] cursor across batches.
    pub fn scan_chain_memos_fmd_with_budget(
        &self,
        pool: &ChainShieldedPool,
        envelopes: &[&[u8]],
        max_decapsulations: usize,
    ) -> FmdWalletSyncReport {
        self.begin_fmd_scan(pool, envelopes).next_batch(max_decapsulations)
    }

    /// Pin one pool and envelope sequence for a resumable scan. Envelope and note
    /// deduplication, including distinct seals of one note, span all batches.
    pub fn begin_fmd_scan<'a>(
        &'a self,
        pool: &'a ChainShieldedPool,
        envelopes: &'a [&'a [u8]],
    ) -> FmdScan<'a> {
        FmdScan {
            wallet: self,
            pool,
            envelopes,
            next: 0,
            seen_env_digests: HashSet::new(),
            seen_note_keys: HashSet::new(),
        }
    }
}

/// In-memory scan of a fixed snapshot. The pool borrow fixes the scope for all note keys.
pub struct FmdScan<'a> {
    wallet: &'a DreggFiClientWallet,
    pool: &'a ChainShieldedPool,
    envelopes: &'a [&'a [u8]],
    next: usize,
    seen_env_digests: HashSet<[u8; 32]>,
    seen_note_keys: HashSet<(u64, [u8; 32], [u8; 32])>,
}

impl FmdScan<'_> {
    /// Consume a prefix with at most this many decapsulations. A zero budget
    /// does no work. Counts cover this batch and memo indices remain absolute.
    pub fn next_batch(&mut self, max_decapsulations: usize) -> FmdWalletSyncReport {
        let started = Instant::now();
        let pool_scope = self.pool.pool_scope();
        let my_dir_id = self.wallet.custody.dir_id();
        let my_owner_root = self.wallet.owner_root();
        let mut hint_skipped = 0usize;
        let mut hint_matched = 0usize;
        let mut mlkem_decapsulations = 0usize;
        let mut false_positive_hints = 0usize;
        let mut rejected_scope_or_inclusion_or_dup = 0usize;
        let mut total_kem_bytes_hashed: u64 = 0;
        let mut discovered_notes = Vec::new();
        let start = self.next;
        for (memo_index, raw) in self.envelopes.iter().enumerate().skip(start) {
            if mlkem_decapsulations >= max_decapsulations {
                break;
            }
            self.next = memo_index + 1;
            if raw.len() < NoteDiscoveryEnvelope::HEADER_BYTES || &raw[0..8] != NOTE_DISCOVERY_MAGIC {
                hint_skipped += 1;
                continue;
            }
            let hint_tag = [raw[8], raw[9]];
            let kem_ct: &[u8; MLKEM1024_CT_BYTES] = match raw[10..10 + MLKEM1024_CT_BYTES].try_into() {
                Ok(s) => s,
                Err(_) => {
                    hint_skipped += 1;
                    continue;
                }
            };
            total_kem_bytes_hashed += MLKEM1024_CT_BYTES as u64;
            let expected_hint = compute_ephemeral_hint_tag(&my_dir_id, kem_ct);
            if ((hint_tag[0] ^ expected_hint[0]) | (hint_tag[1] ^ expected_hint[1])) != 0 {
                hint_skipped += 1;
                continue;
            }
            hint_matched += 1;
            let env_digest = tshake32(&[b"DREGGFI/MEMO-DEDUP/v1", raw]);
            if !self.seen_env_digests.insert(env_digest) {
                rejected_scope_or_inclusion_or_dup += 1;
                continue;
            }
            let Ok(env) = NoteDiscoveryEnvelope::decode(raw) else {
                false_positive_hints += 1;
                continue;
            };
            mlkem_decapsulations += 1;
            let Ok(pt) = self.wallet.custody.open_note_discovery(&env) else {
                false_positive_hints += 1;
                continue;
            };
            if pt.len() < DREGGFI_MEMO_FIXED_LEN || &pt[0..8] != DREGGFI_MEMO_MAGIC {
                false_positive_hints += 1;
                continue;
            }
            let memo_scope: &[u8; 32] = pt[8..40].try_into().unwrap();
            if !ct_eq_32(memo_scope, &pool_scope) {
                rejected_scope_or_inclusion_or_dup += 1;
                continue;
            }
            let pre: &[u8; POOL5_NOTE_PREIMAGE_LEN] =
                pt[40..40 + POOL5_NOTE_PREIMAGE_LEN].try_into().unwrap();
            let Some(note) = DrgPool5Note::from_preimage(pre) else {
                false_positive_hints += 1;
                continue;
            };
            let leaf_idx = u64::from_le_bytes(
                pt[40 + POOL5_NOTE_PREIMAGE_LEN..DREGGFI_MEMO_FIXED_LEN]
                    .try_into()
                    .unwrap(),
            );
            let app_metadata = pt[DREGGFI_MEMO_FIXED_LEN..].to_vec();
            let commitment = note.commitment();
            // Verify authenticated pool inclusion of `(leaf_idx, commitment)` before accepting!
            if self.pool.leaf_commitment(leaf_idx) != Some(commitment) {
                rejected_scope_or_inclusion_or_dup += 1;
                continue;
            }
            let nullifier = if ct_eq_32(&note.owner_root, &my_owner_root) {
                pool5_nullifier(self.wallet.custody.sk_spend(), &commitment, leaf_idx, &pool_scope)
            } else if app_metadata.len() == ShieldedCoReceiptTerms::LEN + 32 {
                let Some(terms) =
                    ShieldedCoReceiptTerms::decode(&app_metadata[..ShieldedCoReceiptTerms::LEN])
                else {
                    false_positive_hints += 1;
                    continue;
                };
                let fill_secret: [u8; 32] = app_metadata[ShieldedCoReceiptTerms::LEN..]
                    .try_into()
                    .unwrap();
                if !ct_eq_32(&terms.owner_root, &my_owner_root)
                    || !ct_eq_32(&note.app_tag, &terms.app_tag())
                    || !ct_eq_32(&note.owner_root, &terms.note_owner_root(&fill_secret))
                {
                    false_positive_hints += 1;
                    continue;
                }
                let fk = coreceipt_fill_key(&note.app_tag, &fill_secret);
                pool5_nullifier(&fk, &commitment, leaf_idx, &pool_scope)
            } else {
                false_positive_hints += 1;
                continue;
            };
            if !self.seen_note_keys.insert((leaf_idx, commitment, nullifier)) {
                rejected_scope_or_inclusion_or_dup += 1;
                continue;
            }
            discovered_notes.push(DiscoveredInterchainNote {
                memo_index,
                note,
                leaf_idx,
                commitment,
                nullifier,
                app_metadata,
            });
        }

        let total_elapsed_us = started.elapsed().as_micros();
        let total = self.next - start;
        let foreign = total.saturating_sub(discovered_notes.len());
        let foreign_skip_rate_pct = if foreign == 0 {
            100.0
        } else {
            (hint_skipped as f64) * 100.0 / (foreign as f64)
        };
        let us_per_envelope = if total == 0 {
            0.0
        } else {
            (total_elapsed_us as f64) / (total as f64)
        };

        FmdWalletSyncReport {
            next_memo_index: (self.next < self.envelopes.len()).then_some(self.next),
            total_envelopes_scanned: total,
            foreign_envelopes_scanned: foreign,
            hint_skipped,
            hint_matched,
            mlkem_decapsulations,
            false_positive_hints,
            rejected_scope_or_inclusion_or_dup,
            total_kem_bytes_hashed,
            discovered_notes,
            foreign_skip_rate_pct,
            theoretical_skip_rate_pct: (65_535.0 / 65_536.0) * 100.0,
            total_elapsed_us,
            us_per_envelope,
        }
    }
}

impl DreggFiClientWallet {
    /// Build and prove a gasless cross-chain `ShieldedCoReceipt` order submission spending one
    /// Chain A shielded note through the Lean-emitted `2-in / 2-out` `Pool5JoinSplit` circuit
    /// (real input + zero-value dummy input):
    /// - `out_note0`: the typed `ShieldedCoReceipt` order note (`terms.total_sell`),
    /// - `out_note1`: the maker's standard shielded change (`note_in.amount - total_sell - relayer_fee`),
    /// - `relayer_fee`: paid out of the vault to `relayer_pubkey`, bound in-circuit through
    ///   `relayer_recipient_binding` together with the destination pool scope and the order memo
    ///   ([`order_submission_memo_hash`]).
    ///
    /// The proof is generated locally at `tier` and self-verified against the pinned Lean VK
    /// (`pool5_joinsplit_vk(src_pool.depth())`, so the pool depth must be `2` or `12`). The witness
    /// and its trace (both holding `sk_spend`) are zeroized inside this call; the submission carries
    /// only the public statement, the relayer terms, and the proof. Returns the submission and the
    /// maker's change note.
    #[allow(clippy::too_many_arguments)]
    pub fn build_gasless_coreceipt_submission(
        &self,
        src_pool: &ChainShieldedPool,
        dst_chain: ChainDomain,
        note_in: DrgPool5Note,
        leaf_idx: u32,
        terms: ShieldedCoReceiptTerms,
        fill_secret: [u8; 32],
        recipient: WalletPublicDescriptor,
        relayer_pubkey: [u8; 32],
        relayer_fee: u64,
        tier: SolanaSecurityTier,
    ) -> Result<(GaslessCoReceiptSubmission, DrgPool5Note), DreggFiRouterError> {
        terms.validate()?;
        recipient.verify()?;
        if !ct_eq_32(&terms.receive_precommit, &recipient.owner_root) {
            return Err(DreggFiRouterError::InvalidConfig(
                "terms.receive_precommit must match recipient.owner_root",
            ));
        }
        if !ct_eq_32(&terms.owner_root, &self.owner_root()) {
            return Err(DreggFiRouterError::InvalidConfig(
                "terms.owner_root must match maker wallet owner_root",
            ));
        }
        if !ct_eq_32(&note_in.asset_id, &terms.sell_mint) {
            return Err(Pool5Error::AssetMismatch.into());
        }
        if relayer_pubkey == [0u8; 32] {
            return Err(DreggFiRouterError::InvalidConfig(
                "relayer_pubkey must be non-zero",
            ));
        }
        let depth = src_pool.depth();
        if pool5_joinsplit_vk(depth).is_none() {
            return Err(DreggFiRouterError::InvalidConfig(
                "no pinned Pool5JoinSplit VK for this pool depth (supported: 2, 12)",
            ));
        }
        let needed = terms
            .total_sell
            .checked_add(relayer_fee)
            .ok_or(Pool5Error::Overflow)?;
        let change_amt = note_in
            .amount
            .checked_sub(needed)
            .ok_or(Pool5Error::ConservationViolation)?;
        let (path0, pool_root) = src_pool
            .tree()
            .opening(leaf_idx)
            .ok_or(Pool5Error::LeafIndexOutOfRange)?;

        let order_salt = draw_os_bytes::<24>()?;
        let change_salt = draw_os_bytes::<24>()?;
        let dummy_note_salt = draw_os_bytes::<24>()?;
        let real_bus_salt = draw_os_bytes::<32>()?;
        let dummy_bus_salt = draw_os_bytes::<32>()?;

        let order_note = terms.initial_note(&fill_secret, order_salt);
        let change_note =
            DrgPool5Note::standard(terms.sell_mint, change_amt, self.owner_root(), change_salt);
        let memo_hash =
            order_submission_memo_hash(&terms.app_tag(), &order_note.commitment(), &recipient);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0u8; 32],
            relayer: relayer_pubkey,
            relayer_fee,
            public_withdraw_amount: 0,
            target_chain_scope: dst_chain.pool_scope(),
            memo_hash,
        };
        let real_input = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: *self.custody.sk_spend(),
            guardian_policy_root: self.guardian_policy_root,
            note: note_in,
            leaf_idx: u64::from(leaf_idx),
            path: path0,
            bus_salt: real_bus_salt,
        };
        let dummy_input = Pool5JoinSplitInput::dummy_with_salts(
            depth,
            *self.custody.sk_spend(),
            self.guardian_policy_root,
            terms.sell_mint,
            dummy_note_salt,
            dummy_bus_salt,
        );
        let wit = Pool5JoinSplitWitness::atomic_coreceipt_with_relayer(
            depth,
            pool_root,
            src_pool.pool_scope(),
            [real_input, dummy_input],
            &terms,
            &fill_secret,
            order_salt,
            change_note,
            relayer_terms,
        )?;
        let (public_statement, out_notes, proof) = prove_pool5_joinsplit(&wit, tier)?;
        drop(wit);
        if out_notes[0] != order_note || out_notes[1] != change_note {
            return Err(DreggFiRouterError::ConservationViolation(
                "proved joinsplit outputs diverge from the requested order/change notes".into(),
            ));
        }
        let submission = GaslessCoReceiptSubmission {
            destination_chain: dst_chain,
            public_statement,
            relayer_terms,
            proof,
            terms,
            fill_secret,
            order_note,
            recipient,
        };
        Ok((submission, change_note))
    }

    /// Build a cryptographically funded [`ShieldedNetworkIntent`] spending a real deposited
    /// source note `(note_in, leaf_idx)` in `src_pool` via a Lean-emitted `Pool5JoinSplit` ZK
    /// proof (`sk_spend` ownership, Merkle path under `src_pool.current_root()`, `pool_scope`,
    /// `nf0` nullifier, and `relayer_recipient_binding` bound to `(intent_id, src_network,
    /// dst_network, dst_asset, sell_amount, min_buy_amount, recipient, payer_sk.pk)`).
    #[allow(clippy::too_many_arguments)]
    pub fn build_funded_network_intent(
        &self,
        src_pool: &ChainShieldedPool,
        dst_pool: &ChainShieldedPool,
        src_network: impl Into<String>,
        dst_network: impl Into<String>,
        intent_id: [u8; 32],
        principal_id: PrincipalId,
        note_in: DrgPool5Note,
        leaf_idx: u32,
        sell_amount: u64,
        dst_asset: [u8; 32],
        min_buy_amount: u64,
        recipient: WalletPublicDescriptor,
        payer_sk: PqSecretKey,
        tier: SolanaSecurityTier,
    ) -> Result<(ShieldedNetworkIntent, DrgPool5Note), DreggFiRouterError> {
        let src_network = src_network.into();
        let dst_network = dst_network.into();
        recipient.verify()?;
        if sell_amount == 0 || min_buy_amount == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "ShieldedNetworkIntent requires positive sell_amount and min_buy_amount",
            ));
        }
        if !ct_eq_32(&note_in.owner_root, &self.owner_root()) {
            return Err(DreggFiRouterError::TamperDetected(
                "source note owner_root does not match wallet owner_root".into(),
            ));
        }
        if src_pool.leaf_commitment(u64::from(leaf_idx)) != Some(note_in.commitment()) {
            return Err(DreggFiRouterError::TamperDetected(
                "source note commitment not present at leaf_idx in src_pool".into(),
            ));
        }
        let depth = src_pool.depth();
        if pool5_joinsplit_vk(depth).is_none() {
            return Err(DreggFiRouterError::InvalidConfig(
                "no pinned Pool5JoinSplit VK for src_pool depth (supported: 2, 12)",
            ));
        }
        let change_amt = note_in
            .amount
            .checked_sub(sell_amount)
            .ok_or(Pool5Error::ConservationViolation)?;
        let (path0, pool_root) = src_pool
            .tree()
            .opening(leaf_idx)
            .ok_or(Pool5Error::LeafIndexOutOfRange)?;

        let change_salt = draw_os_bytes::<24>()?;
        let zero_out_salt = draw_os_bytes::<24>()?;
        let dummy_note_salt = draw_os_bytes::<24>()?;
        let real_bus_salt = draw_os_bytes::<32>()?;
        let dummy_bus_salt = draw_os_bytes::<32>()?;

        let change_note = DrgPool5Note::standard(
            note_in.asset_id,
            change_amt,
            self.owner_root(),
            change_salt,
        );
        let zero_out_note =
            DrgPool5Note::standard(note_in.asset_id, 0, self.owner_root(), zero_out_salt);
        let binding_recipient = network_intent_binding_digest(
            &intent_id,
            principal_id,
            &src_network,
            &dst_network,
            &note_in.asset_id,
            &dst_asset,
            sell_amount,
            min_buy_amount,
            &recipient,
            &payer_sk.pk,
        );
        let memo_hash = tshake32(&[
            b"DREGGFI/NET-INTENT-MEMO/v1",
            &binding_recipient,
            &note_in.commitment(),
            &u64::from(leaf_idx).to_le_bytes(),
        ]);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: binding_recipient,
            relayer: [0u8; 32],
            relayer_fee: 0,
            public_withdraw_amount: sell_amount,
            target_chain_scope: dst_pool.pool_scope(),
            memo_hash,
        };
        let real_input = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: *self.custody.sk_spend(),
            guardian_policy_root: self.guardian_policy_root,
            note: note_in,
            leaf_idx: u64::from(leaf_idx),
            path: path0,
            bus_salt: real_bus_salt,
        };
        let dummy_input = Pool5JoinSplitInput::dummy_with_salts(
            depth,
            *self.custody.sk_spend(),
            self.guardian_policy_root,
            note_in.asset_id,
            dummy_note_salt,
            dummy_bus_salt,
        );
        let wit = Pool5JoinSplitWitness {
            depth,
            pool_root,
            pool_scope: src_pool.pool_scope(),
            tx_asset_id: note_in.asset_id,
            inputs: [real_input, dummy_input],
            out_note0: change_note,
            out_note1: zero_out_note,
            relayer_terms,
        };
        let (statement, _out_notes, proof) = prove_pool5_joinsplit(&wit, tier)?;
        drop(wit);
        let funding_auth = ShieldedIntentFundingAuth::JoinSplit {
            statement,
            proof,
            depth,
            tier,
            relayer_terms,
            input_note_cm: note_in.commitment(),
            input_leaf_idx: leaf_idx,
        };
        let intent = ShieldedNetworkIntent {
            intent_id,
            principal_id,
            src_network,
            dst_network,
            src_asset: note_in.asset_id,
            dst_asset,
            sell_amount,
            min_buy_amount,
            recipient,
            payer_sk,
            funding_auth,
        };
        Ok((intent, change_note))
    }
}

/// Canonical `32 B` order memo hash bound in-circuit through
/// `Pool5JoinSplitRelayerTerms::memo_hash`: commits the order's `app_tag` (all
/// `ShieldedCoReceiptTerms`), the order note commitment, and the full recipient descriptor
/// (including the `ML-KEM-1024` key proceeds are sealed to), so an untrusted relayer cannot
/// alter any order parameter or redirect discovery of the proceeds.
pub fn order_submission_memo_hash(
    app_tag: &[u8; 32],
    order_cm: &[u8; 32],
    recipient: &WalletPublicDescriptor,
) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(b"DREGGFI/ORDER-MEMO/v2|");
    h.update(app_tag);
    h.update(order_cm);
    h.update(&recipient.pk_prf);
    h.update(&recipient.guardian_policy_root);
    h.update(&recipient.owner_root);
    h.update(&recipient.dir_id);
    h.update(&recipient.ek_1024);
    h.finalize()
}

/// Proved gasless cross-chain `ShieldedCoReceipt` submission passed from a FaceID-PRF client to
/// an untrusted [`GaslessInterchainRelayer`]: a `Pool5JoinSplit` public statement, the relayer
/// terms its `relayer_recipient_binding` commits to, and the proof. Contains ZERO `sk_spend`
/// bytes. `fill_secret` is disclosed to the relayer/solver by design (it keys remainder
/// nullifiers) and is redacted from `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct GaslessCoReceiptSubmission {
    pub destination_chain: ChainDomain,
    pub public_statement: Pool5JoinSplitPublic,
    pub relayer_terms: Pool5JoinSplitRelayerTerms,
    pub proof: ProvedSlab,
    pub terms: ShieldedCoReceiptTerms,
    pub fill_secret: [u8; 32],
    pub order_note: DrgPool5Note,
    pub recipient: WalletPublicDescriptor,
}

impl core::fmt::Debug for GaslessCoReceiptSubmission {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("GaslessCoReceiptSubmission")
            .field("destination_chain", &self.destination_chain)
            .field("public_statement", &self.public_statement)
            .field("relayer_terms", &self.relayer_terms)
            .field("proof_bytes", &self.proof.proof_bytes.len())
            .field("terms", &self.terms)
            .field("fill_secret", &"<redacted>")
            .field("order_note", &self.order_note)
            .field("recipient_owner_root", &self.recipient.owner_root)
            .finish_non_exhaustive()
    }
}

/// Active `ShieldedCoReceipt` order committed onto Chain A by a [`GaslessInterchainRelayer`].
#[derive(Clone, PartialEq, Eq)]
pub struct RelayedCoReceiptOrder {
    pub order_id: [u8; 32],
    pub source_chain: ChainDomain,
    pub destination_chain: ChainDomain,
    pub terms: ShieldedCoReceiptTerms,
    pub fill_secret: [u8; 32],
    pub active_note: DrgPool5Note,
    pub active_leaf_idx: u32,
    pub recipient: WalletPublicDescriptor,
    pub relayer_fee_paid: u64,
    pub change_leaf_idx: u32,
}

impl core::fmt::Debug for RelayedCoReceiptOrder {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("RelayedCoReceiptOrder")
            .field("order_id", &self.order_id)
            .field("source_chain", &self.source_chain)
            .field("destination_chain", &self.destination_chain)
            .field("terms", &self.terms)
            .field("fill_secret", &"<redacted>")
            .field("active_note", &self.active_note)
            .field("active_leaf_idx", &self.active_leaf_idx)
            .field("recipient_owner_root", &self.recipient.owner_root)
            .field("relayer_fee_paid", &self.relayer_fee_paid)
            .field("change_leaf_idx", &self.change_leaf_idx)
            .finish()
    }
}

/// Untrusted gasless relayer sponsoring Chain A transaction fees in exchange for the in-circuit
/// `relayer_fee` paid to its own `relayer_pubkey`. It verifies every submission's
/// `Pool5JoinSplit` proof host-side (pinned Lean VK, minimum security tier) before touching any
/// state or paying gas, and cannot redirect recipients, destination chains, or order terms.
pub struct GaslessInterchainRelayer {
    relayer_pubkey: [u8; 32],
    min_tier: SolanaSecurityTier,
    min_fee_by_asset: BTreeMap<[u8; 32], u64>,
    seen_nullifiers: HashSet<[u8; 32]>,
    earned_fees: BTreeMap<[u8; 32], u64>,
}

impl GaslessInterchainRelayer {
    /// Create a relayer paid at `relayer_pubkey` that only sponsors proofs of at least `min_tier`.
    pub fn new(
        relayer_pubkey: [u8; 32],
        min_tier: SolanaSecurityTier,
    ) -> Result<Self, DreggFiRouterError> {
        if relayer_pubkey == [0u8; 32] {
            return Err(DreggFiRouterError::InvalidConfig(
                "relayer_pubkey must be non-zero",
            ));
        }
        Ok(Self {
            relayer_pubkey,
            min_tier,
            min_fee_by_asset: BTreeMap::new(),
            seen_nullifiers: HashSet::new(),
            earned_fees: BTreeMap::new(),
        })
    }

    pub fn relayer_pubkey(&self) -> [u8; 32] {
        self.relayer_pubkey
    }

    pub fn min_tier(&self) -> SolanaSecurityTier {
        self.min_tier
    }

    pub fn set_min_fee(&mut self, asset_id: [u8; 32], min_fee: u64) {
        self.min_fee_by_asset.insert(asset_id, min_fee);
    }

    /// Total `relayer_fee` paid to this relayer in `asset_id` across accepted submissions.
    pub fn total_earned_fee(&self, asset_id: &[u8; 32]) -> u64 {
        self.earned_fees.get(asset_id).copied().unwrap_or(0)
    }

    /// Full per-asset earned relayer fee balances for end-to-end multichain conservation audits (`#21`).
    pub fn earned_fees(&self) -> &BTreeMap<[u8; 32], u64> {
        &self.earned_fees
    }

    /// Verify a [`GaslessCoReceiptSubmission`] and, only if every check passes, commit it onto
    /// `src_pool` and emit a [`RelayedCoReceiptOrder`] ready for interchain Dark CoW netting +
    /// external routing. Checks, in order and all before any mutation:
    /// 1. order terms, recipient descriptor, and `receive_precommit == recipient.owner_root`;
    /// 2. relayer terms: `relayer == self.relayer_pubkey`, `relayer_fee >= min_fee`, no public
    ///    withdrawal, `target_chain_scope == destination_chain.pool_scope()`, and `memo_hash`
    ///    recomputed from `(app_tag, order_cm, recipient)`;
    /// 3. statement consistency: pool scope, known root, fresh nullifiers, `pub_asset`, and
    ///    `cm_out0 == commit(terms.initial_note(fill_secret, salt))`;
    /// 4. the `Pool5JoinSplit` proof against the pinned Lean VK for `src_pool.depth()` at
    ///    `>= self.min_tier`, with `relayer_recipient_binding == relayer_terms.binding()`.
    pub fn accept_and_submit_order(
        &mut self,
        src_pool: &mut ChainShieldedPool,
        submission: &GaslessCoReceiptSubmission,
    ) -> Result<RelayedCoReceiptOrder, DreggFiRouterError> {
        let stmt = &submission.public_statement;
        let rt = &submission.relayer_terms;

        submission.terms.validate()?;
        submission.recipient.verify()?;
        if !ct_eq_32(
            &submission.terms.receive_precommit,
            &submission.recipient.owner_root,
        ) {
            return Err(DreggFiRouterError::RelayerRejected(
                "recipient owner_root does not match terms.receive_precommit".into(),
            ));
        }

        if !ct_eq_32(&rt.relayer, &self.relayer_pubkey) {
            return Err(DreggFiRouterError::RelayerRejected(
                "relayer_terms.relayer is not this relayer's pubkey".into(),
            ));
        }
        let min_fee = self
            .min_fee_by_asset
            .get(&submission.terms.sell_mint)
            .copied()
            .unwrap_or(0);
        if rt.relayer_fee < min_fee {
            return Err(DreggFiRouterError::RelayerRejected(
                "relayer_fee below quoted minimum relayer fee".into(),
            ));
        }
        if rt.public_withdraw_amount != 0 || rt.recipient != [0u8; 32] {
            return Err(DreggFiRouterError::RelayerRejected(
                "gasless CoReceipt orders must not carry a public withdrawal".into(),
            ));
        }
        if !ct_eq_32(
            &rt.target_chain_scope,
            &submission.destination_chain.pool_scope(),
        ) {
            return Err(DreggFiRouterError::TamperDetected(
                "relayer_terms.target_chain_scope does not match destination_chain".into(),
            ));
        }
        let expected_order = submission
            .terms
            .initial_note(&submission.fill_secret, submission.order_note.salt);
        if submission.order_note != expected_order {
            return Err(DreggFiRouterError::RelayerRejected(
                "order_note does not match ShieldedCoReceiptTerms::initial_note".into(),
            ));
        }
        let order_cm = submission.order_note.commitment();
        let expected_memo_hash = order_submission_memo_hash(
            &submission.terms.app_tag(),
            &order_cm,
            &submission.recipient,
        );
        if !ct_eq_32(&expected_memo_hash, &rt.memo_hash) {
            return Err(DreggFiRouterError::TamperDetected(
                "relayer_terms.memo_hash does not match (app_tag, order_cm, recipient)".into(),
            ));
        }

        if !ct_eq_32(&stmt.pool_scope, &src_pool.pool_scope()) {
            return Err(DreggFiRouterError::TamperDetected(
                "statement pool_scope does not match the source pool".into(),
            ));
        }
        if !src_pool.is_known_root(&stmt.pool_root) {
            return Err(Pool5Error::UnknownRoot.into());
        }
        if self.seen_nullifiers.contains(&stmt.nf0)
            || self.seen_nullifiers.contains(&stmt.nf1)
            || src_pool.is_nullifier_spent(&stmt.nf0)
            || src_pool.is_nullifier_spent(&stmt.nf1)
        {
            return Err(Pool5Error::NullifierAlreadySpent.into());
        }
        if rt.relayer_fee > 0 && !ct_eq_32(&stmt.pub_asset, &submission.terms.sell_mint) {
            return Err(DreggFiRouterError::TamperDetected(
                "statement pub_asset does not match the order's sell asset".into(),
            ));
        }
        if !ct_eq_32(&order_cm, &stmt.cm_out0) {
            return Err(DreggFiRouterError::RelayerRejected(
                "order_note commitment does not match cm_out0".into(),
            ));
        }

        verify_pool5_joinsplit(src_pool.depth(), stmt, rt, self.min_tier, &submission.proof)
            .map_err(|e| {
                DreggFiRouterError::RelayerRejected(format!(
                    "Pool5JoinSplit proof rejected: {e:?}"
                ))
            })?;

        let ([order_idx, change_idx], _) = src_pool.apply_joinsplit_transition(stmt)?;
        self.seen_nullifiers.insert(stmt.nf0);
        self.seen_nullifiers.insert(stmt.nf1);
        if rt.relayer_fee > 0 {
            let earned = self.earned_fees.entry(stmt.pub_asset).or_insert(0);
            *earned = earned.saturating_add(rt.relayer_fee);
        }

        Ok(RelayedCoReceiptOrder {
            order_id: order_cm,
            source_chain: src_pool.chain(),
            destination_chain: submission.destination_chain,
            terms: submission.terms,
            fill_secret: submission.fill_secret,
            active_note: submission.order_note,
            active_leaf_idx: order_idx,
            recipient: submission.recipient.clone(),
            relayer_fee_paid: rt.relayer_fee,
            change_leaf_idx: change_idx,
        })
    }
}

// =================================================================================================
// 6. Interchain DreggFi Coordinator & Global Multichain Conservation Auditor
// =================================================================================================

/// Full report of an interchain settlement combining Dark CoW internal netting, randomized
/// multi-venue residual routing, canonical bucketed proceeds notes, and `DRGDISC2` publication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterchainSettlementReport {
    pub dark_cow: DarkCoWBatchOutcome,
    pub residual_plan: ResidualRoutingPlan,
    pub external_executions: Vec<ExternalVenueExecution>,
    pub alice_chain_b_proceeds_notes: Vec<(u32, DrgPool5Note)>,
    pub bob_chain_a_proceeds_notes: Vec<(u32, DrgPool5Note)>,
    pub alice_total_x_sold: u64,
    pub alice_total_y_received: u64,
    pub alice_cow_x_netted: u64,
    pub alice_external_x_routed: u64,
    pub alice_remaining_unfilled_x: u64,
    pub bob_total_y_sold: u64,
    pub bob_total_x_received: u64,
}

/// Snapshot of total atomic balances per asset across all shielded pools and external venues.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultichainLedgerSnapshot {
    pub totals_by_asset: BTreeMap<[u8; 32], u128>,
}

impl MultichainLedgerSnapshot {
    /// Capture exact `u128` global asset totals across `pools` and `venues`.
    pub fn capture(
        pools: &[&ChainShieldedPool],
        venues: &[&dyn ExternalLiquidityVenue],
    ) -> Self {
        Self::capture_with_actors(pools, venues, &[])
    }

    /// Capture exact `u128` global asset totals across `pools`, `venues`, AND external actor
    /// balance maps (relayer fee accounts, public withdrawal recipients, etc., `#21`).
    pub fn capture_with_actors(
        pools: &[&ChainShieldedPool],
        venues: &[&dyn ExternalLiquidityVenue],
        extra_actor_balances: &[&BTreeMap<[u8; 32], u64>],
    ) -> Self {
        let mut totals_by_asset: BTreeMap<[u8; 32], u128> = BTreeMap::new();
        for p in pools {
            for (&asset, &bal) in p.vault_balances() {
                *totals_by_asset.entry(asset).or_insert(0) += u128::from(bal);
            }
        }
        for v in venues {
            for (asset, bal) in v.reserves() {
                *totals_by_asset.entry(asset).or_insert(0) += u128::from(bal);
            }
        }
        for actor in extra_actor_balances {
            for (&asset, &bal) in *actor {
                *totals_by_asset.entry(asset).or_insert(0) += u128::from(bal);
            }
        }
        totals_by_asset.retain(|_, v| *v != 0);
        Self { totals_by_asset }
    }
}

/// Verify exact global multichain balance conservation (`before == after` for every asset).
pub fn audit_multichain_conservation(
    before: &MultichainLedgerSnapshot,
    after: &MultichainLedgerSnapshot,
) -> Result<(), DreggFiRouterError> {
    if before.totals_by_asset != after.totals_by_asset {
        return Err(DreggFiRouterError::ConservationViolation(format!(
            "multichain asset conservation violated: before={:?} after={:?}",
            before.totals_by_asset, after.totals_by_asset
        )));
    }
    Ok(())
}

/// Execution-evidence policy for [`InterchainDreggFiCoordinator`] (`#5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoordinatorExecutionMode {
    /// Production default: reject [`VenueEvidence::SimulatedForTesting`] receipts from in-memory simulators.
    ProductionConfirmedOnly,
    /// Explicitly opt into test-only simulated venues (`SimulatedSolanaAmmVenue` / `SimulatedEvmVaultVenue`).
    SimulationMode,
}

/// Top-level Interchain DreggFi Coordinator combining [`DreggFiPrivacyPlanner`] and
/// [`InterchainCoWNetter`] over multi-chain `DRGPOOL5` pools and multi-venue external liquidity.
pub struct InterchainDreggFiCoordinator {
    pub planner: DreggFiPrivacyPlanner,
    pub netter: InterchainCoWNetter,
    pub execution_mode: CoordinatorExecutionMode,
}

impl InterchainDreggFiCoordinator {
    /// Construct a production coordinator enforcing [`CoordinatorExecutionMode::ProductionConfirmedOnly`].
    pub fn new(policy: DenominationPolicy) -> Result<Self, DreggFiRouterError> {
        Ok(Self {
            planner: DreggFiPrivacyPlanner::new(policy)?,
            netter: InterchainCoWNetter,
            execution_mode: CoordinatorExecutionMode::ProductionConfirmedOnly,
        })
    }

    /// Construct a coordinator explicitly configured in [`CoordinatorExecutionMode::SimulationMode`]
    /// so test-only simulated AMM/vault venues (`VenueEvidence::SimulatedForTesting`) are admitted.
    pub fn new_in_simulation_mode(policy: DenominationPolicy) -> Result<Self, DreggFiRouterError> {
        Ok(Self {
            planner: DreggFiPrivacyPlanner::new(policy)?,
            netter: InterchainCoWNetter,
            execution_mode: CoordinatorExecutionMode::SimulationMode,
        })
    }

    /// Mint canonical power-of-2 bucketed shielded proceeds notes (+ shielded change if any) onto
    /// `dst_pool` and publish a fixed `2,126 B` pool-scope-bound `DRGDISC2` discovery envelope for every note.
    fn mint_and_publish_bucketed_proceeds(
        &self,
        dst_pool: &mut ChainShieldedPool,
        asset_id: [u8; 32],
        total_proceeds: u64,
        recipient: &WalletPublicDescriptor,
        tag_label: &[u8],
    ) -> Result<Vec<(u32, DrgPool5Note)>, DreggFiRouterError> {
        let split = self.planner.split_into_canonical_buckets(total_proceeds)?;
        let mut notes = Vec::with_capacity(split.buckets.len() + usize::from(split.shielded_change > 0));
        for &amt in &split.buckets {
            let salt = draw_os_bytes::<24>()?;
            notes.push(DrgPool5Note::standard(asset_id, amt, recipient.owner_root, salt));
        }
        if split.shielded_change > 0 {
            let salt = draw_os_bytes::<24>()?;
            notes.push(DrgPool5Note::standard(
                asset_id,
                split.shielded_change,
                recipient.owner_root,
                salt,
            ));
        }
        let next_leaf = u64::from(dst_pool.tree().len());
        let dst_scope = dst_pool.pool_scope();
        let mut memos = Vec::with_capacity(notes.len());
        for (i, note) in notes.iter().enumerate() {
            let memo = seal_dreggfi_discovery_memo(
                &recipient.ek_1024,
                &recipient.dir_id,
                &dst_scope,
                note,
                next_leaf + (i as u64),
                tag_label,
            )?;
            memos.push(memo);
        }
        let inserted = dst_pool.settle_shielded_proceeds(&asset_id, &notes)?;
        for memo in memos {
            dst_pool.publish_memo(memo);
        }
        Ok(inserted)
    }

    /// Settle internal CoW and residual fills on private copies of both pools, both
    /// orders and every venue. Only a successful settlement publishes these copies.
    /// This covers local ledgers, not external transactions already sent to a chain.
    #[allow(clippy::too_many_arguments)]
    pub fn settle_interchain_cow_and_residual(
        &self,
        chain_a_pool: &mut ChainShieldedPool,
        chain_b_pool: &mut ChainShieldedPool,
        sell_x_order: &mut RelayedCoReceiptOrder,
        peer_sell_y_order: &mut RelayedCoReceiptOrder,
        dark_epoch: [u64; 2],
        dark_terms: DarkSettlementTerms,
        alice_limit_tick: u8,
        bob_limit_tick: u8,
        now_slot: u64,
        venues: &mut [&mut dyn ExternalLiquidityVenue],
    ) -> Result<InterchainSettlementReport, DreggFiRouterError> {
        let mut pool_a = chain_a_pool.clone();
        let mut pool_b = chain_b_pool.clone();
        let mut order_x = sell_x_order.clone();
        let mut order_y = peer_sell_y_order.clone();
        let mut staged: Vec<_> = venues.iter_mut().map(|v| v.stage()).collect();
        let mut working: Vec<_> = staged.iter_mut().map(|v| v.working()).collect();
        let report = self.settle_interchain_cow_and_residual_inner(
            &mut pool_a,
            &mut pool_b,
            &mut order_x,
            &mut order_y,
            dark_epoch,
            dark_terms,
            alice_limit_tick,
            bob_limit_tick,
            now_slot,
            &mut working,
        )?;

        *chain_a_pool = pool_a;
        *chain_b_pool = pool_b;
        *sell_x_order = order_x;
        *peer_sell_y_order = order_y;
        for venue in staged {
            venue.commit();
        }
        Ok(report)
    }

    #[allow(clippy::too_many_arguments)]
    fn settle_interchain_cow_and_residual_inner(
        &self,
        chain_a_pool: &mut ChainShieldedPool,
        chain_b_pool: &mut ChainShieldedPool,
        sell_x_order: &mut RelayedCoReceiptOrder,
        peer_sell_y_order: &mut RelayedCoReceiptOrder,
        dark_epoch: [u64; 2],
        dark_terms: DarkSettlementTerms,
        alice_limit_tick: u8,
        bob_limit_tick: u8,
        now_slot: u64,
        venues: &mut [&mut dyn ExternalLiquidityVenue],
    ) -> Result<InterchainSettlementReport, DreggFiRouterError> {
        let asset_x = sell_x_order.terms.sell_mint;
        let asset_y = sell_x_order.terms.buy_mint;
        if !ct_eq_32(&peer_sell_y_order.terms.sell_mint, &asset_y)
            || !ct_eq_32(&peer_sell_y_order.terms.buy_mint, &asset_x)
        {
            return Err(DreggFiRouterError::InvalidConfig(
                "opposing CoW order asset pair does not mirror primary order",
            ));
        }

        let original_x = sell_x_order.active_note.amount;
        let alice_lots_u64 = original_x / dark_terms.lot_size;
        let bob_limit_price = dark_terms
            .price(bob_limit_tick)
            .ok_or(DarkBatchError::PriceOverflow)?;
        if bob_limit_price == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "zero DarkSettlementTerms clearing price",
            ));
        }
        let bob_lots_u64 = peer_sell_y_order.active_note.amount / bob_limit_price;
        let alice_lots = u16::try_from(alice_lots_u64)
            .map_err(|_| DreggFiRouterError::InvalidConfig("alice lots exceed u16::MAX"))?;
        let bob_lots = u16::try_from(bob_lots_u64)
            .map_err(|_| DreggFiRouterError::InvalidConfig("bob lots exceed u16::MAX"))?;

        let alice_principal = u64::from_le_bytes(sell_x_order.order_id[0..8].try_into().unwrap());
        let bob_principal =
            u64::from_le_bytes(peer_sell_y_order.order_id[0..8].try_into().unwrap()) ^ 1;
        let dark_orders = [
            DarkCoWOrder {
                order_id: sell_x_order.order_id,
                principal_id: alice_principal,
                buy_good: false,
                limit_tick: alice_limit_tick,
                lots: alice_lots,
            },
            DarkCoWOrder {
                order_id: peer_sell_y_order.order_id,
                principal_id: bob_principal,
                buy_good: true,
                limit_tick: bob_limit_tick,
                lots: bob_lots,
            },
        ];
        let dark_cow = self.netter.clear_batch(dark_epoch, dark_terms, &dark_orders)?;

        let mut alice_chain_b_proceeds_notes = Vec::new();
        let mut bob_chain_a_proceeds_notes = Vec::new();
        let mut alice_total_x_sold: u64 = 0;
        let mut alice_total_y_received: u64 = 0;
        let mut alice_cow_x_netted: u64 = 0;
        let mut bob_total_y_sold: u64 = 0;
        let mut bob_total_x_received: u64 = 0;

        // Stage 1: Settle internally netted Dark CoW flow purely inside shielded pools.
        if dark_cow.cleared_lots > 0 {
            let alice_res = dark_cow.per_order[0];
            let bob_res = dark_cow.per_order[1];
            let netted_x = alice_res.netted_good_amount;
            let netted_y = alice_res.netted_quote_amount;
            if netted_x != bob_res.netted_good_amount || netted_y != bob_res.netted_quote_amount {
                return Err(DreggFiRouterError::ConservationViolation(
                    "Dark CoW counterparty netted flows diverged".into(),
                ));
            }

            // Partial/full fill on Alice's Chain A CoReceipt.
            let alice_app_tag = sell_x_order.terms.app_tag();
            let alice_fk = coreceipt_fill_key(&alice_app_tag, &sell_x_order.fill_secret);
            let alice_nf = pool5_nullifier(
                &alice_fk,
                &sell_x_order.active_note.commitment(),
                u64::from(sell_x_order.active_leaf_idx),
                &chain_a_pool.pool_scope(),
            );
            let alice_step = PartialFillCoReceipt::evaluate_step(
                &sell_x_order.terms,
                &sell_x_order.fill_secret,
                sell_x_order.active_note.amount,
                netted_x,
                netted_y,
                now_slot,
                &alice_nf,
            )?;

            // Partial/full fill on Bob's Chain B CoReceipt.
            let bob_app_tag = peer_sell_y_order.terms.app_tag();
            let bob_fk = coreceipt_fill_key(&bob_app_tag, &peer_sell_y_order.fill_secret);
            let bob_nf = pool5_nullifier(
                &bob_fk,
                &peer_sell_y_order.active_note.commitment(),
                u64::from(peer_sell_y_order.active_leaf_idx),
                &chain_b_pool.pool_scope(),
            );
            let bob_step = PartialFillCoReceipt::evaluate_step(
                &peer_sell_y_order.terms,
                &peer_sell_y_order.fill_secret,
                peer_sell_y_order.active_note.amount,
                netted_y,
                netted_x,
                now_slot,
                &bob_nf,
            )?;

            // Commit both nullifiers + chained remainders cleanly.
            let chain_a_root = chain_a_pool.current_root();
            let (alice_rem_idx, _) = chain_a_pool.consume_coreceipt_note(
                &chain_a_root,
                alice_nf,
                &asset_x,
                netted_x,
                alice_step.remainder_note,
            )?;
            if let (Some(rem_idx), Some(rem_note)) = (alice_rem_idx, alice_step.remainder_note) {
                sell_x_order.active_note = rem_note;
                sell_x_order.active_leaf_idx = rem_idx;
            } else {
                sell_x_order.active_note.amount = 0;
            }

            let chain_b_root = chain_b_pool.current_root();
            let (bob_rem_idx, _) = chain_b_pool.consume_coreceipt_note(
                &chain_b_root,
                bob_nf,
                &asset_y,
                netted_y,
                bob_step.remainder_note,
            )?;
            if let (Some(rem_idx), Some(rem_note)) = (bob_rem_idx, bob_step.remainder_note) {
                peer_sell_y_order.active_note = rem_note;
                peer_sell_y_order.active_leaf_idx = rem_idx;
            } else {
                peer_sell_y_order.active_note.amount = 0;
            }

            // Mint canonical power-of-2 bucketed shielded proceeds + DRGDISC2 memos!
            let alice_cow_notes = self.mint_and_publish_bucketed_proceeds(
                chain_b_pool,
                asset_y,
                netted_y,
                &sell_x_order.recipient,
                b"cow-internal",
            )?;
            let bob_cow_notes = self.mint_and_publish_bucketed_proceeds(
                chain_a_pool,
                asset_x,
                netted_x,
                &peer_sell_y_order.recipient,
                b"cow-internal",
            )?;
            alice_chain_b_proceeds_notes.extend(alice_cow_notes);
            bob_chain_a_proceeds_notes.extend(bob_cow_notes);

            alice_cow_x_netted = netted_x;
            alice_total_x_sold += netted_x;
            alice_total_y_received += netted_y;
            bob_total_y_sold += netted_y;
            bob_total_x_received += netted_x;
        }

        // Stage 2: Route strictly the unnetted residual of Alice's order across external venues.
        let residual_x = sell_x_order.active_note.amount;
        let available_venues: Vec<(usize, ExternalVenueKind, u64)> = venues
            .iter()
            .enumerate()
            .filter_map(|(idx, v)| {
                let cap = v.max_sell_capacity(&asset_x, &asset_y);
                (cap > 0).then_some((idx, v.venue_kind(), cap))
            })
            .collect();

        let residual_plan = self.planner.plan_residual_execution(
            original_x,
            alice_cow_x_netted,
            residual_x,
            sell_x_order.terms.min_lot,
            now_slot,
            &available_venues,
        )?;

        let mut external_executions = Vec::with_capacity(residual_plan.tranches.len());
        let mut alice_external_x_routed: u64 = 0;

        for tranche in &residual_plan.tranches {
            let alice_app_tag = sell_x_order.terms.app_tag();
            let alice_fk = coreceipt_fill_key(&alice_app_tag, &sell_x_order.fill_secret);
            let nf_tranche = pool5_nullifier(
                &alice_fk,
                &sell_x_order.active_note.commitment(),
                u64::from(sell_x_order.active_leaf_idx),
                &chain_a_pool.pool_scope(),
            );
            let min_buy_required = sell_x_order
                .terms
                .min_buy_for_fill(tranche.sell_amount, tranche.target_slot)?;
            // Try the privacy-planned venue first; if it errors or its quote breaches the maker's
            // Dutch-auction floor, fail over across all remaining venues and pick the best quote.
            let mut best_quote: Option<(usize, ExternalVenueQuote)> = None;
            let mut last_quote_err: Option<DreggFiRouterError> = None;
            match venues[tranche.venue_index].quote(
                &asset_x,
                &asset_y,
                tranche.sell_amount,
                tranche.target_slot,
            ) {
                Ok(q) => best_quote = Some((tranche.venue_index, q)),
                Err(e) => last_quote_err = Some(e),
            }
            if best_quote
                .as_ref()
                .map_or(true, |(_, q)| q.buy_out < min_buy_required)
            {
                for (alt_idx, alt_venue) in venues.iter().enumerate() {
                    if alt_idx == tranche.venue_index {
                        continue;
                    }
                    match alt_venue.quote(
                        &asset_x,
                        &asset_y,
                        tranche.sell_amount,
                        tranche.target_slot,
                    ) {
                        Ok(alt_q) => {
                            let better = best_quote
                                .as_ref()
                                .map_or(true, |(_, cur)| alt_q.buy_out > cur.buy_out);
                            if better {
                                best_quote = Some((alt_idx, alt_q));
                            }
                        }
                        Err(e) => last_quote_err = Some(e),
                    }
                }
            }
            let (chosen_venue, quote) = match best_quote {
                Some(found) => found,
                None => {
                    return Err(last_quote_err.unwrap_or_else(|| {
                        DreggFiRouterError::VenueRejected(
                            "no external liquidity venue quoted".into(),
                        )
                    }));
                }
            };
            let step = PartialFillCoReceipt::evaluate_step(
                &sell_x_order.terms,
                &sell_x_order.fill_secret,
                sell_x_order.active_note.amount,
                tranche.sell_amount,
                quote.buy_out,
                tranche.target_slot,
                &nf_tranche,
            )?;
            let rem_cm = step
                .remainder_note
                .map(|n| n.commitment())
                .unwrap_or([0u8; 32]);

            // Pool-before-venue ordering: debit the source shielded pool before mutating external
            // venue state, so a pool-side rejection (stale root, double-spend, insufficient vault)
            // never leaves an external venue mutated.
            let chain_a_root = chain_a_pool.current_root();
            let (rem_idx, _) = chain_a_pool.consume_coreceipt_note(
                &chain_a_root,
                nf_tranche,
                &asset_x,
                tranche.sell_amount,
                step.remainder_note,
            )?;
            if let (Some(idx), Some(rem_note)) = (rem_idx, step.remainder_note) {
                sell_x_order.active_note = rem_note;
                sell_x_order.active_leaf_idx = idx;
            } else {
                sell_x_order.active_note.amount = 0;
            }

            let exec = venues[chosen_venue].execute_fill(
                &asset_x,
                &asset_y,
                tranche.sell_amount,
                quote.buy_out.max(min_buy_required),
                tranche.target_slot,
                &chain_a_root,
                &sell_x_order.terms,
                &nf_tranche,
                &step.buy_proceeds_note.commitment(),
                &rem_cm,
            )?;
            if matches!(exec.evidence, VenueEvidence::SimulatedForTesting { .. })
                && self.execution_mode != CoordinatorExecutionMode::SimulationMode
            {
                return Err(DreggFiRouterError::VenueRejected(
                    "simulated venue evidence rejected in ProductionConfirmedOnly mode".into(),
                ));
            }
            if exec.sell_amount != tranche.sell_amount
                || exec.buy_delivered < quote.buy_out
                || exec.buy_delivered < min_buy_required
            {
                return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
            }

            let proceeds_notes = self.mint_and_publish_bucketed_proceeds(
                chain_b_pool,
                asset_y,
                exec.buy_delivered,
                &sell_x_order.recipient,
                b"residual-flash",
            )?;
            alice_chain_b_proceeds_notes.extend(proceeds_notes);
            alice_external_x_routed += tranche.sell_amount;
            alice_total_x_sold += tranche.sell_amount;
            alice_total_y_received += exec.buy_delivered;
            external_executions.push(exec);
        }

        Ok(InterchainSettlementReport {
            dark_cow,
            residual_plan,
            external_executions,
            alice_chain_b_proceeds_notes,
            bob_chain_a_proceeds_notes,
            alice_total_x_sold,
            alice_total_y_received,
            alice_cow_x_netted,
            alice_external_x_routed,
            alice_remaining_unfilled_x: sell_x_order.active_note.amount,
            bob_total_y_sold,
            bob_total_x_received,
        })
    }
}

// =================================================================================================
// 7. `dregg-onion` (`ML-KEM-768 + Decaf448`) + `180 B` `AffineSurbEnvelope` Blind Relayer Ingress
// =================================================================================================

/// Canonical wire magic for an inner blind relayer submission carried inside a `dregg-onion`
/// `CompactForwardPacket` (`ML-KEM-768 + Decaf448` worker-sealed payload).
pub const ONION_BLIND_MAGIC: &[u8; 8] = b"DRGON1\x01\0";
/// Exact serialized byte length of a 1-MAC [`AffineSurbEnvelope`] (`180 B`).
pub const ONION_SURB_BYTES_1MAC: usize = AFFINE_SURB_LEN_1MAC;
/// Exact serialized byte length of a 2-MAC [`AffineSurbEnvelope`] (`276 B`).
pub const ONION_SURB_BYTES_2MAC: usize = AFFINE_SURB_LEN_2MAC;
/// Default and maximum uniform reply cell payload width (`2,048 B`, including the `16 B` SIV-AEAD tag).
pub const ONION_DEFAULT_REPLY_PAYLOAD_LEN: usize = 2_048;
/// Hard upper bound enforced during SURB frame decode before any allocation or handler execution (`#7`).
pub const ONION_MAX_REPLY_PAYLOAD_LEN: usize = ONION_DEFAULT_REPLY_PAYLOAD_LEN;
/// Bounded multi-tick sliding replay window retained across alternating ticks (`#6`).
pub const ONION_REPLAY_WINDOW_TICKS: u64 = 64;
/// Maximum tracked worker-sealed packet digests per tick in the sliding replay ring.
pub const ONION_MAX_WORKER_SEEN_PER_TICK: usize = 4_096;

/// Blind relayer submission dispatch target carried strictly inside the end-to-end encrypted
/// hybrid `ML-KEM-768 + Decaf448` worker payload (never visible to any onion relay hop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum OnionBlindRouteKind {
    /// Gasless `2-in / 2-out` `Pool5JoinSplit` + linked `Qrom128` Proof-of-Innocence submission.
    JoinSplit = 1,
    /// Gasless `ShieldedCoReceipt` swap / flash-fill intent submission.
    CoReceiptSwap = 2,
    /// Non-custodial `pqtlsn` Web2/Fiat HTTPS -> shielded `CoReceipt` settlement submission.
    PqTlsnFiatCoReceipt = 3,
    /// Blinded 1-round `DRGWIBE1` Witness-KEM claim & `PrfDirectoryEntry` graduation submission.
    WibeClaim = 4,
}

impl OnionBlindRouteKind {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::JoinSplit),
            2 => Some(Self::CoReceiptSwap),
            3 => Some(Self::PqTlsnFiatCoReceipt),
            4 => Some(Self::WibeClaim),
            _ => None,
        }
    }
}

/// Client-side sealed 3-hop onion packet + local `AffineSurbState` for decrypting the relayer's
/// `180 B` SURB return receipt with zero IP-to-nullifier correlation.
pub struct OnionBlindClientEnvelope {
    pub packet: CompactForwardPacket,
    pub surb_state: AffineSurbState,
    pub surb_wire_len: usize,
}

/// Decrypted inner blind submission unwrapped at the exit relayer (never carries client IP or
/// return network address — only the single-use `180 B` [`AffineSurbEnvelope`] return ticket).
pub struct OnionBlindIngressFrame {
    pub route: OnionBlindRouteKind,
    pub tick_id: u64,
    pub cohort_id: u32,
    pub reply_payload_len: usize,
    pub surb: AffineSurbEnvelope,
    pub request_body: Vec<u8>,
}

/// Pad a relayer reply payload into a uniform fixed-width `reply_payload_len - 16` plaintext frame
/// (`len_u32_le || reply_bytes || zero_pad`) ready for [`AffineSurbEnvelope::try_seal_reply`].
pub fn pad_onion_reply_plaintext(
    reply_payload_len: usize,
    reply_bytes: &[u8],
) -> Result<Vec<u8>, DreggFiRouterError> {
    if reply_payload_len > ONION_MAX_REPLY_PAYLOAD_LEN {
        return Err(DreggFiRouterError::Onion(format!(
            "reply_payload_len ({reply_payload_len} B) exceeds hard ceiling ({ONION_MAX_REPLY_PAYLOAD_LEN} B)"
        )));
    }
    let pt_len = reply_payload_len
        .checked_sub(SURB_E2E_TAG_LEN)
        .ok_or_else(|| DreggFiRouterError::Onion("reply_payload_len smaller than SURB tag".into()))?;
    if pt_len < 4 || reply_bytes.len() > pt_len - 4 {
        return Err(DreggFiRouterError::Onion(format!(
            "reply body ({} B) exceeds fixed SURB reply cell capacity ({} B)",
            reply_bytes.len(),
            pt_len.saturating_sub(4)
        )));
    }
    let mut padded = vec![0u8; pt_len];
    padded[0..4].copy_from_slice(&(reply_bytes.len() as u32).to_le_bytes());
    padded[4..4 + reply_bytes.len()].copy_from_slice(reply_bytes);
    Ok(padded)
}

/// Strip length-prefixed constant-width padding from a decrypted SURB reply plaintext.
pub fn unpad_onion_reply_plaintext(padded: &[u8]) -> Result<Vec<u8>, DreggFiRouterError> {
    if padded.len() < 4 {
        return Err(DreggFiRouterError::Onion("truncated SURB reply frame".into()));
    }
    let len = u32::from_le_bytes(padded[0..4].try_into().unwrap()) as usize;
    if 4 + len > padded.len() {
        return Err(DreggFiRouterError::Onion(
            "SURB reply length exceeds padded cell width".into(),
        ));
    }
    if padded[4 + len..].iter().any(|&b| b != 0) {
        return Err(DreggFiRouterError::Onion(
            "non-zero trailing padding in SURB reply cell".into(),
        ));
    }
    Ok(padded[4..4 + len].to_vec())
}

/// Build a 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) [`CompactForwardPacket`] carrying an
/// embedded single-use `180 B` [`AffineSurbEnvelope`] return ticket and end-to-end hybrid
/// `ML-KEM-768 + Decaf448` worker encryption so neither relays nor the relayer can correlate the
/// client's network address to the submitted nullifiers or settlement receipt.
pub fn seal_onion_blind_submission(
    circuit: &ClientCircuit,
    relayer_worker_pk: &WorkerPublicKey,
    tick_id: u64,
    route: OnionBlindRouteKind,
    reply_payload_len: usize,
    request_body: &[u8],
) -> Result<OnionBlindClientEnvelope, DreggFiRouterError> {
    if reply_payload_len < SURB_E2E_TAG_LEN + 4 || reply_payload_len > ONION_MAX_REPLY_PAYLOAD_LEN {
        return Err(DreggFiRouterError::Onion(format!(
            "reply_payload_len must be in {}..={}",
            SURB_E2E_TAG_LEN + 4,
            ONION_MAX_REPLY_PAYLOAD_LEN
        )));
    }
    let (surb_env, surb_state) =
        circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, tick_id, reply_payload_len);
    let surb_bytes = surb_env.to_bytes();
    if surb_bytes.len() != ONION_SURB_BYTES_1MAC {
        return Err(DreggFiRouterError::Onion(format!(
            "expected {} B AffineSurbEnvelope, got {} B",
            ONION_SURB_BYTES_1MAC,
            surb_bytes.len()
        )));
    }
    let req_len = u32::try_from(request_body.len())
        .map_err(|_| DreggFiRouterError::Onion("request body exceeds u32::MAX".into()))?;
    let reply_len_u32 = u32::try_from(reply_payload_len)
        .map_err(|_| DreggFiRouterError::Onion("reply_payload_len exceeds u32::MAX".into()))?;

    let mut inner = Zeroizing::new(Vec::with_capacity(
        8 + 1 + 1 + 4 + surb_bytes.len() + 4 + request_body.len(),
    ));
    inner.extend_from_slice(ONION_BLIND_MAGIC);
    inner.push(route as u8);
    inner.push(AffineSurbMode::SingleMac as u8);
    inner.extend_from_slice(&reply_len_u32.to_le_bytes());
    inner.extend_from_slice(&surb_bytes);
    inner.extend_from_slice(&req_len.to_le_bytes());
    inner.extend_from_slice(request_body);

    let worker_sealed =
        seal_worker_payload_anonymous(relayer_worker_pk, tick_id, circuit.cohort_id, &inner)
            .map_err(|e| DreggFiRouterError::Onion(format!("seal_worker_payload_anonymous: {e:?}")))?;
    let packet = circuit.build_compact_forward(tick_id, &worker_sealed);
    Ok(OnionBlindClientEnvelope {
        packet,
        surb_state,
        surb_wire_len: surb_bytes.len(),
    })
}

/// Decrypt a relayer's [`AffineBackwardPacket`] reply returned over the client's `180 B` SURB and
/// strip the uniform constant-width padding.
pub fn open_onion_blind_reply(
    circuit: &ClientCircuit,
    surb_state: &AffineSurbState,
    reply_pkt: &AffineBackwardPacket,
) -> Result<Vec<u8>, DreggFiRouterError> {
    let padded = circuit
        .open_affine_surb_reply(surb_state, reply_pkt)
        .map_err(|e| DreggFiRouterError::Onion(format!("open_affine_surb_reply: {e:?}")))?;
    unpad_onion_reply_plaintext(&padded)
}

/// Decode a `DRGON1` inner blind submission frame after `open_worker_payload_anonymous`,
/// strictly enforcing `reply_payload_len <= ONION_MAX_REPLY_PAYLOAD_LEN` (`2,048 B`) and exact
/// `SingleMac` (`180 B`) / `DualMac` (`276 B`) SURB mode **before** any allocation or handler execution (`#7`).
pub fn decode_onion_blind_frame(
    tick_id: u64,
    cohort_id: u32,
    plaintext: &[u8],
) -> Result<OnionBlindIngressFrame, DreggFiRouterError> {
    if plaintext.len() < 8 + 1 + 1 + 4 {
        return Err(DreggFiRouterError::Onion("truncated DRGON1 blind header".into()));
    }
    if &plaintext[0..8] != ONION_BLIND_MAGIC {
        return Err(DreggFiRouterError::Onion("invalid DRGON1 blind magic".into()));
    }
    let route = OnionBlindRouteKind::from_u8(plaintext[8])
        .ok_or_else(|| DreggFiRouterError::Onion("unknown DRGON1 route kind".into()))?;
    let surb_mode = AffineSurbMode::from_u8(plaintext[9])
        .ok_or_else(|| DreggFiRouterError::Onion("invalid AffineSurbMode byte".into()))?;
    if !matches!(surb_mode, AffineSurbMode::SingleMac | AffineSurbMode::DualMac) {
        return Err(DreggFiRouterError::Onion(
            "unsupported AffineSurbMode (only SingleMac180B / DualMac276B permitted)".into(),
        ));
    }
    let reply_payload_len = u32::from_le_bytes(plaintext[10..14].try_into().unwrap()) as usize;
    if reply_payload_len < SURB_E2E_TAG_LEN + 4 || reply_payload_len > ONION_MAX_REPLY_PAYLOAD_LEN {
        return Err(DreggFiRouterError::Onion(format!(
            "SURB reply_payload_len ({reply_payload_len} B) outside allowed {}..={} B range",
            SURB_E2E_TAG_LEN + 4,
            ONION_MAX_REPLY_PAYLOAD_LEN
        )));
    }
    let surb_len = surb_mode.envelope_len();
    if surb_len != ONION_SURB_BYTES_1MAC && surb_len != ONION_SURB_BYTES_2MAC {
        return Err(DreggFiRouterError::Onion(
            "unexpected AffineSurbEnvelope wire width".into(),
        ));
    }
    if plaintext.len() < 14 + surb_len + 4 {
        return Err(DreggFiRouterError::Onion("truncated AffineSurbEnvelope".into()));
    }
    let surb = AffineSurbEnvelope::from_bytes(surb_mode, &plaintext[14..14 + surb_len])
        .map_err(|e| DreggFiRouterError::Onion(format!("AffineSurbEnvelope::from_bytes: {e:?}")))?;
    if surb.cohort_id != cohort_id {
        return Err(DreggFiRouterError::Onion(
            "AffineSurbEnvelope cohort_id does not match forward packet cohort_id".into(),
        ));
    }
    let len_off = 14 + surb_len;
    let req_len = u32::from_le_bytes(plaintext[len_off..len_off + 4].try_into().unwrap()) as usize;
    if len_off + 4 + req_len != plaintext.len() {
        return Err(DreggFiRouterError::Onion(
            "DRGON1 request_body length does not match decrypted payload".into(),
        ));
    }
    Ok(OnionBlindIngressFrame {
        route,
        tick_id,
        cohort_id,
        reply_payload_len,
        surb,
        request_body: plaintext[len_off + 4..].to_vec(),
    })
}

/// 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) + `180 B` `AffineSurbEnvelope` blind relayer
/// ingress gateway with a **bounded multi-tick sliding replay ring** (`ONION_REPLAY_WINDOW_TICKS = 64`)
/// covering BOTH 3-hop forward/backward packets AND direct `worker_sealed` envelopes (`#6`, `#7`).
pub struct OnionBlindRelayerIngress {
    relays: [RelayNode; HOPS],
    fwd_dedup: [BTreeMap<u64, TickDedupSet>; HOPS],
    bwd_dedup: [BTreeMap<u64, TickDedupSet>; HOPS],
    fwd_max_tick: [Option<u64>; HOPS],
    bwd_max_tick: [Option<u64>; HOPS],
    worker_sealed_seen: BTreeMap<u64, HashSet<[u8; 32]>>,
    worker_max_tick: Option<u64>,
    worker_id: u32,
    worker_kp: WorkerKeypair,
}

impl OnionBlindRelayerIngress {
    /// Initialize a 3-hop operator-diverse `ML-KEM-768 + Decaf448` relay circuit + fresh hybrid
    /// worker keypair for blind relayer ingress.
    pub fn new(worker_id: u32) -> Self {
        let relays = [
            RelayNode::new(101),
            RelayNode::new(102),
            RelayNode::new(103),
        ];
        Self {
            relays,
            fwd_dedup: [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
            bwd_dedup: [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
            fwd_max_tick: [None; HOPS],
            bwd_max_tick: [None; HOPS],
            worker_sealed_seen: BTreeMap::new(),
            worker_max_tick: None,
            worker_id,
            worker_kp: generate_worker_keypair(),
        }
    }

    pub fn worker_id(&self) -> u32 {
        self.worker_id
    }

    pub fn worker_public_key(&self) -> &WorkerPublicKey {
        &self.worker_kp.public
    }

    pub fn relays(&self) -> &[RelayNode; HOPS] {
        &self.relays
    }

    /// Export `(tick_id, digest)` pairs from the worker-sealed replay ring for durable persistence.
    pub fn export_worker_replay_entries(&self) -> Vec<(u64, [u8; 32])> {
        let mut out = Vec::new();
        for (&tick, set) in &self.worker_sealed_seen {
            for &dig in set {
                out.push((tick, dig));
            }
        }
        out
    }

    /// Restore persisted `(tick_id, digest)` worker-sealed replay entries across daemon restarts.
    pub fn import_worker_replay_entries(&mut self, entries: &[(u64, [u8; 32])]) {
        for &(tick, dig) in entries {
            let max_t = self.worker_max_tick.map_or(tick, |cur| cur.max(tick));
            self.worker_max_tick = Some(max_t);
            self.worker_sealed_seen.entry(tick).or_default().insert(dig);
        }
        if let Some(max_t) = self.worker_max_tick {
            let floor = max_t.saturating_sub(ONION_REPLAY_WINDOW_TICKS);
            self.worker_sealed_seen.retain(|&t, _| t >= floor);
        }
    }

    /// Perform 1-RTT post-quantum hybrid `ML-KEM-768 + Decaf448` 3-hop setup (`R_1 -> R_2 -> R_3`),
    /// installing `PreauthTable` forwarding segments for compact forward + `180 B` affine SURBs.
    pub fn setup_client_circuit(
        &self,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
    ) -> Result<ClientCircuit, DreggFiRouterError> {
        ClientCircuit::setup(&self.relays, self.worker_id, cohort_id, t_start, t_end)
            .map_err(|e| DreggFiRouterError::Onion(format!("ClientCircuit::setup: {e:?}")))
    }

    fn record_worker_sealed_digest(
        &mut self,
        tick_id: u64,
        cohort_id: u32,
        worker_sealed: &[u8],
    ) -> Result<(), DreggFiRouterError> {
        if let Some(max_t) = self.worker_max_tick {
            if tick_id < max_t.saturating_sub(ONION_REPLAY_WINDOW_TICKS) {
                return Err(DreggFiRouterError::Onion(
                    "worker_sealed packet tick expired behind sliding replay window".into(),
                ));
            }
        }
        let digest = tshake32(&[
            b"DRG/ONION-WS-DEDUP/v1",
            &tick_id.to_le_bytes(),
            &cohort_id.to_le_bytes(),
            worker_sealed,
        ]);
        let set = self.worker_sealed_seen.entry(tick_id).or_default();
        if set.contains(&digest) {
            return Err(DreggFiRouterError::Onion(
                "replayed worker_sealed onion packet rejected".into(),
            ));
        }
        if set.len() >= ONION_MAX_WORKER_SEEN_PER_TICK {
            return Err(DreggFiRouterError::Onion(
                "worker_sealed per-tick replay cache capacity exhausted".into(),
            ));
        }
        set.insert(digest);
        let new_max = self.worker_max_tick.map_or(tick_id, |cur| cur.max(tick_id));
        self.worker_max_tick = Some(new_max);
        let floor = new_max.saturating_sub(ONION_REPLAY_WINDOW_TICKS);
        self.worker_sealed_seen.retain(|&t, _| t >= floor);
        Ok(())
    }

    /// Open a hybrid `ML-KEM-768 + Decaf448` anonymous worker-sealed payload with bounded
    /// multi-tick replay protection BEFORE handler execution (`#6`, `#7`).
    pub fn unwrap_worker_sealed(
        &mut self,
        tick_id: u64,
        cohort_id: u32,
        worker_sealed: &[u8],
    ) -> Result<OnionBlindIngressFrame, DreggFiRouterError> {
        let pt = open_worker_payload_anonymous(&self.worker_kp, tick_id, cohort_id, worker_sealed)
            .map_err(|e| {
                DreggFiRouterError::Onion(format!("open_worker_payload_anonymous: {e:?}"))
            })?;
        let frame = decode_onion_blind_frame(tick_id, cohort_id, &pt)?;
        // Record replay digest only after cryptographic authentication & SURB bounds pass
        // so unauthenticated garbage cannot exhaust the replay table.
        self.record_worker_sealed_digest(tick_id, cohort_id, worker_sealed)?;
        Ok(frame)
    }

    /// Unwrap all 3 compact Sphinx/HORNET hops (`R_1 -> R_2 -> R_3`) with per-hop Poly1305 active-
    /// tagging verification and a **bounded multi-tick sliding replay ring** (defeating
    /// `A(t1) -> B(t2) -> A(t1)` tick-alternation replay!), then decrypt the worker-sealed frame.
    pub fn unwrap_3hop_forward(
        &mut self,
        pkt: &mut CompactForwardPacket,
    ) -> Result<OnionBlindIngressFrame, DreggFiRouterError> {
        let expected_next = [self.relays[1].id, self.relays[2].id, self.worker_id];
        let tick = pkt.tick_id;
        for i in 0..HOPS {
            if let Some(max_t) = self.fwd_max_tick[i] {
                if tick < max_t.saturating_sub(ONION_REPLAY_WINDOW_TICKS) {
                    return Err(DreggFiRouterError::Onion(format!(
                        "forward hop {i} rejected expired tick {tick} (window max {max_t})"
                    )));
                }
            }
            let dedup = self.fwd_dedup[i]
                .entry(tick)
                .or_insert_with(|| TickDedupSet::with_capacity(256));
            let next_hop = self.relays[i]
                .process_compact_forward_in_place(pkt, dedup)
                .map_err(|e| {
                    DreggFiRouterError::Onion(format!("forward hop {i} rejected: {e:?}"))
                })?;
            let new_max = self.fwd_max_tick[i].map_or(tick, |cur| cur.max(tick));
            self.fwd_max_tick[i] = Some(new_max);
            let floor = new_max.saturating_sub(ONION_REPLAY_WINDOW_TICKS);
            self.fwd_dedup[i].retain(|&t, _| t >= floor);
            if next_hop != expected_next[i] {
                return Err(DreggFiRouterError::Onion(format!(
                    "forward hop {i} routed to unexpected next_hop {next_hop} (expected {})",
                    expected_next[i]
                )));
            }
        }
        self.unwrap_worker_sealed(pkt.tick_id, pkt.cohort_id, &pkt.payload)
    }

    /// Traverse all 3 backward `POLYVAL`-authenticated hops (`R_3 -> R_2 -> R_1`) with bounded
    /// multi-tick sliding replay deduplication.
    pub fn route_3hop_backward(
        &mut self,
        mut bwd: AffineBackwardPacket,
    ) -> Result<AffineBackwardPacket, DreggFiRouterError> {
        let tick = bwd.tick_id;
        for rev_step in 0..HOPS {
            let hop_idx = HOPS - 1 - rev_step;
            if let Some(max_t) = self.bwd_max_tick[hop_idx] {
                if tick < max_t.saturating_sub(ONION_REPLAY_WINDOW_TICKS) {
                    return Err(DreggFiRouterError::Onion(format!(
                        "backward hop {hop_idx} rejected expired tick {tick} (window max {max_t})"
                    )));
                }
            }
            let dedup = self.bwd_dedup[hop_idx]
                .entry(tick)
                .or_insert_with(|| TickDedupSet::with_capacity(256));
            let _next = self.relays[hop_idx]
                .process_affine_backward_in_place_dedup(&mut bwd, dedup)
                .map_err(|e| {
                    DreggFiRouterError::Onion(format!("backward hop {hop_idx} rejected: {e:?}"))
                })?;
            let new_max = self.bwd_max_tick[hop_idx].map_or(tick, |cur| cur.max(tick));
            self.bwd_max_tick[hop_idx] = Some(new_max);
            let floor = new_max.saturating_sub(ONION_REPLAY_WINDOW_TICKS);
            self.bwd_dedup[hop_idx].retain(|&t, _| t >= floor);
        }
        Ok(bwd)
    }

    /// Full 3-hop blind relayer round-trip: unwrap `R_1 -> R_2 -> R_3` + hybrid worker payload,
    /// invoke `handler(route, request_body)` with ZERO client IP or network identity, seal the
    /// reply bytes into the single-use `180 B` [`AffineSurbEnvelope`], and traverse `R_3 -> R_2 -> R_1`.
    ///
    /// Admission consumes the packet even if the handler or reply path fails. A transport
    /// error says nothing about whether the handler committed. Use a fresh packet and
    /// return ticket for retries, with application-level deduplication at the commit point.
    pub fn process_blind_3hop<F>(
        &mut self,
        mut pkt: CompactForwardPacket,
        handler: F,
    ) -> Result<AffineBackwardPacket, DreggFiRouterError>
    where
        F: FnOnce(OnionBlindRouteKind, &[u8]) -> Result<Vec<u8>, DreggFiRouterError>,
    {
        let frame = self.unwrap_3hop_forward(&mut pkt)?;
        let reply_bytes = handler(frame.route, &frame.request_body)?;
        let padded = pad_onion_reply_plaintext(frame.reply_payload_len, &reply_bytes)?;
        let bwd = frame
            .surb
            .try_seal_reply(frame.tick_id, frame.reply_payload_len, &padded)
            .map_err(|e| DreggFiRouterError::Onion(format!("AffineSurbEnvelope::try_seal_reply: {e:?}")))?;
        self.route_3hop_backward(bwd)
    }
}

// =================================================================================================
// 8. Non-Custodial Private Fiat / Web2 HTTPS -> Shielded `CoReceipt` Settlement (`PqTlsnFact`)
// =================================================================================================

/// Maker's pinned fiat / Web2 HTTPS payment confirmation specification bound into both
/// `SemBusPredicateKind::PqTlsnFact::expected_template` and `PqTlsnWireStatement::context`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnFiatPaymentSpec {
    /// Required JSON `"status"` value (e.g., `"COMPLETED"`).
    pub expected_status: String,
    /// Required JSON `"recipient_iban_hash"` value (hex hash of maker's bank IBAN).
    pub expected_recipient_iban_hash: String,
    /// Minimum required JSON `"amount_cents"` integer (e.g., `150_000` for `$1,500.00`).
    pub min_amount_cents: u64,
    /// Escrowed shielded `USDC` amount released atomically upon verified discharge.
    pub escrow_usdc_amount: u64,
}

impl PqTlsnFiatPaymentSpec {
    /// Canonical `32 B` template commitment pinned into `SemBusPredicateKind::PqTlsnFact::expected_template`.
    pub fn template_digest(&self) -> [u8; 32] {
        tshake32(&[
            b"DREGGFI/PQTLSN-FIAT-TMPL/v1",
            &(self.expected_status.len() as u32).to_le_bytes(),
            self.expected_status.as_bytes(),
            &(self.expected_recipient_iban_hash.len() as u32).to_le_bytes(),
            self.expected_recipient_iban_hash.as_bytes(),
            &self.min_amount_cents.to_le_bytes(),
        ])
    }

    /// Canonical `32 B` escrow context commitment pinned into `PqTlsnWireStatement::context`.
    pub fn context_digest(&self, order_id: &[u8; 32], usdc_asset: &[u8; 32]) -> [u8; 32] {
        let tmpl = self.template_digest();
        tshake32(&[
            b"DREGGFI/PQTLSN-FIAT-CTX/v1",
            order_id,
            usdc_asset,
            &self.escrow_usdc_amount.to_le_bytes(),
            &tmpl,
        ])
    }
}

/// Verified structural JSON fields extracted from a redacted post-quantum TLS 1.3 payment
/// confirmation response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedFiatPaymentJson {
    pub status: String,
    pub recipient_iban_hash: String,
    pub amount_cents: u64,
}

/// Verify a post-quantum word-spine TLS 1.3 [`PqTlsnSessionExchangeReceipt`] against `policy` and
/// `wire`, and check the three structural JSON payment confirmation claims (`status`,
/// `recipient_iban_hash`, `amount_cents >= min_amount_cents`) over the redacted JSON body (where
/// sender account number / balance strings remain hidden in zero knowledge).
/// Supply the order ID and asset from the local escrow. Settlement must also
/// check the discharge statement and consume session freshness exactly once.
pub fn verify_redacted_fiat_payment_response(
    policy: &PqTlsnSessionPolicy,
    wire: &ExchangeWire,
    receipt: &PqTlsnSessionExchangeReceipt,
    spec: &PqTlsnFiatPaymentSpec,
    order_id: &[u8; 32],
    usdc_asset: &[u8; 32],
    profile: BinZkProfile,
) -> Result<VerifiedFiatPaymentJson, DreggFiRouterError> {
    // Derive the expected context from the local escrow, independently of the
    // notary-endorsed transcript checked by verify_pqtlsn_session_exchange below.
    if receipt.attestation.transcript.context != spec.context_digest(order_id, usdc_asset) {
        return Err(DreggFiRouterError::ZkTls("payment escrow context mismatch".into()));
    }

    // Locate the HTTP/1.1 body inside `receipt.response_template` (excluding trailing TLS `0x17` record type).
    let raw = &receipt.response_template;
    let body_start = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .map(|p| p + 4)
        .ok_or_else(|| DreggFiRouterError::ZkTls("HTTP response missing CRLFCRLF".into()))?;
    let body_end = raw.len().saturating_sub(1);
    if body_start >= body_end || raw[body_end] != 0x17 {
        return Err(DreggFiRouterError::ZkTls(
            "malformed TLS 1.3 inner response record".into(),
        ));
    }
    let body = &raw[body_start..body_end];
    for range in &receipt.response_hidden_json_strings {
        if range.start > range.end || range.start < body_start || range.end > body_end {
            return Err(DreggFiRouterError::ZkTls(
                "invalid hidden JSON string range".into(),
            ));
        }
    }

    let status_path = [JsonPathSegment::Key(b"status")];
    let claim = verify_pqtlsn_session_exchange(policy, wire, Some(&status_path), profile, receipt)
        .map_err(|e| DreggFiRouterError::ZkTls(format!("verify_pqtlsn_session_exchange: {e:?}")))?;

    let (status_bytes, status_kind) = claim
        .value
        .as_ref()
        .ok_or_else(|| DreggFiRouterError::ZkTls("missing JSON status field".into()))?;
    if *status_kind != JsonKind::String {
        return Err(DreggFiRouterError::ZkTls("JSON status is not a string".into()));
    }
    let status_str = core::str::from_utf8(status_bytes)
        .map_err(|_| DreggFiRouterError::ZkTls("non-UTF8 JSON status".into()))?;
    if status_str != spec.expected_status {
        return Err(DreggFiRouterError::ZkTls(format!(
            "payment status '{status_str}' != expected '{}'",
            spec.expected_status
        )));
    }

    let mut hidden_mask = vec![false; body.len()];
    for range in &receipt.response_hidden_json_strings {
        hidden_mask[range.start - body_start..range.end - body_start].fill(true);
    }

    let iban_val = extract_json_path(
        body,
        &hidden_mask,
        &[JsonPathSegment::Key(b"recipient_iban_hash")],
    )
    .map_err(|e| DreggFiRouterError::ZkTls(format!("extract recipient_iban_hash: {e:?}")))?;
    if iban_val.kind != JsonKind::String {
        return Err(DreggFiRouterError::ZkTls(
            "JSON recipient_iban_hash is not a string".into(),
        ));
    }
    let iban_str = core::str::from_utf8(&body[iban_val.span])
        .map_err(|_| DreggFiRouterError::ZkTls("non-UTF8 recipient_iban_hash".into()))?;
    if iban_str != spec.expected_recipient_iban_hash {
        return Err(DreggFiRouterError::ZkTls(format!(
            "recipient_iban_hash '{iban_str}' != expected '{}'",
            spec.expected_recipient_iban_hash
        )));
    }

    let cents_val = extract_json_path(body, &hidden_mask, &[JsonPathSegment::Key(b"amount_cents")])
        .map_err(|e| DreggFiRouterError::ZkTls(format!("extract amount_cents: {e:?}")))?;
    if cents_val.kind != JsonKind::Number {
        return Err(DreggFiRouterError::ZkTls(
            "JSON amount_cents is not a number".into(),
        ));
    }
    let amount_cents = core::str::from_utf8(&body[cents_val.span])
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .ok_or_else(|| DreggFiRouterError::ZkTls("invalid u64 amount_cents".into()))?;
    if amount_cents < spec.min_amount_cents {
        return Err(DreggFiRouterError::ZkTls(format!(
            "underpaid fiat payment: amount_cents {amount_cents} < required {}",
            spec.min_amount_cents
        )));
    }

    Ok(VerifiedFiatPaymentJson {
        status: status_str.to_string(),
        recipient_iban_hash: iban_str.to_string(),
        amount_cents,
    })
}

/// Replay-protection guard tracking consumed post-quantum TLS 1.3 sessions `(sid, transcript_id)`
/// so one bank transfer confirmation can never discharge two separate `CoReceipt` escrows.
#[derive(Clone, Debug, Default)]
pub struct PqTlsnFiatSessionReplayGuard {
    consumed_sids: HashSet<[u8; 32]>,
    consumed_transcripts: HashSet<[u8; 32]>,
}

impl PqTlsnFiatSessionReplayGuard {
    pub fn new() -> Self {
        Self::default()
    }

    /// Check that neither `sid` nor `transcript_id` has been consumed by a prior settlement.
    pub fn check_fresh(
        &self,
        sid: &[u8; 32],
        transcript_id: &[u8; 32],
    ) -> Result<(), DreggFiRouterError> {
        if self.consumed_sids.contains(sid) || self.consumed_transcripts.contains(transcript_id) {
            return Err(DreggFiRouterError::TamperDetected(
                "replayed pqtlsn TLS 1.3 session rejected".into(),
            ));
        }
        Ok(())
    }

    /// Atomically mark `(sid, transcript_id)` consumed (fail-closed if already seen).
    pub fn consume(
        &mut self,
        sid: [u8; 32],
        transcript_id: [u8; 32],
    ) -> Result<(), DreggFiRouterError> {
        self.check_fresh(&sid, &transcript_id)?;
        self.consumed_sids.insert(sid);
        self.consumed_transcripts.insert(transcript_id);
        Ok(())
    }
}

// =================================================================================================
// 9. Intersecting-Network Conservation-Cycle Netting & Multi-Hop `Ring71` PTLC Fallback Crawl
// =================================================================================================

/// Native liquidity pool operated by an intersection Vat spanning two distinct settlement networks
/// `(network_a, asset_a)` and `(network_b, asset_b)` with **`0` wrapped IOU tokens**.
pub struct IntersectingExchangePool {
    pub pool_label: String,
    pub network_a: String,
    pub network_b: String,
    pub asset_a: [u8; 32],
    pub asset_b: [u8; 32],
    pub reserve_a: u64,
    pub reserve_b: u64,
    pub fee_bps: u16,
    pub min_grief_bond_bps: u16,
    pub vat_pk: PqPublicKey,
    vat_sk: PqSecretKey,
}

impl core::fmt::Debug for IntersectingExchangePool {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("IntersectingExchangePool")
            .field("pool_label", &self.pool_label)
            .field("network_a", &self.network_a)
            .field("network_b", &self.network_b)
            .field("reserve_a", &self.reserve_a)
            .field("reserve_b", &self.reserve_b)
            .field("fee_bps", &self.fee_bps)
            .field("min_grief_bond_bps", &self.min_grief_bond_bps)
            .field("vat_sk", &"<redacted>")
            .finish()
    }
}

impl IntersectingExchangePool {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        pool_label: impl Into<String>,
        network_a: impl Into<String>,
        network_b: impl Into<String>,
        asset_a: [u8; 32],
        asset_b: [u8; 32],
        reserve_a: u64,
        reserve_b: u64,
        fee_bps: u16,
        min_grief_bond_bps: u16,
        vat_sk: PqSecretKey,
    ) -> Result<Self, DreggFiRouterError> {
        let network_a = network_a.into();
        let network_b = network_b.into();
        if network_a == network_b
            || reserve_a == 0
            || reserve_b == 0
            || fee_bps >= 10_000
            || min_grief_bond_bps > 10_000
        {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid IntersectingExchangePool parameters",
            ));
        }
        let vat_pk = vat_sk.pk.clone();
        Ok(Self {
            pool_label: pool_label.into(),
            network_a,
            network_b,
            asset_a,
            asset_b,
            reserve_a,
            reserve_b,
            fee_bps,
            min_grief_bond_bps,
            vat_pk,
            vat_sk,
        })
    }

    /// Quote a directed native-to-native swap across this pool's two intersecting networks.
    pub fn quote_directed(
        &self,
        from_net: &str,
        from_asset: &[u8; 32],
        to_net: &str,
        to_asset: &[u8; 32],
        sell_amount: u64,
    ) -> Option<u64> {
        if from_net == self.network_a
            && ct_eq_32(from_asset, &self.asset_a)
            && to_net == self.network_b
            && ct_eq_32(to_asset, &self.asset_b)
        {
            cpmm_quote(self.reserve_a, self.reserve_b, sell_amount, self.fee_bps)
                .ok()
                .map(|(out, _)| out)
        } else if from_net == self.network_b
            && ct_eq_32(from_asset, &self.asset_b)
            && to_net == self.network_a
            && ct_eq_32(to_asset, &self.asset_a)
        {
            cpmm_quote(self.reserve_b, self.reserve_a, sell_amount, self.fee_bps)
                .ok()
                .map(|(out, _)| out)
        } else {
            None
        }
    }

    /// Return the opposite `(network, native_asset)` endpoint if `(from_net, from_asset)` matches
    /// one side of this intersecting pool.
    pub fn opposite_endpoint(&self, from_net: &str, from_asset: &[u8; 32]) -> Option<(&str, [u8; 32])> {
        if from_net == self.network_a && ct_eq_32(from_asset, &self.asset_a) {
            Some((&self.network_b, self.asset_b))
        } else if from_net == self.network_b && ct_eq_32(from_asset, &self.asset_b) {
            Some((&self.network_a, self.asset_a))
        } else {
            None
        }
    }

    /// Apply a verified native reserve update (`+sell_amount` on input network, `-buy_out` on output
    /// network), refusing any slippage shortfall or reserve underflow.
    pub fn apply_directed_swap(
        &mut self,
        from_net: &str,
        from_asset: &[u8; 32],
        sell_amount: u64,
        to_net: &str,
        to_asset: &[u8; 32],
        expected_buy_out: u64,
    ) -> Result<(), DreggFiRouterError> {
        let quoted = self
            .quote_directed(from_net, from_asset, to_net, to_asset, sell_amount)
            .ok_or_else(|| {
                DreggFiRouterError::VenueRejected("IntersectingExchangePool endpoint mismatch".into())
            })?;
        if quoted < expected_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        if from_net == self.network_a {
            self.reserve_a = self.reserve_a.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_b = self
                .reserve_b
                .checked_sub(expected_buy_out)
                .ok_or(Pool5Error::InsufficientVaultFunds)?;
        } else {
            self.reserve_b = self.reserve_b.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_a = self
                .reserve_a
                .checked_sub(expected_buy_out)
                .ok_or(Pool5Error::InsufficientVaultFunds)?;
        }
        Ok(())
    }

    pub fn vat_secret_key(&self) -> &PqSecretKey {
        &self.vat_sk
    }
}

/// Per-`(network, native_asset)` conservation ledger snapshot across all shielded pools and
/// intersecting exchange Vats. Proves **zero** wrapped IOU minting and exact per-network native
/// supply invariance (`before[(net, asset)] == after[(net, asset)]` for every network!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultichainNativeNetworkSnapshot {
    pub totals_by_network_asset: BTreeMap<(String, [u8; 32]), u128>,
}

impl MultichainNativeNetworkSnapshot {
    pub fn capture(
        shielded_pools: &BTreeMap<String, ChainShieldedPool>,
        exchange_pools: &[IntersectingExchangePool],
    ) -> Self {
        let mut totals: BTreeMap<(String, [u8; 32]), u128> = BTreeMap::new();
        for (net_name, pool) in shielded_pools {
            for (&asset, &bal) in pool.vault_balances() {
                *totals.entry((net_name.clone(), asset)).or_insert(0) += u128::from(bal);
            }
        }
        for ex in exchange_pools {
            *totals.entry((ex.network_a.clone(), ex.asset_a)).or_insert(0) += u128::from(ex.reserve_a);
            *totals.entry((ex.network_b.clone(), ex.asset_b)).or_insert(0) += u128::from(ex.reserve_b);
        }
        totals.retain(|_, v| *v != 0);
        Self {
            totals_by_network_asset: totals,
        }
    }
}

/// Verify strict per-network native asset conservation (`before == after` for every `(net, asset)`).
pub fn audit_native_network_conservation(
    before: &MultichainNativeNetworkSnapshot,
    after: &MultichainNativeNetworkSnapshot,
) -> Result<(), DreggFiRouterError> {
    if before.totals_by_network_asset != after.totals_by_network_asset {
        return Err(DreggFiRouterError::ConservationViolation(format!(
            "per-network native conservation violated (wrapped IOU or balance leak): before={:?} after={:?}",
            before.totals_by_network_asset, after.totals_by_network_asset
        )));
    }
    Ok(())
}

/// Canonical `32 B` commitment binding a [`ShieldedNetworkIntent`] to its maker's `Pool5JoinSplit`
/// funding proof (`relayer_terms.recipient`) so an attacker can never attach an unrelated `payer_sk`,
/// redirect `recipient`, or hijack another user's vaulted balance.
#[allow(clippy::too_many_arguments)]
pub fn network_intent_binding_digest(
    intent_id: &[u8; 32],
    principal_id: PrincipalId,
    src_network: &str,
    dst_network: &str,
    src_asset: &[u8; 32],
    dst_asset: &[u8; 32],
    sell_amount: u64,
    min_buy_amount: u64,
    recipient: &WalletPublicDescriptor,
    payer_pk: &PqPublicKey,
) -> [u8; 32] {
    let payer_pk_bytes = payer_pk.to_bytes();
    tshake32(&[
        b"DREGGFI/NET-INTENT-BIND/v1",
        intent_id,
        &principal_id.to_le_bytes(),
        &(src_network.len() as u32).to_le_bytes(),
        src_network.as_bytes(),
        &(dst_network.len() as u32).to_le_bytes(),
        dst_network.as_bytes(),
        src_asset,
        dst_asset,
        &sell_amount.to_le_bytes(),
        &min_buy_amount.to_le_bytes(),
        &recipient.owner_root,
        &recipient.dir_id,
        &recipient.ek_1024,
        &(payer_pk_bytes.len() as u32).to_le_bytes(),
        &payer_pk_bytes,
    ])
}

/// Cryptographic source-note ownership & funding authorization required on every
/// [`ShieldedNetworkIntent`].
pub enum ShieldedIntentFundingAuth {
    /// Verified Lean-emitted `Pool5JoinSplit` ZK proof demonstrating WebAuthn-PRF `sk_spend`
    /// ownership of the source note at `input_leaf_idx` under a known `pool_root`, deriving
    /// single-use `nf0` consumed atomically during clearing, and binding `relayer_terms.recipient`
    /// to [`network_intent_binding_digest`].
    JoinSplit {
        statement: Pool5JoinSplitPublic,
        proof: ProvedSlab,
        depth: usize,
        tier: SolanaSecurityTier,
        relayer_terms: Pool5JoinSplitRelayerTerms,
        input_note_cm: [u8; 32],
        input_leaf_idx: u32,
    },
}

impl ShieldedIntentFundingAuth {
    pub fn source_nullifier(&self) -> [u8; 32] {
        match self {
            Self::JoinSplit { statement, .. } => statement.nf0,
        }
    }
}

/// Shielded cross-network intent admitted to [`IntersectingNetworkCycleAndPtlcRouter`].
/// Every intent MUST carry a valid [`ShieldedIntentFundingAuth`] proving ownership of a deposited
/// source note whose nullifier is consumed atomically upon settlement.
pub struct ShieldedNetworkIntent {
    pub intent_id: [u8; 32],
    pub principal_id: PrincipalId,
    pub src_network: String,
    pub dst_network: String,
    pub src_asset: [u8; 32],
    pub dst_asset: [u8; 32],
    pub sell_amount: u64,
    pub min_buy_amount: u64,
    pub recipient: WalletPublicDescriptor,
    pub payer_sk: PqSecretKey,
    pub funding_auth: ShieldedIntentFundingAuth,
}

impl ShieldedNetworkIntent {
    pub fn to_conservation_edge(&self) -> ConservationIntentEdge {
        ConservationIntentEdge {
            intent_id: self.intent_id,
            principal_id: self.principal_id,
            src_network: self.src_network.clone(),
            dst_network: self.dst_network.clone(),
            src_asset: self.src_asset,
            dst_asset: self.dst_asset,
            sell_amount: self.sell_amount,
            min_buy_amount: self.min_buy_amount,
        }
    }
}

/// One directed hop along a multi-hop intersecting-pool PTLC fallback route.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiHopPoolStep {
    pub pool_index: usize,
    pub pool_label: String,
    pub from_network: String,
    pub to_network: String,
    pub from_asset: [u8; 32],
    pub to_asset: [u8; 32],
    pub sell_in: u64,
    pub buy_out: u64,
}

/// Discovered simple multi-hop path across intersecting native exchange pools (`0` wrapped IOUs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiHopPtlcCrawlRoute {
    pub steps: Vec<MultiHopPoolStep>,
    pub total_sell_in: u64,
    pub final_buy_out: u64,
}

/// Discover the best-output simple directed path from `(src_network, src_asset)` to
/// `(dst_network, dst_asset)` across `exchange_pools` (up to `max_hops` intersecting pools, `0`
/// wrapped IOU tokens).
pub fn find_best_intersecting_pool_path(
    exchange_pools: &[IntersectingExchangePool],
    src_network: &str,
    src_asset: &[u8; 32],
    dst_network: &str,
    dst_asset: &[u8; 32],
    sell_amount: u64,
    max_hops: usize,
) -> Result<MultiHopPtlcCrawlRoute, DreggFiRouterError> {
    if sell_amount == 0 || max_hops == 0 {
        return Err(DreggFiRouterError::InvalidConfig(
            "find_best_intersecting_pool_path requires positive sell_amount and max_hops",
        ));
    }
    struct SearchState<'a> {
        pools: &'a [IntersectingExchangePool],
        dst_net: &'a str,
        dst_asset: &'a [u8; 32],
        max_hops: usize,
        visited: Vec<(String, [u8; 32])>,
        steps: Vec<MultiHopPoolStep>,
        best: Option<MultiHopPtlcCrawlRoute>,
    }

    fn dfs(st: &mut SearchState<'_>, cur_net: &str, cur_asset: &[u8; 32], cur_amount: u64) {
        if cur_net == st.dst_net && ct_eq_32(cur_asset, st.dst_asset) && !st.steps.is_empty() {
            let better = st
                .best
                .as_ref()
                .map_or(true, |b| cur_amount > b.final_buy_out);
            if better {
                st.best = Some(MultiHopPtlcCrawlRoute {
                    total_sell_in: st.steps[0].sell_in,
                    final_buy_out: cur_amount,
                    steps: st.steps.clone(),
                });
            }
            return;
        }
        if st.steps.len() >= st.max_hops {
            return;
        }
        for (idx, pool) in st.pools.iter().enumerate() {
            let Some((next_net, next_asset)) = pool.opposite_endpoint(cur_net, cur_asset) else {
                continue;
            };
            if st
                .visited
                .iter()
                .any(|(vn, va)| vn == next_net && ct_eq_32(va, &next_asset))
            {
                continue;
            }
            let Some(buy_out) =
                pool.quote_directed(cur_net, cur_asset, next_net, &next_asset, cur_amount)
            else {
                continue;
            };
            st.visited.push((next_net.to_string(), next_asset));
            st.steps.push(MultiHopPoolStep {
                pool_index: idx,
                pool_label: pool.pool_label.clone(),
                from_network: cur_net.to_string(),
                to_network: next_net.to_string(),
                from_asset: *cur_asset,
                to_asset: next_asset,
                sell_in: cur_amount,
                buy_out,
            });
            dfs(st, next_net, &next_asset, buy_out);
            st.steps.pop();
            st.visited.pop();
        }
    }

    let mut st = SearchState {
        pools: exchange_pools,
        dst_net: dst_network,
        dst_asset,
        max_hops,
        visited: vec![(src_network.to_string(), *src_asset)],
        steps: Vec::with_capacity(max_hops),
        best: None,
    };
    dfs(&mut st, src_network, src_asset, sell_amount);
    st.best.ok_or_else(|| {
        DreggFiRouterError::VenueRejected(
            "no intersecting native exchange-pool path connects src and dst networks".into(),
        )
    })
}

/// Cryptographic settlement record for one cleared `K`-network conservation ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettledConservationRing {
    pub clear: ConservationCycleClear,
    pub ptlc_ring_report: PtlcPathSettlementReport,
    pub minted_proceeds_notes_by_leg: Vec<Vec<(u32, DrgPool5Note)>>,
}

/// Cryptographic settlement record for one residual multi-hop `Ring71` PTLC fallback crawl across
/// intersecting exchange pools (`0` wrapped IOU tokens).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettledMultiHopPtlcCrawl {
    pub intent_id: [u8; 32],
    pub route: MultiHopPtlcCrawlRoute,
    pub ptlc_path_report: PtlcPathSettlementReport,
    pub dst_proceeds_notes: Vec<(u32, DrgPool5Note)>,
}

/// Complete report of general `K`-network conservation-cycle netting + multi-hop `Ring71` PTLC
/// fallback crawl across intersecting native exchange pools.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntersectingNetworkSettlementReport {
    pub settled_rings: Vec<SettledConservationRing>,
    pub settled_ptlc_crawls: Vec<SettledMultiHopPtlcCrawl>,
    /// Any tiny sub-bucket dust (`< min_bucket_unit`) retained safely inside source shielded vaults.
    pub remaining_shielded_dust_by_intent: Vec<u64>,
    pub max_cycle_len_cleared: usize,
    pub max_ptlc_crawl_hops: usize,
    pub max_ptlc_witness_norm_inf: u64,
    pub wrapped_iou_tokens_minted: u64,
    pub per_network_conservation_verified: bool,
}

/// Unified multi-network coordinator performing:
/// 1. General `K`-network directed conservation-cycle clearing (`K >= 2`) settled atomically via
///    closed `K`-hop `Ring71` PTLC rings (`0` external AMM footprint, `0` wrapped IOU tokens),
/// 2. Multi-hop `Ring71` PTLC fallback crawl across 4+ intersecting native exchange pools for any
///    acyclic / residual intents (verified [`PtlcHopLinkProof`] + symmetric griefing bonds at every
///    intersection Vat),
/// 3. Strict per-network native asset conservation verification + canonical power-of-2 bucketed
///    `DRGPOOL5` + `DRGDISC2` proceeds publication.
pub struct IntersectingNetworkCycleAndPtlcRouter {
    pub planner: DreggFiPrivacyPlanner,
    pub ptlc_crs: PtlcHopLinkCrs,
    pub max_cycle_len: usize,
    pub max_crawl_hops: usize,
    pub timelock_delta_slots: u64,
    pub min_grief_bond_bps: u16,
}

impl IntersectingNetworkCycleAndPtlcRouter {
    pub fn new(
        policy: DenominationPolicy,
        ptlc_crs: PtlcHopLinkCrs,
        max_cycle_len: usize,
        max_crawl_hops: usize,
        timelock_delta_slots: u64,
        min_grief_bond_bps: u16,
    ) -> Result<Self, DreggFiRouterError> {
        if max_cycle_len < 2 || max_crawl_hops == 0 || timelock_delta_slots == 0 || min_grief_bond_bps > 10_000 {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid IntersectingNetworkCycleAndPtlcRouter config",
            ));
        }
        Ok(Self {
            planner: DreggFiPrivacyPlanner::new(policy)?,
            ptlc_crs,
            max_cycle_len,
            max_crawl_hops,
            timelock_delta_slots,
            min_grief_bond_bps,
        })
    }

    fn mint_bucketed_dst_notes(
        &self,
        dst_pool: &mut ChainShieldedPool,
        asset_id: [u8; 32],
        total_proceeds: u64,
        recipient: &WalletPublicDescriptor,
        tag_label: &[u8],
    ) -> Result<Vec<(u32, DrgPool5Note)>, DreggFiRouterError> {
        let split = self.planner.split_into_canonical_buckets(total_proceeds)?;
        let mut notes =
            Vec::with_capacity(split.buckets.len() + usize::from(split.shielded_change > 0));
        for &amt in &split.buckets {
            let salt = draw_os_bytes::<24>()?;
            notes.push(DrgPool5Note::standard(asset_id, amt, recipient.owner_root, salt));
        }
        if split.shielded_change > 0 {
            let salt = draw_os_bytes::<24>()?;
            notes.push(DrgPool5Note::standard(
                asset_id,
                split.shielded_change,
                recipient.owner_root,
                salt,
            ));
        }
        let next_leaf = u64::from(dst_pool.tree().len());
        let dst_scope = dst_pool.pool_scope();
        let mut memos = Vec::with_capacity(notes.len());
        for (i, note) in notes.iter().enumerate() {
            let memo = seal_dreggfi_discovery_memo(
                &recipient.ek_1024,
                &recipient.dir_id,
                &dst_scope,
                note,
                next_leaf + (i as u64),
                tag_label,
            )?;
            memos.push(memo);
        }
        let inserted = dst_pool.settle_shielded_proceeds(&asset_id, &notes)?;
        for memo in memos {
            dst_pool.publish_memo(memo);
        }
        Ok(inserted)
    }

    /// Execute Stage 1 (general `K`-network conservation-cycle ring clearing) + Stage 2 (multi-hop
    /// `Ring71` PTLC fallback crawl across intersecting native exchange pools) + Stage 3 (strict
    /// per-network native conservation audit) with:
    /// - Mandatory per-note `Pool5JoinSplit` funding & ownership verification,
    /// - Atomic source nullifier consumption, and
    /// - **100% transactional rollback** across all `shielded_pools` and `exchange_pools` on any
    ///   error.
    pub fn settle_cycles_and_multihop_ptlc_with_rng(
        &self,
        shielded_pools: &mut BTreeMap<String, ChainShieldedPool>,
        exchange_pools: &mut [IntersectingExchangePool],
        intents: &[ShieldedNetworkIntent],
        base_expiry_slot: u64,
        rng: &mut XofRng,
    ) -> Result<IntersectingNetworkSettlementReport, DreggFiRouterError> {
        let snap_pools = shielded_pools.clone();
        let snap_ex_reserves: Vec<(u64, u64)> = exchange_pools
            .iter()
            .map(|p| (p.reserve_a, p.reserve_b))
            .collect();

        let res = self.settle_cycles_and_multihop_ptlc_inner(
            shielded_pools,
            exchange_pools,
            intents,
            base_expiry_slot,
            rng,
        );
        if res.is_err() {
            *shielded_pools = snap_pools;
            for (ex, &(ra, rb)) in exchange_pools.iter_mut().zip(snap_ex_reserves.iter()) {
                ex.reserve_a = ra;
                ex.reserve_b = rb;
            }
        }
        res
    }

    fn settle_cycles_and_multihop_ptlc_inner(
        &self,
        shielded_pools: &mut BTreeMap<String, ChainShieldedPool>,
        exchange_pools: &mut [IntersectingExchangePool],
        intents: &[ShieldedNetworkIntent],
        base_expiry_slot: u64,
        rng: &mut XofRng,
    ) -> Result<IntersectingNetworkSettlementReport, DreggFiRouterError> {
        if intents.is_empty() {
            return Err(DreggFiRouterError::InvalidConfig(
                "settle_cycles_and_multihop_ptlc requires at least one intent",
            ));
        }

        // Phase 0: Pre-validate EVERY intent's recipient descriptor, pools, uniqueness, and
        // cryptographic source-note ownership (`Pool5JoinSplit` ZK proof) BEFORE any state mutation.
        let mut seen_intent_ids: HashSet<[u8; 32]> = HashSet::with_capacity(intents.len());
        let mut seen_batch_nullifiers: HashSet<[u8; 32]> = HashSet::with_capacity(intents.len() * 2);
        for intent in intents {
            if !seen_intent_ids.insert(intent.intent_id) {
                return Err(DreggFiRouterError::TamperDetected(
                    "duplicate intent_id in network clearing batch".into(),
                ));
            }
            intent.recipient.verify()?;
            if intent.sell_amount == 0 || intent.min_buy_amount == 0 {
                return Err(DreggFiRouterError::InvalidConfig(
                    "ShieldedNetworkIntent requires positive sell_amount and min_buy_amount",
                ));
            }
            let src_pool = shielded_pools
                .get(&intent.src_network)
                .ok_or(DreggFiRouterError::InvalidConfig(
                    "intent references unknown src_network shielded pool",
                ))?;
            let dst_pool = shielded_pools
                .get(&intent.dst_network)
                .ok_or(DreggFiRouterError::InvalidConfig(
                    "intent references unknown dst_network shielded pool",
                ))?;

            match &intent.funding_auth {
                ShieldedIntentFundingAuth::JoinSplit {
                    statement,
                    proof,
                    depth,
                    tier,
                    relayer_terms,
                    input_note_cm,
                    input_leaf_idx,
                } => {
                    if *depth != src_pool.depth() {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof depth does not match src_pool depth".into(),
                        ));
                    }
                    if !ct_eq_32(&statement.pool_scope, &src_pool.pool_scope()) {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof pool_scope mismatch".into(),
                        ));
                    }
                    if !src_pool.is_known_root(&statement.pool_root) {
                        return Err(Pool5Error::UnknownRoot.into());
                    }
                    if src_pool.leaf_commitment(u64::from(*input_leaf_idx)) != Some(*input_note_cm) {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent source note commitment not found at input_leaf_idx".into(),
                        ));
                    }
                    if !ct_eq_32(&statement.pub_asset, &intent.src_asset)
                        || statement.public_withdraw_amount != intent.sell_amount
                        || statement.relayer_fee != 0
                        || relayer_terms.public_withdraw_amount != intent.sell_amount
                        || relayer_terms.relayer_fee != 0
                    {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof asset/amount does not match intent".into(),
                        ));
                    }
                    if !ct_eq_32(&relayer_terms.target_chain_scope, &dst_pool.pool_scope()) {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof target_chain_scope does not match dst_pool".into(),
                        ));
                    }
                    let expected_bind = network_intent_binding_digest(
                        &intent.intent_id,
                        intent.principal_id,
                        &intent.src_network,
                        &intent.dst_network,
                        &intent.src_asset,
                        &intent.dst_asset,
                        intent.sell_amount,
                        intent.min_buy_amount,
                        &intent.recipient,
                        &intent.payer_sk.pk,
                    );
                    if !ct_eq_32(&relayer_terms.recipient, &expected_bind) {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof does not authorize payer_sk / recipient / terms".into(),
                        ));
                    }
                    let expected_memo = tshake32(&[
                        b"DREGGFI/NET-INTENT-MEMO/v1",
                        &expected_bind,
                        input_note_cm,
                        &u64::from(*input_leaf_idx).to_le_bytes(),
                    ]);
                    if !ct_eq_32(&relayer_terms.memo_hash, &expected_memo) {
                        return Err(DreggFiRouterError::TamperDetected(
                            "intent funding proof memo_hash does not bind input note".into(),
                        ));
                    }
                    if src_pool.is_nullifier_spent(&statement.nf0)
                        || src_pool.is_nullifier_spent(&statement.nf1)
                        || !seen_batch_nullifiers.insert(statement.nf0)
                        || !seen_batch_nullifiers.insert(statement.nf1)
                    {
                        return Err(Pool5Error::NullifierAlreadySpent.into());
                    }
                    verify_pool5_joinsplit(*depth, statement, relayer_terms, *tier, proof).map_err(
                        |e| {
                            DreggFiRouterError::RelayerRejected(format!(
                                "intent Pool5JoinSplit funding proof rejected: {e:?}"
                            ))
                        },
                    )?;
                }
            }
        }

        let snap_before = MultichainNativeNetworkSnapshot::capture(shielded_pools, exchange_pools);

        // Stage 1: General `K`-network directed conservation-cycle detection & PTLC-ring clearing.
        let edges: Vec<ConservationIntentEdge> =
            intents.iter().map(ShieldedNetworkIntent::to_conservation_edge).collect();
        let cycle_plan = detect_and_clear_conservation_cycles(&edges, self.max_cycle_len)
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;

        // Track which intents have had their verified source-note JoinSplit consumed (burning
        // their source nullifier & debiting their full `sell_amount` atomically ONCE per intent).
        let mut consumed_intent = vec![false; intents.len()];
        let consume_intent_once = |idx: usize,
                                   consumed: &mut [bool],
                                   pools: &mut BTreeMap<String, ChainShieldedPool>|
         -> Result<(), DreggFiRouterError> {
            if consumed[idx] {
                return Ok(());
            }
            let intent = &intents[idx];
            let src_pool = pools
                .get_mut(&intent.src_network)
                .ok_or(DreggFiRouterError::InvalidConfig("missing src shielded pool"))?;
            match &intent.funding_auth {
                ShieldedIntentFundingAuth::JoinSplit { statement, .. } => {
                    src_pool.apply_joinsplit_transition(statement)?;
                }
            }
            consumed[idx] = true;
            Ok(())
        };

        let mut settled_rings = Vec::with_capacity(cycle_plan.cleared_cycles.len());
        let mut max_witness_norm = 0u64;

        for ring in cycle_plan.cleared_cycles {
            let leg_sks: Vec<&PqSecretKey> = ring
                .legs
                .iter()
                .map(|leg| &intents[leg.edge_index].payer_sk)
                .collect();
            let ring_report = settle_conservation_cycle_with_ptlc_ring(
                &self.ptlc_crs,
                &ring,
                &leg_sks,
                base_expiry_slot,
                self.timelock_delta_slots,
                self.min_grief_bond_bps,
                rng,
            )
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            max_witness_norm = max_witness_norm.max(ring_report.max_witness_norm_inf);

            // Consume each participating intent's verified source note & nullifier atomically.
            for leg in &ring.legs {
                consume_intent_once(leg.edge_index, &mut consumed_intent, shielded_pools)?;
            }
            let mut minted_by_leg = Vec::with_capacity(ring.legs.len());
            for leg in &ring.legs {
                let dst_pool = shielded_pools
                    .get_mut(&leg.dst_network)
                    .ok_or(DreggFiRouterError::InvalidConfig("missing dst shielded pool"))?;
                let notes = self.mint_bucketed_dst_notes(
                    dst_pool,
                    leg.dst_asset,
                    leg.buy_received,
                    &intents[leg.edge_index].recipient,
                    b"dark-conservation-ring",
                )?;
                minted_by_leg.push(notes);
            }
            settled_rings.push(SettledConservationRing {
                clear: ring,
                ptlc_ring_report: ring_report,
                minted_proceeds_notes_by_leg: minted_by_leg,
            });
        }

        // Stage 2: Route every unnetted residual intent across intersecting native exchange pools
        // via an unbounded-`H` constant-norm `Ring71` PTLC path (`0` wrapped IOU tokens!).
        let mut settled_ptlc_crawls = Vec::new();
        let mut remaining_shielded_dust = vec![0u64; intents.len()];
        let mut max_crawl_hops_used = 0usize;
        let min_routable = self.planner.policy().min_bucket_unit;

        for (idx, intent) in intents.iter().enumerate() {
            let residual_sell = cycle_plan.residual_sell_by_intent[idx];
            if residual_sell == 0 {
                continue;
            }
            if residual_sell < min_routable {
                // Refund sub-bucket dust strictly inside the source shielded pool when the intent's
                // JoinSplit already escrowed `sell_amount` during Stage 1 ring clearing.
                remaining_shielded_dust[idx] = residual_sell;
                if consumed_intent[idx] {
                    let src_pool = shielded_pools
                        .get_mut(&intent.src_network)
                        .ok_or(DreggFiRouterError::InvalidConfig("missing src shielded pool"))?;
                    let dust_salt = draw_os_bytes::<24>()?;
                    let dust_note = DrgPool5Note::standard(
                        intent.src_asset,
                        residual_sell,
                        intent.recipient.owner_root,
                        dust_salt,
                    );
                    let next_leaf = u64::from(src_pool.tree().len());
                    let src_scope = src_pool.pool_scope();
                    let memo = seal_dreggfi_discovery_memo(
                        &intent.recipient.ek_1024,
                        &intent.recipient.dir_id,
                        &src_scope,
                        &dust_note,
                        next_leaf,
                        b"residual-dust-refund",
                    )?;
                    src_pool.settle_shielded_proceeds(&intent.src_asset, &[dust_note])?;
                    src_pool.publish_memo(memo);
                }
                continue;
            }
            let pro_rata_min_buy = ((u128::from(residual_sell) * u128::from(intent.min_buy_amount))
                .div_ceil(u128::from(intent.sell_amount))) as u64;
            let route = find_best_intersecting_pool_path(
                exchange_pools,
                &intent.src_network,
                &intent.src_asset,
                &intent.dst_network,
                &intent.dst_asset,
                residual_sell,
                self.max_crawl_hops,
            )?;
            if route.final_buy_out < pro_rata_min_buy {
                return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
            }

            let h = route.steps.len();
            let total_ptlc_hops = h + 1;
            let mut payer_sks: Vec<&PqSecretKey> = Vec::with_capacity(total_ptlc_hops);
            let mut descs: Vec<PtlcHopDescriptor> = Vec::with_capacity(total_ptlc_hops);
            for hop_idx in 0..total_ptlc_hops {
                let (net_label, principal, sk, bond_bps) = if hop_idx == 0 {
                    let s0 = &route.steps[0];
                    (
                        s0.from_network.clone(),
                        s0.sell_in,
                        &intent.payer_sk,
                        self.min_grief_bond_bps.max(exchange_pools[s0.pool_index].min_grief_bond_bps),
                    )
                } else {
                    let prev_step = &route.steps[hop_idx - 1];
                    let prev_pool = &exchange_pools[prev_step.pool_index];
                    (
                        prev_step.to_network.clone(),
                        prev_step.buy_out,
                        prev_pool.vat_secret_key(),
                        self.min_grief_bond_bps.max(prev_pool.min_grief_bond_bps),
                    )
                };
                let bond = ((u128::from(principal) * u128::from(bond_bps)).div_ceil(10_000)) as u64;
                let expiry = base_expiry_slot
                    .checked_add(((total_ptlc_hops - hop_idx) as u64).saturating_mul(self.timelock_delta_slots))
                    .ok_or_else(|| DreggFiRouterError::DarkCoord("PTLC crawl timelock overflow".into()))?;
                let mut msg = Vec::with_capacity(64 + net_label.len());
                msg.extend_from_slice(b"DRG/PTLC-CRAWL-HOP/v1|");
                msg.extend_from_slice(&intent.intent_id);
                msg.extend_from_slice(&(hop_idx as u32).to_le_bytes());
                msg.extend_from_slice(&(net_label.len() as u32).to_le_bytes());
                msg.extend_from_slice(net_label.as_bytes());
                msg.extend_from_slice(&principal.to_le_bytes());

                payer_sks.push(sk);
                descs.push(PtlcHopDescriptor {
                    network_label: net_label,
                    payer_pk: sk.pk.clone(),
                    payment_msg: msg,
                    escrow: PtlcEscrowTerms {
                        principal_amount: principal,
                        fee_amount: 0,
                        sender_grief_bond: bond,
                        counterparty_liveness_bond: bond,
                        min_grief_bond_bps: bond_bps,
                        timelock_expiry_slot: expiry,
                        min_timelock_delta_slots: self.timelock_delta_slots,
                    },
                });
            }

            let mut session = setup_unbounded_ptlc_path_with_rng(
                &self.ptlc_crs,
                &payer_sks,
                &descs,
                rng,
            )
            .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            let ptlc_report = execute_ptlc_path_backward(&self.ptlc_crs, &mut session)
                .map_err(|e| DreggFiRouterError::DarkCoord(format!("{e:?}")))?;
            max_witness_norm = max_witness_norm.max(ptlc_report.max_witness_norm_inf);
            max_crawl_hops_used = max_crawl_hops_used.max(h);

            // Consume intent's verified source note & nullifier if not already consumed in Stage 1.
            consume_intent_once(idx, &mut consumed_intent, shielded_pools)?;

            for step in &route.steps {
                exchange_pools[step.pool_index].apply_directed_swap(
                    &step.from_network,
                    &step.from_asset,
                    step.sell_in,
                    &step.to_network,
                    &step.to_asset,
                    step.buy_out,
                )?;
            }

            let dst_pool = shielded_pools
                .get_mut(&intent.dst_network)
                .ok_or(DreggFiRouterError::InvalidConfig("missing dst shielded pool"))?;
            let dst_notes = self.mint_bucketed_dst_notes(
                dst_pool,
                intent.dst_asset,
                route.final_buy_out,
                &intent.recipient,
                b"ptlc-multihop-crawl",
            )?;

            settled_ptlc_crawls.push(SettledMultiHopPtlcCrawl {
                intent_id: intent.intent_id,
                route,
                ptlc_path_report: ptlc_report,
                dst_proceeds_notes: dst_notes,
            });
        }

        // Stage 3: Strict per-network native conservation audit (`0` wrapped IOU tokens!).
        let snap_after = MultichainNativeNetworkSnapshot::capture(shielded_pools, exchange_pools);
        audit_native_network_conservation(&snap_before, &snap_after)?;

        Ok(IntersectingNetworkSettlementReport {
            settled_rings,
            settled_ptlc_crawls,
            remaining_shielded_dust_by_intent: remaining_shielded_dust,
            max_cycle_len_cleared: cycle_plan.max_cycle_len_cleared,
            max_ptlc_crawl_hops: max_crawl_hops_used,
            max_ptlc_witness_norm_inf: max_witness_norm,
            wrapped_iou_tokens_minted: 0,
            per_network_conservation_verified: true,
        })
    }
}

#[cfg(test)]
mod blitz_tests;
