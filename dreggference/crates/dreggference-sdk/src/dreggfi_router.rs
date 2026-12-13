// SPDX-License-Identifier: AGPL-3.0-or-later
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
//! 3. **Multi-Venue External Liquidity Adapters:** Routes strictly the unnetted residual across
//!    [`SolanaAmmAdapter`] (atomic `DRGPOOL5` flash-fill instruction synthesis),
//!    [`EvmAmmAdapter`] (EVM multichain vault settlement digest + reserve conservation), and
//!    [`PqTlsnOtcAdapter`] (general `(t, N)` post-quantum notary-committee `pqtlsn/statement` v1
//!    attested fiat/OTC quotes with classical TLS downgrade refusal and `DRGLINK/BUS/v1` binding).
//! 4. **1-Tap FaceID-PRF Client & Gasless Relayer ([`DreggFiClientWallet`],
//!    [`GaslessInterchainRelayer`]):** Derives post-quantum spend/viewing/`ML-KEM-1024` keys from
//!    32-byte WebAuthn `prf` secrets, submits gasless cross-chain `ShieldedCoReceipt` swaps paying
//!    relayer fees strictly via in-circuit shielded notes, and synchronizes Chain B proceeds via
//!    `DRGDISC2` 2-byte ephemeral blinded FMD hints (`99.9985%` skip rate before `ML-KEM-1024`
//!    decapsulation).

use std::collections::{BTreeMap, HashSet};
use std::time::Instant;

use dreggference_wire::coreceipt_flash::{
    bus_port_commitment, coreceipt_fill_bus_words_80b, coreceipt_fill_key,
    CoReceiptFlashError, FlashBeginCoReceiptFillArgs, FlashSettleCoReceiptFillArgs,
    PartialFillCoReceipt, ShieldedCoReceiptTerms,
    SCHEMA_CORECEIPT_FILL_V1, SCHEMA_PQTLSN_ORACLE_V1,
};
use dreggference_wire::interchain::{evm_pool_scope, layerless_spine_scope, pqtlsn_rail_scope};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_scope, DrgPool5Note, Pool5Error, SparsePool5Tree,
    POOL5_NOTE_PREIMAGE_LEN,
};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_vk, prove_pool5_joinsplit, verify_pool5_joinsplit, Pool5JoinSplitInput,
    Pool5JoinSplitPublic, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
};
use dsig_dark_coord::dark_fba::{self, Custodian, Order as DarkOrder, OwnerKey};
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
use panzk_zktls::pqtlsn_bridge::{
    jorts_ev80_verify, pq_seat_key_hash, PqGroupPolicy, PqSeatScheme, PqTlsnCommittee,
    PqTlsnSeatEndorsement, PqTlsnWireStatement, JORTS_EV80_PK_LEN,
    PQTLSN_STATEMENT_MLDSA_CONTEXT,
};
use panzk_zkvm::bushel_host::PrincipalId;
use panzk_zkvm::co_receipt::pqtlsn_statement_commit48;
use panzk_zkvm::dark_batch::{
    dark_clearing_vector, verify_dark_fba_settlement, DarkAuction, DarkBatchError,
    DarkFbaSettlement, DarkFillOpening, DarkSettled, DarkSettlementTerms, Flows,
};
use solana_address::Address;
use zeroize::Zeroizing;

use crate::coreceipt_flash::build_atomic_flash_fill_instructions;

/// Canonical wire magic for a `DRGPOOL5` note-discovery payload inside a `DRGDISC2` envelope.
/// Matches `panzk_passkey_wasm::pool5::POOL5_MEMO_MAGIC` byte-for-byte.
pub const DREGGFI_MEMO_MAGIC: &[u8; 8] = b"DRGPM5\x01\0";
/// Fixed prefix bytes of a `DRGPM5` memo payload: `magic(8) || note_preimage(135) || leaf_idx(8)`.
pub const DREGGFI_MEMO_FIXED_LEN: usize = 8 + POOL5_NOTE_PREIMAGE_LEN + 8;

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

/// Live in-memory `DRGPOOL5` multi-asset shielded pool ledger on one [`ChainDomain`]:
/// tracks the 4-ary `TurboSHAKE256` Merkle tree, root history, spent nullifier guard set,
/// per-asset vault liabilities, and published `DRGDISC2` discovery envelopes.
#[derive(Clone)]
pub struct ChainShieldedPool {
    chain: ChainDomain,
    pool_scope: [u8; 32],
    tree: SparsePool5Tree,
    known_roots: Vec<[u8; 32]>,
    spent_nullifiers: HashSet<[u8; 32]>,
    vault_balances: BTreeMap<[u8; 32], u64>,
    published_memos: Vec<Vec<u8>>,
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
            known_roots: vec![initial_root],
            spent_nullifiers: HashSet::new(),
            vault_balances: BTreeMap::new(),
            published_memos: Vec::new(),
        })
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
        &self.known_roots
    }

    pub fn is_known_root(&self, root: &[u8; 32]) -> bool {
        self.known_roots.iter().any(|r| ct_eq_32(r, root))
    }

    pub fn is_nullifier_spent(&self, nf: &[u8; 32]) -> bool {
        self.spent_nullifiers.contains(nf)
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

    /// Deposit public funds into this chain's shielded vault and insert the `135 B` note.
    pub fn deposit_note(
        &mut self,
        note: DrgPool5Note,
    ) -> Result<(u32, [u8; 32]), DreggFiRouterError> {
        if note.amount == 0 {
            return Err(DreggFiRouterError::InvalidConfig(
                "deposit note amount must be positive",
            ));
        }
        let bal = self.vault_balances.entry(note.asset_id).or_insert(0);
        *bal = bal.checked_add(note.amount).ok_or(Pool5Error::Overflow)?;
        let (leaf_idx, new_root) = self.tree.insert(note.commitment()).ok_or(Pool5Error::PoolFull)?;
        self.known_roots.push(new_root);
        Ok((leaf_idx, new_root))
    }

    /// Apply a verified gasless `Pool5JoinSplit` statement: check scope, root, and nullifier
    /// freshness, debit `public_withdraw_amount + relayer_fee` of `pub_asset`, burn both
    /// nullifiers, and insert `cm_out0`/`cm_out1`. Every check runs before any mutation, so an
    /// `Err` leaves the pool untouched.
    pub fn apply_joinsplit_transition(
        &mut self,
        stmt: &Pool5JoinSplitPublic,
    ) -> Result<([u32; 2], [u8; 32]), DreggFiRouterError> {
        if !ct_eq_32(&stmt.pool_scope, &self.pool_scope) {
            return Err(DreggFiRouterError::TamperDetected(
                "joinsplit statement pool_scope does not match this pool".into(),
            ));
        }
        if !self.is_known_root(&stmt.pool_root) {
            return Err(Pool5Error::UnknownRoot.into());
        }
        if stmt.nf0 == [0u8; 32] || stmt.nf1 == [0u8; 32] {
            return Err(Pool5Error::ZeroNullifier.into());
        }
        if ct_eq_32(&stmt.nf0, &stmt.nf1) {
            return Err(Pool5Error::DuplicateNullifier.into());
        }
        if self.spent_nullifiers.contains(&stmt.nf0) || self.spent_nullifiers.contains(&stmt.nf1) {
            return Err(Pool5Error::NullifierAlreadySpent.into());
        }
        let pub_out = stmt
            .public_withdraw_amount
            .checked_add(stmt.relayer_fee)
            .ok_or(Pool5Error::Overflow)?;
        let new_bal = if pub_out > 0 {
            Some(
                self.vault_balance(&stmt.pub_asset)
                    .checked_sub(pub_out)
                    .ok_or(Pool5Error::InsufficientVaultFunds)?,
            )
        } else {
            None
        };
        let capacity = 1u64 << (2 * self.tree.depth());
        if u64::from(self.tree.len()) + 2 > capacity {
            return Err(Pool5Error::PoolFull.into());
        }

        if let Some(bal) = new_bal {
            self.vault_balances.insert(stmt.pub_asset, bal);
        }
        self.spent_nullifiers.insert(stmt.nf0);
        self.spent_nullifiers.insert(stmt.nf1);
        let mut indices = [0u32; 2];
        for (i, cm) in [stmt.cm_out0, stmt.cm_out1].into_iter().enumerate() {
            let (idx, root) = self.tree.insert(cm).ok_or(Pool5Error::PoolFull)?;
            indices[i] = idx;
            self.known_roots.push(root);
        }
        Ok((indices, self.current_root()))
    }

    /// Consume a single `ShieldedCoReceipt` nullifier, release `sold_amount` from the sell vault
    /// (for flash settlement or cross-chain accounting), and optionally insert a chained
    /// `RemainderCoReceiptNote` commitment.
    pub fn consume_coreceipt_note(
        &mut self,
        pool_root: &[u8; 32],
        nullifier: [u8; 32],
        sell_asset: &[u8; 32],
        sold_amount: u64,
        remainder_note: Option<DrgPool5Note>,
    ) -> Result<(Option<u32>, [u8; 32]), DreggFiRouterError> {
        if !self.is_known_root(pool_root) {
            return Err(Pool5Error::UnknownRoot.into());
        }
        if nullifier == [0u8; 32] {
            return Err(Pool5Error::ZeroNullifier.into());
        }
        if self.spent_nullifiers.contains(&nullifier) {
            return Err(Pool5Error::NullifierAlreadySpent.into());
        }
        let capacity = 1u64 << (2 * self.tree.depth());
        if remainder_note.is_some() && u64::from(self.tree.len()) + 1 > capacity {
            return Err(Pool5Error::PoolFull.into());
        }
        let bal = self.vault_balances.entry(*sell_asset).or_insert(0);
        *bal = bal
            .checked_sub(sold_amount)
            .ok_or(Pool5Error::InsufficientVaultFunds)?;
        self.spent_nullifiers.insert(nullifier);
        let rem_idx = if let Some(rem) = remainder_note {
            let (idx, root) = self.tree.insert(rem.commitment()).ok_or(Pool5Error::PoolFull)?;
            self.known_roots.push(root);
            Some(idx)
        } else {
            None
        };
        Ok((rem_idx, self.current_root()))
    }

    /// Credit incoming settlement proceeds into this chain's shielded vault and insert all
    /// bucketed shielded output notes.
    pub fn settle_shielded_proceeds(
        &mut self,
        buy_asset: &[u8; 32],
        notes: &[DrgPool5Note],
    ) -> Result<Vec<(u32, DrgPool5Note)>, DreggFiRouterError> {
        let mut total: u64 = 0;
        for note in notes {
            if !ct_eq_32(&note.asset_id, buy_asset) {
                return Err(Pool5Error::AssetMismatch.into());
            }
            if note.amount == 0 {
                return Err(DreggFiRouterError::InvalidConfig(
                    "proceeds note amount must be positive",
                ));
            }
            total = total.checked_add(note.amount).ok_or(Pool5Error::Overflow)?;
        }
        let bal = self.vault_balances.entry(*buy_asset).or_insert(0);
        *bal = bal.checked_add(total).ok_or(Pool5Error::Overflow)?;
        let mut inserted = Vec::with_capacity(notes.len());
        for &note in notes {
            let (idx, root) = self.tree.insert(note.commitment()).ok_or(Pool5Error::PoolFull)?;
            self.known_roots.push(root);
            inserted.push((idx, note));
        }
        Ok(inserted)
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
                buckets.push((1u64 << bit) * u);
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
        while buckets.len() < self.policy.max_buckets && attempts < self.policy.max_buckets * 4 {
            attempts += 1;
            let splittable: Vec<usize> = buckets
                .iter()
                .enumerate()
                .filter_map(|(i, &b)| (b >= 2 * u).then_some(i))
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
        if residual_external_amount == 0 {
            return Ok(ResidualRoutingPlan {
                original_order_amount,
                dark_cow_netted_amount,
                residual_external_amount: 0,
                tranches: Vec::new(),
                unroutable_shielded_change: 0,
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

        let u = self.policy.min_bucket_unit;
        let split = self.split_into_canonical_buckets_with_rng(residual_external_amount, rng)?;
        let mut raw_chunks = split.buckets;
        let unroutable_shielded_change = split.shielded_change;
        if raw_chunks.is_empty() {
            return Err(DreggFiRouterError::VenueRejected(
                "residual_external_amount is smaller than min_bucket_unit".into(),
            ));
        }

        // Enforce >= min_tranches when residual allows splitting without violating min_lot or u.
        let floor_chunk = min_lot.max(u);
        while raw_chunks.len() < self.policy.min_tranches {
            let Some((idx, &val)) = raw_chunks
                .iter()
                .enumerate()
                .filter(|(_, &v)| v >= 2 * floor_chunk && (v / 2) % u == 0)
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
            } else {
                rng.next_u64() % (span_ms + 1)
            };
            let delay_ms = self.policy.min_batch_delay_ms + jitter;
            let target_slot = base_slot + delay_ms / self.policy.slot_duration_ms;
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

        let routed_sum: u64 = tranches.iter().map(|t| t.sell_amount).sum();
        if routed_sum + unroutable_shielded_change != residual_external_amount {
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
                    let limit_price = terms.price(o.limit_tick).unwrap_or(terms.tick_base);
                    let residual_sell = if o.buy_good {
                        u64::from(o.lots).saturating_mul(limit_price)
                    } else {
                        u64::from(o.lots).saturating_mul(terms.lot_size)
                    };
                    DarkCoWOrderResult {
                        slot: slot as u32,
                        order_id: o.order_id,
                        principal_id: o.principal_id,
                        buy_good: o.buy_good,
                        submitted_lots: o.lots,
                        netted_lots: 0,
                        residual_lots: o.lots,
                        netted_good_amount: 0,
                        netted_quote_amount: 0,
                        residual_sell_amount: residual_sell,
                    }
                })
                .collect();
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
            let residual_lots = o.lots.saturating_sub(fill_lots);
            let netted_good = u64::from(fill_lots)
                .checked_mul(terms.lot_size)
                .ok_or(Pool5Error::Overflow)?;
            let netted_quote = u64::from(fill_lots)
                .checked_mul(clearing_price)
                .ok_or(Pool5Error::Overflow)?;
            let residual_sell = if o.buy_good {
                u64::from(residual_lots)
                    .checked_mul(clearing_price)
                    .ok_or(Pool5Error::Overflow)?
            } else {
                u64::from(residual_lots)
                    .checked_mul(terms.lot_size)
                    .ok_or(Pool5Error::Overflow)?
            };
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
                residual_sell_amount: residual_sell,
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
    /// Venue-specific settlement binding (`C_bus` / Solana tx hash / EVM settlement digest).
    pub settlement_digest: [u8; 32],
    /// Optional 48-byte `DRGLINK/BUS/v1` commitment (`pqtlsn` oracle / LayerlessSpine link).
    pub bus_commit48: Option<[u8; 48]>,
    /// Serialized Solana v1 flash-fill transaction size (`<= 4,096 B`) when executed on Solana.
    pub solana_v1_tx_bytes: Option<usize>,
}

/// Unified interface implemented by external liquidity venues routed for unnetted residuals.
pub trait ExternalLiquidityVenue {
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

/// Constant-product Solana AMM adapter synthesizing real atomic `DRGPOOL5` flash-fill
/// `4,096 B` Solana v1 transaction bundles (`FLASH_BEGIN_CORECEIPT_FILL` -> swap -> `FLASH_SETTLE`).
pub struct SolanaAmmAdapter {
    pub venue_id: String,
    pub chain: ChainDomain,
    pub asset_a: [u8; 32],
    pub asset_b: [u8; 32],
    pub reserve_a: u64,
    pub reserve_b: u64,
    pub fee_bps: u16,
    pub program_id: Address,
    pub verifier_program: Address,
    pub solver_pubkey: Address,
    pub pool_id: [u8; 32],
}

impl SolanaAmmAdapter {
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
        if ct_eq_32(&asset_a, &asset_b) || reserve_a == 0 || reserve_b == 0 || fee_bps >= 10_000 {
            return Err(DreggFiRouterError::InvalidConfig(
                "invalid SolanaAmmAdapter parameters",
            ));
        }
        Ok(Self {
            venue_id: venue_id.into(),
            chain,
            asset_a,
            asset_b,
            reserve_a,
            reserve_b,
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

impl ExternalLiquidityVenue for SolanaAmmAdapter {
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
                "SolanaAmmAdapter pair mismatch".into(),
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
        terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let Some((a_to_b, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "SolanaAmmAdapter pair mismatch".into(),
            ));
        };
        let (buy_out, _) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        if buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        // Synthesize and verify the real Solana SIMD-0385 v1 atomic flash-fill bundle fits 4,096 B.
        let r_bus = draw_os_bytes::<32>()?;
        let bus_words = coreceipt_fill_bus_words_80b(sell_asset, buy_asset, sell_amount, min_buy_out);
        let c_bus = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_words, &r_bus)
            .ok_or_else(|| DreggFiRouterError::VenueRejected("C_bus computation failed".into()))?;

        let mut tx_terms = *terms;
        tx_terms.sell_mint = *sell_asset;
        tx_terms.buy_mint = *buy_asset;
        tx_terms.predicate_vk_digest = [0u8; 32];
        tx_terms.linked_context_digest = [0u8; 32];
        let begin_args = FlashBeginCoReceiptFillArgs {
            pool_root: self.chain.pool_scope(),
            nullifier: *nullifier,
            terms: tx_terms,
            rem_sell_before: sell_amount,
            sold_amount: sell_amount,
            buy_delivered: buy_out,
            buy_proceeds_cm: *buy_proceeds_cm,
            remainder_cm: *remainder_cm,
            bus_port_commit: c_bus,
            sell_decimals: 6,
            mmr_link: None,
        };
        let settle_args = FlashSettleCoReceiptFillArgs {
            buy_delivered: buy_out,
            buy_decimals: 6,
        };
        let tok_prog = crate::token_2022_program_address();
        let solver_sell_tok = Address::new_from_array(tshake32(&[b"SOL_SELL_TOK", sell_asset]));
        let solver_buy_tok = Address::new_from_array(tshake32(&[b"SOL_BUY_TOK", buy_asset]));
        let stage_pda = Address::new_from_array(tshake32(&[b"SOL_STAGE", nullifier, &now_slot.to_le_bytes()]));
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

        if a_to_b {
            self.reserve_a = self.reserve_a.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_b = self.reserve_b.checked_sub(buy_out).ok_or(Pool5Error::InsufficientVaultFunds)?;
        } else {
            self.reserve_b = self.reserve_b.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_a = self.reserve_a.checked_sub(buy_out).ok_or(Pool5Error::InsufficientVaultFunds)?;
        }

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
        })
    }

    fn reserves(&self) -> BTreeMap<[u8; 32], u64> {
        let mut m = BTreeMap::new();
        m.insert(self.asset_a, self.reserve_a);
        m.insert(self.asset_b, self.reserve_b);
        m
    }
}

/// Constant-product EVM AMM adapter settling directly into an EVM multichain vault domain.
pub struct EvmAmmAdapter {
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

impl EvmAmmAdapter {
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
                "invalid EvmAmmAdapter parameters",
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

impl ExternalLiquidityVenue for EvmAmmAdapter {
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
                "EvmAmmAdapter pair mismatch".into(),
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
        _terms: &ShieldedCoReceiptTerms,
        nullifier: &[u8; 32],
        buy_proceeds_cm: &[u8; 32],
        _remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let Some((a_to_b, r_in, r_out)) = self.pair_reserves(sell_asset, buy_asset) else {
            return Err(DreggFiRouterError::VenueRejected(
                "EvmAmmAdapter pair mismatch".into(),
            ));
        };
        let (buy_out, _) = cpmm_quote(r_in, r_out, sell_amount, self.fee_bps)?;
        if buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        if a_to_b {
            self.reserve_a = self.reserve_a.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_b = self.reserve_b.checked_sub(buy_out).ok_or(Pool5Error::InsufficientVaultFunds)?;
        } else {
            self.reserve_b = self.reserve_b.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
            self.reserve_a = self.reserve_a.checked_sub(buy_out).ok_or(Pool5Error::InsufficientVaultFunds)?;
        }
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
        let commit48 = pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &quote.wire_statement);
        Ok((c_bus32, commit48))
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
        self.verify_quote_attestation(&self.active_quote)?;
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
        Ok(ExternalVenueQuote {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::PqTlsnOtc,
            chain: self.chain(),
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_out,
            fee_paid: 0,
            max_sell_capacity: self.max_sell_capacity(sell_asset, buy_asset),
        })
    }

    fn execute_fill(
        &mut self,
        sell_asset: &[u8; 32],
        buy_asset: &[u8; 32],
        sell_amount: u64,
        min_buy_out: u64,
        now_slot: u64,
        _terms: &ShieldedCoReceiptTerms,
        _nullifier: &[u8; 32],
        _buy_proceeds_cm: &[u8; 32],
        _remainder_cm: &[u8; 32],
    ) -> Result<ExternalVenueExecution, DreggFiRouterError> {
        let (c_bus32, commit48) = self.verify_quote_attestation(&self.active_quote)?;
        let q = self.quote(sell_asset, buy_asset, sell_amount, now_slot)?;
        if q.buy_out < min_buy_out {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered.into());
        }
        self.remaining_quote_sell -= sell_amount;
        let sell_bal = self.inventory.entry(*sell_asset).or_insert(0);
        *sell_bal = sell_bal.checked_add(sell_amount).ok_or(Pool5Error::Overflow)?;
        let buy_bal = self.inventory.entry(*buy_asset).or_insert(0);
        *buy_bal = buy_bal
            .checked_sub(q.buy_out)
            .ok_or(Pool5Error::InsufficientVaultFunds)?;
        Ok(ExternalVenueExecution {
            venue_id: self.venue_id.clone(),
            venue_kind: ExternalVenueKind::PqTlsnOtc,
            chain: self.chain(),
            sell_asset: *sell_asset,
            buy_asset: *buy_asset,
            sell_amount,
            buy_delivered: q.buy_out,
            settlement_digest: c_bus32,
            bus_commit48: Some(commit48),
            solana_v1_tx_bytes: None,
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

/// Encode `DRGPM5\x01\0 || note_preimage(135) || leaf_idx(8 LE) || app_metadata` and seal it into
/// a fixed `2,126 B` (`512 B`-bucket-padded) `DRGDISC2` FIPS 203 `ML-KEM-1024` discovery envelope
/// using fresh OS `/dev/urandom` encapsulation entropy.
///
/// Wire-identical to `panzk_passkey_wasm::pool5::seal_pool5_discovery_memo`.
pub fn seal_dreggfi_discovery_memo(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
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
    pt.extend_from_slice(&note.preimage());
    pt.extend_from_slice(&leaf_idx.to_le_bytes());
    pt.extend_from_slice(app_metadata);
    let env = seal_note_discovery(recipient_ek_1024, recipient_dir_id, &pt)
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))?;
    env.encode()
        .map_err(|e| DreggFiRouterError::Passkey(format!("{e:?}")))
}

/// Seal a `DRGDISC2` discovery envelope mixing caller/host entropy with OS CSPRNG + monotonic counter.
pub fn seal_dreggfi_discovery_memo_with_seed(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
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

/// Performance and privacy metrics from a sublinear `DRGDISC2` 2-byte ephemeral FMD wallet scan.
#[derive(Clone, Debug, PartialEq)]
pub struct FmdWalletSyncReport {
    pub total_envelopes_scanned: usize,
    pub foreign_envelopes_scanned: usize,
    pub hint_skipped: usize,
    pub hint_matched: usize,
    pub mlkem_decapsulations: usize,
    pub false_positive_hints: usize,
    pub discovered_notes: Vec<DiscoveredInterchainNote>,
    /// Empirical skip rate across foreign envelopes (theoretical `65,535 / 65,536 = 99.998474%`).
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

impl DreggFiClientWallet {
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

    /// Scan serialized `DRGDISC2` envelopes using 2-byte ephemeral blinded FMD hints
    /// (`compute_ephemeral_hint_tag`), skipping `~99.9985%` (`65,535 / 65,536`) of foreign
    /// envelopes in `O(1)` before executing FIPS 203 `ML-KEM-1024` decapsulation.
    pub fn scan_chain_memos_fmd(
        &self,
        pool_scope: &[u8; 32],
        envelopes: &[&[u8]],
    ) -> FmdWalletSyncReport {
        let started = Instant::now();
        let my_dir_id = self.custody.dir_id();
        let my_owner_root = self.owner_root();
        let mut hint_skipped = 0usize;
        let mut hint_matched = 0usize;
        let mut mlkem_decapsulations = 0usize;
        let mut false_positive_hints = 0usize;
        let mut discovered_notes = Vec::new();

        for (memo_index, raw) in envelopes.iter().enumerate() {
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
            let expected_hint = compute_ephemeral_hint_tag(&my_dir_id, kem_ct);
            if ((hint_tag[0] ^ expected_hint[0]) | (hint_tag[1] ^ expected_hint[1])) != 0 {
                hint_skipped += 1;
                continue;
            }
            hint_matched += 1;
            let Ok(env) = NoteDiscoveryEnvelope::decode(raw) else {
                false_positive_hints += 1;
                continue;
            };
            mlkem_decapsulations += 1;
            let Ok(pt) = self.custody.open_note_discovery(&env) else {
                false_positive_hints += 1;
                continue;
            };
            if pt.len() < DREGGFI_MEMO_FIXED_LEN || &pt[0..8] != DREGGFI_MEMO_MAGIC {
                false_positive_hints += 1;
                continue;
            }
            let pre: &[u8; POOL5_NOTE_PREIMAGE_LEN] =
                pt[8..8 + POOL5_NOTE_PREIMAGE_LEN].try_into().unwrap();
            let Some(note) = DrgPool5Note::from_preimage(pre) else {
                false_positive_hints += 1;
                continue;
            };
            let leaf_idx = u64::from_le_bytes(
                pt[8 + POOL5_NOTE_PREIMAGE_LEN..DREGGFI_MEMO_FIXED_LEN]
                    .try_into()
                    .unwrap(),
            );
            let app_metadata = pt[DREGGFI_MEMO_FIXED_LEN..].to_vec();
            let commitment = note.commitment();
            let nullifier = if ct_eq_32(&note.owner_root, &my_owner_root) {
                pool5_nullifier(self.custody.sk_spend(), &commitment, leaf_idx, pool_scope)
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
                pool5_nullifier(&fk, &commitment, leaf_idx, pool_scope)
            } else {
                false_positive_hints += 1;
                continue;
            };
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
        let total = envelopes.len();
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
            total_envelopes_scanned: total,
            foreign_envelopes_scanned: foreign,
            hint_skipped,
            hint_matched,
            mlkem_decapsulations,
            false_positive_hints,
            discovered_notes,
            foreign_skip_rate_pct,
            theoretical_skip_rate_pct: (65_535.0 / 65_536.0) * 100.0,
            total_elapsed_us,
            us_per_envelope,
        }
    }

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

/// Top-level Interchain DreggFi Coordinator combining [`DreggFiPrivacyPlanner`] and
/// [`InterchainCoWNetter`] over multi-chain `DRGPOOL5` pools and multi-venue external liquidity.
pub struct InterchainDreggFiCoordinator {
    pub planner: DreggFiPrivacyPlanner,
    pub netter: InterchainCoWNetter,
}

impl InterchainDreggFiCoordinator {
    pub fn new(policy: DenominationPolicy) -> Result<Self, DreggFiRouterError> {
        Ok(Self {
            planner: DreggFiPrivacyPlanner::new(policy)?,
            netter: InterchainCoWNetter,
        })
    }

    /// Mint canonical power-of-2 bucketed shielded proceeds notes (+ shielded change if any) onto
    /// `dst_pool` and publish a fixed `2,126 B` `DRGDISC2` discovery envelope for every note.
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
        let inserted = dst_pool.settle_shielded_proceeds(&asset_id, &notes)?;
        for &(leaf_idx, note) in &inserted {
            let memo = seal_dreggfi_discovery_memo(
                &recipient.ek_1024,
                &recipient.dir_id,
                &note,
                u64::from(leaf_idx),
                tag_label,
            )?;
            dst_pool.publish_memo(memo);
        }
        Ok(inserted)
    }

    /// Execute the full two-stage interchain privacy-preserving settlement pipeline:
    /// 1. **Stage 1 (Dark CoW Internal Netting):** Match opposing shielded orders (`sell_x_order`
    ///    on Chain A vs `peer_sell_y_order` on Chain B) inside 3-custodian `DarkFbaSettlement` at
    ///    uniform clearing price — **zero** public DEX volume for all internally netted flow!
    /// 2. **Stage 2 (Anti-Correlation Residual Multi-Venue Flash-Fill):** Split any unnetted
    ///    residual of `sell_x_order` into randomized canonical partial-fill tranches across
    ///    `venues` over jittered batch windows, enforce `PartialFillCoReceipt` slippage/expiry/
    ///    min-lot invariants, and settle canonical power-of-2 bucketed `DRGDISC2` shielded notes
    ///    onto `chain_b_pool`.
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
                &sell_x_order.terms,
                &nf_tranche,
                &step.buy_proceeds_note.commitment(),
                &rem_cm,
            )?;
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
