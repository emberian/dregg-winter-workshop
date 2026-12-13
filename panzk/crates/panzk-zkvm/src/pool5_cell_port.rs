//! Unified `DRGPOOL5` Shielded Notes ↔ `Bushel` / `Cell` `DeltaVec` Conservation Ports
//! (`Pool5CellValuePort`), matching `PanZk.Bushel.Pool5CellBridge`.
//!
//! Bridges the two value worlds without inflation or witness substitution:
//!
//! 1. **Real `135 B` `DRGPOOL5` notes (`DrgPool5Note`, `"DRGPN5\x01"`):**
//!    Every consumed input note is authenticated via `(sk_spend, guardian_policy_root)` (`owner_root`),
//!    its depth-`d` 4-ary `TurboSHAKE256` Merkle path into `pool_root`, and its deployment-bound
//!    `111 B` nullifier (`pool5_nullifier`). Every minted output note commits via
//!    [`DrgPool5Note::commitment`] (`APP_TAG_STANDARD = [0; 32]`).
//! 2. **Stateful `Bushel` / `Cell` transitions (`PrefixRadixUmem` + `DeltaVec`):**
//!    Sign convention aligned with `PanZk.Bushel.MixedJoint.Commits`:
//!    `cell_delta = bal_before - bal_after` is the net flow released by the cell onto its
//!    conservation port (`< 0` when absorbing shielded notes into `Umem`; `> 0` when disbursing
//!    value out of `Umem` into shielded notes).
//! 3. **Exact per-asset conservation (`sum(notes_in) + cell_delta == sum(notes_out)`):**
//!    Enforced in arbitrary-width `i128` across every registered `AssetId ↔ [u8; 32]` mapping
//!    (zero 64-bit wraparound, zero cross-asset aliasing, zero inflation), and paired with a
//!    balancing `DRGPOOL5` port `DeltaVec` satisfying [`crate::co_receipt::deltas_balanced`].
//! 4. **48-Byte `DRGLINK/BUS/v1` Port Commitment (`commit48`):**
//!    Binds `(cell_id, pre_state_commit, post_state_commit, pool_root, pool_scope, per_asset_flows,
//!    in_nullifiers, out_commitments)` into `payload_words : [u64; 4]` and commits via
//!    [`crate::drglink_bus_commit48`] under [`SCHEMA_POOL5_CELL_VALUE_PORT_V1`].

use std::collections::{BTreeMap, HashSet};

use dreggference_wire::pool5::{
    pool5_nullifier, pool5_owner_root, pool5_pk_prf, DrgPool5Note, Pool5Error, SparsePool5Tree,
    POOL5_NOTE_PREIMAGE_LEN,
};
use dreggference_wire::pool_spend::{quad_path_root, QuadStep};
use dsig_binfield::BinDigest;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;

use crate::bushel_host::{AssetDelta, BushelId, CellId, Digest50};
use crate::co_receipt::deltas_balanced;
use crate::prefix_umem::PrefixUmemError;

/// Canonical `DRGLINK/BUS/v1` schema ID (`"P5CELL\x00\x01"`), matching Lean
/// `PanZk.Bushel.Pool5CellBridge.schemaPool5CellPortV1`.
pub const SCHEMA_POOL5_CELL_VALUE_PORT_V1: u64 = 0x5035_4345_4C4C_0001;

/// Domain tag deriving a deterministic `32 B` `DRGPOOL5` `asset_id` for a `Bushel`-native `AssetId`.
pub const POOL5_BUSHEL_ASSET_DOMAIN: &[u8; 18] = b"DRGPOOL5/BASSET/v1";

/// Domain tag hashing all public fields of a [`Pool5CellValuePort`] into 4 `u64` payload words
/// before computing the 48-byte `DRGLINK/BUS/v1` commitment (`drglink_bus_commit48`).
pub const POOL5_CELL_PORT_PAYLOAD_DOMAIN: &[u8] = b"DRGPOOL5/CELLPORT/PAYLOAD/v1";

/// Domain tag chaining [`Pool5CellPortReceipt`] journal entries in [`UnifiedPool5CellLedger`].
pub const POOL5_CELL_JOURNAL_DOMAIN: &[u8] = b"DRGPOOL5/CELLPORT/JOURNAL/v1";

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

/// Errors raised when building, verifying, or settling a [`Pool5CellValuePort`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pool5CellPortError {
    AssetAlreadyMapped,
    UnmappedAsset(BushelId),
    UnmappedPool5Asset([u8; 32]),
    NonStandardNote,
    ZeroCommitment,
    ZeroNullifier,
    DuplicateNullifier,
    NullifierAlreadySpent,
    UnknownPoolRoot,
    OwnerAuthFailed,
    MerklePathMismatch,
    NonNegatableDelta,
    Overflow,
    ConservationViolation {
        asset: BushelId,
        notes_in: u128,
        cell_delta: i128,
        notes_out: u128,
    },
    BusSaltZero,
    BusSchemaMismatch,
    BusCommit48Mismatch,
    OutputCommitmentMismatch,
    UmemRootMismatch,
    UnknownCell(CellId),
    InsufficientPoolSupply(BushelId),
    PoolFull,
    Pool5(Pool5Error),
    PrefixUmem(PrefixUmemError),
    OsEntropy(String),
}

impl From<Pool5Error> for Pool5CellPortError {
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

impl From<PrefixUmemError> for Pool5CellPortError {
    fn from(e: PrefixUmemError) -> Self {
        Self::PrefixUmem(e)
    }
}

/// Derive the canonical `32 B` `DRGPOOL5` `asset_id` for a `Bushel`-native `AssetId` scoped to
/// `pool_scope` (`58 B <= 135 B`, single-block `TurboSHAKE256` `0x1F`).
pub fn pool5_asset_id_for_bushel(pool_scope: &[u8; 32], bushel_asset: BushelId) -> [u8; 32] {
    let mut pre = [0u8; 18 + 32 + 8];
    pre[0..18].copy_from_slice(POOL5_BUSHEL_ASSET_DOMAIN);
    pre[18..50].copy_from_slice(pool_scope);
    pre[50..58].copy_from_slice(&bushel_asset.to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&pre, 0x1F, &mut out);
    out
}

/// Strict bijective registry bridging `Bushel` `AssetId` (`u64`) ↔ `DRGPOOL5` `asset_id` (`[u8; 32]`).
///
/// Mirrors Lean `PanZk.Bushel.Pool5CellBridge.AssetBridge`: enforces injectivity in both directions
/// so external SPL/SOL mints and native Bushel assets can never alias one another.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pool5AssetRegistry {
    by_bushel: BTreeMap<BushelId, [u8; 32]>,
    by_pool5: BTreeMap<[u8; 32], BushelId>,
}

impl Pool5AssetRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register an explicit bijective binding `(bushel_asset ↔ pool5_asset_id)` (e.g. SPL mints
    /// or `NATIVE_SOL_MINT`). Rejects any aliasing of an already-mapped Bushel ID or Pool5 mint.
    pub fn register(
        &mut self,
        bushel_asset: BushelId,
        pool5_asset_id: [u8; 32],
    ) -> Result<(), Pool5CellPortError> {
        if let Some(&existing) = self.by_bushel.get(&bushel_asset) {
            return if ct_eq_32(&existing, &pool5_asset_id) {
                Ok(())
            } else {
                Err(Pool5CellPortError::AssetAlreadyMapped)
            };
        }
        if self.by_pool5.contains_key(&pool5_asset_id) {
            return Err(Pool5CellPortError::AssetAlreadyMapped);
        }
        self.by_bushel.insert(bushel_asset, pool5_asset_id);
        self.by_pool5.insert(pool5_asset_id, bushel_asset);
        Ok(())
    }

    /// Deterministically derive and register a `Bushel`-native asset under `pool_scope`.
    pub fn register_canonical_bushel_asset(
        &mut self,
        pool_scope: &[u8; 32],
        bushel_asset: BushelId,
    ) -> Result<[u8; 32], Pool5CellPortError> {
        let aid = pool5_asset_id_for_bushel(pool_scope, bushel_asset);
        self.register(bushel_asset, aid)?;
        Ok(aid)
    }

    pub fn to_pool5(&self, bushel_asset: BushelId) -> Option<[u8; 32]> {
        self.by_bushel.get(&bushel_asset).copied()
    }

    pub fn to_bushel(&self, pool5_asset_id: &[u8; 32]) -> Option<BushelId> {
        self.by_pool5.get(pool5_asset_id).copied()
    }
}

/// Authenticated spend witness for one consumed `135 B` `DRGPOOL5` note entering a
/// [`Pool5CellValuePort`].
///
/// Private spend key `sk_spend` is zeroized on drop and redacted in `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct Pool5NoteSpendInput {
    pub note: DrgPool5Note,
    pub leaf_idx: u32,
    pub sk_spend: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub path: Vec<QuadStep>,
}

impl std::fmt::Debug for Pool5NoteSpendInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Pool5NoteSpendInput")
            .field("note_asset_id", &self.note.asset_id)
            .field("note_amount", &self.note.amount)
            .field("leaf_idx", &self.leaf_idx)
            .field("path_len", &self.path.len())
            .finish_non_exhaustive()
    }
}

impl Drop for Pool5NoteSpendInput {
    fn drop(&mut self) {
        self.sk_spend.fill(0);
    }
}

impl Pool5NoteSpendInput {
    /// Authenticate note ownership (`owner_root`), standard `app_tag`, exact `135 B` `DRGPN5`
    /// commitment, depth-`d` 4-ary Merkle inclusion in `pool_root`, and derive its deployment-bound
    /// `111 B` nullifier (`DRGNF5`).
    pub fn verify_and_derive_nullifier(
        &self,
        pool_root: &[u8; 32],
        pool_scope: &[u8; 32],
    ) -> Result<([u8; 32], [u8; 32]), Pool5CellPortError> {
        if !self.note.is_standard() {
            return Err(Pool5CellPortError::NonStandardNote);
        }
        debug_assert_eq!(self.note.preimage().len(), POOL5_NOTE_PREIMAGE_LEN);
        let pk_prf = pool5_pk_prf(&self.sk_spend);
        let derived_owner = pool5_owner_root(&pk_prf, &self.guardian_policy_root);
        if !ct_eq_32(&derived_owner, &self.note.owner_root) {
            return Err(Pool5CellPortError::OwnerAuthFailed);
        }
        let cm = self.note.commitment();
        if is_zero_32(&cm) {
            return Err(Pool5CellPortError::ZeroCommitment);
        }
        if self.path.is_empty()
            || self.path.len() > dreggference_wire::pool5::POOL5_QUAD_DEPTH
            || u64::from(self.leaf_idx) >= (1u64 << (2 * self.path.len()))
        {
            return Err(Pool5CellPortError::MerklePathMismatch);
        }
        for (lvl, step) in self.path.iter().enumerate() {
            let expected_pos = ((u64::from(self.leaf_idx) >> (2 * lvl)) & 3) as u8;
            if step.position != expected_pos {
                return Err(Pool5CellPortError::MerklePathMismatch);
            }
        }
        let climbed = quad_path_root(&cm, &self.path);
        if !ct_eq_32(&climbed, pool_root) {
            return Err(Pool5CellPortError::MerklePathMismatch);
        }
        let nf = pool5_nullifier(&self.sk_spend, &cm, u64::from(self.leaf_idx), pool_scope);
        if is_zero_32(&nf) {
            return Err(Pool5CellPortError::ZeroNullifier);
        }
        Ok((cm, nf))
    }
}

/// Canonical per-asset value-conservation summary inside a [`Pool5CellValuePort`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetFlowSummary {
    pub bushel_asset: BushelId,
    pub pool5_asset_id: [u8; 32],
    pub notes_in_sum: u128,
    pub cell_delta: i128,
    pub notes_out_sum: u128,
}

/// Compute exact per-asset flows and enforce `notes_in_sum + cell_delta == notes_out_sum` for every
/// asset touched by `cell_deltas`, `notes_in`, or `notes_out` (with zero wraparound and zero
/// unmapped-asset smuggling).
pub fn check_pool5_cell_conservation(
    registry: &Pool5AssetRegistry,
    cell_deltas: &[AssetDelta],
    notes_in: &[DrgPool5Note],
    notes_out: &[DrgPool5Note],
) -> Result<Vec<AssetFlowSummary>, Pool5CellPortError> {
    let mut cell_net: BTreeMap<BushelId, i128> = BTreeMap::new();
    let mut in_sum: BTreeMap<BushelId, u128> = BTreeMap::new();
    let mut out_sum: BTreeMap<BushelId, u128> = BTreeMap::new();
    let mut touched: Vec<BushelId> = Vec::new();

    for d in cell_deltas {
        if d.delta == (i64::MIN as u64) {
            return Err(Pool5CellPortError::NonNegatableDelta);
        }
        if registry.to_pool5(d.asset).is_none() {
            return Err(Pool5CellPortError::UnmappedAsset(d.asset));
        }
        let entry = cell_net.entry(d.asset).or_insert(0);
        *entry = entry
            .checked_add(i128::from(d.delta as i64))
            .ok_or(Pool5CellPortError::Overflow)?;
        touched.push(d.asset);
    }

    for n in notes_in {
        if !n.is_standard() {
            return Err(Pool5CellPortError::NonStandardNote);
        }
        let aid = registry
            .to_bushel(&n.asset_id)
            .ok_or(Pool5CellPortError::UnmappedPool5Asset(n.asset_id))?;
        let entry = in_sum.entry(aid).or_insert(0);
        *entry = entry
            .checked_add(u128::from(n.amount))
            .ok_or(Pool5CellPortError::Overflow)?;
        touched.push(aid);
    }

    for n in notes_out {
        if !n.is_standard() {
            return Err(Pool5CellPortError::NonStandardNote);
        }
        let aid = registry
            .to_bushel(&n.asset_id)
            .ok_or(Pool5CellPortError::UnmappedPool5Asset(n.asset_id))?;
        let entry = out_sum.entry(aid).or_insert(0);
        *entry = entry
            .checked_add(u128::from(n.amount))
            .ok_or(Pool5CellPortError::Overflow)?;
        touched.push(aid);
    }

    touched.sort_unstable();
    touched.dedup();

    let mut summaries = Vec::with_capacity(touched.len());
    for asset in touched {
        let pool5_asset_id = registry
            .to_pool5(asset)
            .ok_or(Pool5CellPortError::UnmappedAsset(asset))?;
        let nin = in_sum.get(&asset).copied().unwrap_or(0);
        let cdel = cell_net.get(&asset).copied().unwrap_or(0);
        let nout = out_sum.get(&asset).copied().unwrap_or(0);
        let nin_i128 = i128::try_from(nin).map_err(|_| Pool5CellPortError::Overflow)?;
        let nout_i128 = i128::try_from(nout).map_err(|_| Pool5CellPortError::Overflow)?;
        let lhs = nin_i128
            .checked_add(cdel)
            .ok_or(Pool5CellPortError::Overflow)?;
        if lhs != nout_i128 {
            return Err(Pool5CellPortError::ConservationViolation {
                asset,
                notes_in: nin,
                cell_delta: cdel,
                notes_out: nout,
            });
        }
        summaries.push(AssetFlowSummary {
            bushel_asset: asset,
            pool5_asset_id,
            notes_in_sum: nin,
            cell_delta: cdel,
            notes_out_sum: nout,
        });
    }
    Ok(summaries)
}

/// Convert `AssetFlowSummary`s into the exact `Bushel` `DeltaVec` emitted by the `DRGPOOL5` port
/// half of a 2-leg `MixedJoint` (`pool_delta = notes_in_sum - notes_out_sum = -cell_delta`),
/// splitting large deltas across signed 64-bit limbs if needed so `deltas_balanced(cell ++ pool)`
/// holds identically.
pub fn balancing_pool_port_deltas(
    summaries: &[AssetFlowSummary],
) -> Result<Vec<AssetDelta>, Pool5CellPortError> {
    let mut out = Vec::with_capacity(summaries.len());
    for s in summaries {
        let mut rem = -s.cell_delta;
        if rem == 0 {
            continue;
        }
        let max_step = i128::from(i64::MAX);
        while rem != 0 {
            let chunk = if rem > max_step {
                max_step
            } else if rem < -max_step {
                -max_step
            } else {
                rem
            };
            let chunk_i64 = i64::try_from(chunk).map_err(|_| Pool5CellPortError::Overflow)?;
            out.push(AssetDelta {
                asset: s.bushel_asset,
                delta: chunk_i64 as u64,
            });
            rem -= chunk;
        }
    }
    Ok(out)
}

/// Compute the canonical 256-bit `DRGLINK/BUS/v1` payload words `[u64; 4]` binding every public
/// transition field of a [`Pool5CellValuePort`].
#[allow(clippy::too_many_arguments)]
pub fn compute_port_payload_words(
    cell_id: CellId,
    pre_state_commit: &Digest50,
    post_state_commit: &Digest50,
    pool_root: &[u8; 32],
    pool_scope: &[u8; 32],
    summaries: &[AssetFlowSummary],
    in_nullifiers: &[[u8; 32]],
    out_commitments: &[[u8; 32]],
) -> [u64; 4] {
    let mut buf = Vec::with_capacity(
        POOL5_CELL_PORT_PAYLOAD_DOMAIN.len()
            + 16
            + 100
            + 64
            + 8
            + summaries.len() * (8 + 32 + 16 + 16 + 16)
            + 8
            + in_nullifiers.len() * 32
            + 8
            + out_commitments.len() * 32,
    );
    buf.extend_from_slice(POOL5_CELL_PORT_PAYLOAD_DOMAIN);
    buf.extend_from_slice(&cell_id.0.to_le_bytes());
    buf.extend_from_slice(&cell_id.1.to_le_bytes());
    buf.extend_from_slice(pre_state_commit);
    buf.extend_from_slice(post_state_commit);
    buf.extend_from_slice(pool_root);
    buf.extend_from_slice(pool_scope);
    buf.extend_from_slice(&(summaries.len() as u64).to_le_bytes());
    for s in summaries {
        buf.extend_from_slice(&s.bushel_asset.to_le_bytes());
        buf.extend_from_slice(&s.pool5_asset_id);
        buf.extend_from_slice(&s.notes_in_sum.to_le_bytes());
        buf.extend_from_slice(&s.cell_delta.to_le_bytes());
        buf.extend_from_slice(&s.notes_out_sum.to_le_bytes());
    }
    buf.extend_from_slice(&(in_nullifiers.len() as u64).to_le_bytes());
    for nf in in_nullifiers {
        buf.extend_from_slice(nf);
    }
    buf.extend_from_slice(&(out_commitments.len() as u64).to_le_bytes());
    for cm in out_commitments {
        buf.extend_from_slice(cm);
    }
    let mut hash32 = [0u8; 32];
    turboshake256(&buf, 0x1F, &mut hash32);
    core::array::from_fn(|i| u64::from_le_bytes(hash32[8 * i..8 * (i + 1)].try_into().unwrap()))
}

fn salt_bytes_to_words(salt_bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(salt_bytes[8 * i..8 * (i + 1)].try_into().unwrap()))
}

/// Unified `DRGPOOL5` shielded-note ↔ `Bushel` / `Cell` `DeltaVec` conservation port
/// (`PanZk.Bushel.Pool5CellBridge.Pool5CellValuePort`).
///
/// Links one stateful `Bushel` / `Cell` `Umem` transition (`pre_state_commit -> post_state_commit`,
/// `cell_deltas`) to real `135 B` `DrgPool5Note` commitments (`out_notes` / `out_commitments`) and
/// `111 B` spent nullifiers (`in_nullifiers`) over a salted 48-byte `DRGLINK/BUS/v1` commitment
/// (`bus_commit48`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5CellValuePort {
    pub cell_id: CellId,
    pub pre_state_commit: Digest50,
    pub post_state_commit: Digest50,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub cell_deltas: Vec<AssetDelta>,
    pub in_nullifiers: Vec<[u8; 32]>,
    pub out_notes: Vec<DrgPool5Note>,
    pub out_commitments: Vec<[u8; 32]>,
    pub asset_flows: Vec<AssetFlowSummary>,
    pub bus_schema: u64,
    pub payload_words: [u64; 4],
    pub bus_commit48: BinDigest,
    pub bus_commit256: [u64; 4],
    pub lifted_commit48: BinDigest,
}

impl Pool5CellValuePort {
    /// Build a verified [`Pool5CellValuePort`] from authenticated `DRGPOOL5` input witnesses,
    /// minted `135 B` output notes, a cell's `Umem` root transition + `DeltaVec`, and a fresh
    /// OS CSPRNG 32-byte `DRGLINK/BUS/v1` salt. Returns `(port, bus_salt_bytes, pool_leg_deltas)`.
    #[allow(clippy::too_many_arguments)]
    pub fn build_from_os(
        registry: &Pool5AssetRegistry,
        cell_id: CellId,
        pre_state_commit: Digest50,
        post_state_commit: Digest50,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        cell_deltas: Vec<AssetDelta>,
        in_witnesses: &[Pool5NoteSpendInput],
        out_notes: Vec<DrgPool5Note>,
    ) -> Result<(Self, [u8; 32], Vec<AssetDelta>), Pool5CellPortError> {
        let mut bus_salt = [0u8; 32];
        XofRng::from_os()
            .map_err(|e| Pool5CellPortError::OsEntropy(format!("{e}")))?
            .fill(&mut bus_salt);
        if is_zero_32(&bus_salt) {
            bus_salt[0] = 1;
        }
        let (port, pool_deltas) = Self::build_with_salt(
            registry,
            cell_id,
            pre_state_commit,
            post_state_commit,
            pool_root,
            pool_scope,
            cell_deltas,
            in_witnesses,
            out_notes,
            bus_salt,
        )?;
        Ok((port, bus_salt, pool_deltas))
    }

    /// Deterministic builder given an explicit non-zero 32-byte `DRGLINK/BUS/v1` `bus_salt`.
    /// Returns `(port, pool_leg_deltas)` where `deltas_balanced(cell_deltas ++ pool_leg_deltas)`
    /// holds unconditionally.
    #[allow(clippy::too_many_arguments)]
    pub fn build_with_salt(
        registry: &Pool5AssetRegistry,
        cell_id: CellId,
        pre_state_commit: Digest50,
        post_state_commit: Digest50,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        cell_deltas: Vec<AssetDelta>,
        in_witnesses: &[Pool5NoteSpendInput],
        out_notes: Vec<DrgPool5Note>,
        bus_salt: [u8; 32],
    ) -> Result<(Self, Vec<AssetDelta>), Pool5CellPortError> {
        if is_zero_32(&bus_salt) {
            return Err(Pool5CellPortError::BusSaltZero);
        }

        // 1. Authenticate every consumed `DRGPOOL5` input note & collect unique `111 B` nullifiers.
        let mut in_nullifiers = Vec::with_capacity(in_witnesses.len());
        let mut seen_nfs = HashSet::with_capacity(in_witnesses.len());
        let mut in_notes_plain = Vec::with_capacity(in_witnesses.len());
        for inp in in_witnesses {
            let (_cm, nf) = inp.verify_and_derive_nullifier(&pool_root, &pool_scope)?;
            if !seen_nfs.insert(nf) {
                return Err(Pool5CellPortError::DuplicateNullifier);
            }
            in_nullifiers.push(nf);
            in_notes_plain.push(inp.note);
        }

        // 2. Validate every minted `135 B` `DRGPOOL5` output note & compute its `DRGPN5` commitment.
        let mut out_commitments = Vec::with_capacity(out_notes.len());
        for out_note in &out_notes {
            if !out_note.is_standard() {
                return Err(Pool5CellPortError::NonStandardNote);
            }
            debug_assert_eq!(out_note.preimage().len(), POOL5_NOTE_PREIMAGE_LEN);
            let cm = out_note.commitment();
            if is_zero_32(&cm) {
                return Err(Pool5CellPortError::ZeroCommitment);
            }
            out_commitments.push(cm);
        }

        // 3. Enforce exact per-asset conservation `sum(notes_in) + cell_delta == sum(notes_out)`.
        let asset_flows =
            check_pool5_cell_conservation(registry, &cell_deltas, &in_notes_plain, &out_notes)?;
        let pool_leg_deltas = balancing_pool_port_deltas(&asset_flows)?;

        // 4. Bind the complete port boundary over 48-byte `DRGLINK/BUS/v1`.
        let payload_words = compute_port_payload_words(
            cell_id,
            &pre_state_commit,
            &post_state_commit,
            &pool_root,
            &pool_scope,
            &asset_flows,
            &in_nullifiers,
            &out_commitments,
        );
        let salt_words = salt_bytes_to_words(&bus_salt);
        let bus_schema = SCHEMA_POOL5_CELL_VALUE_PORT_V1;
        let bus_commit48 = crate::drglink_bus_commit48(bus_schema, payload_words, salt_words);
        let bus_commit256 = crate::bus_port_commit_256(bus_schema, payload_words, salt_words);
        let lifted_commit48 = crate::bus_commit256_to_digest48(bus_schema, bus_commit256);

        let port = Self {
            cell_id,
            pre_state_commit,
            post_state_commit,
            pool_root,
            pool_scope,
            cell_deltas,
            in_nullifiers,
            out_notes,
            out_commitments,
            asset_flows,
            bus_schema,
            payload_words,
            bus_commit48,
            bus_commit256,
            lifted_commit48,
        };
        Ok((port, pool_leg_deltas))
    }

    /// Independently verify every cryptographic commitment, nullifier uniqueness, per-asset
    /// conservation equation, `MixedJoint` delta cancellation, and 48-byte `DRGLINK/BUS/v1`
    /// port binding against `in_witnesses` and `bus_salt`.
    pub fn verify(
        &self,
        registry: &Pool5AssetRegistry,
        known_roots: &[[u8; 32]],
        spent_nullifiers: &HashSet<[u8; 32]>,
        in_witnesses: &[Pool5NoteSpendInput],
        bus_salt: &[u8; 32],
    ) -> Result<Vec<AssetDelta>, Pool5CellPortError> {
        if is_zero_32(bus_salt) {
            return Err(Pool5CellPortError::BusSaltZero);
        }
        if self.bus_schema != SCHEMA_POOL5_CELL_VALUE_PORT_V1 {
            return Err(Pool5CellPortError::BusSchemaMismatch);
        }
        if !known_roots.iter().any(|r| ct_eq_32(r, &self.pool_root)) {
            return Err(Pool5CellPortError::UnknownPoolRoot);
        }
        if self.in_nullifiers.len() != in_witnesses.len() {
            return Err(Pool5CellPortError::DuplicateNullifier);
        }
        if self.out_notes.len() != self.out_commitments.len() {
            return Err(Pool5CellPortError::OutputCommitmentMismatch);
        }

        let mut local_seen = HashSet::with_capacity(in_witnesses.len());
        let mut in_notes_plain = Vec::with_capacity(in_witnesses.len());
        for (inp, claimed_nf) in in_witnesses.iter().zip(&self.in_nullifiers) {
            let (_cm, derived_nf) =
                inp.verify_and_derive_nullifier(&self.pool_root, &self.pool_scope)?;
            if !ct_eq_32(&derived_nf, claimed_nf) {
                return Err(Pool5CellPortError::MerklePathMismatch);
            }
            if !local_seen.insert(derived_nf) {
                return Err(Pool5CellPortError::DuplicateNullifier);
            }
            if spent_nullifiers.contains(&derived_nf) {
                return Err(Pool5CellPortError::NullifierAlreadySpent);
            }
            in_notes_plain.push(inp.note);
        }

        for (out_note, claimed_cm) in self.out_notes.iter().zip(&self.out_commitments) {
            if !out_note.is_standard() {
                return Err(Pool5CellPortError::NonStandardNote);
            }
            let derived_cm = out_note.commitment();
            if is_zero_32(&derived_cm) {
                return Err(Pool5CellPortError::ZeroCommitment);
            }
            if !ct_eq_32(&derived_cm, claimed_cm) {
                return Err(Pool5CellPortError::OutputCommitmentMismatch);
            }
        }

        let flows = check_pool5_cell_conservation(
            registry,
            &self.cell_deltas,
            &in_notes_plain,
            &self.out_notes,
        )?;
        if flows != self.asset_flows {
            return Err(Pool5CellPortError::BusCommit48Mismatch);
        }

        let expected_payload = compute_port_payload_words(
            self.cell_id,
            &self.pre_state_commit,
            &self.post_state_commit,
            &self.pool_root,
            &self.pool_scope,
            &flows,
            &self.in_nullifiers,
            &self.out_commitments,
        );
        if expected_payload != self.payload_words {
            return Err(Pool5CellPortError::BusCommit48Mismatch);
        }

        let salt_words = salt_bytes_to_words(bus_salt);
        let expected_c48 =
            crate::drglink_bus_commit48(self.bus_schema, expected_payload, salt_words);
        let expected_c256 =
            crate::bus_port_commit_256(self.bus_schema, expected_payload, salt_words);
        let expected_lifted = crate::bus_commit256_to_digest48(self.bus_schema, expected_c256);
        if expected_c48 != self.bus_commit48
            || expected_c256 != self.bus_commit256
            || expected_lifted != self.lifted_commit48
        {
            return Err(Pool5CellPortError::BusCommit48Mismatch);
        }

        let pool_leg_deltas = balancing_pool_port_deltas(&flows)?;
        let mut combined = Vec::with_capacity(self.cell_deltas.len() + pool_leg_deltas.len());
        combined.extend_from_slice(&self.cell_deltas);
        combined.extend_from_slice(&pool_leg_deltas);
        if !deltas_balanced(&combined) {
            return Err(Pool5CellPortError::Overflow);
        }
        Ok(pool_leg_deltas)
    }
}

/// Hash-chained receipt produced when [`UnifiedPool5CellLedger`] atomically commits one
/// [`Pool5CellValuePort`] turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5CellPortReceipt {
    pub seq: u64,
    pub cell_id: CellId,
    pub pre_state_commit: Digest50,
    pub post_state_commit: Digest50,
    pub bus_commit48: BinDigest,
    pub spent_nullifiers: Vec<[u8; 32]>,
    pub minted_leaves: Vec<(u32, [u8; 32])>,
    pub new_pool_root: [u8; 32],
    pub pool_leg_deltas: Vec<AssetDelta>,
    pub journal_head: [u8; 32],
}

/// Unified failure-atomic host ledger coupling a real `DRGPOOL5` 4-ary `TurboSHAKE256` Merkle
/// pool (`SparsePool5Tree` + spent nullifier set) with stateful `Bushel` / `Cell` `Umem` roots
/// across 48-byte `DRGLINK/BUS/v1` [`Pool5CellValuePort`] turns.
#[derive(Clone, Debug)]
pub struct UnifiedPool5CellLedger {
    pool_scope: [u8; 32],
    pool_tree: SparsePool5Tree,
    known_roots: Vec<[u8; 32]>,
    spent_nullifiers: HashSet<[u8; 32]>,
    registry: Pool5AssetRegistry,
    pool_supply: BTreeMap<BushelId, u128>,
    cell_roots: BTreeMap<CellId, Digest50>,
    journal_head: [u8; 32],
    journal: Vec<Pool5CellPortReceipt>,
}

impl UnifiedPool5CellLedger {
    pub fn new(
        depth: usize,
        pool_scope: [u8; 32],
        registry: Pool5AssetRegistry,
    ) -> Result<Self, Pool5CellPortError> {
        let pool_tree = SparsePool5Tree::new(depth).ok_or(Pool5Error::InvalidDepth)?;
        let init_root = pool_tree.root();
        Ok(Self {
            pool_scope,
            pool_tree,
            known_roots: vec![init_root],
            spent_nullifiers: HashSet::new(),
            registry,
            pool_supply: BTreeMap::new(),
            cell_roots: BTreeMap::new(),
            journal_head: [0u8; 32],
            journal: Vec::new(),
        })
    }

    pub fn pool_scope(&self) -> &[u8; 32] {
        &self.pool_scope
    }

    pub fn pool_tree(&self) -> &SparsePool5Tree {
        &self.pool_tree
    }

    pub fn pool_root(&self) -> [u8; 32] {
        self.pool_tree.root()
    }

    pub fn known_roots(&self) -> &[[u8; 32]] {
        &self.known_roots
    }

    pub fn registry(&self) -> &Pool5AssetRegistry {
        &self.registry
    }

    pub fn registry_mut(&mut self) -> &mut Pool5AssetRegistry {
        &mut self.registry
    }

    pub fn pool_supply(&self, asset: BushelId) -> u128 {
        self.pool_supply.get(&asset).copied().unwrap_or(0)
    }

    pub fn cell_root(&self, cell_id: CellId) -> Option<Digest50> {
        self.cell_roots.get(&cell_id).copied()
    }

    pub fn journal(&self) -> &[Pool5CellPortReceipt] {
        &self.journal
    }

    pub fn is_nullifier_spent(&self, nf: &[u8; 32]) -> bool {
        self.spent_nullifiers.contains(nf)
    }

    /// Register a live `Bushel` / `Cell` at its initial `PrefixRadixUmem` `Digest50` root.
    pub fn register_cell(&mut self, cell_id: CellId, initial_umem_root: Digest50) {
        self.cell_roots.insert(cell_id, initial_umem_root);
    }

    /// Shield an initial external deposit as a real `135 B` `DRGPOOL5` note commitment (`DRGPN5`),
    /// inserting it into the 4-ary `TurboSHAKE256` tree and updating shielded pool supply.
    pub fn deposit_shielded_note(
        &mut self,
        note: DrgPool5Note,
    ) -> Result<(u32, [u8; 32]), Pool5CellPortError> {
        if !note.is_standard() {
            return Err(Pool5CellPortError::NonStandardNote);
        }
        let asset = self
            .registry
            .to_bushel(&note.asset_id)
            .ok_or(Pool5CellPortError::UnmappedPool5Asset(note.asset_id))?;
        let cm = note.commitment();
        if is_zero_32(&cm) {
            return Err(Pool5CellPortError::ZeroCommitment);
        }
        let next_supply = self
            .pool_supply(asset)
            .checked_add(u128::from(note.amount))
            .ok_or(Pool5CellPortError::Overflow)?;
        let (leaf_idx, new_root) = self
            .pool_tree
            .insert(cm)
            .ok_or(Pool5CellPortError::PoolFull)?;
        self.known_roots.push(new_root);
        self.pool_supply.insert(asset, next_supply);
        Ok((leaf_idx, new_root))
    }

    /// Failure-atomically verify and settle one [`Pool5CellValuePort`] turn:
    /// 1. Enforces `port.pre_state_commit == current_cell_root` and `port.pool_scope == self.pool_scope`.
    /// 2. Verifies all consumed `DRGPOOL5` note witnesses, nullifier freshness, minted `135 B`
    ///    `DRGPN5` commitments, exact per-asset conservation, `MixedJoint` delta cancellation, and
    ///    the 48-byte `DRGLINK/BUS/v1` `bus_commit48`.
    /// 3. Stages every pool insertion and supply update BEFORE committing so ANY error leaves
    ///    `self` bit-for-bit unchanged.
    pub fn settle_cell_port_turn(
        &mut self,
        port: &Pool5CellValuePort,
        in_witnesses: &[Pool5NoteSpendInput],
        bus_salt: &[u8; 32],
    ) -> Result<Pool5CellPortReceipt, Pool5CellPortError> {
        if !ct_eq_32(&port.pool_scope, &self.pool_scope) {
            return Err(Pool5CellPortError::BusCommit48Mismatch);
        }
        let current_root = self
            .cell_roots
            .get(&port.cell_id)
            .copied()
            .ok_or(Pool5CellPortError::UnknownCell(port.cell_id))?;
        if current_root != port.pre_state_commit {
            return Err(Pool5CellPortError::UmemRootMismatch);
        }

        let pool_leg_deltas = port.verify(
            &self.registry,
            &self.known_roots,
            &self.spent_nullifiers,
            in_witnesses,
            bus_salt,
        )?;

        // Stage shielded supply updates and check solvency before mutating state.
        let mut staged_supply = self.pool_supply.clone();
        for flow in &port.asset_flows {
            let cur = staged_supply.get(&flow.bushel_asset).copied().unwrap_or(0);
            let after_burn = cur
                .checked_sub(flow.notes_in_sum)
                .ok_or(Pool5CellPortError::InsufficientPoolSupply(flow.bushel_asset))?;
            let after_mint = after_burn
                .checked_add(flow.notes_out_sum)
                .ok_or(Pool5CellPortError::Overflow)?;
            staged_supply.insert(flow.bushel_asset, after_mint);
        }

        // Stage 4-ary Merkle insertions for all minted `135 B` `DRGPN5` commitments.
        let mut staged_tree = self.pool_tree.clone();
        let mut minted_leaves = Vec::with_capacity(port.out_commitments.len());
        let mut new_pool_root = staged_tree.root();
        for &cm in &port.out_commitments {
            let (idx, root_after) = staged_tree
                .insert(cm)
                .ok_or(Pool5CellPortError::PoolFull)?;
            minted_leaves.push((idx, cm));
            new_pool_root = root_after;
        }

        // Commit atomically (all checks & staging succeeded!).
        let seq = self.journal.len() as u64;
        for &nf in &port.in_nullifiers {
            self.spent_nullifiers.insert(nf);
        }
        self.pool_tree = staged_tree;
        if !minted_leaves.is_empty() {
            self.known_roots.push(new_pool_root);
        }
        self.pool_supply = staged_supply;
        self.cell_roots.insert(port.cell_id, port.post_state_commit);

        let mut jbuf = Vec::with_capacity(
            POOL5_CELL_JOURNAL_DOMAIN.len() + 32 + 8 + 16 + 100 + 48 + 32,
        );
        jbuf.extend_from_slice(POOL5_CELL_JOURNAL_DOMAIN);
        jbuf.extend_from_slice(&self.journal_head);
        jbuf.extend_from_slice(&seq.to_le_bytes());
        jbuf.extend_from_slice(&port.cell_id.0.to_le_bytes());
        jbuf.extend_from_slice(&port.cell_id.1.to_le_bytes());
        jbuf.extend_from_slice(&port.pre_state_commit);
        jbuf.extend_from_slice(&port.post_state_commit);
        jbuf.extend_from_slice(&port.bus_commit48);
        jbuf.extend_from_slice(&new_pool_root);
        let mut next_head = [0u8; 32];
        turboshake256(&jbuf, 0x1F, &mut next_head);
        self.journal_head = next_head;

        let receipt = Pool5CellPortReceipt {
            seq,
            cell_id: port.cell_id,
            pre_state_commit: port.pre_state_commit,
            post_state_commit: port.post_state_commit,
            bus_commit48: port.bus_commit48,
            spent_nullifiers: port.in_nullifiers.clone(),
            minted_leaves,
            new_pool_root,
            pool_leg_deltas,
            journal_head: next_head,
        };
        self.journal.push(receipt.clone());
        Ok(receipt)
    }
}

#[cfg(test)]
mod tests {
    use dreggference_wire::pool5::{
        pool5_scope, pool5_spend_binding, Pool5InputWitness, Pool5SpendWitness,
    };

    use super::*;
    use crate::bushel_host::{digest50, words_bytes};
    use crate::layerless_bridge::FaceIdPrfShieldedIdentity;
    use crate::prefix_umem::{
        BitPrefix, BlindFrameSpine, PrefixRadixUmem, SealCarrier, SealFunctor, UmemRegionSlot,
        CertRegime,
    };

    /// Stateful Escrow / Treasury `Cell` backed by a real multi-region `PrefixRadixUmem`:
    /// - Left leaf (`[false]`): mutable `RwTwistPage` committing `(balance, milestone_seq, beneficiary_tag)`.
    /// - Right leaf (`[true]`): spatially disjoint `SealedRegion` sibling verified under blind framing.
    #[derive(Clone, Debug)]
    struct EscrowParcelCell {
        cell_id: CellId,
        asset: BushelId,
        balance: u64,
        milestone_seq: u64,
        beneficiary_tag: u64,
        umem: PrefixRadixUmem,
    }

    impl EscrowParcelCell {
        fn state_page_slot(asset: BushelId, balance: u64, milestone_seq: u64, beneficiary_tag: u64) -> UmemRegionSlot {
            let page_commit = digest50(
                b"escrow_parcel_cell.rw_twist_page.v1",
                &[&words_bytes(&[asset, balance, milestone_seq, beneficiary_tag])],
            );
            UmemRegionSlot::RwTwistPage {
                log_words: 4,
                page_commit,
                twist_root: None,
            }
        }

        fn new(cell_id: CellId, asset: BushelId, beneficiary_tag: u64) -> Self {
            let active_leaf = Self::state_page_slot(asset, 0, 0, beneficiary_tag);
            let sealed_sibling = UmemRegionSlot::SealedRegion(SealCarrier {
                functor: SealFunctor::LocalZk { prover: 777 },
                regime: CertRegime::ZkProof,
                payload_commit: digest50(b"escrow_parcel_cell.audit_log.v1", &[&[0x42; 16]]),
                aux_witness_digest: None,
            });
            let umem = PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(active_leaf),
                PrefixRadixUmem::Leaf(sealed_sibling),
            );
            Self {
                cell_id,
                asset,
                balance: 0,
                milestone_seq: 0,
                beneficiary_tag,
                umem,
            }
        }

        fn active_prefix() -> BitPrefix {
            BitPrefix::from_bits(vec![false])
        }

        fn frame_prefix() -> BitPrefix {
            BitPrefix::from_bits(vec![true])
        }

        fn root(&self) -> Digest50 {
            self.umem.root()
        }

        /// Mutate the Escrow Cell's `Umem` state by absorbing `deposit_in` and disbursing
        /// `payout_out` in one atomic transition, returning:
        /// `(pre_root, post_root, cell_delta, blind_frame_spine)` while proving blind-frame root
        /// invariance over the untouched spatially disjoint sibling region!
        fn transition(
            &mut self,
            deposit_in: u64,
            payout_out: u64,
        ) -> (Digest50, Digest50, AssetDelta, BlindFrameSpine) {
            let pre_root = self.umem.root();

            // Blind the untouched spatially disjoint sibling region to verify blind-frame invariance.
            self.umem
                .check_frameable(&Self::active_prefix(), &Self::frame_prefix())
                .unwrap();
            let blinded_pre = self.umem.blind_at(&Self::frame_prefix()).unwrap();
            assert_eq!(blinded_pre.root(), pre_root);

            let new_balance = self
                .balance
                .checked_add(deposit_in)
                .unwrap()
                .checked_sub(payout_out)
                .expect("escrow cell solvent");
            let new_seq = self.milestone_seq + 1;
            let post_slot =
                Self::state_page_slot(self.asset, new_balance, new_seq, self.beneficiary_tag);

            let post_full = self
                .umem
                .set_at(&Self::active_prefix(), PrefixRadixUmem::Leaf(post_slot.clone()))
                .unwrap();
            let post_blinded = blinded_pre
                .set_at(&Self::active_prefix(), PrefixRadixUmem::Leaf(post_slot))
                .unwrap();
            let post_root = post_full.root();
            assert_eq!(
                post_blinded.root(),
                post_root,
                "blind-frame root invariance must hold across escrow Umem mutation"
            );

            // `cell_delta = bal_before - bal_after = payout_out - deposit_in`.
            let signed_delta = i64::try_from(i128::from(payout_out) - i128::from(deposit_in))
                .expect("delta fits i64");
            let delta = AssetDelta {
                asset: self.asset,
                delta: signed_delta as u64,
            };

            let spine = BlindFrameSpine::of_step(
                self.cell_id,
                &Self::active_prefix(),
                &self.umem,
                &post_full,
                None,
            )
            .expect("BlindFrameSpine roots and sibling preservation must verify");

            self.balance = new_balance;
            self.milestone_seq = new_seq;
            self.umem = post_full;
            (pre_root, post_root, delta, spine)
        }
    }

    #[test]
    fn stateful_escrow_cell_receives_pool5_note_mutates_umem_and_pays_out_shielded_note_plus_change() {
        let program_id = [0x11u8; 32];
        let cluster_genesis = [0x22u8; 32];
        let pool_id = [0x33u8; 32];
        let scope = pool5_scope(&program_id, &cluster_genesis, &pool_id);

        let asset_usdc: BushelId = 0xA55E_0001;
        let usdc_mint = [0xAAu8; 32];
        let mut registry = Pool5AssetRegistry::new();
        registry
            .register(asset_usdc, usdc_mint)
            .expect("register USDC mint bijection");

        let depth = 4; // 4^4 = 256 shielded note leaves
        let mut ledger =
            UnifiedPool5CellLedger::new(depth, scope, registry).expect("init unified ledger");

        // Identities: Alice (depositor), Carol (beneficiary), Bob (subsequent recipient).
        let alice = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xA1; 32], [0xB1; 32]);
        let carol = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xC1; 32], [0xD1; 32]);
        let bob = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xE1; 32], [0xF1; 32]);

        // Derive raw sk_spend matching FaceIdPrfShieldedIdentity for witness construction.
        let derive_sk = |s_prf: [u8; 32]| -> [u8; 32] {
            let mut pre = [0u8; 17 + 32];
            pre[..17].copy_from_slice(b"DRGPOOL5/SPEND/v1");
            pre[17..].copy_from_slice(&s_prf);
            let mut sk = [0u8; 32];
            turboshake256(&pre, 0x1F, &mut sk);
            sk
        };
        let alice_sk = derive_sk([0xA1; 32]);
        let carol_sk = derive_sk([0xC1; 32]);
        assert_eq!(pool5_pk_prf(&alice_sk), alice.pk_prf());
        assert_eq!(pool5_pk_prf(&carol_sk), carol.pk_prf());

        // Initialize stateful Escrow/Treasury Parcel Cell backed by PrefixRadixUmem.
        let cell_id: CellId = (42, 7);
        let mut cell = EscrowParcelCell::new(cell_id, asset_usdc, 999);
        ledger.register_cell(cell_id, cell.root());

        // Initial shielded deposit: Alice shields 1,000 USDC into DRGPOOL5 as a 135 B DRGPN5 note.
        let alice_note_0 = DrgPool5Note::standard(usdc_mint, 1_000, alice.owner_root(), [0x01; 24]);
        assert_eq!(alice_note_0.preimage().len(), 135);
        let (alice_leaf_0, root_after_dep) = ledger
            .deposit_shielded_note(alice_note_0)
            .expect("deposit Alice 1,000 note");
        assert_eq!(ledger.pool_supply(asset_usdc) + u128::from(cell.balance), 1_000);

        // -----------------------------------------------------------------------------------------
        // TURN 1: Escrow Cell receives 600 from Alice's 1,000 DRGPOOL5 note, mutates its Umem
        //         state (bal: 0 -> 600, seq: 0 -> 1), and returns a 400 shielded DRGPOOL5 change
        //         note to Alice (`1000 + (-600) == 400`, 0 inflation).
        // -----------------------------------------------------------------------------------------
        let (path_a0, root_a0) = ledger.pool_tree().opening(alice_leaf_0).unwrap();
        assert_eq!(root_a0, root_after_dep);
        let in_a0 = Pool5NoteSpendInput {
            note: alice_note_0,
            leaf_idx: alice_leaf_0,
            sk_spend: alice_sk,
            guardian_policy_root: alice.guardian_policy_root(),
            path: path_a0,
        };
        let alice_change_1 = DrgPool5Note::standard(usdc_mint, 400, alice.owner_root(), [0x02; 24]);
        let (pre_r1, post_r1, delta_1, _spine_1) = cell.transition(600, 0);
        assert_eq!(delta_1.delta as i64, -600);

        let (port_1, salt_1, pool_deltas_1) = Pool5CellValuePort::build_from_os(
            ledger.registry(),
            cell_id,
            pre_r1,
            post_r1,
            root_a0,
            scope,
            vec![delta_1],
            &[in_a0.clone()],
            vec![alice_change_1],
        )
        .expect("build Turn 1 Pool5CellValuePort");
        assert_eq!(port_1.bus_schema, SCHEMA_POOL5_CELL_VALUE_PORT_V1);
        let bus_link_1 =
            crate::layerless_bridge::CrossAnchorBusLink::from_pool5_cell_port(&port_1, salt_1)
                .expect("CrossAnchorBusLink matches Pool5CellValuePort 48B commit48");
        assert_eq!(bus_link_1.commit48(), &port_1.bus_commit48);
        assert!(deltas_balanced(&[vec![delta_1], pool_deltas_1.clone()].concat()));

        let rcpt_1 = ledger
            .settle_cell_port_turn(&port_1, &[in_a0.clone()], &salt_1)
            .expect("settle Turn 1");
        assert_eq!(rcpt_1.minted_leaves.len(), 1);
        assert_eq!(rcpt_1.minted_leaves[0].1, alice_change_1.commitment());
        assert_eq!(cell.balance, 600);
        assert_eq!(ledger.pool_supply(asset_usdc), 400);
        assert_eq!(
            ledger.pool_supply(asset_usdc) + u128::from(cell.balance),
            1_000,
            "Turn 1 global value must remain exactly 1,000"
        );
        assert!(ledger.is_nullifier_spent(&port_1.in_nullifiers[0]));

        // -----------------------------------------------------------------------------------------
        // TURN 2: Escrow Cell mutates its Umem state (bal: 600 -> 150, seq: 1 -> 2, delta = +450)
        //         and pays out a 320 shielded DRGPOOL5 note to Carol + 130 shielded refund/change
        //         note to Alice (`0 + (+450) == 320 + 130`, 0 inflation).
        // -----------------------------------------------------------------------------------------
        let carol_payout_2 = DrgPool5Note::standard(usdc_mint, 320, carol.owner_root(), [0x03; 24]);
        let alice_refund_2 = DrgPool5Note::standard(usdc_mint, 130, alice.owner_root(), [0x04; 24]);
        let (pre_r2, post_r2, delta_2, _spine_2) = cell.transition(0, 450);
        assert_eq!(delta_2.delta as i64, 450);

        let (port_2, salt_2, pool_deltas_2) = Pool5CellValuePort::build_from_os(
            ledger.registry(),
            cell_id,
            pre_r2,
            post_r2,
            ledger.pool_root(),
            scope,
            vec![delta_2],
            &[],
            vec![carol_payout_2, alice_refund_2],
        )
        .expect("build Turn 2 Pool5CellValuePort");
        assert!(deltas_balanced(&[vec![delta_2], pool_deltas_2].concat()));

        let rcpt_2 = ledger
            .settle_cell_port_turn(&port_2, &[], &salt_2)
            .expect("settle Turn 2");
        assert_eq!(rcpt_2.minted_leaves.len(), 2);
        let carol_leaf_idx = rcpt_2.minted_leaves[0].0;
        assert_eq!(rcpt_2.minted_leaves[0].1, carol_payout_2.commitment());
        assert_eq!(rcpt_2.minted_leaves[1].1, alice_refund_2.commitment());
        assert_eq!(cell.balance, 150);
        assert_eq!(ledger.pool_supply(asset_usdc), 850);
        assert_eq!(
            ledger.pool_supply(asset_usdc) + u128::from(cell.balance),
            1_000,
            "Turn 2 global value must remain exactly 1,000"
        );

        // Verify Carol's minted 320 DRGPOOL5 note is a 100% genuine spendable DRGPOOL5 leaf
        // satisfying the full `Pool5SpendWitness::build_statement_and_trace()` circuit witness!
        let (carol_path, root_before_t3) = ledger.pool_tree().opening(carol_leaf_idx).unwrap();
        let (dummy_path, _) = ledger.pool_tree().opening(0).unwrap();
        let carol_dummy_in = DrgPool5Note::standard(usdc_mint, 0, carol.owner_root(), [0x55; 24]);
        let carol_spend_out0 = DrgPool5Note::standard(usdc_mint, 320, bob.owner_root(), [0x56; 24]);
        let carol_spend_out1 = DrgPool5Note::standard(usdc_mint, 0, carol.owner_root(), [0x57; 24]);
        let carol_spend_out2 = DrgPool5Note::standard(usdc_mint, 0, carol.owner_root(), [0x58; 24]);
        let spend_wit = Pool5SpendWitness {
            depth,
            pool_root: root_before_t3,
            pool_scope: scope,
            tx_asset_id: usdc_mint,
            in_notes: [
                Pool5InputWitness {
                    note: carol_payout_2,
                    is_dummy: false,
                    leaf_idx: u64::from(carol_leaf_idx),
                    sk_spend: carol_sk,
                    guardian_policy_root: carol.guardian_policy_root(),
                    path: carol_path.clone(),
                },
                Pool5InputWitness {
                    note: carol_dummy_in,
                    is_dummy: true,
                    leaf_idx: 0,
                    sk_spend: carol_sk,
                    guardian_policy_root: carol.guardian_policy_root(),
                    path: dummy_path,
                },
            ],
            out_notes: [carol_spend_out0, carol_spend_out1, carol_spend_out2],
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding: pool5_spend_binding(
                &program_id,
                &pool_id,
                &[0x99; 32],
                &[0x88; 32],
                6,
                &[0x77; 32],
            ),
        };
        let (spend_pub, spend_trace) = spend_wit
            .build_statement_and_trace()
            .expect("minted cell payout note must synthesize valid Pool5SpendWitness");
        assert_eq!(spend_pub.pool_root, root_before_t3);
        assert!(!spend_trace.is_empty());

        // -----------------------------------------------------------------------------------------
        // TURN 3 (Combined single-turn receive + Umem mutation + payout + change):
        //         Carol feeds her 320 shielded note into the Escrow Cell; Cell absorbs 200 and
        //         simultaneously disburses 150 (net bal: 150 -> 200, cell_delta = -50), minting
        //         a 150 payout note to Bob + 120 change note to Carol (`320 + (-50) == 150 + 120`).
        // -----------------------------------------------------------------------------------------
        let in_carol = Pool5NoteSpendInput {
            note: carol_payout_2,
            leaf_idx: carol_leaf_idx,
            sk_spend: carol_sk,
            guardian_policy_root: carol.guardian_policy_root(),
            path: carol_path,
        };
        let bob_payout_3 = DrgPool5Note::standard(usdc_mint, 150, bob.owner_root(), [0x05; 24]);
        let carol_change_3 = DrgPool5Note::standard(usdc_mint, 120, carol.owner_root(), [0x06; 24]);
        let (pre_r3, post_r3, delta_3, _spine_3) = cell.transition(200, 150);
        assert_eq!(delta_3.delta as i64, -50);

        let (port_3, salt_3, pool_deltas_3) = Pool5CellValuePort::build_from_os(
            ledger.registry(),
            cell_id,
            pre_r3,
            post_r3,
            root_before_t3,
            scope,
            vec![delta_3],
            &[in_carol.clone()],
            vec![bob_payout_3, carol_change_3],
        )
        .expect("build Turn 3 combined Pool5CellValuePort");
        assert!(deltas_balanced(&[vec![delta_3], pool_deltas_3].concat()));

        let rcpt_3 = ledger
            .settle_cell_port_turn(&port_3, &[in_carol], &salt_3)
            .expect("settle Turn 3");
        assert_eq!(rcpt_3.minted_leaves.len(), 2);
        assert_eq!(cell.balance, 200);
        assert_eq!(ledger.pool_supply(asset_usdc), 800);
        assert_eq!(
            ledger.pool_supply(asset_usdc) + u128::from(cell.balance),
            1_000,
            "Turn 3 global value must remain exactly 1,000 across all 3 turns"
        );
        assert_eq!(ledger.journal().len(), 3);
        assert_eq!(ledger.cell_root(cell_id), Some(cell.root()));
    }

    #[test]
    fn multi_asset_cell_port_and_adversarial_refusal_teeth() {
        let scope = pool5_scope(&[0x12; 32], &[0x34; 32], &[0x56; 32]);
        let asset_a: BushelId = 100;
        let asset_b: BushelId = 200;

        let mut registry = Pool5AssetRegistry::new();
        let mint_a = registry
            .register_canonical_bushel_asset(&scope, asset_a)
            .expect("register canonical asset A");
        let mint_b = [0xBBu8; 32];
        registry.register(asset_b, mint_b).expect("register SPL asset B");
        // Aliasing an existing mint onto a different BushelId must fail.
        assert_eq!(
            registry.register(300, mint_b),
            Err(Pool5CellPortError::AssetAlreadyMapped)
        );

        let mut ledger = UnifiedPool5CellLedger::new(3, scope, registry).unwrap();
        let sk = [0x44u8; 32];
        let guard = [0x55u8; 32];
        let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);

        let cell_id: CellId = (77, 1);
        let pre_root = digest50(b"multi_asset_cell.pre", &[&[1u8; 8]]);
        let post_root = digest50(b"multi_asset_cell.post", &[&[2u8; 8]]);
        ledger.register_cell(cell_id, pre_root);

        let note_a = DrgPool5Note::standard(mint_a, 500, owner, [0x11; 24]);
        let note_b = DrgPool5Note::standard(mint_b, 800, owner, [0x22; 24]);
        let (idx_a, _) = ledger.deposit_shielded_note(note_a).unwrap();
        let (idx_b, root_ab) = ledger.deposit_shielded_note(note_b).unwrap();

        let (path_a, _) = ledger.pool_tree().opening(idx_a).unwrap();
        let (path_b, _) = ledger.pool_tree().opening(idx_b).unwrap();
        let inp_a = Pool5NoteSpendInput {
            note: note_a,
            leaf_idx: idx_a,
            sk_spend: sk,
            guardian_policy_root: guard,
            path: path_a,
        };
        let inp_b = Pool5NoteSpendInput {
            note: note_b,
            leaf_idx: idx_b,
            sk_spend: sk,
            guardian_policy_root: guard,
            path: path_b,
        };

        // Tooth 1: +1 inflation on change note strictly rejected.
        let inflated_out = DrgPool5Note::standard(mint_a, 301, owner, [0x31; 24]);
        let err_inf = Pool5CellValuePort::build_with_salt(
            ledger.registry(),
            cell_id,
            pre_root,
            post_root,
            root_ab,
            scope,
            vec![AssetDelta {
                asset: asset_a,
                delta: (-200i64) as u64,
            }],
            &[inp_a.clone()],
            vec![inflated_out],
            [0x9A; 32],
        );
        assert!(matches!(
            err_inf,
            Err(Pool5CellPortError::ConservationViolation {
                asset: 100,
                notes_in: 500,
                cell_delta: -200,
                notes_out: 301
            })
        ));

        // Tooth 2: Cross-asset laundering (500 A in -> 500 B out, 0 deltas) strictly rejected.
        let launder_out = DrgPool5Note::standard(mint_b, 500, owner, [0x32; 24]);
        let err_cross = Pool5CellValuePort::build_with_salt(
            ledger.registry(),
            cell_id,
            pre_root,
            post_root,
            root_ab,
            scope,
            vec![],
            &[inp_a.clone()],
            vec![launder_out],
            [0x9B; 32],
        );
        assert!(matches!(
            err_cross,
            Err(Pool5CellPortError::ConservationViolation { .. })
        ));

        // Tooth 3: Non-standard app_tag note rejected.
        let mut typed_out = DrgPool5Note::standard(mint_a, 300, owner, [0x33; 24]);
        typed_out.app_tag[0] = 0xFF;
        assert_eq!(
            Pool5CellValuePort::build_with_salt(
                ledger.registry(),
                cell_id,
                pre_root,
                post_root,
                root_ab,
                scope,
                vec![AssetDelta {
                    asset: asset_a,
                    delta: (-200i64) as u64,
                }],
                &[inp_a.clone()],
                vec![typed_out],
                [0x9C; 32],
            ),
            Err(Pool5CellPortError::NonStandardNote)
        );

        // Tooth 4: Wrong sk_spend rejected.
        let mut bad_sk_inp = inp_a.clone();
        bad_sk_inp.sk_spend[0] ^= 1;
        assert_eq!(
            Pool5CellValuePort::build_with_salt(
                ledger.registry(),
                cell_id,
                pre_root,
                post_root,
                root_ab,
                scope,
                vec![AssetDelta {
                    asset: asset_a,
                    delta: (-500i64) as u64,
                }],
                &[bad_sk_inp],
                vec![],
                [0x9D; 32],
            ),
            Err(Pool5CellPortError::OwnerAuthFailed)
        );

        // Honest multi-asset turn: cell absorbs 200 A (change 300 A) and releases 100 B (out 900 B).
        let out_a = DrgPool5Note::standard(mint_a, 300, owner, [0x41; 24]);
        let out_b = DrgPool5Note::standard(mint_b, 900, owner, [0x42; 24]);
        let salt = [0xAA; 32];
        let (port, pool_deltas) = Pool5CellValuePort::build_with_salt(
            ledger.registry(),
            cell_id,
            pre_root,
            post_root,
            root_ab,
            scope,
            vec![
                AssetDelta {
                    asset: asset_a,
                    delta: (-200i64) as u64,
                },
                AssetDelta {
                    asset: asset_b,
                    delta: 100,
                },
            ],
            &[inp_a.clone(), inp_b.clone()],
            vec![out_a, out_b],
            salt,
        )
        .expect("build multi-asset port");
        assert!(deltas_balanced(
            &[port.cell_deltas.clone(), pool_deltas].concat()
        ));

        // Tooth 5: Tampered 48 B DRGLINK/BUS/v1 commit48 rejected failure-atomically.
        let mut tampered_bus = port.clone();
        tampered_bus.bus_commit48[0] ^= 0x01;
        assert_eq!(
            ledger.settle_cell_port_turn(&tampered_bus, &[inp_a.clone(), inp_b.clone()], &salt),
            Err(Pool5CellPortError::BusCommit48Mismatch)
        );
        assert_eq!(ledger.cell_root(cell_id), Some(pre_root));
        assert!(!ledger.is_nullifier_spent(&port.in_nullifiers[0]));

        // Tooth 6: Tampered output note commitment rejected.
        let mut tampered_cm = port.clone();
        tampered_cm.out_commitments[0][0] ^= 0x80;
        assert_eq!(
            ledger.settle_cell_port_turn(&tampered_cm, &[inp_a.clone(), inp_b.clone()], &salt),
            Err(Pool5CellPortError::OutputCommitmentMismatch)
        );

        // Tooth 7: Wrong Umem pre_state_commit rejected.
        let mut bad_pre = port.clone();
        bad_pre.pre_state_commit[0] ^= 1;
        assert_eq!(
            ledger.settle_cell_port_turn(&bad_pre, &[inp_a.clone(), inp_b.clone()], &salt),
            Err(Pool5CellPortError::UmemRootMismatch)
        );

        // Settle honest multi-asset turn.
        ledger
            .settle_cell_port_turn(&port, &[inp_a.clone(), inp_b.clone()], &salt)
            .expect("settle honest multi-asset turn");
        assert_eq!(ledger.pool_supply(asset_a), 300);
        assert_eq!(ledger.pool_supply(asset_b), 900);

        // Tooth 8: Replaying already-spent nullifier on a second turn rejected.
        let post_root_2 = digest50(b"multi_asset_cell.post2", &[&[3u8; 8]]);
        let (replay_port, _) = Pool5CellValuePort::build_with_salt(
            ledger.registry(),
            cell_id,
            post_root,
            post_root_2,
            root_ab,
            scope,
            vec![AssetDelta {
                asset: asset_a,
                delta: (-500i64) as u64,
            }],
            &[inp_a.clone()],
            vec![],
            [0xBB; 32],
        )
        .expect("build replay port");
        assert_eq!(
            ledger.settle_cell_port_turn(&replay_port, &[inp_a], &[0xBB; 32]),
            Err(Pool5CellPortError::NullifierAlreadySpent)
        );
    }
}
