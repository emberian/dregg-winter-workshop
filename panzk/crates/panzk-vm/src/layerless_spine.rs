//! Runnable `LayerlessSpineHost` implementing `PanZk/Layerless/SpineTransition.lean` end-to-end.
//!
//! Connects all four verified subsystems on one pruned consensus state [`NecessityState`]:
//! 1. **Lean-emitted `ZkSlab` conservation & `BushelHost` turn verification** (zero Rust-authored
//!    constraint builders):
//!    - `conservation_k4.wprog` (`PanZk.Layerless.WprgEmit.conservationKernelWprg`, `13,858 B`);
//!    - `permuted_conservation_k4.slbc` (`PanZk.Layerless.PermutedConservation.permutedConservationSlbc`,
//!      `32,339 B`, unsorted 8-leg `SelfShout` bijection + strict-run 128-bit conservation);
//!    - `tab_escrow.wprog` (`PanZk.Bushel.Examples.tabWprg`, `39,784 B`) via [`BushelHost`] and
//!      [`TabCircuit::default_pinned`].
//! 2. **ERA-pinned burned `fake_exp` scalar bucket fee & exact signed `fee_excess` telescoping**
//!    matching `PanZk/Layerless/SpineTransition.lean §4`.
//! 3. **Orchard reorg-invariant nullifier derivation** (`rho_j = TurboShake12("RHO" || nf_in_0 || j)`,
//!    `nf = TurboShake12("NF" || nk || rho)`) batch-inserted into [`SortedGapTree`] (`(nft_root,
//!    nft_next_free)`) plus a Merkle Mountain Range ([`MmrPeaks`], `PanZk/Layerless/Mmr.lean`) for
//!    `tct_root`: the node keeps only the peaks, and note owners roll their own [`MmrWitness`]es
//!    forward from published block commitments.
//! 4. **Committee-free `DPWT` useful-inference checkpoints** via `dark-pouw`, which anybody checks
//!    and the workers of the genesis file make: a [`BondedWorkerSet`] that no turn changes
//!    (`active_since_era + 1 <= current_era`, `eta == 0` 1-pass),
//!    canonical [`WeightRegistry`] Merkle membership against `weight_registry_root`, strict Ed448
//!    verification, exact integer ASERT difficulty-weighted `cum_work` with discounted idle audit
//!    weight `gamma < 1`, and [`prefers_fork`] fork choice (strictly by `cum_work`, never block
//!    count).
//!
//! Every turn proof the host takes by default is hash-based ([`SpineProofPolicy::PureHashOnly`]).
//! A block's unsorted conservation turns can share one commitment and one opening
//! ([`TurnProof::PureHashSlabBatch`], [`LayerlessSpineHost::apply_checkpoint_block_batched`]).
//! An `SLBZ` v2 turn, the compressed form peers carry, is taken only under
//! [`SpineProofPolicy::AllowLatticeTransport`] and stays listed in
//! [`LayerlessSpineHost::lattice_exposure`] until a hash-based proof of the same statement
//! replaces it ([`LayerlessSpineHost::reanchor_pure_hash`]).

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

use dark_pouw::chain::{
    BlockTemplate, BondedWorkerSet, DpwtCheckpointBlock, DpwtReject, GENESIS_PARENT, verify_dpwt_ticket,
};
use dark_pouw::xof::Digest as Digest32;
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_compress::{
    SecurityTier, SlabCircuitSlbzError, SlabCircuitSlbzProof, prove_slab_circuit_slbz_v2,
    verify_slab_circuit_slbz_v2,
};
use dsig_field::keccak::{DIGEST_BYTES, digest50_framed as digest50_tagged, turboshake256};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::layout::Layout;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabBatchItem, SlabBatchProof, SlabCircuitError, SlabCircuitProof, prove_slab_circuit,
    prove_slab_circuit_batch, verify_slab_circuit, verify_slab_circuit_batch,
};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{WordAndCo, WordAndProof, WordCircuitBundle};
use dsig_slab::zk::{ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier};

use crate::bundle::{WordBundleStatement, WordBundleZkProof};
use crate::chain_cell::{ChainClass, ChainGenesis, ChainRules, ChainWords, LedgerClaim};
use crate::bushel_host::{
    AnchorView, AssetDelta, BushelHost, BushelId, CallAuthenticator, CoReceiptAnchorPin, FloorChecker, HostError,
    HostOp, InstanceId, PaywordPayout, SignedCall, TAB_VOUCHER_WIRE_BYTES, TabCircuit, TabState,
    tab_image_cells,
};
use crate::clock_wheel::{
    CLOCK_WHEEL_SPAN, ClockWheelCommit, ClockWheelError, ClockWheelItem, MortalClockWheel,
    MortalGapBucket,
};
use crate::co_receipt::{AssembledCoReceipt, BatchCoReceipt};
use crate::spine_sheetpan::{SheetpanCursor, SpineSheetpanCheckpoint, prove_spine_sheetpan_checkpoint};
use crate::sorted_gap_nft::{
    BatchInsertProof, BatchInsertStatement, BatchInsertWitness, Digest50, GapBatchDelta, GapLeaf,
    GapNftError, GapWitness, KEY_MAX, KEY_MIN, SortedGapTree, StatelessGapAccumulator,
    StatelessGapError, VerifiedNonMembership, cmp_digest50, nft_state_digest,
    prove_batch_nullifier_insert, verify_batch_nullifier_insert, verify_batch_witness_stateless,
};

mod snapshot;

/// Exact Lean-emitted `WPRG` v1 bytes for `PanZk.Layerless.WprgEmit.conservationKernelWprg`.
pub const CONSERVATION_K4_WPROG_BYTES: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/conservation_k4.wprog");

/// Pinned SHA-256 hex digest of [`CONSERVATION_K4_WPROG_BYTES`].
pub const CONSERVATION_K4_WPROG_SHA256: &str =
    "d80cb7cbe89e8875738aeab4cf136c5ea129495c235aab2e92f070d1ef650fef";

/// Exact Lean-emitted `SLBC` v1 bytes for `PanZk.Layerless.PermutedConservation.permutedConservationSlbc`.
pub const PERMUTED_CONSERVATION_K4_SLBC_BYTES: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/permuted_conservation_k4.slbc");

/// Pinned SHA-256 hex digest of [`PERMUTED_CONSERVATION_K4_SLBC_BYTES`].
pub const PERMUTED_CONSERVATION_K4_SLBC_SHA256: &str =
    "fdab9c915af510c758b63e05ef11c1c56267107b3d58610a48429600d8c4f060";

const PROTOCOL_CONSERVATION_K4: &[u8] = b"panzk-zkvm/layerless-conservation-k4/v1";
/// The label under which the conservation prover binds its generator to what it proves.
const PROVER_RNG_CONSERVATION_K4: &[u8] = b"panzk-zkvm/layerless-conservation-k4/prover-rng/v1";
const CONTEXT_PERMUTED_CONSERVATION: &[u8] = b"panzk-zkvm/layerless-permuted-conservation-k4/v1";
const DOMAIN_SPINE_HASH: u8 = 0x1F;
const TAG_RHO: &[u8] = b"RHO";
const TAG_NF: &[u8] = b"NF";
/// Canonical 11-byte ASCII tag for authenticated intra-batch ephemeral note commitments
/// matching `PanZk.Layerless.Spine.tagEphemeralNote`.
pub const TAG_EPHEMERAL_NOTE: &[u8; 11] = b"EPH_NOTE_V1";
/// Default maximum lifetime window in eras for mortal nullifier turns.
pub const DEFAULT_MORTAL_WINDOW_ERAS: u64 = 64;
/// Default coarse bucket quantization stride in eras for mortal nullifier turns.
/// Mortal turns must align `expiry_era % mortal_bucket_stride == 0`, capping simultaneously live
/// mortal buckets to at most `mortal_window_eras / mortal_bucket_stride + 1` (e.g., `<= 5` for
/// `(64, 16)`), protecting anonymity-set thickness and shrinking `MortalRingCommit` state `16x`.
pub const DEFAULT_MORTAL_BUCKET_STRIDE: u64 = 16;

/// Largest supported `log2` of the commitment accumulator's capacity.
pub const MAX_TCT_LOG2_CAPACITY: u32 = 48;

static PINNED_CONSERVATION_K4: OnceLock<WordCircuitBundle> = OnceLock::new();
static PINNED_PERMUTED_CONSERVATION_K4: OnceLock<LoadedSlabCircuit> = OnceLock::new();

fn hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Load and SHA-256-verify the canonical Lean-emitted `conservation_k4.wprog` circuit.
pub fn pinned_conservation_k4_bundle() -> Result<&'static WordCircuitBundle, SpineError> {
    let got = hex_lower(&sha256(CONSERVATION_K4_WPROG_BYTES));
    if got != CONSERVATION_K4_WPROG_SHA256 {
        return Err(SpineError::ArtifactPinMismatch {
            name: "conservation_k4.wprog",
            expected: CONSERVATION_K4_WPROG_SHA256,
            got,
        });
    }
    if let Some(b) = PINNED_CONSERVATION_K4.get() {
        return Ok(b);
    }
    let parsed = WordCircuitBundle::from_lean_wprg_bytes(CONSERVATION_K4_WPROG_BYTES)
        .map_err(|e| SpineError::Circuit(format!("conservation_k4.wprog decode: {e:?}")))?;
    Ok(PINNED_CONSERVATION_K4.get_or_init(|| parsed))
}

/// Load and SHA-256-verify the canonical Lean-emitted `permuted_conservation_k4.slbc` circuit.
pub fn pinned_permuted_conservation_k4_circuit() -> Result<&'static LoadedSlabCircuit, SpineError> {
    let got = hex_lower(&sha256(PERMUTED_CONSERVATION_K4_SLBC_BYTES));
    if got != PERMUTED_CONSERVATION_K4_SLBC_SHA256 {
        return Err(SpineError::ArtifactPinMismatch {
            name: "permuted_conservation_k4.slbc",
            expected: PERMUTED_CONSERVATION_K4_SLBC_SHA256,
            got,
        });
    }
    if let Some(c) = PINNED_PERMUTED_CONSERVATION_K4.get() {
        return Ok(c);
    }
    let parsed = LoadedSlabCircuit::from_slbc_bytes(PERMUTED_CONSERVATION_K4_SLBC_BYTES)
        .map_err(|e| SpineError::Circuit(format!("permuted_conservation_k4.slbc decode: {e:?}")))?;
    Ok(PINNED_PERMUTED_CONSERVATION_K4.get_or_init(|| parsed))
}

/// Embed a 32-byte `dark-pouw` `WeightRegistry` root losslessly into a 50-byte [`Digest50`].
pub fn encode_weight_registry_root(root32: &Digest32) -> Digest50 {
    let mut out = [0u8; DIGEST_BYTES];
    out[..32].copy_from_slice(root32);
    out
}

/// Extract the 32-byte `dark-pouw` `WeightRegistry` root from [`NecessityState::weight_registry_root`],
/// rejecting non-canonical trailing bytes.
pub fn decode_weight_registry_root(root50: &Digest50) -> Result<Digest32, SpineError> {
    if root50[32..].iter().any(|&b| b != 0) {
        return Err(SpineError::MalformedWeightRegistryRoot);
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&root50[..32]);
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------------------------

/// Errors produced by [`LayerlessSpineHost`] and its proof/state helpers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpineError {
    ArtifactPinMismatch { name: &'static str, expected: &'static str, got: String },
    InvalidParams(&'static str),
    MalformedWeightRegistryRoot,
    Circuit(String),
    TctFull,
    BadEnvelopeShape { turn_idx: usize },
    EraMismatch { turn_idx: usize, expected: u8, got: u8 },
    MortalWindowViolation {
        turn_idx: usize,
        expiry_era: u64,
        current_era: u64,
        max_window: u64,
        bucket_stride: u64,
    },
    MortalBucketRejected(String),
    EphemeralCutRejected(String),
    AnchorMismatch { turn_idx: usize },
    FeeMismatch { turn_idx: usize, expected: u64, got: u64 },
    NativeAssetMismatch { turn_idx: usize, expected: u64, got: u64 },
    UnauthorizedMint { turn_idx: usize },
    TurnProofRejected { turn_idx: usize, reason: String },
    /// The turn carries a lattice-based proof and the host takes hash-based proofs only, or takes
    /// them at a tier below its hash-based profile.
    LatticeProofRefused { turn_idx: usize },
    /// The turn names a hash-based profile other than the host's. The host verifies every turn at
    /// `SpineParams::zk_profile`; a proof does not choose its own.
    ProofProfileMismatch {
        turn_idx: usize,
        expected: BinZkProfile,
        got: BinZkProfile,
    },
    /// The block's shared hash-based proof is missing, unexpected or does not verify.
    PureHashBatchRejected(String),
    /// The host holds no lattice-anchored turn at this place, or the place is named twice.
    NotLatticeAnchored { height: u64, turn_idx: usize },
    BushelRejected { turn_idx: usize, reason: String },
    NftBatchRejected(String),
    NftError(GapNftError),
    FeeExcessOverflow,
    /// The block's turns burn more than `u64::MAX` in fees.
    BurnedFeeOverflow,
    HeightOverflow,
    CumWorkOverflow,
    /// The ticket's own relation ([`verify_dpwt_ticket`]) refuses it.
    DpwtRejected(DpwtReject),
    /// The ticket's time is more than six spacings past this validator's clock
    /// (`ChainBlock.fromPast`, the one check a receipt cannot make).
    TicketFromFuture { timestamp_ms: u64, now_ms: u64 },
    /// The chain cell refused the block with this code and reason (`ChainProg.Why`).
    ChainRefused { why: u64, reason: String },
    /// The chain cell's program has no step on the block's words, or its artifacts do not load.
    ChainCell(String),
    Host(HostError),
}

impl From<GapNftError> for SpineError {
    fn from(e: GapNftError) -> Self {
        SpineError::NftError(e)
    }
}

impl From<HostError> for SpineError {
    fn from(e: HostError) -> Self {
        SpineError::Host(e)
    }
}

impl From<SlabCircuitError> for SpineError {
    fn from(e: SlabCircuitError) -> Self {
        SpineError::Circuit(format!("{e:?}"))
    }
}

impl From<SlabCircuitSlbzError> for SpineError {
    fn from(e: SlabCircuitSlbzError) -> Self {
        SpineError::Circuit(format!("{e:?}"))
    }
}

// ---------------------------------------------------------------------------------------------
// 1. Core State, Era Ring, Bucket & Turn Envelope (`SpineTransition.lean §2`)
// ---------------------------------------------------------------------------------------------

/// The era clock (`PanZk.Layerless.Spine.EraRing`).
/// `anchors` holds recent `(tct_root_at_era_start, fee_excess_at_era_start)`, most recent first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EraRing {
    pub era: u64,
    pub anchors: Vec<(Digest50, i64)>,
}

/// Consensus commitment to one `expiry_era`-bucketed mortal `SortedGapNft` tree
/// (`PanZk.Layerless.Spine.MortalBucketCommit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MortalBucketCommit {
    pub expiry_era: u64,
    pub nft_root: Digest50,
    pub nft_next_free: u64,
}

/// Consensus-level `ERA`-windowed ring of live mortal nullifier bucket commitments
/// (`PanZk.Layerless.Spine.MortalRingCommit`). Expired buckets (`expiry_era < current_era`) are
/// evicted down to `0` bytes on era advancement.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MortalRingCommit {
    pub buckets: Vec<MortalBucketCommit>,
}

impl MortalRingCommit {
    pub fn lookup(&self, expiry_era: u64) -> Option<MortalBucketCommit> {
        self.buckets.iter().copied().find(|b| b.expiry_era == expiry_era)
    }

    pub fn upsert(&mut self, nb: MortalBucketCommit) {
        if let Some(slot) = self.buckets.iter_mut().find(|b| b.expiry_era == nb.expiry_era) {
            *slot = nb;
        } else {
            self.buckets.push(nb);
            self.buckets.sort_by_key(|b| b.expiry_era);
        }
    }

    pub fn evict_expired(&mut self, new_era: u64) -> usize {
        let before = self.buckets.len();
        self.buckets.retain(|b| b.expiry_era >= new_era);
        before - self.buckets.len()
    }

    pub fn digest(&self) -> Digest50 {
        let mut buf = Vec::with_capacity(8 + self.buckets.len() * (8 + DIGEST_BYTES + 8));
        buf.extend_from_slice(&(self.buckets.len() as u64).to_le_bytes());
        for b in &self.buckets {
            buf.extend_from_slice(&b.expiry_era.to_le_bytes());
            buf.extend_from_slice(&b.nft_root);
            buf.extend_from_slice(&b.nft_next_free.to_le_bytes());
        }
        digest50_tagged(b"layerless.mortal_ring.commit.v1", &[&buf])
    }
}

/// Mortal era validity-window & coarse-bucket alignment check matching
/// `PanZk.Layerless.Spine.mortalWindowOk`:
/// every mortal turn's `expiry_era` must satisfy `current_era <= exp <= current_era + max_window`
/// AND `exp % bucket_stride == 0` (`bucket_stride > 0`).
pub const fn mortal_window_ok(
    current_era: u64,
    max_window: u64,
    bucket_stride: u64,
    expiry_era: Option<u64>,
) -> bool {
    match expiry_era {
        None => true,
        Some(exp) => {
            bucket_stride > 0
                && exp >= current_era
                && (exp - current_era) <= max_window
                && exp % bucket_stride == 0
        }
    }
}

/// Checked upper bound on the number of simultaneously live coarse mortal buckets
/// (`PanZk.Layerless.Spine.active_mortal_buckets_le`): `max_window / bucket_stride + 1`.
/// Returns `None` if `bucket_stride == 0` or the count would overflow `u64`.
pub const fn try_max_active_mortal_buckets(max_window: u64, bucket_stride: u64) -> Option<u64> {
    if bucket_stride == 0 {
        None
    } else {
        (max_window / bucket_stride).checked_add(1)
    }
}

/// Upper bound on the number of simultaneously live coarse mortal buckets
/// (`PanZk.Layerless.Spine.active_mortal_buckets_le`): `max_window / bucket_stride + 1`
/// (saturating at `u64::MAX`; prefer [`try_max_active_mortal_buckets`] on untrusted inputs).
pub const fn max_active_mortal_buckets(max_window: u64, bucket_stride: u64) -> u64 {
    match try_max_active_mortal_buckets(max_window, bucket_stride) {
        Some(n) => n,
        None if bucket_stride == 0 => 0,
        None => u64::MAX,
    }
}

/// Checked quantization of a desired expiry era upward to the nearest valid coarse bucket boundary
/// (`exp % bucket_stride == 0`). Returns `None` if `bucket_stride == 0` or the aligned expiry
/// exceeds `u64::MAX` (never returns an unaligned saturated value).
pub const fn try_align_mortal_expiry(target_era: u64, bucket_stride: u64) -> Option<u64> {
    if bucket_stride == 0 {
        return None;
    }
    let rem = target_era % bucket_stride;
    if rem == 0 {
        Some(target_era)
    } else {
        target_era.checked_add(bucket_stride - rem)
    }
}

/// Quantize a desired expiry era upward to the nearest valid coarse bucket boundary
/// (`exp % bucket_stride == 0`). Returns `target_era` unchanged only when `bucket_stride == 0`;
/// prefer [`try_align_mortal_expiry`] to detect `u64::MAX` overflow explicitly.
pub const fn align_mortal_expiry(target_era: u64, bucket_stride: u64) -> u64 {
    if bucket_stride == 0 {
        return target_era;
    }
    match try_align_mortal_expiry(target_era, bucket_stride) {
        Some(aligned) => aligned,
        None => target_era - (target_era % bucket_stride),
    }
}

/// Full-node `ERA`-windowed ring of evictable coarse-bucketed mortal `SortedGapTree` trees
/// (`PanZk.Layerless.Spine.MortalNullifierRing`).
#[derive(Clone, Debug)]
pub struct MortalNullifierRing {
    current_era: u64,
    max_window: u64,
    bucket_stride: u64,
    nft_depth: usize,
    buckets: BTreeMap<u64, SortedGapTree>,
}

impl MortalNullifierRing {
    pub fn new(
        start_era: u64,
        max_window: u64,
        bucket_stride: u64,
        nft_depth: usize,
    ) -> Result<Self, SpineError> {
        if bucket_stride == 0 {
            return Err(SpineError::InvalidParams("mortal_bucket_stride must be positive"));
        }
        // Validate depth eagerly using a fresh SortedGapTree.
        let _ = SortedGapTree::new(nft_depth)?;
        Ok(Self {
            current_era: start_era,
            max_window,
            bucket_stride,
            nft_depth,
            buckets: BTreeMap::new(),
        })
    }

    pub fn current_era(&self) -> u64 {
        self.current_era
    }

    pub fn max_window(&self) -> u64 {
        self.max_window
    }

    pub fn bucket_stride(&self) -> u64 {
        self.bucket_stride
    }

    pub fn max_live_buckets(&self) -> u64 {
        max_active_mortal_buckets(self.max_window, self.bucket_stride)
    }

    pub fn nft_depth(&self) -> usize {
        self.nft_depth
    }

    pub fn live_bucket_count(&self) -> usize {
        self.buckets.len()
    }

    pub fn window_valid(&self, expiry_era: u64) -> bool {
        mortal_window_ok(self.current_era, self.max_window, self.bucket_stride, Some(expiry_era))
    }

    pub fn bucket(&self, expiry_era: u64) -> Option<&SortedGapTree> {
        self.buckets.get(&expiry_era)
    }

    /// Bytes retained for `expiry_era` (`100` bytes per live `GapLeaf`, `0` once evicted!).
    pub fn bytes_for_expiry(&self, expiry_era: u64) -> usize {
        self.buckets
            .get(&expiry_era)
            .map_or(0, |t| (t.next_free_idx() as usize).saturating_mul(2 * DIGEST_BYTES))
    }

    /// Total bytes retained across all expired buckets (`expiry_era < current_era`).
    /// Always `0` after [`Self::advance_era`].
    pub fn expired_bytes(&self) -> usize {
        self.buckets
            .iter()
            .filter(|&(&exp, _)| exp < self.current_era)
            .map(|(_, t)| (t.next_free_idx() as usize).saturating_mul(2 * DIGEST_BYTES))
            .sum()
    }

    pub fn contains_nullifier(&self, expiry_era: u64, nf: &Digest50) -> bool {
        self.buckets.get(&expiry_era).is_some_and(|t| t.contains_nullifier(nf))
    }

    /// Check whether `nf` appears in ANY live mortal bucket.
    pub fn contains_nullifier_any_live(&self, nf: &Digest50) -> bool {
        self.buckets.values().any(|t| t.contains_nullifier(nf))
    }

    /// Snapshot the consensus [`MortalRingCommit`] over all currently live buckets.
    pub fn commit(&self) -> MortalRingCommit {
        let buckets = self
            .buckets
            .iter()
            .map(|(&expiry_era, tree)| MortalBucketCommit {
                expiry_era,
                nft_root: tree.root(),
                nft_next_free: tree.next_free_idx(),
            })
            .collect();
        MortalRingCommit { buckets }
    }

    /// Check window guard and insert sorted nullifiers into `expiry_era`'s bucket.
    pub fn insert_mortal(
        &mut self,
        expiry_era: u64,
        sorted_nfs: &[Digest50],
    ) -> Result<BatchInsertWitness, SpineError> {
        if !self.window_valid(expiry_era) {
            return Err(SpineError::MortalWindowViolation {
                turn_idx: 0,
                expiry_era,
                current_era: self.current_era,
                max_window: self.max_window,
                bucket_stride: self.bucket_stride,
            });
        }
        if sorted_nfs.is_empty() {
            return Err(SpineError::MortalBucketRejected("empty mortal nullifier batch".into()));
        }
        let tree = match self.buckets.get_mut(&expiry_era) {
            Some(t) => t,
            None => {
                let fresh = SortedGapTree::new(self.nft_depth)?;
                self.buckets.entry(expiry_era).or_insert(fresh)
            }
        };
        Ok(tree.apply_batch(sorted_nfs)?)
    }

    /// Monotonically advance `current_era` to `new_era` and evict ALL buckets with
    /// `expiry_era < new_era` down to `0` permanent bytes!
    pub fn advance_era(&mut self, new_era: u64) -> Result<usize, SpineError> {
        if new_era < self.current_era {
            return Err(SpineError::MortalBucketRejected("era must advance monotonically".into()));
        }
        self.current_era = new_era;
        let before = self.buckets.len();
        self.buckets.retain(|&exp, _| exp >= new_era);
        Ok(before - self.buckets.len())
    }
}

/// Stateless spine nullifier & mortal-wheel validator pairing a constant-RAM
/// [`StatelessGapAccumulator`] (`48 B` root + `4,096`-delta-ring, zero eternal [`SortedGapTree`]
/// leaves in RAM) with a 4-level × 64-slot [`MortalClockWheel`] (`O(1)` whole-bucket `0`-byte
/// eviction on era advancement and `48 B` [`ClockWheelCommit`]).
#[derive(Clone, Debug)]
pub struct StatelessSpineNullifierValidator {
    eternal_gap: StatelessGapAccumulator,
    mortal_wheel: MortalClockWheel,
    max_window: u64,
    bucket_stride: u64,
}

impl StatelessSpineNullifierValidator {
    pub fn new(
        start_era: u64,
        max_window: u64,
        bucket_stride: u64,
        nft_depth: usize,
    ) -> Result<Self, SpineError> {
        if bucket_stride == 0 {
            return Err(SpineError::InvalidParams("mortal_bucket_stride must be positive"));
        }
        if try_max_active_mortal_buckets(max_window, bucket_stride).is_none() {
            return Err(SpineError::InvalidParams("max_active_mortal_buckets overflow"));
        }
        if max_window >= CLOCK_WHEEL_SPAN.saturating_sub(1) {
            return Err(SpineError::InvalidParams("mortal_window_eras exceeds HierarchicalClockWheel span"));
        }
        let eternal_gap = StatelessGapAccumulator::new(nft_depth)
            .map_err(|e| SpineError::NftBatchRejected(format!("stateless gap init: {e:?}")))?;
        let mortal_wheel = MortalClockWheel::new(start_era, nft_depth)
            .map_err(|e| SpineError::MortalBucketRejected(format!("mortal clock wheel init: {e:?}")))?;
        Ok(Self { eternal_gap, mortal_wheel, max_window, bucket_stride })
    }

    pub(crate) fn from_verified_snapshot(
        start_era: u64,
        max_window: u64,
        bucket_stride: u64,
        nft_depth: usize,
        eternal_root: Digest50,
        eternal_next_free: u64,
        mortal_buckets: BTreeMap<u64, SortedGapTree>,
    ) -> Result<Self, SpineError> {
        let eternal_seq = eternal_next_free.saturating_sub(1);
        let eternal_gap = StatelessGapAccumulator::from_verified_snapshot(
            nft_depth,
            eternal_root,
            eternal_next_free,
            eternal_seq,
        )
        .map_err(|e| SpineError::NftBatchRejected(format!("stateless gap restore: {e:?}")))?;
        let mut mortal_wheel = MortalClockWheel::new(start_era, nft_depth)
            .map_err(|e| SpineError::MortalBucketRejected(format!("mortal clock wheel restore: {e:?}")))?;
        for (expiry_era, tree) in mortal_buckets {
            let deadline = expiry_era
                .checked_add(1)
                .ok_or_else(|| SpineError::MortalBucketRejected("expiry_era + 1 overflow".into()))?;
            let seq = tree.next_free_idx().saturating_sub(1);
            mortal_wheel
                .restore_bucket(deadline, MortalGapBucket { expiry_era: deadline, tree, seq })
                .map_err(|e| SpineError::MortalBucketRejected(format!("mortal bucket restore: {e:?}")))?;
        }
        Ok(Self { eternal_gap, mortal_wheel, max_window, bucket_stride })
    }

    #[inline]
    pub fn current_era(&self) -> u64 {
        self.mortal_wheel.current_era()
    }

    #[inline]
    pub fn max_window(&self) -> u64 {
        self.max_window
    }

    #[inline]
    pub fn bucket_stride(&self) -> u64 {
        self.bucket_stride
    }

    #[inline]
    pub fn eternal_gap(&self) -> &StatelessGapAccumulator {
        &self.eternal_gap
    }

    #[inline]
    pub fn eternal_gap_root(&self) -> dsig_binfield::BinDigest {
        self.eternal_gap.committed_gap_root()
    }

    #[inline]
    pub fn mortal_wheel(&self) -> &MortalClockWheel {
        &self.mortal_wheel
    }

    #[inline]
    pub fn mortal_wheel_commit(&self) -> ClockWheelCommit {
        self.mortal_wheel.commit()
    }

    /// Look up the live mortal bucket for spine `expiry_era` (stored at wheel deadline `expiry_era + 1`).
    pub fn bucket_for_expiry(&self, expiry_era: u64) -> Option<&MortalGapBucket> {
        let deadline = expiry_era.checked_add(1)?;
        self.mortal_wheel.bucket(deadline)
    }

    /// Check whether `nf` is already spent in `expiry_era`'s live mortal bucket.
    pub fn contains_mortal_nullifier(&self, expiry_era: u64, nf: &Digest50) -> bool {
        self.bucket_for_expiry(expiry_era)
            .is_some_and(|b| b.contains_nullifier(nf))
    }

    /// Check whether `nf` is already spent in **any** live mortal bucket across the clock wheel.
    pub fn contains_mortal_nullifier_any_live(&self, nf: &Digest50) -> bool {
        self.mortal_wheel.contains_nullifier_any_live(nf)
    }

    /// Resident leaf bytes for spine `expiry_era`'s mortal bucket (`0` once evicted).
    pub fn bytes_for_expiry(&self, expiry_era: u64) -> usize {
        self.bucket_for_expiry(expiry_era)
            .map_or(0, |b| b.payload_bytes())
    }

    /// Total expired bytes retained in the clock wheel (always `0`).
    pub fn expired_bytes(&self) -> usize {
        self.mortal_wheel.expired_retained_bytes()
    }

    /// Canonical [`MortalRingCommit`] derived directly from all live [`MortalClockWheel`] buckets,
    /// sorted strictly by logical spine `expiry_era = bucket.expiry_era - 1`.
    pub fn mortal_ring_commit(&self) -> MortalRingCommit {
        let mut buckets: Vec<MortalBucketCommit> = self
            .mortal_wheel
            .iter_live_buckets()
            .filter_map(|b| {
                let expiry_era = b.expiry_era.checked_sub(1)?;
                Some(MortalBucketCommit {
                    expiry_era,
                    nft_root: b.tree.root(),
                    nft_next_free: b.tree.next_free_idx(),
                })
            })
            .collect();
        buckets.sort_by_key(|b| b.expiry_era);
        MortalRingCommit { buckets }
    }

    /// Verify and apply an eternal run-grouped [`BatchInsertWitness`] 100% statelessly without
    /// storing any eternal [`SortedGapTree`] leaves in RAM, enforcing cross-namespace disjointness
    /// against all live mortal buckets.
    pub fn apply_eternal_batch(
        &mut self,
        wit: &BatchInsertWitness,
    ) -> Result<GapBatchDelta, StatelessGapError> {
        for nf in &wit.statement.nullifiers {
            if self.mortal_wheel.contains_nullifier_any_live(nf) {
                return Err(StatelessGapError::GapNft(GapNftError::AlreadySpent));
            }
        }
        self.eternal_gap.apply_batch_witness(wit)
    }

    /// Advance the eternal [`StatelessGapAccumulator`] after an external succinct `SlabProof`
    /// verification, enforcing cross-namespace disjointness against all live mortal buckets.
    pub fn apply_eternal_slab_root(
        &mut self,
        post_merkle_root: Digest50,
        post_next_free_idx: u64,
        sorted_nfs: &[Digest50],
    ) -> Result<(), StatelessGapError> {
        for nf in sorted_nfs {
            if self.mortal_wheel.contains_nullifier_any_live(nf) {
                return Err(StatelessGapError::GapNft(GapNftError::AlreadySpent));
            }
        }
        self.eternal_gap
            .apply_verified_root_transition(post_merkle_root, post_next_free_idx, sorted_nfs)
    }

    /// Verify eternal non-membership against any snapshot `0 <= j <= 4,096` deltas old.
    pub fn verify_eternal_non_membership(
        &self,
        nf: &Digest50,
        wit: &GapWitness,
    ) -> Result<VerifiedNonMembership, StatelessGapError> {
        if self.mortal_wheel.contains_nullifier_any_live(nf) {
            return Err(StatelessGapError::GapNft(GapNftError::AlreadySpent));
        }
        self.eternal_gap.verify_non_membership(nf, wit)
    }

    /// Insert sorted mortal nullifiers into the hierarchical clock-wheel bucket for `expiry_era`,
    /// enforcing `mortal_window_ok`, global cross-bucket uniqueness across all live mortal buckets
    /// and recent eternal deltas, and scheduling eviction at `deadline = expiry_era + 1`.
    pub fn insert_mortal(
        &mut self,
        expiry_era: u64,
        sorted_nfs: &[Digest50],
    ) -> Result<BatchInsertWitness, SpineError> {
        self.insert_mortal_checked(expiry_era, sorted_nfs, None)
    }

    fn insert_mortal_checked(
        &mut self,
        expiry_era: u64,
        sorted_nfs: &[Digest50],
        mirror: Option<&SortedGapTree>,
    ) -> Result<BatchInsertWitness, SpineError> {
        // A ring miss proves absence only when every insertion is retained.
        // This also covers a restored accumulator whose ring starts empty.
        if !sorted_nfs.is_empty() && self.eternal_gap.recent_delta_ring().oldest_seq() != 0 {
            let tree = mirror.filter(|t| {
                t.root() == self.eternal_gap.committed_merkle_root()
                    && t.next_free_idx() == self.eternal_gap.next_free_idx()
            }).ok_or_else(|| SpineError::MortalBucketRejected(
                "mortal insertion requires complete eternal history or a matching mirror".into(),
            ))?;
            if sorted_nfs.iter().any(|nf| tree.contains_nullifier(nf)) {
                return Err(SpineError::NftError(GapNftError::AlreadySpent));
            }
        }
        let cur = self.current_era();
        if !mortal_window_ok(cur, self.max_window, self.bucket_stride, Some(expiry_era)) {
            return Err(SpineError::MortalWindowViolation {
                turn_idx: 0,
                expiry_era,
                current_era: cur,
                max_window: self.max_window,
                bucket_stride: self.bucket_stride,
            });
        }
        for nf in sorted_nfs {
            if self.mortal_wheel.contains_nullifier_any_live(nf)
                || self.eternal_gap.contains_in_recent_delta_ring(nf)
            {
                return Err(SpineError::NftError(GapNftError::AlreadySpent));
            }
        }
        let deadline = expiry_era
            .checked_add(1)
            .ok_or_else(|| SpineError::MortalBucketRejected("expiry_era + 1 overflow".into()))?;
        self.mortal_wheel
            .insert_mortal(deadline, sorted_nfs)
            .map_err(|e| match e {
                ClockWheelError::GapNft(ge) => SpineError::NftError(ge),
                other => SpineError::MortalBucketRejected(format!("{other:?}")),
            })
    }

    /// Advance the spine era monotonically to `new_era`, evicting every mortal bucket with
    /// `expiry_era < new_era` down to `0` bytes in `O(1)` amortized wheel time.
    pub fn advance_era(&mut self, new_era: u64) -> Result<usize, SpineError> {
        let evicted = self
            .mortal_wheel
            .advance_era(new_era)
            .map_err(|e| SpineError::MortalBucketRejected(format!("{e:?}")))?;
        Ok(evicted.len())
    }
}

/// The pruned Tier-2 spine state (`PanZk.Layerless.Spine.NecessityState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NecessityState {
    pub tct_root: Digest50,
    pub nft_root: Digest50,
    pub nft_next_free: u64,
    pub era_ring: EraRing,
    pub fee_excess: i64,
    pub height: u64,
    pub cum_work: u128,
    pub weight_registry_root: Digest50,
    pub mortal_ring: MortalRingCommit,
}

impl NecessityState {
    /// The ledger digest: the 50-byte length-framed digest of every field, the era ring's
    /// anchors and the mortal ring's commitment included. The chain's cell holds the ledger as
    /// these seven words ([`dsig_field::keccak::digest50_to_words`]); a block's ledger leaf
    /// states the digests before and after it (`crate::chain_cell`).
    pub fn digest(&self) -> Digest50 {
        let mut anchors = Vec::with_capacity(8 + self.era_ring.anchors.len() * (DIGEST_BYTES + 8));
        anchors.extend_from_slice(&(self.era_ring.anchors.len() as u64).to_le_bytes());
        for (root, excess) in &self.era_ring.anchors {
            anchors.extend_from_slice(root);
            anchors.extend_from_slice(&excess.to_le_bytes());
        }
        digest50_tagged(
            b"layerless.spine.ledger.v1",
            &[
                &self.tct_root,
                &self.nft_root,
                &self.nft_next_free.to_le_bytes(),
                &self.era_ring.era.to_le_bytes(),
                &anchors,
                &self.fee_excess.to_le_bytes(),
                &self.height.to_le_bytes(),
                &self.cum_work.to_le_bytes(),
                &self.weight_registry_root,
                &self.mortal_ring.digest(),
            ],
        )
    }
}

/// Bucket silhouette class (`PanZk.Layerless.Spine.EnvelopeBucket`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvelopeBucket {
    Small,
    Large,
}

impl EnvelopeBucket {
    /// Nullifiers and commitments per side of a bucket (`EnvelopeBucket.k`).
    pub const fn k(self) -> usize {
        match self {
            EnvelopeBucket::Small => 2,
            EnvelopeBucket::Large => 8,
        }
    }

    const fn tag(self) -> u8 {
        match self {
            EnvelopeBucket::Small => 0,
            EnvelopeBucket::Large => 1,
        }
    }
}

/// Parameters governing the layerless spine transition (`PanZk.Layerless.Spine.SpineParams`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineParams {
    pub native_asset: u64,
    pub target_gas: i64,
    pub small_weight: i64,
    pub large_weight: i64,
    pub small_factor: u64,
    pub large_factor: u64,
    pub fee_den: u64,
    pub era_len: u64,
    pub era_window: usize,
    pub mortal_window_eras: u64,
    pub mortal_bucket_stride: u64,
    pub nft_depth: usize,
    /// The commitment accumulator holds at most `2^tct_log2_capacity` commitments.
    pub tct_log2_capacity: u32,
    pub zk_profile: BinZkProfile,
}

impl SpineParams {
    pub fn validate(&self) -> Result<(), SpineError> {
        if self.fee_den == 0 {
            return Err(SpineError::InvalidParams("fee_den must be positive"));
        }
        if self.era_len == 0 {
            return Err(SpineError::InvalidParams("era_len must be positive"));
        }
        if self.era_window == 0 {
            return Err(SpineError::InvalidParams("era_window must be positive"));
        }
        if self.mortal_bucket_stride == 0 {
            return Err(SpineError::InvalidParams("mortal_bucket_stride must be positive"));
        }
        if try_max_active_mortal_buckets(self.mortal_window_eras, self.mortal_bucket_stride).is_none() {
            return Err(SpineError::InvalidParams("mortal bucket count overflows u64"));
        }
        if self.mortal_window_eras >= CLOCK_WHEEL_SPAN.saturating_sub(1) {
            return Err(SpineError::InvalidParams("mortal_window_eras exceeds HierarchicalClockWheel span"));
        }
        if self.tct_log2_capacity == 0 || self.tct_log2_capacity > MAX_TCT_LOG2_CAPACITY {
            return Err(SpineError::InvalidParams("tct_log2_capacity out of range 1..=48"));
        }
        Ok(())
    }

    pub const fn max_active_mortal_buckets(&self) -> u64 {
        max_active_mortal_buckets(self.mortal_window_eras, self.mortal_bucket_stride)
    }

    pub const fn bucket_weight(&self, bucket: EnvelopeBucket) -> i64 {
        match bucket {
            EnvelopeBucket::Small => self.small_weight,
            EnvelopeBucket::Large => self.large_weight,
        }
    }

    pub const fn bucket_factor(&self, bucket: EnvelopeBucket) -> u64 {
        match bucket {
            EnvelopeBucket::Small => self.small_factor,
            EnvelopeBucket::Large => self.large_factor,
        }
    }
}

/// Era tag every envelope of the current era must carry (`SpineTransition.eraTag`).
pub const fn era_tag(s: &NecessityState) -> u8 {
    (s.era_ring.era % 256) as u8
}

/// `(tct_root, fee_excess)` pinned at the start of the current era (`SpineTransition.pinned`).
pub fn pinned(s: &NecessityState) -> (Digest50, i64) {
    s.era_ring.anchors.first().copied().unwrap_or((s.tct_root, s.fee_excess))
}

// ---------------------------------------------------------------------------------------------
// 2. Orchard Reorg-Invariant Nullifier Derivation (`SpineTransition.lean §3`)
// ---------------------------------------------------------------------------------------------

/// Encode `"RHO" || nf_in_0 || j` (`SpineTransition.encRho`).
pub fn enc_rho(nf0: &Digest50, j: u8) -> [u8; 54] {
    let mut out = [0u8; 54];
    out[..3].copy_from_slice(TAG_RHO);
    out[3..53].copy_from_slice(nf0);
    out[53] = j;
    out
}

/// Derive `rho_j = TurboShake12("RHO" || nf_in_0 || j)` (`SpineTransition.rhoOf`).
pub fn rho_of(nf0: &Digest50, j: u8) -> Digest50 {
    let pre = enc_rho(nf0, j);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_SPINE_HASH, &mut out);
    out
}

/// Encode `"NF" || nk || rho` (`SpineTransition.encNf`).
pub fn enc_nf(nk: &Digest50, rho: &Digest50) -> [u8; 102] {
    let mut out = [0u8; 102];
    out[..2].copy_from_slice(TAG_NF);
    out[2..52].copy_from_slice(nk);
    out[52..102].copy_from_slice(rho);
    out
}

/// Derive `nf = TurboShake12("NF" || nk || rho)` (`SpineTransition.nfOf`).
pub fn nf_of(nk: &Digest50, rho: &Digest50) -> Digest50 {
    let pre = enc_nf(nk, rho);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_SPINE_HASH, &mut out);
    out
}

/// Protocol-wide domain-separated nullifier accumulator class (`AUDIT_W5_04 #02`).
///
/// Cryptographically binds every note/authority nullifier to its single admissible accumulator
/// namespace (`Eternal` vs `Mortal(aligned_expiry_era)`), making mortal↔mortal, mortal↔eternal,
/// and post-expiry reclassification double-spends structurally impossible.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NullifierClass {
    /// Permanent bearer note nullifier anchored in [`StatelessGapAccumulator`].
    Eternal,
    /// Time-bounded mortal authority nullifier anchored in [`MortalClockWheel`] at `aligned_expiry_era`.
    Mortal(u64),
}

impl NullifierClass {
    #[inline]
    pub const fn from_expiry(expiry_era: Option<u64>) -> Self {
        match expiry_era {
            None => NullifierClass::Eternal,
            Some(exp) => NullifierClass::Mortal(exp),
        }
    }

    #[inline]
    pub const fn expiry_era(self) -> Option<u64> {
        match self {
            NullifierClass::Eternal => None,
            NullifierClass::Mortal(exp) => Some(exp),
        }
    }

    #[inline]
    pub fn encode_into(self, out: &mut Vec<u8>) {
        match self {
            NullifierClass::Eternal => out.push(0),
            NullifierClass::Mortal(exp) => {
                out.push(1);
                out.extend_from_slice(&exp.to_le_bytes());
            }
        }
    }
}

const TAG_NF_CLASSED: &[u8] = b"NF_CLS_V1";
const TAG_NF_SCOPED: &[u8] = b"NF_SCOPE_V1";

/// Encode `"NF_CLS_V1" || class_tag || nk || rho` for class-bound nullifier derivation.
pub fn enc_nf_classed(nk: &Digest50, rho: &Digest50, class: NullifierClass) -> Vec<u8> {
    let mut out = Vec::with_capacity(TAG_NF_CLASSED.len() + 9 + 2 * DIGEST_BYTES);
    out.extend_from_slice(TAG_NF_CLASSED);
    class.encode_into(&mut out);
    out.extend_from_slice(nk);
    out.extend_from_slice(rho);
    out
}

/// Derive a domain-separated nullifier cryptographically bound to `class`:
/// `nf = TurboShake12("NF_CLS_V1" || class || nk || rho)`.
/// A note created under `Mortal(E)` cannot produce a valid nullifier for `Mortal(E')` (`E' != E`)
/// or `Eternal`, closing post-expiry reclassification permanently.
pub fn nf_of_classed(nk: &Digest50, rho: &Digest50, class: NullifierClass) -> Digest50 {
    let pre = enc_nf_classed(nk, rho, class);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_SPINE_HASH, &mut out);
    out
}

/// Reorg-invariant class-bound output nullifier:
/// `nf = H("NF_CLS_V1" || class || nk || H("RHO" || nf_in_0 || j))`.
pub fn output_nf_classed(nk: &Digest50, nf0: &Digest50, j: u8, class: NullifierClass) -> Digest50 {
    nf_of_classed(nk, &rho_of(nf0, j), class)
}

/// Verify that `nf` is the exact domain-separated nullifier for `(nk, rho, class)`.
#[inline]
pub fn verify_nullifier_class_binding(
    nk: &Digest50,
    rho: &Digest50,
    class: NullifierClass,
    nf: &Digest50,
) -> bool {
    nf_of_classed(nk, rho, class) == *nf
}

/// Derive the canonical class-scoped nullifier tag `H("NF_SCOPE_V1" || class || raw_nf)`.
pub fn scoped_nullifier(raw_nf: &Digest50, class: NullifierClass) -> Digest50 {
    let mut pre = Vec::with_capacity(TAG_NF_SCOPED.len() + 9 + DIGEST_BYTES);
    pre.extend_from_slice(TAG_NF_SCOPED);
    class.encode_into(&mut pre);
    pre.extend_from_slice(raw_nf);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_SPINE_HASH, &mut out);
    out
}

/// Reorg-invariant output nullifier `nf = H("NF" || nk || H("RHO" || nf_in_0 || j))`
/// (`SpineTransition.outputNf`). Independent of block/tree position.
pub fn output_nf(nk: &Digest50, nf0: &Digest50, j: u8) -> Digest50 {
    nf_of(nk, &rho_of(nf0, j))
}

/// Encode `"EPH_NOTE_V1" || asset_le8 || amount_le8 || nf_50 || salt_32` (`109` bytes),
/// matching `PanZk.Layerless.Spine.encEphemeralNote` byte-for-byte.
pub fn enc_ephemeral_note(asset: u64, amount: u64, nf: &Digest50, salt: &[u8; 32]) -> [u8; 109] {
    let mut out = [0u8; 109];
    out[..11].copy_from_slice(TAG_EPHEMERAL_NOTE);
    out[11..19].copy_from_slice(&asset.to_le_bytes());
    out[19..27].copy_from_slice(&amount.to_le_bytes());
    out[27..77].copy_from_slice(nf);
    out[77..109].copy_from_slice(salt);
    out
}

/// Authenticated intra-batch ephemeral note commitment (`PanZk.Layerless.Spine.ephemeralNoteCm`),
/// binding `(asset, amount, nf, salt)` without exposing the spending key `nk`.
pub fn ephemeral_note_cm(asset: u64, amount: u64, nf: &Digest50, salt: &[u8; 32]) -> Digest50 {
    let pre = enc_ephemeral_note(asset, amount, nf, salt);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_SPINE_HASH, &mut out);
    out
}

/// Authenticated intra-batch ephemeral note cut-elimination link
/// (`PanZk.Layerless.Spine.EphemeralLink`): cancels output
/// `turns[producer_turn].cms[producer_out_slot]` against input
/// `turns[consumer_turn].nfs[consumer_in_slot]` inside the same spine block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EphemeralLink {
    pub producer_turn: usize,
    pub producer_out_slot: usize,
    pub consumer_turn: usize,
    pub consumer_in_slot: usize,
    pub cm: Digest50,
    pub nf: Digest50,
    pub asset: u64,
    pub amount: u64,
    pub salt: [u8; 32],
}

/// Result of running [`cut_eliminate_batch`] across a block's turns and ephemeral links.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutEliminatedBatch {
    pub eternal_nfs: Vec<Digest50>,
    pub mortal_nfs: BTreeMap<u64, Vec<Digest50>>,
    pub surviving_cms: Vec<Digest50>,
    pub eliminated_count: usize,
}

fn split_raw_legs(legs: &[PermutedRawLeg], ins: &mut Vec<(u64, u64)>, outs: &mut Vec<(u64, u64)>) {
    for leg in legs {
        if leg.is_output {
            outs.push((leg.asset, leg.amount));
        } else {
            ins.push((leg.asset, leg.amount));
        }
    }
}

/// Extract verified `(input_legs, output_legs)` as `(asset, amount)` multisets from a turn proof
/// so [`cut_eliminate_batch`] can verify every cut against the turns' proven conservation legs.
fn turn_proof_legs<P>(proof: &TurnProof<P>) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
    let mut ins = Vec::new();
    let mut outs = Vec::new();
    match proof {
        TurnProof::PureHashSlabBatch(p) => split_raw_legs(&p.unsorted_legs, &mut ins, &mut outs),
        TurnProof::PermutedConservationK4Slbz(p) => split_raw_legs(&p.unsorted_legs, &mut ins, &mut outs),
        TurnProof::ConservationK4(p) => {
            for leg in &p.legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
        TurnProof::PermutedConservationK4(p) => {
            for leg in &p.unsorted_legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
        TurnProof::BushelTab(p) => {
            for leg in &p.conservation.legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
        TurnProof::PaywordTab(p) => {
            for leg in &p.conservation.legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
        TurnProof::CoReceipt(p) => {
            for leg in &p.conservation.legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
        TurnProof::BatchCoReceipt(p) => {
            for leg in &p.conservation.unsorted_legs {
                if leg.is_output {
                    outs.push((leg.asset, leg.amount));
                } else {
                    ins.push((leg.asset, leg.amount));
                }
            }
        }
    }
    (ins, outs)
}

/// **Intra-batch ephemeral note cut-elimination (`cut_eliminate_batch`)**, matching
/// `PanZk.Layerless.Spine.cutEliminateBatch`:
///
/// Validates every [`EphemeralLink`] for:
/// 1. Strict causal DAG order (`producer_turn < consumer_turn < turns.len()`);
/// 2. Linearity (no producer output slot or consumer input slot cut more than once);
/// 3. Exact slot binding (`turns[i].cms[out_slot] == cm`, `turns[j].nfs[in_slot] == nf`);
/// 4. Cryptographic commitment authentication (`cm == ephemeral_note_cm(asset, amount, &nf, &salt)`);
/// 5. Exact per-turn conservation-leg matching (the producer turn's verified proof outputs
///    `(asset, amount)` and the consumer turn's verified proof consumes `(asset, amount)`).
///
/// Eliminates the cancelled `(cm, nf)` pairs from persistent TCT and NFT/mortal-ring I/O while
/// leaving every turn's burned fee 100% intact.
pub fn cut_eliminate_batch<P>(
    turns: &[TurnEnvelope<P>],
    links: &[EphemeralLink],
) -> Result<CutEliminatedBatch, SpineError> {
    let mut cut_outs: HashSet<(usize, usize)> = HashSet::with_capacity(links.len());
    let mut cut_ins: HashSet<(usize, usize)> = HashSet::with_capacity(links.len());

    // Remaining unmatched verified legs per turn: (in_legs, out_legs) multisets.
    let mut remaining_legs: Vec<(Vec<(u64, u64)>, Vec<(u64, u64)>)> =
        turns.iter().map(|t| turn_proof_legs(&t.proof)).collect();

    for (idx, link) in links.iter().enumerate() {
        if link.producer_turn >= link.consumer_turn || link.consumer_turn >= turns.len() {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: invalid causal order ({} -> {} of {})",
                link.producer_turn,
                link.consumer_turn,
                turns.len()
            )));
        }
        let prod = &turns[link.producer_turn];
        let cons = &turns[link.consumer_turn];
        let Some(&cm_slot) = prod.cms.get(link.producer_out_slot) else {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: producer_out_slot {} out of bounds",
                link.producer_out_slot
            )));
        };
        let Some(&nf_slot) = cons.nfs.get(link.consumer_in_slot) else {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: consumer_in_slot {} out of bounds",
                link.consumer_in_slot
            )));
        };
        if cm_slot != link.cm || nf_slot != link.nf {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: cm/nf slot binding mismatch"
            )));
        }
        if ephemeral_note_cm(link.asset, link.amount, &link.nf, &link.salt) != link.cm {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: ephemeral note commitment authentication failed"
            )));
        }
        if !cut_outs.insert((link.producer_turn, link.producer_out_slot)) {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: double-cut of producer slot ({}, {})",
                link.producer_turn, link.producer_out_slot
            )));
        }
        if !cut_ins.insert((link.consumer_turn, link.consumer_in_slot)) {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: double-cut of consumer slot ({}, {})",
                link.consumer_turn, link.consumer_in_slot
            )));
        }
        // Match and consume one verified output leg on producer and one input leg on consumer.
        let prod_outs = &mut remaining_legs[link.producer_turn].1;
        let Some(pos_out) = prod_outs.iter().position(|&l| l == (link.asset, link.amount)) else {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: producer turn {} lacks output leg ({}, {})",
                link.producer_turn, link.asset, link.amount
            )));
        };
        prod_outs.swap_remove(pos_out);

        let cons_ins = &mut remaining_legs[link.consumer_turn].0;
        let Some(pos_in) = cons_ins.iter().position(|&l| l == (link.asset, link.amount)) else {
            return Err(SpineError::EphemeralCutRejected(format!(
                "link {idx}: consumer turn {} lacks input leg ({}, {})",
                link.consumer_turn, link.asset, link.amount
            )));
        };
        cons_ins.swap_remove(pos_in);
    }

    let mut eternal_nfs = Vec::new();
    let mut mortal_nfs: BTreeMap<u64, Vec<Digest50>> = BTreeMap::new();
    let mut surviving_cms = Vec::new();
    let mut block_seen_nfs: HashSet<Digest50> = HashSet::new();

    for (t_idx, turn) in turns.iter().enumerate() {
        for (slot, &nf) in turn.nfs.iter().enumerate() {
            if !cut_ins.contains(&(t_idx, slot)) {
                // Global block-wide uniqueness across eternal AND all mortal buckets!
                if !block_seen_nfs.insert(nf) {
                    return Err(SpineError::NftError(GapNftError::DuplicateNullifier));
                }
                match turn.expiry_era {
                    None => eternal_nfs.push(nf),
                    Some(exp) => mortal_nfs.entry(exp).or_default().push(nf),
                }
            }
        }
        for (slot, &cm) in turn.cms.iter().enumerate() {
            if !cut_outs.contains(&(t_idx, slot)) {
                surviving_cms.push(cm);
            }
        }
    }

    Ok(CutEliminatedBatch {
        eternal_nfs,
        mortal_nfs,
        surviving_cms,
        eliminated_count: links.len(),
    })
}

// ---------------------------------------------------------------------------------------------
// 3. Era-Pinned Burned `fake_exp` Fee & Exact Signed Telescoping (`SpineTransition.lean §4`)
// ---------------------------------------------------------------------------------------------

/// Minimal exact 256-bit unsigned integer (`[lo .. hi]` little-endian 64-bit limbs) used strictly
/// so `fake_exp_nat` and `fake_exp` match Lean `PanZk.Layerless.Spine.fakeExp` unbounded `Nat`
/// arithmetic bit-for-bit across the entire `u64 × i64 × u64` domain (including `u64::MAX` with
/// negative exponents!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U256([u64; 4]);

impl U256 {
    const ZERO: Self = Self([0; 4]);

    #[inline]
    const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    #[inline]
    const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    const fn cmp_val(self, other: Self) -> Ordering {
        let mut i = 4;
        while i > 0 {
            i -= 1;
            if self.0[i] < other.0[i] {
                return Ordering::Less;
            }
            if self.0[i] > other.0[i] {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }

    #[inline]
    const fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        let mut i = 0;
        while i < 4 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
            i += 1;
        }
        if carry != 0 { None } else { Some(Self(out)) }
    }

    #[inline]
    const fn sub_unchecked(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut borrow = 0u128;
        let mut i = 0;
        while i < 4 {
            let a = self.0[i] as u128;
            let b = (rhs.0[i] as u128) + borrow;
            if a >= b {
                out[i] = (a - b) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
            i += 1;
        }
        Self(out)
    }

    #[inline]
    const fn checked_mul_u64(self, rhs: u64) -> Option<Self> {
        let r = rhs as u128;
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        let mut i = 0;
        while i < 4 {
            let prod = (self.0[i] as u128) * r + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
            i += 1;
        }
        if carry != 0 { None } else { Some(Self(out)) }
    }

    /// Exact quotient `self / divisor` for any `0 < divisor < 2^128`.
    fn div_u128(self, divisor: u128) -> Self {
        debug_assert!(divisor > 0);
        let d = Self::from_u128(divisor);
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        for bit in (0..256).rev() {
            let limb = bit / 64;
            let shift = bit % 64;
            let n_bit = (self.0[limb] >> shift) & 1;
            // Shift `r` left by 1 and OR in `n_bit` (`r < d < 2^128` so `2*r + 1 < 2^129 < 2^256`).
            let c0 = r.0[0] >> 63;
            let c1 = r.0[1] >> 63;
            let c2 = r.0[2] >> 63;
            r.0[0] = (r.0[0] << 1) | n_bit;
            r.0[1] = (r.0[1] << 1) | c0;
            r.0[2] = (r.0[2] << 1) | c1;
            r.0[3] = (r.0[3] << 1) | c2;
            if r.cmp_val(d) != Ordering::Less {
                r = r.sub_unchecked(d);
                q.0[limb] |= 1u64 << shift;
            }
        }
        q
    }

    #[inline]
    const fn to_u128(self) -> Option<u128> {
        if self.0[2] != 0 || self.0[3] != 0 {
            None
        } else {
            Some((self.0[0] as u128) | ((self.0[1] as u128) << 64))
        }
    }
}

/// Compute exact unbounded `PanZk.Layerless.Spine.fakeExpNat(factor, num, den)` if it is `<= cap`,
/// or return `None` when the exact value strictly exceeds `cap` (`cap <= (2^64 - 1)^2 < 2^128`).
///
/// Because `cap < 2^128` and `den < 2^64`, the early-exit ceiling `limit = (cap + 1) * den` is
/// `< 2^192`, so every live `acc * num < 2^192 * 2^64 = 2^256` fits in `U256` with zero overflow.
fn fake_exp_nat_exact_capped(factor: u64, num: u64, den: u64, cap: u128) -> Option<u128> {
    assert!(den > 0, "fake_exp denominator must be positive");
    let den128 = den as u128;
    // Exact threshold: `out >= (cap + 1) * den` iff `out / den > cap`.
    let cap_plus_one = U256::from_u128(cap)
        .checked_add(U256::from_u128(1))
        .expect("cap < u128::MAX");
    let limit = cap_plus_one
        .checked_mul_u64(den)
        .expect("(cap + 1) * den < 2^192 < 2^256");

    let mut acc = U256::from_u128((factor as u128) * den128);
    let mut out = U256::ZERO;
    for i in 1u128..=128 {
        if acc.is_zero() {
            break;
        }
        out = match out.checked_add(acc) {
            Some(s) if s.cmp_val(limit) == Ordering::Less => s,
            _ => return None,
        };
        let next_num = acc.checked_mul_u64(num)?;
        acc = next_num.div_u128(den128 * i);
    }
    let q = out.div_u128(den128).to_u128()?;
    if q > cap { None } else { Some(q) }
}

/// Integer Taylor accumulation of `min(u64::MAX, factor * e^(num / den))` with 128-step fuel,
/// matching `min (2^64 - 1) (PanZk.Layerless.Spine.fakeExpNat factor num den)` bit-for-bit across
/// the entire `u64` domain.
pub fn fake_exp_nat(factor: u64, num: u64, den: u64) -> u64 {
    match fake_exp_nat_exact_capped(factor, num, den, u64::MAX as u128) {
        Some(v) => v as u64,
        None => u64::MAX,
    }
}

/// Exact signed exponential `min(u64::MAX, factor * e^(x / den))` matching
/// `PanZk.Layerless.Spine.fakeExp` bit-for-bit across the entire `u64 × i64 × u64` domain!
/// For negative exponents, evaluates `factor^2 / max(1, fakeExpNat(factor, |x|, den))` using
/// unclamped exact `U256` arithmetic (never pre-clamping the denominator to `u64::MAX`).
pub fn fake_exp(factor: u64, x: i64, den: u64) -> u64 {
    assert!(den > 0, "fake_exp denominator must be positive");
    if x >= 0 {
        fake_exp_nat(factor, x as u64, den)
    } else {
        if factor == 0 {
            return 0;
        }
        let abs_x = (-(x as i128)) as u64;
        let num_sq = (factor as u128) * (factor as u128);
        match fake_exp_nat_exact_capped(factor, abs_x, den, num_sq) {
            Some(denom) => {
                let d = denom.max(1);
                (num_sq / d).min(u64::MAX as u128) as u64
            }
            // Exact denominator strictly exceeds `factor^2`, so exact integer quotient is 0!
            None => 0,
        }
    }
}

/// Uniform scalar fee per `(era, bucket)` (`SpineTransition.envelopeFee`).
pub fn envelope_fee(params: &SpineParams, state: &NecessityState, bucket: EnvelopeBucket) -> u64 {
    let (_, era_excess) = pinned(state);
    fake_exp(params.bucket_factor(bucket), era_excess, params.fee_den)
}

/// Era ring after a block (`SpineTransition.nextEraRing`).
pub fn next_era_ring(
    params: &SpineParams,
    state: &NecessityState,
    tct_post: Digest50,
    excess_post: i64,
) -> EraRing {
    if (state.height + 1).is_multiple_of(params.era_len) {
        let mut anchors = Vec::with_capacity((state.era_ring.anchors.len() + 1).min(params.era_window));
        anchors.push((tct_post, excess_post));
        for &a in state.era_ring.anchors.iter().take(params.era_window.saturating_sub(1)) {
            anchors.push(a);
        }
        EraRing { era: state.era_ring.era + 1, anchors }
    } else {
        state.era_ring.clone()
    }
}

// ---------------------------------------------------------------------------------------------
// 4. Merkle Mountain Range commitment accumulator (`PanZk/Layerless/Mmr.lean`)
// ---------------------------------------------------------------------------------------------

pub use crate::mmr::{MmrPeaks, MmrWitness};

// ---------------------------------------------------------------------------------------------
// 5. Turn Proofs Over Real Lean-Emitted Circuits (`conservation_k4`, `permuted_conservation_k4`, `tab_escrow`)
// ---------------------------------------------------------------------------------------------

/// One sorted conservation leg matching `PanZk.Layerless.WprgEmit` (`K = 4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConservationK4Leg {
    pub asset: u64,
    pub amount: u64,
    pub is_output: bool,
    pub same_next: bool,
}

/// One unsorted conservation leg matching `PanZk.Layerless.PermutedConservation.RawLeg` (`2K = 8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PermutedRawLeg {
    pub asset: u64,
    pub amount: u64,
    pub is_output: bool,
}

/// Hiding `ZkSlab` proof of the Lean-emitted `conservation_k4.wprog` kernel bound to a turn envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationK4Proof {
    pub anchor_tct_root: Digest50,
    pub native_asset: u64,
    pub fee: u64,
    pub legs: [ConservationK4Leg; 4],
    pub word_proof: HiddenProof<WordAndProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkSlabOpening,
}

impl ConservationK4Proof {
    /// Assemble the 25-word input vector of `PanZk.Layerless.WprgEmit.kernelS`.
    pub fn input_words(native_asset: u64, fee: u64, legs: &[ConservationK4Leg; 4]) -> [u64; 25] {
        let mut out = [0u64; 25];
        out[7] = native_asset;
        out[8] = fee;
        for (i, leg) in legs.iter().enumerate() {
            out[9 + 4 * i] = leg.asset;
            out[10 + 4 * i] = leg.amount;
            out[11 + 4 * i] = u64::from(leg.is_output);
            out[12 + 4 * i] = u64::from(leg.same_next);
        }
        out
    }

    fn digest(&self) -> Digest50 {
        let mut words = Vec::with_capacity(25 * 8);
        for w in Self::input_words(self.native_asset, self.fee, &self.legs) {
            words.extend_from_slice(&w.to_le_bytes());
        }
        digest50_tagged(b"layerless.proof.conservation_k4", &[&self.anchor_tct_root, &words])
    }
}

/// Hiding `ZkSlab` proof of the Lean-emitted `permuted_conservation_k4.slbc` circuit (unsorted
/// 8-leg `SelfShout` bijection + strict-run 128-bit conservation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermutedConservationK4Proof {
    pub anchor_tct_root: Digest50,
    /// `[sp, mint, burn]` (`Target.fee native fee` is `[native, 0, fee]`).
    pub target: [u64; 3],
    pub unsorted_legs: [PermutedRawLeg; 8],
    pub slab_proof: SlabCircuitProof,
}

impl PermutedConservationK4Proof {
    /// Assemble the 27 public I/O words matching `PermutedConservation.encodePubIo`.
    pub fn pub_io(target: [u64; 3], legs: &[PermutedRawLeg; 8]) -> [u64; 27] {
        let mut out = [0u64; 27];
        out[0] = target[0];
        out[1] = target[1];
        out[2] = target[2];
        for (i, leg) in legs.iter().enumerate() {
            out[3 + 3 * i] = leg.asset;
            out[4 + 3 * i] = leg.amount;
            out[5 + 3 * i] = u64::from(leg.is_output);
        }
        out
    }

    fn digest(&self) -> Digest50 {
        permuted_statement_digest(
            b"layerless.proof.permuted_conservation_k4",
            &self.anchor_tct_root,
            self.target,
            &self.unsorted_legs,
        )
    }
}

fn permuted_statement_digest(
    label: &[u8],
    anchor_tct_root: &Digest50,
    target: [u64; 3],
    unsorted_legs: &[PermutedRawLeg; 8],
) -> Digest50 {
    let mut words = Vec::with_capacity(27 * 8);
    for w in PermutedConservationK4Proof::pub_io(target, unsorted_legs) {
        words.extend_from_slice(&w.to_le_bytes());
    }
    digest50_tagged(label, &[anchor_tct_root, &words])
}

/// The statement of an unsorted 8-leg conservation turn whose proof is not its own: it is one
/// instance of the block's shared hash-based proof, in block order
/// ([`LayerlessSpineHost::apply_checkpoint_block_batched`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermutedConservationK4Claim {
    pub anchor_tct_root: Digest50,
    /// `[sp, mint, burn]`.
    pub target: [u64; 3],
    pub unsorted_legs: [PermutedRawLeg; 8],
}

impl PermutedConservationK4Claim {
    fn digest(&self) -> Digest50 {
        permuted_statement_digest(
            b"layerless.proof.permuted_conservation_k4.batch",
            &self.anchor_tct_root,
            self.target,
            &self.unsorted_legs,
        )
    }
}

/// Joint proof for a `TabEscrowBushel` turn: authenticates the [`SignedCall`] on [`BushelHost`],
/// verifies a hiding `ZkSlab` [`WordBundleZkProof`] over Lean's pinned `tab_escrow.wprog`, and
/// verifies the accompanying `conservation_k4.wprog` proof carrying the escrow delta and era-pinned fee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BushelTabTurnProof<P = core::convert::Infallible> {
    pub anchor_tct_root: Digest50,
    pub call: SignedCall<P>,
    pub tab_state_before: TabState,
    pub tab_stmt: WordBundleStatement,
    pub tab_proof: WordBundleZkProof,
    pub conservation: ConservationK4Proof,
}

// A turn's escrow state and conservation legs are proved on `ZkSlabProver`: every proof a spine
// turn carries is a hiding one.
dsig_slab::impl_hiding_proof!(ConservationK4Proof);
const _: () = dsig_slab::zk::assert_hiding::<HiddenProof<WordAndProof>>();
const _: () = dsig_slab::zk::assert_hiding::<HiddenProof<WiringProof>>();
const _: () = dsig_slab::zk::assert_hiding::<ZkSlabOpening>();
const _: () = dsig_slab::zk::assert_hiding::<WordBundleZkProof>();
const _: () = dsig_slab::zk::assert_hiding::<SlabCircuitProof>();

impl<P> BushelTabTurnProof<P> {
    fn digest(&self) -> Digest50 {
        let call_msg = self.call.message();
        let cons_dig = self.conservation.digest();
        digest50_tagged(
            b"layerless.proof.bushel_tab",
            &[&self.anchor_tct_root, &call_msg, &cons_dig],
        )
    }
}

/// `108 B` `dregg-tab` `DVCH0001` 24-round `Keccak-256` PayWord voucher settlement turn on
/// [`LayerlessSpineHost`]: settles the voucher against a PayWord-anchored `Tab` escrow on
/// [`BushelHost`] (cross-checked against Lean's `tab_escrow.wprog`) and binds the emitted payout
/// and era-pinned burned fee inside a hiding `ZkSlab` [`ConservationK4Proof`]. Anyone may carry
/// the turn; its outputs are the ones the anchor's worker tagged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PaywordTabTurnProof {
    pub anchor_tct_root: Digest50,
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub voucher_bytes: [u8; TAB_VOUCHER_WIRE_BYTES],
    /// The anchor's worker's tag over
    /// [`payword_payout_message`](crate::bushel_host::payword_payout_message) with the binding
    /// [`payword_turn_payout_binding`] of this turn.
    pub worker_tag: Vec<u8>,
    pub conservation: ConservationK4Proof,
}

/// What the worker of a PayWord anchor tags to direct a voucher's payout into one turn: every
/// nullifier and commitment of the turn past the first of each. The first two are the escrow's
/// own receipt, which the host fixes and the worker does not know before it previews the
/// settlement.
pub fn payword_turn_payout_binding(nfs: &[Digest50], cms: &[Digest50]) -> Digest50 {
    let counts = [(nfs.len() as u64).to_le_bytes(), (cms.len() as u64).to_le_bytes()];
    let mut parts: Vec<&[u8]> = vec![&counts[0], &counts[1]];
    parts.extend(nfs.iter().skip(1).map(|d| &d[..]));
    parts.extend(cms.iter().skip(1).map(|d| &d[..]));
    digest50_tagged(b"layerless.payword.payout", &parts)
}

impl PaywordTabTurnProof {
    fn digest(&self) -> Digest50 {
        let cons_dig = self.conservation.digest();
        digest50_tagged(
            b"layerless.proof.payword_tab",
            &[
                &self.anchor_tct_root,
                &self.bushel_id.to_le_bytes(),
                &self.instance_id.to_le_bytes(),
                &self.voucher_bytes,
                &self.worker_tag,
                &cons_dig,
            ],
        )
    }
}

/// Proof carried by a shielded [`TurnEnvelope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TurnProof<P = core::convert::Infallible> {
    ConservationK4(Box<ConservationK4Proof>),
    PermutedConservationK4(Box<PermutedConservationK4Proof>),
    BushelTab(Box<BushelTabTurnProof<P>>),
    PaywordTab(Box<PaywordTabTurnProof>),
    CoReceipt(Box<AssembledCoReceipt>),
    /// A `k`-party batch (`PanZk.Bushel.BatchCoReceipt`) in a `Large` envelope.
    BatchCoReceipt(Box<BatchCoReceipt>),
    /// An unsorted 8-leg conservation turn proved as one instance of the block's shared
    /// hash-based proof.
    PureHashSlabBatch(Box<PermutedConservationK4Claim>),
    /// An unsorted 8-leg conservation turn in its compressed `SLBZ` v2 form, as peers carry it.
    /// Its soundness rests on lattice assumptions; the host takes it only under
    /// [`SpineProofPolicy::AllowLatticeTransport`].
    PermutedConservationK4Slbz(Box<PermutedConservationK4SlbzProof>),
}

impl<P> TurnProof<P> {
    pub fn digest(&self) -> Digest50 {
        match self {
            TurnProof::ConservationK4(p) => p.digest(),
            TurnProof::PermutedConservationK4(p) => p.digest(),
            TurnProof::BushelTab(p) => p.digest(),
            TurnProof::PaywordTab(p) => p.digest(),
            TurnProof::CoReceipt(p) => p.digest(),
            TurnProof::BatchCoReceipt(p) => p.digest(),
            TurnProof::PureHashSlabBatch(p) => p.digest(),
            TurnProof::PermutedConservationK4Slbz(p) => p.digest(),
        }
    }
}

/// A shielded turn envelope with bucket-fixed silhouette (`PanZk.Layerless.Spine.TurnEnvelope`).
/// Carries no fee field: the burned fee is pinned solely by `(era, bucket)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnEnvelope<P = core::convert::Infallible> {
    pub nfs: Vec<Digest50>,
    pub cms: Vec<Digest50>,
    pub era_idx: u8,
    pub bucket: EnvelopeBucket,
    /// `None` = eternal bearer note routed to permanent `SortedGapNft`;
    /// `Some(exp)` = mortal authority routed to bucket `exp` of [`MortalNullifierRing`].
    pub expiry_era: Option<u64>,
    pub proof: TurnProof<P>,
}

impl<P> TurnEnvelope<P> {
    /// `TurnEnvelope.wellShaped` (`nfs.len() == bucket.k() && cms.len() == bucket.k()`).
    pub fn well_shaped(&self) -> bool {
        self.nfs.len() == self.bucket.k() && self.cms.len() == self.bucket.k()
    }

    /// Public silhouette observable apart from opaque digests (`TurnEnvelope.silhouette`).
    /// Honestly includes `expiry_era`, which travels in the clear on the wire; mortal turns
    /// quantize `expiry_era` to coarse `mortal_bucket_stride` boundaries so at most
    /// `mortal_window_eras / mortal_bucket_stride + 1` buckets can be live simultaneously.
    pub fn silhouette(&self) -> (EnvelopeBucket, usize, usize, u8, Option<u64>) {
        (self.bucket, self.nfs.len(), self.cms.len(), self.era_idx, self.expiry_era)
    }

    /// Canonical 50-byte digest of the envelope's proof (`TurnEnvelope.proofDigest`).
    pub fn proof_digest(&self) -> Digest50 {
        self.proof.digest()
    }
}

fn envelope_binding_bytes(
    anchor_tct_root: &Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(73 + (nfs.len() + cms.len()) * DIGEST_BYTES);
    out.extend_from_slice(anchor_tct_root);
    out.push(era_idx);
    out.push(bucket.tag());
    NullifierClass::from_expiry(expiry_era).encode_into(&mut out);
    out.extend_from_slice(&(nfs.len() as u32).to_le_bytes());
    for nf in nfs {
        out.extend_from_slice(nf);
    }
    out.extend_from_slice(&(cms.len() as u32).to_le_bytes());
    for cm in cms {
        out.extend_from_slice(cm);
    }
    out
}

/// Causal bit-by-bit witness solver for `mul_rows`-free Lean `WPRG` v1 circuits.
/// Reads every constraint strictly from the `WordCircuitBundle` that Lean's bytes decode to.
fn solve_causal_lean_wprg_witness(
    bundle: &WordCircuitBundle,
    inputs: &[u64; 25],
) -> Result<Vec<u64>, SpineError> {
    if bundle.input_words != inputs.len() || !bundle.mul_rows.is_empty() {
        return Err(SpineError::Circuit("unexpected conservation_k4.wprog shape".into()));
    }
    let sys = &bundle.and_system;
    if bundle.num_words() != bundle.input_words + sys.num_rows() {
        return Err(SpineError::Circuit("non-causal conservation_k4.wprog word count".into()));
    }
    let mut w = vec![0u64; bundle.num_words()];
    w[..inputs.len()].copy_from_slice(inputs);
    for row in 0..sys.num_rows() {
        let target_word = bundle.input_words + row;
        let mut val = 0u64;
        for bit in 0..64 {
            w[target_word] = val;
            let [a, b, c] = sys.eval_row(row, &w);
            if (((a & b) ^ c) >> bit) & 1 != 0 {
                val |= 1u64 << bit;
            }
        }
        w[target_word] = val;
        let [a, b, c] = sys.eval_row(row, &w);
        if (a & b) ^ c != 0 {
            return Err(SpineError::Circuit(format!("causal solve failed at row {row}")));
        }
    }
    if !bundle.eval_check(&w) {
        return Err(SpineError::Circuit("solved witness failed conservation_k4.wprog".into()));
    }
    Ok(w)
}

fn build_conservation_k4_wiring(
    layout: &Layout,
    co: &WordAndCo<'_>,
    bundle: &WordCircuitBundle,
    inputs: &[u64; 25],
) -> Wiring {
    let mut wiring = Wiring::default();
    for (idx, &val) in inputs.iter().enumerate() {
        wiring.fix_word(co.bit_position(layout, idx, 0), val, 64);
    }
    // Pin output verdict word (slot 4) to 1 (`conservationWprg_sound_iff`).
    wiring.fix_word(co.bit_position(layout, bundle.output_offset + 4, 0), 1, 64);
    wiring
}

fn conservation_k4_statement_bytes(
    anchor_tct_root: &Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    inputs: &[u64; 25],
) -> Vec<u8> {
    let env_bind = envelope_binding_bytes(anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    let mut stmt = Vec::with_capacity(32 + env_bind.len() + 25 * 8);
    stmt.extend_from_slice(&sha256(CONSERVATION_K4_WPROG_BYTES));
    stmt.extend_from_slice(&env_bind);
    for &x in inputs {
        stmt.extend_from_slice(&x.to_le_bytes());
    }
    stmt
}

/// The conservation prover's generator: keyed on `seed`, the statement and the solved witness,
/// so a seed reused with other legs draws unrelated blinds, and one seed with one turn gives
/// one proof. The permuted, batched and `SLBZ` provers bind theirs in `dsig_slab::slab_circuit`.
fn conservation_k4_rng(seed: [u8; 32], stmt: &[u8], witness: &[u64]) -> XofRng {
    XofRng::bound(seed, PROVER_RNG_CONSERVATION_K4, &[stmt], &[witness])
}

/// Prove a sorted `K = 4` conservation turn directly on Lean's pinned `conservation_k4.wprog`,
/// mixing fresh OS CSPRNG entropy with `seed` by default.
#[allow(clippy::too_many_arguments)]
pub fn prove_conservation_k4_proof(
    anchor_tct_root: Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    native_asset: u64,
    fee: u64,
    legs: [ConservationK4Leg; 4],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<ConservationK4Proof, SpineError> {
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/layerless/conservation_k4/fresh-seed/v1", seed)
        .map_err(|e| SpineError::Circuit(format!("operating-system entropy unavailable: {e}")))?;
    prove_conservation_k4_proof_with_fixed_seed_for_testing(
        anchor_tct_root,
        era_idx,
        bucket,
        nfs,
        cms,
        expiry_era,
        native_asset,
        fee,
        legs,
        profile,
        fresh,
    )
}

/// Deterministic test-only twin of [`prove_conservation_k4_proof`] keyed solely on `seed`.
#[allow(clippy::too_many_arguments)]
pub fn prove_conservation_k4_proof_with_fixed_seed_for_testing(
    anchor_tct_root: Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    native_asset: u64,
    fee: u64,
    legs: [ConservationK4Leg; 4],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<ConservationK4Proof, SpineError> {
    let bundle = pinned_conservation_k4_bundle()?;
    let inputs = ConservationK4Proof::input_words(native_asset, fee, &legs);
    let witness = solve_causal_lean_wprg_witness(bundle, &inputs)?;
    if witness[bundle.output_offset + 4] != 1 {
        return Err(SpineError::Circuit("conservation_k4 verdict is 0 (turn does not conserve)".into()));
    }
    let sys = &bundle.and_system;
    let layout = Layout::new(&[("cons", sys.segment_vars())])
        .map_err(|e| SpineError::Circuit(format!("layout: {e:?}")))?;
    let co = WordAndCo::new(&layout, "cons", sys)
        .map_err(|e| SpineError::Circuit(format!("word co: {e:?}")))?;
    let wiring = build_conservation_k4_wiring(&layout, &co, bundle, &inputs);

    let stmt =
        conservation_k4_statement_bytes(&anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era, &inputs);
    let mut rng = conservation_k4_rng(seed, &stmt, &witness);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, &witness, &mut data);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];
    const MAX_GP_RETRIES: usize = 16;
    for attempt in 0..MAX_GP_RETRIES {
        let mut tp = BinTranscript::new(PROTOCOL_CONSERVATION_K4);
        let mut sp = ZkSlabProver::commit_uniform(
            layout.clone(), &data, &shapes, &stmt, profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut tp,
        )
        .map_err(|e| SpineError::Circuit(format!("commit: {e:?}")))?;
        let word_proof = sp
            .run_hidden(&co, &mut rng, &mut tp)
            .map_err(|e| SpineError::Circuit(format!("prove word: {e:?}")))?;
        let wiring_proof = sp
            .run_hidden(&wiring, &mut rng, &mut tp)
            .map_err(|e| SpineError::Circuit(format!("prove wiring: {e:?}")))?;
        match sp.open_slab(&mut tp) {
            Ok(opening) => {
                return Ok(ConservationK4Proof {
                    anchor_tct_root,
                    native_asset,
                    fee,
                    legs,
                    word_proof,
                    wiring_proof,
                    opening,
                });
            }
            Err(ZkSlabError::GeneralPosition) if attempt + 1 < MAX_GP_RETRIES => continue,
            Err(e) => return Err(SpineError::Circuit(format!("open: {e:?}"))),
        }
    }
    Err(SpineError::Circuit("open: Uniform general-position retries exhausted".into()))
}

/// Verify a [`ConservationK4Proof`] against Lean's pinned `conservation_k4.wprog`.
#[allow(clippy::too_many_arguments)]
pub fn verify_conservation_k4_proof(
    proof: &ConservationK4Proof,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    profile: BinZkProfile,
) -> Result<(), SpineError> {
    let bundle = pinned_conservation_k4_bundle()?;
    let inputs = ConservationK4Proof::input_words(proof.native_asset, proof.fee, &proof.legs);
    let sys = &bundle.and_system;
    let layout = Layout::new(&[("cons", sys.segment_vars())])
        .map_err(|e| SpineError::Circuit(format!("layout: {e:?}")))?;
    let co = WordAndCo::new(&layout, "cons", sys)
        .map_err(|e| SpineError::Circuit(format!("word co: {e:?}")))?;
    let wiring = build_conservation_k4_wiring(&layout, &co, bundle, &inputs);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];
    let stmt = conservation_k4_statement_bytes(
        &proof.anchor_tct_root,
        era_idx,
        bucket,
        nfs,
        cms,
        expiry_era,
        &inputs,
    );
    let mut tv = BinTranscript::new(PROTOCOL_CONSERVATION_K4);
    let mut sv = ZkSlabVerifier::new_for_opening(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        profile,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut tv,
    )
    .map_err(|e| SpineError::Circuit(format!("verifier init: {e:?}")))?;
    sv.run_hidden(&co, &proof.word_proof, &mut tv)
        .map_err(|e| SpineError::Circuit(format!("verify word: {e:?}")))?;
    sv.run_hidden(&wiring, &proof.wiring_proof, &mut tv)
        .map_err(|e| SpineError::Circuit(format!("verify wiring: {e:?}")))?;
    sv.finish_slab(&proof.opening, &mut tv)
        .map_err(|e| SpineError::Circuit(format!("finish: {e:?}")))
}

/// Build the exact 436-word witness for `PanZk.Layerless.PermutedConservation.permutedConservationSlab`
/// from unsorted 8-leg turn inputs and `(sp, mint, burn)` target, matching `stepLocalVal` in Lean.
pub fn build_permuted_conservation_witness(
    target: [u64; 3],
    unsorted: &[PermutedRawLeg; 8],
) -> Result<Vec<u64>, SpineError> {
    const UNSORTED_OFF: usize = 3;
    const PERM_OFF: usize = 27;
    const INV_OFF: usize = 35;
    const SORTED_OFF: usize = 43;
    const W_ZERO: usize = 67;
    const W_ONE: usize = 68;
    const INIT_ST_OFF: usize = 69;
    const STEP_OFF: usize = 74;
    const STEP_STRIDE: usize = 45;
    const FINAL_OFF: usize = STEP_OFF + 8 * STEP_STRIDE;
    const TOTAL_WORDS: usize = FINAL_OFF + 2;

    let mut perm: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    perm.sort_by_key(|&u| (unsorted[u].asset, u));
    let mut inv: [usize; 8] = [0; 8];
    for (s, &u) in perm.iter().enumerate() {
        inv[u] = s;
    }

    let mut w = vec![0u64; TOTAL_WORDS];
    w[0] = target[0];
    w[1] = target[1];
    w[2] = target[2];
    for (u, leg) in unsorted.iter().enumerate() {
        w[UNSORTED_OFF + 3 * u] = leg.asset;
        w[UNSORTED_OFF + 3 * u + 1] = leg.amount;
        w[UNSORTED_OFF + 3 * u + 2] = u64::from(leg.is_output);
    }
    for s in 0..8 {
        w[PERM_OFF + s] = perm[s] as u64;
        w[INV_OFF + s] = inv[s] as u64;
        let leg = unsorted[perm[s]];
        w[SORTED_OFF + 3 * s] = leg.asset;
        w[SORTED_OFF + 3 * s + 1] = leg.amount;
        w[SORTED_OFF + 3 * s + 2] = u64::from(leg.is_output);
    }
    w[W_ZERO] = 0;
    w[W_ONE] = 1;
    // Initial state `(credLo, credHi, debLo, debHi, seen) = (0, 0, 0, 0, 0)` already zeroed at 69..74.

    let st_off = |s: usize| -> usize {
        if s == 0 { INIT_ST_OFF } else { STEP_OFF + (s - 1) * STEP_STRIDE + 40 }
    };

    for s in 0..8 {
        let base = STEP_OFF + s * STEP_STRIDE;
        let st = st_off(s);
        let out_b = w[SORTED_OFF + 3 * s + 2];
        let out_hi = out_b << 63;
        let in_b = out_b ^ 1;
        let in_hi = in_b << 63;
        let amt = w[SORTED_OFF + 3 * s + 1];
        let add_cred = if in_b == 1 { amt } else { 0 };
        let add_deb = if out_b == 1 { amt } else { 0 };
        let (c_lo, c_hi, d_lo, d_hi, seen) = (w[st], w[st + 1], w[st + 2], w[st + 3], w[st + 4]);
        let (c1_lo, c1_ov) = c_lo.overflowing_add(add_cred);
        let c1_car = u64::from(c1_ov);
        let c1_hi = c_hi.wrapping_add(c1_car);
        let (d1_lo, d1_ov) = d_lo.overflowing_add(add_deb);
        let d1_car = u64::from(d1_ov);
        let d1_hi = d_hi.wrapping_add(d1_car);

        let a_cur = w[SORTED_OFF + 3 * s];
        let a_nxt = if s < 7 { w[SORTED_OFF + 3 * (s + 1)] } else { 0 };
        let sm = if s < 7 && a_cur == a_nxt { 1u64 } else { 0u64 };
        let sm_hi = sm << 63;
        let is_cl = if s < 7 { sm ^ 1 } else { 1 };
        let cl_hi = is_cl << 63;
        let bnd_lo = if sm == 1 { 0 } else { a_cur };
        let bnd_hi = if sm == 1 { 1 } else { a_nxt };
        let bnd_a1 = bnd_lo.wrapping_add(1);
        let bnd_diff = bnd_hi.wrapping_sub(bnd_a1);

        let sp = w[0];
        let is_tgt = u64::from(a_cur == sp);
        let is_tgt_hi = is_tgt << 63;
        let lt_dir = u64::from(a_cur < sp);
        let lt_dir_hi = lt_dir << 63;
        let mx_lo = if lt_dir == 1 { a_cur } else { sp };
        let mx_hi = if lt_dir == 1 { sp } else { a_cur };
        let eq_lo = if is_tgt == 1 { 0 } else { mx_lo };
        let eq_hi = if is_tgt == 1 { 1 } else { mx_hi };
        let eq_a1 = eq_lo.wrapping_add(1);
        let eq_diff = eq_hi.wrapping_sub(eq_a1);

        let add_mint = if is_tgt == 1 { w[1] } else { 0 };
        let add_burn = if is_tgt == 1 { w[2] } else { 0 };
        let (cf_lo, cf_ov) = c1_lo.overflowing_add(add_mint);
        let cf_car = u64::from(cf_ov);
        let cf_hi = c1_hi.wrapping_add(cf_car);
        let (df_lo, df_ov) = d1_lo.overflowing_add(add_burn);
        let df_car = u64::from(df_ov);
        let df_hi = d1_hi.wrapping_add(df_car);

        let close_tgt = is_cl & is_tgt;
        let next_seen = seen | close_tgt;
        let nx_c_lo = if is_cl == 1 { 0 } else { c1_lo };
        let nx_c_hi = if is_cl == 1 { 0 } else { c1_hi };
        let nx_d_lo = if is_cl == 1 { 0 } else { d1_lo };
        let nx_d_hi = if is_cl == 1 { 0 } else { d1_hi };

        let locals = [
            out_hi, in_b, in_hi, add_cred, add_deb, c1_lo, c1_car, c1_hi, d1_lo, d1_car, d1_hi,
            sm, sm_hi, is_cl, cl_hi, bnd_lo, bnd_hi, bnd_a1, bnd_diff, is_tgt, is_tgt_hi, lt_dir,
            lt_dir_hi, mx_lo, mx_hi, eq_lo, eq_hi, eq_a1, eq_diff, add_mint, add_burn, cf_lo,
            cf_car, cf_hi, df_lo, df_car, df_hi, close_tgt, 0, 0, nx_c_lo, nx_c_hi, nx_d_lo,
            nx_d_hi, next_seen,
        ];
        w[base..base + STEP_STRIDE].copy_from_slice(&locals);
    }

    let seen8 = w[st_off(8) + 4];
    w[FINAL_OFF] = seen8 ^ 1;
    w[FINAL_OFF + 1] = w[FINAL_OFF] << 63;

    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let pub_io = PermutedConservationK4Proof::pub_io(target, unsorted);
    circuit.check_witness(&pub_io, &w)?;
    Ok(w)
}

fn permuted_conservation_context(
    anchor_tct_root: &Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
) -> Vec<u8> {
    let bind = envelope_binding_bytes(anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    let mut ctx = Vec::with_capacity(CONTEXT_PERMUTED_CONSERVATION.len() + bind.len());
    ctx.extend_from_slice(CONTEXT_PERMUTED_CONSERVATION);
    ctx.extend_from_slice(&bind);
    ctx
}

/// Prove an unsorted 8-leg conservation turn directly on Lean's pinned `permuted_conservation_k4.slbc`.
#[allow(clippy::too_many_arguments)]
pub fn prove_permuted_conservation_k4_proof(
    anchor_tct_root: Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    target: [u64; 3],
    unsorted_legs: [PermutedRawLeg; 8],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<PermutedConservationK4Proof, SpineError> {
    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let pub_io = PermutedConservationK4Proof::pub_io(target, &unsorted_legs);
    let witness = build_permuted_conservation_witness(target, &unsorted_legs)?;
    let ctx = permuted_conservation_context(&anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/layerless/permuted_k4/fresh-seed/v1", seed)
        .map_err(|e| SpineError::Circuit(format!("operating-system entropy unavailable: {e}")))?;
    let mut rng = XofRng::from_seed(fresh);
    let slab_proof = prove_slab_circuit(circuit, &pub_io, &witness, &ctx, profile, dsig_binfield::Destination::Offchain, &mut rng)?;
    Ok(PermutedConservationK4Proof { anchor_tct_root, target, unsorted_legs, slab_proof })
}

/// Verify a [`PermutedConservationK4Proof`] against Lean's pinned `permuted_conservation_k4.slbc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_permuted_conservation_k4_proof(
    proof: &PermutedConservationK4Proof,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    profile: BinZkProfile,
) -> Result<(), SpineError> {
    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let pub_io = PermutedConservationK4Proof::pub_io(proof.target, &proof.unsorted_legs);
    let ctx = permuted_conservation_context(&proof.anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    verify_slab_circuit(circuit, &pub_io, &ctx, profile, dsig_binfield::Destination::Offchain, &proof.slab_proof)?;
    Ok(())
}

/// Unsorted 8-leg conservation proof compressed under `SLBZ` v2 (`Ring243` + `Ring71` `LNP-Lite` + `OuterLab`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermutedConservationK4SlbzProof {
    pub anchor_tct_root: Digest50,
    pub target: [u64; 3],
    pub unsorted_legs: [PermutedRawLeg; 8],
    pub slab_proof: SlabCircuitSlbzProof,
}

impl PermutedConservationK4SlbzProof {
    fn digest(&self) -> Digest50 {
        permuted_statement_digest(
            b"layerless.proof.permuted_conservation_k4.slbz",
            &self.anchor_tct_root,
            self.target,
            &self.unsorted_legs,
        )
    }
}

/// One turn of a block's shared hash-based proof, as its prover holds it: the envelope fields
/// the statement binds, and the legs.
#[derive(Clone, Copy, Debug)]
pub struct PermutedBatchMember<'a> {
    pub anchor_tct_root: Digest50,
    pub era_idx: u8,
    pub bucket: EnvelopeBucket,
    pub nfs: &'a [Digest50],
    pub cms: &'a [Digest50],
    pub expiry_era: Option<u64>,
    pub target: [u64; 3],
    pub unsorted_legs: [PermutedRawLeg; 8],
}

impl PermutedBatchMember<'_> {
    /// The statement the turn's envelope carries.
    pub fn claim(&self) -> PermutedConservationK4Claim {
        PermutedConservationK4Claim {
            anchor_tct_root: self.anchor_tct_root,
            target: self.target,
            unsorted_legs: self.unsorted_legs,
        }
    }
}

/// Prove the unsorted 8-leg conservation turns `members`, in block order, under one hash-based
/// commitment and one opening on Lean's pinned `permuted_conservation_k4.slbc`. Each instance
/// binds its own envelope exactly as a turn proved alone does.
pub fn prove_permuted_conservation_k4_batch(
    members: &[PermutedBatchMember<'_>],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<SlabBatchProof, SpineError> {
    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let mut pub_ios = Vec::with_capacity(members.len());
    let mut witnesses = Vec::with_capacity(members.len());
    let mut contexts = Vec::with_capacity(members.len());
    for m in members {
        pub_ios.push(PermutedConservationK4Proof::pub_io(m.target, &m.unsorted_legs));
        witnesses.push(build_permuted_conservation_witness(m.target, &m.unsorted_legs)?);
        contexts.push(permuted_conservation_context(
            &m.anchor_tct_root,
            m.era_idx,
            m.bucket,
            m.nfs,
            m.cms,
            m.expiry_era,
        ));
    }
    let items: Vec<SlabBatchItem<'_>> = pub_ios
        .iter()
        .zip(&contexts)
        .map(|(pub_io, context)| SlabBatchItem { circuit, pub_io, context })
        .collect();
    let witness_refs: Vec<&[u64]> = witnesses.iter().map(Vec::as_slice).collect();
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/layerless/permuted_k4_batch/fresh-seed/v1", seed)
        .map_err(|e| SpineError::Circuit(format!("operating-system entropy unavailable: {e}")))?;
    let mut rng = XofRng::from_seed(fresh);
    Ok(prove_slab_circuit_batch(&items, &witness_refs, profile, dsig_binfield::Destination::Offchain, &mut rng)?)
}

/// Prove an unsorted 8-leg conservation turn directly on Lean's pinned `permuted_conservation_k4.slbc`
/// under end-to-end zero-knowledge `SLBZ` v2.
#[allow(clippy::too_many_arguments)]
pub fn prove_permuted_conservation_k4_slbz_v2(
    anchor_tct_root: Digest50,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    target: [u64; 3],
    unsorted_legs: [PermutedRawLeg; 8],
    tier: SecurityTier,
    seed: [u8; 32],
) -> Result<PermutedConservationK4SlbzProof, SpineError> {
    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let pub_io = PermutedConservationK4Proof::pub_io(target, &unsorted_legs);
    let witness = build_permuted_conservation_witness(target, &unsorted_legs)?;
    let ctx = permuted_conservation_context(&anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/layerless/permuted_k4_slbz/fresh-seed/v1", seed)
        .map_err(|e| SpineError::Circuit(format!("operating-system entropy unavailable: {e}")))?;
    let mut rng = XofRng::from_seed(fresh);
    let slab_proof = prove_slab_circuit_slbz_v2(circuit, &pub_io, &witness, &ctx, tier, &mut rng)?;
    Ok(PermutedConservationK4SlbzProof { anchor_tct_root, target, unsorted_legs, slab_proof })
}

/// Verify a [`PermutedConservationK4SlbzProof`] against Lean's pinned `permuted_conservation_k4.slbc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_permuted_conservation_k4_slbz_v2(
    proof: &PermutedConservationK4SlbzProof,
    era_idx: u8,
    bucket: EnvelopeBucket,
    nfs: &[Digest50],
    cms: &[Digest50],
    expiry_era: Option<u64>,
    tier: SecurityTier,
) -> Result<(), SpineError> {
    let circuit = pinned_permuted_conservation_k4_circuit()?;
    let pub_io = PermutedConservationK4Proof::pub_io(proof.target, &proof.unsorted_legs);
    let ctx = permuted_conservation_context(&proof.anchor_tct_root, era_idx, bucket, nfs, cms, expiry_era);
    verify_slab_circuit_slbz_v2(circuit, &pub_io, &ctx, tier, &proof.slab_proof)?;
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// 6. Run-Grouped `SortedGapNft` Stateless Merkle & Slab Verification
// ---------------------------------------------------------------------------------------------

/// Nullifier batch proof attached to a [`CheckpointBlock`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NftBatchProof {
    /// Valid iff the block contains zero nullifiers (`post_nft_root == pre_nft_root`).
    Empty,
    /// Stateless run-grouped Merkle batch proof mirroring `PanZk.Zkvm.SortedGapNft.verifyBatchInsert`.
    MerkleWitness(BatchInsertWitness),
    /// Full `dsig-slab` proof verified via `sorted_gap_nft::verify_batch_nullifier_insert`.
    SlabProof {
        post_nft_root: Digest50,
        proof: Box<BatchInsertProof>,
        target: BinTarget,
    },
}

/// Stateless verification of a run-grouped [`BatchInsertWitness`] delegating directly to the
/// single shared verifier [`verify_batch_witness_stateless`] (`dsig-sheetpan::stateless_gap`)
/// plus the host-specific `sorted_nfs` statement equality check (zero duplicated verifier logic!).
pub fn verify_sorted_gap_witness(
    depth: usize,
    pre_root: &Digest50,
    pre_next_free: u64,
    sorted_nfs: &[Digest50],
    wit: &BatchInsertWitness,
) -> Result<(Digest50, u64), SpineError> {
    if sorted_nfs.is_empty() {
        return Err(SpineError::NftBatchRejected("non-empty witness supplied for empty batch".into()));
    }
    if wit.statement.nullifiers != sorted_nfs {
        return Err(SpineError::NftBatchRejected("batch statement nullifiers mismatch".into()));
    }
    verify_batch_witness_stateless(depth, pre_root, pre_next_free, wit)
        .map_err(|e| SpineError::NftBatchRejected(format!("{e:?}")))?;
    Ok((wit.post_root, wit.post_next_free_idx))
}

// ---------------------------------------------------------------------------------------------
// 7. Checkpoint Block, Fork Choice (`prefers_fork`), and Runnable `LayerlessSpineHost`
// ---------------------------------------------------------------------------------------------

/// Per-bucket `SortedGapNft` nullifier batch proof for one mortal `expiry_era` bucket in a block
/// (`PanZk.Layerless.Spine.MortalBucketBatch`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MortalBucketBatchProof {
    pub expiry_era: u64,
    pub nft_proof: NftBatchProof,
}

/// A full spine checkpoint block combining shielded/bushel/co-receipt turns, eternal & mortal
/// sorted-gap NFT batch proofs, authenticated intra-batch ephemeral cut-elimination links, and a
/// public committee-free `DPWT` useful-inference checkpoint.
#[derive(Clone, Debug)]
pub struct CheckpointBlock<P = core::convert::Infallible> {
    pub turns: Vec<TurnEnvelope<P>>,
    pub nft_proof: NftBatchProof,
    pub mortal_proofs: Vec<MortalBucketBatchProof>,
    pub ephemeral_links: Vec<EphemeralLink>,
    pub dpwt: DpwtCheckpointBlock,
    pub now_ms: u64,
}

fn push_u64canon(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Canonical content root of the ordered turn list and its intra-batch ephemeral links.
///
/// This is the `turns_root` half of the DPWT content commitment: it covers every nullifier,
/// commitment, era/bucket/expiry silhouette, proof digest, and every authenticated ephemeral
/// cut-elimination edge in block order. It intentionally commits to the opaque ledger content
/// itself, not only to the count of turns.
pub fn canonical_spine_turns_root<P>(turns: &[TurnEnvelope<P>], links: &[EphemeralLink]) -> Digest50 {
    spine_turns_root_with_digests(turns, links, |_| {})
}

fn spine_turns_root_with_digests<P>(
    turns: &[TurnEnvelope<P>],
    links: &[EphemeralLink],
    mut on_digest: impl FnMut(Digest50),
) -> Digest50 {
    let mut out = Vec::new();
    out.extend_from_slice(b"panzk/layerless/turns-root/v1");
    push_u64canon(&mut out, turns.len() as u64);
    for turn in turns {
        out.push(turn.era_idx);
        out.push(turn.bucket.tag());
        match turn.expiry_era {
            None => out.push(0),
            Some(exp) => {
                out.push(1);
                push_u64canon(&mut out, exp);
            }
        }
        push_u64canon(&mut out, turn.nfs.len() as u64);
        for nf in &turn.nfs { out.extend_from_slice(nf); }
        push_u64canon(&mut out, turn.cms.len() as u64);
        for cm in &turn.cms { out.extend_from_slice(cm); }
        let proof_digest = turn.proof_digest();
        out.extend_from_slice(&proof_digest);
        on_digest(proof_digest);
    }
    push_u64canon(&mut out, links.len() as u64);
    for link in links {
        push_u64canon(&mut out, link.producer_turn as u64);
        push_u64canon(&mut out, link.producer_out_slot as u64);
        push_u64canon(&mut out, link.consumer_turn as u64);
        push_u64canon(&mut out, link.consumer_in_slot as u64);
        out.extend_from_slice(&link.cm);
        out.extend_from_slice(&link.nf);
        push_u64canon(&mut out, link.asset);
        push_u64canon(&mut out, link.amount);
        out.extend_from_slice(&link.salt);
    }
    let mut root = [0u8; 50];
    turboshake256(&out, DOMAIN_SPINE_HASH, &mut root);
    root
}

/// Which proof systems the host takes a turn's proof in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SpineProofPolicy {
    /// Hash-based `ZkSlab` proofs only: no accepted turn rests on a lattice assumption.
    #[default]
    PureHashOnly,
    /// Also `SLBZ` v2 turns at `tier`. Each one accepted is recorded as lattice-anchored until
    /// a hash-based proof of the same statement replaces it.
    AllowLatticeTransport { tier: SecurityTier },
}

const PROOF_SYSTEM_HASH: u8 = 0;
const PROOF_SYSTEM_HASH_BATCH: u8 = 1;
const PROOF_SYSTEM_LATTICE: u8 = 2;

/// What the turn proofs of an accepted block rest on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockProofCertificate {
    pub height: u64,
    /// The hash-based profile and backend every hash-based proof of the block was checked at.
    pub profile: BinZkProfile,
    /// The fold of `(turn index, proof system, proof digest)` over the block's turns in order,
    /// closed with the commitment root of the shared proof when the block has batched turns.
    pub transcript: Digest50,
    pub turns: usize,
    /// The turns verified as instances of the block's one shared hash-based proof.
    pub batched_turns: usize,
    /// The turns accepted in `SLBZ` v2 form. Empty under [`SpineProofPolicy::PureHashOnly`].
    pub lattice_turns: Vec<usize>,
}

impl BlockProofCertificate {
    /// Whether no turn proof of the block rests on a lattice assumption.
    pub fn is_pure_hash(&self) -> bool {
        self.lattice_turns.is_empty()
    }
}

/// A turn the host accepted in `SLBZ` v2 form: the statement a hash-based proof must prove to
/// replace it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeAnchoredTurn {
    pub pub_io: [u64; 27],
    pub context: Vec<u8>,
    pub proof_digest: Digest50,
}

/// What the chain cell accepted of a block's ticket: its hash, height and time, the miner, the
/// governed work the block added and the cumulative work after it, its kind, and the fee its
/// turns burned (`0` for an idle ticket, whose work no fee raises).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedDpwtCheckpoint {
    pub block_hash: Digest32,
    pub height: u64,
    pub timestamp_ms: u64,
    pub miner_id: Digest32,
    pub work_delta: u128,
    pub next_cum_work: u128,
    pub is_idle: bool,
    pub fee_burned: u64,
}

/// Summary returned by [`LayerlessSpineHost::apply_checkpoint_block`] upon atomic acceptance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppliedCheckpoint {
    pub tip_hash: Digest50,
    pub height: u64,
    pub era: u64,
    pub fee_excess: i64,
    pub cum_work: u128,
    pub work_delta: u128,
    pub is_idle: bool,
    pub turns_verified: usize,
    pub nullifiers_inserted: usize,
    pub mortal_nullifiers_inserted: usize,
    pub ephemeral_cuts_eliminated: usize,
    pub evicted_mortal_buckets: usize,
    pub commitments_appended: usize,
    pub dpwt: VerifiedDpwtCheckpoint,
    pub proofs: BlockProofCertificate,
    /// The chain cell's block call (operands, as `crate::cell::Cell::turn` takes them): a
    /// receipt of the chain proves this block by one turn on these words.
    pub chain_operands: Vec<u64>,
}

/// Difficulty-weighted `DPWT` fork-choice rule matching `PanZk.Layerless.ChainBlock.prefers`
/// (the spine tip is the chain cell's): strictly prefers higher ASERT `cum_work` (NEVER block
/// height / sub-block count), breaking exact ties by the smaller tip digest read as an unsigned
/// little-endian integer (`tipHash.toNat`, [`cmp_digest50`]). Comparing the byte arrays would
/// read the digest big-endian and split from any implementation of the Lean rule
/// (`panzk/docs/DRIFT_LEDGER.md`, S-1; vector `prefersChain_tie_is_little_endian`).
pub fn prefers_fork(
    candidate: &NecessityState,
    candidate_tip: &Digest50,
    current: &NecessityState,
    current_tip: &Digest50,
) -> bool {
    candidate.cum_work > current.cum_work
        || (candidate.cum_work == current.cum_work && cmp_digest50(candidate_tip, current_tip) == Ordering::Less)
}

fn chain_cell_error(e: crate::chain_cell::ChainCellError) -> SpineError {
    SpineError::ChainCell(format!("{e:?}"))
}

/// Runnable end-to-end host for `PanZk.Layerless.SpineTransition`.
///
/// Uses [`StatelessSpineNullifierValidator`] (`StatelessGapAccumulator` + `MortalClockWheel`) as
/// its live authoritative validator backend for eternal and mortal nullifiers. Full/prover hosts
/// created via [`Self::new`] additionally keep an optional prover-side `SortedGapTree` mirror for
/// local witness preparation; pure constant-RAM stateless validators created via
/// [`Self::new_stateless`] keep **zero** eternal `SortedGapTree` leaves in RAM forever.
#[derive(Clone)]
pub struct LayerlessSpineHost<A: CallAuthenticator + Clone, F: FloorChecker + Clone> {
    chain_id: Digest32,
    params: SpineParams,
    state: NecessityState,
    tct: MmrPeaks,
    /// Live authoritative stateless eternal accumulator (`48 B` root + `4,096`-delta-ring) +
    /// 4×64 [`MortalClockWheel`] with `0`-byte whole-bucket era eviction.
    nullifier_validator: StatelessSpineNullifierValidator,
    /// Optional prover-side eternal [`SortedGapTree`] mirror (`Some` on full/prover hosts,
    /// `None` on constant-RAM stateless validators).
    prover_nft_mirror: Option<SortedGapTree>,
    /// The chain cell's state words (`crate::chain_cell`): difficulty, time, parent, work and
    /// the spine tip, decided by the class Lean emitted.
    chain: ChainWords,
    workers: BondedWorkerSet,
    /// This validator's own clock. The producer-controlled `CheckpointBlock::now_ms` is never
    /// consulted for timestamp validity (`F11-POW-F3`).
    validator_now_ms: u64,
    bushel_host: BushelHost<A, F>,
    tip_hash: Digest50,
    proof_policy: SpineProofPolicy,
    /// The accepted turns whose proof is lattice-based, by `(block height, turn index)`.
    lattice_exposure: BTreeMap<(u64, usize), LatticeAnchoredTurn>,
    /// The spine's sheetpan chain after the last accepted block, and before it.
    sheetpan: SheetpanCursor,
    sheetpan_prev: SheetpanCursor,
    /// Era-pinned spine fees burned by every accepted block since genesis.
    total_burned_spine_fees: u128,
    /// The part of [`Self::total_burned_spine_fees`] burned by `BatchCoReceipt` turns, on top of
    /// their edges' balanced deltas in the shared conservation legs: value that leaves the
    /// bushels' books and is in no edge's receipt.
    batch_co_receipt_burned_fees: u128,
}

impl<A: CallAuthenticator + Clone, F: FloorChecker + Clone> LayerlessSpineHost<A, F> {
    /// Construct a genesis [`LayerlessSpineHost`] initialized at `height = 0`, `era = 1`,
    /// `cum_work = 0`, wired to [`StatelessSpineNullifierValidator`] (`StatelessGapAccumulator` +
    /// `MortalClockWheel`) with a prover-side eternal `SortedGapTree` mirror enabled.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        chain_id: Digest32,
        params: SpineParams,
        weight_registry_root_32: Digest32,
        initial_target: u64,
        genesis_time_ms: u64,
        rules: ChainRules,
        workers: BondedWorkerSet,
        bushel_host: BushelHost<A, F>,
    ) -> Result<Self, SpineError> {
        Self::new_with_mode(
            chain_id,
            params,
            weight_registry_root_32,
            initial_target,
            genesis_time_ms,
            rules,
            workers,
            bushel_host,
            true,
        )
    }

    /// Construct a constant-RAM **stateless** [`LayerlessSpineHost`] holding ONLY
    /// [`StatelessSpineNullifierValidator`] (`StatelessGapAccumulator` + `MortalClockWheel`) and
    /// **zero** eternal `SortedGapTree` leaves in RAM forever.
    /// Mortal insertions require full eternal history. After the delta ring
    /// wraps, use a mirror-backed validator for blocks with mortal spends.
    #[allow(clippy::too_many_arguments)]
    pub fn new_stateless(
        chain_id: Digest32,
        params: SpineParams,
        weight_registry_root_32: Digest32,
        initial_target: u64,
        genesis_time_ms: u64,
        rules: ChainRules,
        workers: BondedWorkerSet,
        bushel_host: BushelHost<A, F>,
    ) -> Result<Self, SpineError> {
        Self::new_with_mode(
            chain_id,
            params,
            weight_registry_root_32,
            initial_target,
            genesis_time_ms,
            rules,
            workers,
            bushel_host,
            false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn new_with_mode(
        chain_id: Digest32,
        params: SpineParams,
        weight_registry_root_32: Digest32,
        initial_target: u64,
        genesis_time_ms: u64,
        rules: ChainRules,
        workers: BondedWorkerSet,
        mut bushel_host: BushelHost<A, F>,
        keep_prover_mirror: bool,
    ) -> Result<Self, SpineError> {
        params.validate()?;
        if workers.era_length_blocks != params.era_len || workers.genesis_era != 1 {
            return Err(SpineError::InvalidParams(
                "BondedWorkerSet era_length_blocks must equal SpineParams.era_len and genesis_era == 1",
            ));
        }
        // Ensure the embedded BushelHost executes Lean's pinned `tab_escrow.wprog` on every step.
        if bushel_host.tab_circuit().is_none() {
            bushel_host.set_tab_circuit(TabCircuit::default_pinned()?);
        }
        bushel_host.set_anchor(AnchorView { root_era: 1, now_era: 1 });
        // The object host answers for this spine: its tags are made for `chain_id`, and its own
        // entry points verify at the profile the spine's turn arms verify at.
        bushel_host.adopt_spine_domain(chain_id, params.zk_profile);

        let tct = MmrPeaks::new();
        let nullifier_validator = StatelessSpineNullifierValidator::new(
            1,
            params.mortal_window_eras,
            params.mortal_bucket_stride,
            params.nft_depth,
        )?;
        let prover_nft_mirror = if keep_prover_mirror {
            Some(SortedGapTree::new(params.nft_depth)?)
        } else {
            None
        };
        let tct_root = tct.root();
        let nft_root = nullifier_validator.eternal_gap().committed_merkle_root();
        let nft_next_free = nullifier_validator.eternal_gap().next_free_idx();
        let weight_registry_root = encode_weight_registry_root(&weight_registry_root_32);
        let state = NecessityState {
            tct_root,
            nft_root,
            nft_next_free,
            era_ring: EraRing { era: 1, anchors: vec![(tct_root, 0)] },
            fee_excess: 0,
            height: 0,
            cum_work: 0,
            weight_registry_root,
            mortal_ring: nullifier_validator.mortal_ring_commit(),
        };
        let genesis = ChainGenesis {
            chain_id,
            rules,
            genesis_era: workers.genesis_era,
            era_length: workers.era_length_blocks,
            ledger: state.digest(),
            cum_work: 0,
            tip: GENESIS_PARENT,
            time_ms: genesis_time_ms,
            initial_target,
        };
        let class = ChainClass::pinned().map_err(chain_cell_error)?;
        let (opened, chain) = class.open(&genesis).map_err(chain_cell_error)?;
        if opened.why != 0 {
            return Err(SpineError::ChainRefused { why: opened.why, reason: class.why_name(opened.why).into() });
        }
        let validator_now_ms = genesis_time_ms;
        let tip_hash = class.spine_tip_of(&chain).map_err(chain_cell_error)?;
        let sheetpan = SheetpanCursor::genesis(&nft_root, nft_next_free);
        Ok(Self {
            chain_id,
            params,
            state,
            tct,
            nullifier_validator,
            prover_nft_mirror,
            chain,
            workers,
            validator_now_ms,
            bushel_host,
            tip_hash,
            proof_policy: SpineProofPolicy::PureHashOnly,
            lattice_exposure: BTreeMap::new(),
            sheetpan,
            sheetpan_prev: sheetpan,
            total_burned_spine_fees: 0,
            batch_co_receipt_burned_fees: 0,
        })
    }

    /// Era-pinned spine fees burned by every accepted block since genesis.
    pub fn total_burned_spine_fees(&self) -> u128 {
        self.total_burned_spine_fees
    }

    /// The spine fees burned by accepted `BatchCoReceipt` turns: with each batch's balanced edge
    /// deltas, these account for every native-asset unit its conservation legs consume.
    pub fn batch_co_receipt_burned_fees(&self) -> u128 {
        self.batch_co_receipt_burned_fees
    }

    /// Say which proof systems the host takes turn proofs in. A host is built taking hash-based
    /// proofs only.
    pub fn with_proof_policy(mut self, policy: SpineProofPolicy) -> Self {
        self.proof_policy = policy;
        self
    }

    pub fn proof_policy(&self) -> SpineProofPolicy {
        self.proof_policy
    }

    /// The accepted turns whose soundness still rests on a lattice assumption, by
    /// `(block height, turn index)`.
    pub fn lattice_exposure(&self) -> &BTreeMap<(u64, usize), LatticeAnchoredTurn> {
        &self.lattice_exposure
    }

    /// Replace the lattice-based proofs of accepted turns by one hash-based proof of the same
    /// statements, in the order `turns` names them
    /// ([`prove_permuted_conservation_k4_batch`] over the turns' own envelopes). Accepted
    /// turns leave [`Self::lattice_exposure`]; on an error none does.
    pub fn reanchor_pure_hash(&mut self, turns: &[(u64, usize)], proof: &SlabBatchProof) -> Result<(), SpineError> {
        let circuit = pinned_permuted_conservation_k4_circuit()?;
        {
            let mut items = Vec::with_capacity(turns.len());
            for (i, key) in turns.iter().enumerate() {
                let anchored = self.lattice_exposure.get(key).filter(|_| !turns[..i].contains(key));
                let Some(anchored) = anchored else {
                    return Err(SpineError::NotLatticeAnchored { height: key.0, turn_idx: key.1 });
                };
                items.push(SlabBatchItem { circuit, pub_io: &anchored.pub_io, context: &anchored.context });
            }
            verify_slab_circuit_batch(&items, self.params.zk_profile, dsig_binfield::Destination::Offchain, proof)
                .map_err(|e| SpineError::PureHashBatchRejected(format!("{e:?}")))?;
        }
        for key in turns {
            self.lattice_exposure.remove(key);
        }
        Ok(())
    }

    /// A turn whose proof names its own hash-based profile is verified only when it is the host's.
    fn check_carried_profile(&self, turn_idx: usize, profile: BinZkProfile) -> Result<(), SpineError> {
        let expected = self.params.zk_profile;
        if profile != expected {
            return Err(SpineError::ProofProfileMismatch { turn_idx, expected, got: profile });
        }
        Ok(())
    }

    /// The public checks of an unsorted 8-leg conservation statement: it is anchored at the
    /// era's pinned root, its special asset is the native one, it mints nothing and it burns the
    /// era-pinned fee.
    fn check_permuted_statement(
        &self,
        turn_idx: usize,
        anchor_tct_root: &Digest50,
        target: &[u64; 3],
        pinned_tct_root: &Digest50,
        expected_fee: u64,
    ) -> Result<(), SpineError> {
        if anchor_tct_root != pinned_tct_root {
            return Err(SpineError::AnchorMismatch { turn_idx });
        }
        if target[0] != self.params.native_asset {
            return Err(SpineError::NativeAssetMismatch {
                turn_idx,
                expected: self.params.native_asset,
                got: target[0],
            });
        }
        if target[1] != 0 {
            return Err(SpineError::UnauthorizedMint { turn_idx });
        }
        if target[2] != expected_fee {
            return Err(SpineError::FeeMismatch { turn_idx, expected: expected_fee, got: target[2] });
        }
        Ok(())
    }

    pub fn chain_id(&self) -> &Digest32 {
        &self.chain_id
    }

    pub fn params(&self) -> &SpineParams {
        &self.params
    }

    pub fn state(&self) -> &NecessityState {
        &self.state
    }

    pub fn tip_hash(&self) -> Digest50 {
        self.tip_hash
    }

    pub fn tct(&self) -> &MmrPeaks {
        &self.tct
    }

    /// `true` when this host runs in pure constant-RAM stateless mode (zero eternal `SortedGapTree`
    /// leaves retained in RAM).
    pub fn is_stateless(&self) -> bool {
        self.prover_nft_mirror.is_none()
    }

    /// Live authoritative [`StatelessSpineNullifierValidator`] (`StatelessGapAccumulator` +
    /// `MortalClockWheel`).
    pub fn nullifier_validator(&self) -> &StatelessSpineNullifierValidator {
        &self.nullifier_validator
    }

    /// Compact `48 B` [`ClockWheelCommit`] authenticating the live mortal clock wheel.
    pub fn mortal_wheel_commit(&self) -> ClockWheelCommit {
        self.nullifier_validator.mortal_wheel_commit()
    }

    /// Compact `48 B` `StatelessGapAccumulator` root commitment for eternal nullifiers.
    pub fn eternal_gap_root(&self) -> dsig_binfield::BinDigest {
        self.nullifier_validator.eternal_gap_root()
    }

    /// Stateless eternal non-membership check supporting stale snapshots up to `4,096` deltas old.
    pub fn verify_eternal_non_membership(
        &self,
        nf: &Digest50,
        wit: &GapWitness,
    ) -> Result<VerifiedNonMembership, StatelessGapError> {
        self.nullifier_validator.verify_eternal_non_membership(nf, wit)
    }

    /// Optional prover-side eternal [`SortedGapTree`] mirror (`None` on stateless validators).
    pub fn prover_nft_tree(&self) -> Option<&SortedGapTree> {
        self.prover_nft_mirror.as_ref()
    }

    /// Prover-side eternal [`SortedGapTree`] mirror (panics if called on a `new_stateless` host;
    /// use [`Self::prover_nft_tree`] or [`Self::nullifier_validator`] for stateless hosts).
    pub fn nft_tree(&self) -> &SortedGapTree {
        self.prover_nft_mirror
            .as_ref()
            .expect("stateless LayerlessSpineHost retains zero eternal SortedGapTree leaves")
    }

    /// Live [`MortalClockWheel`] backing the host's mortal nullifier buckets (`0`-byte eviction).
    pub fn mortal_wheel(&self) -> &MortalClockWheel {
        self.nullifier_validator.mortal_wheel()
    }

    /// The chain cell's state words.
    pub fn chain(&self) -> &ChainWords {
        &self.chain
    }

    pub fn workers(&self) -> &BondedWorkerSet {
        &self.workers
    }

    pub fn workers_mut(&mut self) -> &mut BondedWorkerSet {
        &mut self.workers
    }

    pub fn bushel_host(&self) -> &BushelHost<A, F> {
        &self.bushel_host
    }

    pub fn bushel_host_mut(&mut self) -> &mut BushelHost<A, F> {
        &mut self.bushel_host
    }

    /// Current era-pinned burned fee for `bucket` (`SpineTransition.envelopeFee`).
    pub fn current_fee(&self, bucket: EnvelopeBucket) -> u64 {
        envelope_fee(&self.params, &self.state, bucket)
    }

    /// What a block of `turns` and `links` on this host commits its ticket to: its turns root,
    /// the nullifier root after its eternal nullifiers and the fee its turns burn (the inputs of
    /// the chain cell's content port). Needs the prover-side nullifier tree when the block
    /// inserts eternal nullifiers.
    pub fn block_content(
        &self,
        turns: &[TurnEnvelope<A::Folded>],
        links: &[EphemeralLink],
    ) -> Result<(Digest50, Digest50, u64), SpineError> {
        let fee_burned = turns
            .iter()
            .try_fold(0u64, |acc, turn| acc.checked_add(self.current_fee(turn.bucket)))
            .ok_or(SpineError::BurnedFeeOverflow)?;
        let mut nfs = cut_eliminate_batch(turns, links)?.eternal_nfs;
        nfs.sort_by(cmp_digest50);
        let post_nft_root = if nfs.is_empty() {
            self.state.nft_root
        } else {
            let tree = self.prover_nft_mirror.as_ref().ok_or(SpineError::NftBatchRejected(
                "a stateless host cannot preview an eternal nullifier insertion".into(),
            ))?;
            tree.clone().apply_batch(&nfs)?.post_root
        };
        Ok((canonical_spine_turns_root(turns, links), post_nft_root, fee_burned))
    }

    /// The template a ticket for a block of `turns` and `links` on this host must be mined at
    /// ([`ChainClass::template`]): the chain's tip, height and required target, `coinbase`, and
    /// the transaction root binding the block's content ([`Self::block_content`]), through the
    /// sigma of `job` for a useful ticket.
    pub fn template_for(
        &self,
        coinbase: &Digest32,
        job: Option<(u64, Digest32)>,
        turns: &[TurnEnvelope<A::Folded>],
        links: &[EphemeralLink],
    ) -> Result<BlockTemplate, SpineError> {
        let (turns_root, post_nft_root, fee_burned) = self.block_content(turns, links)?;
        let class = ChainClass::pinned().map_err(chain_cell_error)?;
        class
            .template(&self.chain, coinbase, job, &turns_root, &post_nft_root, fee_burned)
            .map_err(chain_cell_error)
    }

    /// Fork-choice comparison: returns `true` iff `candidate` beats `self` strictly by ASERT
    /// `cum_work` (breaking ties by smaller `tip_hash`). [`crate::spine_forks::ForkTracker`]
    /// applies it to every block it accepts.
    pub fn prefers_fork(&self, candidate: &Self) -> bool {
        prefers_fork(&candidate.state, &candidate.tip_hash, &self.state, &self.tip_hash)
    }

    /// The spine's sheetpan chain after the last accepted block
    /// ([`crate::spine_sheetpan`]).
    pub fn sheetpan_cursor(&self) -> &SheetpanCursor {
        &self.sheetpan
    }

    /// The sheetpan chain before the last accepted block: the cursor a proof of that block's
    /// [`SpineSheetpanCheckpoint`] starts from.
    pub fn sheetpan_prev_cursor(&self) -> &SheetpanCursor {
        &self.sheetpan_prev
    }

    /// Prove the sheetpan step `block` will take when applied next, against this host's state
    /// before it, without mutating the host. The proof's fee is the one the block's turns burn
    /// at the current era.
    pub fn prove_sheetpan_checkpoint(
        &self,
        block: &CheckpointBlock<A::Folded>,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<SpineSheetpanCheckpoint, SpineError> {
        let fee_burned = block
            .turns
            .iter()
            .try_fold(0u64, |acc, turn| acc.checked_add(self.current_fee(turn.bucket)))
            .ok_or(SpineError::BurnedFeeOverflow)?;
        let mut nfs = cut_eliminate_batch(&block.turns, &block.ephemeral_links)?.eternal_nfs;
        nfs.sort_by(cmp_digest50);
        let mut tree = self
            .prover_nft_mirror
            .clone()
            .ok_or_else(|| SpineError::NftBatchRejected("stateless host cannot prove sheetpan locally".into()))?;
        prove_spine_sheetpan_checkpoint(
            &self.sheetpan,
            &mut tree,
            &nfs,
            fee_burned,
            self.params.native_asset,
            self.state.era_ring.era,
            target,
            seed,
        )
        .map_err(|e| SpineError::NftBatchRejected(format!("sheetpan checkpoint: {e:?}")))
    }

    /// Prepare stateless eternal + per-expiry mortal [`BatchInsertWitness`] proofs after running
    /// intra-batch ephemeral cut-elimination without mutating the host's live trees, enforcing
    /// global cross-namespace uniqueness across eternal and all live mortal buckets.
    pub fn prepare_block_nullifier_proofs(
        &self,
        turns: &[TurnEnvelope<A::Folded>],
        ephemeral_links: &[EphemeralLink],
    ) -> Result<(NftBatchProof, Vec<MortalBucketBatchProof>), SpineError> {
        let cut = cut_eliminate_batch(turns, ephemeral_links)?;
        let eternal_proof = if cut.eternal_nfs.is_empty() {
            NftBatchProof::Empty
        } else {
            let mut nfs = cut.eternal_nfs;
            nfs.sort_by(cmp_digest50);
            for nf in &nfs {
                if self.nullifier_validator.contains_mortal_nullifier_any_live(nf) {
                    return Err(SpineError::NftError(GapNftError::AlreadySpent));
                }
            }
            let mut preview = self
                .prover_nft_mirror
                .clone()
                .ok_or_else(|| SpineError::NftBatchRejected("stateless host lacks prover SortedGapTree mirror".into()))?;
            let wit = preview.apply_batch(&nfs)?;
            NftBatchProof::MerkleWitness(wit)
        };
        let mut mortal_proofs = Vec::with_capacity(cut.mortal_nfs.len());
        let mut preview_validator = std::borrow::Cow::Borrowed(&self.nullifier_validator);
        for (exp, mut nfs) in cut.mortal_nfs {
            if nfs.is_empty() {
                continue;
            }
            nfs.sort_by(cmp_digest50);
            for nf in &nfs {
                if self.prover_nft_mirror.as_ref().is_some_and(|t| t.contains_nullifier(nf)) {
                    return Err(SpineError::NftError(GapNftError::AlreadySpent));
                }
            }
            let wit = preview_validator.to_mut().insert_mortal_checked(exp, &nfs, self.prover_nft_mirror.as_ref())?;
            mortal_proofs.push(MortalBucketBatchProof {
                expiry_era: exp,
                nft_proof: NftBatchProof::MerkleWitness(wit),
            });
        }
        Ok((eternal_proof, mortal_proofs))
    }

    /// Prepare a stateless [`BatchInsertWitness`] for eternal turn nullifiers without mutating the
    /// host's live [`SortedGapTree`].
    pub fn prepare_nft_witness(&self, turns: &[TurnEnvelope<A::Folded>]) -> Result<NftBatchProof, SpineError> {
        let mut nfs: Vec<Digest50> = turns
            .iter()
            .filter(|t| t.expiry_era.is_none())
            .flat_map(|t| t.nfs.iter().copied())
            .collect();
        if nfs.is_empty() {
            return Ok(NftBatchProof::Empty);
        }
        nfs.sort_by(cmp_digest50);
        let mut preview = self
            .prover_nft_mirror
            .clone()
            .ok_or_else(|| SpineError::NftBatchRejected("stateless host lacks prover SortedGapTree mirror".into()))?;
        let wit = preview.apply_batch(&nfs)?;
        Ok(NftBatchProof::MerkleWitness(wit))
    }

    /// Prepare a full `dsig-slab` [`NftBatchProof::SlabProof`] for eternal turn nullifiers without
    /// mutating the host's live [`SortedGapTree`].
    pub fn prepare_nft_slab_proof(
        &self,
        turns: &[TurnEnvelope<A::Folded>],
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<NftBatchProof, SpineError> {
        let mut nfs: Vec<Digest50> = turns
            .iter()
            .filter(|t| t.expiry_era.is_none())
            .flat_map(|t| t.nfs.iter().copied())
            .collect();
        if nfs.is_empty() {
            return Ok(NftBatchProof::Empty);
        }
        if !target.is_deployable() {
            return Err(SpineError::InvalidParams("comparison-only PCS parameters cannot be settled"));
        }
        nfs.sort_by(cmp_digest50);
        let mut preview = self
            .prover_nft_mirror
            .clone()
            .ok_or_else(|| SpineError::NftBatchRejected("stateless host lacks prover SortedGapTree mirror".into()))?;
        let wit = preview.apply_batch(&nfs)?;
        let proof = prove_batch_nullifier_insert(&wit, target, seed)?;
        Ok(NftBatchProof::SlabProof {
            post_nft_root: wit.post_root,
            proof: Box::new(proof),
            target,
        })
    }

    /// Atomically verify and apply a [`CheckpointBlock`] matching `PanZk.Layerless.Spine.spineStep`
    /// and `PanZk.Layerless.DpwtForkChoice.dpwtSpineStep` check-for-check.
    ///
    /// On ANY error (invalid DPWT checkpoint, ephemeral worker, bad conservation/tab ZkSlab proof,
    /// wrong era-pinned fee, duplicate/spent nullifier, or integer overflow), returns `Err` and
    /// leaves every field of `self` untouched.
    pub fn apply_checkpoint_block(
        &mut self,
        block: &CheckpointBlock<A::Folded>,
    ) -> Result<AppliedCheckpoint, SpineError> {
        let validator_now_ms = self.validator_now_ms;
        self.apply_block(block, None, validator_now_ms)
    }

    /// Explicit-clock form of [`Self::apply_checkpoint_block`]. Consensus callers pass their own
    /// validation time; the block producer's `now_ms` is never trusted (`F11-POW-F3`).
    pub fn apply_checkpoint_block_at(
        &mut self,
        block: &CheckpointBlock<A::Folded>,
        validator_now_ms: u64,
    ) -> Result<AppliedCheckpoint, SpineError> {
        self.apply_block(block, None, validator_now_ms)
    }

    /// Advance this validator's own clock used by the compatibility entry points.
    pub fn set_validator_clock(&mut self, validator_now_ms: u64) {
        self.validator_now_ms = validator_now_ms;
    }

    /// [`Self::apply_checkpoint_block`] for a block with [`TurnProof::PureHashSlabBatch`] turns:
    /// `batch` is the one hash-based proof of all of them, in block order. Every instance is
    /// checked against its own turn's envelope and public statement; the opening is checked
    /// once for the block.
    pub fn apply_checkpoint_block_batched(
        &mut self,
        block: &CheckpointBlock<A::Folded>,
        batch: &SlabBatchProof,
    ) -> Result<AppliedCheckpoint, SpineError> {
        let validator_now_ms = self.validator_now_ms;
        self.apply_block(block, Some(batch), validator_now_ms)
    }

    /// Explicit-clock form of [`Self::apply_checkpoint_block_batched`].
    pub fn apply_checkpoint_block_batched_at(
        &mut self,
        block: &CheckpointBlock<A::Folded>,
        batch: &SlabBatchProof,
        validator_now_ms: u64,
    ) -> Result<AppliedCheckpoint, SpineError> {
        self.apply_block(block, Some(batch), validator_now_ms)
    }

    // Bushel reconstructs its own slots and verifies both legs and conservation at
    // the supplied anchor. Check the two views agree before spending verification
    // work. The host's current era was set from this checkpoint before the loop.
    #[allow(clippy::too_many_arguments)]
    fn check_co_receipt_envelope(
        &self,
        host: &BushelHost<A, F>,
        turn_idx: usize,
        turn: &TurnEnvelope<A::Folded>,
        nfs: &[Digest50],
        cms: &[Digest50],
        tct_root: Digest50,
        expected_fee: u64,
    ) -> Result<(), SpineError> {
        if turn.nfs != nfs || turn.cms != cms {
            return Err(SpineError::TurnProofRejected {
                turn_idx,
                reason: "co-receipt slots disagree with envelope".into(),
            });
        }
        if !host.permits_co_receipt_anchor(CoReceiptAnchorPin {
            tct_root, era_idx: turn.era_idx, native_asset: self.params.native_asset, expected_fee,
        }) {
            return Err(SpineError::BushelRejected {
                turn_idx,
                reason: "co-receipt anchor disagrees with host".into(),
            });
        }
        Ok(())
    }

    fn apply_block(
        &mut self,
        block: &CheckpointBlock<A::Folded>,
        batch: Option<&SlabBatchProof>,
        validator_now_ms: u64,
    ) -> Result<AppliedCheckpoint, SpineError> {
        // 0. The registry root the ticket's weight is checked against.
        let weight_registry_root_32 = decode_weight_registry_root(&self.state.weight_registry_root)?;

        // 1. Compute the era-pinned fee mass and canonical turn-list root. The DPWT ticket is
        //    verified only after the post-nullifier root is known, because its `tx_root` must be
        //    bound to that exact ledger content (`F11-POW-F2`).
        let fee_burned = block
            .turns
            .iter()
            .try_fold(0u64, |acc, turn| acc.checked_add(self.current_fee(turn.bucket)))
            .ok_or(SpineError::BurnedFeeOverflow)?;
        // The root, proof fold and lattice anchor commit to the same proof
        // bytes. Hash those bytes once and retain just 50 bytes per turn.
        let mut proof_digests = Vec::with_capacity(block.turns.len());
        let turns_root = spine_turns_root_with_digests(&block.turns, &block.ephemeral_links, |digest| {
            proof_digests.push(digest);
        });
        let post_height = self.state.height.checked_add(1).ok_or(SpineError::HeightOverflow)?;

        // 2. Exact signed `fee_excess` telescoping bounds (`-2^63 <= newExcess < 2^63`).
        let mut block_gas: i128 = 0;
        for turn in &block.turns {
            block_gas += self.params.bucket_weight(turn.bucket) as i128;
        }
        let new_excess_i128 =
            (self.state.fee_excess as i128) + (block_gas - self.params.target_gas as i128);
        if new_excess_i128 < i64::MIN as i128 || new_excess_i128 > i64::MAX as i128 {
            return Err(SpineError::FeeExcessOverflow);
        }
        let post_fee_excess = new_excess_i128 as i64;

        // 3. Verify every turn envelope against era-pinned anchor, mortal window guard, fee,
        //    Lean ZkSlab circuits, and staged BushelHost (with Lean's pinned `tab_escrow.wprog`).
        let (pinned_tct_root, _) = pinned(&self.state);
        let expected_era_tag = era_tag(&self.state);
        let current_era = self.state.era_ring.era;
        // A conservation-only block never reads Bushel. Avoid copying the
        // entire receipt log, tabs and capability tables in that case.
        // All Bushel operations in a block share a single isolated snapshot.
        let mut staged_bushel = None;
        let stage_bushel = || {
            let mut host = self.bushel_host.clone();
            host.set_anchor(AnchorView { root_era: current_era, now_era: current_era });
            host
        };
        let mut staged_batch_burned = self.batch_co_receipt_burned_fees;
        let tab_circuit = TabCircuit::default_pinned()?;
        // The statements of the turns the shared hash-based proof covers, the turns taken in
        // lattice form, and the fold of every turn's proof digest.
        let mut batched: Vec<([u64; 27], Vec<u8>)> = Vec::new();
        let mut lattice: Vec<(usize, LatticeAnchoredTurn)> = Vec::new();
        let mut proof_fold = [0u8; DIGEST_BYTES];

        for (turn_idx, turn) in block.turns.iter().enumerate() {
            if !turn.well_shaped() {
                return Err(SpineError::BadEnvelopeShape { turn_idx });
            }
            let proof_system = match &turn.proof {
                TurnProof::PureHashSlabBatch(_) => PROOF_SYSTEM_HASH_BATCH,
                TurnProof::PermutedConservationK4Slbz(_) => PROOF_SYSTEM_LATTICE,
                _ => PROOF_SYSTEM_HASH,
            };
            let proof_digest = proof_digests[turn_idx];
            proof_fold = digest50_tagged(
                b"layerless.block.proof_fold.v1",
                &[&proof_fold, &(turn_idx as u64).to_le_bytes(), &[proof_system], &proof_digest],
            );
            if turn.era_idx != expected_era_tag {
                return Err(SpineError::EraMismatch {
                    turn_idx,
                    expected: expected_era_tag,
                    got: turn.era_idx,
                });
            }
            if let Some(exp) = turn.expiry_era {
                if !mortal_window_ok(
                    current_era,
                    self.params.mortal_window_eras,
                    self.params.mortal_bucket_stride,
                    Some(exp),
                ) {
                    return Err(SpineError::MortalWindowViolation {
                        turn_idx,
                        expiry_era: exp,
                        current_era,
                        max_window: self.params.mortal_window_eras,
                        bucket_stride: self.params.mortal_bucket_stride,
                    });
                }
            }
            let expected_fee = envelope_fee(&self.params, &self.state, turn.bucket);

            match &turn.proof {
                TurnProof::ConservationK4(p) => {
                    if p.anchor_tct_root != pinned_tct_root {
                        return Err(SpineError::AnchorMismatch { turn_idx });
                    }
                    if p.native_asset != self.params.native_asset {
                        return Err(SpineError::NativeAssetMismatch {
                            turn_idx,
                            expected: self.params.native_asset,
                            got: p.native_asset,
                        });
                    }
                    if p.fee != expected_fee {
                        return Err(SpineError::FeeMismatch {
                            turn_idx,
                            expected: expected_fee,
                            got: p.fee,
                        });
                    }
                    verify_conservation_k4_proof(
                        p,
                        turn.era_idx,
                        turn.bucket,
                        &turn.nfs,
                        &turn.cms,
                        turn.expiry_era,
                        self.params.zk_profile,
                    )
                    .map_err(|e| SpineError::TurnProofRejected {
                        turn_idx,
                        reason: format!("{e:?}"),
                    })?;
                }
                TurnProof::PureHashSlabBatch(c) => {
                    self.check_permuted_statement(turn_idx, &c.anchor_tct_root, &c.target, &pinned_tct_root, expected_fee)?;
                    batched.push((
                        PermutedConservationK4Proof::pub_io(c.target, &c.unsorted_legs),
                        permuted_conservation_context(
                            &c.anchor_tct_root,
                            turn.era_idx,
                            turn.bucket,
                            &turn.nfs,
                            &turn.cms,
                            turn.expiry_era,
                        ),
                    ));
                }
                TurnProof::PermutedConservationK4Slbz(p) => {
                    let SpineProofPolicy::AllowLatticeTransport { tier } = self.proof_policy else {
                        return Err(SpineError::LatticeProofRefused { turn_idx });
                    };
                    if self.params.zk_profile == BinZkProfile::Standard128 && tier != SecurityTier::Standard128 {
                        return Err(SpineError::LatticeProofRefused { turn_idx });
                    }
                    self.check_permuted_statement(turn_idx, &p.anchor_tct_root, &p.target, &pinned_tct_root, expected_fee)?;
                    verify_permuted_conservation_k4_slbz_v2(
                        p,
                        turn.era_idx,
                        turn.bucket,
                        &turn.nfs,
                        &turn.cms,
                        turn.expiry_era,
                        tier,
                    )
                    .map_err(|e| SpineError::TurnProofRejected {
                        turn_idx,
                        reason: format!("{e:?}"),
                    })?;
                    lattice.push((
                        turn_idx,
                        LatticeAnchoredTurn {
                            pub_io: PermutedConservationK4Proof::pub_io(p.target, &p.unsorted_legs),
                            context: permuted_conservation_context(
                                &p.anchor_tct_root,
                                turn.era_idx,
                                turn.bucket,
                                &turn.nfs,
                                &turn.cms,
                                turn.expiry_era,
                            ),
                            proof_digest,
                        },
                    ));
                }
                TurnProof::PermutedConservationK4(p) => {
                    self.check_permuted_statement(turn_idx, &p.anchor_tct_root, &p.target, &pinned_tct_root, expected_fee)?;
                    verify_permuted_conservation_k4_proof(
                        p,
                        turn.era_idx,
                        turn.bucket,
                        &turn.nfs,
                        &turn.cms,
                        turn.expiry_era,
                        self.params.zk_profile,
                    )
                    .map_err(|e| SpineError::TurnProofRejected {
                        turn_idx,
                        reason: format!("{e:?}"),
                    })?;
                }
                TurnProof::BushelTab(p) => {
                    if p.anchor_tct_root != pinned_tct_root {
                        return Err(SpineError::AnchorMismatch { turn_idx });
                    }
                    let HostOp::Tab(tab_op) = &p.call.op else {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: "BushelTab turn must carry HostOp::Tab".into(),
                        });
                    };
                    let staged_bushel = staged_bushel.get_or_insert_with(stage_bushel);
                    let Some(&live_state) = staged_bushel.tab(p.call.bushel_id, p.call.instance_id) else {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: "unknown tab escrow instance".into(),
                        });
                    };
                    if live_state != p.tab_state_before {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: "tab_state_before does not match live BushelHost state".into(),
                        });
                    }
                    let (ctx, _) = staged_bushel.authenticate_call(&p.call).map_err(|f| {
                        SpineError::BushelRejected {
                            turn_idx,
                            reason: format!("auth failed: {f:?}"),
                        }
                    })?;
                    // Execute on BushelHost (cross-checked against Lean's `tab_escrow.wprog`).
                    let submitted = staged_bushel.submit(&p.call)?;
                    let Some(accepted) = submitted.accepted() else {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: format!("tab step refused: {:?}", submitted.refusal()),
                        });
                    };
                    let live_after = *staged_bushel
                        .tab(p.call.bushel_id, p.call.instance_id)
                        .expect("tab exists after accepted step");

                    // Bind BushelHost receipt nullifier and post-state commitment into the envelope!
                    if turn.nfs[0] != accepted.nullifier || turn.cms[0] != accepted.next_commit {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: "envelope nfs[0]/cms[0] do not match BushelHost receipt".into(),
                        });
                    }

                    // Verify the hiding ZkSlab proof of Lean's pinned `tab_escrow.wprog`.
                    let args = tab_op.args(&ctx);
                    let cells_in = tab_image_cells(&p.tab_state_before, &[]);
                    let cells_out = tab_image_cells(&live_after, &accepted.deltas);
                    tab_circuit
                        .verify_step_zk(
                            &args,
                            &cells_in,
                            1,
                            &cells_out,
                            &p.tab_stmt,
                            self.params.zk_profile,
                            &p.tab_proof,
                        )
                        .map_err(|e| SpineError::TurnProofRejected {
                            turn_idx,
                            reason: format!("tab_escrow.wprog ZkSlab verify failed: {e:?}"),
                        })?;

                    // Verify paired `conservation_k4.wprog` proof at the era-pinned fee AND bind
                    // any emitted escrow payout delta directly into the turn's conservation legs.
                    if p.conservation.anchor_tct_root != pinned_tct_root {
                        return Err(SpineError::AnchorMismatch { turn_idx });
                    }
                    if p.conservation.native_asset != self.params.native_asset {
                        return Err(SpineError::NativeAssetMismatch {
                            turn_idx,
                            expected: self.params.native_asset,
                            got: p.conservation.native_asset,
                        });
                    }
                    if p.conservation.fee != expected_fee {
                        return Err(SpineError::FeeMismatch {
                            turn_idx,
                            expected: expected_fee,
                            got: p.conservation.fee,
                        });
                    }
                    if let [AssetDelta { asset, delta }] = accepted.deltas.as_slice() {
                        let payout = 0u64.wrapping_sub(*delta);
                        if payout > 0
                            && !p.conservation.legs.iter().any(|l| {
                                l.asset == *asset && !l.is_output && l.amount == payout
                            })
                        {
                            return Err(SpineError::BushelRejected {
                                turn_idx,
                                reason: "conservation legs missing escrow payout input leg".into(),
                            });
                        }
                    }
                    verify_conservation_k4_proof(
                        &p.conservation,
                        turn.era_idx,
                        turn.bucket,
                        &turn.nfs,
                        &turn.cms,
                        turn.expiry_era,
                        self.params.zk_profile,
                    )
                    .map_err(|e| SpineError::TurnProofRejected {
                        turn_idx,
                        reason: format!("bushel conservation_k4 verify failed: {e:?}"),
                    })?;
                }
                TurnProof::PaywordTab(p) => {
                    if p.anchor_tct_root != pinned_tct_root {
                        return Err(SpineError::AnchorMismatch { turn_idx });
                    }
                    // The payout notes of this turn are the ones the anchor's worker tagged.
                    let payout = PaywordPayout {
                        binding: payword_turn_payout_binding(&turn.nfs, &turn.cms),
                        worker_tag: p.worker_tag.clone(),
                    };
                    let staged_bushel = staged_bushel.get_or_insert_with(stage_bushel);
                    let submitted = staged_bushel.settle_payword_voucher(
                        p.bushel_id,
                        p.instance_id,
                        &p.voucher_bytes,
                        &payout,
                    )?;
                    let Some(accepted) = submitted.accepted() else {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: format!("payword voucher refused: {:?}", submitted.refusal()),
                        });
                    };
                    if turn.nfs[0] != accepted.nullifier || turn.cms[0] != accepted.next_commit {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: "envelope nfs[0]/cms[0] do not match PayWord BushelHost receipt".into(),
                        });
                    }
                    if p.conservation.anchor_tct_root != pinned_tct_root {
                        return Err(SpineError::AnchorMismatch { turn_idx });
                    }
                    if p.conservation.native_asset != self.params.native_asset {
                        return Err(SpineError::NativeAssetMismatch {
                            turn_idx,
                            expected: self.params.native_asset,
                            got: p.conservation.native_asset,
                        });
                    }
                    if p.conservation.fee != expected_fee {
                        return Err(SpineError::FeeMismatch {
                            turn_idx,
                            expected: expected_fee,
                            got: p.conservation.fee,
                        });
                    }
                    if let [AssetDelta { asset, delta }] = accepted.deltas.as_slice() {
                        let payout = 0u64.wrapping_sub(*delta);
                        if payout > 0
                            && !p.conservation.legs.iter().any(|l| {
                                l.asset == *asset && !l.is_output && l.amount == payout
                            })
                        {
                            return Err(SpineError::BushelRejected {
                                turn_idx,
                                reason: "conservation legs missing PayWord escrow payout input leg".into(),
                            });
                        }
                    }
                    verify_conservation_k4_proof(
                        &p.conservation,
                        turn.era_idx,
                        turn.bucket,
                        &turn.nfs,
                        &turn.cms,
                        turn.expiry_era,
                        self.params.zk_profile,
                    )
                    .map_err(|e| SpineError::TurnProofRejected {
                        turn_idx,
                        reason: format!("payword conservation_k4 verify failed: {e:?}"),
                    })?;
                }
                TurnProof::CoReceipt(assembled) => {
                    if turn.bucket != EnvelopeBucket::Small {
                        return Err(SpineError::BadEnvelopeShape { turn_idx });
                    }
                    if assembled.co_receipt.expiry_era != turn.expiry_era {
                        return Err(SpineError::TurnProofRejected {
                            turn_idx,
                            reason: "CoReceipt expiry_era mismatch with TurnEnvelope".into(),
                        });
                    }
                    self.check_carried_profile(turn_idx, assembled.co_receipt.profile)?;
                    let staged_bushel = staged_bushel.get_or_insert_with(stage_bushel);
                    self.check_co_receipt_envelope(
                        staged_bushel, turn_idx, turn, &assembled.nfs(), &assembled.cms(), pinned_tct_root, expected_fee,
                    )?;
                    // Journal the balanced 2-party MixedJoint on the embedded BushelHost.
                    let sub = staged_bushel.accept_co_receipt_with_anchor(
                        assembled, &pinned_tct_root, turn.era_idx, self.params.native_asset, expected_fee,
                    )?;
                    if sub.accepted().is_none() {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: format!("BushelHost refused CoReceipt: {:?}", sub.refusal()),
                        });
                    }
                }
                TurnProof::BatchCoReceipt(batch) => {
                    if turn.bucket != EnvelopeBucket::Large {
                        return Err(SpineError::BadEnvelopeShape { turn_idx });
                    }
                    if batch.expiry_era() != turn.expiry_era {
                        return Err(SpineError::TurnProofRejected {
                            turn_idx,
                            reason: "BatchCoReceipt expiry_era mismatch with TurnEnvelope".into(),
                        });
                    }
                    for edge in &batch.edges {
                        self.check_carried_profile(turn_idx, edge.co_receipt.profile)?;
                    }
                    let staged_bushel = staged_bushel.get_or_insert_with(stage_bushel);
                    self.check_co_receipt_envelope(
                        staged_bushel, turn_idx, turn, &batch.nfs(), &batch.cms(), pinned_tct_root, expected_fee,
                    )?;
                    // The fee the batch's conservation legs burn on top of its balanced deltas.
                    staged_batch_burned = staged_batch_burned
                        .checked_add(u128::from(expected_fee))
                        .ok_or(SpineError::BurnedFeeOverflow)?;
                    // Journal every edge of the batch on the embedded BushelHost, all or nothing.
                    let sub = staged_bushel.accept_batch_co_receipt_with_anchor(
                        batch, &pinned_tct_root, turn.era_idx, self.params.native_asset, expected_fee,
                    )?;
                    if sub.accepted().is_none() {
                        return Err(SpineError::BushelRejected {
                            turn_idx,
                            reason: format!("BushelHost refused BatchCoReceipt: {:?}", sub.refusal()),
                        });
                    }
                }
            }
        }

        // 3a. The block's one shared hash-based proof covers exactly its batched turns, in order.
        match (batched.is_empty(), batch) {
            (true, None) => {}
            (true, Some(_)) => {
                return Err(SpineError::PureHashBatchRejected(
                    "shared proof supplied for a block with no batched turn".into(),
                ));
            }
            (false, None) => {
                return Err(SpineError::PureHashBatchRejected(
                    "block has batched turns and no shared proof".into(),
                ));
            }
            (false, Some(proof)) => {
                let circuit = pinned_permuted_conservation_k4_circuit()?;
                let items: Vec<SlabBatchItem<'_>> = batched
                    .iter()
                    .map(|(pub_io, context)| SlabBatchItem { circuit, pub_io, context })
                    .collect();
                verify_slab_circuit_batch(&items, self.params.zk_profile, dsig_binfield::Destination::Offchain, proof)
                    .map_err(|e| SpineError::PureHashBatchRejected(format!("{e:?}")))?;
                proof_fold = digest50_tagged(
                    b"layerless.block.proof_fold.batch.v1",
                    &[&proof_fold, proof.opening.commitment_root()],
                );
            }
        }
        let proofs = BlockProofCertificate {
            height: post_height,
            profile: self.params.zk_profile,
            transcript: proof_fold,
            turns: block.turns.len(),
            batched_turns: batched.len(),
            lattice_turns: lattice.iter().map(|(turn_idx, _)| *turn_idx).collect(),
        };

        // 3b. Run intra-batch ephemeral note cut-elimination (`cut_eliminate_batch`), cancelling
        //     authenticated `(cm, nf)` links while keeping every turn's burned fee intact AND
        //     enforcing global block-wide nullifier uniqueness across eternal + all mortal buckets.
        let cut = cut_eliminate_batch(&block.turns, &block.ephemeral_links)?;
        let block_nfs = cut.eternal_nfs;
        let block_cms = cut.surviving_cms;

        // 4a. Verify and stage eternal nullifier insertion through the live authoritative
        //     `StatelessSpineNullifierValidator` (`StatelessGapAccumulator`, constant RAM!).
        let post_nft_next_free = self
            .state
            .nft_next_free
            .checked_add(block_nfs.len() as u64)
            .ok_or_else(|| SpineError::NftBatchRejected("nft_next_free overflow".into()))?;

        let mut staged_validator = std::borrow::Cow::Borrowed(&self.nullifier_validator);
        let mut staged_prover_mirror: Option<SortedGapTree> = None;
        let post_nft_root = if block_nfs.is_empty() {
            match &block.nft_proof {
                NftBatchProof::Empty => self.state.nft_root,
                _ => {
                    return Err(SpineError::NftBatchRejected(
                        "non-empty NftBatchProof provided for 0-eternal-nullifier block".into(),
                    ));
                }
            }
        } else {
            let mut sorted_nfs = block_nfs.clone();
            sorted_nfs.sort_by(cmp_digest50);
            for pair in sorted_nfs.windows(2) {
                if pair[0] == pair[1] {
                    return Err(SpineError::NftError(GapNftError::DuplicateNullifier));
                }
            }
            // Cross-namespace uniqueness: no eternal nullifier may collide with any live mortal bucket.
            for nf in &sorted_nfs {
                if staged_validator.contains_mortal_nullifier_any_live(nf) {
                    return Err(SpineError::NftError(GapNftError::AlreadySpent));
                }
            }

            let verified_post_root = match &block.nft_proof {
                NftBatchProof::Empty => {
                    return Err(SpineError::NftBatchRejected(
                        "missing NftBatchProof for non-empty nullifier batch".into(),
                    ));
                }
                NftBatchProof::MerkleWitness(wit) => {
                    if wit.statement.nullifiers != sorted_nfs {
                        return Err(SpineError::NftBatchRejected(
                            "eternal batch witness nullifiers mismatch block turns".into(),
                        ));
                    }
                    staged_validator.to_mut()
                        .apply_eternal_batch(wit)
                        .map_err(|e| match e {
                            StatelessGapError::GapNft(ge) => SpineError::NftError(ge),
                            other => SpineError::NftBatchRejected(format!("{other:?}")),
                        })?;
                    let next_free = staged_validator.eternal_gap().next_free_idx();
                    if next_free != post_nft_next_free {
                        return Err(SpineError::NftBatchRejected("next_free_idx mismatch".into()));
                    }
                    staged_validator.eternal_gap().committed_merkle_root()
                }
                NftBatchProof::SlabProof { post_nft_root, proof, target } => {
                    let stmt = BatchInsertStatement {
                        depth: self.params.nft_depth,
                        pre_state_digest: nft_state_digest(&self.state.nft_root, self.state.nft_next_free),
                        post_state_digest: nft_state_digest(post_nft_root, post_nft_next_free),
                        nullifiers: sorted_nfs.clone(),
                    };
                    if !target.is_deployable() {
                        return Err(SpineError::InvalidParams("comparison-only PCS parameters cannot be settled"));
                    }
                    verify_batch_nullifier_insert(&stmt, proof, *target)?;
                    staged_validator.to_mut()
                        .apply_eternal_slab_root(*post_nft_root, post_nft_next_free, &sorted_nfs)
                        .map_err(|e| match e {
                            StatelessGapError::GapNft(ge) => SpineError::NftError(ge),
                            other => SpineError::NftBatchRejected(format!("{other:?}")),
                        })?;
                    *post_nft_root
                }
            };

            // Optional prover-side mirror lockstep update (skipped on stateless validators and on
            // 0-eternal-nullifier blocks!).
            if let Some(ref live_mirror) = self.prover_nft_mirror {
                let mut mirror = live_mirror.clone();
                let local_wit = mirror.apply_batch(&sorted_nfs)?;
                if local_wit.post_root != verified_post_root || local_wit.post_next_free_idx != post_nft_next_free {
                    return Err(SpineError::NftBatchRejected(
                        "local SortedGapTree mirror root/next_free diverged from verified batch proof".into(),
                    ));
                }
                staged_prover_mirror = Some(mirror);
            }
            verified_post_root
        };

        // 4b. Verify and stage `ERA`-windowed per-expiry mortal buckets directly on `MortalClockWheel`
        //     inside `staged_validator`, enforcing global cross-namespace uniqueness against the
        //     eternal accumulator and all live mortal buckets.
        let mut seen_mortal_eras: HashSet<u64> = HashSet::with_capacity(block.mortal_proofs.len());
        let mut mortal_proof_map: BTreeMap<u64, &NftBatchProof> = BTreeMap::new();
        for mp in &block.mortal_proofs {
            if !seen_mortal_eras.insert(mp.expiry_era) {
                return Err(SpineError::MortalBucketRejected(format!(
                    "duplicate mortal batch proof for expiry era {}",
                    mp.expiry_era
                )));
            }
            if !mortal_window_ok(
                current_era,
                self.params.mortal_window_eras,
                self.params.mortal_bucket_stride,
                Some(mp.expiry_era),
            ) {
                return Err(SpineError::MortalWindowViolation {
                    turn_idx: 0,
                    expiry_era: mp.expiry_era,
                    current_era,
                    max_window: self.params.mortal_window_eras,
                    bucket_stride: self.params.mortal_bucket_stride,
                });
            }
            mortal_proof_map.insert(mp.expiry_era, &mp.nft_proof);
        }
        let eternal_mirror_ref = staged_prover_mirror.as_ref().or(self.prover_nft_mirror.as_ref());
        let mut mortal_nullifiers_inserted = 0usize;
        for (exp, mut nfs) in cut.mortal_nfs {
            if nfs.is_empty() {
                continue;
            }
            nfs.sort_by(cmp_digest50);
            for pair in nfs.windows(2) {
                if pair[0] == pair[1] {
                    return Err(SpineError::NftError(GapNftError::DuplicateNullifier));
                }
            }
            // Cross-namespace check: reject any mortal nullifier already spent in the eternal
            // tree/delta-ring OR in any live mortal bucket across the clock wheel!
            for nf in &nfs {
                if eternal_mirror_ref.is_some_and(|t| t.contains_nullifier(nf))
                    || staged_validator.eternal_gap().contains_in_recent_delta_ring(nf)
                    || staged_validator.contains_mortal_nullifier_any_live(nf)
                {
                    return Err(SpineError::NftError(GapNftError::AlreadySpent));
                }
            }
            let Some(m_proof) = mortal_proof_map.remove(&exp) else {
                return Err(SpineError::MortalBucketRejected(format!(
                    "missing MortalBucketBatchProof for expiry era {exp}"
                )));
            };
            let (pre_root, pre_next_free) = match staged_validator.bucket_for_expiry(exp) {
                Some(b) => (b.tree.root(), b.tree.next_free_idx()),
                None => {
                    let g = SortedGapTree::new(self.params.nft_depth)?;
                    (g.root(), g.next_free_idx())
                }
            };
            let expected_post_next = pre_next_free
                .checked_add(nfs.len() as u64)
                .ok_or_else(|| SpineError::MortalBucketRejected("mortal bucket next_free overflow".into()))?;
            let verified_post_root = match m_proof {
                NftBatchProof::Empty => {
                    return Err(SpineError::MortalBucketRejected(format!(
                        "empty proof supplied for non-empty mortal bucket {exp}"
                    )));
                }
                NftBatchProof::MerkleWitness(wit) => {
                    let (root, next_free) = verify_sorted_gap_witness(
                        self.params.nft_depth,
                        &pre_root,
                        pre_next_free,
                        &nfs,
                        wit,
                    )?;
                    if next_free != expected_post_next {
                        return Err(SpineError::MortalBucketRejected(
                            "mortal bucket next_free mismatch".into(),
                        ));
                    }
                    root
                }
                NftBatchProof::SlabProof { post_nft_root, proof, target } => {
                    let stmt = BatchInsertStatement {
                        depth: self.params.nft_depth,
                        pre_state_digest: nft_state_digest(&pre_root, pre_next_free),
                        post_state_digest: nft_state_digest(post_nft_root, expected_post_next),
                        nullifiers: nfs.clone(),
                    };
                    if !target.is_deployable() {
                        return Err(SpineError::InvalidParams("comparison-only PCS parameters cannot be settled"));
                    }
                    verify_batch_nullifier_insert(&stmt, proof, *target)?;
                    *post_nft_root
                }
            };
            let local_wit = staged_validator.to_mut().insert_mortal_checked(exp, &nfs, eternal_mirror_ref)?;
            if local_wit.post_root != verified_post_root
                || local_wit.post_next_free_idx != expected_post_next
            {
                return Err(SpineError::MortalBucketRejected(format!(
                    "mortal clock-wheel bucket {exp} root/next_free diverged from verified batch proof"
                )));
            }
            mortal_nullifiers_inserted += nfs.len();
        }
        // A block carries a mortal batch for exactly the buckets its turns touch
        // (`PanZk.Layerless.Spine.mortalBatchOk` refuses a batch with no nullifiers): a batch for
        // an untouched bucket, even an `Empty` one, is refused, so no two encodings of one block
        // reach different rings (`panzk/docs/DRIFT_LEDGER.md`, S-2).
        if let Some((extra_exp, _)) = mortal_proof_map.into_iter().next() {
            return Err(SpineError::MortalBucketRejected(format!(
                "mortal batch proof for untouched expiry era {extra_exp}"
            )));
        }

        // 5. Stage the MMR output commitment appends.
        if self.tct.len().saturating_add(block_cms.len() as u64) > 1u64 << self.params.tct_log2_capacity {
            return Err(SpineError::TctFull);
        }
        let mut staged_tct = self.tct.clone();
        let post_tct_root = staged_tct.append_batch(&block_cms);

        // 6. Compute post era ring, evict expired mortal buckets down to 0 bytes on era rollover
        //    in `O(1)` via `MortalClockWheel`, and build post NecessityState.
        let post_era_ring = next_era_ring(&self.params, &self.state, post_tct_root, post_fee_excess);
        let evicted_mortal_buckets = if post_era_ring.era > current_era {
            staged_validator.to_mut().advance_era(post_era_ring.era)?
        } else {
            0
        };
        // 6a. The ticket's own relation (signatures, bond at the chain's era, registry, tile),
        //     the validator's clock, then the chain cell's step on the ticket's statement and the
        //     ledger's: difficulty, time window, parent, height, one pass, the template's binding
        //     to `(turns_root, post_nft_root, fee_burned)` and the governed work, as the class Lean
        //     emitted decides them. The binding is inside the template's sigma, so the ticket's
        //     search cannot be moved to another turn list (`F11-POW-F2`).
        let class = ChainClass::pinned().map_err(chain_cell_error)?;
        let chain_era = class.era(&self.chain).map_err(chain_cell_error)?;
        let ticket =
            verify_dpwt_ticket(&self.chain_id, &self.workers, &weight_registry_root_32, chain_era, &block.dpwt)
                .map_err(SpineError::DpwtRejected)?;
        let spacing = class.spacing(&self.chain).map_err(chain_cell_error)?;
        if ticket.timestamp_ms > validator_now_ms.saturating_add(spacing.saturating_mul(6)) {
            return Err(SpineError::TicketFromFuture { timestamp_ms: ticket.timestamp_ms, now_ms: validator_now_ms });
        }
        let mut claim = LedgerClaim {
            pre: self.state.digest(),
            post: [0; DIGEST_BYTES],
            pre_era: current_era,
            registry: weight_registry_root_32,
            fee: fee_burned,
            turns_root,
            post_nft_root,
        };
        let mut call = class.block_call(&self.chain, &ticket, &claim).map_err(chain_cell_error)?;
        let work_delta = class.call_work(&call).map_err(chain_cell_error)?;
        let post_cum_work = self.state.cum_work.checked_add(work_delta).ok_or(SpineError::CumWorkOverflow)?;

        let post_state = NecessityState {
            tct_root: post_tct_root,
            nft_root: post_nft_root,
            nft_next_free: post_nft_next_free,
            era_ring: post_era_ring,
            fee_excess: post_fee_excess,
            height: post_height,
            cum_work: post_cum_work,
            weight_registry_root: self.state.weight_registry_root,
            mortal_ring: staged_validator.mortal_ring_commit(),
        };
        claim.post = post_state.digest();
        class.set_ledger_post(&mut call, &claim.post).map_err(chain_cell_error)?;
        let stepped = class.apply(&self.chain.0, &call).map_err(chain_cell_error)?;
        if stepped.why != 0 {
            return Err(SpineError::ChainRefused { why: stepped.why, reason: class.why_name(stepped.why).into() });
        }
        let post_chain = ChainWords(stepped.after.clone());
        let post_tip_hash = class.spine_tip_of(&post_chain).map_err(chain_cell_error)?;
        let verified_dpwt = VerifiedDpwtCheckpoint {
            block_hash: ticket.block_hash,
            height: ticket.template.height,
            timestamp_ms: ticket.timestamp_ms,
            miner_id: ticket.miner_id,
            work_delta,
            next_cum_work: post_cum_work,
            is_idle: ticket.is_idle(),
            fee_burned: if ticket.is_idle() { 0 } else { fee_burned },
        };
        let post_sheetpan = self
            .sheetpan
            .advance(fee_burned, block_nfs.len(), nft_state_digest(&post_nft_root, post_nft_next_free))
            .ok_or(SpineError::BurnedFeeOverflow)?;
        let post_total_burned = self
            .total_burned_spine_fees
            .checked_add(u128::from(fee_burned))
            .ok_or(SpineError::BurnedFeeOverflow)?;
        // Ledger consistency: the batch part of the burned fees never exceeds the whole.
        if staged_batch_burned > post_total_burned {
            return Err(SpineError::BurnedFeeOverflow);
        }

        // 7. Commit all staged state atomically!
        if let Some(host) = staged_bushel {
            self.bushel_host = host;
        }
        // Even a block with no Bushel turns can advance the era.
        self.bushel_host.set_anchor(AnchorView {
            root_era: post_state.era_ring.era,
            now_era: post_state.era_ring.era,
        });
        self.chain = post_chain;
        self.tct = staged_tct;
        if let std::borrow::Cow::Owned(validator) = staged_validator {
            self.nullifier_validator = validator;
        }
        if let Some(mirror) = staged_prover_mirror {
            self.prover_nft_mirror = Some(mirror);
        }
        self.state = post_state;
        self.tip_hash = post_tip_hash;
        self.sheetpan_prev = std::mem::replace(&mut self.sheetpan, post_sheetpan);
        self.total_burned_spine_fees = post_total_burned;
        self.batch_co_receipt_burned_fees = staged_batch_burned;
        for (turn_idx, anchored) in lattice {
            self.lattice_exposure.insert((post_height, turn_idx), anchored);
        }

        Ok(AppliedCheckpoint {
            tip_hash: self.tip_hash,
            height: self.state.height,
            era: self.state.era_ring.era,
            fee_excess: self.state.fee_excess,
            cum_work: self.state.cum_work,
            work_delta: verified_dpwt.work_delta,
            is_idle: verified_dpwt.is_idle,
            turns_verified: block.turns.len(),
            nullifiers_inserted: block_nfs.len(),
            mortal_nullifiers_inserted,
            ephemeral_cuts_eliminated: cut.eliminated_count,
            evicted_mortal_buckets,
            commitments_appended: block_cms.len(),
            dpwt: verified_dpwt,
            proofs,
            chain_operands: stepped.operands(class),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{
        AuthGrant, BushelId, CallAuthority, CallEvidence, DelegationLink, Digest50 as BushelDigest50,
        GrantScope, HostOp, META_BUSHEL_ID, MacKeyring, MetaState, OrderingDomain, PrincipalId,
        TAB_SETTLE_BIT, TabOp, TabParams, link_message, table_digest,
    };
    use dark_pouw::bonsai_ternary_pouw::IntWeight;
    use dark_pouw::chain::{
        DpwtProofPayload, DpwtTicketKind, WeightRegistry, WeightRegistryProof,
        LpnProducer, mine_block_lpn_cpu_one_pass, miner_pk_digest,
        sign_dpwt_checkpoint,
    };
    use dark_pouw::lpn_pouw::LpnJob;
    use dark_pouw::pouw::{DigestMode, Dims};
    use dark_pouw::vulkan_miner::{Ptq1Weight, TILE};
    use dark_pouw::weight_binding::Ptq1WeightTree;
    use dregg_id::ed448::{Ed448SigningKey, PUBLIC_KEY_LEN, SECRET_KEY_LEN};
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed};

    #[derive(Clone, Copy)]
    struct TestFloor;
    impl FloorChecker for TestFloor {
        fn check(&self, _vk: &BushelDigest50, floor: &BushelDigest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    const ADMIN: PrincipalId = 10;
    const PAYER: PrincipalId = 1;
    const PAYEE: PrincipalId = 2;
    const TAB_BUSHEL: BushelId = 7;
    const NATIVE_ASSET: u64 = 1;

    struct DpwtFixture {
        chain_id: Digest32,
        iw: IntWeight,
        ptq: Ptq1Weight,
        wtree: Ptq1WeightTree,
        job: LpnJob,
        dims: Dims,
        registry: WeightRegistry,
        w_proof: WeightRegistryProof,
        sk_gen: Ed448SigningKey,
        pk_gen: [u8; PUBLIC_KEY_LEN],
        id_gen: Digest32,
        sk_eph: Ed448SigningKey,
        pk_eph: [u8; PUBLIC_KEY_LEN],
        id_eph: Digest32,
        /// `ML-DSA-44` (public key, signing key) bonded with `pk_gen` / `pk_eph`.
        pq_gen: (Vec<u8>, MlDsaSigningKey),
        pq_eph: (Vec<u8>, MlDsaSigningKey),
    }

    impl DpwtFixture {
        fn pq_for(&self, pk: &[u8; PUBLIC_KEY_LEN]) -> &(Vec<u8>, MlDsaSigningKey) {
            if *pk == self.pk_gen { &self.pq_gen } else { &self.pq_eph }
        }
    }

    fn make_dpwt_fixture(seed: u64) -> DpwtFixture {
        let (k, n) = (256usize, 128usize);
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / TILE];
        let iw = IntWeight::from_ternary("layerless_spine_test", &codes, &scales, n, k, 10);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        let dims = Dims { m: 16, k, n, r: TILE };
        let a_pad: Vec<u32> = (0..dims.m * k)
            .map(|i| ((i as u64 * 1_000_003 + 19) % dark_pouw::lpn_mask::P31) as u32)
            .collect();
        let job = LpnJob::commit_raw(a_pad, 16, dims, wtree.record.root);
        let registry = WeightRegistry::commit(vec![wtree.record.clone()]);
        let w_proof = registry.proof_for(&wtree.record).unwrap();

        let sk_gen = Ed448SigningKey::from_seed([0x11; SECRET_KEY_LEN]);
        let pk_gen = *sk_gen.verifying_key().as_bytes();
        let id_gen = miner_pk_digest(&pk_gen);

        let sk_eph = Ed448SigningKey::from_seed([0x22; SECRET_KEY_LEN]);
        let pk_eph = *sk_eph.verifying_key().as_bytes();
        let id_eph = miner_pk_digest(&pk_eph);

        DpwtFixture {
            chain_id: TEST_CHAIN_ID,
            iw,
            ptq,
            wtree,
            job,
            dims,
            registry,
            w_proof,
            sk_gen,
            pk_gen,
            id_gen,
            sk_eph,
            pk_eph,
            id_eph,
            pq_gen: ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x11; 32]),
            pq_eph: ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x22; 32]),
        }
    }

    /// What a block's ticket commits to: turns root, post nullifier root, burned fee.
    type BlockContent = (Digest50, Digest50, u64);

    /// The template of a useful ticket of `miner_id` for job `job_id` on `chain` whose transaction
    /// root binds `content`.
    fn useful_template(fx: &DpwtFixture, chain: &ChainWords, miner_id: Digest32, job_id: u64, content: &BlockContent) -> BlockTemplate {
        ChainClass::pinned()
            .unwrap()
            .template(chain, &miner_id, Some((job_id, fx.job.a_root())), &content.0, &content.1, content.2)
            .unwrap()
    }

    /// The chain cell's refusal of a block for `reason` (`ChainProg.Why`).
    fn chain_refused(reason: &str) -> SpineError {
        let why = ChainClass::pinned().unwrap().layout().slot(&format!("why.{reason}")).unwrap() as u64;
        SpineError::ChainRefused { why, reason: reason.into() }
    }

    /// A useful ticket on `chain` whose template binds no block's content (zero roots, no fee).
    fn mine_useful_dpwt(
        fx: &DpwtFixture,
        chain: &ChainWords,
        sk: &Ed448SigningKey,
        pk: [u8; PUBLIC_KEY_LEN],
        miner_id: Digest32,
        job_id: u64,
        timestamp_ms: u64,
    ) -> DpwtCheckpointBlock {
        let tmpl = useful_template(fx, chain, miner_id, job_id, &([0; DIGEST_BYTES], [0; DIGEST_BYTES], 0));
        let mined = mine_block_lpn_cpu_one_pass(
            &tmpl,
            timestamp_ms,
            &fx.job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("1-pass DPWT tile winner under test target");
        let kind = DpwtTicketKind::UsefulBounty {
            job_id,
            payload_digest: fx.job.a_root(),
            miner_pk: pk,
        };
        let payload = DpwtProofPayload::LpnM31 {
            block: mined.block,
            dims: fx.dims,
            dm: DigestMode::TurboShake256,
        };
        let (pq_pk, pq_sk) = fx.pq_for(&pk);
        sign_dpwt_checkpoint(
            &fx.chain_id,
            kind,
            payload,
            fx.wtree.record.clone(),
            fx.w_proof.clone(),
            sk,
            pq_sk,
            pq_pk,
        )
        .expect("ML-DSA-44 signing")
    }

    /// Mine a useful checkpoint whose template binds `content` through the job's sigma: the
    /// producer's side of the binding the chain cell checks.
    #[allow(clippy::too_many_arguments)]
    fn mine_content_bound_useful_dpwt(
        fx: &DpwtFixture,
        chain: &ChainWords,
        sk: &Ed448SigningKey,
        pk: [u8; PUBLIC_KEY_LEN],
        miner_id: Digest32,
        job_id: u64,
        timestamp_ms: u64,
        content: &BlockContent,
    ) -> DpwtCheckpointBlock {
        let producer = fixture_producer(fx, sk, &pk);
        assert_eq!(producer.miner_id(), miner_id);
        producer
            .mine_useful(&useful_template(fx, chain, miner_id, job_id, content), job_id, timestamp_ms)
            .expect("1-pass content-bound DPWT tile winner under test target")
    }

    /// The fixture's job and weight mined by the bonded key `sk`.
    fn fixture_producer<'a>(
        fx: &'a DpwtFixture,
        sk: &'a Ed448SigningKey,
        pk: &[u8; PUBLIC_KEY_LEN],
    ) -> LpnProducer<'a> {
        let (pq_pk, pq_sk) = fx.pq_for(pk);
        LpnProducer {
            chain_id: &fx.chain_id,
            ed448_sk: sk,
            mldsa44_sk: pq_sk,
            mldsa44_pk: pq_pk,
            job: &fx.job,
            weight: &fx.ptq,
            weight_i8: &fx.iw.w,
            tree: &fx.wtree,
            registry_proof: &fx.w_proof,
        }
    }

    /// What a block candidate's ticket commits to, from the host's current eternal NFT state.
    /// The mortal ring does not alter the `nft_root` the content names.
    fn content_commitment_for_candidate<A: CallAuthenticator + Clone, F: FloorChecker + Clone>(
        host: &LayerlessSpineHost<A, F>,
        turns: &[TurnEnvelope<A::Folded>],
        links: &[EphemeralLink],
    ) -> BlockContent {
        host.block_content(turns, links).unwrap()
    }

    /// The chain of every fixture, and so the host id the object host's principals tag for.
    const TEST_CHAIN_ID: Digest32 = [0x5A; 32];

    /// What a principal tags so that the object host of [`TEST_CHAIN_ID`] takes `message`.
    fn bound(message: &Digest50) -> Digest50 {
        crate::bushel_host::host_bound_message(&TEST_CHAIN_ID, message)
    }

    fn make_bushel_host_with_tab() -> (BushelHost<MacKeyring, TestFloor>, MacKeyring) {
        let mut k = MacKeyring::new();
        for p in [ADMIN, PAYER, PAYEE] {
            k.enroll(p, [p as u8; 32]);
        }
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [3u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut h = BushelHost::new(k.clone(), TestFloor, meta.clone(), AnchorView { root_era: 1, now_era: 1 })
            .with_host_id(TEST_CHAIN_ID);
        let mut reg = SignedCall {
            caller: ADMIN,
            root: ADMIN,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: TAB_BUSHEL,
            seq: 0,
            op: HostOp::Register { genesis: meta, cert: vec![3u8; 50] },
            tag: Vec::new(),
        };
        reg.tag = k.tag(ADMIN, &bound(&reg.message())).unwrap();
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());

        let mut open = SignedCall {
            caller: PAYER,
            root: PAYER,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq: 0,
            op: HostOp::OpenTab(TabParams {
                asset: NATIVE_ASSET,
                budget: 1000,
                grace: 2,
                expiry: 10,
                payer: PAYER,
                payee: PAYEE,
            }),
            tag: Vec::new(),
        };
        open.tag = k.tag(PAYER, &bound(&open.message())).unwrap();
        assert!(h.submit(&open).unwrap().accepted().is_some());
        (h, k)
    }

    fn make_spine_params() -> SpineParams {
        SpineParams {
            native_asset: NATIVE_ASSET,
            target_gas: 2,
            small_weight: 1,
            large_weight: 4,
            small_factor: 10,
            large_factor: 40,
            fee_den: 800,
            era_len: 2,
            era_window: 8,
            mortal_window_eras: DEFAULT_MORTAL_WINDOW_ERAS,
            mortal_bucket_stride: DEFAULT_MORTAL_BUCKET_STRIDE,
            nft_depth: 6,
            tct_log2_capacity: 8,
            zk_profile: BinZkProfile::Everyday80,
        }
    }

    fn fresh_nf(tag: u8) -> Digest50 {
        let mut nk = [0u8; 50];
        nk[0] = tag;
        let mut seed_nf0 = [0u8; 50];
        seed_nf0[1] = tag;
        output_nf(&nk, &seed_nf0, tag)
    }

    #[test]
    fn fake_exp_and_telescoping_match_lean_spine_transition() {
        // Matches `PanZk/Layerless/SpineTransition.lean::multiplicative_update_drifts`:
        // `fakeExp 1000 0 800 == 1000`, `fakeExp 1000 800 800 == 2718`, symmetric negative decay.
        assert_eq!(fake_exp(1000, 0, 800), 1000);
        assert_eq!(fake_exp(1000, 800, 800), 2718);
        assert_eq!(fake_exp(1000, -800, 800), 1_000_000 / 2718);
        assert!(fake_exp(1000, 400, 800) > 1000);
        assert!(fake_exp(1000, -400, 800) < 1000);

        // Orchard reorg-invariant nullifier derivation depends only on `(nk, nf0, j)`.
        let nk = [0x11; 50];
        let nf0 = [0x22; 50];
        let nf_a = output_nf(&nk, &nf0, 0);
        let nf_b = output_nf(&nk, &nf0, 1);
        assert_ne!(nf_a, nf_b);
        assert_eq!(nf_a, nf_of(&nk, &rho_of(&nf0, 0)));
    }

    #[test]
    fn permuted_conservation_k4_slbc_proves_unsorted_and_rejects_wrap_forgery() {
        let circuit = pinned_permuted_conservation_k4_circuit().unwrap();
        assert_eq!(circuit.num_words(), 436);
        assert_eq!(circuit.pub_io_len(), 27);

        // Matches `PanZk.Layerless.PermutedConservation.unsortedHonestLegs` (128-bit carry across 2^63).
        let honest_legs = [
            PermutedRawLeg { asset: 9, amount: 40, is_output: false },
            PermutedRawLeg { asset: 1, amount: (1u64 << 63) + 5, is_output: false },
            PermutedRawLeg { asset: 9, amount: 30, is_output: true },
            PermutedRawLeg { asset: 1, amount: (1u64 << 63) + 3, is_output: true },
            PermutedRawLeg { asset: 9, amount: 10, is_output: false },
            PermutedRawLeg { asset: 1, amount: (1u64 << 63) + 5, is_output: false },
            PermutedRawLeg { asset: 9, amount: 20, is_output: true },
            PermutedRawLeg { asset: 1, amount: (1u64 << 63) + 5, is_output: true },
        ];
        let anchor = [0xAA; 50];
        let nfs = [fresh_nf(1), fresh_nf(2)];
        let cms = [fresh_nf(3), fresh_nf(4)];
        let proof = prove_permuted_conservation_k4_proof(
            anchor,
            1,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            [1, 0, 2],
            honest_legs,
            BinZkProfile::Everyday80,
            [0x33; 32],
        )
        .expect("unsorted 8-leg 128-bit-carry honest turn must prove on Lean SLBC");
        verify_permuted_conservation_k4_proof(
            &proof,
            1,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            BinZkProfile::Everyday80,
        )
        .expect("unsorted 8-leg proof must verify");

        // Unsorted 64-bit-wrap inflation (`2^63 + 2^63 = 0 mod 2^64`) must fail witness check!
        let wrap_legs = [
            PermutedRawLeg { asset: 9, amount: 1u64 << 63, is_output: true },
            PermutedRawLeg { asset: 1, amount: 7, is_output: false },
            PermutedRawLeg { asset: 9, amount: 1u64 << 63, is_output: true },
            PermutedRawLeg { asset: 1, amount: 5, is_output: true },
            PermutedRawLeg { asset: 5, amount: 10, is_output: false },
            PermutedRawLeg { asset: 5, amount: 10, is_output: true },
            PermutedRawLeg { asset: 3, amount: 1, is_output: false },
            PermutedRawLeg { asset: 3, amount: 1, is_output: true },
        ];
        assert!(build_permuted_conservation_witness([1, 0, 2], &wrap_legs).is_err());
    }

    #[test]
    fn dpwt_checkpoint_binds_exact_content_and_uses_validator_clock() {
        let fx = make_dpwt_fixture(0xD991);
        let mut host = genesis_host(&fx, SpineProofPolicy::PureHashOnly);
        let turns: Vec<TurnEnvelope<core::convert::Infallible>> = Vec::new();
        let content = content_commitment_for_candidate(&host, &turns, &[]);
        let dpwt = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_gen,
            fx.pk_gen,
            fx.id_gen,
            991,
            6_500,
            &content,
        );
        let block = CheckpointBlock {
            turns,
            nft_proof: NftBatchProof::Empty,
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt,
            // The producer can write anything here; consensus must ignore it for drift validation.
            now_ms: u64::MAX,
        };

        // A ticket mined for another block's content is refused by the chain cell: its `tx_root`
        // is not the content bound through its job's sigma.
        let other = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_gen,
            fx.pk_gen,
            fx.id_gen,
            991,
            6_500,
            &([0xEE; DIGEST_BYTES], [0xEE; DIGEST_BYTES], 0),
        );
        let mut other_host = genesis_host(&fx, SpineProofPolicy::PureHashOnly);
        assert_eq!(
            other_host.apply_checkpoint_block_at(&CheckpointBlock { dpwt: other, ..block.clone() }, 6_500),
            Err(chain_refused("unbound"))
        );

        // A timestamp may run at most six target spacings (`6_000` ms here) past the tip time
        // (`1_000`, the chain cell's check) and past the validator's clock (the host's). The
        // producer-controlled block clock would excuse `6_500`; a validator whose clock reads `499`
        // refuses it, one reading `500` takes it.
        let mut future_rejecting_host = genesis_host(&fx, SpineProofPolicy::PureHashOnly);
        assert_eq!(
            future_rejecting_host.apply_checkpoint_block_at(&block, 499),
            Err(SpineError::TicketFromFuture { timestamp_ms: 6_500, now_ms: 499 })
        );

        let applied = host.apply_checkpoint_block_at(&block, 500).expect("content-bound checkpoint");
        assert_eq!(applied.turns_verified, 0);
        assert!(applied.cum_work > 0);
    }

    #[test]
    fn layerless_spine_end_to_end_conservation_permuted_bushel_tab_nft_tct_dpwt_and_fork_choice() {
        let fx = make_dpwt_fixture(0xCAFE_BABE);
        let params = make_spine_params();
        let (bushel_host, keyring) = make_bushel_host_with_tab();

        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        // Register ephemeral attacker key IN era 1 (must be rejected during era 1, accepted in era 2!).
        workers.register_worker(fx.pk_eph, &fx.pq_eph.0, 200, 1).unwrap();

        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let initial_target = u64::MAX / 2;
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            initial_target,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        // ------------------------------------------------------------------
        // Block 0 (height 0 -> 1, era 1):
        //   Turn 0: sorted `conservation_k4.wprog` turn (2 assets + burned fee = 10)
        //   Turn 1: unsorted `permuted_conservation_k4.slbc` turn (8 legs, 128-bit carry, fee = 10)
        //   Turn 2: `BushelTab` settlement (tick=300 on TabEscrowBushel via `tab_escrow.wprog` + `conservation_k4.wprog`)
        // ------------------------------------------------------------------
        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        assert_eq!(fee0, 10);

        // Turn 0: ConservationK4
        let nfs0 = vec![fresh_nf(10), fresh_nf(11)];
        let cms0 = vec![
            digest50_tagged(b"note.cm", &[&rho_of(&nfs0[0], 0), b"out0"]),
            digest50_tagged(b"note.cm", &[&rho_of(&nfs0[0], 1), b"out1"]),
        ];
        let legs0 = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 40, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 100, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 100, is_output: true, same_next: false },
        ];
        let p0 = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs0,
            &cms0,
            None,
            NATIVE_ASSET,
            fee0,
            legs0,
            params.zk_profile,
            [0x10; 32],
        )
        .unwrap();
        let turn0 = TurnEnvelope {
            nfs: nfs0.clone(),
            cms: cms0.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(p0)),
        };

        // Turn 1: PermutedConservationK4 (unsorted 8 legs paying era-pinned fee0 = 10)
        let nfs1 = vec![fresh_nf(20), fresh_nf(21)];
        let cms1 = vec![
            digest50_tagged(b"note.cm", &[&rho_of(&nfs1[0], 0), b"p0"]),
            digest50_tagged(b"note.cm", &[&rho_of(&nfs1[0], 1), b"p1"]),
        ];
        let perm_legs1 = [
            PermutedRawLeg { asset: 42, amount: 75, is_output: false },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 15, is_output: false },
            PermutedRawLeg { asset: 42, amount: 50, is_output: true },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 10, is_output: true },
            PermutedRawLeg { asset: 42, amount: 25, is_output: true },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 20, is_output: false },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 15, is_output: true },
            PermutedRawLeg { asset: 7, amount: 0, is_output: false },
        ];
        let p1 = prove_permuted_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs1,
            &cms1,
            None,
            [NATIVE_ASSET, 0, fee0],
            perm_legs1,
            params.zk_profile,
            [0x20; 32],
        )
        .unwrap();
        let turn1 = TurnEnvelope {
            nfs: nfs1.clone(),
            cms: cms1.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::PermutedConservationK4(Box::new(p1)),
        };

        // Turn 2: BushelTab settlement (payee settles tick = 300 under payer's attenuated allowance)
        let parent_grant = AuthGrant::own(PAYER);
        let allow_grant = AuthGrant {
            root: PAYER,
            holder: PAYEE,
            scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
            ops_mask: 1 << TAB_SETTLE_BIT,
            offset: 0,
            cap: 500,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let allow_tag = keyring.tag(PAYER, &bound(&link_message(&parent_grant, &allow_grant))).unwrap();
        let chain = vec![DelegationLink { grant: allow_grant, tag: allow_tag }];
        let mut settle_call = SignedCall {
            caller: PAYEE,
            root: PAYER,
            authority: CallAuthority::Chain(chain),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq: 1,
            op: HostOp::Tab(TabOp::Settle { tick: 300 }),
            tag: Vec::new(),
        };
        settle_call.tag = keyring.tag(PAYEE, &bound(&settle_call.message())).unwrap();
        let tab_before = *host.bushel_host().tab(TAB_BUSHEL, 1).unwrap();
        let (tab_ctx, _) = host.bushel_host().authenticate_call(&settle_call).unwrap();
        let tab_circuit = TabCircuit::default_pinned().unwrap();
        let (rv, _cells_out, tab_stmt, tab_proof) = tab_circuit
            .prove_step_zk(
                &TabOp::Settle { tick: 300 }.args(&tab_ctx),
                &tab_image_cells(&tab_before, &[]),
                params.zk_profile,
                [0x30; 32],
            )
            .unwrap();
        assert_eq!(rv, 1);

        // Preview BushelHost receipt to bind exact nullifier & next_commit into TurnEnvelope!
        let mut preview_bushel = host.bushel_host().clone();
        let preview_sub = preview_bushel.submit(&settle_call).unwrap();
        let preview_acc = preview_sub.accepted().unwrap();
        let nfs2 = vec![preview_acc.nullifier, fresh_nf(31)];
        let cms2 = vec![
            preview_acc.next_commit,
            digest50_tagged(b"note.cm", &[&rho_of(&nfs2[0], 1), b"payee_payout"]),
        ];
        // Conservation kernel: 300 from tab escrow payout -> 290 to payee + 10 burned era-pinned fee!
        let legs2 = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 300, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 290, is_output: true, same_next: false },
            ConservationK4Leg { asset: 99, amount: 0, is_output: false, same_next: true },
            ConservationK4Leg { asset: 99, amount: 0, is_output: true, same_next: false },
        ];
        let cons2 = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs2,
            &cms2,
            None,
            NATIVE_ASSET,
            fee0,
            legs2,
            params.zk_profile,
            [0x31; 32],
        )
        .unwrap();
        let turn2 = TurnEnvelope {
            nfs: nfs2.clone(),
            cms: cms2.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::BushelTab(Box::new(BushelTabTurnProof {
                anchor_tct_root: anchor0,
                call: settle_call,
                tab_state_before: tab_before,
                tab_stmt,
                tab_proof,
                conservation: cons2,
            })),
        };

        let turns_b0 = vec![turn0, turn1, turn2];
        let nft_proof_b0 = host.prepare_nft_witness(&turns_b0).unwrap();
        let content_b0 = content_commitment_for_candidate(&host, &turns_b0, &[]);

        // Ephemeral worker registered IN era 1 MUST be rejected and leave host untouched!
        let eph_dpwt = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_eph,
            fx.pk_eph,
            fx.id_eph,
            100,
            1_500,
            &content_b0,
        );
        let bad_blk = CheckpointBlock {
            turns: turns_b0.clone(),
            nft_proof: nft_proof_b0.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: eph_dpwt,
            now_ms: 2_000,
        };
        let state_before = host.state().clone();
        assert_eq!(
            host.apply_checkpoint_block(&bad_blk),
            Err(SpineError::DpwtRejected(DpwtReject::WorkerNotActiveForEra {
                active_since_era: Some(1),
                current_era: 1,
            }))
        );
        assert_eq!(host.state(), &state_before, "rejected block must leave state untouched");

        // Genesis bonded worker succeeds on Block 0!
        let gen_dpwt0 = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_gen,
            fx.pk_gen,
            fx.id_gen,
            101,
            1_500,
            &content_b0,
        );
        // Conjunctive Ed448 + ML-DSA-44: the same checkpoint with only its Ed448 signature valid is
        // refused, and so is one re-signed by a holder of the Ed448 secret (a Shor adversary) under an
        // ML-DSA-44 key the worker never bonded. Neither touches the host.
        let mut ed448_only = gen_dpwt0.clone();
        ed448_only.mldsa44_signature = vec![0u8; dark_pouw::chain::MLDSA44_SIG_LEN];
        let rogue_pq = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x99; 32]);
        let shor_forged = sign_dpwt_checkpoint(
            &fx.chain_id,
            gen_dpwt0.kind.clone(),
            gen_dpwt0.payload.clone(),
            gen_dpwt0.weight.clone(),
            gen_dpwt0.weight_proof.clone(),
            &fx.sk_gen,
            &rogue_pq.1,
            &rogue_pq.0,
        )
        .unwrap();
        for (forged, why) in [(ed448_only, DpwtReject::InvalidPqSignature), (shor_forged, DpwtReject::PqKeyNotBonded)] {
            let blk = CheckpointBlock {
                turns: turns_b0.clone(),
                nft_proof: nft_proof_b0.clone(),
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: forged,
                now_ms: 2_000,
            };
            assert_eq!(host.apply_checkpoint_block(&blk), Err(SpineError::DpwtRejected(why)));
            assert_eq!(host.state(), &state_before, "rejected block must leave state untouched");
        }

        let blk0 = CheckpointBlock {
            turns: turns_b0,
            nft_proof: nft_proof_b0,
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: gen_dpwt0,
            now_ms: 2_000,
        };
        let pre_tct0 = host.tct().clone();
        let app0 = host.apply_checkpoint_block(&blk0).expect("Block 0 must apply cleanly");
        assert_eq!(app0.height, 1);
        assert_eq!(app0.era, 1);
        // 3 Small turns * weight 1 - target_gas 2 = +1 excess!
        assert_eq!(app0.fee_excess, 1);
        assert_eq!(app0.turns_verified, 3);
        assert_eq!(app0.nullifiers_inserted, 6);
        assert_eq!(app0.commitments_appended, 6);
        assert!(app0.cum_work > 0);
        assert_eq!(host.bushel_host().tab(TAB_BUSHEL, 1).unwrap().settled, 300);
        assert!(host.bushel_host().verify_log());
        for nf in nfs0.iter().chain(&nfs1).chain(&nfs2) {
            assert!(host.nft_tree().contains_nullifier(nf));
        }
        // Every output's owner derives its MMR witness from the pre-block peaks and the block's
        // published commitments, and it verifies against the post-block root.
        let block0_cms = [cms0.clone(), cms1.clone(), cms2.clone()].concat();
        assert_eq!(host.tct().len(), pre_tct0.len() + block0_cms.len() as u64);
        for (k, cm) in block0_cms.iter().enumerate() {
            let w = MmrWitness::for_block_output(&pre_tct0, &block0_cms, k).unwrap();
            assert!(w.verify(&host.state().tct_root, cm));
            assert_eq!(&w.peaks, host.tct());
        }
        let mut note_w0 = MmrWitness::for_block_output(&pre_tct0, &block0_cms, 0).unwrap();

        // Double-spending `nfs0[0]` in Block 1 MUST be rejected by SortedGapNft!
        let dup_nfs = vec![nfs0[0], fresh_nf(40)];
        let dup_cms = vec![fresh_nf(41), fresh_nf(42)];
        let dup_proof = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &dup_nfs,
            &dup_cms,
            None,
            NATIVE_ASSET,
            fee0,
            legs0,
            params.zk_profile,
            [0x40; 32],
        )
        .unwrap();
        let dup_turn = TurnEnvelope {
            nfs: dup_nfs,
            cms: dup_cms,
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(dup_proof)),
        };
        assert_eq!(
            host.prepare_nft_witness(&[dup_turn]),
            Err(SpineError::NftError(GapNftError::AlreadySpent))
        );

        // ------------------------------------------------------------------
        // Block 1 (height 1 -> 2, opens era 2 since `era_len == 2`)
        // ------------------------------------------------------------------
        let empty1 = content_commitment_for_candidate(&host, &[], &[]);
        let gen_dpwt1 = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_gen,
            fx.pk_gen,
            fx.id_gen,
            102,
            2_500,
            &empty1,
        );
        let blk1 = CheckpointBlock {
            turns: Vec::new(),
            nft_proof: NftBatchProof::Empty,
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: gen_dpwt1,
            now_ms: 3_000,
        };
        let app1 = host.apply_checkpoint_block(&blk1).expect("Block 1 opens era 2");
        assert_eq!(app1.height, 2);
        assert_eq!(app1.era, 2);
        // Telescoped fee_excess: 1 + (0 - 2) = -1!
        assert_eq!(app1.fee_excess, -1);
        assert_eq!(host.state().era_ring.anchors[0], (host.state().tct_root, -1));

        // ------------------------------------------------------------------
        // Block 2 (height 2 -> 3, era 2):
        //   Now `pk_eph` (registered at active_since_era = 1) satisfies `1 + 1 <= 2` and succeeds!
        // ------------------------------------------------------------------
        let empty2 = content_commitment_for_candidate(&host, &[], &[]);
        let eph_dpwt2 = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_eph,
            fx.pk_eph,
            fx.id_eph,
            103,
            3_500,
            &empty2,
        );
        let blk2 = CheckpointBlock {
            turns: Vec::new(),
            nft_proof: NftBatchProof::Empty,
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: eph_dpwt2,
            now_ms: 4_000,
        };
        let app2 = host.apply_checkpoint_block(&blk2).expect("Block 2 by era-2 eligible worker");
        assert_eq!(app2.height, 3);
        assert!(app2.cum_work > app1.cum_work);
        // Blocks 1 and 2 published no commitments: the note witness carries over unchanged.
        note_w0.extend_with_appends(&[]);
        assert!(note_w0.verify(&host.state().tct_root, &cms0[0]));

        // ------------------------------------------------------------------
        // Fork-choice test (`prefers_fork`): higher `cum_work` strictly beats higher `height`!
        // ------------------------------------------------------------------
        let mut high_work_tip = host.state().clone();
        high_work_tip.height = 10;
        high_work_tip.cum_work = 100_000;
        let mut longer_easy_fork = host.state().clone();
        longer_easy_fork.height = 70;
        longer_easy_fork.cum_work = 87_500;
        assert!(prefers_fork(&high_work_tip, &[0xFF; 50], &longer_easy_fork, &[0x00; 50]));
        assert!(!prefers_fork(&longer_easy_fork, &[0x00; 50], &high_work_tip, &[0xFF; 50]));
    }

    /// Drift S-1 (`panzk/docs/DRIFT_LEDGER.md`): at equal `cum_work` the tie goes to the tip whose
    /// digest is the smaller little-endian integer, the vector of
    /// `PanZk.Layerless.prefersChain_tie_is_little_endian`: `low` is `1`, `high` is `2^392`.
    #[test]
    fn fork_choice_ties_break_on_the_little_endian_digest() {
        let state = NecessityState {
            tct_root: [0; DIGEST_BYTES],
            nft_root: [0; DIGEST_BYTES],
            nft_next_free: 1,
            era_ring: EraRing { era: 0, anchors: Vec::new() },
            fee_excess: 0,
            height: 5,
            cum_work: 1_000,
            weight_registry_root: [0; DIGEST_BYTES],
            mortal_ring: MortalRingCommit::default(),
        };
        let mut low = [0u8; DIGEST_BYTES];
        low[0] = 1;
        let mut high = [0u8; DIGEST_BYTES];
        high[DIGEST_BYTES - 1] = 1;
        assert!(prefers_fork(&state, &low, &state, &high));
        assert!(!prefers_fork(&state, &high, &state, &low));
        assert!(!prefers_fork(&state, &low, &state, &low));
    }

    #[test]
    fn layerless_spine_slab_nft_proof_and_adversarial_rejections() {
        let fx = make_dpwt_fixture(0xBADC_0FFE);
        let mut params = make_spine_params();
        params.nft_depth = 4;
        let (bushel_host, _keyring) = make_bushel_host_with_tab();

        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();

        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        let nfs = vec![fresh_nf(60), fresh_nf(61)];
        let cms = vec![fresh_nf(62), fresh_nf(63)];
        let legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 40, is_output: true, same_next: false },
            ConservationK4Leg { asset: 5, amount: 20, is_output: false, same_next: true },
            ConservationK4Leg { asset: 5, amount: 20, is_output: true, same_next: false },
        ];
        let good_p = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            NATIVE_ASSET,
            fee0,
            legs,
            params.zk_profile,
            [0x61; 32],
        )
        .unwrap();
        let good_turn = TurnEnvelope {
            nfs: nfs.clone(),
            cms: cms.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(good_p.clone())),
        };
        let slab_nft_proof = host
            .prepare_nft_slab_proof(&[good_turn.clone()], BinTarget::Everyday80, [0x62; 32])
            .unwrap();
        let content_commitment = content_commitment_for_candidate(&host, std::slice::from_ref(&good_turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(
            &fx,
            host.chain(),
            &fx.sk_gen,
            fx.pk_gen,
            fx.id_gen,
            200,
            1_500,
            &content_commitment,
        );
        // A legacy ticket whose PoUW search was never bound to this block's content must remain a
        // consensus rejection even when every ledger-facing proof in the block is honest.
        let detached_dpwt = mine_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 200, 1_500);

        let snap = host.state().clone();

        // 1. Wrong era tag rejected atomically.
        let mut bad_era_turn = good_turn.clone();
        bad_era_turn.era_idx = era0.wrapping_add(1);
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![bad_era_turn],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        });
        assert_eq!(res, Err(SpineError::EraMismatch { turn_idx: 0, expected: era0, got: era0.wrapping_add(1) }));
        assert_eq!(host.state(), &snap);

        // 2. Wrong anchor root rejected atomically.
        let mut bad_anchor_p = good_p.clone();
        bad_anchor_p.anchor_tct_root[0] ^= 1;
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![TurnEnvelope {
                proof: TurnProof::ConservationK4(Box::new(bad_anchor_p)),
                ..good_turn.clone()
            }],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        });
        assert_eq!(res, Err(SpineError::AnchorMismatch { turn_idx: 0 }));
        assert_eq!(host.state(), &snap);

        // 3. Underpaid fee rejected atomically.
        let mut bad_fee_p = good_p.clone();
        bad_fee_p.fee = fee0 - 1;
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![TurnEnvelope {
                proof: TurnProof::ConservationK4(Box::new(bad_fee_p)),
                ..good_turn.clone()
            }],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        });
        assert_eq!(res, Err(SpineError::FeeMismatch { turn_idx: 0, expected: fee0, got: fee0 - 1 }));
        assert_eq!(host.state(), &snap);

        // 4. Tampered ZkSlab proof rejected atomically.
        let mut bad_zk_p = good_p;
        bad_zk_p.wiring_proof.tamper_for_test(|inner, _, _, _| inner.parts[0].value ^= dsig_binfield::BinExt::ONE);
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![TurnEnvelope {
                proof: TurnProof::ConservationK4(Box::new(bad_zk_p)),
                ..good_turn.clone()
            }],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        });
        assert!(matches!(res, Err(SpineError::TurnProofRejected { turn_idx: 0, .. })));
        assert_eq!(host.state(), &snap);

        // 5. Unauthorized mint on PermutedConservationK4 rejected atomically.
        let perm_legs = [
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 50, is_output: false },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 40, is_output: true },
            PermutedRawLeg { asset: 5, amount: 20, is_output: false },
            PermutedRawLeg { asset: 5, amount: 20, is_output: true },
            PermutedRawLeg { asset: 7, amount: 0, is_output: false },
            PermutedRawLeg { asset: 7, amount: 0, is_output: true },
            PermutedRawLeg { asset: 8, amount: 0, is_output: false },
            PermutedRawLeg { asset: 8, amount: 0, is_output: true },
        ];
        let mint_p = prove_permuted_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            [NATIVE_ASSET, 1, fee0 + 1],
            perm_legs,
            params.zk_profile,
            [0x63; 32],
        )
        .unwrap();
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![TurnEnvelope {
                proof: TurnProof::PermutedConservationK4(Box::new(mint_p)),
                ..good_turn.clone()
            }],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        });
        assert_eq!(res, Err(SpineError::UnauthorizedMint { turn_idx: 0 }));
        assert_eq!(host.state(), &snap);

        // 6. A detached PoUW ticket is rejected by sigma binding after the honest ledger content
        //    itself validates; it cannot be re-attached to this turn list.
        let res = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![good_turn.clone()],
            nft_proof: slab_nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: detached_dpwt,
            now_ms: 2_000,
        });
        assert_eq!(res, Err(chain_refused("unbound")));
        assert_eq!(host.state(), &snap);

        // 7. Honest turn with full `dsig-slab` SortedGapNft `SlabProof` succeeds!
        let applied = host
            .apply_checkpoint_block(&CheckpointBlock {
                turns: vec![good_turn],
                nft_proof: slab_nft_proof,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt,
                now_ms: 2_000,
            })
            .expect("full ZkSlab conservation + dsig-slab SortedGapNft SlabProof block must succeed");
        assert_eq!(applied.height, 1);
        assert_eq!(applied.nullifiers_inserted, 2);
        assert!(host.nft_tree().contains_nullifier(&nfs[0]));
        assert!(host.nft_tree().contains_nullifier(&nfs[1]));
    }

    /// A genesis host over the shared fixture, with the bucket's fee, anchor and era tag.
    fn genesis_host(fx: &DpwtFixture, policy: SpineProofPolicy) -> LayerlessSpineHost<MacKeyring, TestFloor> {
        let params = make_spine_params();
        let (bushel_host, _keyring) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        LayerlessSpineHost::new(fx.chain_id, params, fx.registry.root(), u64::MAX / 2, 1_000, asert, workers, bushel_host)
            .unwrap()
            .with_proof_policy(policy)
    }

    /// The legs of a turn that moves `40 + fee` of the native asset in and `40` out, burning `fee`.
    fn burning_legs(fee: u64) -> [PermutedRawLeg; 8] {
        [
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 40 + fee, is_output: false },
            PermutedRawLeg { asset: NATIVE_ASSET, amount: 40, is_output: true },
            PermutedRawLeg { asset: 5, amount: 20, is_output: false },
            PermutedRawLeg { asset: 5, amount: 20, is_output: true },
            PermutedRawLeg { asset: 7, amount: 0, is_output: false },
            PermutedRawLeg { asset: 7, amount: 0, is_output: true },
            PermutedRawLeg { asset: 8, amount: 0, is_output: false },
            PermutedRawLeg { asset: 8, amount: 0, is_output: true },
        ]
    }

    /// Three unsorted conservation turns of one block under one hash-based commitment and one
    /// opening. The block is refused without the shared proof, with a proof of fewer turns and
    /// with the turns in another order; accepted, its certificate names no lattice turn.
    #[test]
    fn pure_hash_block_batch_verifies_three_turns_under_one_opening() {
        let fx = make_dpwt_fixture(0x9A7C_4001);
        let mut host = genesis_host(&fx, SpineProofPolicy::PureHashOnly);
        let params = *host.params();
        let (anchor0, era0, fee0) = (pinned(host.state()).0, era_tag(host.state()), host.current_fee(EnvelopeBucket::Small));
        let io: Vec<(Vec<Digest50>, Vec<Digest50>)> = (0u8..3)
            .map(|j| (vec![fresh_nf(100 + 4 * j), fresh_nf(101 + 4 * j)], vec![fresh_nf(102 + 4 * j), fresh_nf(103 + 4 * j)]))
            .collect();
        let members: Vec<PermutedBatchMember<'_>> = io
            .iter()
            .map(|(nfs, cms)| PermutedBatchMember {
                anchor_tct_root: anchor0,
                era_idx: era0,
                bucket: EnvelopeBucket::Small,
                nfs,
                cms,
                expiry_era: None,
                target: [NATIVE_ASSET, 0, fee0],
                unsorted_legs: burning_legs(fee0),
            })
            .collect();
        let envelope = |m: &PermutedBatchMember<'_>| TurnEnvelope {
            nfs: m.nfs.to_vec(),
            cms: m.cms.to_vec(),
            era_idx: m.era_idx,
            bucket: m.bucket,
            expiry_era: m.expiry_era,
            proof: TurnProof::PureHashSlabBatch(Box::new(m.claim())),
        };
        let turns: Vec<TurnEnvelope> = members.iter().map(envelope).collect();
        let batch =
            prove_permuted_conservation_k4_batch(&members, params.zk_profile, [0x71; 32]).unwrap();
        assert_eq!(batch.members.len(), 3);

        let nft_proof = host.prepare_nft_witness(&turns).unwrap();
        let content = content_commitment_for_candidate(&host, &turns, &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 200, 1_500, &content);
        let block = |turns: Vec<TurnEnvelope>| CheckpointBlock {
            turns,
            nft_proof: nft_proof.clone(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt.clone(),
            now_ms: 2_000,
        };
        let snap = host.state().clone();
        let rejected = |r: Result<AppliedCheckpoint, SpineError>| matches!(r, Err(SpineError::PureHashBatchRejected(_)));

        // No shared proof; a proof of two of the three turns; the turns in another order.
        assert!(rejected(host.apply_checkpoint_block(&block(turns.clone()))));
        let two = prove_permuted_conservation_k4_batch(&members[..2], params.zk_profile, [0x72; 32])
            .unwrap();
        assert!(rejected(host.apply_checkpoint_block_batched(&block(turns.clone()), &two)));
        let reordered = vec![turns[1].clone(), turns[0].clone(), turns[2].clone()];
        assert!(rejected(host.apply_checkpoint_block_batched(&block(reordered), &batch)));
        // A turn that mints is refused on its public statement before any proof is looked at.
        let mut minting = turns.clone();
        minting[1].proof = TurnProof::PureHashSlabBatch(Box::new(PermutedConservationK4Claim {
            target: [NATIVE_ASSET, 1, fee0],
            ..members[1].claim()
        }));
        assert_eq!(
            host.apply_checkpoint_block_batched(&block(minting), &batch),
            Err(SpineError::UnauthorizedMint { turn_idx: 1 })
        );
        assert_eq!(host.state(), &snap);

        let applied = host.apply_checkpoint_block_batched(&block(turns), &batch).unwrap();
        assert_eq!((applied.turns_verified, applied.nullifiers_inserted), (3, 6));
        assert_eq!((applied.proofs.turns, applied.proofs.batched_turns), (3, 3));
        assert!(applied.proofs.is_pure_hash());
        assert!(host.lattice_exposure().is_empty());
    }

    /// Two direct settlement RPCs add five Bushel entries outside the next block.
    /// A peer replaying just the block agrees on its tip but can accept a spent input.
    #[test]
    fn standard128_checkpoint_omits_prior_bushel_receipts() {
        use crate::co_receipt::{assemble_batch_co_receipts, assemble_co_receipt_turn, four_party_ring_edges};
        use crate::spined::{SpinedGenesis, SpinedGenesisWorker};

        let fx = make_dpwt_fixture(0xBA7C_0501);
        let mut genesis = SpinedGenesis::new(fx.chain_id, ADMIN);
        genesis.weight_registry_root = fx.registry.root();
        genesis.genesis_workers.push(SpinedGenesisWorker {
            miner_pk: fx.pk_gen,
            mldsa44_pk: fx.pq_gen.0.clone(),
            bond: 200,
        });
        genesis.min_bond = 100;
        genesis.genesis_time_ms = 1_000;
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        genesis.native_asset = NATIVE_ASSET;
        let mut warm = genesis.build_host().unwrap();
        let mut block_only = genesis.build_host().unwrap();
        let params = genesis.spine_params();
        assert_eq!(params.zk_profile, BinZkProfile::Standard128);
        let anchor = pinned(warm.state()).0;
        let era = era_tag(warm.state());

        let (mut singles, _) = four_party_ring_edges(
            1, Some(2), params.zk_profile, |i| fresh_nf(20 + i),
        );
        let edge = singles.remove(0);
        let single_turn: TurnEnvelope = assemble_co_receipt_turn(
            edge.co_receipt, edge.fill, anchor, era, NATIVE_ASSET, 0, 50, [0x51; 32],
        ).unwrap();
        let TurnProof::CoReceipt(single) = single_turn.proof else { panic!("expected single receipt") };
        let (edges, clearing) = four_party_ring_edges(
            TAB_BUSHEL, None, params.zk_profile, |i| fresh_nf(60 + i),
        );
        let ring_turn: TurnEnvelope = assemble_batch_co_receipts(
            edges, clearing, anchor, era, NATIVE_ASSET, 0, [0x52; 32],
        ).unwrap();
        let TurnProof::BatchCoReceipt(ring) = ring_turn.proof else { panic!("expected ring receipt") };
        let bushel = warm.bushel_host_mut();
        assert!(bushel.accept_co_receipt(&single).unwrap().accepted().is_some());
        assert!(bushel.accept_batch_co_receipt(&ring).unwrap().accepted().is_some());
        assert_eq!(bushel.log().len(), 5);
        let head = bushel.log_head();
        assert_eq!(warm.state(), block_only.state());

        // An unrelated, nonempty block with a real shared opening and content-bound work.
        let fee = warm.current_fee(EnvelopeBucket::Small);
        let members = [PermutedBatchMember {
            anchor_tct_root: anchor,
            era_idx: era,
            bucket: EnvelopeBucket::Small,
            nfs: &[fresh_nf(100), fresh_nf(101)],
            cms: &[fresh_nf(102), fresh_nf(103)],
            expiry_era: None,
            target: [NATIVE_ASSET, 0, fee],
            unsorted_legs: burning_legs(fee),
        }];
        let proof = prove_permuted_conservation_k4_batch(
            &members, params.zk_profile, [0x53; 32],
        ).unwrap();
        let turns = vec![TurnEnvelope {
            nfs: members[0].nfs.to_vec(),
            cms: members[0].cms.to_vec(),
            era_idx: era,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::PureHashSlabBatch(Box::new(members[0].claim())),
        }];
        let content = content_commitment_for_candidate(&warm, &turns, &[]);
        let block = CheckpointBlock {
            nft_proof: warm.prepare_nft_witness(&turns).unwrap(),
            turns,
            mortal_proofs: vec![],
            ephemeral_links: vec![],
            dpwt: mine_content_bound_useful_dpwt(
                &fx, warm.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 101, 1_500, &content,
            ),
            now_ms: 2_000,
        };
        let applied = warm.apply_checkpoint_block_batched(&block, &proof).unwrap();
        assert_eq!(applied.nullifiers_inserted, 2);
        assert_eq!(block_only.apply_checkpoint_block_batched(&block, &proof).unwrap(), applied);
        assert_eq!(warm.state(), block_only.state());
        assert_eq!(warm.sheetpan_cursor(), block_only.sheetpan_cursor());
        assert_eq!(warm.bushel_host().log_head(), head);
        assert!(block_only.bushel_host().log().is_empty());
        assert_ne!(block_only.bushel_host().log_head(), head);
        for nf in single.nfs().into_iter().chain(ring.nfs()) {
            assert!(warm.bushel_host().co_receipt_nullifier_consumed(&nf));
            assert!(!block_only.bushel_host().co_receipt_nullifier_consumed(&nf));
        }
        eprintln!(
            "Standard128 RPC request bytes: single={} ring={} batched_block={}",
            1 + single.to_wire_bytes().len(),
            1 + ring.to_wire_bytes().len(),
            10 + block.to_wire_bytes().len() + proof.to_wire_bytes().len(),
        );
        assert!(warm.bushel_host_mut().accept_co_receipt(&single).is_err());
        assert_eq!(warm.bushel_host().log_head(), head);
        assert!(block_only.bushel_host_mut().accept_co_receipt(&single).unwrap().accepted().is_some());
    }

    /// The compressed `SLBZ` v2 form of a turn is refused by a host that takes hash-based proofs
    /// only. A host that takes it as transport lists the turn as lattice-anchored until a
    /// hash-based proof of the same statement replaces it.
    #[test]
    fn slbz_transport_turn_is_refused_under_pure_hash_policy_and_reanchored_by_a_hash_proof() {
        let fx = make_dpwt_fixture(0x9A7C_4002);
        let tier = SecurityTier::Everyday80;
        let mut strict = genesis_host(&fx, SpineProofPolicy::PureHashOnly);
        let mut relay = genesis_host(&fx, SpineProofPolicy::AllowLatticeTransport { tier });
        let params = *strict.params();
        let (anchor0, era0, fee0) =
            (pinned(strict.state()).0, era_tag(strict.state()), strict.current_fee(EnvelopeBucket::Small));
        let (nfs, cms) = (vec![fresh_nf(120), fresh_nf(121)], vec![fresh_nf(122), fresh_nf(123)]);
        let target = [NATIVE_ASSET, 0, fee0];
        let slbz = prove_permuted_conservation_k4_slbz_v2(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            target,
            burning_legs(fee0),
            tier,
            [0x73; 32],
        )
        .unwrap();
        let turn = TurnEnvelope {
            nfs: nfs.clone(),
            cms: cms.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::PermutedConservationK4Slbz(Box::new(slbz)),
        };
        let content = content_commitment_for_candidate(&strict, std::slice::from_ref(&turn), &[]);
        let block = CheckpointBlock {
            turns: vec![turn.clone()],
            nft_proof: strict.prepare_nft_witness(std::slice::from_ref(&turn)).unwrap(),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: mine_content_bound_useful_dpwt(&fx, strict.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 200, 1_500, &content),
            now_ms: 2_000,
        };

        let snap = strict.state().clone();
        assert_eq!(strict.apply_checkpoint_block(&block), Err(SpineError::LatticeProofRefused { turn_idx: 0 }));
        assert_eq!(strict.state(), &snap);

        let applied = relay.apply_checkpoint_block(&block).unwrap();
        assert_eq!(applied.proofs.lattice_turns, vec![0]);
        assert!(!applied.proofs.is_pure_hash());
        assert_eq!(relay.lattice_exposure().keys().copied().collect::<Vec<_>>(), vec![(1, 0)]);

        // The turn's author proves the same statement with hashes alone.
        let member = PermutedBatchMember {
            anchor_tct_root: anchor0,
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            nfs: &nfs,
            cms: &cms,
            expiry_era: None,
            target,
            unsorted_legs: burning_legs(fee0),
        };
        let other = PermutedBatchMember { cms: &nfs, ..member };
        let wrong = prove_permuted_conservation_k4_batch(&[other], params.zk_profile, [0x74; 32]).unwrap();
        assert!(matches!(relay.reanchor_pure_hash(&[(1, 0)], &wrong), Err(SpineError::PureHashBatchRejected(_))));
        let hash = prove_permuted_conservation_k4_batch(&[member], params.zk_profile, [0x75; 32]).unwrap();
        assert_eq!(
            relay.reanchor_pure_hash(&[(1, 0), (1, 0)], &hash),
            Err(SpineError::NotLatticeAnchored { height: 1, turn_idx: 0 })
        );
        assert_eq!(relay.lattice_exposure().len(), 1);
        relay.reanchor_pure_hash(&[(1, 0)], &hash).unwrap();
        assert!(relay.lattice_exposure().is_empty());
        assert_eq!(
            relay.reanchor_pure_hash(&[(1, 0)], &hash),
            Err(SpineError::NotLatticeAnchored { height: 1, turn_idx: 0 })
        );
    }

    #[test]
    fn layerless_spine_dual_host_asert_fork_choice_rejects_longer_timestamp_jump_fork() {
        let fx = make_dpwt_fixture(0x1357_9BDF);
        let mut params = make_spine_params();
        params.era_len = 16;
        let (bushel_host, _) = make_bushel_host_with_tab();

        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();

        // Target spacing 1_000 ms, halflife 1_500 ms -> +4_500 ms drift relaxes target by 8x!
        let asert = ChainRules::new(1_000, 1_500, 1, u64::MAX);
        let initial_target = u64::MAX / 4;
        let mut base_host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            initial_target,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        // Shared genesis checkpoint block at height 0 -> 1, t = 1_000 ms.
        let empty = content_commitment_for_candidate(&base_host, &[], &[]);
        let b0 = mine_content_bound_useful_dpwt(&fx, base_host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 1, 1_000, &empty);
        base_host
            .apply_checkpoint_block(&CheckpointBlock {
                turns: Vec::new(),
                nft_proof: NftBatchProof::Empty,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: b0,
                now_ms: 2_000,
            })
            .unwrap();

        let mut honest = base_host.clone();
        let mut attacker = base_host;

        // Honest fork mines 3 on-schedule / slightly-fast blocks (`height = 4`, tighter ASERT target).
        for (i, ts) in [1_500u64, 2_000, 2_500].into_iter().enumerate() {
            let empty = content_commitment_for_candidate(&honest, &[], &[]);
            let dpwt = mine_content_bound_useful_dpwt(
                &fx,
                honest.chain(),
                &fx.sk_gen,
                fx.pk_gen,
                fx.id_gen,
                10 + i as u64,
                ts,
                &empty,
            );
            honest
                .apply_checkpoint_block_at(
                    &CheckpointBlock {
                        turns: Vec::new(),
                        nft_proof: NftBatchProof::Empty,
                        mortal_proofs: Vec::new(),
                        ephemeral_links: Vec::new(),
                        dpwt,
                        now_ms: ts + 1_000,
                    },
                    ts + 1_000,
                )
                .unwrap();
        }

        // Attacker fork accelerates timestamps by +5_500 ms per block (within 6*spacing drift bound),
        // relaxing ASERT target all the way to `u64::MAX` and producing 5 blocks (`height = 6 > 4`)!
        let mut att_t = 1_000u64;
        for i in 0..5u64 {
            att_t += 5_500;
            let empty = content_commitment_for_candidate(&attacker, &[], &[]);
            let dpwt = mine_content_bound_useful_dpwt(
                &fx,
                attacker.chain(),
                &fx.sk_gen,
                fx.pk_gen,
                fx.id_gen,
                50 + i,
                att_t,
                &empty,
            );
            attacker
                .apply_checkpoint_block_at(
                    &CheckpointBlock {
                        turns: Vec::new(),
                        nft_proof: NftBatchProof::Empty,
                        mortal_proofs: Vec::new(),
                        ephemeral_links: Vec::new(),
                        dpwt,
                        now_ms: att_t + 1_000,
                    },
                    att_t + 1_000,
                )
                .unwrap();
        }

        assert_eq!(honest.state().height, 4);
        assert_eq!(attacker.state().height, 6);
        assert!(
            attacker.state().height > honest.state().height,
            "attacker fork must have strictly higher block count"
        );
        assert!(
            honest.state().cum_work > attacker.state().cum_work,
            "honest fork must have strictly higher ASERT cum_work ({} vs {})",
            honest.state().cum_work,
            attacker.state().cum_work
        );
        assert!(attacker.prefers_fork(&honest), "prefers_fork must switch from longer low-work fork to honest fork");
        assert!(!honest.prefers_fork(&attacker), "prefers_fork must reject longer timestamp-jumped fork");
    }

    /// Three nodes from one genesis, each a [`crate::spine_forks::ForkTracker`] with its own
    /// bonded miner. Apart, nodes 0 and 1 each mine height 0 and node 1 extends its own block;
    /// then every node takes every block in its own order. All three end on the same tip, the
    /// chain with the most cumulative work, and node 0 moved off its own branch exactly once.
    /// Node 2 then mines on that tip and the others extend.
    #[test]
    fn three_nodes_agree_on_the_heaviest_chain_by_cumulative_work() {
        use crate::spine_forks::{ForkError, ForkOutcome, ForkTracker, Produced};
        type Node = ForkTracker<MacKeyring, TestFloor>;
        type Made = Produced<<MacKeyring as CallAuthenticator>::Folded>;

        let fx = make_dpwt_fixture(0x3C4A_1E55);
        let sk_third = Ed448SigningKey::from_seed([0x33; SECRET_KEY_LEN]);
        let pk_third = *sk_third.verifying_key().as_bytes();
        let pq_third = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x33; 32]);
        let params = make_spine_params();
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        workers.register_genesis_worker(fx.pk_eph, &fx.pq_eph.0, 200).unwrap();
        workers.register_genesis_worker(pk_third, &pq_third.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let genesis =
            LayerlessSpineHost::new(fx.chain_id, params, fx.registry.root(), u64::MAX / 2, 1_000, asert, workers, bushel_host)
                .unwrap();
        let producers = [
            fixture_producer(&fx, &fx.sk_gen, &fx.pk_gen),
            fixture_producer(&fx, &fx.sk_eph, &fx.pk_eph),
            LpnProducer {
                chain_id: &fx.chain_id,
                ed448_sk: &sk_third,
                mldsa44_sk: &pq_third.1,
                mldsa44_pk: &pq_third.0,
                job: &fx.job,
                weight: &fx.ptq,
                weight_i8: &fx.iw.w,
                tree: &fx.wtree,
                registry_proof: &fx.w_proof,
            },
        ];
        let mut nodes: Vec<Node> = (0..3).map(|_| ForkTracker::new(genesis.clone(), 8)).collect();
        let produce = |node: &mut Node, who: usize, job_id: u64, t: u64| -> Made {
            node.produce_at(&producers[who], job_id, t, t + 500, Vec::new(), NftBatchProof::Empty, Vec::new(), Vec::new(), None)
                .expect("an empty block with a useful ticket")
        };
        let deliver = |node: &mut Node, made: &Made, now: u64| {
            node.accept_block_at(&made.parent, &made.block, None, now).map(|(_, outcome)| outcome)
        };

        // Apart.
        let a1 = produce(&mut nodes[0], 0, 1, 1_200);
        let b1 = produce(&mut nodes[1], 1, 2, 1_400);
        let b2 = produce(&mut nodes[1], 1, 3, 2_400);
        for made in [&a1, &b1, &b2] {
            assert_eq!(made.outcome, ForkOutcome::Extended);
        }
        assert_eq!(b2.parent, b1.applied.tip_hash);
        assert_eq!(a1.applied.cum_work, b1.applied.cum_work, "same target, same work at height 0");
        assert!(b2.applied.cum_work > a1.applied.cum_work);
        assert!(matches!(deliver(&mut nodes[2], &b2, 3_000), Err(ForkError::UnknownParent)));

        // Together, each node in its own order.
        let moved: Vec<ForkOutcome> = [&b1, &b2].into_iter().map(|m| deliver(&mut nodes[0], m, 3_000).unwrap()).collect();
        deliver(&mut nodes[1], &a1, 3_000).unwrap();
        for made in [&b1, &a1, &b2] {
            deliver(&mut nodes[2], made, 3_000).unwrap();
        }
        assert!(matches!(deliver(&mut nodes[2], &a1, 3_000), Err(ForkError::Duplicate)));
        assert_eq!(moved.iter().filter(|o| matches!(o, ForkOutcome::Reorg { depth: 1, .. })).count(), 1);
        for node in &nodes {
            assert_eq!(node.best_tip(), b2.applied.tip_hash);
            assert_eq!(node.best().state().cum_work, b2.applied.cum_work);
            assert_eq!(node.best().state().height, 2);
        }

        // Node 2 mines on the agreed tip; the others extend.
        let c3 = produce(&mut nodes[2], 2, 4, 3_400);
        assert_eq!((c3.parent, &c3.outcome), (b2.applied.tip_hash, &ForkOutcome::Extended));
        for node in nodes.iter_mut().take(2) {
            assert_eq!(deliver(node, &c3, 4_000).unwrap(), ForkOutcome::Extended);
        }
        for node in &nodes {
            assert_eq!(node.best_tip(), c3.applied.tip_hash);
            assert_eq!(node.best().state().cum_work, c3.applied.cum_work);
        }
    }

    #[test]
    fn permuted_conservation_k4_slbz_v2_prove_verify_and_measure() {
        use std::time::Instant;
        let anchor = [0x33u8; DIGEST_BYTES];
        let nfs = [[0x11u8; DIGEST_BYTES], [0x12u8; DIGEST_BYTES]];
        let cms = [[0x21u8; DIGEST_BYTES], [0x22u8; DIGEST_BYTES]];
        let target = [7u64, 0, 50]; // asset 7: mint=0, burn=50 (fee)
        // Unsorted 8 legs: asset 7 has inputs 30+70=100, outputs 20+30=50 -> net burn 50;
        // asset 99 has inputs 40+60=100, outputs 55+45=100 -> balanced.
        let unsorted = [
            PermutedRawLeg { asset: 99, amount: 40, is_output: false },
            PermutedRawLeg { asset: 7, amount: 20, is_output: true },
            PermutedRawLeg { asset: 7, amount: 30, is_output: false },
            PermutedRawLeg { asset: 99, amount: 55, is_output: true },
            PermutedRawLeg { asset: 7, amount: 70, is_output: false },
            PermutedRawLeg { asset: 99, amount: 60, is_output: false },
            PermutedRawLeg { asset: 7, amount: 30, is_output: true },
            PermutedRawLeg { asset: 99, amount: 45, is_output: true },
        ];
        let tier = SecurityTier::Everyday80;
        let circuit = pinned_permuted_conservation_k4_circuit().unwrap();
        let pub_io = PermutedConservationK4Proof::pub_io(target, &unsorted);
        let params = dsig_compress::slab_circuit_slbz_params(circuit, &pub_io, tier).unwrap();

        let t0 = Instant::now();
        let proof = prove_permuted_conservation_k4_slbz_v2(
            anchor,
            1,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            target,
            unsorted,
            tier,
            [0x67; 32],
        )
        .unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        verify_permuted_conservation_k4_slbz_v2(&proof, 1, EnvelopeBucket::Small, &nfs, &cms, None, tier).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let sizes = proof.slab_proof.bytes(&params);
        eprintln!(
            "permuted_conservation_k4 SLBZ v2 [Everyday80]: bit_vars={} cop_bits={} | total={} B ({:.2} KiB) | \
             wire={} B ({:.2} KiB) | slbz_opening={} B ({:.2} KiB) | prove={:.1} ms verify={:.1} ms",
            params.bit_vars,
            params.shape.cop_bits_len,
            sizes.total(),
            sizes.total() as f64 / 1024.0,
            sizes.wire_total,
            sizes.wire_total as f64 / 1024.0,
            sizes.slbz_opening,
            sizes.slbz_opening as f64 / 1024.0,
            prove_ms,
            verify_ms,
        );
        assert!(verify_permuted_conservation_k4_slbz_v2(&proof, 2, EnvelopeBucket::Small, &nfs, &cms, None, tier).is_err());
    }

    #[test]
    fn mortal_nullifier_ring_blocks_double_spend_and_evicts_expired_buckets_to_zero_bytes() {
        let fx = make_dpwt_fixture(0xA11C_E001);
        let mut params = make_spine_params();
        params.era_len = 1; // every block advances era by 1 for crisp era-eviction testing
        params.mortal_window_eras = 4;
        params.mortal_bucket_stride = 2;
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);

        // 1a. Unaligned mortal turn (`expiry_era = 3`, not divisible by stride 2) MUST be rejected!
        let unaligned_nfs = vec![fresh_nf(86), fresh_nf(87)];
        let unaligned_cms = vec![fresh_nf(88), fresh_nf(89)];
        let legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 40, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 30, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 30, is_output: true, same_next: false },
        ];
        let unaligned_p = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &unaligned_nfs,
            &unaligned_cms,
            Some(3),
            NATIVE_ASSET,
            fee0,
            legs,
            params.zk_profile,
            [0x70; 32],
        )
        .unwrap();
        let unaligned_turn = TurnEnvelope {
            nfs: unaligned_nfs,
            cms: unaligned_cms,
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(3),
            proof: TurnProof::ConservationK4(Box::new(unaligned_p)),
        };
        let dpwt_try0 = mine_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 299, 1_500);
        assert_eq!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![unaligned_turn],
                nft_proof: NftBatchProof::Empty,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt_try0,
                now_ms: 2_000,
            }),
            Err(SpineError::MortalWindowViolation {
                turn_idx: 0,
                expiry_era: 3,
                current_era: 1,
                max_window: 4,
                bucket_stride: 2,
            })
        );

        // 1b. Over-window aligned mortal turn (`expiry_era = 6 > 1 + 4`) MUST be rejected!
        let bad_nfs = vec![fresh_nf(90), fresh_nf(91)];
        let bad_cms = vec![fresh_nf(92), fresh_nf(93)];
        let far_p = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &bad_nfs,
            &bad_cms,
            Some(6),
            NATIVE_ASSET,
            fee0,
            legs,
            params.zk_profile,
            [0x71; 32],
        )
        .unwrap();
        let far_turn = TurnEnvelope {
            nfs: bad_nfs,
            cms: bad_cms,
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(6),
            proof: TurnProof::ConservationK4(Box::new(far_p)),
        };
        let dpwt_try = mine_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 300, 1_500);
        assert_eq!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![far_turn],
                nft_proof: NftBatchProof::Empty,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt_try,
                now_ms: 2_000,
            }),
            Err(SpineError::MortalWindowViolation {
                turn_idx: 0,
                expiry_era: 6,
                current_era: 1,
                max_window: 4,
                bucket_stride: 2,
            })
        );

        // 2. Live mortal turn (`expiry_era = Some(2)` submitted at era 1) routes into bucket 2
        //    WITHOUT touching the eternal `SortedGapTree`!
        let m_nfs = vec![fresh_nf(100), fresh_nf(101)];
        let m_cms = vec![fresh_nf(102), fresh_nf(103)];
        let m_p = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &m_nfs,
            &m_cms,
            Some(2),
            NATIVE_ASSET,
            fee0,
            legs,
            params.zk_profile,
            [0x72; 32],
        )
        .unwrap();
        let m_turn = TurnEnvelope {
            nfs: m_nfs.clone(),
            cms: m_cms.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(2),
            proof: TurnProof::ConservationK4(Box::new(m_p)),
        };
        let (et_proof, m_proofs) = host.prepare_block_nullifier_proofs(&[m_turn.clone()], &[]).unwrap();
        assert_eq!(et_proof, NftBatchProof::Empty);
        assert_eq!(m_proofs.len(), 1);
        let eternal_root_before = host.state().nft_root;
        let content0 = content_commitment_for_candidate(&host, &[m_turn.clone()], &[]);
        let dpwt0 = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 301, 1_500, &content0);
        // Drift S-2 (`panzk/docs/DRIFT_LEDGER.md`): a batch for a bucket no turn touches, even an
        // `Empty` one in the live window, is refused and the host does not move.
        let mut padded = m_proofs.clone();
        padded.push(MortalBucketBatchProof { expiry_era: 4, nft_proof: NftBatchProof::Empty });
        let ring_before = host.state().mortal_ring.clone();
        assert!(matches!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![m_turn.clone()],
                nft_proof: et_proof.clone(),
                mortal_proofs: padded,
                ephemeral_links: Vec::new(),
                dpwt: dpwt0.clone(),
                now_ms: 2_000,
            }),
            Err(SpineError::MortalBucketRejected(_))
        ));
        assert_eq!(host.state().mortal_ring, ring_before);
        let app0 = host
            .apply_checkpoint_block(&CheckpointBlock {
                turns: vec![m_turn],
                nft_proof: et_proof,
                mortal_proofs: m_proofs,
                ephemeral_links: Vec::new(),
                dpwt: dpwt0,
                now_ms: 2_000,
            })
            .expect("mortal turn in live window must succeed");
        assert_eq!(app0.era, 2);
        assert_eq!(app0.nullifiers_inserted, 0, "mortal turn must not touch eternal SortedGapNft");
        assert_eq!(app0.mortal_nullifiers_inserted, 2);
        assert_eq!(app0.evicted_mortal_buckets, 0, "bucket 2 is still live at era 2");
        assert_eq!(host.state().nft_root, eternal_root_before);
        assert!(!host.nft_tree().contains_nullifier(&m_nfs[0]));
        assert!(host.nullifier_validator().contains_mortal_nullifier(2, &m_nfs[0]));
        assert!(host.nullifier_validator().bytes_for_expiry(2) > 0);

        // 3. Double-spending `m_nfs[0]` while bucket 2 is still live at era 2 MUST be rejected!
        let anchor1 = pinned(host.state()).0;
        let era1 = era_tag(host.state());
        let fee1 = host.current_fee(EnvelopeBucket::Small);
        let dup_legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50 - fee1, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 10, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 10, is_output: true, same_next: false },
        ];
        let dup_m_nfs = vec![m_nfs[0], fresh_nf(104)];
        let dup_m_cms = vec![fresh_nf(105), fresh_nf(106)];
        let dup_m_p = prove_conservation_k4_proof(
            anchor1,
            era1,
            EnvelopeBucket::Small,
            &dup_m_nfs,
            &dup_m_cms,
            Some(2),
            NATIVE_ASSET,
            fee1,
            dup_legs,
            params.zk_profile,
            [0x73; 32],
        )
        .unwrap();
        let dup_m_turn = TurnEnvelope {
            nfs: dup_m_nfs,
            cms: dup_m_cms,
            era_idx: era1,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(2),
            proof: TurnProof::ConservationK4(Box::new(dup_m_p)),
        };
        assert_eq!(
            host.prepare_block_nullifier_proofs(&[dup_m_turn], &[]),
            Err(SpineError::NftError(GapNftError::AlreadySpent))
        );

        // 4. Advance era 2 -> 3: bucket 2 is evicted down to ZERO bytes!
        let content1 = content_commitment_for_candidate(&host, &[], &[]);
        let dpwt1 = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 302, 2_500, &content1);
        let app1 = host
            .apply_checkpoint_block(&CheckpointBlock {
                turns: Vec::new(),
                nft_proof: NftBatchProof::Empty,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt1,
                now_ms: 3_000,
            })
            .expect("empty block advancing era 2 -> 3");
        assert_eq!(app1.era, 3);
        assert_eq!(app1.evicted_mortal_buckets, 1);
        assert_eq!(host.nullifier_validator().bytes_for_expiry(2), 0, "expired bucket 2 must occupy 0 bytes");
        assert_eq!(host.nullifier_validator().expired_bytes(), 0);
        assert!(host.state().mortal_ring.lookup(2).is_none());

        // 5. Attempting to replay `m_nfs[0]` with `expiry_era = Some(2)` AFTER eviction is
        //    unconditionally rejected by the era window guard (`2 < 3`)!
        let anchor2 = pinned(host.state()).0;
        let era2 = era_tag(host.state());
        let fee2 = host.current_fee(EnvelopeBucket::Small);
        let rep_legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50 - fee2, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 10, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 10, is_output: true, same_next: false },
        ];
        let rep_p = prove_conservation_k4_proof(
            anchor2,
            era2,
            EnvelopeBucket::Small,
            &m_nfs,
            &m_cms,
            Some(2),
            NATIVE_ASSET,
            fee2,
            rep_legs,
            params.zk_profile,
            [0x74; 32],
        )
        .unwrap();
        let rep_turn = TurnEnvelope {
            nfs: m_nfs,
            cms: m_cms,
            era_idx: era2,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(2),
            proof: TurnProof::ConservationK4(Box::new(rep_p)),
        };
        let dpwt2 = mine_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 303, 3_500);
        assert_eq!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![rep_turn],
                nft_proof: NftBatchProof::Empty,
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt2,
                now_ms: 4_000,
            }),
            Err(SpineError::MortalWindowViolation {
                turn_idx: 0,
                expiry_era: 2,
                current_era: 3,
                max_window: 4,
                bucket_stride: 2,
            })
        );
    }

    #[test]
    fn intra_batch_cut_elimination_chains_ephemeral_note_burns_both_fees_and_rejects_forged_cuts() {
        let fx = make_dpwt_fixture(0xC07E_1141);
        let params = make_spine_params();
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        assert_eq!(fee0, 10);

        // Turn 0 creates an ephemeral asset-9 note (`amount = 40`) in `cms[0]` and burns fee `10`.
        // Turn 1 spends that EXACT ephemeral note in `nfs[0]` inside the SAME block and burns fee `10`!
        let eph_nf = fresh_nf(120);
        let eph_salt = [0x5Cu8; 32];
        let eph_cm = ephemeral_note_cm(9, 40, &eph_nf, &eph_salt);

        let nfs0 = vec![fresh_nf(110), fresh_nf(111)];
        let cms0 = vec![eph_cm, fresh_nf(112)];
        let legs0 = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 40, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 40, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 40, is_output: true, same_next: false },
        ];
        let p0 = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs0,
            &cms0,
            None,
            NATIVE_ASSET,
            fee0,
            legs0,
            params.zk_profile,
            [0x81; 32],
        )
        .unwrap();
        let turn0 = TurnEnvelope {
            nfs: nfs0.clone(),
            cms: cms0.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(p0)),
        };

        let nfs1 = vec![eph_nf, fresh_nf(121)];
        let cms1 = vec![fresh_nf(122), fresh_nf(123)];
        let legs1 = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 30, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 20, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 40, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 40, is_output: true, same_next: false },
        ];
        let p1 = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs1,
            &cms1,
            None,
            NATIVE_ASSET,
            fee0,
            legs1,
            params.zk_profile,
            [0x82; 32],
        )
        .unwrap();
        let turn1 = TurnEnvelope {
            nfs: nfs1.clone(),
            cms: cms1.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(p1)),
        };

        let turns = vec![turn0, turn1];
        let good_link = EphemeralLink {
            producer_turn: 0,
            producer_out_slot: 0,
            consumer_turn: 1,
            consumer_in_slot: 0,
            cm: eph_cm,
            nf: eph_nf,
            asset: 9,
            amount: 40,
            salt: eph_salt,
        };

        // Negative teeth: forged cm/salt, mismatched amount, cyclic order, double-cut all rejected!
        let mut forged_salt = good_link.clone();
        forged_salt.salt[0] ^= 1;
        assert!(matches!(
            cut_eliminate_batch(&turns, &[forged_salt]),
            Err(SpineError::EphemeralCutRejected(_))
        ));

        let mut forged_amt = good_link.clone();
        forged_amt.amount = 41;
        forged_amt.cm = ephemeral_note_cm(9, 41, &eph_nf, &eph_salt);
        assert!(matches!(
            cut_eliminate_batch(&turns, &[forged_amt]),
            Err(SpineError::EphemeralCutRejected(_))
        ));

        let mut cyclic = good_link.clone();
        cyclic.producer_turn = 1;
        cyclic.consumer_turn = 0;
        assert!(matches!(
            cut_eliminate_batch(&turns, &[cyclic]),
            Err(SpineError::EphemeralCutRejected(_))
        ));

        assert!(matches!(
            cut_eliminate_batch(&turns, &[good_link.clone(), good_link.clone()]),
            Err(SpineError::EphemeralCutRejected(_))
        ));

        // Honest cut-eliminated checkpoint block applies cleanly!
        let (et_proof, m_proofs) = host
            .prepare_block_nullifier_proofs(&turns, &[good_link.clone()])
            .unwrap();
        assert!(m_proofs.is_empty());
        let content = content_commitment_for_candidate(&host, &turns, std::slice::from_ref(&good_link));
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 400, 1_500, &content);
        let app = host
            .apply_checkpoint_block(&CheckpointBlock {
                turns,
                nft_proof: et_proof,
                mortal_proofs: m_proofs,
                ephemeral_links: vec![good_link],
                dpwt,
                now_ms: 2_000,
            })
            .expect("intra-batch cut-eliminated block must apply");

        // Both turns counted (gas = 2 * 1 = target 2 -> excess 0), BOTH fees verified & burned,
        // and intermediate `(eph_cm, eph_nf)` cut from 4 -> 3 persistent I/O entries!
        assert_eq!(app.turns_verified, 2);
        assert_eq!(app.ephemeral_cuts_eliminated, 1);
        assert_eq!(app.nullifiers_inserted, 3);
        assert_eq!(app.commitments_appended, 3);
        assert_eq!(app.fee_excess, 0);
        assert!(!host.nft_tree().contains_nullifier(&eph_nf), "cut ephemeral nf must not pollute SortedGapNft");
        assert!(host.nft_tree().contains_nullifier(&nfs0[0]));
        assert!(host.nft_tree().contains_nullifier(&nfs1[1]));
    }

    #[test]
    fn layerless_spine_accepts_async_mortal_co_receipt_end_to_end() {
        use crate::co_receipt::{HolePredicate, assemble_co_receipt_turn, create_co_receipt, fill_co_receipt};
        use crate::residual_membrane::{canonical_vault_caveat_spec, capture_membrane};
        use dsig_slab::blinded_port::sample_port_salt;

        let fx = make_dpwt_fixture(0xC04E_CE17);
        let mut params = make_spine_params();
        params.era_len = 1;
        params.mortal_window_eras = 4;
        params.mortal_bucket_stride = 1;
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        let (tables, spec) = canonical_vault_caveat_spec();
        let cap_b = capture_membrane(&tables, &spec, &[0, 0x3, 100], &[1_000, 2], [1, 2, 3, 4]).unwrap();
        let mut rng = XofRng::from_seed([0x99; 32]);
        let r_port = sample_port_salt(&mut rng);

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        let pre_a = fresh_nf(140);
        let post_a = fresh_nf(141);
        let pre_b = fresh_nf(142);
        let post_b = fresh_nf(143);

        // Party A creates a mortal CoReceipt (`expiry_era = Some(1)`) without Party B's witness.
        let co = create_co_receipt(
            PAYER,
            TAB_BUSHEL,
            99,
            pre_a,
            post_a,
            75_000,
            0xA55E_0007,
            100,
            200,
            &r_port,
            cap_b.vk_residual.clone(),
            Some(cap_b.c_membrane),
            HolePredicate::default(),
            Some(1),
            params.zk_profile,
            [0x91; 32],
        )
        .unwrap();

        // Party B fills independently without Party A's witness.
        let fill = fill_co_receipt(
            &co,
            PAYEE,
            pre_b,
            post_b,
            250_000,
            0xA55E_0007,
            100,
            200,
            &r_port,
            &cap_b,
            &[100, 1, 2],
            [0x92; 32],
            [0x93; 32],
        )
        .unwrap();

        // Stateless assembler packages into a spine TurnEnvelope.
        let turn = assemble_co_receipt_turn(
            co,
            fill,
            anchor0,
            era0,
            NATIVE_ASSET,
            fee0,
            50,
            [0x94; 32],
        )
        .unwrap();

        let (et_proof, m_proofs) = host.prepare_block_nullifier_proofs(&[turn.clone()], &[]).unwrap();
        assert_eq!(et_proof, NftBatchProof::Empty);
        assert_eq!(m_proofs.len(), 1);
        let content = content_commitment_for_candidate(&host, std::slice::from_ref(&turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 500, 1_500, &content);
        let mut block = CheckpointBlock {
            turns: vec![turn],
            nft_proof: et_proof,
            mortal_proofs: m_proofs,
            ephemeral_links: Vec::new(),
            dpwt,
            now_ms: 2_000,
        };
        // Rebinding a valid receipt to any other envelope must fail before journaling.
        block.turns[0].nfs[0][0] ^= 1;
        assert!(matches!(host.apply_checkpoint_block(&block), Err(SpineError::TurnProofRejected { .. })));
        block.turns[0].nfs[0][0] ^= 1;
        host.bushel_host.set_co_receipt_anchor(Some(CoReceiptAnchorPin {
            tct_root: anchor0, era_idx: era0, native_asset: params.native_asset, expected_fee: fee0 + 1,
        }));
        assert!(matches!(host.apply_checkpoint_block(&block), Err(SpineError::BushelRejected { .. })));
        host.bushel_host.set_co_receipt_anchor(None);
        let app = host.apply_checkpoint_block(&block)
            .expect("LayerlessSpineHost must accept verified 2-party mortal CoReceipt");

        // Block advanced era 1 -> 2, so mortal bucket 1 was immediately evicted to 0 bytes!
        assert_eq!(app.turns_verified, 1);
        assert_eq!(app.nullifiers_inserted, 0);
        assert_eq!(app.mortal_nullifiers_inserted, 2);
        assert_eq!(app.evicted_mortal_buckets, 1);
        assert_eq!(app.commitments_appended, 2);
        assert_eq!(host.nullifier_validator().bytes_for_expiry(1), 0);
        assert!(host.bushel_host().verify_log());
    }

    #[test]
    fn coarse_mortal_buckets_cap_live_buckets_at_five_and_silhouette_includes_expiry_era() {
        // Default `(64, 16)`: at most `64 / 16 + 1 = 5` coarse mortal buckets can be live at once!
        assert_eq!(max_active_mortal_buckets(DEFAULT_MORTAL_WINDOW_ERAS, DEFAULT_MORTAL_BUCKET_STRIDE), 5);
        assert_eq!(align_mortal_expiry(1, 16), 16);
        assert_eq!(align_mortal_expiry(16, 16), 16);
        assert_eq!(align_mortal_expiry(17, 16), 32);

        let mut ring = MortalNullifierRing::new(16, DEFAULT_MORTAL_WINDOW_ERAS, DEFAULT_MORTAL_BUCKET_STRIDE, 4)
            .expect("valid coarse mortal ring");
        assert_eq!(ring.max_live_buckets(), 5);

        // Unaligned expiry era (e.g. 17) is unconditionally rejected!
        assert!(matches!(
            ring.insert_mortal(17, &[fresh_nf(150)]),
            Err(SpineError::MortalWindowViolation { expiry_era: 17, bucket_stride: 16, .. })
        ));

        // Populate every valid coarse bucket in `[16, 16 + 64] = {16, 32, 48, 64, 80}` (exactly 5).
        for (i, exp) in [16u64, 32, 48, 64, 80].into_iter().enumerate() {
            ring.insert_mortal(exp, &[fresh_nf(160 + i as u8)]).unwrap();
        }
        assert_eq!(ring.live_bucket_count(), 5);
        assert!(ring.live_bucket_count() as u64 <= ring.max_live_buckets());
        assert_eq!(ring.commit().buckets.len(), 5);
        // Any next aligned bucket (`96`) is outside `[16, 80]` and rejected.
        assert!(ring.insert_mortal(96, &[fresh_nf(170)]).is_err());

        // Advance to era 17 -> bucket 16 evicted (`4` live), bucket `96` still outside (`17 + 64 = 81`).
        assert_eq!(ring.advance_era(17).unwrap(), 1);
        assert_eq!(ring.live_bucket_count(), 4);
        assert!(ring.insert_mortal(96, &[fresh_nf(170)]).is_err());

        // Advance to era 32 -> bucket 96 now valid (`32 + 64 = 96`), still `<= 5` live buckets!
        ring.advance_era(32).unwrap();
        ring.insert_mortal(96, &[fresh_nf(170)]).unwrap();
        assert_eq!(ring.live_bucket_count(), 5);

        // Honest TurnEnvelope::silhouette includes `expiry_era`: eternal (`None`) vs coarse mortal
        // buckets (`Some(16)` vs `Some(32)`) are truthfully distinguished, while same-bucket turns
        // share one silhouette!
        let params = make_spine_params();
        let anchor = [0xAA; 50];
        let nfs_a = vec![fresh_nf(180), fresh_nf(181)];
        let cms_a = vec![fresh_nf(182), fresh_nf(183)];
        let legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 40, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 10, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 10, is_output: true, same_next: false },
        ];
        let mk_env = |exp: Option<u64>, seed: u8| {
            let p = prove_conservation_k4_proof(
                anchor,
                1,
                EnvelopeBucket::Small,
                &nfs_a,
                &cms_a,
                exp,
                NATIVE_ASSET,
                10,
                legs,
                params.zk_profile,
                [seed; 32],
            )
            .unwrap();
            TurnEnvelope::<core::convert::Infallible> {
                nfs: nfs_a.clone(),
                cms: cms_a.clone(),
                era_idx: 1,
                bucket: EnvelopeBucket::Small,
                expiry_era: exp,
                proof: TurnProof::ConservationK4(Box::new(p)),
            }
        };
        let t_et = mk_env(None, 1);
        let t_m16_a = mk_env(Some(16), 2);
        let t_m16_b = mk_env(Some(16), 3);
        let t_m32 = mk_env(Some(32), 4);
        assert_eq!(t_et.silhouette(), (EnvelopeBucket::Small, 2, 2, 1, None));
        assert_eq!(t_m16_a.silhouette(), t_m16_b.silhouette());
        assert_ne!(t_et.silhouette(), t_m16_a.silhouette());
        assert_ne!(t_m16_a.silhouette(), t_m32.silhouette());
    }

    #[test]
    fn layerless_spine_settles_dvch0001_payword_voucher_end_to_end() {
        use crate::bushel_host::{
            PAYWORD_PAYOUT_LEDGER, TabPaywordParams, bushel_tab_chain_id, payword_payout_message,
        };
        use dregg_tab::{CheckpointedTabPayer, TabTickVerifier};

        let fx = make_dpwt_fixture(0xDA7A_7AB1);
        let params = make_spine_params();
        let (mut bushel_host, keyring) = make_bushel_host_with_tab();

        // Pin a dregg-tab DVCH0001 24-round Keccak-256 PayWord hash chain onto Tab (TAB_BUSHEL, 1)!
        let payword_id = [0x42u8; 32];
        let allowance_id = [0x99u8; 32];
        let chain_id = bushel_tab_chain_id(TAB_BUSHEL, 1, &payword_id, &allowance_id, PAYER, PAYEE);
        let max_ticks = 20u32;
        let fee_per_tick = 15u64;
        let (mut payer, pay_root) =
            CheckpointedTabPayer::new(payword_id, allowance_id, chain_id, max_ticks, [0x33u8; 32])
                .unwrap();
        let mut pin_call = SignedCall {
            caller: PAYER,
            root: PAYER,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq: 1,
            op: HostOp::PinPayword(TabPaywordParams {
                payword_id,
                allowance_id,
                chain_id,
                pay_root,
                max_ticks,
                fee_per_tick,
                max_step_ticks: 10,
                worker: PAYEE,
            }),
            tag: Vec::new(),
        };
        pin_call.tag = keyring.tag(PAYER, &bound(&pin_call.message())).unwrap();
        assert!(bushel_host.submit(&pin_call).unwrap().accepted().is_some());

        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        // Worker aggregates 8 PayWord ticks off-chain into one 108 B DVCH0001 wire voucher
        // (`payout = 8 * 15 = 120` native units; era-pinned fee = `10` -> `110` net to worker!).
        let mut verifier = TabTickVerifier::new(
            payword_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            fee_per_tick,
            10,
        )
        .unwrap();
        for _ in 1..=8u32 {
            verifier.verify_tick(&payer.next_tick().unwrap()).unwrap();
        }
        let voucher_bytes = verifier.current_voucher().to_wire_bytes();

        // Preview BushelHost settlement to bind exact receipt nullifier & post-state commitment.
        let worker_directs = |binding: Digest50| PaywordPayout {
            binding,
            worker_tag: keyring
                .tag(PAYEE, &bound(&payword_payout_message(TAB_BUSHEL, 1, &voucher_bytes, &binding)))
                .unwrap(),
        };
        let mut preview = host.bushel_host().clone();
        let preview_sub = preview
            .settle_payword_voucher(TAB_BUSHEL, 1, &voucher_bytes, &worker_directs(PAYWORD_PAYOUT_LEDGER))
            .unwrap();
        let preview_acc = preview_sub.accepted().unwrap();

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        assert_eq!(fee0, 10);
        let nfs = vec![preview_acc.nullifier, fresh_nf(201)];
        let cms = vec![
            preview_acc.next_commit,
            digest50_tagged(b"note.cm", &[&rho_of(&nfs[0], 1), b"payword_worker_payout"]),
        ];
        let legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 120, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 110, is_output: true, same_next: false },
            ConservationK4Leg { asset: 77, amount: 0, is_output: false, same_next: true },
            ConservationK4Leg { asset: 77, amount: 0, is_output: true, same_next: false },
        ];
        let cons = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            NATIVE_ASSET,
            fee0,
            legs,
            params.zk_profile,
            [0xD1; 32],
        )
        .unwrap();
        let turn = TurnEnvelope {
            nfs: nfs.clone(),
            cms: cms.clone(),
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::PaywordTab(Box::new(PaywordTabTurnProof {
                anchor_tct_root: anchor0,
                bushel_id: TAB_BUSHEL,
                instance_id: 1,
                voucher_bytes,
                worker_tag: worker_directs(payword_turn_payout_binding(&nfs, &cms)).worker_tag,
                conservation: cons,
            })),
        };
        let (et_proof, m_proofs) = host.prepare_block_nullifier_proofs(&[turn.clone()], &[]).unwrap();
        let content = content_commitment_for_candidate(&host, std::slice::from_ref(&turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 600, 1_500, &content);

        // A carrier that swaps the payout note for its own no longer holds the worker's tag: the
        // voucher is not a bearer instrument for its payout.
        let mut stolen_turn = turn.clone();
        stolen_turn.cms[1] = digest50_tagged(b"note.cm", &[&rho_of(&nfs[0], 1), b"thief_payout"]);
        let state_before_theft = host.state().clone();
        assert!(matches!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![stolen_turn],
                nft_proof: et_proof.clone(),
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt.clone(),
                now_ms: 2_000,
            }),
            Err(SpineError::BushelRejected { turn_idx: 0, .. })
        ));
        assert_eq!(host.state(), &state_before_theft);

        // Tampered voucher byte MUST be rejected atomically!
        let mut bad_turn = turn.clone();
        if let TurnProof::PaywordTab(ref mut p) = bad_turn.proof {
            p.voucher_bytes[100] ^= 0x01;
        }
        let state_before = host.state().clone();
        assert!(matches!(
            host.apply_checkpoint_block(&CheckpointBlock {
                turns: vec![bad_turn],
                nft_proof: et_proof.clone(),
                mortal_proofs: Vec::new(),
                ephemeral_links: Vec::new(),
                dpwt: dpwt.clone(),
                now_ms: 2_000,
            }),
            Err(SpineError::BushelRejected { turn_idx: 0, .. })
        ));
        assert_eq!(host.state(), &state_before);

        // Honest 108 B DVCH0001 PayWord settlement applies cleanly on LayerlessSpineHost!
        let app = host
            .apply_checkpoint_block(&CheckpointBlock {
                turns: vec![turn],
                nft_proof: et_proof,
                mortal_proofs: m_proofs,
                ephemeral_links: Vec::new(),
                dpwt,
                now_ms: 2_000,
            })
            .expect("LayerlessSpineHost must accept verified DVCH0001 PayWord turn");
        assert_eq!(app.turns_verified, 1);
        assert_eq!(app.nullifiers_inserted, 2);
        assert_eq!(host.bushel_host().tab(TAB_BUSHEL, 1).unwrap().settled, 120);
        assert_eq!(host.bushel_host().tab_payword(TAB_BUSHEL, 1).unwrap().settled_ticks, 8);
        assert!(host.nft_tree().contains_nullifier(&nfs[0]));
        assert!(host.bushel_host().verify_log());
    }

    #[test]
    fn layerless_spine_clears_a_four_party_ring_batch_in_one_large_turn() {
        use crate::co_receipt::{assemble_batch_co_receipts, four_party_ring_edges};

        let fx = make_dpwt_fixture(0xBA7C_0004);
        let mut params = make_spine_params();
        params.native_asset = 0xA55E_0001;
        params.era_len = 1;
        params.mortal_window_eras = 4;
        params.mortal_bucket_stride = 1;
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee = host.current_fee(EnvelopeBucket::Large);
        let (edges, clearing) =
            four_party_ring_edges(TAB_BUSHEL, Some(1), params.zk_profile, |t| fresh_nf(190 + t));
        let turn = assemble_batch_co_receipts(edges, clearing, anchor0, era0, params.native_asset, fee, [0x97; 32])
            .expect("matcher assembles the four-party ring");
        assert_eq!(turn.silhouette(), (EnvelopeBucket::Large, 8, 8, era0, Some(1)));

        assert!(fee > 0);
        assert_eq!((host.total_burned_spine_fees(), host.batch_co_receipt_burned_fees()), (0, 0));
        let (et_proof, m_proofs) = host.prepare_block_nullifier_proofs(&[turn.clone()], &[]).unwrap();
        let content = content_commitment_for_candidate(&host, std::slice::from_ref(&turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 500, 1_500, &content);
        let mut block = CheckpointBlock {
            turns: vec![turn],
            nft_proof: et_proof,
            mortal_proofs: m_proofs,
            ephemeral_links: Vec::new(),
            dpwt,
            now_ms: 2_000,
        };
        // Rebinding a valid receipt to any other envelope must fail before journaling.
        block.turns[0].cms[0][0] ^= 1;
        assert!(matches!(host.apply_checkpoint_block(&block), Err(SpineError::TurnProofRejected { .. })));
        block.turns[0].cms[0][0] ^= 1;
        host.bushel_host.set_co_receipt_anchor(Some(CoReceiptAnchorPin {
            tct_root: anchor0, era_idx: era0, native_asset: params.native_asset, expected_fee: fee + 1,
        }));
        assert!(matches!(host.apply_checkpoint_block(&block), Err(SpineError::BushelRejected { .. })));
        host.bushel_host.set_co_receipt_anchor(None);
        let app = host.apply_checkpoint_block(&block)
            .expect("LayerlessSpineHost accepts the batch");
        assert_eq!(app.turns_verified, 1);
        assert_eq!(app.mortal_nullifiers_inserted, 8);
        assert_eq!(app.commitments_appended, 8);
        assert!(host.bushel_host().verify_log());
        // The batch burned the era-pinned fee on top of its balanced edges, and the ledger says so.
        assert_eq!(host.total_burned_spine_fees(), u128::from(fee));
        assert_eq!(host.batch_co_receipt_burned_fees(), u128::from(fee));
    }

    /// The host verifies every turn at its own profile. A `Standard128` host refuses a
    /// conservation turn proved at `Everyday80`, and refuses a batch whose co-receipts name
    /// `Everyday80`; neither changes its state.
    #[test]
    fn standard128_host_refuses_everyday80_turn_proofs() {
        use crate::co_receipt::{assemble_batch_co_receipts, four_party_ring_edges};

        let fx = make_dpwt_fixture(0xBA7C_0128);
        let mut params = make_spine_params();
        params.native_asset = 0xA55E_0001;
        params.era_len = 1;
        params.mortal_window_eras = 4;
        params.mortal_bucket_stride = 1;
        params.zk_profile = BinZkProfile::Standard128;
        let weak = BinZkProfile::Everyday80;
        let (bushel_host, _) = make_bushel_host_with_tab();
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);
        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            bushel_host,
        )
        .unwrap();
        let snap = host.state().clone();
        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());

        // A sorted conservation turn, honest in everything but the profile it was proved at.
        let fee = host.current_fee(EnvelopeBucket::Small);
        let nfs = vec![fresh_nf(230), fresh_nf(231)];
        let cms = vec![fresh_nf(232), fresh_nf(233)];
        let legs = [
            ConservationK4Leg { asset: 9, amount: 100, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 100, is_output: true, same_next: false },
            ConservationK4Leg { asset: params.native_asset, amount: 40 + fee, is_output: false, same_next: true },
            ConservationK4Leg { asset: params.native_asset, amount: 40, is_output: true, same_next: false },
        ];
        let proof = prove_conservation_k4_proof(
            anchor0,
            era0,
            EnvelopeBucket::Small,
            &nfs,
            &cms,
            None,
            params.native_asset,
            fee,
            legs,
            weak,
            [0x28; 32],
        )
        .unwrap();
        let turn = TurnEnvelope {
            nfs,
            cms,
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(proof)),
        };
        let (nft_proof, mortal_proofs) = host.prepare_block_nullifier_proofs(&[turn.clone()], &[]).unwrap();
        let content = content_commitment_for_candidate(&host, std::slice::from_ref(&turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 500, 1_500, &content);
        let refused = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![turn],
            nft_proof,
            mortal_proofs,
            ephemeral_links: Vec::new(),
            dpwt,
            now_ms: 2_000,
        });
        assert!(matches!(refused, Err(SpineError::TurnProofRejected { turn_idx: 0, .. })), "{refused:?}");
        assert_eq!(host.state(), &snap);

        // A four-party batch whose co-receipts name `Everyday80` as the profile to verify them at.
        let fee = host.current_fee(EnvelopeBucket::Large);
        let (edges, clearing) = four_party_ring_edges(TAB_BUSHEL, Some(1), weak, |t| fresh_nf(190 + t));
        let turn = assemble_batch_co_receipts(edges, clearing, anchor0, era0, params.native_asset, fee, [0x29; 32])
            .expect("matcher assembles the four-party ring");
        let (nft_proof, mortal_proofs) = host.prepare_block_nullifier_proofs(&[turn.clone()], &[]).unwrap();
        let content = content_commitment_for_candidate(&host, std::slice::from_ref(&turn), &[]);
        let dpwt = mine_content_bound_useful_dpwt(&fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 500, 1_500, &content);
        let refused = host.apply_checkpoint_block(&CheckpointBlock {
            turns: vec![turn],
            nft_proof,
            mortal_proofs,
            ephemeral_links: Vec::new(),
            dpwt,
            now_ms: 2_000,
        });
        assert_eq!(
            refused.map(|_| ()),
            Err(SpineError::ProofProfileMismatch {
                turn_idx: 0,
                expected: BinZkProfile::Standard128,
                got: weak,
            })
        );
        assert_eq!(host.state(), &snap);
    }

    /// The conservation prover's coins under one seed: two turns (other amounts, so another
    /// witness and statement) draw unrelated blinds from the first draw on, one turn the same;
    /// and one seed with one turn gives one proof.
    #[test]
    fn conservation_k4_blinds_are_bound_to_the_turn() {
        let (anchor, nfs, cms) = ([3u8; 50], vec![[4u8; 50]], vec![[5u8; 50], [6u8; 50]]);
        let legs = |x: u64| {
            [
                ConservationK4Leg { asset: NATIVE_ASSET, amount: 50 + x, is_output: false, same_next: true },
                ConservationK4Leg { asset: NATIVE_ASSET, amount: 40 + x, is_output: true, same_next: false },
                ConservationK4Leg { asset: 9, amount: 100, is_output: false, same_next: true },
                ConservationK4Leg { asset: 9, amount: 100, is_output: true, same_next: false },
            ]
        };
        let draws = |x: u64| {
            let inputs = ConservationK4Proof::input_words(NATIVE_ASSET, 10, &legs(x));
            let witness = solve_causal_lean_wprg_witness(pinned_conservation_k4_bundle().unwrap(), &inputs).unwrap();
            let stmt = conservation_k4_statement_bytes(&anchor, 1, EnvelopeBucket::Small, &nfs, &cms, None, &inputs);
            let mut r = conservation_k4_rng([0x10; 32], &stmt, &witness);
            (0..8).map(|_| r.next_u64()).collect::<Vec<_>>()
        };
        assert_eq!(draws(0), draws(0));
        assert!(draws(0).iter().zip(draws(5)).all(|(a, b)| *a != b), "blinds shared across turns");
        let prove_fixed = || {
            prove_conservation_k4_proof_with_fixed_seed_for_testing(
                anchor, 1, EnvelopeBucket::Small, &nfs, &cms, None, NATIVE_ASSET, 10, legs(0),
                BinZkProfile::Everyday80, [0x10; 32],
            )
            .unwrap()
        };
        assert_eq!(prove_fixed(), prove_fixed(), "fixed-seed testing twin is deterministic");
        let prove_fresh = || {
            prove_conservation_k4_proof(
                anchor, 1, EnvelopeBucket::Small, &nfs, &cms, None, NATIVE_ASSET, 10, legs(0),
                BinZkProfile::Everyday80, [0x10; 32],
            )
            .unwrap()
        };
        assert_ne!(prove_fresh(), prove_fresh(), "default hiding prover mixes fresh OS CSPRNG entropy");
    }

    #[test]
    fn stateless_spine_validator_lockstep_with_sorted_gap_and_mortal_clock_wheel() {
        let mut full_tree = SortedGapTree::new(6).unwrap();
        let mut legacy_mortal = MortalNullifierRing::new(16, DEFAULT_MORTAL_WINDOW_ERAS, DEFAULT_MORTAL_BUCKET_STRIDE, 6).unwrap();
        let mut stateless = StatelessSpineNullifierValidator::new(16, DEFAULT_MORTAL_WINDOW_ERAS, DEFAULT_MORTAL_BUCKET_STRIDE, 6).unwrap();

        let nf_a = fresh_nf(201);
        let nf_b = fresh_nf(202);
        let nf_c = fresh_nf(203);
        let nf_m1 = fresh_nf(210);
        let nf_m2 = fresh_nf(211);

        // Concurrent eternal witnesses captured against genesis root_0.
        let mut wit_b = GapWitness::from_tree(&full_tree, &nf_b, 0).unwrap();
        let wit_c = GapWitness::from_tree(&full_tree, &nf_c, 0).unwrap();

        // Commit `nf_a` in block 1 -> lockstep root parity!
        let bw1 = full_tree.apply_batch(&[nf_a]).unwrap();
        let delta1 = stateless.apply_eternal_batch(&bw1).unwrap();
        assert_eq!(stateless.eternal_gap().committed_merkle_root(), full_tree.root());
        assert_eq!(stateless.eternal_gap().next_free_idx(), full_tree.next_free_idx());

        // Stale snapshot acceptance for `nf_c` and fast-forward for `nf_b`:
        assert_eq!(stateless.verify_eternal_non_membership(&nf_c, &wit_c).unwrap().staleness_deltas, 1);
        wit_b.fast_forward_batch(&nf_b, &delta1).unwrap();
        assert_eq!(stateless.verify_eternal_non_membership(&nf_b, &wit_b).unwrap().staleness_deltas, 0);

        // Lockstep mortal bucket insertion & exact era eviction parity with MortalNullifierRing!
        let mut m1_nfs = vec![nf_m1];
        m1_nfs.sort_by(cmp_digest50);
        let mut m2_nfs = vec![nf_m2];
        m2_nfs.sort_by(cmp_digest50);
        let w_leg16 = legacy_mortal.insert_mortal(16, &m1_nfs).unwrap();
        let w_whl16 = stateless.insert_mortal(16, &m1_nfs).unwrap();
        assert_eq!(w_leg16.post_root, w_whl16.post_root);

        let w_leg32 = legacy_mortal.insert_mortal(32, &m2_nfs).unwrap();
        let w_whl32 = stateless.insert_mortal(32, &m2_nfs).unwrap();
        assert_eq!(w_leg32.post_root, w_whl32.post_root);

        // Advance to era 17: expiry_era 16 evicts to 0 bytes in BOTH, expiry_era 32 stays live!
        assert_eq!(legacy_mortal.advance_era(17).unwrap(), 1);
        assert_eq!(stateless.advance_era(17).unwrap(), 1);
        assert_eq!(stateless.mortal_wheel().expired_retained_bytes(), 0);
        assert!(!stateless.mortal_wheel().contains_nullifier(17, &nf_m1));
        assert!(stateless.mortal_wheel().contains_nullifier(33, &nf_m2));

        // Advance to era 33: all mortal buckets evicted to 0 bytes!
        assert_eq!(legacy_mortal.advance_era(33).unwrap(), 1);
        assert_eq!(stateless.advance_era(33).unwrap(), 1);
        assert_eq!(stateless.mortal_wheel().live_payload_bytes(), 0);
        assert_eq!(stateless.mortal_wheel().expired_retained_bytes(), 0);
    }

    #[test]
    fn fake_exp_negative_u64_max_exact_lean_parity_and_mortal_bounds() {
        // Exact Lean parity at `F = u64::MAX, x = -1, den = 1`:
        // `fakeExpNat(2^64 - 1, 1, 1) = 50_143_449_209_799_256_672`,
        // `F^2 / 50_143_449_209_799_256_672 = 6_786_177_901_268_885_275` (~0.36788 * u64::MAX)!
        let decayed = fake_exp(u64::MAX, -1, 1);
        assert!(
            decayed < u64::MAX / 2 && decayed > u64::MAX / 3,
            "negative exponent at u64::MAX must decay to ~F/e, got {decayed}"
        );
        assert_eq!(decayed, 6_786_177_901_268_885_275);

        // Large negative exponent decays smoothly to 0 instead of clamping denominator!
        assert_eq!(fake_exp(u64::MAX, -100, 1), 0);
        assert_eq!(fake_exp(u64::MAX, i64::MIN, 1), 0);
        assert_eq!(fake_exp(0, -1, 1), 0);
        assert_eq!(fake_exp(u64::MAX, 1, 1), u64::MAX);
        assert_eq!(fake_exp(u64::MAX, 0, 1), u64::MAX);

        // Checked mortal bucket helpers reject u64::MAX overflows cleanly (`#18`).
        assert_eq!(try_max_active_mortal_buckets(u64::MAX, 1), None);
        assert_eq!(try_align_mortal_expiry(u64::MAX, 16), None);
        assert_eq!(try_align_mortal_expiry(17, 16), Some(32));
        assert_eq!(try_align_mortal_expiry(16, 16), Some(16));
    }

    #[test]
    fn runtime_mortal_ring_wrap_is_not_a_nonmembership_proof() {
        let mut validator = StatelessSpineNullifierValidator::new(0, 64, 1, 16).unwrap();
        let mut batch: Vec<Digest50> = (1u64..=4097).map(|n| {
            let mut nf = [0; 50];
            nf[..8].copy_from_slice(&n.to_le_bytes());
            nf
        }).collect();
        batch.sort_by(cmp_digest50);
        // Exercise the post-verification transition without running a prover.
        let next = validator.eternal_gap().next_free_idx() + batch.len() as u64;
        validator.apply_eternal_slab_root([7; 50], next, &batch).unwrap();
        assert!(!validator.eternal_gap().contains_in_recent_delta_ring(&batch[0]));
        let before = validator.mortal_ring_commit();
        assert!(validator.insert_mortal(1, &batch[..1]).is_err());
        assert!(validator.insert_mortal(1, &batch[4096..]).is_err());
        assert_eq!(validator.mortal_ring_commit(), before);
    }

    #[test]
    fn runtime_mortal_restored_history_requires_an_exact_mirror() {
        let mut tree = SortedGapTree::new(16).unwrap();
        let spent = fresh_nf(21);
        tree.apply_batch(&[spent]).unwrap();
        let mut validator = StatelessSpineNullifierValidator::from_verified_snapshot(
            0, 64, 1, 16, tree.root(), tree.next_free_idx(), BTreeMap::new(),
        ).unwrap();
        let before = validator.mortal_ring_commit();
        let fresh = fresh_nf(22);
        assert!(validator.insert_mortal(1, &[spent]).is_err());
        assert!(validator.insert_mortal(1, &[fresh]).is_err());
        let stale = SortedGapTree::new(16).unwrap();
        assert!(validator.insert_mortal_checked(1, &[fresh], Some(&stale)).is_err());
        assert!(validator.insert_mortal_checked(1, &[spent], Some(&tree)).is_err());
        assert_eq!(validator.mortal_ring_commit(), before);
        validator.insert_mortal_checked(1, &[fresh], Some(&tree)).unwrap();
        assert!(validator.insert_mortal_checked(2, &[fresh], Some(&tree)).is_err());
    }

    #[test]
    fn global_nullifier_namespace_blocks_cross_bucket_eternal_mortal_and_reclassification() {
        // 1. Cryptographic NullifierClass domain separation prevents post-expiry reclassification!
        let nk = fresh_nf(200);
        let nf0 = fresh_nf(201);
        let nf_et = output_nf_classed(&nk, &nf0, 0, NullifierClass::Eternal);
        let nf_m16 = output_nf_classed(&nk, &nf0, 0, NullifierClass::Mortal(16));
        let nf_m32 = output_nf_classed(&nk, &nf0, 0, NullifierClass::Mortal(32));
        assert_ne!(nf_et, nf_m16);
        assert_ne!(nf_m16, nf_m32);
        assert_ne!(nf_et, nf_m32);
        let rho = rho_of(&nf0, 0);
        assert!(verify_nullifier_class_binding(&nk, &rho, NullifierClass::Mortal(16), &nf_m16));
        assert!(!verify_nullifier_class_binding(&nk, &rho, NullifierClass::Mortal(32), &nf_m16));
        assert!(!verify_nullifier_class_binding(&nk, &rho, NullifierClass::Eternal, &nf_m16));

        // 2. Live LayerlessSpineHost + stateless mirror parity & global cross-namespace rejection!
        let fx = make_dpwt_fixture(0x9A7C_9001);
        let mut params = make_spine_params();
        params.era_len = 2;
        params.mortal_window_eras = 32;
        params.mortal_bucket_stride = 2;
        let mut workers = BondedWorkerSet::new(params.era_len, 100);
        workers.register_genesis_worker(fx.pk_gen, &fx.pq_gen.0, 200).unwrap();
        let asert = ChainRules::new(1_000, 4_000, 1, u64::MAX);

        let mut host = LayerlessSpineHost::new(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers.clone(),
            make_bushel_host_with_tab().0,
        )
        .unwrap();
        let mut stateless_host = LayerlessSpineHost::new_stateless(
            fx.chain_id,
            params,
            fx.registry.root(),
            u64::MAX / 2,
            1_000,
            asert,
            workers,
            make_bushel_host_with_tab().0,
        )
        .unwrap();
        assert!(stateless_host.is_stateless());
        assert_eq!(host.tip_hash(), stateless_host.tip_hash());

        let anchor0 = pinned(host.state()).0;
        let era0 = era_tag(host.state());
        let fee0 = host.current_fee(EnvelopeBucket::Small);
        let legs = [
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50, is_output: false, same_next: true },
            ConservationK4Leg { asset: NATIVE_ASSET, amount: 50 - fee0, is_output: true, same_next: false },
            ConservationK4Leg { asset: 9, amount: 10, is_output: false, same_next: true },
            ConservationK4Leg { asset: 9, amount: 10, is_output: true, same_next: false },
        ];

        // 2a. Simultaneous mortal<->mortal across different buckets (expiry 2 vs expiry 4) in ONE block:
        let shared_nf = fresh_nf(210);
        let turn_m2 = TurnEnvelope {
            nfs: vec![shared_nf, fresh_nf(211)],
            cms: vec![fresh_nf(212), fresh_nf(213)],
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(2),
            proof: TurnProof::ConservationK4(Box::new(
                prove_conservation_k4_proof(
                    anchor0, era0, EnvelopeBucket::Small,
                    &[shared_nf, fresh_nf(211)], &[fresh_nf(212), fresh_nf(213)],
                    Some(2), NATIVE_ASSET, fee0, legs, params.zk_profile, [0x91; 32],
                ).unwrap(),
            )),
        };
        let turn_m4 = TurnEnvelope {
            nfs: vec![shared_nf, fresh_nf(214)],
            cms: vec![fresh_nf(215), fresh_nf(216)],
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: Some(4),
            proof: TurnProof::ConservationK4(Box::new(
                prove_conservation_k4_proof(
                    anchor0, era0, EnvelopeBucket::Small,
                    &[shared_nf, fresh_nf(214)], &[fresh_nf(215), fresh_nf(216)],
                    Some(4), NATIVE_ASSET, fee0, legs, params.zk_profile, [0x92; 32],
                ).unwrap(),
            )),
        };
        assert_eq!(
            cut_eliminate_batch(&[turn_m2.clone(), turn_m4.clone()], &[]),
            Err(SpineError::NftError(GapNftError::DuplicateNullifier)),
            "same raw nullifier across two different mortal buckets in one block must be rejected"
        );

        // 2b. Simultaneous mortal<->eternal in ONE block:
        let turn_et = TurnEnvelope {
            nfs: vec![shared_nf, fresh_nf(217)],
            cms: vec![fresh_nf(218), fresh_nf(219)],
            era_idx: era0,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::ConservationK4(Box::new(
                prove_conservation_k4_proof(
                    anchor0, era0, EnvelopeBucket::Small,
                    &[shared_nf, fresh_nf(217)], &[fresh_nf(218), fresh_nf(219)],
                    None, NATIVE_ASSET, fee0, legs, params.zk_profile, [0x93; 32],
                ).unwrap(),
            )),
        };
        assert_eq!(
            cut_eliminate_batch(&[turn_m2.clone(), turn_et.clone()], &[]),
            Err(SpineError::NftError(GapNftError::DuplicateNullifier)),
            "same raw nullifier across mortal and eternal namespaces in one block must be rejected"
        );

        // 2c. Commit `turn_m2` on BOTH full host and pure stateless host -> exact lockstep parity!
        let (et_p0, m_p0) = host.prepare_block_nullifier_proofs(&[turn_m2.clone()], &[]).unwrap();
        let content0 = content_commitment_for_candidate(&host, &[turn_m2.clone()], &[]);
        let dpwt0 = mine_content_bound_useful_dpwt(
            &fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 901, 1_500, &content0,
        );
        let blk0 = CheckpointBlock {
            turns: vec![turn_m2],
            nft_proof: et_p0,
            mortal_proofs: m_p0,
            ephemeral_links: Vec::new(),
            dpwt: dpwt0,
            now_ms: 2_000,
        };
        host.set_validator_clock(2_000);
        stateless_host.set_validator_clock(2_000);
        host.apply_checkpoint_block(&blk0).unwrap();
        stateless_host.apply_checkpoint_block(&blk0).unwrap();
        assert_eq!(host.tip_hash(), stateless_host.tip_hash());
        assert_eq!(host.mortal_wheel_commit(), stateless_host.mortal_wheel_commit());
        assert_eq!(host.eternal_gap_root(), stateless_host.eternal_gap_root());

        // 2d. Across blocks: spending `shared_nf` in mortal bucket 4 OR eternal while bucket 2 is
        //     live MUST be rejected on BOTH full and stateless hosts!
        assert_eq!(
            host.prepare_block_nullifier_proofs(&[turn_m4.clone()], &[]),
            Err(SpineError::NftError(GapNftError::AlreadySpent)),
            "cross-bucket mortal<->mortal double spend across blocks must be rejected"
        );
        assert_eq!(
            host.prepare_block_nullifier_proofs(&[turn_et.clone()], &[]),
            Err(SpineError::NftError(GapNftError::AlreadySpent)),
            "cross-namespace mortal<->eternal double spend across blocks must be rejected"
        );
        // Even with a forged eternal witness prepared before block 0, stateless host rejects it!
        let mut fake_tree = SortedGapTree::new(params.nft_depth).unwrap();
        let mut et_nfs = turn_et.nfs.clone();
        et_nfs.sort_by(cmp_digest50);
        let fake_et_wit = fake_tree.apply_batch(&et_nfs).unwrap();
        let content_bad = content_commitment_for_candidate(&host, &[turn_et.clone()], &[]);
        let dpwt_bad = mine_content_bound_useful_dpwt(
            &fx, host.chain(), &fx.sk_gen, fx.pk_gen, fx.id_gen, 902, 2_500, &content_bad,
        );
        let bad_blk = CheckpointBlock {
            turns: vec![turn_et],
            nft_proof: NftBatchProof::MerkleWitness(fake_et_wit),
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt: dpwt_bad,
            now_ms: 3_000,
        };
        host.set_validator_clock(3_000);
        stateless_host.set_validator_clock(3_000);
        assert_eq!(
            host.apply_checkpoint_block(&bad_blk),
            Err(SpineError::NftError(GapNftError::AlreadySpent))
        );
        assert_eq!(
            stateless_host.apply_checkpoint_block(&bad_blk),
            Err(SpineError::NftError(GapNftError::AlreadySpent))
        );
    }
}
