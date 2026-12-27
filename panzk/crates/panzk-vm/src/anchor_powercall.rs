//! Universal `Anchorcall` (Downcall) & `Powercall` (Upcall / `IDreggPortal`) Membrane ABI.
//!
//! Unifies the two canonical directions across the DreggOS / external-Anchor membrane:
//!
//! 1. **Downcall ([`AnchorcallFrame`]):** Lair -> Anchor canonical 4-verb settlement frame
//!    (`read_roots`, `burn_nullifiers` [permanent `StatelessGapAccumulator` + mortal
//!    `MortalClockWheel` with global cross-namespace uniqueness], `emit_commits` +
//!    `da_payload_root`, `host_io` [token deltas + flash sandwich + public PTLC signal digest])
//!    executing against a pinned `VK_KERNEL`.
//! 2. **Upcall ([`Powercall`] / `IDreggPortal`):** External Host Smart Contract -> Lair/DreggOS:
//!    - **Synchronous (`powercall_consume_port`):** atomically consumes a verified `.zolean`,
//!      `pqtlsn`, `UniformBlindVC`, or `IssuerHook` port matching `(class_or_book_id,
//!      expected_public_ctx_hash)` in the same transaction, returning its `48 B` `DRGLINK/BUS/v1`
//!      `Digest48` (`BinDigest`) with strict single-use replay protection.
//!    - **Asynchronous (`powercall_send_async` -> `SoonId`):** escrows attached assets, mints an
//!      outbound `DRGLINK/BUS/v1` request port + `HierarchicalClockWheel` mortal entry, enforces
//!      Zoe-offer-safe `min_return_floor` in `fulfill_powercall`, and automatically refunds timed-out
//!      requests in `O(1)` when the `ClockWheel` advances past `expiry_era`.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest};
use dsig_field::keccak::{DOMAIN_NFT_STATE, turboshake256};

use crate::clock_wheel::{
    CLOCK_WHEEL_SPAN, ClockWheelCommit, ClockWheelError, ClockWheelItem, HierarchicalClockWheel,
};
use crate::layerless_spine::{
    DEFAULT_MORTAL_BUCKET_STRIDE, DEFAULT_MORTAL_WINDOW_ERAS, NullifierClass,
    StatelessSpineNullifierValidator, mortal_window_ok,
};
use crate::mmr::MmrPeaks;
use crate::sorted_gap_nft::{
    BatchInsertWitness, Digest50, GapNftError, SortedGapTree, cmp_digest50,
};
use crate::drglink_bus_commit48;

mod publication;
pub use publication::{Publication, PublicationError};

/// Canonical `DRGLINK/BUS/v1` schema ID for outbound `Powercall` async requests (`"PWRCALL1"` LE).
pub const SCHEMA_POWERCALL_REQ_V1: u64 = 0x314C_4C41_4352_5750;
/// Canonical `DRGLINK/BUS/v1` schema ID for synchronous consumed ports (`"PWRPORT1"` LE).
pub const SCHEMA_POWERCALL_PORT_V1: u64 = 0x3154_524F_5052_5750;

/// Canonical `Soonvar` handle identifier matching `soonvar::SoonId` (`u64`).
pub type SoonId = u64;
/// Canonical `48 B` (`384`-bit QROM128) `DRGLINK/BUS/v1` port digest.
pub type Digest48 = BinDigest;

const ANCHORCALL_FRAME_DOMAIN: &[u8] = b"DRG/ANCHORCALL/FRAME/v1";
const POWERCALL_REQ_DOMAIN: &[u8] = b"DRG/POWERCALL/REQ/v1";
const POWERCALL_PORT_DOMAIN: &[u8] = b"DRG/POWERCALL/PORT/v1";
const POWERCALL_WHEEL_ITEM_DOMAIN: &[u8] = b"DRG/POWERCALL/WHEEL/v1";

fn ts256_32(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(tag.len() + 128);
    buf.extend_from_slice(&(tag.len() as u64).to_le_bytes());
    buf.extend_from_slice(tag);
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, DOMAIN_NFT_STATE, &mut out);
    out
}

fn bytes32_to_words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn is_zero_32(b: &[u8; 32]) -> bool {
    b.iter().all(|&x| x == 0)
}

fn is_zero_48(b: &Digest48) -> bool {
    b.iter().all(|&x| x == 0)
}

/// Errors produced by `Anchorcall` downcalls or `Powercall` upcalls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnchorPowercallError {
    ZeroSentinel(&'static str),
    VkKernelMismatch,
    ProofRejected(&'static str),
    UnknownAnchoredRoot,
    EraMismatch { expected: u64, got: u64 },
    MortalWindowViolation { expiry_era: u64, current_era: u64 },
    DuplicateNullifier,
    NullifierAlreadySpent,
    NullifierWitnessError(String),
    InsufficientAnchorReserve { asset_id: u64, available: u128, requested: u128 },
    FlashSandwichViolation(&'static str),
    PortNotFound,
    PortAlreadyConsumed,
    PortContextMismatch,
    SoonIdExhausted,
    UnknownSoonId(SoonId),
    PowercallNotPending(SoonId),
    PowercallExpired { soon_id: SoonId, expiry_era: u64, current_era: u64 },
    OfferSafetyFloorViolated { min_return_floor: u128, got: u128 },
    ClockWheel(ClockWheelError),
    ArithmeticOverflow,
}

// =================================================================================================
// 1. Downcall ABI: Canonical 4-Verb `AnchorcallFrame` (Lair -> Anchor)
// =================================================================================================

/// Verb 1 (`READ_ROOTS`): anchor state root, current era, eternal gap root, and mortal wheel root
/// read by a Lair execution against `VK_KERNEL`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorcallReadRoots {
    pub state_root: Digest50,
    pub era: u64,
    pub eternal_gap_root: BinDigest,
    pub mortal_wheel_root: BinDigest,
}

/// Verb 2 (`BURN_NULLIFIERS`): single nullifier routed strictly by its domain-separated
/// [`NullifierClass`] (`Eternal` -> `StatelessGapAccumulator`, `Mortal(exp)` -> `MortalClockWheel`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorcallNullifierBurn {
    pub nullifier: Digest50,
    pub class: NullifierClass,
}

/// Verb 3 (`EMIT_COMMITS`): newly created commitments appended to the anchor accumulator plus the
/// `32 B` DA payload commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnchorcallEmitCommits {
    pub commitments: Vec<Digest50>,
    pub da_payload_root: [u8; 32],
}

/// Signed asset delta on the host anchor (`> 0` deposit into anchor, `< 0` withdrawal from anchor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorcallTokenDelta {
    pub asset_id: u64,
    pub signed_delta: i128,
}

/// Optional atomic flash-loan sandwich enforced inside `HOST_IO`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorcallFlashSandwich {
    pub lock_key: [u8; 32],
    pub borrowed_asset: u64,
    pub borrowed_amount: u128,
    pub min_repay_asset: u64,
    pub min_repay_amount: u128,
}

/// Verb 4 (`HOST_IO`): host token balance deltas, optional flash-sandwich envelope, and public
/// PTLC / HTLC signal digest.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct AnchorcallHostIo {
    pub token_deltas: Vec<AnchorcallTokenDelta>,
    pub flash_sandwich: Option<AnchorcallFlashSandwich>,
    pub public_ptlc_signal_digest: [u8; 32],
}

/// Canonical 4-verb Downcall frame (`Lair -> Anchor`) verified against `VK_KERNEL`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnchorcallFrame {
    pub vk_kernel: [u8; 32],
    pub read_roots: AnchorcallReadRoots,
    pub burn_nullifiers: Vec<AnchorcallNullifierBurn>,
    pub emit_commits: AnchorcallEmitCommits,
    pub host_io: AnchorcallHostIo,
}

impl AnchorcallFrame {
    /// Canonical `32 B` domain-separated statement digest committing `vk_kernel` and ALL 4 verbs
    /// (`read_roots`, `burn_nullifiers`, `emit_commits`, `host_io`).
    pub fn statement_digest(&self) -> [u8; 32] {
        let mut enc = Vec::with_capacity(512);
        enc.extend_from_slice(&self.vk_kernel);
        enc.extend_from_slice(&self.read_roots.state_root);
        enc.extend_from_slice(&self.read_roots.era.to_le_bytes());
        enc.extend_from_slice(&self.read_roots.eternal_gap_root);
        enc.extend_from_slice(&self.read_roots.mortal_wheel_root);

        enc.extend_from_slice(&(self.burn_nullifiers.len() as u64).to_le_bytes());
        for b in &self.burn_nullifiers {
            enc.extend_from_slice(&b.nullifier);
            b.class.encode_into(&mut enc);
        }

        enc.extend_from_slice(&(self.emit_commits.commitments.len() as u64).to_le_bytes());
        for cm in &self.emit_commits.commitments {
            enc.extend_from_slice(cm);
        }
        enc.extend_from_slice(&self.emit_commits.da_payload_root);

        enc.extend_from_slice(&(self.host_io.token_deltas.len() as u64).to_le_bytes());
        for td in &self.host_io.token_deltas {
            enc.extend_from_slice(&td.asset_id.to_le_bytes());
            enc.extend_from_slice(&td.signed_delta.to_le_bytes());
        }
        match self.host_io.flash_sandwich {
            None => enc.push(0),
            Some(f) => {
                enc.push(1);
                enc.extend_from_slice(&f.lock_key);
                enc.extend_from_slice(&f.borrowed_asset.to_le_bytes());
                enc.extend_from_slice(&f.borrowed_amount.to_le_bytes());
                enc.extend_from_slice(&f.min_repay_asset.to_le_bytes());
                enc.extend_from_slice(&f.min_repay_amount.to_le_bytes());
            }
        }
        enc.extend_from_slice(&self.host_io.public_ptlc_signal_digest);
        ts256_32(ANCHORCALL_FRAME_DOMAIN, &[&enc])
    }
}

/// Receipt returned after an atomic `AnchorcallFrame` execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorcallReceipt {
    pub statement_digest: [u8; 32],
    pub post_state_root: Digest50,
    pub post_eternal_gap_root: BinDigest,
    pub post_mortal_wheel_commit: ClockWheelCommit,
    pub eternal_burned: usize,
    pub mortal_burned: usize,
    pub commits_emitted: usize,
}

// =================================================================================================
// 2. Upcall ABI: Synchronous & Asynchronous `Powercall` (`IDreggPortal`, External Contract -> Lair)
// =================================================================================================

/// Origin flavor of a verified DreggOS port consumable synchronously via `powercall_consume_port`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum PowercallPortKind {
    Zolean = 1,
    Pqtlsn = 2,
    UniformBlindVc = 3,
    IssuerHook = 4,
}

/// Registered verified DreggOS port ready for atomic single-use consumption by a host contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertifiedPowercallPort {
    pub kind: PowercallPortKind,
    pub class_or_book_id: [u8; 32],
    pub public_ctx_hash: [u8; 32],
    pub port_digest48: Digest48,
    pub consumed: bool,
}

/// Request payload for `powercall_send_async` (external Solidity contract / Solana CPI -> Lair).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsyncPowercallRequest {
    pub caller: [u8; 32],
    pub target_cell_or_class: [u8; 32],
    pub method_tag: [u8; 32],
    pub payload: Vec<u8>,
    pub attached_asset: u64,
    pub attached_amount: u128,
    pub return_asset: u64,
    /// Zoe offer-safety floor: fulfillment MUST deliver at least `min_return_floor` of
    /// `return_asset` to `callback_target` (or `caller`), otherwise fulfillment reverts!
    pub min_return_floor: u128,
    pub expiry_era: u64,
    pub callback_target: [u8; 32],
    pub bus_salt: [u64; 4],
}

impl AsyncPowercallRequest {
    /// Canonical `48 B` `DRGLINK/BUS/v1` request port commitment for `soon_id`.
    pub fn request_port_commit48(&self, soon_id: SoonId) -> Digest48 {
        let payload_dig = ts256_32(
            POWERCALL_REQ_DOMAIN,
            &[
                &soon_id.to_le_bytes(),
                &self.caller,
                &self.target_cell_or_class,
                &self.method_tag,
                &self.payload,
                &self.attached_asset.to_le_bytes(),
                &self.attached_amount.to_le_bytes(),
                &self.return_asset.to_le_bytes(),
                &self.min_return_floor.to_le_bytes(),
                &self.expiry_era.to_le_bytes(),
                &self.callback_target,
            ],
        );
        drglink_bus_commit48(SCHEMA_POWERCALL_REQ_V1, bytes32_to_words4(&payload_dig), self.bus_salt)
    }
}

/// Lifecycle status of an asynchronous `Powercall` (`SoonId`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PowercallStatus {
    Pending,
    Fulfilled {
        return_amount: u128,
        response_port_digest: Digest48,
    },
    TimedOutRefunded {
        refunded_era: u64,
    },
}

/// Stored state of an outbound asynchronous `Powercall` indexed by `SoonId`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsyncPowercallRecord {
    pub soon_id: SoonId,
    pub request: AsyncPowercallRequest,
    pub request_port_commit48: Digest48,
    pub status: PowercallStatus,
}

/// Handle returned synchronously by `powercall_send_async`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsyncPowercallHandle {
    pub soon_id: SoonId,
    pub request_port_commit48: Digest48,
    pub expiry_era: u64,
    pub wheel_commit: ClockWheelCommit,
}

/// Outcome of a Zoe-offer-safe `fulfill_powercall` callback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallFulfillment {
    pub soon_id: SoonId,
    pub callback_target: [u8; 32],
    pub return_asset: u64,
    pub return_amount: u128,
    pub response_port_digest: Digest48,
}

/// Automatic refund emitted when `HierarchicalClockWheel` evicts an unfulfilled `Powercall`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallTimeoutRefund {
    pub soon_id: SoonId,
    pub caller: [u8; 32],
    pub attached_asset: u64,
    pub refunded_amount: u128,
    pub evicted_at_era: u64,
}

/// Mortal `HierarchicalClockWheel` entry for an outbound asynchronous `Powercall`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowercallTimeoutEntry {
    pub soon_id: SoonId,
    pub request_port_commit48: Digest48,
    pub attached_asset: u64,
    pub attached_amount: u128,
}

impl ClockWheelItem for PowercallTimeoutEntry {
    fn item_digest(&self) -> BinDigest {
        let mut msg = Vec::with_capacity(POWERCALL_WHEEL_ITEM_DOMAIN.len() + 8 + BIN_DIGEST_BYTES + 24);
        msg.extend_from_slice(POWERCALL_WHEEL_ITEM_DOMAIN);
        msg.extend_from_slice(&self.soon_id.to_le_bytes());
        msg.extend_from_slice(&self.request_port_commit48);
        msg.extend_from_slice(&self.attached_asset.to_le_bytes());
        msg.extend_from_slice(&self.attached_amount.to_le_bytes());
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    fn payload_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

// =================================================================================================
// 3. Universal `AnchorPortalHost`: Executes `AnchorcallFrame` + Sync/Async `Powercall` Atomically
// =================================================================================================

/// Canonical in-process reference & spine-coupled host for the Universal `Anchorcall` + `Powercall`
/// membrane ABI (`VK_KERNEL`, `StatelessGapAccumulator`, `MortalClockWheel`, `HierarchicalClockWheel`,
/// and Zoe-offer-safe `SoonId` callbacks).
#[derive(Clone, Debug)]
pub struct AnchorPortalHost {
    vk_kernel: [u8; 32],
    nullifier_validator: StatelessSpineNullifierValidator,
    prover_eternal_mirror: Option<SortedGapTree>,
    tct: MmrPeaks,
    recent_roots: VecDeque<(u64, Digest50)>,
    max_recent_roots: usize,
    vault_reserves: BTreeMap<u64, u128>,
    caller_balances: BTreeMap<([u8; 32], u64), u128>,
    escrowed_powercall_assets: BTreeMap<u64, u128>,
    /// Certified ports keyed by `keccak/ts256(class_or_book_id || public_ctx_hash)`.
    certified_ports: BTreeMap<[u8; 32], CertifiedPowercallPort>,
    // Synchronous keys can be offered again indefinitely, unlike monotone SoonIds.
    consumed_port_keys: BTreeSet<[u8; 32]>,
    next_soon_id: SoonId,
    async_powercalls: BTreeMap<SoonId, AsyncPowercallRecord>,
    powercall_wheel: HierarchicalClockWheel<PowercallTimeoutEntry>,
    mortal_window_eras: u64,
    mortal_bucket_stride: u64,
    emitted_ptlc_signals: BTreeSet<[u8; 32]>,
}

/// Stage only touched balances. A callback may credit the same account as
/// the target, and a clock advance may refund several calls to one owner.
#[derive(Default)]
struct PowercallPayouts {
    escrow: BTreeMap<u64, u128>,
    balances: BTreeMap<([u8; 32], u64), u128>,
}

impl PowercallPayouts {
    fn credit(&mut self, host: &AnchorPortalHost, owner: [u8; 32], asset: u64, amount: u128)
        -> Result<(), AnchorPowercallError>
    {
        if amount == 0 {
            return Ok(());
        }
        let balance = self.balances.entry((owner, asset))
            .or_insert_with(|| host.caller_balance(&owner, asset));
        *balance = balance.checked_add(amount).ok_or(AnchorPowercallError::ArithmeticOverflow)?;
        Ok(())
    }

    fn release(&mut self, host: &AnchorPortalHost, owner: [u8; 32], asset: u64, amount: u128)
        -> Result<(), AnchorPowercallError>
    {
        if amount == 0 {
            return Ok(());
        }
        let held = self.escrow.entry(asset)
            .or_insert_with(|| host.escrowed_powercall_assets.get(&asset).copied().unwrap_or(0));
        *held = held.checked_sub(amount).ok_or(AnchorPowercallError::ArithmeticOverflow)?;
        self.credit(host, owner, asset, amount)
    }

    fn apply(self, host: &mut AnchorPortalHost) {
        host.escrowed_powercall_assets.extend(self.escrow);
        host.caller_balances.extend(self.balances);
    }
}

impl AnchorPortalHost {
    /// Construct a fresh portal anchored at `start_era` with pinned `vk_kernel` (`!= 0`).
    pub fn new(
        vk_kernel: [u8; 32],
        start_era: u64,
        nft_depth: usize,
        keep_prover_mirror: bool,
    ) -> Result<Self, AnchorPowercallError> {
        if is_zero_32(&vk_kernel) {
            return Err(AnchorPowercallError::ZeroSentinel("vk_kernel"));
        }
        let nullifier_validator = StatelessSpineNullifierValidator::new(
            start_era,
            DEFAULT_MORTAL_WINDOW_ERAS,
            DEFAULT_MORTAL_BUCKET_STRIDE,
            nft_depth,
        )
        .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
        let prover_eternal_mirror = if keep_prover_mirror {
            Some(
                SortedGapTree::new(nft_depth)
                    .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?,
            )
        } else {
            None
        };
        let tct = MmrPeaks::new();
        let mut recent_roots = VecDeque::with_capacity(64);
        recent_roots.push_back((start_era, tct.root()));
        Ok(Self {
            vk_kernel,
            nullifier_validator,
            prover_eternal_mirror,
            tct,
            recent_roots,
            max_recent_roots: 64,
            vault_reserves: BTreeMap::new(),
            caller_balances: BTreeMap::new(),
            escrowed_powercall_assets: BTreeMap::new(),
            certified_ports: BTreeMap::new(),
            consumed_port_keys: BTreeSet::new(),
            next_soon_id: 1,
            async_powercalls: BTreeMap::new(),
            powercall_wheel: HierarchicalClockWheel::new(start_era),
            mortal_window_eras: DEFAULT_MORTAL_WINDOW_ERAS,
            mortal_bucket_stride: DEFAULT_MORTAL_BUCKET_STRIDE,
            emitted_ptlc_signals: BTreeSet::new(),
        })
    }

    #[inline]
    pub fn vk_kernel(&self) -> [u8; 32] {
        self.vk_kernel
    }

    #[inline]
    pub fn current_era(&self) -> u64 {
        self.nullifier_validator.current_era()
    }

    #[inline]
    pub fn current_state_root(&self) -> Digest50 {
        self.tct.root()
    }

    #[inline]
    pub fn eternal_gap_root(&self) -> BinDigest {
        self.nullifier_validator.eternal_gap_root()
    }

    #[inline]
    pub fn mortal_wheel_commit(&self) -> ClockWheelCommit {
        self.nullifier_validator.mortal_wheel_commit()
    }

    #[inline]
    pub fn powercall_wheel_commit(&self) -> ClockWheelCommit {
        self.powercall_wheel.commit()
    }

    #[inline]
    pub fn powercall_wheel_live_bytes(&self) -> usize {
        self.powercall_wheel.live_payload_bytes()
    }

    pub fn vault_reserve(&self, asset_id: u64) -> u128 {
        self.vault_reserves.get(&asset_id).copied().unwrap_or(0)
    }

    pub fn caller_balance(&self, caller: &[u8; 32], asset_id: u64) -> u128 {
        self.caller_balances.get(&(*caller, asset_id)).copied().unwrap_or(0)
    }

    pub fn credit_vault_reserve(&mut self, asset_id: u64, amount: u128) -> Result<(), AnchorPowercallError> {
        let entry = self.vault_reserves.entry(asset_id).or_insert(0);
        *entry = entry.checked_add(amount).ok_or(AnchorPowercallError::ArithmeticOverflow)?;
        Ok(())
    }

    pub fn credit_caller_balance(
        &mut self,
        caller: [u8; 32],
        asset_id: u64,
        amount: u128,
    ) -> Result<(), AnchorPowercallError> {
        let entry = self.caller_balances.entry((caller, asset_id)).or_insert(0);
        *entry = entry.checked_add(amount).ok_or(AnchorPowercallError::ArithmeticOverflow)?;
        Ok(())
    }

    pub fn async_powercall(&self, soon_id: SoonId) -> Option<&AsyncPowercallRecord> {
        self.async_powercalls.get(&soon_id)
    }

    /// Archive a terminal receipt once the expiry wheel has passed it.
    /// Call only after all consumers (including paid recovery) have retained
    /// their required evidence. After removal lookup returns None and fulfill
    /// returns UnknownSoonId. IDs never wrap or get allocated a second time.
    pub fn take_expired_receipt(&mut self, handle: &AsyncPowercallHandle) -> Option<AsyncPowercallRecord> {
        let record = self.async_powercalls.get(&handle.soon_id)?;
        if record.status == PowercallStatus::Pending
            || record.request.expiry_era > self.current_era()
            || record.request.expiry_era != handle.expiry_era
            || record.request_port_commit48 != handle.request_port_commit48
        {
            return None;
        }
        self.async_powercalls.remove(&handle.soon_id)
    }

    pub fn has_ptlc_signal(&self, digest: &[u8; 32]) -> bool {
        self.emitted_ptlc_signals.contains(digest)
    }

    /// Snapshot current [`AnchorcallReadRoots`] for building an outbound Lair downcall.
    pub fn current_read_roots(&self) -> AnchorcallReadRoots {
        AnchorcallReadRoots {
            state_root: self.tct.root(),
            era: self.current_era(),
            eternal_gap_root: self.eternal_gap_root(),
            mortal_wheel_root: self.mortal_wheel_commit().root,
        }
    }

    /// Prover-side helper preparing eternal & mortal [`BatchInsertWitness`]es for `burns` without
    /// mutating live validator state.
    pub fn prepare_burn_witnesses(
        &self,
        burns: &[AnchorcallNullifierBurn],
    ) -> Result<(Option<BatchInsertWitness>, BTreeMap<u64, BatchInsertWitness>), AnchorPowercallError> {
        let mut seen = HashSet::with_capacity(burns.len());
        let mut eternal_nfs = Vec::new();
        let mut mortal_grouped: BTreeMap<u64, Vec<Digest50>> = BTreeMap::new();
        for b in burns {
            if !seen.insert(b.nullifier) {
                return Err(AnchorPowercallError::DuplicateNullifier);
            }
            match b.class {
                NullifierClass::Eternal => eternal_nfs.push(b.nullifier),
                NullifierClass::Mortal(exp) => mortal_grouped.entry(exp).or_default().push(b.nullifier),
            }
        }
        let eternal_wit = if eternal_nfs.is_empty() {
            None
        } else {
            eternal_nfs.sort_by(cmp_digest50);
            let mut mirror = self
                .prover_eternal_mirror
                .clone()
                .ok_or_else(|| AnchorPowercallError::NullifierWitnessError("stateless portal lacks prover mirror".into()))?;
            let wit = mirror
                .apply_batch(&eternal_nfs)
                .map_err(|e| match e {
                    GapNftError::AlreadySpent => AnchorPowercallError::NullifierAlreadySpent,
                    GapNftError::DuplicateNullifier => AnchorPowercallError::DuplicateNullifier,
                    other => AnchorPowercallError::NullifierWitnessError(format!("{other:?}")),
                })?;
            Some(wit)
        };
        let mut mortal_wits = BTreeMap::new();
        if mortal_grouped.is_empty() {
            return Ok((eternal_wit, mortal_wits));
        }
        let mut staged_val = self.nullifier_validator.clone();
        for (exp, mut nfs) in mortal_grouped {
            nfs.sort_by(cmp_digest50);
            let wit = staged_val
                .insert_mortal(exp, &nfs)
                .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
            mortal_wits.insert(exp, wit);
        }
        Ok((eternal_wit, mortal_wits))
    }

    /// **Downcall Execution (`AnchorcallFrame`):**
    /// Atomically verifies `VK_KERNEL`, checks `read_roots`, burns eternal (`StatelessGap`) and
    /// mortal (`ClockWheel`) nullifiers under one global namespace, appends `emit_commits` to the
    /// MMR, and settles `host_io` token deltas, flash-sandwich floor, and public PTLC signal.
    pub fn execute_anchorcall<F>(
        &mut self,
        frame: &AnchorcallFrame,
        eternal_wit: Option<&BatchInsertWitness>,
        mortal_wits: &BTreeMap<u64, BatchInsertWitness>,
        verify_vk_kernel: F,
    ) -> Result<AnchorcallReceipt, AnchorPowercallError>
    where
        F: FnOnce(&[u8; 32], &[u8; 32]) -> bool,
    {
        let (receipt, commit) = self.prepare_anchorcall(frame, eternal_wit, mortal_wits, verify_vk_kernel)?;
        commit();
        Ok(receipt)
    }

    /// Retain the staged portal update while a Lair signs the receipt.
    /// Validation is complete before returning the infallible commit.
    pub(crate) fn prepare_anchorcall<'a, F>(
        &'a mut self,
        frame: &AnchorcallFrame,
        eternal_wit: Option<&BatchInsertWitness>,
        mortal_wits: &BTreeMap<u64, BatchInsertWitness>,
        verify_vk_kernel: F,
    ) -> Result<(AnchorcallReceipt, impl FnOnce() + use<'a, F>), AnchorPowercallError>
    where
        F: FnOnce(&[u8; 32], &[u8; 32]) -> bool,
    {
        if is_zero_32(&frame.vk_kernel) {
            return Err(AnchorPowercallError::ZeroSentinel("vk_kernel"));
        }
        if frame.vk_kernel != self.vk_kernel {
            return Err(AnchorPowercallError::VkKernelMismatch);
        }
        let cur_era = self.current_era();
        if frame.read_roots.era != cur_era {
            return Err(AnchorPowercallError::EraMismatch {
                expected: cur_era,
                got: frame.read_roots.era,
            });
        }
        if !self.recent_roots.iter().any(|(_, r)| *r == frame.read_roots.state_root) {
            return Err(AnchorPowercallError::UnknownAnchoredRoot);
        }
        if frame.read_roots.eternal_gap_root != self.eternal_gap_root()
            || frame.read_roots.mortal_wheel_root != self.mortal_wheel_commit().root
        {
            return Err(AnchorPowercallError::UnknownAnchoredRoot);
        }

        let stmt_digest = frame.statement_digest();
        if !verify_vk_kernel(&self.vk_kernel, &stmt_digest) {
            return Err(AnchorPowercallError::ProofRejected("VK_KERNEL proof rejected"));
        }

        // Verb 2: Partition burns while enforcing global cross-namespace uniqueness!
        let mut seen_all: HashSet<Digest50> = HashSet::with_capacity(frame.burn_nullifiers.len());
        let mut eternal_nfs: Vec<Digest50> = Vec::new();
        let mut mortal_nfs: BTreeMap<u64, Vec<Digest50>> = BTreeMap::new();
        for b in &frame.burn_nullifiers {
            if !seen_all.insert(b.nullifier) {
                return Err(AnchorPowercallError::DuplicateNullifier);
            }
            match b.class {
                NullifierClass::Eternal => eternal_nfs.push(b.nullifier),
                NullifierClass::Mortal(exp) => {
                    if !mortal_window_ok(cur_era, self.mortal_window_eras, self.mortal_bucket_stride, Some(exp)) {
                        return Err(AnchorPowercallError::MortalWindowViolation {
                            expiry_era: exp,
                            current_era: cur_era,
                        });
                    }
                    mortal_nfs.entry(exp).or_default().push(b.nullifier);
                }
            }
        }

        let mut staged_val = std::borrow::Cow::Borrowed(&self.nullifier_validator);
        let mut staged_mirror = None;
        if eternal_nfs.is_empty() {
            if eternal_wit.is_some() {
                return Err(AnchorPowercallError::NullifierWitnessError(
                    "unexpected eternal witness for 0 eternal burns".into(),
                ));
            }
        } else {
            eternal_nfs.sort_by(cmp_digest50);
            let wit = eternal_wit.ok_or_else(|| {
                AnchorPowercallError::NullifierWitnessError("missing eternal BatchInsertWitness".into())
            })?;
            if wit.statement.nullifiers != eternal_nfs {
                return Err(AnchorPowercallError::NullifierWitnessError(
                    "eternal witness nullifiers mismatch frame".into(),
                ));
            }
            staged_val.to_mut().apply_eternal_batch(wit).map_err(|e| match e {
                crate::stateless_gap::StatelessGapError::GapNft(GapNftError::AlreadySpent) => {
                    AnchorPowercallError::NullifierAlreadySpent
                }
                other => AnchorPowercallError::NullifierWitnessError(format!("{other:?}")),
            })?;
            if let Some(ref live_m) = self.prover_eternal_mirror {
                let mut m = live_m.clone();
                m.apply_batch(&eternal_nfs)
                    .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
                staged_mirror = Some(m);
            }
        }

        if mortal_wits.len() != mortal_nfs.len() {
            return Err(AnchorPowercallError::NullifierWitnessError(
                "mortal witness bucket set mismatch".into(),
            ));
        }
        let eternal_mirror_ref = staged_mirror.as_ref().or(self.prover_eternal_mirror.as_ref());
        for (exp, mut nfs) in mortal_nfs {
            nfs.sort_by(cmp_digest50);
            for nf in &nfs {
                if eternal_mirror_ref.is_some_and(|t| t.contains_nullifier(nf))
                    || staged_val.eternal_gap().contains_in_recent_delta_ring(nf)
                    || staged_val.contains_mortal_nullifier_any_live(nf)
                {
                    return Err(AnchorPowercallError::NullifierAlreadySpent);
                }
            }
            let wit = mortal_wits.get(&exp).ok_or_else(|| {
                AnchorPowercallError::NullifierWitnessError(format!("missing mortal witness for era {exp}"))
            })?;
            let (pre_root, pre_next_free) = match staged_val.bucket_for_expiry(exp) {
                Some(b) => (b.tree.root(), b.tree.next_free_idx()),
                None => {
                    let g = SortedGapTree::new(staged_val.mortal_wheel().nft_depth())
                        .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
                    (g.root(), g.next_free_idx())
                }
            };
            if wit.statement.nullifiers != nfs {
                return Err(AnchorPowercallError::NullifierWitnessError(
                    "mortal witness nullifiers mismatch frame".into(),
                ));
            }
            crate::stateless_gap::verify_batch_witness_stateless(
                staged_val.mortal_wheel().nft_depth(),
                &pre_root,
                pre_next_free,
                wit,
            )
            .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
            let local_wit = staged_val.to_mut()
                .insert_mortal(exp, &nfs)
                .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
            if local_wit.post_root != wit.post_root || local_wit.post_next_free_idx != wit.post_next_free_idx {
                return Err(AnchorPowercallError::NullifierWitnessError(
                    "mortal wheel post-root diverged from witness".into(),
                ));
            }
        }

        // Verb 4 (`HOST_IO`): stage reserve deltas & validate flash-sandwich floor!
        let mut staged_reserves = self.vault_reserves.clone();
        if let Some(flash) = frame.host_io.flash_sandwich {
            if is_zero_32(&flash.lock_key) || flash.borrowed_amount == 0 || flash.min_repay_amount == 0 {
                return Err(AnchorPowercallError::FlashSandwichViolation("zero flash parameter"));
            }
            // The kernel binds the lock key in the signed statement. Require
            // the named principal to leave this reserve during the frame.
            let borrowed = frame.host_io.token_deltas.iter()
                .filter(|d| d.asset_id == flash.borrowed_asset && d.signed_delta < 0)
                .try_fold(0u128, |sum, d| sum.checked_add(d.signed_delta.unsigned_abs()))
                .ok_or(AnchorPowercallError::ArithmeticOverflow)?;
            if borrowed != flash.borrowed_amount {
                return Err(AnchorPowercallError::FlashSandwichViolation("flash principal mismatch"));
            }
        }
        for td in &frame.host_io.token_deltas {
            let cur = staged_reserves.get(&td.asset_id).copied().unwrap_or(0);
            if td.signed_delta >= 0 {
                let next = cur
                    .checked_add(td.signed_delta as u128)
                    .ok_or(AnchorPowercallError::ArithmeticOverflow)?;
                staged_reserves.insert(td.asset_id, next);
            } else {
                let out = td.signed_delta.unsigned_abs();
                if out > cur {
                    return Err(AnchorPowercallError::InsufficientAnchorReserve {
                        asset_id: td.asset_id,
                        available: cur,
                        requested: out,
                    });
                }
                staged_reserves.insert(td.asset_id, cur - out);
            }
        }

        if let Some(flash) = frame.host_io.flash_sandwich {
            let before = self.vault_reserve(flash.min_repay_asset);
            let after = staged_reserves.get(&flash.min_repay_asset).copied().unwrap_or(0);
            // Same-asset repayments may replace the principal. For distinct
            // assets only a net increase of the repayment reserve counts.
            let base = if flash.borrowed_asset == flash.min_repay_asset {
                before.checked_sub(flash.borrowed_amount)
                    .ok_or(AnchorPowercallError::FlashSandwichViolation("loan exceeds initial reserve"))?
            } else {
                before
            };
            if after.saturating_sub(base) < flash.min_repay_amount {
                return Err(AnchorPowercallError::FlashSandwichViolation(
                    "flash sandwich repayment below minimum floor",
                ));
            }
        }

        // Verb 3 (`EMIT_COMMITS`): stage MMR append!
        let mut staged_tct = self.tct.clone();
        let post_state_root = staged_tct.append_batch(&frame.emit_commits.commitments);

        // Prepare the receipt against the staged roots.
        let eternal_burned = eternal_nfs.len();
        let mortal_burned = frame.burn_nullifiers.len() - eternal_burned;
        let commits_emitted = frame.emit_commits.commitments.len();

        let receipt = AnchorcallReceipt {
            statement_digest: stmt_digest,
            post_state_root,
            post_eternal_gap_root: staged_val.eternal_gap_root(),
            post_mortal_wheel_commit: staged_val.mortal_wheel_commit(),
            eternal_burned,
            mortal_burned,
            commits_emitted,
        };
        let signal = frame.host_io.public_ptlc_signal_digest;
        let staged_val = match staged_val {
            std::borrow::Cow::Owned(next) => Some(next),
            std::borrow::Cow::Borrowed(_) => None,
        };
        Ok((receipt, move || {
            if let Some(next) = staged_val {
                self.nullifier_validator = next;
            }
            if let Some(m) = staged_mirror {
                self.prover_eternal_mirror = Some(m);
            }
            self.tct = staged_tct;
            self.vault_reserves = staged_reserves;
            self.recent_roots.push_back((cur_era, post_state_root));
            while self.recent_roots.len() > self.max_recent_roots {
                self.recent_roots.pop_front();
            }
            if !is_zero_32(&signal) {
                self.emitted_ptlc_signals.insert(signal);
            }
        }))
    }

    // ---------------------------------------------------------------------------------------------
    // Upcall 1 (Synchronous): `powercall_consume_port`
    // ---------------------------------------------------------------------------------------------

    fn port_lookup_key(class_or_book_id: &[u8; 32], public_ctx_hash: &[u8; 32]) -> [u8; 32] {
        ts256_32(POWERCALL_PORT_DOMAIN, &[class_or_book_id, public_ctx_hash])
    }

    /// Certify an inbound verified DreggOS port (`.zolean`, `pqtlsn`, `UniformBlindVC`, or
    /// `IssuerHook`) into the portal so a host contract can consume it atomically in the same tx.
    pub fn register_certified_port(
        &mut self,
        kind: PowercallPortKind,
        class_or_book_id: [u8; 32],
        public_ctx_hash: [u8; 32],
        port_digest48: Digest48,
    ) -> Result<[u8; 32], AnchorPowercallError> {
        if is_zero_32(&class_or_book_id)
            || is_zero_32(&public_ctx_hash)
            || is_zero_48(&port_digest48)
        {
            return Err(AnchorPowercallError::ZeroSentinel("certified port field"));
        }
        let key = Self::port_lookup_key(&class_or_book_id, &public_ctx_hash);
        if self.certified_ports.contains_key(&key) || self.consumed_port_keys.contains(&key) {
            return Err(AnchorPowercallError::PortAlreadyConsumed);
        }
        self.certified_ports.insert(
            key,
            CertifiedPowercallPort {
                kind,
                class_or_book_id,
                public_ctx_hash,
                port_digest48,
                consumed: false,
            },
        );
        Ok(key)
    }

    /// **Synchronous Upcall (`powercall_consume_port`):**
    /// Atomically verifies and consumes a single-use verified `.zolean`, `pqtlsn`,
    /// `UniformBlindVC`, or `IssuerHook` port matching `(class_or_book_id,
    /// expected_public_ctx_hash)`, returning its `48 B` `DRGLINK/BUS/v1` [`Digest48`].
    pub fn powercall_consume_port(
        &mut self,
        class_or_book_id: [u8; 32],
        expected_public_ctx_hash: [u8; 32],
    ) -> Result<Digest48, AnchorPowercallError> {
        if is_zero_32(&class_or_book_id) || is_zero_32(&expected_public_ctx_hash) {
            return Err(AnchorPowercallError::ZeroSentinel("powercall_consume_port"));
        }
        let key = Self::port_lookup_key(&class_or_book_id, &expected_public_ctx_hash);
        if self.consumed_port_keys.contains(&key) {
            return Err(AnchorPowercallError::PortAlreadyConsumed);
        }
        let entry = self.certified_ports.get(&key).ok_or(AnchorPowercallError::PortNotFound)?;
        if entry.class_or_book_id != class_or_book_id
            || entry.public_ctx_hash != expected_public_ctx_hash
        {
            return Err(AnchorPowercallError::PortContextMismatch);
        }
        let digest = entry.port_digest48;
        self.certified_ports.remove(&key);
        self.consumed_port_keys.insert(key);
        Ok(digest)
    }

    // ---------------------------------------------------------------------------------------------
    // Upcall 2 (Asynchronous): `powercall_send_async` -> `SoonId`, `fulfill_powercall`, Timeout
    // ---------------------------------------------------------------------------------------------

    /// **Asynchronous Upcall (`powercall_send_async` -> `SoonId`):**
    /// Escrows `attached_amount` of `attached_asset` from `caller`, mints a canonical `48 B`
    /// `DRGLINK/BUS/v1` outbound request port, and schedules a `HierarchicalClockWheel` timeout
    /// entry at `expiry_era` guaranteeing automatic timeout refund if unfulfilled.
    pub fn powercall_send_async(
        &mut self,
        req: AsyncPowercallRequest,
    ) -> Result<AsyncPowercallHandle, AnchorPowercallError> {
        if is_zero_32(&req.caller)
            || is_zero_32(&req.target_cell_or_class)
            || is_zero_32(&req.method_tag)
            || is_zero_32(&req.callback_target)
            || req.bus_salt == [0u64; 4]
        {
            return Err(AnchorPowercallError::ZeroSentinel("powercall_send_async"));
        }
        let cur_era = self.current_era();
        if req.expiry_era <= cur_era || req.expiry_era - cur_era >= CLOCK_WHEEL_SPAN {
            return Err(AnchorPowercallError::MortalWindowViolation {
                expiry_era: req.expiry_era,
                current_era: cur_era,
            });
        }
        let soon_id = self.next_soon_id;
        let next_id = soon_id
            .checked_add(1)
            .ok_or(AnchorPowercallError::SoonIdExhausted)?;

        // Check caller balance before mutating anything.
        if req.attached_amount > 0 {
            let avail = self.caller_balance(&req.caller, req.attached_asset);
            if avail < req.attached_amount {
                return Err(AnchorPowercallError::InsufficientAnchorReserve {
                    asset_id: req.attached_asset,
                    available: avail,
                    requested: req.attached_amount,
                });
            }
        }

        let request_port_commit48 = req.request_port_commit48(soon_id);
        let wheel_entry = PowercallTimeoutEntry {
            soon_id,
            request_port_commit48,
            attached_asset: req.attached_asset,
            attached_amount: req.attached_amount,
        };
        let mut staged_wheel = self.powercall_wheel.clone();
        staged_wheel
            .schedule(req.expiry_era, wheel_entry)
            .map_err(AnchorPowercallError::ClockWheel)?;

        // Commit escrow, wheel, and SoonId record atomically.
        if req.attached_amount > 0 {
            let esc = self.escrowed_powercall_assets.entry(req.attached_asset).or_insert(0);
            *esc = esc.checked_add(req.attached_amount).ok_or(AnchorPowercallError::ArithmeticOverflow)?;
            // Balance and wheel admission were checked above. Nothing fallible remains.
            *self.caller_balances.get_mut(&(req.caller, req.attached_asset)).expect("checked") -= req.attached_amount;
        }
        self.powercall_wheel = staged_wheel;
        self.next_soon_id = next_id;
        let expiry_era = req.expiry_era;
        self.async_powercalls.insert(
            soon_id,
            AsyncPowercallRecord {
                soon_id,
                request: req,
                request_port_commit48,
                status: PowercallStatus::Pending,
            },
        );
        Ok(AsyncPowercallHandle {
            soon_id,
            request_port_commit48,
            expiry_era,
            wheel_commit: self.powercall_wheel.commit(),
        })
    }

    /// **Zoe-Offer-Safe Callback Fulfillment (`fulfill_powercall`):**
    /// Delivers `return_amount` of `return_asset` to `callback_target` (enforcing strict
    /// `return_amount >= min_return_floor` AND `current_era < expiry_era`), verifies the Lair's
    /// response proof over `(soon_id, request_port_commit48, response_port_digest, return_amount)`,
    /// and releases the escrowed `attached_amount` to `target_cell_or_class`.
    pub fn fulfill_powercall<F>(
        &mut self,
        soon_id: SoonId,
        return_amount: u128,
        response_port_digest: Digest48,
        verify_fulfillment_proof: F,
    ) -> Result<PowercallFulfillment, AnchorPowercallError>
    where
        F: FnOnce(SoonId, &Digest48, &Digest48, u128) -> bool,
    {
        if is_zero_48(&response_port_digest) {
            return Err(AnchorPowercallError::ZeroSentinel("response_port_digest"));
        }
        let cur_era = self.current_era();
        let rec = self
            .async_powercalls
            .get(&soon_id)
            .ok_or(AnchorPowercallError::UnknownSoonId(soon_id))?;
        if rec.status != PowercallStatus::Pending {
            return Err(AnchorPowercallError::PowercallNotPending(soon_id));
        }
        if cur_era >= rec.request.expiry_era {
            return Err(AnchorPowercallError::PowercallExpired {
                soon_id,
                expiry_era: rec.request.expiry_era,
                current_era: cur_era,
            });
        }
        // Zoe offer safety: caller MUST receive at least `min_return_floor`!
        if return_amount < rec.request.min_return_floor {
            return Err(AnchorPowercallError::OfferSafetyFloorViolated {
                min_return_floor: rec.request.min_return_floor,
                got: return_amount,
            });
        }
        let target = rec.request.target_cell_or_class;
        let callback_target = rec.request.callback_target;
        let attached_asset = rec.request.attached_asset;
        let attached_amount = rec.request.attached_amount;
        let return_asset = rec.request.return_asset;

        let mut payouts = PowercallPayouts::default();
        payouts.release(self, target, attached_asset, attached_amount)?;
        payouts.credit(self, callback_target, return_asset, return_amount)?;
        if !verify_fulfillment_proof(
            soon_id,
            &rec.request_port_commit48,
            &response_port_digest,
            return_amount,
        ) {
            return Err(AnchorPowercallError::ProofRejected("powercall fulfillment proof rejected"));
        }

        payouts.apply(self);
        let rec_mut = self.async_powercalls.get_mut(&soon_id).expect("checked");
        rec_mut.status = PowercallStatus::Fulfilled {
            return_amount,
            response_port_digest,
        };
        Ok(PowercallFulfillment {
            soon_id,
            callback_target,
            return_asset,
            return_amount,
            response_port_digest,
        })
    }

    /// Monotonically advance the portal era to `new_era`, evicting expired mortal nullifier buckets
    /// AND automatically refunding every timed-out unfulfilled asynchronous `Powercall` to its
    /// caller in `O(1)` amortized wheel time (`0` retained bytes for expired entries!).
    pub fn advance_era(&mut self, new_era: u64) -> Result<Vec<PowercallTimeoutRefund>, AnchorPowercallError> {
        let mut staged_val = self.nullifier_validator.clone();
        staged_val
            .advance_era(new_era)
            .map_err(|e| AnchorPowercallError::NullifierWitnessError(format!("{e:?}")))?;
        let mut staged_wheel = self.powercall_wheel.clone();
        let evicted = staged_wheel
            .advance_to(new_era)
            .map_err(AnchorPowercallError::ClockWheel)?;

        let mut payouts = PowercallPayouts::default();
        let mut refunds = Vec::new();
        for entry in evicted {
            let soon_id = entry.payload.soon_id;
            if let Some(rec) = self.async_powercalls.get(&soon_id) {
                if rec.status == PowercallStatus::Pending {
                    let amt = rec.request.attached_amount;
                    let asset = rec.request.attached_asset;
                    let caller = rec.request.caller;
                    payouts.release(self, caller, asset, amt)?;
                    refunds.push(PowercallTimeoutRefund {
                        soon_id,
                        caller,
                        attached_asset: asset,
                        refunded_amount: amt,
                        evicted_at_era: new_era,
                    });
                }
            }
        }
        // Publish statuses only after the whole refund batch fits.
        payouts.apply(self);
        for refund in &refunds {
            self.async_powercalls.get_mut(&refund.soon_id).expect("checked").status =
                PowercallStatus::TimedOutRefunded { refunded_era: new_era };
        }
        self.nullifier_validator = staged_val;
        self.powercall_wheel = staged_wheel;
        Ok(refunds)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sorted_gap_nft::digest50_from_u64;

    #[test]
    fn anchorcall_4verb_downcall_executes_atomically_and_enforces_global_nullifiers_and_flash_floor() {
        let vk_kernel = [0xAA; 32];
        let mut portal = AnchorPortalHost::new(vk_kernel, 16, 6, true).unwrap();
        portal.credit_vault_reserve(1, 10_000).unwrap();

        let nf_et = digest50_from_u64(101);
        let nf_m16 = digest50_from_u64(202);
        let cm_out = digest50_from_u64(303);
        let ptlc_sig = [0x55; 32];

        let frame = AnchorcallFrame {
            vk_kernel,
            read_roots: portal.current_read_roots(),
            burn_nullifiers: vec![
                AnchorcallNullifierBurn { nullifier: nf_et, class: NullifierClass::Eternal },
                AnchorcallNullifierBurn { nullifier: nf_m16, class: NullifierClass::Mortal(16) },
            ],
            emit_commits: AnchorcallEmitCommits {
                commitments: vec![cm_out],
                da_payload_root: [0xDA; 32],
            },
            host_io: AnchorcallHostIo {
                token_deltas: vec![
                    AnchorcallTokenDelta { asset_id: 1, signed_delta: -500 },
                    AnchorcallTokenDelta { asset_id: 2, signed_delta: 750 },
                ],
                flash_sandwich: Some(AnchorcallFlashSandwich {
                    lock_key: [0xF1; 32],
                    borrowed_asset: 1,
                    borrowed_amount: 500,
                    min_repay_asset: 2,
                    min_repay_amount: 700,
                }),
                public_ptlc_signal_digest: ptlc_sig,
            },
        };
        let (et_wit, m_wits) = portal.prepare_burn_witnesses(&frame.burn_nullifiers).unwrap();

        // 1. Bad VK_KERNEL proof leaves entire portal state untouched!
        let root_before = portal.current_state_root();
        assert_eq!(
            portal.execute_anchorcall(&frame, et_wit.as_ref(), &m_wits, |_, _| false),
            Err(AnchorPowercallError::ProofRejected("VK_KERNEL proof rejected"))
        );
        assert_eq!(portal.current_state_root(), root_before);
        assert_eq!(portal.vault_reserve(1), 10_000);

        // 2. Flash sandwich shortfall (< min_repay_amount) is rejected transactionally!
        let mut bad_flash = frame.clone();
        bad_flash.host_io.flash_sandwich.as_mut().unwrap().min_repay_amount = 800;
        assert!(matches!(
            portal.execute_anchorcall(&bad_flash, et_wit.as_ref(), &m_wits, |_, _| true),
            Err(AnchorPowercallError::FlashSandwichViolation(_))
        ));
        assert_eq!(portal.vault_reserve(1), 10_000);

        // An offsetting withdrawal reduces the net repayment. These cases
        // exercise reserve accounting without a nullifier witness.
        let mut net = frame.clone();
        net.burn_nullifiers.clear();
        net.host_io.token_deltas.push(AnchorcallTokenDelta { asset_id: 2, signed_delta: -51 });
        assert!(matches!(portal.execute_anchorcall(&net, None, &BTreeMap::new(), |_, _| true),
            Err(AnchorPowercallError::FlashSandwichViolation(_))));
        net.host_io.token_deltas.pop();
        net.host_io.flash_sandwich.as_mut().unwrap().borrowed_amount = 499;
        assert!(matches!(portal.execute_anchorcall(&net, None, &BTreeMap::new(), |_, _| true),
            Err(AnchorPowercallError::FlashSandwichViolation(_))));
        assert_eq!(portal.current_state_root(), root_before);
        assert_eq!(portal.vault_reserve(1), 10_000);

        // 3. Valid 4-verb downcall commits atomically!
        let receipt = portal
            .execute_anchorcall(&frame, et_wit.as_ref(), &m_wits, |vk, _| *vk == vk_kernel)
            .unwrap();
        assert_eq!(receipt.eternal_burned, 1);
        assert_eq!(receipt.mortal_burned, 1);
        assert_eq!(receipt.commits_emitted, 1);
        assert_eq!(portal.vault_reserve(1), 9_500);
        assert_eq!(portal.vault_reserve(2), 750);
        assert!(portal.has_ptlc_signal(&ptlc_sig));

        // 4. Cross-namespace replay of `nf_m16` as Eternal MUST be rejected!
        let cross_frame = AnchorcallFrame {
            vk_kernel,
            read_roots: portal.current_read_roots(),
            burn_nullifiers: vec![AnchorcallNullifierBurn {
                nullifier: nf_m16,
                class: NullifierClass::Eternal,
            }],
            emit_commits: AnchorcallEmitCommits {
                commitments: vec![],
                da_payload_root: [0u8; 32],
            },
            host_io: AnchorcallHostIo::default(),
        };
        let (cross_et, cross_m) = portal.prepare_burn_witnesses(&cross_frame.burn_nullifiers).unwrap();
        assert_eq!(
            portal.execute_anchorcall(&cross_frame, cross_et.as_ref(), &cross_m, |_, _| true),
            Err(AnchorPowercallError::NullifierAlreadySpent)
        );
    }

    #[test]
    fn refused_powercall_accounting_preserves_funds_and_pending_calls() {
        let caller = [1; 32];
        let target = [2; 32];
        let request = AsyncPowercallRequest {
            caller, target_cell_or_class: target, method_tag: [3; 32], payload: vec![],
            attached_asset: 1, attached_amount: 1, return_asset: 1, min_return_floor: 0,
            expiry_era: 25, callback_target: target, bus_salt: [1, 2, 3, 4],
        };
        let mut portal = AnchorPortalHost::new([4; 32], 10, 6, false).unwrap();
        portal.credit_caller_balance(caller, 1, 2).unwrap();
        portal.escrowed_powercall_assets.insert(1, u128::MAX);
        let wheel = portal.powercall_wheel_commit();
        assert_eq!(portal.powercall_send_async(request.clone()).unwrap_err(), AnchorPowercallError::ArithmeticOverflow);
        assert_eq!(portal.caller_balance(&caller, 1), 2);
        assert_eq!(portal.powercall_wheel_commit(), wheel);
        portal.escrowed_powercall_assets.clear();
        let first = portal.powercall_send_async(request.clone()).unwrap().soon_id;
        assert_eq!(first, 1);
        let second = portal.powercall_send_async(request).unwrap().soon_id;

        // Target and callback alias. Both credits fit separately, but not together.
        portal.credit_caller_balance(target, 1, u128::MAX - 1).unwrap();
        assert_eq!(portal.fulfill_powercall(first, 1, [7; 48], |_, _, _, _| panic!("premature callback")).unwrap_err(),
            AnchorPowercallError::ArithmeticOverflow);
        assert_eq!(portal.caller_balance(&target, 1), u128::MAX - 1);
        assert_eq!(portal.escrowed_powercall_assets[&1], 2);

        let mut alias = portal.clone();
        alias.caller_balances.insert((target, 1), u128::MAX - 2);
        assert!(alias.fulfill_powercall(first, 1, [7; 48], |_, _, _, _| false).is_err());
        assert_eq!(alias.caller_balance(&target, 1), u128::MAX - 2);
        assert_eq!(alias.escrowed_powercall_assets[&1], 2);
        alias.fulfill_powercall(first, 1, [7; 48], |_, _, _, _| true).unwrap();
        assert_eq!(alias.caller_balance(&target, 1), u128::MAX);
        assert_eq!(alias.escrowed_powercall_assets[&1], 1);

        // First refund would fit. A second must leave even the first pending.
        portal.credit_caller_balance(caller, 1, u128::MAX - 1).unwrap();
        let wheel = portal.powercall_wheel_commit();
        assert_eq!(portal.advance_era(25).unwrap_err(), AnchorPowercallError::ArithmeticOverflow);
        assert_eq!(portal.current_era(), 10);
        assert_eq!(portal.powercall_wheel_commit(), wheel);
        assert_eq!(portal.caller_balance(&caller, 1), u128::MAX - 1);
        assert_eq!(portal.escrowed_powercall_assets[&1], 2);
        for id in [first, second] {
            assert_eq!(portal.async_powercall(id).unwrap().status, PowercallStatus::Pending);
        }
        portal.caller_balances.insert((caller, 1), 0);
        assert_eq!(portal.advance_era(25).unwrap().len(), 2);
        assert_eq!(portal.caller_balance(&caller, 1), 2);
        assert_eq!(portal.escrowed_powercall_assets[&1], 0);
        assert!(portal.advance_era(26).unwrap().is_empty());
    }

    #[test]
    fn powercall_sync_consume_port_and_async_zoe_offer_safe_clock_wheel_refund() {
        let mut portal = AnchorPortalHost::new([0xBB; 32], 10, 6, true).unwrap();

        // 1. Synchronous `powercall_consume_port`: exact Digest48, single-use replay rejection!
        let class_id = [0x11; 32];
        let ctx_hash = [0x22; 32];
        let port48 = drglink_bus_commit48(SCHEMA_POWERCALL_PORT_V1, [1, 2, 3, 4], [9, 8, 7, 6]);
        portal
            .register_certified_port(PowercallPortKind::Zolean, class_id, ctx_hash, port48)
            .unwrap();
        // Wrong context rejected!
        assert_eq!(
            portal.powercall_consume_port(class_id, [0x23; 32]),
            Err(AnchorPowercallError::PortNotFound)
        );
        // Honest consume returns exact 48 B Digest48!
        assert_eq!(portal.powercall_consume_port(class_id, ctx_hash).unwrap(), port48);
        assert!(portal.certified_ports.is_empty());
        assert_eq!(portal.consumed_port_keys.len(), 1);
        assert_eq!(portal.register_certified_port(PowercallPortKind::Zolean, class_id, ctx_hash, port48),
            Err(AnchorPowercallError::PortAlreadyConsumed));
        // Second consume unconditionally rejected!
        assert_eq!(
            portal.powercall_consume_port(class_id, ctx_hash),
            Err(AnchorPowercallError::PortAlreadyConsumed)
        );

        // 2. Asynchronous `powercall_send_async` -> `SoonId`, Zoe offer safety, & ClockWheel refund!
        let caller = [0xC1; 32];
        let target_cell = [0xC2; 32];
        let callback = [0xC3; 32];
        portal.credit_caller_balance(caller, 1, 1_000).unwrap();

        let h1 = portal
            .powercall_send_async(AsyncPowercallRequest {
                caller,
                target_cell_or_class: target_cell,
                method_tag: [0x44; 32],
                payload: b"swap_exact_in".to_vec(),
                attached_asset: 1,
                attached_amount: 400,
                return_asset: 2,
                min_return_floor: 900,
                expiry_era: 25,
                callback_target: callback,
                bus_salt: [11, 22, 33, 44],
            })
            .unwrap();
        assert_eq!(h1.soon_id, 1);
        assert_eq!(portal.caller_balance(&caller, 1), 600);

        // Zoe offer safety: delivering 899 < min_return_floor (900) MUST fail!
        let resp_dig = [0x77; BIN_DIGEST_BYTES];
        assert_eq!(
            portal.fulfill_powercall(h1.soon_id, 899, resp_dig, |_, _, _, _| true),
            Err(AnchorPowercallError::OfferSafetyFloorViolated {
                min_return_floor: 900,
                got: 899,
            })
        );
        // Honest fulfillment >= 900 settles escrow to target and return_amount to callback!
        let ful = portal
            .fulfill_powercall(h1.soon_id, 950, resp_dig, |id, _, _, amt| id == 1 && amt == 950)
            .unwrap();
        assert_eq!(ful.return_amount, 950);
        assert_eq!(portal.caller_balance(&target_cell, 1), 400);
        assert_eq!(portal.caller_balance(&callback, 2), 950);
        // Replay fulfill refused!
        assert_eq!(
            portal.fulfill_powercall(h1.soon_id, 950, resp_dig, |_, _, _, _| true),
            Err(AnchorPowercallError::PowercallNotPending(h1.soon_id))
        );

        // 3. Second async powercall that is NOT fulfilled -> automatic ClockWheel timeout refund!
        let h2 = portal
            .powercall_send_async(AsyncPowercallRequest {
                caller,
                target_cell_or_class: target_cell,
                method_tag: [0x55; 32],
                payload: b"slow_intent".to_vec(),
                attached_asset: 1,
                attached_amount: 600,
                return_asset: 2,
                min_return_floor: 1_500,
                expiry_era: 20,
                callback_target: callback,
                bus_salt: [55, 66, 77, 88],
            })
            .unwrap();
        assert_eq!(h2.soon_id, 2);
        assert_eq!(portal.caller_balance(&caller, 1), 0);

        // Advance to era 19: still live (no refund yet).
        assert!(portal.advance_era(19).unwrap().is_empty());
        assert_eq!(portal.caller_balance(&caller, 1), 0);

        // Advance to era 20: ClockWheel evicts `h2` and automatically refunds 600 to `caller`!
        let refunds = portal.advance_era(20).unwrap();
        assert_eq!(refunds.len(), 1);
        assert_eq!(refunds[0].soon_id, h2.soon_id);
        assert_eq!(refunds[0].refunded_amount, 600);
        assert_eq!(portal.caller_balance(&caller, 1), 600);
        // Advance past `h1`'s expiry era (25): already fulfilled so ZERO double refund, 0 bytes retained!
        assert!(portal.advance_era(25).unwrap().is_empty());
        assert_eq!(portal.caller_balance(&caller, 1), 600);
        assert_eq!(portal.powercall_wheel_live_bytes(), 0);
        let mut wrong = h1;
        wrong.request_port_commit48[0] ^= 1;
        assert!(portal.take_expired_receipt(&wrong).is_none());
        for handle in [h1, h2] {
            assert!(portal.take_expired_receipt(&handle).is_some());
            assert!(portal.take_expired_receipt(&handle).is_none());
            assert_eq!(portal.fulfill_powercall(handle.soon_id, 950, resp_dig, |_, _, _, _| true),
                Err(AnchorPowercallError::UnknownSoonId(handle.soon_id)));
        }
        assert!(portal.async_powercalls.is_empty());
    }
}

#[cfg(test)]
mod stitched;
