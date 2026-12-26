//! Unified Constrained, Lattice-Narrowing (`LVar`), Remotely-Pipelinable `Soonvar<T>`
//! & Standing Multi-Fire Reactivity (`EventStream` + `ReactiveTrigger`).
//!
//! Written after Lean `PanZk.Bushel.Soonvar`, matching its `SoonPortHeader` 24-word canonical
//! `TurboSHAKE256` (`ts12`) sponge payload and `membraneStackRoot` word-for-word (`Soonvar.Kat`).
//! It consolidates the legacy split
//! between `captp_vat::ZkPromise` and `IdealVatWorld::PendingHole` into ONE canonical type:
//!
//! 1. **Canonical `48 B` `DRGLINK/BUS/v1` [`SoonPortHeader`]:**
//!    Commits `(soon_id, mode: Arg | CalleeTarget, constraint_book_vk, full_membrane_root_32B,
//!    open_era, expiry_era, stapled_value_digest, lattice_bound_digest)` directly inside the
//!    verified statement (zero 64-bit truncation, unstrippable membrane union, bound outputs).
//! 2. **Both Argument AND Callee-Target Pipelining ([`Soonvar::call_on_soon`]):**
//!    Invoke operations *on* an unresolved `Soonvar<SwissCap>` callee capability as well as
//!    passing unresolved `Soonvar` arguments, propagating transitive membranes and causal edges.
//! 3. **All 7 Constraint Modes ([`SoonConstraint`]) + `@confluent` Monotonic Lattice Narrowing:**
//!    `(i)` `SemVmBook` refinement predicate, `(ii)` provenance pin, `(iii)` dual causal
//!    lightcone + `[open_era, expiry_era]` `ClockWheel` window, `(iv)` stapled `Pool5CellValuePort`
//!    bounty/grief-bond, `(v)` veiled `DRGRABE1` policy digest, `(vi)` cross-`Soonvar` conservation
//!    / 1-of-K race, `(vii)` `@confluent` interval narrowing (`IntervalBound::join` `⊔` triggering
//!    early downstream guards and collapsing immediately to `BrokenReason::Unsatisfiable` on empty
//!    intersection) + transitive `ClockWheel` expiry -> `BrokenReason` cascade.
//! 4. **Standing Multi-Fire Reactivity ([`EventStream`] + [`ReactiveTrigger`]):**
//!    Append-only hash-chained event streams paired with standing multi-fire triggers backed by
//!    [`SlidingReactionBitmap512`] that fire repeatedly for `seq > cursor_seq` without dying
//!    after 1 shot, plus `PrefixRadixUmem::diff_since` spatial event emission.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::marker::PhantomData;

use dsig_binfield::BinDigest;
use dsig_field::keccak::turboshake256;

use crate::bushel_host::{BushelId, Digest50, PrincipalId, Target, words_bytes};
use crate::captp_vat::{MembraneId, MembraneRegistry, SwissCap, VatId, VatOp, merge_membrane_stacks};
use crate::prefix_umem::{PrefixRadixUmem, RegionScope, UmemDiffEntry};
use crate::zolean::{BusPortDir, ZoleanBusPort};
use crate::{bus_commit256_to_digest48, bus_port_commit_256, drglink_bus_commit48, ts12};

/// Canonical `DRGLINK/BUS/v1` schema ID for `Soonvar` ports (`"SOONVR01"` LE),
/// matching `PanZk.Bushel.Soonvar.schemaSoonvarPortV1`.
pub const SCHEMA_SOONVAR_PORT_V1: u64 = 0x3130_5256_4E4F_4F53;

/// Domain separator for `SoonPortHeader` payload hashing (`"SOONHDR1"` LE),
/// matching `PanZk.Bushel.Soonvar.domSoonHeader`.
pub const DOM_SOON_HEADER: u64 = 0x3152_4448_4E4F_4F53;

/// Domain separator for full 256-bit membrane-stack root (`"SOONMEM1"` LE),
/// matching `PanZk.Bushel.Soonvar.domSoonMembraneRoot`.
pub const DOM_SOON_MEMBRANE_ROOT: u64 = 0x314D_454D_4E4F_4F53;

/// Default `ClockWheel` bucket stride (eras per bucket) for O(1) expiry bucket indexing.
pub const DEFAULT_SOON_BUCKET_STRIDE: u64 = 64;

/// Maximum membrane stack depth admitted on a `Soonvar` boundary (anti-DoS admission cap).
pub const MAX_SOON_MEMBRANE_STACK: usize = 64;

/// Unique monotonically allocated `Soonvar` identifier (never overwritten once allocated).
pub type SoonId = u64;

/// Typed errors raised by `Soonvar` / `SoonTable` / standing reactivity operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SoonError {
    IdExhausted,
    DuplicateSoonId(SoonId),
    UnknownSoonId(SoonId),
    AlreadySettled(SoonId),
    AlreadyBroken(BrokenReason),
    HeaderMismatch(&'static str),
    MembraneRevoked(MembraneId),
    MembraneNotFound(MembraneId),
    MembraneStackOverflow,
    MembraneStripped(MembraneId),
    OutsideEraWindow { open_era: u64, expiry_era: u64, now_era: u64 },
    IntervalViolation { value: i128, bound: IntervalBound },
    /// A `Soonvar` this one depends on has not resolved.
    DependencyUnresolved(SoonId),
    ConstraintRefused(&'static str),
    CrossSoonConservationViolation { expected_sum: i128, actual_sum: i128 },
    BusSaltZero,
    StreamMismatch,
    EventReplayedOrStale { cursor_seq: u64, event_seq: u64 },
    TriggerInactive(u64),
    UnknownTrigger(u64),
}

/// The records whose values `id` adds to its own for a conserved sum.
fn sum_peers(constraints: &[SoonConstraint], id: SoonId) -> impl Iterator<Item = SoonId> + '_ {
    let named = |c: &SoonConstraint| match c {
        SoonConstraint::CrossSoonRace { required_conserved_sum: Some(_), peer_soon_ids, .. } => peer_soon_ids.clone(),
        _ => vec![],
    };
    constraints.iter().flat_map(named).filter(move |p| *p != id)
}

fn ts256_32(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(tag.len() + 64);
    buf.extend_from_slice(&(tag.len() as u64).to_le_bytes());
    buf.extend_from_slice(tag);
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, 0x1F, &mut out);
    out
}

fn bytes32_to_words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn words4_to_bytes32(w: [u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, word) in w.into_iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&word.to_le_bytes());
    }
    out
}

/// Split a 50-byte `Digest50` into 7 little-endian 64-bit words, matching `PanZk.Bushel.Soonvar.d50Words`.
pub fn d50_words(d: &Digest50) -> [u64; 7] {
    core::array::from_fn(|k| {
        let start = 8 * k;
        let end = (start + 8).min(50);
        let mut buf = [0u8; 8];
        buf[..end - start].copy_from_slice(&d[start..end]);
        u64::from_le_bytes(buf)
    })
}

/// Sponge-absorb a finite slice of 64-bit words 4 words at a time through `ts12`,
/// matching `PanZk.Bushel.Soonvar.spongeFoldWords` word-for-word.
///
/// A tail of one, two or three words is padded with zeros and its count; a slice whose length is a multiple of
/// four gets no closing block. The fold by itself does not separate lengths: `[w]` and `[w, 0, 0, 1]` give one
/// digest from one accumulator. It is private for that reason, and each caller fixes the length:
/// [`SoonPortHeader::payload_words`] folds a `[u64; 24]`, and [`full_membrane_stack_root`] puts the length in the
/// first accumulator.
fn sponge_fold_words(mut acc: [u64; 4], words: &[u64]) -> [u64; 4] {
    let mut chunks = words.chunks_exact(4);
    for c in &mut chunks {
        acc = ts12([acc[0], acc[1], acc[2], acc[3], c[0], c[1], c[2], c[3]]);
    }
    match chunks.remainder() {
        [] => acc,
        &[w0] => ts12([acc[0], acc[1], acc[2], acc[3], w0, 0, 0, 1]),
        &[w0, w1] => ts12([acc[0], acc[1], acc[2], acc[3], w0, w1, 0, 2]),
        &[w0, w1, w2] => ts12([acc[0], acc[1], acc[2], acc[3], w0, w1, w2, 3]),
        _ => unreachable!(),
    }
}

/// Canonical full 256-bit digest over a transitive membrane stack (zero 64-bit truncation!),
/// matching `PanZk.Bushel.Soonvar.membraneStackRoot`.
///
/// The length of the stack is the second word of the first accumulator, so stacks of different lengths start from
/// different accumulators. The root of the empty stack is that accumulator itself,
/// `(DOM_SOON_MEMBRANE_ROOT, 0, 0, 0)`.
pub fn full_membrane_stack_root(membranes: &[MembraneId]) -> [u8; 32] {
    words4_to_bytes32(sponge_fold_words(
        [DOM_SOON_MEMBRANE_ROOT, membranes.len() as u64, 0, 0],
        membranes,
    ))
}

/// Whether a pipelined call passes a `Soonvar` as an argument or invokes an operation *on* an
/// unresolved `Soonvar<Cap>` callee target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PipelineMode {
    Arg,
    CalleeTarget,
}

impl PipelineMode {
    pub fn tag(self) -> u64 {
        match self {
            Self::Arg => 0,
            Self::CalleeTarget => 1,
        }
    }
}

/// Canonical `48 B` `DRGLINK/BUS/v1` `SoonPortHeader` committing every security-critical field of
/// a `Soonvar` directly inside its verified statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SoonPortHeader {
    pub soon_id: SoonId,
    pub mode: PipelineMode,
    pub constraint_book_vk: Digest50,
    /// Full 256-bit (`32 B`) commitment over the complete transitive membrane stack.
    pub full_membrane_root: [u8; 32],
    pub open_era: u64,
    pub expiry_era: u64,
    /// 256-bit digest of any stapled `Pool5CellValuePort` bounty/grief-bond note (`[0; 32]` if none).
    pub stapled_value_digest: [u8; 32],
    /// 256-bit digest of the initial/current `@confluent` lattice bound (`IntervalBound`).
    pub lattice_bound_digest: [u8; 32],
}

impl SoonPortHeader {
    /// The 24 canonical 64-bit words of this header, matching `PanZk.Bushel.Soonvar.SoonPortHeader.canonicalWords`.
    pub fn canonical_words(&self) -> [u64; 24] {
        let mem = bytes32_to_words4(&self.full_membrane_root);
        let stp = bytes32_to_words4(&self.stapled_value_digest);
        let lat = bytes32_to_words4(&self.lattice_bound_digest);
        let vk = d50_words(&self.constraint_book_vk);
        [
            DOM_SOON_HEADER,
            self.soon_id,
            self.mode.tag(),
            self.open_era,
            self.expiry_era,
            mem[0],
            mem[1],
            mem[2],
            mem[3],
            stp[0],
            stp[1],
            stp[2],
            stp[3],
            lat[0],
            lat[1],
            lat[2],
            lat[3],
            vk[0],
            vk[1],
            vk[2],
            vk[3],
            vk[4],
            vk[5],
            vk[6],
        ]
    }

    /// Canonical 256-bit (`4 x u64`) payload words binding EVERY field of this header,
    /// matching `PanZk.Bushel.Soonvar.SoonPortHeader.payload` word-for-word on `ts12`.
    pub fn payload_words(&self) -> [u64; 4] {
        sponge_fold_words(
            [DOM_SOON_HEADER, SCHEMA_SOONVAR_PORT_V1, 0, 0],
            &self.canonical_words(),
        )
    }

    /// Compute the canonical salted `48 B` `DRGLINK/BUS/v1` port (`ZoleanBusPort`), `256`-bit
    /// in-circuit commitment, and lifted `48 B` commitment.
    pub fn commit_port(
        &self,
        direction: BusPortDir,
        salt: [u64; 4],
    ) -> Result<(ZoleanBusPort, [u64; 4], BinDigest), SoonError> {
        if salt == [0u64; 4] {
            return Err(SoonError::BusSaltZero);
        }
        let payload = self.payload_words();
        let commit48 = drglink_bus_commit48(SCHEMA_SOONVAR_PORT_V1, payload, salt);
        let commit256 = bus_port_commit_256(SCHEMA_SOONVAR_PORT_V1, payload, salt);
        let lifted48 = bus_commit256_to_digest48(SCHEMA_SOONVAR_PORT_V1, commit256);
        let port = ZoleanBusPort {
            direction,
            schema: SCHEMA_SOONVAR_PORT_V1,
            commit: commit48,
        };
        Ok((port, commit256, lifted48))
    }

    /// Verify that `port` authentically opens to `self` under `salt`.
    pub fn verify_port(&self, port: &ZoleanBusPort, salt: [u64; 4]) -> bool {
        if salt == [0u64; 4] || port.schema != SCHEMA_SOONVAR_PORT_V1 {
            return false;
        }
        let expected = drglink_bus_commit48(SCHEMA_SOONVAR_PORT_V1, self.payload_words(), salt);
        port.commit == expected
    }
}

/// `@confluent` monotonic interval lattice (`LVar`: `[lo, hi]` with `Unbounded` top and `Empty`
/// bottom collapsing immediately to [`BrokenReason::Unsatisfiable`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntervalBound {
    Unbounded,
    Range { lo: i128, hi: i128 },
    Empty,
}

impl IntervalBound {
    /// Construct a closed interval `[lo, hi]`, collapsing `lo > hi` directly to `Empty`.
    pub fn range(lo: i128, hi: i128) -> Self {
        if lo <= hi {
            Self::Range { lo, hi }
        } else {
            Self::Empty
        }
    }

    /// Commutative, associative, idempotent lattice join `a ⊔ b` (interval intersection).
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unbounded, b) => b,
            (a, Self::Unbounded) => a,
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => {
                Self::range(l1.max(l2), h1.min(h2))
            }
        }
    }

    pub fn contains(self, x: i128) -> bool {
        match self {
            Self::Unbounded => true,
            Self::Empty => false,
            Self::Range { lo, hi } => lo <= x && x <= hi,
        }
    }

    /// True iff every admissible value in `self` is guaranteed `>= threshold`, allowing early
    /// downstream guard activation before full resolution!
    pub fn triggers_lower_guard(self, threshold: i128) -> bool {
        matches!(self, Self::Range { lo, .. } if lo >= threshold)
    }

    pub fn digest(&self) -> [u8; 32] {
        match *self {
            Self::Unbounded => ts256_32(b"DRGLINK/SOON/LVAR/UNBOUNDED/v1", &[]),
            Self::Empty => ts256_32(b"DRGLINK/SOON/LVAR/EMPTY/v1", &[]),
            Self::Range { lo, hi } => ts256_32(
                b"DRGLINK/SOON/LVAR/RANGE/v1",
                &[&lo.to_le_bytes(), &hi.to_le_bytes()],
            ),
        }
    }
}

/// Terminal broken reason for a `Soonvar` (monotone: once broken, can never resolve!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BrokenReason {
    Expired { at_era: u64 },
    Unsatisfiable,
    MembraneRevoked(MembraneId),
    UpstreamBroken(SoonId),
    RaceLost(SoonId),
    ConstraintRefused(&'static str),
}

/// All 7 canonical `Soonvar` constraint modes:
/// `(i)` `SemVmBookPredicate`, `(ii)` `ProvenancePin`, `(iii)` `LightconeWindow`,
/// `(iv)` `StapledPool5Bounty`, `(v)` `VeiledRabePolicy`, `(vi)` `CrossSoonRace`,
/// `(vii)` `ConfluentLattice`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SoonConstraint {
    /// (i) `SemVmBook` refinement predicate `P(x)` bound to `book_vk` and region selector.
    SemVmBookPredicate {
        book_vk: Digest50,
        predicate_selector: u64,
        expected_predicate_tag: u64,
    },
    /// (ii) Provenance book / capability-holder pin.
    ProvenancePin {
        book_vk: Digest50,
        expected_holder: PrincipalId,
    },
    /// (iii) Dual causal lightcone ancestor + `[open_era, expiry_era]` `ClockWheel` window.
    LightconeWindow {
        causal_ancestor_commit48: BinDigest,
        open_era: u64,
        expiry_era: u64,
    },
    /// (iv) Stapled `Pool5CellValuePort` bounty / grief-bond note commitment.
    StapledPool5Bounty {
        pool5_port_commit48: BinDigest,
        bounty_asset: BushelId,
        bounty_amount: u64,
    },
    /// (v) Veiled `DRGRABE1` policy digest gating reveal/resolution.
    VeiledRabePolicy {
        policy_digest: [u8; 32],
    },
    /// (vi) Cross-`Soonvar` conservation and/or 1-of-K race group.
    CrossSoonRace {
        race_group_id: u64,
        peer_soon_ids: Vec<SoonId>,
        required_conserved_sum: Option<i128>,
    },
    /// (vii) `@confluent` monotonic interval narrowing (`LVar`) with optional early guard threshold.
    ConfluentLattice {
        initial_bound: IntervalBound,
        early_guard_threshold: Option<i128>,
    },
}

/// Evidence presented when resolving a constrained `Soonvar`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SoonResolutionWitness {
    pub predicate_tag: Option<u64>,
    pub provenance_holder: Option<PrincipalId>,
    pub causal_ancestor_commit48: Option<BinDigest>,
    pub stapled_pool5_commit48: Option<BinDigest>,
    pub rabe_policy_digest: Option<[u8; 32]>,
    /// Legacy hints only. Conservation uses values already resolved in this table.
    pub peer_conserved_values: BTreeMap<SoonId, i128>,
}

/// Authenticated resolved value stored inside a `Soonvar` (bound directly to its verified port).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedSoonValue {
    pub scalar_value: i128,
    pub output_words: [u64; 4],
    pub resolved_port: ZoleanBusPort,
    pub resolved_at_era: u64,
    pub bound_cap: Option<SwissCap>,
}

/// Monotone lifecycle state of a `Soonvar`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SoonState {
    Narrowing {
        bounds: IntervalBound,
        early_guard_fired: bool,
    },
    Resolved(Box<ResolvedSoonValue>),
    Broken(BrokenReason),
}

/// Typed `Soonvar<T>` handle (unifies `ZkPromise` + `PendingHole`, supporting both argument
/// pipelining and `Soonvar<SwissCap>::call_on_soon` callee-target pipelining).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Soonvar<T = [u64; 4]> {
    pub soon_id: SoonId,
    pub origin_lair: VatId,
    pub resolver_lair: VatId,
    pub mode: PipelineMode,
    pub header: SoonPortHeader,
    pub origin_port: ZoleanBusPort,
    pub membrane_stack: Vec<MembraneId>,
    pub dependencies: Vec<SoonId>,
    pub constraints: Vec<SoonConstraint>,
    pub state: SoonState,
    _marker: PhantomData<T>,
}

impl<T> Soonvar<T> {
    pub fn is_broken(&self) -> bool {
        matches!(self.state, SoonState::Broken(_))
    }

    pub fn is_resolved(&self) -> bool {
        matches!(self.state, SoonState::Resolved(_))
    }

    pub(crate) fn pending_bounds(&self) -> Result<IntervalBound, SoonError> {
        match &self.state {
            SoonState::Narrowing { bounds, .. } => Ok(*bounds),
            SoonState::Resolved(_) => Err(SoonError::AlreadySettled(self.soon_id)),
            SoonState::Broken(r) => Err(SoonError::AlreadyBroken(r.clone())),
        }
    }

    pub(crate) fn check_live(&self, registry: &MembraneRegistry, now_era: u64) -> Result<(), SoonError> {
        check_membranes_live(registry, &self.membrane_stack)?;
        let (open_era, expiry_era) = (self.header.open_era, self.header.expiry_era);
        if !(open_era..=expiry_era).contains(&now_era) {
            return Err(SoonError::OutsideEraWindow { open_era, expiry_era, now_era });
        }
        Ok(())
    }

    pub fn early_guard_fired(&self) -> bool {
        matches!(self.state, SoonState::Narrowing { early_guard_fired: true, .. })
    }
}

/// Type-erased entry stored in [`SoonTable`].
pub type SoonRecord = Soonvar<[u64; 4]>;

impl Soonvar<SwissCap> {
    /// **Callee-Target Pipelining (`Soonvar<Cap>::call_on_soon`):**
    /// Invoke `op` *on* this unresolved `Soonvar<SwissCap>` capability without waiting for it to
    /// resolve, allocating a dependent `PipelineMode::CalleeTarget` `Soonvar` in `table` that
    /// inherits the full transitive membrane union, causal dependency on `self.soon_id`, and
    /// bounded `[open_era, expiry_era]` window!
    #[allow(clippy::too_many_arguments)]
    pub fn call_on_soon(
        &self,
        table: &mut SoonTable,
        registry: &MembraneRegistry,
        op: &VatOp,
        extra_membranes: &[MembraneId],
        constraint_book_vk: Digest50,
        open_era: u64,
        expiry_era: u64,
        constraints: Vec<SoonConstraint>,
        salt: [u64; 4],
    ) -> Result<(SoonRecord, CalleePipelinedCall), SoonError> {
        if let SoonState::Broken(ref reason) = self.state {
            return Err(SoonError::AlreadyBroken(reason.clone()));
        }
        let combined_membranes = merge_membrane_stacks(&self.membrane_stack, extra_membranes);
        if combined_membranes.len() > MAX_SOON_MEMBRANE_STACK {
            return Err(SoonError::MembraneStackOverflow);
        }
        check_membranes_live(registry, &combined_membranes)?;
        let initial_bound = initial_bound_from_constraints(&constraints);
        let child = table.allocate_next(
            registry,
            self.origin_lair,
            self.resolver_lair,
            PipelineMode::CalleeTarget,
            constraint_book_vk,
            combined_membranes,
            vec![self.soon_id],
            open_era,
            expiry_era,
            [0u8; 32],
            initial_bound,
            constraints,
            salt,
        )?;
        let call = CalleePipelinedCall {
            callee_soon_id: self.soon_id,
            result_soon_id: child.soon_id,
            op: op.clone(),
            expected_header: child.header.clone(),
            expected_port: child.origin_port.clone(),
        };
        Ok((child, call))
    }
}

/// Descriptor of an operation pipelined directly onto an unresolved `Soonvar<SwissCap>` callee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleePipelinedCall {
    pub callee_soon_id: SoonId,
    pub result_soon_id: SoonId,
    pub op: VatOp,
    pub expected_header: SoonPortHeader,
    pub expected_port: ZoleanBusPort,
}

fn check_membranes_live(
    registry: &MembraneRegistry,
    stack: &[MembraneId],
) -> Result<(), SoonError> {
    for &m in stack {
        match registry.get(m) {
            None => return Err(SoonError::MembraneNotFound(m)),
            Some(rec) if rec.revoked => return Err(SoonError::MembraneRevoked(m)),
            Some(_) => {}
        }
    }
    Ok(())
}

fn initial_bound_from_constraints(constraints: &[SoonConstraint]) -> IntervalBound {
    let mut acc = IntervalBound::Unbounded;
    for c in constraints {
        if let SoonConstraint::ConfluentLattice { initial_bound, .. } = c {
            acc = acc.join(*initial_bound);
        }
    }
    acc
}

fn early_threshold_from_constraints(constraints: &[SoonConstraint]) -> Option<i128> {
    constraints.iter().find_map(|c| match c {
        SoonConstraint::ConfluentLattice { early_guard_threshold, .. } => *early_guard_threshold,
        _ => None,
    })
}

/// Canonical `SoonTable` uniting `CapTpVat.promises` and `IdealVatWorld.PendingHoleMap`:
/// - Strictly monotonic `next_soon_id` (checked against `u64::MAX`),
/// - Non-overwriting allocation (`H12`),
/// - Permanent `settled_ids` replay set (`H-5`, never cleared on expiry),
/// - `O(1)` bucketed `ClockWheel` (`expiry_buckets` indexed by `expiry_era / bucket_stride`),
/// - Reverse dependency index (`dependents`) for transitive expiry / revocation cascades!
#[derive(Clone, Debug)]
pub struct SoonTable {
    next_soon_id: SoonId,
    bucket_stride: u64,
    entries: BTreeMap<SoonId, SoonRecord>,
    /// Permanent exactly-once resolver/settler replay table (NEVER cleared by expiry eviction!).
    settled_ids: BTreeSet<SoonId>,
    /// `ClockWheel` buckets mapping `expiry_era / bucket_stride -> [SoonId]`.
    expiry_buckets: BTreeMap<u64, Vec<SoonId>>,
    /// Reverse causal dependency edges: `upstream_id -> [dependent_soon_ids]`.
    dependents: BTreeMap<SoonId, Vec<SoonId>>,
    /// 1-of-K race groups: `race_group_id -> [peer_soon_ids]`.
    race_groups: BTreeMap<u64, BTreeSet<SoonId>>,
}

impl Default for SoonTable {
    fn default() -> Self {
        Self::new(DEFAULT_SOON_BUCKET_STRIDE)
    }
}

impl SoonTable {
    pub fn new(bucket_stride: u64) -> Self {
        Self {
            next_soon_id: 1,
            bucket_stride: bucket_stride.max(1),
            entries: BTreeMap::new(),
            settled_ids: BTreeSet::new(),
            expiry_buckets: BTreeMap::new(),
            dependents: BTreeMap::new(),
            race_groups: BTreeMap::new(),
        }
    }

    pub fn get(&self, soon_id: SoonId) -> Option<&SoonRecord> {
        self.entries.get(&soon_id)
    }

    pub fn is_settled(&self, soon_id: SoonId) -> bool {
        self.settled_ids.contains(&soon_id)
    }

    pub fn bucket_of(&self, expiry_era: u64) -> u64 {
        expiry_era / self.bucket_stride
    }

    /// Allocate a fresh `Soonvar` using the table's strictly monotonic ID counter (checked at `u64::MAX`).
    #[allow(clippy::too_many_arguments)]
    pub fn allocate_next(
        &mut self,
        registry: &MembraneRegistry,
        origin_lair: VatId,
        resolver_lair: VatId,
        mode: PipelineMode,
        constraint_book_vk: Digest50,
        membrane_stack: Vec<MembraneId>,
        dependencies: Vec<SoonId>,
        open_era: u64,
        expiry_era: u64,
        stapled_value_digest: [u8; 32],
        initial_bound: IntervalBound,
        constraints: Vec<SoonConstraint>,
        salt: [u64; 4],
    ) -> Result<SoonRecord, SoonError> {
        // Imported Powercall IDs share this table. Skip the occupied run
        // without jumping to the largest (possibly sparse) external ID.
        let mut soon_id = self.next_soon_id;
        while self.entries.contains_key(&soon_id) || self.settled_ids.contains(&soon_id) {
            soon_id = soon_id.checked_add(1).ok_or(SoonError::IdExhausted)?;
        }
        let next_id = soon_id.checked_add(1).ok_or(SoonError::IdExhausted)?;
        let rec = self.allocate_with_id(
            soon_id,
            registry,
            origin_lair,
            resolver_lair,
            mode,
            constraint_book_vk,
            membrane_stack,
            dependencies,
            open_era,
            expiry_era,
            stapled_value_digest,
            initial_bound,
            constraints,
            salt,
        )?;
        self.next_soon_id = next_id;
        Ok(rec)
    }

    /// Allocate a `Soonvar` at an explicit `soon_id` (refuses any duplicate `soon_id` in `entries`
    /// OR `settled_ids`).
    #[allow(clippy::too_many_arguments)]
    pub fn allocate_with_id(
        &mut self,
        soon_id: SoonId,
        registry: &MembraneRegistry,
        origin_lair: VatId,
        resolver_lair: VatId,
        mode: PipelineMode,
        constraint_book_vk: Digest50,
        membrane_stack: Vec<MembraneId>,
        dependencies: Vec<SoonId>,
        open_era: u64,
        expiry_era: u64,
        stapled_value_digest: [u8; 32],
        initial_bound: IntervalBound,
        constraints: Vec<SoonConstraint>,
        salt: [u64; 4],
    ) -> Result<SoonRecord, SoonError> {
        if self.entries.contains_key(&soon_id) || self.settled_ids.contains(&soon_id) {
            return Err(SoonError::DuplicateSoonId(soon_id));
        }
        if membrane_stack.len() > MAX_SOON_MEMBRANE_STACK {
            return Err(SoonError::MembraneStackOverflow);
        }
        if open_era > expiry_era {
            return Err(SoonError::OutsideEraWindow {
                open_era,
                expiry_era,
                now_era: open_era,
            });
        }
        check_membranes_live(registry, &membrane_stack)?;
        // A conserved sum is checked by the record that resolves last, once every peer it names has a value. Records that wait for
        // each other, two or a ring of more, would never have one and would expire with nothing said: refuse the one that closes the ring.
        let mut seen = BTreeSet::new();
        let mut waits: Vec<SoonId> = sum_peers(&constraints, soon_id).collect();
        while let Some(p) = waits.pop() {
            if p == soon_id {
                return Err(SoonError::ConstraintRefused("a conserved sum that waits for itself"));
            }
            if seen.insert(p) && let Some(peer) = self.entries.get(&p).filter(|peer| !peer.is_resolved()) {
                waits.extend(sum_peers(&peer.constraints, p));
            }
        }
        let effective_bound = initial_bound.join(initial_bound_from_constraints(&constraints));
        let full_membrane_root = full_membrane_stack_root(&membrane_stack);
        let header = SoonPortHeader {
            soon_id,
            mode,
            constraint_book_vk,
            full_membrane_root,
            open_era,
            expiry_era,
            stapled_value_digest,
            lattice_bound_digest: effective_bound.digest(),
        };
        let (origin_port, _, _) = header.commit_port(BusPortDir::Export, salt)?;
        let state = if effective_bound == IntervalBound::Empty {
            SoonState::Broken(BrokenReason::Unsatisfiable)
        } else {
            let early_fired = early_threshold_from_constraints(&constraints)
                .is_some_and(|thr| effective_bound.triggers_lower_guard(thr));
            SoonState::Narrowing {
                bounds: effective_bound,
                early_guard_fired: early_fired,
            }
        };
        for &dep in &dependencies {
            self.dependents.entry(dep).or_default().push(soon_id);
        }
        for c in &constraints {
            // Only a record's own 1-of-K declaration can enroll it. A sum is not a race.
            if let SoonConstraint::CrossSoonRace { race_group_id, required_conserved_sum: None, .. } = c {
                self.race_groups.entry(*race_group_id).or_default().insert(soon_id);
            }
        }
        let bucket = self.bucket_of(expiry_era);
        self.expiry_buckets.entry(bucket).or_default().push(soon_id);

        let rec = Soonvar {
            soon_id,
            origin_lair,
            resolver_lair,
            mode,
            header,
            origin_port,
            membrane_stack,
            dependencies,
            constraints,
            state,
            _marker: PhantomData,
        };
        self.entries.insert(soon_id, rec.clone());
        Ok(rec)
    }

    /// Allocate a typed `Soonvar<SwissCap>` handle backed by `self` for callee-target pipelining.
    #[allow(clippy::too_many_arguments)]
    pub fn allocate_cap_soon(
        &mut self,
        registry: &MembraneRegistry,
        origin_lair: VatId,
        resolver_lair: VatId,
        constraint_book_vk: Digest50,
        membrane_stack: Vec<MembraneId>,
        open_era: u64,
        expiry_era: u64,
        salt: [u64; 4],
    ) -> Result<Soonvar<SwissCap>, SoonError> {
        let rec = self.allocate_next(
            registry,
            origin_lair,
            resolver_lair,
            PipelineMode::CalleeTarget,
            constraint_book_vk,
            membrane_stack,
            vec![],
            open_era,
            expiry_era,
            [0u8; 32],
            IntervalBound::Unbounded,
            vec![],
            salt,
        )?;
        Ok(Soonvar {
            soon_id: rec.soon_id,
            origin_lair: rec.origin_lair,
            resolver_lair: rec.resolver_lair,
            mode: rec.mode,
            header: rec.header,
            origin_port: rec.origin_port,
            membrane_stack: rec.membrane_stack,
            dependencies: rec.dependencies,
            constraints: rec.constraints,
            state: rec.state,
            _marker: PhantomData,
        })
    }

    /// **`@confluent` Monotonic Lattice Narrowing (`LVar` `⊔`):**
    /// Joins `delta` into `soon_id`'s current `IntervalBound`:
    /// - Returns `Ok(true)` if an early downstream guard threshold fired;
    /// - If the joined interval is empty (`hi < lo`), IMMEDIATELY marks `soon_id` as
    ///   [`BrokenReason::Unsatisfiable`] and cascades [`BrokenReason::UpstreamBroken`] to all
    ///   dependents!
    pub fn narrow_lattice(
        &mut self,
        soon_id: SoonId,
        delta: IntervalBound,
    ) -> Result<bool, SoonError> {
        let rec = self
            .entries
            .get_mut(&soon_id)
            .ok_or(SoonError::UnknownSoonId(soon_id))?;
        let cur_bounds = rec.pending_bounds()?;
        let prev_fired = rec.early_guard_fired();
        let joined = cur_bounds.join(delta);
        if joined == IntervalBound::Empty {
            rec.state = SoonState::Broken(BrokenReason::Unsatisfiable);
            self.cascade_broken_from(soon_id);
            return Ok(false);
        }
        let early_fired = prev_fired
            || early_threshold_from_constraints(&rec.constraints)
                .is_some_and(|thr| joined.triggers_lower_guard(thr));
        rec.state = SoonState::Narrowing {
            bounds: joined,
            early_guard_fired: early_fired,
        };
        Ok(early_fired)
    }

    /// **Stage-Before-Proof Atomic Resolution:**
    /// Validates `soon_id`, replay protection (`settled_ids`), exact `SoonPortHeader` & full 256-bit
    /// membrane root, liveness of all membranes, `[open_era, expiry_era]` window, all 7 constraint
    /// modes, that every dependency has resolved, and runs `stage_proof_fn` before mutating `self`, so a proof
    /// or entropy error leaves `self` unchanged.
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_staged<F>(
        &mut self,
        soon_id: SoonId,
        presented_header: &SoonPortHeader,
        presented_membranes: &[MembraneId],
        registry: &MembraneRegistry,
        now_era: u64,
        scalar_value: i128,
        output_words: [u64; 4],
        bound_cap: Option<SwissCap>,
        witness: &SoonResolutionWitness,
        stage_proof_fn: F,
    ) -> Result<ResolvedSoonValue, SoonError>
    where
        F: FnOnce(&SoonPortHeader, [u64; 4]) -> Result<ZoleanBusPort, SoonError>,
    {
        if self.settled_ids.contains(&soon_id) {
            return Err(SoonError::AlreadySettled(soon_id));
        }
        let rec = self
            .entries
            .get(&soon_id)
            .ok_or(SoonError::UnknownSoonId(soon_id))?;
        let bounds = rec.pending_bounds()?;
        if &rec.header != presented_header {
            return Err(SoonError::HeaderMismatch("presented SoonPortHeader does not match allocated Soonvar"));
        }
        // Anti-stripping check: every authoritative membrane must be present AND full 256-bit root must match.
        for &m in &rec.membrane_stack {
            if !presented_membranes.contains(&m) {
                return Err(SoonError::MembraneStripped(m));
            }
        }
        if full_membrane_stack_root(presented_membranes) != rec.header.full_membrane_root {
            return Err(SoonError::HeaderMismatch("full 256-bit membrane stack root mismatch"));
        }
        rec.check_live(registry, now_era)?;
        if let Some(&dep) = rec.dependencies.iter().find(|dep| !self.entries.get(dep).is_some_and(Soonvar::is_resolved)) {
            return Err(SoonError::DependencyUnresolved(dep));
        }
        if !bounds.contains(scalar_value) {
            return Err(SoonError::IntervalViolation {
                value: scalar_value,
                bound: bounds,
            });
        }
        // Check all 7 constraint modes!
        let mut race_groups_won = Vec::new();
        for c in &rec.constraints {
            match c {
                SoonConstraint::SemVmBookPredicate { expected_predicate_tag, .. } => {
                    if witness.predicate_tag != Some(*expected_predicate_tag) {
                        return Err(SoonError::ConstraintRefused("SemVmBook predicate tag mismatch"));
                    }
                }
                SoonConstraint::ProvenancePin { expected_holder, .. } => {
                    if witness.provenance_holder != Some(*expected_holder) {
                        return Err(SoonError::ConstraintRefused("provenance cap holder mismatch"));
                    }
                }
                SoonConstraint::LightconeWindow {
                    causal_ancestor_commit48,
                    open_era,
                    expiry_era,
                } => {
                    if now_era < *open_era || now_era > *expiry_era {
                        return Err(SoonError::OutsideEraWindow {
                            open_era: *open_era,
                            expiry_era: *expiry_era,
                            now_era,
                        });
                    }
                    if witness.causal_ancestor_commit48.as_ref() != Some(causal_ancestor_commit48) {
                        return Err(SoonError::ConstraintRefused("causal lightcone ancestor commit48 mismatch"));
                    }
                }
                SoonConstraint::StapledPool5Bounty { pool5_port_commit48, .. } => {
                    if witness.stapled_pool5_commit48.as_ref() != Some(pool5_port_commit48) {
                        return Err(SoonError::ConstraintRefused("stapled Pool5CellValuePort commit48 mismatch"));
                    }
                }
                SoonConstraint::VeiledRabePolicy { policy_digest } => {
                    if witness.rabe_policy_digest.as_ref() != Some(policy_digest) {
                        return Err(SoonError::ConstraintRefused("veiled DRGRABE1 policy digest mismatch"));
                    }
                }
                SoonConstraint::CrossSoonRace {
                    race_group_id,
                    peer_soon_ids,
                    required_conserved_sum,
                } => {
                    if let Some(req_sum) = required_conserved_sum {
                        let mut sum = scalar_value;
                        let mut counted = BTreeSet::new();
                        for pid in peer_soon_ids {
                            if *pid != soon_id {
                                if !counted.insert(*pid) {
                                    return Err(SoonError::ConstraintRefused("duplicate cross-Soonvar peer"));
                                }
                                let Some(SoonState::Resolved(peer)) = self.entries.get(pid).map(|p| &p.state) else {
                                    return Err(SoonError::DependencyUnresolved(*pid));
                                };
                                sum = sum.checked_add(peer.scalar_value).ok_or(SoonError::ConstraintRefused(
                                    "cross-Soonvar conservation overflow",
                                ))?;
                            }
                        }
                        if sum != *req_sum {
                            return Err(SoonError::CrossSoonConservationViolation {
                                expected_sum: *req_sum,
                                actual_sum: sum,
                            });
                        }
                    } else {
                        race_groups_won.push(*race_group_id);
                    }
                }
                SoonConstraint::ConfluentLattice { initial_bound, .. } => {
                    if !initial_bound.contains(scalar_value) {
                        return Err(SoonError::IntervalViolation {
                            value: scalar_value,
                            bound: *initial_bound,
                        });
                    }
                }
            }
        }

        // Stage proof / port construction BEFORE mutating ANY state in `self` (H-5 atomicity)!
        let resolved_port = stage_proof_fn(&rec.header, output_words)?;

        // Commit atomically!
        let resolved = ResolvedSoonValue {
            scalar_value,
            output_words,
            resolved_port,
            resolved_at_era: now_era,
            bound_cap,
        };
        self.settled_ids.insert(soon_id);
        if let Some(e) = self.entries.get_mut(&soon_id) {
            e.state = SoonState::Resolved(Box::new(resolved.clone()));
        }
        // Cancel losing 1-of-K race siblings and cascade their broken state.
        for grp_id in race_groups_won {
            let peers: Vec<SoonId> = self
                .race_groups
                .get(&grp_id)
                .map(|s| s.iter().copied().filter(|&p| p != soon_id).collect())
                .unwrap_or_default();
            for peer_id in peers {
                if let Some(peer) = self.entries.get_mut(&peer_id) {
                    if matches!(peer.state, SoonState::Narrowing { .. }) && peer.constraints.iter().any(|c| {
                        matches!(c, SoonConstraint::CrossSoonRace { race_group_id, required_conserved_sum: None, .. } if *race_group_id == grp_id)
                    }) {
                        peer.state = SoonState::Broken(BrokenReason::RaceLost(soon_id));
                        self.cascade_broken_from(peer_id);
                    }
                }
            }
        }
        Ok(resolved)
    }

    /// Transitively propagate `BrokenReason::UpstreamBroken` along `self.dependents` from `root_cause`.
    fn cascade_broken_from(&mut self, root_cause: SoonId) -> Vec<SoonId> {
        let mut newly_broken = Vec::new();
        let mut queue = VecDeque::new();
        queue.push_back(root_cause);
        while let Some(cause) = queue.pop_front() {
            let children = self.dependents.get(&cause).cloned().unwrap_or_default();
            for child_id in children {
                if let Some(child) = self.entries.get_mut(&child_id) {
                    if matches!(child.state, SoonState::Narrowing { .. }) {
                        child.state = SoonState::Broken(BrokenReason::UpstreamBroken(cause));
                        newly_broken.push(child_id);
                        queue.push_back(child_id);
                    }
                }
            }
        }
        newly_broken
    }

    /// **`ClockWheel` Bucket Eviction & Transitive `BrokenReason` Cascade:**
    /// Evicts expired `Soonvar`s (`expiry_era < now_era`) strictly from buckets `<= bucket_of(now_era)`
    /// (plus any `Soonvar` carrying a revoked membrane in `registry`), transitively breaking every
    /// dependent `Soonvar` chain while leaving `settled_ids` permanently intact!
    pub fn evict_expired_and_cascade(
        &mut self,
        now_era: u64,
        registry: &MembraneRegistry,
    ) -> Vec<(SoonId, BrokenReason)> {
        let max_bucket = self.bucket_of(now_era);
        let due_buckets: Vec<u64> = self
            .expiry_buckets
            .range(..=max_bucket)
            .map(|(&b, _)| b)
            .collect();
        let mut broken_now = Vec::new();
        let mut roots_to_cascade = Vec::new();

        for b in due_buckets {
            let Some(ids) = self.expiry_buckets.remove(&b) else {
                continue;
            };
            let mut still_live = Vec::new();
            for sid in ids {
                let Some(entry) = self.entries.get_mut(&sid) else {
                    continue;
                };
                if !matches!(entry.state, SoonState::Narrowing { .. }) {
                    continue;
                }
                if entry.header.expiry_era < now_era {
                    let reason = BrokenReason::Expired { at_era: now_era };
                    entry.state = SoonState::Broken(reason.clone());
                    broken_now.push((sid, reason));
                    roots_to_cascade.push(sid);
                } else if let Some(&rev_m) = entry.membrane_stack.iter().find(|&&m| !registry.is_live(m)) {
                    let reason = BrokenReason::MembraneRevoked(rev_m);
                    entry.state = SoonState::Broken(reason.clone());
                    broken_now.push((sid, reason));
                    roots_to_cascade.push(sid);
                } else {
                    still_live.push(sid);
                }
            }
            if !still_live.is_empty() {
                self.expiry_buckets.insert(b, still_live);
            }
        }

        // A dependency can already be broken when its dependent is allocated.
        // Seed those cascades too, with membrane revocation taking precedence.
        let newly_broken: Vec<(SoonId, BrokenReason)> = self.entries
            .iter()
            .filter_map(|(&sid, e)| {
                if !matches!(e.state, SoonState::Narrowing { .. }) {
                    return None;
                }
                if let Some(&m) = e.membrane_stack.iter()
                    .find(|&&m| !registry.is_live(m))
                {
                    return Some((sid, BrokenReason::MembraneRevoked(m)));
                }
                e.dependencies.iter()
                    .find(|&dep| self.entries.get(dep).is_some_and(Soonvar::is_broken))
                    .map(|&dep| (sid, BrokenReason::UpstreamBroken(dep)))
            })
            .collect();

        for (sid, reason) in newly_broken {
            if let Some(entry) = self.entries.get_mut(&sid) {
                entry.state = SoonState::Broken(reason.clone());
                broken_now.push((sid, reason));
                roots_to_cascade.push(sid);
            }
        }

        for cause in roots_to_cascade {
            for dep in self.cascade_broken_from(cause) {
                if let Some(SoonState::Broken(r)) = self.entries.get(&dep).map(|e| &e.state) {
                    broken_now.push((dep, r.clone()));
                }
            }
        }
        broken_now
    }
}

// ================================================================================================
// Standing Multi-Fire Reactivity (`EventStream` + `SlidingReactionBitmap512` + `ReactiveTrigger`)
// ================================================================================================

/// One append-only event inside an [`EventStream`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamEvent {
    pub stream_id: u64,
    pub seq: u64,
    pub era: u64,
    pub payload_words: [u64; 4],
    pub prev_head: [u8; 32],
    pub event_head: [u8; 32],
}

/// Append-only hash-chained `EventStream` powering standing multi-fire reactivity.
#[derive(Clone, Debug)]
pub struct EventStream {
    pub stream_id: u64,
    next_seq: u64,
    head: [u8; 32],
    events: Vec<StreamEvent>,
}

impl EventStream {
    pub fn new(stream_id: u64) -> Self {
        Self {
            stream_id,
            next_seq: 1,
            head: [0u8; 32],
            events: Vec::new(),
        }
    }

    pub fn head(&self) -> [u8; 32] {
        self.head
    }

    pub fn len(&self) -> usize {
        self.events.len()
    }

    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    pub fn events(&self) -> &[StreamEvent] {
        &self.events
    }

    pub(crate) fn sequence_after_append(&self) -> Result<u64, SoonError> {
        self.next_seq.checked_add(1).ok_or(SoonError::IdExhausted)
    }

    /// Append a new event to the stream, advancing its hash chain monotonically.
    pub fn append(&mut self, era: u64, payload_words: [u64; 4]) -> Result<StreamEvent, SoonError> {
        let seq = self.next_seq;
        let next = self.sequence_after_append()?;
        let prev_head = self.head;
        let event_head = ts256_32(
            b"DRGLINK/STREAM/EVENT/v1",
            &[
                &self.stream_id.to_le_bytes(),
                &seq.to_le_bytes(),
                &era.to_le_bytes(),
                &words_bytes(&payload_words),
                &prev_head,
            ],
        );
        let ev = StreamEvent {
            stream_id: self.stream_id,
            seq,
            era,
            payload_words,
            prev_head,
            event_head,
        };
        self.next_seq = next;
        self.head = event_head;
        self.events.push(ev.clone());
        Ok(ev)
    }

    /// Emit one `StreamEvent` per changed subtree discovered by `PrefixRadixUmem::diff_since`
    /// inside `frustum_scope`, skipping all unchanged `BlindSibling` subtrees in `O(Δ · depth)`!
    pub fn emit_umem_diff(
        &mut self,
        era: u64,
        old_tree: &PrefixRadixUmem,
        new_tree: &PrefixRadixUmem,
        frustum_scope: &RegionScope,
        target: Target,
    ) -> Result<(Vec<StreamEvent>, Vec<UmemDiffEntry>, usize), SoonError> {
        let (diffs, visited) = old_tree.diff_since(new_tree, frustum_scope, target);
        let mut emitted = Vec::with_capacity(diffs.len());
        for d in &diffs {
            let pfx_hash = ts256_32(
                b"DRGLINK/STREAM/UMEM-DIFF/v1",
                &[&d.prefix.canonical_bytes(), &d.old_root, &d.new_root],
            );
            emitted.push(self.append(era, bytes32_to_words4(&pfx_hash))?);
        }
        Ok((emitted, diffs, visited))
    }
}

/// 512-bit sliding deduplication bitmap (`[base_seq, base_seq + 512)`) for standing triggers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlidingReactionBitmap512 {
    pub base_seq: u64,
    pub words: [u64; 8],
}

impl SlidingReactionBitmap512 {
    pub fn new(base_seq: u64) -> Self {
        Self { base_seq, words: [0u64; 8] }
    }

    pub fn is_seen(&self, seq: u64) -> bool {
        if seq < self.base_seq {
            return true;
        }
        let offset = seq - self.base_seq;
        if offset >= 512 {
            return false;
        }
        let word_idx = (offset / 64) as usize;
        let bit_idx = (offset % 64) as u32;
        (self.words[word_idx] & (1u64 << bit_idx)) != 0
    }

    pub fn mark_seen(&mut self, seq: u64) {
        if seq < self.base_seq {
            return;
        }
        let offset = seq - self.base_seq;
        if offset < 512 {
            let word_idx = (offset / 64) as usize;
            let bit_idx = (offset % 64) as u32;
            self.words[word_idx] |= 1u64 << bit_idx;
            return;
        }
        let shift = seq - (self.base_seq + 511);
        if shift >= 512 {
            self.words = [0u64; 8];
        } else {
            let mut next = [0u64; 8];
            // Keep relative indexing for persisted words. Each destination
            // spans at most two source words, even on a one-event advance.
            let whole = (shift / 64) as usize;
            let bits = shift % 64;
            for (dst, src) in next.iter_mut().zip(whole..8) {
                *dst = self.words[src] >> bits;
                if bits != 0 && src + 1 < 8 {
                    *dst |= self.words[src + 1] << (64 - bits);
                }
            }
            self.words = next;
        }
        self.base_seq += shift;
        self.words[7] |= 1u64 << 63;
    }
}

#[test]
fn sliding_reaction_matches_relative_history() {
    let mut original = SlidingReactionBitmap512::new(37);
    for i in 0..512 {
        if (i * 13 + 7) % 19 < 9 {
            original.mark_seen(37 + i);
        }
    }
    for shift in (1..=513).chain([u64::MAX - 548]) {
        let mut advanced = original;
        let seq = 548 + shift;
        advanced.mark_seen(seq);
        assert_eq!(advanced.base_seq, seq - 511);
        for i in 0..512 {
            let at = advanced.base_seq + i;
            assert_eq!(advanced.is_seen(at), at == seq || original.is_seen(at));
        }
        let once = advanced;
        advanced.mark_seen(seq);
        advanced.mark_seen(36);
        assert_eq!(advanced, once);
    }
}

/// Standing multi-fire reactive trigger bound to an [`EventStream`]:
/// fires repeatedly for EVERY matching event with `seq > cursor_seq` without dying after 1 shot!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactiveTrigger {
    pub trigger_id: u64,
    pub stream_id: u64,
    pub cursor_seq: u64,
    pub bitmap: SlidingReactionBitmap512,
    pub filter_vk: Digest50,
    pub handler_op: u64,
    pub active: bool,
    pub fire_count: u64,
}

impl ReactiveTrigger {
    pub fn new(trigger_id: u64, stream_id: u64, filter_vk: Digest50, handler_op: u64) -> Self {
        Self {
            trigger_id,
            stream_id,
            cursor_seq: 0,
            bitmap: SlidingReactionBitmap512::new(0),
            filter_vk,
            handler_op,
            active: true,
            fire_count: 0,
        }
    }

    pub fn deactivate(&mut self) {
        self.active = false;
    }

    /// Evaluate and fire this standing trigger on `event` (running `filter_fn` & `handler_fn`).
    /// Keeps `self.active == true` so subsequent events continue firing!
    pub fn fire_on_event<FF, HF, R>(
        &mut self,
        event: &StreamEvent,
        filter_fn: FF,
        handler_fn: HF,
    ) -> Result<Option<R>, SoonError>
    where
        FF: FnOnce(&Digest50, &StreamEvent) -> bool,
        HF: FnOnce(u64, &StreamEvent) -> Result<R, SoonError>,
    {
        if !self.active {
            return Err(SoonError::TriggerInactive(self.trigger_id));
        }
        if event.stream_id != self.stream_id {
            return Err(SoonError::StreamMismatch);
        }
        if event.seq <= self.cursor_seq || self.bitmap.is_seen(event.seq) {
            return Err(SoonError::EventReplayedOrStale {
                cursor_seq: self.cursor_seq,
                event_seq: event.seq,
            });
        }
        if !filter_fn(&self.filter_vk, event) {
            // Filtered out: advance cursor/bitmap so we don't re-scan, stay active, no handler call.
            self.cursor_seq = event.seq;
            self.bitmap.mark_seen(event.seq);
            return Ok(None);
        }
        // Stage handler BEFORE mutating cursor/bitmap so handler errors leave trigger state clean!
        let result = handler_fn(self.handler_op, event)?;
        self.cursor_seq = event.seq;
        self.bitmap.mark_seen(event.seq);
        self.fire_count = self.fire_count.saturating_add(1);
        Ok(Some(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prefix_umem::{BitPrefix, UmemRegionSlot};

    fn test_salt(k: u64) -> [u64; 4] {
        [k + 1, k + 2, k + 3, k + 4]
    }

    #[test]
    fn a_ring_of_conserved_sums_is_refused_when_it_closes() {
        let reg = MembraneRegistry::new();
        let mut table = SoonTable::new(64);
        let sum = |peers| vec![SoonConstraint::CrossSoonRace { race_group_id: 7, peer_soon_ids: peers, required_conserved_sum: Some(100) }];
        let add = |table: &mut SoonTable, id, constraints| table.allocate_with_id(id, &reg, 1, 2, PipelineMode::Arg, [1; 50], vec![], vec![],
            0, 100, [0; 32], IntervalBound::Unbounded, constraints, test_salt(id)).map(|r| r.soon_id);
        let ring = Err(SoonError::ConstraintRefused("a conserved sum that waits for itself"));
        // One record states the sum and waits for the others, which state none. Its own name among its peers is not a wait.
        assert_eq!(add(&mut table, 1, sum(vec![1, 2])), Ok(1));
        assert_eq!(add(&mut table, 2, sum(vec![1])), ring);
        assert!(table.get(2).is_none());
        assert_eq!(add(&mut table, 2, vec![]), Ok(2));
        // Through records between, and through one that is named before it is there.
        assert_eq!(add(&mut table, 3, sum(vec![4])), Ok(3));
        assert_eq!(add(&mut table, 4, sum(vec![5])), Ok(4));
        assert_eq!(add(&mut table, 5, sum(vec![6, 3])), ring);
        assert_eq!(add(&mut table, 5, sum(vec![6])), Ok(5));
        assert_eq!(add(&mut table, 6, sum(vec![2, 4])), ring);
        assert_eq!(add(&mut table, 6, sum(vec![2])), Ok(6));
    }

    #[test]
    fn only_declared_racers_lose_and_conservation_never_wins_a_race() {
        let reg = MembraneRegistry::new();
        let mut table = SoonTable::new(64);
        let mut add = |id, constraints| table.allocate_with_id(id, &reg, 1, 2, PipelineMode::Arg, [1; 50], vec![], vec![],
            0, 100, [0; 32], IntervalBound::Unbounded, constraints, test_salt(id)).unwrap();
        let race = |group, peers, sum| vec![SoonConstraint::CrossSoonRace {
            race_group_id: group, peer_soon_ids: peers, required_conserved_sum: sum,
        }];
        let a = add(1, race(7, vec![2, 3, 4, 5], None));
        add(2, vec![]);
        add(3, race(8, vec![1], None));
        add(4, race(7, vec![1], Some(42)));
        add(5, race(7, vec![1], None));
        let sum = add(6, race(7, vec![], Some(42)));
        let resolve = |table: &mut SoonTable, record: &SoonRecord| {
            table.resolve_staged(record.soon_id, &record.header, &[], &reg, 1, 42, [42, 0, 0, 0], None, &Default::default(),
                |h, _| Ok(h.commit_port(BusPortDir::Export, test_salt(10))?.0)).unwrap()
        };
        resolve(&mut table, &sum);
        resolve(&mut table, &a);
        for id in [2, 3, 4] {
            assert!(matches!(table.get(id).unwrap().state, SoonState::Narrowing { .. }));
        }
        assert_eq!(table.get(5).unwrap().state, SoonState::Broken(BrokenReason::RaceLost(1)));
    }

    #[test]
    fn soonvar_all_7_constraints_and_confluent_lattice_early_guard_and_unsat() {
        let mut reg = MembraneRegistry::new();
        reg.create_membrane(10, 1, [0xAA; 50]).unwrap();
        let mut tbl = SoonTable::new(64);

        let ancestor48 = [0x11u8; 48];
        let pool5_48 = [0x22u8; 48];
        let rabe_pol = [0x33u8; 32];
        let constraints = vec![
            SoonConstraint::SemVmBookPredicate {
                book_vk: [0x01; 50],
                predicate_selector: 7,
                expected_predicate_tag: 0xBEEF,
            },
            SoonConstraint::ProvenancePin {
                book_vk: [0x01; 50],
                expected_holder: 42,
            },
            SoonConstraint::LightconeWindow {
                causal_ancestor_commit48: ancestor48,
                open_era: 10,
                expiry_era: 100,
            },
            SoonConstraint::StapledPool5Bounty {
                pool5_port_commit48: pool5_48,
                bounty_asset: 9,
                bounty_amount: 500,
            },
            SoonConstraint::VeiledRabePolicy { policy_digest: rabe_pol },
            SoonConstraint::CrossSoonRace {
                race_group_id: 77,
                peer_soon_ids: vec![2],
                required_conserved_sum: Some(100),
            },
            SoonConstraint::ConfluentLattice {
                initial_bound: IntervalBound::range(0, 100),
                early_guard_threshold: Some(40),
            },
        ];
        let s1 = tbl
            .allocate_next(
                &reg,
                1,
                2,
                PipelineMode::Arg,
                [0x01; 50],
                vec![10],
                vec![],
                10,
                100,
                [0x44; 32],
                IntervalBound::Unbounded,
                constraints,
                test_salt(1),
            )
            .unwrap();
        // Allocate 1-of-K race sibling `s2` in same group 77.
        let s2 = tbl
            .allocate_next(
                &reg,
                1,
                3,
                PipelineMode::Arg,
                [0x01; 50],
                vec![10],
                vec![],
                10,
                100,
                [0x00; 32],
                IntervalBound::Unbounded,
                vec![SoonConstraint::CrossSoonRace {
                    race_group_id: 77,
                    peer_soon_ids: vec![s1.soon_id],
                    required_conserved_sum: None,
                }],
                test_salt(2),
            )
            .unwrap();
        assert_eq!(s2.soon_id, 2);

        // `@confluent` monotonic lattice narrowing: [0, 100] ⊔ [45, 80] fires early guard (>= 40)!
        assert!(!tbl.get(s1.soon_id).unwrap().early_guard_fired());
        let fired = tbl.narrow_lattice(s1.soon_id, IntervalBound::range(45, 80)).unwrap();
        assert!(fired, "narrowing lo=45 >= threshold=40 must fire early downstream guard");
        assert!(tbl.get(s1.soon_id).unwrap().early_guard_fired());

        // Tooth: duplicate SoonId allocation strictly refused (H12).
        assert_eq!(
            tbl.allocate_with_id(
                s1.soon_id,
                &reg,
                1,
                2,
                PipelineMode::Arg,
                [0x01; 50],
                vec![10],
                vec![],
                10,
                100,
                [0; 32],
                IntervalBound::Unbounded,
                vec![],
                test_salt(3),
            )
            .unwrap_err(),
            SoonError::DuplicateSoonId(s1.soon_id)
        );

        // Tooth: stripped membrane strictly refused (H-6).
        let mut wit = SoonResolutionWitness {
            predicate_tag: Some(0xBEEF),
            provenance_holder: Some(42),
            causal_ancestor_commit48: Some(ancestor48),
            stapled_pool5_commit48: Some(pool5_48),
            rabe_policy_digest: Some(rabe_pol),
            peer_conserved_values: BTreeMap::from([(2, 40)]),
        };
        assert_eq!(
            tbl.resolve_staged(
                s1.soon_id,
                &s1.header,
                &[],
                &reg,
                50,
                60,
                [60, 0, 0, 0],
                None,
                &wit,
                |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(9))?.0),
            )
            .unwrap_err(),
            SoonError::MembraneStripped(10)
        );

        // An invented 40 cannot replace an unresolved peer. Resolving the peer in race 77
        // must leave the sum constraint in group 77 alone.
        let check = |tbl: &mut SoonTable, value, wit: &SoonResolutionWitness| {
            tbl.resolve_staged(1, &s1.header, &[10], &reg, 50, value, [0; 4], None, wit, |_, _| panic!("must refuse before staging"))
        };
        assert_eq!(check(&mut tbl, 60, &wit), Err(SoonError::DependencyUnresolved(2)));
        tbl.resolve_staged(2, &s2.header, &[10], &reg, 50, 40, [40, 0, 0, 0], None, &Default::default(),
            |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(8))?.0)).unwrap();
        wit.peer_conserved_values.insert(2, 39);
        assert_eq!(check(&mut tbl, 61, &wit), Err(SoonError::CrossSoonConservationViolation { expected_sum: 100, actual_sum: 101 }));

        // Tooth: proof staging failure leaves SoonTable completely untouched (H-5 rollback!).
        assert!(tbl
            .resolve_staged(
                s1.soon_id,
                &s1.header,
                &[10],
                &reg,
                50,
                60,
                [60, 0, 0, 0],
                None,
                &wit,
                |_, _| Err(SoonError::BusSaltZero),
            )
            .is_err());
        assert!(!tbl.is_settled(s1.soon_id));

        // Tooth: value outside narrowed interval [45, 80] refused!
        wit.peer_conserved_values.insert(2, 70);
        assert!(matches!(
            tbl.resolve_staged(
                s1.soon_id,
                &s1.header,
                &[10],
                &reg,
                50,
                30,
                [30, 0, 0, 0],
                None,
                &wit,
                |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(9))?.0),
            ),
            Err(SoonError::IntervalViolation { .. })
        ));

        // The authenticated 40 suffices without any caller hint.
        wit.peer_conserved_values.clear();
        let res = tbl
            .resolve_staged(
                s1.soon_id,
                &s1.header,
                &[10],
                &reg,
                50,
                60,
                [60, 0, 0, 0],
                None,
                &wit,
                |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(9))?.0),
            )
            .unwrap();
        assert_eq!(res.scalar_value, 60);
        assert!(tbl.is_settled(s1.soon_id));
        assert!(tbl.get(s2.soon_id).unwrap().is_resolved());

        // Tooth: replaying resolution on `s1` is refused (H-5).
        assert_eq!(
            tbl.resolve_staged(
                s1.soon_id,
                &s1.header,
                &[10],
                &reg,
                50,
                60,
                [60, 0, 0, 0],
                None,
                &wit,
                |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(9))?.0),
            )
            .unwrap_err(),
            SoonError::AlreadySettled(s1.soon_id)
        );

        // Empty interval intersection -> immediate `BrokenReason::Unsatisfiable` + cascade!
        let s3 = tbl
            .allocate_next(
                &reg,
                1,
                2,
                PipelineMode::Arg,
                [0; 50],
                vec![10],
                vec![],
                0,
                200,
                [0; 32],
                IntervalBound::range(10, 20),
                vec![],
                test_salt(4),
            )
            .unwrap();
        let s4 = tbl
            .allocate_next(
                &reg,
                1,
                3,
                PipelineMode::Arg,
                [0; 50],
                vec![10],
                vec![s3.soon_id],
                0,
                200,
                [0; 32],
                IntervalBound::Unbounded,
                vec![],
                test_salt(5),
            )
            .unwrap();
        tbl.narrow_lattice(s3.soon_id, IntervalBound::range(30, 40)).unwrap();
        assert_eq!(
            tbl.get(s3.soon_id).unwrap().state,
            SoonState::Broken(BrokenReason::Unsatisfiable)
        );
        assert_eq!(
            tbl.get(s4.soon_id).unwrap().state,
            SoonState::Broken(BrokenReason::UpstreamBroken(s3.soon_id))
        );
    }

    #[test]
    fn callee_target_pipelining_and_transitive_clockwheel_expiry_cascade() {
        let mut reg = MembraneRegistry::new();
        reg.create_membrane(100, 1, [0x01; 50]).unwrap();
        reg.create_membrane(200, 2, [0x02; 50]).unwrap();
        let mut tbl = SoonTable::new(16);

        let cap_soon = tbl
            .allocate_cap_soon(&reg, 1, 2, [0x09; 50], vec![100], 0, 20, test_salt(10))
            .unwrap();
        let op = VatOp {
            op_bit: 1,
            target_prefix: BitPrefix::from_bits([false]),
            args: [7, 8, 9, 10],
        };
        let (child1, call1) = cap_soon
            .call_on_soon(&mut tbl, &reg, &op, &[200], [0x09; 50], 0, 500, vec![], test_salt(11))
            .unwrap();
        assert_eq!(call1.callee_soon_id, cap_soon.soon_id);
        assert_eq!(child1.mode, PipelineMode::CalleeTarget);
        assert_eq!(child1.membrane_stack, vec![100, 200]);

        // Add a grandchild depending on `child1` (3-hop chain: cap_soon -> child1 -> child2).
        let child2 = tbl
            .allocate_next(
                &reg,
                1,
                4,
                PipelineMode::Arg,
                [0x09; 50],
                vec![100, 200],
                vec![child1.soon_id],
                0,
                999,
                [0; 32],
                IntervalBound::Unbounded,
                vec![],
                test_salt(12),
            )
            .unwrap();

        // A call pipelined on an unresolved promise settles only after the promise does.
        let mut in_order = tbl.clone();
        let resolve = |tbl: &mut SoonTable, id: SoonId| {
            let rec = tbl.get(id).unwrap().clone();
            tbl.resolve_staged(id, &rec.header, &rec.membrane_stack, &reg, 10, 7, [7, 0, 0, 0], None,
                &SoonResolutionWitness::default(), |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, test_salt(13))?.0))
        };
        assert_eq!(resolve(&mut in_order, child1.soon_id), Err(SoonError::DependencyUnresolved(cap_soon.soon_id)));
        assert_eq!(resolve(&mut in_order, child2.soon_id), Err(SoonError::DependencyUnresolved(child1.soon_id)));
        for id in [cap_soon.soon_id, child1.soon_id, child2.soon_id] {
            resolve(&mut in_order, id).unwrap();
        }

        // Advance `ClockWheel` to era 25 (> cap_soon.expiry_era = 20): expiry MUST cascade all 3 hops!
        let broken = tbl.evict_expired_and_cascade(25, &reg);
        assert_eq!(broken.len(), 3);
        assert_eq!(
            tbl.get(cap_soon.soon_id).unwrap().state,
            SoonState::Broken(BrokenReason::Expired { at_era: 25 })
        );
        assert_eq!(
            tbl.get(child1.soon_id).unwrap().state,
            SoonState::Broken(BrokenReason::UpstreamBroken(cap_soon.soon_id))
        );
        assert_eq!(
            tbl.get(child2.soon_id).unwrap().state,
            SoonState::Broken(BrokenReason::UpstreamBroken(child1.soon_id))
        );
    }

    #[test]
    fn standing_multifire_trigger_fires_repeatedly_blocks_replay_and_tracks_umem_diffs() {
        let mut stream = EventStream::new(55);
        let mut trig = ReactiveTrigger::new(1, 55, [0xAA; 50], 7);

        let e1 = stream.append(10, [1, 0, 0, 0]).unwrap();
        let e2 = stream.append(11, [2, 0, 0, 0]).unwrap();
        let e3 = stream.append(12, [3, 0, 0, 0]).unwrap();

        assert_eq!(
            trig.fire_on_event(&e1, |_, _| true, |op, ev| Ok((op, ev.payload_words[0]))).unwrap(),
            Some((7, 1))
        );
        assert_eq!(
            trig.fire_on_event(&e2, |_, _| true, |op, ev| Ok((op, ev.payload_words[0]))).unwrap(),
            Some((7, 2))
        );
        assert_eq!(
            trig.fire_on_event(&e3, |_, _| true, |op, ev| Ok((op, ev.payload_words[0]))).unwrap(),
            Some((7, 3))
        );
        assert!(trig.active, "standing trigger must stay active after firing repeatedly");
        assert_eq!(trig.fire_count, 3);

        // Tooth: replaying e1 or e3 is strictly refused!
        assert!(matches!(
            trig.fire_on_event(&e1, |_, _| true, |_, _| Ok(())),
            Err(SoonError::EventReplayedOrStale { .. })
        ));
        assert!(matches!(
            trig.fire_on_event(&e3, |_, _| true, |_, _| Ok(())),
            Err(SoonError::EventReplayedOrStale { .. })
        ));

        // SlidingReactionBitmap512 slides cleanly past 512 events!
        let mut bm = SlidingReactionBitmap512::new(0);
        bm.mark_seen(5);
        assert!(bm.is_seen(5));
        bm.mark_seen(600);
        assert!(bm.is_seen(5), "seq below slid base_seq remains seen/stale");
        assert!(bm.is_seen(600));
        assert!(!bm.is_seen(601));

        // EventStream::emit_umem_diff emits events strictly for changed leaves in frustum!
        let t0 = PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [1; 50] }),
            PrefixRadixUmem::BlindSibling([2; 50]),
        );
        let t1 = t0
            .set_at(
                &BitPrefix::from_bits([false]),
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [9; 50] }),
            )
            .unwrap();
        let (evs, diffs, visited) = stream
            .emit_umem_diff(15, &t0, &t1, &RegionScope::Any, Target::index(1, 1))
            .unwrap();
        assert_eq!(evs.len(), 1);
        assert_eq!(diffs.len(), 1);
        assert!(visited <= 4);
        assert!(trig.fire_on_event(&evs[0], |_, _| true, |_, ev| Ok(ev.seq)).unwrap().is_some());
        assert_eq!(trig.fire_count, 4);
    }

    /// The vectors of `PanZk.Bushel.Soonvar.Kat`: the empty stack, each of the three padded tails, one full block.
    #[test]
    fn membrane_stack_roots_of_lengths_zero_to_four_match_lean_kat() {
        let root = |ms: &[MembraneId]| bytes32_to_words4(&full_membrane_stack_root(ms));
        assert_eq!(root(&[]), [DOM_SOON_MEMBRANE_ROOT, 0, 0, 0]);
        assert_eq!(
            root(&[11]),
            [
                0xf7a1_f974_7aa2_7269,
                0x77b7_c84e_0806_aab6,
                0x8b81_163d_84d5_496c,
                0xe83d_53e4_c7fd_505d,
            ]
        );
        assert_eq!(
            root(&[11, 22]),
            [
                0xb85a_251f_36c3_8670,
                0x16b0_8796_c728_afce,
                0x0f4d_b52d_8c31_fcc3,
                0xf086_bcd7_dbbd_58ae,
            ]
        );
        assert_eq!(
            root(&[11, 22, 33]),
            [
                0xe3d7_fff5_09d0_0e8d,
                0xa54a_ca9e_39ac_7f64,
                0xb600_66a9_1b9a_bcc8,
                0xc9cc_700f_dd5f_38ef,
            ]
        );
        assert_eq!(
            root(&[11, 22, 33, 44]),
            [
                0x4c0f_06ee_58c2_b893,
                0x78d4_af3d_51de_d812,
                0xd2c0_cb07_e36d_5fcb,
                0x6bdd_85cc_7915_912c,
            ]
        );
    }

    /// The fold without a length in the accumulator takes `[7]` and `[7, 0, 0, 1]` to one digest; the stack root,
    /// which has the length in it, separates them.
    #[test]
    fn membrane_stack_root_separates_what_the_bare_fold_does_not() {
        let acc = [DOM_SOON_MEMBRANE_ROOT, 0, 0, 0];
        assert_eq!(sponge_fold_words(acc, &[7]), sponge_fold_words(acc, &[7, 0, 0, 1]));
        assert_ne!(full_membrane_stack_root(&[7]), full_membrane_stack_root(&[7, 0, 0, 1]));
    }

    #[test]
    fn soon_port_header_and_membrane_root_match_lean_kat() {
        let mem_root = full_membrane_stack_root(&[11, 22, 33]);
        assert_eq!(
            bytes32_to_words4(&mem_root),
            [
                0xe3d7_fff5_09d0_0e8d,
                0xa54a_ca9e_39ac_7f64,
                0xb600_66a9_1b9a_bcc8,
                0xc9cc_700f_dd5f_38ef,
            ]
        );
        let vk_seq: Digest50 = core::array::from_fn(|i| i as u8);
        let hdr = SoonPortHeader {
            soon_id: 42,
            mode: PipelineMode::CalleeTarget,
            constraint_book_vk: vk_seq,
            full_membrane_root: mem_root,
            open_era: 100,
            expiry_era: 500,
            stapled_value_digest: words4_to_bytes32([0x101, 0x102, 0x103, 0x104]),
            lattice_bound_digest: words4_to_bytes32([0x201, 0x202, 0x203, 0x204]),
        };
        assert_eq!(
            hdr.payload_words(),
            [
                0x0f09_a464_08d4_d0cb,
                0xa71a_7ecc_a27a_a232,
                0x3c0b_3294_e255_5c1f,
                0xa106_e1ec_3cc0_7a6d,
            ]
        );
    }
}
