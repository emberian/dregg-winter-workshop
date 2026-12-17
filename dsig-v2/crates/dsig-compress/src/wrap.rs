//! A committed `Keccak-GKR` or general `dsig-slab` proof whose table opening is one `Ring71` +
//! Outer-Committed `LaBRADOR` + Exact-`l_2` Tail proof.
//!
//! 1. [`dsig_slab::claim_batch`]: all `GF(2^320)` claims on the table become one claim `T~(r) = v`;
//! 2. [`crate::bridge`]: that claim crosses to `Fp61` via **blinded parity counts**
//!    (`c' = c + 2 * m`, with fresh OS-random `m` bound inside `root`) leaving one linear form
//!    on the committed bits plus a mask evaluation claim;
//! 3. [`dsig_lattice_pcs::prover::prove_open_linear_with_mask`]: both claims and booleanity are
//!    opened on the `Ring71` root commitment under `SecurityTier::Everyday80` by default
//!    (`delta_0 <= 1.0045`, `beta = 335`, `97.8`-bit classical / `86.1`-bit quantum Core-SVP;
//!    `SecurityTier::Standard128` uses `delta_0 <= 1.003409`, `beta = 499`, `145.7`-bit classical /
//!    `128.2`-bit quantum Core-SVP).
//!
//! CRS expansion is cached in a process-wide [`OnceLock`] so repeated parameter lookups and
//! verifications incur zero CRS setup overhead.

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::{RC, State, keccak_f, round};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, GkrError, GkrProof, ROW_VARS, Variant, boundary_words, stacked_boundary_words};
use dsig_lattice_pcs::commit::{OuterLab71Commitment, OuterLab71MaskedProverState, commit_bits_packed_with_mask};
use dsig_lattice_pcs::fold_rel::BridgeMaskClaim;
use dsig_lattice_pcs::params::{OuterLab71Params, ColumnKind};
use dsig_lattice_pcs::prover::OuterLab71Proof;
use dsig_lattice_pcs::ring71::SecurityTier;
use dsig_lattice_pcs::verifier::{OuterLab71VerifyError, verify_open_linear_with_mask};
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, PaddingError};

use dsig_slab::claim_batch::{
    BinClaim, BoundClaims, ClaimBatchError, ClaimBatchProof, ClaimView, Identity, prove_claim_batch,
    prove_claim_batch_bound_in, prove_claim_batch_in, verify_claim_batch,
    verify_claim_batch_bound_in, verify_claim_batch_in,
};
use crate::bridge::{
    BIN_BITS, BridgeError, BridgeProof, prove_bridge_with_masks, sample_bridge_masks, verify_bridge,
};

/// Seed of every `Ring71` matrix the wrap uses. The setup is transparent: all parties expand the
/// same public matrices from it (cached per `(bit_vars, mask_counts)` in a `OnceLock`).
pub const CRS_SEED: [u8; 32] = *b"dsig-compress/ring71-crs/v2\0\0\0\0\0";

/// Default number of high index bits the bridge sends blinded counts for (`320 * 2^l2` counts).
/// At `l2 = 2` (`1280` blinded counts = `5.35 KiB`), `2^8` permutations lands `< 64 KiB` outer proof
/// while halving `bridge::weight_at` (`2^(n - 2)`) so total verification stays `<= 15 ms`.
pub const DEFAULT_BRIDGE_L2: usize = 2;

/// Default bridge high-bit split for [`SlabOuterLabParams::new`]: `l2 = 0` (`320` blinded counts =
/// `1.40 KiB`), minimizing bridge overhead so `root + batch + bridge` stays `~4.2 KiB` alongside
/// the `Ring71` `OuterLab71Proof` opening (47,268 B at 2^18 and 58,023 B at 2^20 bits, Everyday80,
/// measured 2026-12-17).
pub const DEFAULT_SLAB_BRIDGE_L2: usize = 0;

/// Canonical 4-byte magic prefix for [`SlabOuterLabProof::to_bytes`].
pub const SLAB_OUTERLAB_MAGIC: [u8; 4] = *b"SPA1";

const LABEL_SPINE_PARAMS: &[u8] = b"dsig-compress/spine-outerlab/params";
const LABEL_SPINE_ROOT: &[u8] = b"dsig-compress/spine-outerlab/root";
const LABEL_SPINE_OPEN: &[u8] = b"dsig-compress/spine-outerlab/open";
const LABEL_SPINE_STATEMENT: &[u8] = b"dsig-compress/spine-outerlab/statement";
const LABEL_SPINE_RUN: &[u8] = b"dsig-compress/spine-outerlab/run";

fn cached_outerlab(bit_vars: usize, mask_counts: usize, tier: SecurityTier) -> Option<Arc<OuterLab71Params>> {
    type OuterLab71Cache = Mutex<HashMap<(usize, usize, SecurityTier), Arc<OuterLab71Params>>>;
    static CACHE: OnceLock<OuterLab71Cache> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(existing) = cache.lock().unwrap().get(&(bit_vars, mask_counts, tier)).cloned() {
        return Some(existing);
    }
    let built = Arc::new(OuterLab71Params::setup_norm1_with_mask_for_tier(bit_vars, mask_counts, tier, CRS_SEED)?);
    let mut guard = cache.lock().unwrap();
    Some(guard.entry((bit_vars, mask_counts, tier)).or_insert_with(|| built.clone()).clone())
}

/// Public parameters of a wrap over `instances` permutations.
#[derive(Clone)]
pub struct WrapParams {
    pub variant: Variant,
    pub instances: usize,
    /// Variables of the stacked `Input || Output` table: `ROW_VARS + log2(instances) + 1`.
    pub io_vars: usize,
    /// Variables of the committed bit table: `io_vars`, plus one for the checkpointed variant.
    pub bit_vars: usize,
    /// Low index bits the bridge sums over; the bridge verifier's work is `2^bridge_l1`.
    pub bridge_l1: usize,
    /// Cached transparent `Ring71` PCS parameters (shared across calls via `OnceLock`).
    pub outerlab: Arc<OuterLab71Params>,
}

impl WrapParams {
    /// Parameters with the default bridge split, for the 24-layer GKR.
    pub fn new(instances: usize) -> Option<Self> {
        Self::with_bridge_l2(instances, DEFAULT_BRIDGE_L2)
    }

    /// Parameters with the default bridge split, for the 12-layer checkpointed GKR.
    pub fn checkpointed(instances: usize) -> Option<Self> {
        Self::for_variant(Variant::Keccak24Checkpointed, instances, DEFAULT_BRIDGE_L2)
    }

    /// Parameters with the default bridge split, for the 12-round `TurboSHAKE` GKR (`RC[12..24]`).
    pub fn turboshake12(instances: usize) -> Option<Self> {
        Self::for_variant(Variant::TurboShake12, instances, DEFAULT_BRIDGE_L2)
    }

    /// Parameters for the 24-layer GKR with the bridge sending blinded counts for `2^l2` slices.
    pub fn with_bridge_l2(instances: usize, l2: usize) -> Option<Self> {
        Self::for_variant(Variant::Keccak24, instances, l2)
    }

    /// Parameters for `variant` with the bridge sending blinded counts for `2^l2` slices
    /// (`Everyday80` default tier).
    pub fn for_variant(variant: Variant, instances: usize, l2: usize) -> Option<Self> {
        Self::for_variant_with_tier(variant, instances, l2, SecurityTier::Everyday80)
    }

    /// Parameters with the default bridge split and an explicit [`SecurityTier`], for the 24-layer GKR.
    pub fn with_tier(instances: usize, tier: SecurityTier) -> Option<Self> {
        Self::for_variant_with_tier(Variant::Keccak24, instances, DEFAULT_BRIDGE_L2, tier)
    }

    /// Parameters for `variant` with the bridge sending blinded counts for `2^l2` slices at `tier`.
    pub fn for_variant_with_tier(
        variant: Variant,
        instances: usize,
        l2: usize,
        tier: SecurityTier,
    ) -> Option<Self> {
        if !instances.is_power_of_two() || instances < 2 {
            return None;
        }
        let io_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
        let bit_vars = match variant {
            Variant::Keccak24 | Variant::TurboShake12 => io_vars,
            Variant::Keccak24Checkpointed => io_vars + 1,
        };
        if l2 > bit_vars || crate::bridge::check_split(bit_vars, bit_vars - l2).is_err() {
            return None;
        }
        let mask_counts = BIN_BITS << l2;
        let outerlab = cached_outerlab(bit_vars, mask_counts, tier)?;
        Some(Self { variant, instances, io_vars, bit_vars, bridge_l1: bit_vars - l2, outerlab })
    }

    /// Security tier of the underlying `Ring71` `OuterLab71Params`.
    pub fn tier(&self) -> SecurityTier {
        self.outerlab.shape.tier
    }

    /// Whether the committed table carries the midpoint states (the checkpointed GKR).
    pub fn checkpointed_layout(&self) -> bool {
        self.variant == Variant::Keccak24Checkpointed
    }

    /// Check that all public fields match what [`Self::for_variant`] builds.
    pub fn check(&self) -> Result<(), WrapError> {
        let io_vars = ROW_VARS + self.instances.trailing_zeros() as usize + 1;
        let bit_vars = io_vars + self.checkpointed_layout() as usize;
        let expected_masks = if self.bridge_l1 <= bit_vars && bit_vars - self.bridge_l1 <= crate::bridge::MAX_BRIDGE_L2 {
            BIN_BITS << (bit_vars - self.bridge_l1)
        } else {
            return Err(WrapError::Shape);
        };
        let ok = matches!(
            self.variant,
            Variant::Keccak24 | Variant::Keccak24Checkpointed | Variant::TurboShake12
        ) && self.instances.is_power_of_two()
            && self.instances >= 2
            && self.io_vars == io_vars
            && self.bit_vars == bit_vars
            && crate::bridge::check_split(bit_vars, self.bridge_l1).is_ok()
            && self.outerlab.shape.num_vars == bit_vars
            && self.outerlab.shape.leaf_limbs == 1
            && self.outerlab.shape.mask_counts == expected_masks
            && self.outerlab.crs_seed == CRS_SEED;
        if ok { Ok(()) } else { Err(WrapError::Shape) }
    }

    pub fn bridge_l2(&self) -> usize {
        self.bit_vars - self.bridge_l1
    }

    /// Transcript encoding of the parameters.
    pub fn descriptor(&self) -> Vec<u8> {
        let variant_tag: u8 = match self.variant {
            Variant::Keccak24 => 24,
            Variant::Keccak24Checkpointed => 12,
            Variant::TurboShake12 => 0x8C,
        };
        let mut out = vec![variant_tag];
        for v in [self.instances, self.bit_vars, self.bridge_l1] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.outerlab.transcript_descriptor());
        out
    }
}

/// The table commitment and everything that discharges the claims on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrappedProof {
    pub root: OuterLab71Commitment,
    pub gkr: GkrProof,
    pub batch: ClaimBatchProof,
    pub bridge: BridgeProof,
    pub opening: OuterLab71Proof,
}

/// Byte sizes of the parts of a [`WrappedProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrappedBytes {
    pub root: usize,
    pub gkr: usize,
    pub batch: usize,
    pub bridge: usize,
    pub opening: usize,
}

impl WrappedBytes {
    pub fn total(&self) -> usize {
        self.root + self.gkr + self.batch + self.bridge + self.opening
    }

    /// Bytes of the outer wrapper (`root + batch + bridge + opening`, replacing `BinPcs`).
    pub fn outer(&self) -> usize {
        self.root + self.batch + self.bridge + self.opening
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WrapError {
    Shape,
    /// Opening proof carries a commitment root different from the verifier's bound root.
    RootMismatch,
    Gkr(GkrError),
    Batch(ClaimBatchError),
    Bridge(BridgeError),
    Opening(OuterLab71VerifyError),
    Proving(dsig_lattice_pcs::jl::ProveError),
    /// The logical table is not the tiled view of a committed table under its tiled [`Layout`].
    Padding(PaddingError),
}

impl From<GkrError> for WrapError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}

impl From<ClaimBatchError> for WrapError {
    fn from(e: ClaimBatchError) -> Self {
        Self::Batch(e)
    }
}

impl From<BridgeError> for WrapError {
    fn from(e: BridgeError) -> Self {
        Self::Bridge(e)
    }
}

impl WrappedProof {
    pub fn bytes(&self, params: &WrapParams) -> WrappedBytes {
        WrappedBytes {
            root: params.outerlab.commit_wire_bytes(),
            gkr: self.gkr.proof_size_bytes(),
            batch: self.batch.byte_len(),
            bridge: BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()),
            opening: self.opening.wire_bytes(),
        }
    }

    /// `root | gkr | batch | bridge | opening`, [`WrappedBytes::total`] bytes.
    pub fn to_bytes(&self, params: &WrapParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&self.root.to_wire_bytes());
        out.extend_from_slice(&self.gkr.to_bytes());
        out.extend_from_slice(&self.batch.to_bytes());
        out.extend_from_slice(&self.bridge.to_bytes(params.bridge_l1));
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    /// Decode a proof for `params`; `None` unless `bytes` is exactly one well-formed encoding.
    pub fn from_bytes(params: &WrapParams, gkr_len: usize, bytes: &[u8]) -> Option<Self> {
        let (root, rest) = bytes.split_at_checked(params.outerlab.commit_wire_bytes())?;
        let root = OuterLab71Commitment::from_wire_bytes(params.outerlab.shape.kappa_0, root)?;
        let (gkr, rest) = rest.split_at_checked(gkr_len)?;
        let gkr = GkrProof::from_bytes(gkr)?;
        let (batch, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * dsig_binfield::BIN_EXT_BYTES)?;
        let batch = ClaimBatchProof::from_bytes(params.bit_vars, batch)?;
        let (bridge, rest) = rest.split_at_checked(BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()))?;
        let bridge = BridgeProof::from_bytes(params.bridge_l1, params.bridge_l2(), bridge)?;
        let opening = OuterLab71Proof::from_bytes(&params.outerlab, ColumnKind::Bit, rest)?;
        Some(Self { root, gkr, batch, bridge, opening })
    }
}

fn lift(params: &WrapParams, table: Boundary, mut point: Vec<BinExt>) -> Vec<BinExt> {
    let (io_bit, mid_bit) = match table {
        Boundary::Input => (BinExt::ZERO, BinExt::ZERO),
        Boundary::Output => (BinExt::ONE, BinExt::ZERO),
        Boundary::Midpoint => (BinExt::ZERO, BinExt::ONE),
    };
    point.push(io_bit);
    if params.checkpointed_layout() {
        point.push(mid_bit);
    }
    point
}

fn boundary_claims(
    params: &WrapParams,
    root_bytes: &[u8],
    gkr: &GkrProof,
    t: &mut BinTranscript,
) -> Result<Vec<BinClaim>, WrapError> {
    let claims = dsig_keccak_gkr::verify(params.variant, params.instances, root_bytes, gkr, t)?;
    let expected: &[Boundary] = match params.variant {
        Variant::Keccak24 | Variant::TurboShake12 => &[Boundary::Output, Boundary::Input],
        Variant::Keccak24Checkpointed => &[Boundary::Output, Boundary::Midpoint, Boundary::Midpoint, Boundary::Input],
    };
    if claims.len() != expected.len()
        || claims.iter().zip(expected).any(|(c, b)| c.table != *b || c.point.len() + 1 != params.io_vars)
    {
        return Err(WrapError::Shape);
    }
    Ok(claims.into_iter().map(|c| (lift(params, c.table, c.point), c.value)).collect())
}

fn lift_extra(params: &WrapParams, more: Vec<BinClaim>) -> Result<Vec<BinClaim>, WrapError> {
    more.into_iter()
        .map(|(mut z, v)| {
            if z.len() != params.io_vars {
                return Err(WrapError::Shape);
            }
            if params.checkpointed_layout() {
                z.push(BinExt::ZERO);
            }
            Ok((z, v))
        })
        .collect()
}

fn committed_table(params: &WrapParams, inputs: &[State]) -> (Vec<u64>, usize, Vec<State>) {
    let outputs: Vec<State> = dsig_field::par::map_range(inputs.len(), 64, |i| {
        let mut s = inputs[i];
        match params.variant {
            Variant::TurboShake12 => {
                for &rc in &RC[12..24] {
                    round(&mut s, rc);
                }
            }
            Variant::Keccak24 | Variant::Keccak24Checkpointed => keccak_f(&mut s),
        }
        s
    });
    let mut table = stacked_boundary_words(inputs, &outputs);
    let io_words = table.len();
    if params.checkpointed_layout() {
        let midpoints: Vec<State> = dsig_field::par::map_range(inputs.len(), 64, |i| {
            let mut s = inputs[i];
            for &rc in &RC[..12] {
                round(&mut s, rc);
            }
            s
        });
        table.extend(boundary_words(&midpoints));
        table.resize(2 * io_words, 0);
    }
    (table, io_words, outputs)
}

/// Prove `Keccak-f[1600]` (or 12-round `TurboSHAKE`) on `inputs` using fresh cryptographic
/// randomness from the OS CSPRNG (`XofRng::from_os()`) for both commitment blinders and blinded
/// bridge parity masks.
pub fn prove_wrapped<X, E: From<WrapError>>(
    params: &WrapParams,
    variant: Variant,
    inputs: &[State],
    t: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript, &[u64], &[State]) -> Result<(Vec<BinClaim>, X), E>,
) -> Result<(Vec<State>, WrappedProof, X), E> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    prove_wrapped_with_rng(params, variant, inputs, t, &mut rng, extra)
}

/// [`prove_wrapped`] with a caller-provided [`XofRng`] for commitment blinders and bridge masks.
pub fn prove_wrapped_with_rng<X, E: From<WrapError>>(
    params: &WrapParams,
    variant: Variant,
    inputs: &[State],
    t: &mut BinTranscript,
    rng: &mut XofRng,
    extra: impl FnOnce(&mut BinTranscript, &[u64], &[State]) -> Result<(Vec<BinClaim>, X), E>,
) -> Result<(Vec<State>, WrappedProof, X), E> {
    params.check().map_err(E::from)?;
    if variant != params.variant || inputs.len() != params.instances {
        return Err(WrapError::Shape.into());
    }
    let (stacked, io_words, outputs) = committed_table(params, inputs);
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let masks = sample_bridge_masks(params.bridge_l2(), rng);
    let state = commit_bits_packed_with_mask(&params.outerlab, &stacked, masks, blinder_seed);
    let root_bytes = state.root().to_wire_bytes();
    t.absorb_header(b"dsig-compress/params", &params.descriptor());

    let mut replay = t.clone();
    let (boundary, gkr) = dsig_keccak_gkr::prove(variant, &root_bytes, inputs, t);
    debug_assert_eq!(boundary.outputs, outputs);
    debug_assert!(
        boundary.midpoints.is_empty()
            || boundary_words(&boundary.midpoints) == stacked[io_words..io_words + io_words / 2]
    );
    let mut claims = boundary_claims(params, &root_bytes, &gkr, &mut replay).map_err(E::from)?;
    let (more, x) = extra(t, &stacked[..io_words], &outputs)?;
    claims.extend(lift_extra(params, more).map_err(E::from)?);

    let (batch, point) = prove_claim_batch(&stacked, &claims, t).map_err(WrapError::from)?;
    let (root, value, opening, (bridge, form_val)) = state
        .open_once(
            &params.outerlab,
            t,
            |mask_raw, tr| {
                let (bridge, form) = prove_bridge_with_masks(&stacked, &point, params.bridge_l1, mask_raw, tr)?;
                let eta_powers = form.eta_powers.clone();
                let mask_eval = form.mask_eval;
                let form_val = form.value;
                Ok::<_, BridgeError>((form, eta_powers, mask_eval, (bridge, form_val)))
            },
            |tr| tr,
        )
        .map_err(|res| match res {
            Ok(be) => E::from(WrapError::Bridge(be)),
            Err(pe) => E::from(WrapError::Proving(pe)),
        })?;
    debug_assert_eq!(value, form_val);
    Ok((outputs, WrappedProof { root, gkr, batch, bridge, opening }, x))
}

/// Verifier of [`prove_wrapped`].
pub fn verify_wrapped<E: From<WrapError>>(
    params: &WrapParams,
    variant: Variant,
    proof: &WrappedProof,
    t: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript) -> Result<Vec<BinClaim>, E>,
) -> Result<(), E> {
    params.check().map_err(E::from)?;
    if variant != params.variant {
        return Err(WrapError::Shape.into());
    }
    let root_bytes = proof.root.to_wire_bytes();
    t.absorb_header(b"dsig-compress/params", &params.descriptor());
    let mut claims = boundary_claims(params, &root_bytes, &proof.gkr, t).map_err(E::from)?;
    claims.extend(lift_extra(params, extra(t)?).map_err(E::from)?);

    let (point, value) = verify_claim_batch(&claims, &proof.batch, t).map_err(WrapError::from)?;
    let form =
        verify_bridge(&point, value, params.bridge_l1, &proof.bridge, t).map_err(WrapError::from)?;
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    verify_open_linear_with_mask(
        &params.outerlab,
        &proof.root,
        &form,
        form.value,
        ColumnKind::Bit,
        None,
        Some(mc),
        &proof.opening,
        t,
    )
    .map_err(|e| WrapError::Opening(e).into())
}

// ------------------------------------------------------------------------------------------------
// Generalized `dsig-slab` outer OuterLab71 wrap (`SlabOuterLabParams` / `SlabOuterLabProof`)
// ------------------------------------------------------------------------------------------------

/// Public parameters for compressing arbitrary `dsig-slab` multilinear claims on a `2^bit_vars`-bit
/// table into one `Ring71` `OuterLab71Proof` opening.
#[derive(Clone)]
pub struct SlabOuterLabParams {
    pub bit_vars: usize,
    /// Low index bits summed over by the parity bridge (`bridge_l2 = bit_vars - bridge_l1`).
    pub bridge_l1: usize,
    /// Cached transparent `Ring71` PCS parameters (shared across calls via `OnceLock`).
    pub outerlab: Arc<OuterLab71Params>,
}

impl SlabOuterLabParams {
    /// Build parameters for a `2^bit_vars`-bit table using [`DEFAULT_SLAB_BRIDGE_L2`] (`l2 = 0`)
    /// at the default [`SecurityTier::Everyday80`] tier.
    pub fn new(bit_vars: usize) -> Option<Self> {
        Self::with_bridge_l2_for_tier(bit_vars, DEFAULT_SLAB_BRIDGE_L2, SecurityTier::Everyday80)
    }

    /// Build parameters for a `2^bit_vars`-bit table at an explicit [`SecurityTier`].
    pub fn new_for_tier(bit_vars: usize, tier: SecurityTier) -> Option<Self> {
        Self::with_bridge_l2_for_tier(bit_vars, DEFAULT_SLAB_BRIDGE_L2, tier)
    }

    /// Build parameters directly from a `dsig-slab` [`Layout`], for its committed table
    /// (`Everyday80` default tier).
    pub fn for_layout(layout: &Layout) -> Option<Self> {
        Self::new(layout.committed_vars())
    }

    /// Build parameters directly from a `dsig-slab` [`Layout`] at an explicit [`SecurityTier`].
    pub fn for_layout_with_tier(layout: &Layout, tier: SecurityTier) -> Option<Self> {
        Self::new_for_tier(layout.committed_vars(), tier)
    }

    /// Build parameters directly from a `dsig-slab` [`Layout`] matching a deployable [`BinTarget`]:
    /// every 128-bit target (`Classical128` / `Qrom128`) enforces [`SecurityTier::Standard128`]
    /// (`128.2`-bit quantum Core-SVP), never silently downgrading to `Everyday80`; [`BinTarget::Everyday80`]
    /// takes [`SecurityTier::Everyday80`].
    pub fn for_layout_for_target(layout: &Layout, target: BinTarget) -> Option<Self> {
        if !target.is_deployable() {
            return None;
        }
        let tier = match target {
            BinTarget::Classical128 | BinTarget::Qrom128 | BinTarget::Qrom148 => SecurityTier::Standard128,
            BinTarget::Everyday80 => SecurityTier::Everyday80,
            _ => return None,
        };
        Self::for_layout_with_tier(layout, tier)
    }

    /// Build parameters with explicit bridge slice count `2^l2` (`320 * 2^l2` blinded counts)
    /// at the default [`SecurityTier::Everyday80`] tier.
    pub fn with_bridge_l2(bit_vars: usize, l2: usize) -> Option<Self> {
        Self::with_bridge_l2_for_tier(bit_vars, l2, SecurityTier::Everyday80)
    }

    /// Build parameters with explicit bridge slice count `2^l2` and [`SecurityTier`].
    pub fn with_bridge_l2_for_tier(bit_vars: usize, l2: usize, tier: SecurityTier) -> Option<Self> {
        if l2 > bit_vars || crate::bridge::check_split(bit_vars, bit_vars - l2).is_err() {
            return None;
        }
        let mask_counts = BIN_BITS << l2;
        let outerlab = cached_outerlab(bit_vars, mask_counts, tier)?;
        Some(Self { bit_vars, bridge_l1: bit_vars - l2, outerlab })
    }

    /// Security tier of the underlying `Ring71` `OuterLab71Params`.
    pub fn tier(&self) -> SecurityTier {
        self.outerlab.shape.tier
    }

    pub fn bridge_l2(&self) -> usize {
        self.bit_vars - self.bridge_l1
    }

    /// Check that all public fields are consistent with [`Self::with_bridge_l2`].
    pub fn check(&self) -> Result<(), WrapError> {
        let expected_masks =
            if self.bridge_l1 <= self.bit_vars && self.bit_vars - self.bridge_l1 <= crate::bridge::MAX_BRIDGE_L2 {
                BIN_BITS << (self.bit_vars - self.bridge_l1)
            } else {
                return Err(WrapError::Shape);
            };
        let ok = crate::bridge::check_split(self.bit_vars, self.bridge_l1).is_ok()
            && self.outerlab.shape.num_vars == self.bit_vars
            && self.outerlab.shape.leaf_limbs == 1
            && self.outerlab.shape.mask_counts == expected_masks
            && self.outerlab.crs_seed == CRS_SEED;
        if ok { Ok(()) } else { Err(WrapError::Shape) }
    }

    /// Canonical transcript encoding of the spine OuterLab71 parameters.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 + 16 + 64);
        out.extend_from_slice(&SLAB_OUTERLAB_MAGIC);
        out.extend_from_slice(&(self.bit_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.bridge_l1 as u64).to_le_bytes());
        out.extend_from_slice(&self.outerlab.transcript_descriptor());
        out
    }
}

/// Prover commitment state returned by [`commit_slab_outerlab`] and consumed by [`prove_slab_outerlab`].
///
/// The inner [`OuterLab71MaskedProverState`] (containing the one-time parity mask `mask_raw`) is private
/// and non-`Clone`, so callers cannot extract or reuse the commitment's parity mask across two
/// openings in safe Rust.
pub struct SlabOuterLabCommitState {
    state: OuterLab71MaskedProverState,
    /// The committed table when the layout is tiled (else the logical table is committed).
    dense: Option<Vec<u64>>,
}

impl SlabOuterLabCommitState {
    pub fn root(&self) -> &OuterLab71Commitment {
        self.state.root()
    }
}

/// Byte breakdown of a serialized [`SlabOuterLabProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabOuterLabBytes {
    pub magic: usize,
    pub root: usize,
    pub batch: usize,
    pub bridge: usize,
    pub opening: usize,
}

impl SlabOuterLabBytes {
    pub fn total(&self) -> usize {
        self.magic + self.root + self.batch + self.bridge + self.opening
    }
}

/// Compressed `Ring71` OuterLab71 opening discharging an arbitrary slice of `dsig-slab` [`Claim`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabOuterLabProof {
    pub root: OuterLab71Commitment,
    pub batch: ClaimBatchProof,
    pub bridge: BridgeProof,
    pub opening: OuterLab71Proof,
}

impl SlabOuterLabProof {
    pub fn bytes(&self, params: &SlabOuterLabParams) -> SlabOuterLabBytes {
        SlabOuterLabBytes {
            magic: SLAB_OUTERLAB_MAGIC.len(),
            root: params.outerlab.commit_wire_bytes(),
            batch: self.batch.byte_len(),
            bridge: BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()),
            opening: self.opening.wire_bytes(),
        }
    }

    /// Canonical binary encoding: `b"SPA1" | root | batch | bridge | opening`.
    pub fn to_bytes(&self, params: &SlabOuterLabParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&SLAB_OUTERLAB_MAGIC);
        out.extend_from_slice(&self.root.to_wire_bytes());
        out.extend_from_slice(&self.batch.to_bytes());
        out.extend_from_slice(&self.bridge.to_bytes(params.bridge_l1));
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    /// Decode a canonical [`SlabOuterLabProof`]; returns `None` on bad magic, invalid params,
    /// truncation, or trailing bytes.
    pub fn from_bytes(params: &SlabOuterLabParams, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let (magic, rest) = bytes.split_at_checked(SLAB_OUTERLAB_MAGIC.len())?;
        if magic != SLAB_OUTERLAB_MAGIC {
            return None;
        }
        let (root, rest) = rest.split_at_checked(params.outerlab.commit_wire_bytes())?;
        let root = OuterLab71Commitment::from_wire_bytes(params.outerlab.shape.kappa_0, root)?;
        let (batch, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * dsig_binfield::BIN_EXT_BYTES)?;
        let batch = ClaimBatchProof::from_bytes(params.bit_vars, batch)?;
        let (bridge, rest) = rest.split_at_checked(BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()))?;
        let bridge = BridgeProof::from_bytes(params.bridge_l1, params.bridge_l2(), bridge)?;
        let opening = OuterLab71Proof::from_bytes(&params.outerlab, ColumnKind::Bit, rest)?;
        Some(Self { root, batch, bridge, opening })
    }
}

/// Commit a `dsig-slab` [`Bits`] table (its layout's committed table: the dense table of the
/// pieces when the layout is tiled) under [`SlabOuterLabParams`] using `rng` and bind the parameters
/// and commitment root into `t` before any coprocessor runs.
pub fn commit_slab_outerlab(
    params: &SlabOuterLabParams,
    table: &Bits<'_>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabOuterLabCommitState, WrapError> {
    params.check()?;
    if table.layout.committed_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(WrapError::Shape);
    }
    let dense = table.layout.committed_table(table.words).map_err(WrapError::Padding)?;
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let masks = sample_bridge_masks(params.bridge_l2(), rng);
    let state = commit_bits_packed_with_mask(&params.outerlab, dense.as_deref().unwrap_or(table.words), masks, blinder_seed);
    t.absorb_header(LABEL_SPINE_PARAMS, &params.descriptor());
    // `Ring71` elements packed at 61 bits a coefficient (`RING71_WIRE_BYTES` each), not whole words.
    t.absorb_header(LABEL_SPINE_ROOT, &state.root().to_wire_bytes());
    Ok(SlabOuterLabCommitState { state, dense })
}

/// [`commit_slab_outerlab`] seeded from the OS CSPRNG (`XofRng::from_os()`).
pub fn commit_slab_outerlab_os(
    params: &SlabOuterLabParams,
    table: &Bits<'_>,
    t: &mut BinTranscript,
) -> Result<SlabOuterLabCommitState, WrapError> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    commit_slab_outerlab(params, table, &mut rng, t)
}

/// Verifier-side binding matching [`commit_slab_outerlab`]: call before running coprocessor verifiers.
pub fn bind_slab_outerlab(
    params: &SlabOuterLabParams,
    root: &OuterLab71Commitment,
    t: &mut BinTranscript,
) -> Result<(), WrapError> {
    params.check()?;
    if root.0.len() != params.outerlab.shape.kappa_0 {
        return Err(WrapError::Shape);
    }
    t.absorb_header(LABEL_SPINE_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_SPINE_ROOT, &root.to_wire_bytes());
    Ok(())
}

/// Discharge an arbitrary non-empty slice of `dsig-slab` [`Claim`]s (on the logical table of
/// `table.layout`) against a committed [`SlabOuterLabCommitState`] on the shared [`BinTranscript`].
///
/// Consumes `commit` by value so the commit-time one-time parity mask `mask_raw` cannot be reused
/// across two openings.
pub fn prove_slab_outerlab(
    params: &SlabOuterLabParams,
    table: &Bits<'_>,
    commit: SlabOuterLabCommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SlabOuterLabProof, WrapError> {
    prove_slab_outerlab_inner(params, table, commit, claims, None, t)
}

fn prove_slab_outerlab_inner(
    params: &SlabOuterLabParams,
    table: &Bits<'_>,
    commit: SlabOuterLabCommitState,
    claims: &[Claim],
    bound: Option<&BoundClaims>,
    t: &mut BinTranscript,
) -> Result<SlabOuterLabProof, WrapError> {
    params.check()?;
    if table.layout.committed_vars() != params.bit_vars
        || table.words.len() != table.layout.words()
        || commit.state.root().0.len() != params.outerlab.shape.kappa_0
        || claims.is_empty()
        || claims.iter().any(|(z, _)| z.len() != table.layout.bit_vars())
    {
        return Err(WrapError::Shape);
    }
    t.absorb_header(LABEL_SPINE_OPEN, &params.descriptor());
    t.absorb_header(LABEL_SPINE_OPEN, &commit.state.root().to_wire_bytes());
    let SlabOuterLabCommitState { state, dense } = commit;
    let words = dense.as_deref().unwrap_or(table.words);
    let (batch, point) = match bound {
        Some(b) => prove_claim_batch_bound_in(b, table.layout, words, claims, t)?,
        None => prove_claim_batch_in(table.layout, words, claims, t)?,
    };
    let (root, value, opening, (bridge, form_val)) = state
        .open_once(
            &params.outerlab,
            t,
            |mask_raw, tr| {
                let (bridge, form) = prove_bridge_with_masks(words, &point, params.bridge_l1, mask_raw, tr)?;
                let eta_powers = form.eta_powers.clone();
                let mask_eval = form.mask_eval;
                let form_val = form.value;
                Ok::<_, BridgeError>((form, eta_powers, mask_eval, (bridge, form_val)))
            },
            |tr| tr,
        )
        .map_err(|res| match res {
            Ok(be) => WrapError::Bridge(be),
            Err(pe) => WrapError::Proving(pe),
        })?;
    debug_assert_eq!(value, form_val);
    Ok(SlabOuterLabProof { root, batch, bridge, opening })
}

/// Verify a [`SlabOuterLabProof`] discharging `claims` on the committed table itself against
/// `expected_root` on the shared [`BinTranscript`].
pub fn verify_slab_outerlab(
    params: &SlabOuterLabParams,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    proof: &SlabOuterLabProof,
    t: &mut BinTranscript,
) -> Result<(), WrapError> {
    verify_slab_outerlab_in(params, &Identity(params.bit_vars), expected_root, claims, proof, t)
}

/// [`verify_slab_outerlab`] for claims on the table `view` makes of the committed table (a
/// [`Layout`]'s logical table).
pub fn verify_slab_outerlab_in<V: ClaimView + ?Sized>(
    params: &SlabOuterLabParams,
    view: &V,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    proof: &SlabOuterLabProof,
    t: &mut BinTranscript,
) -> Result<(), WrapError> {
    verify_slab_outerlab_inner(params, view, expected_root, claims, None, proof, t)
}

fn verify_slab_outerlab_inner<V: ClaimView + ?Sized>(
    params: &SlabOuterLabParams,
    view: &V,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    bound: Option<&BoundClaims>,
    proof: &SlabOuterLabProof,
    t: &mut BinTranscript,
) -> Result<(), WrapError> {
    params.check()?;
    if &proof.root != expected_root {
        return Err(WrapError::RootMismatch);
    }
    if claims.is_empty()
        || view.committed_vars() != params.bit_vars
        || proof.root.0.len() != params.outerlab.shape.kappa_0
        || claims.iter().any(|(z, _)| z.len() != view.claim_vars())
    {
        return Err(WrapError::Shape);
    }
    t.absorb_header(LABEL_SPINE_OPEN, &params.descriptor());
    t.absorb_header(LABEL_SPINE_OPEN, &proof.root.to_wire_bytes());
    let (point, value) = match bound {
        Some(b) => verify_claim_batch_bound_in(b, view, claims, &proof.batch, t)?,
        None => verify_claim_batch_in(view, claims, &proof.batch, t)?,
    };
    let form = verify_bridge(&point, value, params.bridge_l1, &proof.bridge, t)?;
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    verify_open_linear_with_mask(
        &params.outerlab,
        &proof.root,
        &form,
        form.value,
        ColumnKind::Bit,
        None,
        Some(mc),
        &proof.opening,
        t,
    )
    .map_err(WrapError::Opening)
}

/// High-level `dsig-slab` prover driver backed by [`SlabOuterLabProof`] instead of `BinPcs`.
pub struct SlabOuterLabProver {
    params: SlabOuterLabParams,
    layout: Layout,
    words: Vec<u64>,
    commit: SlabOuterLabCommitState,
    claims: Vec<Claim>,
    bound_claims: BoundClaims,
    runs: usize,
}

impl SlabOuterLabProver {
    /// Commit the logical table `words` (length `layout.words()`; under a tiled layout its
    /// committed table), bind `statement` and the OuterLab71 root into `t`.
    pub fn commit(
        params: SlabOuterLabParams,
        layout: Layout,
        words: Vec<u64>,
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, WrapError> {
        if layout.committed_vars() != params.bit_vars || words.len() != layout.words() {
            return Err(WrapError::Shape);
        }
        t.absorb_header(LABEL_SPINE_STATEMENT, statement);
        let bits = Bits { layout: &layout, words: &words };
        let commit = commit_slab_outerlab(&params, &bits, rng, t)?;
        Ok(Self { params, layout, words, commit, claims: Vec::new(), bound_claims: BoundClaims::empty(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        self.commit.root()
    }

    /// Run a transparent `dsig-slab` coprocessor on the shared table and record its claims.
    pub fn run<C: CoProver>(&mut self, co: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, C::Error> {
        t.absorb_word(LABEL_SPINE_RUN, self.runs as u64);
        self.runs += 1;
        let bits = Bits { layout: &self.layout, words: &self.words };
        let (proof, claims) = co.prove(&bits, rng, t)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Append additional externally produced claims (for example from a wiring check), absorbing
    /// their count, points and values into `t` before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
    }

    /// Discharge all collected claims into one compressed [`SlabOuterLabProof`].
    pub fn open(self, t: &mut BinTranscript) -> Result<SlabOuterLabProof, WrapError> {
        let bits = Bits { layout: &self.layout, words: &self.words };
        prove_slab_outerlab_inner(&self.params, &bits, self.commit, &self.claims, Some(&self.bound_claims), t)
    }
}

/// High-level `dsig-slab` verifier driver matching [`SlabOuterLabProver`].
pub struct SlabOuterLabVerifier {
    params: SlabOuterLabParams,
    layout: Layout,
    root: OuterLab71Commitment,
    claims: Vec<Claim>,
    bound_claims: BoundClaims,
    runs: usize,
}

impl SlabOuterLabVerifier {
    /// Bind `statement` and `root` into `t` before running coprocessor verifiers.
    pub fn new(
        params: SlabOuterLabParams,
        layout: Layout,
        root: &OuterLab71Commitment,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, WrapError> {
        if layout.committed_vars() != params.bit_vars {
            return Err(WrapError::Shape);
        }
        t.absorb_header(LABEL_SPINE_STATEMENT, statement);
        bind_slab_outerlab(&params, root, t)?;
        Ok(Self { params, layout, root: root.clone(), claims: Vec::new(), bound_claims: BoundClaims::empty(), runs: 0 })
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    /// Verify one transparent coprocessor proof and record its returned claims.
    pub fn run<C: CoVerifier>(&mut self, co: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), C::Error> {
        t.absorb_word(LABEL_SPINE_RUN, self.runs as u64);
        self.runs += 1;
        let claims = co.verify(&self.layout, proof, t)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Append additional externally verified claims, absorbing their count, points and values into
    /// `t` before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
    }

    /// Verify `opening` against the bound root and every recorded claim.
    pub fn finish(self, opening: &SlabOuterLabProof, t: &mut BinTranscript) -> Result<(), WrapError> {
        if opening.root != self.root {
            return Err(WrapError::RootMismatch);
        }
        verify_slab_outerlab_inner(&self.params, &self.layout, &self.root, &self.claims, Some(&self.bound_claims), opening, t)
    }
}
