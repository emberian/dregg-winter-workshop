//! A committed `Keccak-GKR` whose table opening is one `Ring71` + Outer-Committed `LaBRADOR` +
//! Exact-`l_2` Tail proof.
//!
//! 1. [`crate::batch`]: all `GF(2^320)` claims on the table become one claim `T~(r) = v`;
//! 2. [`crate::bridge`]: that claim crosses to `Fp61` via **blinded parity counts**
//!    (`c' = c + 2 * m`, with fresh OS-random `m` bound inside `root`) leaving one linear form
//!    on the committed bits plus a mask evaluation claim;
//! 3. [`dsig_lattice_pcs::prover::prove_open_linear_with_mask`]: both claims and booleanity are
//!    opened on the `Ring71` root commitment with `>= 128`-bit Module-SIS soundness
//!    (`delta_0 <= 1.0045` on every tier and round).
//!
//! CRS expansion is cached in a process-wide [`OnceLock`] so repeated parameter lookups and
//! verifications incur zero CRS setup overhead.

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::keccak::{RC, State, keccak_f, round};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, GkrError, GkrProof, ROW_VARS, Variant, boundary_words, stacked_boundary_words};
use dsig_lattice_pcs::commit::{AkitaCommitment, commit_bits_packed_with_mask};
use dsig_lattice_pcs::fold_rel::BridgeMaskClaim;
use dsig_lattice_pcs::params::{AkitaParams, ColumnKind};
use dsig_lattice_pcs::prover::{AkitaProof, prove_open_linear_with_mask};
use dsig_lattice_pcs::verifier::{AkitaVerifyError, verify_open_linear_with_mask};

use crate::batch::{BatchError, BatchProof, BinClaim, prove_batch, verify_batch};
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

fn cached_akita(bit_vars: usize, mask_counts: usize) -> Option<Arc<AkitaParams>> {
    static CACHE: OnceLock<Mutex<HashMap<(usize, usize), Arc<AkitaParams>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(existing) = cache.lock().unwrap().get(&(bit_vars, mask_counts)).cloned() {
        return Some(existing);
    }
    let built = Arc::new(AkitaParams::setup_norm1_with_mask(bit_vars, mask_counts, CRS_SEED)?);
    let mut guard = cache.lock().unwrap();
    Some(guard.entry((bit_vars, mask_counts)).or_insert_with(|| built.clone()).clone())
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
    pub akita: Arc<AkitaParams>,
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

    /// Parameters for the 24-layer GKR with the bridge sending blinded counts for `2^l2` slices.
    pub fn with_bridge_l2(instances: usize, l2: usize) -> Option<Self> {
        Self::for_variant(Variant::Keccak24, instances, l2)
    }

    /// Parameters for `variant` with the bridge sending blinded counts for `2^l2` slices.
    pub fn for_variant(variant: Variant, instances: usize, l2: usize) -> Option<Self> {
        if !instances.is_power_of_two() || instances < 2 {
            return None;
        }
        let io_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
        let bit_vars = match variant {
            Variant::Keccak24 => io_vars,
            Variant::Keccak24Checkpointed => io_vars + 1,
            Variant::TurboShake12 => return None,
        };
        if l2 > bit_vars || crate::bridge::check_split(bit_vars, bit_vars - l2).is_err() {
            return None;
        }
        let mask_counts = BIN_BITS << l2;
        let akita = cached_akita(bit_vars, mask_counts)?;
        Some(Self { variant, instances, io_vars, bit_vars, bridge_l1: bit_vars - l2, akita })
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
        let ok = matches!(self.variant, Variant::Keccak24 | Variant::Keccak24Checkpointed)
            && self.instances.is_power_of_two()
            && self.instances >= 2
            && self.io_vars == io_vars
            && self.bit_vars == bit_vars
            && crate::bridge::check_split(bit_vars, self.bridge_l1).is_ok()
            && self.akita.shape.num_vars == bit_vars
            && self.akita.shape.leaf_limbs == 1
            && self.akita.shape.mask_counts == expected_masks
            && self.akita.crs_seed == CRS_SEED;
        if ok { Ok(()) } else { Err(WrapError::Shape) }
    }

    pub fn bridge_l2(&self) -> usize {
        self.bit_vars - self.bridge_l1
    }

    /// Transcript encoding of the parameters.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = vec![self.variant.gkr_rounds() as u8];
        for v in [self.instances, self.bit_vars, self.bridge_l1] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.akita.transcript_descriptor());
        out
    }
}

/// The table commitment and everything that discharges the claims on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrappedProof {
    pub root: AkitaCommitment,
    pub gkr: GkrProof,
    pub batch: BatchProof,
    pub bridge: BridgeProof,
    pub opening: AkitaProof,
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
    Gkr(GkrError),
    Batch(BatchError),
    Bridge(BridgeError),
    Opening(AkitaVerifyError),
    Proving(dsig_lattice_pcs::tail::ProveError),
}

impl From<GkrError> for WrapError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}

impl From<BatchError> for WrapError {
    fn from(e: BatchError) -> Self {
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
            root: params.akita.commit_wire_bytes(),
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
        let (root, rest) = bytes.split_at_checked(params.akita.commit_wire_bytes())?;
        let root = AkitaCommitment::from_wire_bytes(params.akita.shape.kappa_0, root)?;
        let (gkr, rest) = rest.split_at_checked(gkr_len)?;
        let gkr = GkrProof::from_bytes(gkr)?;
        let (batch, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * dsig_binfield::BIN_EXT_BYTES)?;
        let batch = BatchProof::from_bytes(params.bit_vars, batch)?;
        let (bridge, rest) = rest.split_at_checked(BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()))?;
        let bridge = BridgeProof::from_bytes(params.bridge_l1, params.bridge_l2(), bridge)?;
        let opening = AkitaProof::from_bytes(&params.akita, ColumnKind::Bit, rest)?;
        Some(Self { root, gkr, batch, bridge, opening })
    }
}

/// Bytes of the `Keccak-GKR` proof of `variant` over `instances` permutations.
pub fn gkr_proof_len(variant: Variant, instances: usize) -> usize {
    let mixed = variant == Variant::Keccak24Checkpointed;
    let n = ROW_VARS + instances.trailing_zeros() as usize + mixed as usize;
    let top = 1 + mixed as usize;
    let elements = top + variant.gkr_rounds() * (2 * n + 3 + 2 * ROW_VARS + 1) + mixed as usize;
    2 + dsig_binfield::BIN_EXT_BYTES * elements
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
        Variant::Keccak24 => &[Boundary::Output, Boundary::Input],
        Variant::Keccak24Checkpointed => &[Boundary::Output, Boundary::Midpoint, Boundary::Midpoint, Boundary::Input],
        Variant::TurboShake12 => return Err(WrapError::Shape),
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
        keccak_f(&mut s);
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

/// Prove `Keccak-f[1600]` on `inputs` using fresh cryptographic randomness from the OS CSPRNG
/// (`XofRng::from_os()`) for both commitment blinders and blinded bridge parity masks.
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
    let state = commit_bits_packed_with_mask(&params.akita, &stacked, masks, blinder_seed);
    let root_bytes = state.root.to_wire_bytes();
    t.absorb(b"dsig-compress/params", &params.descriptor());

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

    let (batch, point) = prove_batch(&stacked, &claims, t).map_err(|e| WrapError::from(e).into())?;
    let (bridge, form) = prove_bridge_with_masks(&stacked, &point, params.bridge_l1, &state.mask_raw, t)
        .map_err(|e| WrapError::from(e).into())?;
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    let (value, opening) = prove_open_linear_with_mask(&params.akita, &state, &form, Some(mc), t.inner_mut())
        .map_err(|e| E::from(WrapError::Proving(e)))?;
    debug_assert_eq!(value, form.value);
    Ok((outputs, WrappedProof { root: state.root, gkr, batch, bridge, opening }, x))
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
    t.absorb(b"dsig-compress/params", &params.descriptor());
    let mut claims = boundary_claims(params, &root_bytes, &proof.gkr, t).map_err(E::from)?;
    claims.extend(lift_extra(params, extra(t)?).map_err(E::from)?);

    let (point, value) = verify_batch(&claims, &proof.batch, t).map_err(|e| WrapError::from(e).into())?;
    let form =
        verify_bridge(&point, value, params.bridge_l1, &proof.bridge, t).map_err(|e| WrapError::from(e).into())?;
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    verify_open_linear_with_mask(
        &params.akita,
        &proof.root,
        &form,
        form.value,
        ColumnKind::Bit,
        None,
        Some(mc),
        &proof.opening,
        t.inner_mut(),
    )
    .map_err(|e| WrapError::Opening(e).into())
}
