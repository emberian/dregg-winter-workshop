//! A committed `Keccak-GKR` whose table opening is one `Akita` / `LaBRADOR` proof.
//!
//! [`dsig_keccak_gkr::prove_committed_with`] commits the stacked `Input || Output` bit table in
//! `BinPcs` and ends in a `BinPcs` opening of every claim on it. Here the same table is committed
//! as an `Akita` bit column over `R_{p61}`, and the claims are discharged by
//! 1. [`crate::batch`]: all `GF(2^320)` claims on the table become one claim `T~(r) = v`;
//! 2. [`crate::bridge`]: that claim becomes one linear form over `Fp61` on the same bits;
//! 3. [`dsig_lattice_pcs::prover::prove_open_linear`]: the form is opened on the commitment,
//!    together with the proof that the committed column is a bit vector.
//!
//! One transcript runs through all of it: the `GF(2^320)` and `Ext5` challenges are squeezed from
//! the same sponge ([`BinTranscript::inner_mut`]).
//!
//! The wrap is not zero knowledge: `Akita` is binding and not hiding, and the bridge sends
//! integer counts of the table in the clear.

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::keccak::{State, keccak_f};
use dsig_keccak_gkr::{GkrError, GkrProof, ROW_VARS, Variant, stacked_boundary_words};
use dsig_lattice_pcs::commit::{AkitaCommitment, commit_bits_packed};
use dsig_lattice_pcs::params::{AkitaParams, COMMIT_WIRE_BYTES, ColumnKind};
use dsig_lattice_pcs::prover::{AkitaProof, prove_open_linear};
use dsig_lattice_pcs::verifier::{AkitaVerifyError, verify_open_linear};

use crate::batch::{BatchError, BatchProof, BinClaim, prove_batch, verify_batch};
use crate::bridge::{BridgeError, BridgeProof, prove_bridge, verify_bridge};

/// Seed of every `Akita` matrix the wrap uses. The setup is transparent: all parties expand the
/// same public matrices from it.
pub const CRS_SEED: [u8; 32] = *b"dsig-compress/akita-crs/v1\0\0\0\0\0\0";

/// Default number of high index bits the bridge sends counts for (`320 * 2^l2` counts).
pub const DEFAULT_BRIDGE_L2: usize = 4;

/// Public parameters of a wrap over `instances` permutations.
pub struct WrapParams {
    pub instances: usize,
    /// Variables of the committed bit table: `ROW_VARS + log2(instances) + 1`.
    pub bit_vars: usize,
    /// Low index bits the bridge sums over; the bridge verifier's work is `2^bridge_l1`.
    pub bridge_l1: usize,
    pub akita: AkitaParams,
}

impl WrapParams {
    /// Parameters with the default bridge split.
    pub fn new(instances: usize) -> Option<Self> {
        Self::with_bridge_l2(instances, DEFAULT_BRIDGE_L2)
    }

    /// Parameters with the bridge sending counts for `2^l2` slices. `None` unless `instances`
    /// is a power of two whose table has between 12 and 26 variables and the bridge supports the
    /// split ([`crate::bridge::check_split`]).
    pub fn with_bridge_l2(instances: usize, l2: usize) -> Option<Self> {
        if !instances.is_power_of_two() {
            return None;
        }
        let bit_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
        if l2 > bit_vars || crate::bridge::check_split(bit_vars, bit_vars - l2).is_err() {
            return None;
        }
        let akita = AkitaParams::setup_norm1(bit_vars, CRS_SEED)?;
        Some(Self { instances, bit_vars, bridge_l1: bit_vars - l2, akita })
    }

    pub fn bridge_l2(&self) -> usize {
        self.bit_vars - self.bridge_l1
    }

    /// Transcript encoding of the parameters. The GKR binds its own variant and instance count,
    /// and the opening binds the `Akita` descriptor again.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = Vec::new();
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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WrapError {
    /// Wrong instance count, a variant other than `Keccak24`, or a claim on the wrong number of variables.
    Shape,
    Gkr(GkrError),
    Batch(BatchError),
    Bridge(BridgeError),
    Opening(AkitaVerifyError),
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
            root: COMMIT_WIRE_BYTES,
            gkr: self.gkr.proof_size_bytes(),
            batch: self.batch.byte_len(),
            bridge: BridgeProof::byte_len_for(params.bridge_l1, params.bridge_l2()),
            opening: self.opening.wire_bytes(),
        }
    }

    /// `root | gkr | batch | bridge | opening`, each part of the length the parameters imply.
    /// [`WrappedBytes::total`] bytes.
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
        let (root, rest) = bytes.split_at_checked(COMMIT_WIRE_BYTES)?;
        let root = AkitaCommitment::from_wire_bytes(root.try_into().ok()?)?;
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
    let n = ROW_VARS + instances.trailing_zeros() as usize;
    2 + dsig_binfield::BIN_EXT_BYTES * (1 + variant.gkr_rounds() * (2 * n + 3 + 2 * ROW_VARS + 1))
}

/// The two boundary claims of the GKR as claims on the stacked table (top variable `1` = `Output`).
fn boundary_claims(
    variant: Variant,
    instances: usize,
    root_bytes: &[u8],
    gkr: &GkrProof,
    t: &mut BinTranscript,
) -> Result<Vec<BinClaim>, GkrError> {
    let claims = dsig_keccak_gkr::verify(variant, instances, root_bytes, gkr, t)?;
    let [out, inp] = <[_; 2]>::try_from(claims).map_err(|_| GkrError::ProofShape)?;
    let (mut out_pt, mut in_pt) = (out.point, inp.point);
    out_pt.push(BinExt::ONE);
    in_pt.push(BinExt::ZERO);
    Ok(vec![(out_pt, out.value), (in_pt, inp.value)])
}

/// Prove `Keccak-f[1600]` on `inputs` with the stacked `Input || Output` table committed in
/// `Akita`, and discharge the GKR's boundary claims and the claims of `extra` with one
/// linear-form opening.
///
/// `extra(transcript, stacked, outputs)` runs after the GKR, as in
/// [`dsig_keccak_gkr::prove_committed_with`], and returns further claims `(z, table~(z))` on the
/// committed table with its own proof data. The transcript must already bind the statement.
pub fn prove_wrapped<X, E: From<WrapError>>(
    params: &WrapParams,
    variant: Variant,
    inputs: &[State],
    t: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript, &[u64], &[State]) -> Result<(Vec<BinClaim>, X), E>,
) -> Result<(Vec<State>, WrappedProof, X), E> {
    if variant != Variant::Keccak24 || inputs.len() != params.instances {
        return Err(WrapError::Shape.into());
    }
    let outputs: Vec<State> = dsig_field::par::map_range(inputs.len(), 64, |i| {
        let mut s = inputs[i];
        keccak_f(&mut s);
        s
    });
    let stacked = stacked_boundary_words(inputs, &outputs);
    // The commitment is not hiding, so the root's blinding rows are expanded from a fixed seed.
    let state = commit_bits_packed(&params.akita, &stacked, [0u8; 32]);
    let root_bytes = state.root.to_wire_bytes();
    t.absorb(b"dsig-compress/params", &params.descriptor());

    // The GKR prover does not return its boundary points; replay its verifier on a copy of the
    // transcript to obtain them. Both transcripts end in the same state.
    let mut replay = t.clone();
    let (boundary, gkr) = dsig_keccak_gkr::prove(variant, &root_bytes, inputs, t);
    debug_assert_eq!(boundary.outputs, outputs);
    let mut claims =
        boundary_claims(variant, params.instances, &root_bytes, &gkr, &mut replay).map_err(|e| WrapError::from(e).into())?;
    let (more, x) = extra(t, &stacked, &outputs)?;
    if more.iter().any(|(z, _)| z.len() != params.bit_vars) {
        return Err(WrapError::Shape.into());
    }
    claims.extend(more);

    let (batch, point) = prove_batch(&stacked, &claims, t).map_err(|e| WrapError::from(e).into())?;
    let (bridge, form) = prove_bridge(&stacked, &point, params.bridge_l1, t).map_err(|e| WrapError::from(e).into())?;
    let (value, opening) = prove_open_linear(&params.akita, &state, form.weights(), t.inner_mut());
    debug_assert_eq!(value, form.value);
    Ok((outputs, WrappedProof { root: state.root, gkr, batch, bridge, opening }, x))
}

/// Verifier of [`prove_wrapped`]: `extra(transcript)` replays the extra protocol after the GKR
/// and returns its claims on the committed table.
pub fn verify_wrapped<E: From<WrapError>>(
    params: &WrapParams,
    variant: Variant,
    proof: &WrappedProof,
    t: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript) -> Result<Vec<BinClaim>, E>,
) -> Result<(), E> {
    if variant != Variant::Keccak24 {
        return Err(WrapError::Shape.into());
    }
    let root_bytes = proof.root.to_wire_bytes();
    t.absorb(b"dsig-compress/params", &params.descriptor());
    let mut claims =
        boundary_claims(variant, params.instances, &root_bytes, &proof.gkr, t).map_err(|e| WrapError::from(e).into())?;
    let more = extra(t)?;
    if more.iter().any(|(z, _)| z.len() != params.bit_vars) {
        return Err(WrapError::Shape.into());
    }
    claims.extend(more);

    let (point, value) = verify_batch(&claims, &proof.batch, t).map_err(|e| WrapError::from(e).into())?;
    let form =
        verify_bridge(&point, value, params.bridge_l1, &proof.bridge, t).map_err(|e| WrapError::from(e).into())?;
    verify_open_linear(
        &params.akita,
        &proof.root,
        |z| form.weight_at(z),
        form.value,
        ColumnKind::Bit,
        None,
        &proof.opening,
        t.inner_mut(),
    )
    .map_err(|e| WrapError::Opening(e).into())
}
