//! Hiding `umem` memory boundary commitments (`C_mem` over `6 + log_k + 1` bit variables) for
//! zero-knowledge Twist continuation chaining (`Init_Commit -> Final_Commit` with `0` in-circuit
//! boundary hashes and `O(log K)` verifier time).
//!
//! Each memory snapshot `M : {0, 1}^{log_k} -> u64` is paired with an independent uniform
//! blinding half `B : {0, 1}^{log_k} -> u64` and packed as `[M || B]` (`2 * 2^log_k` words =
//! `6 + log_k + 1` bit variables: 6 lane bits `u`, `log_k` cell address bits `k`, 1 blinding bit `b`).
//!
//! Two hiding polylogarithmic-verifier backends are supported:
//!
//! * **Disjoint-Coset Interleaved ZK BaseFold (`commit_umem_basefold` / `open_umem_basefold` /
//!   `verify_umem_basefold`)**: works for every `log_k >= 3` (`bit_vars >= 10`), supports both
//!   `BinZkProfile::Everyday80` (32-byte root) and `BinZkProfile::Standard128` (50-byte QROM-128
//!   root), and opens multiple claims (e.g. Turn `t`'s `FinalMem` + Turn `t+1`'s `InitMem`) in ONE
//!   single zero-knowledge opening without reusing any commitment mask.
//! * **Ring-Switch `ZkBitPcs` (`commit_umem_bitpcs` / `open_umem_bitpcs` / `verify_umem_bitpcs`)**:
//!   direct `QROM-128` 50-byte `dsig_binfield::zk_bitpcs` commitment for `log_k >= 11` (`bit_vars >= 18`).

use dsig_binfield::zk_basefold::{
    ZkBaseFoldCommitment, ZkBaseFoldError, ZkBaseFoldParams, ZkBaseFoldProof, ZkBaseFoldProverState, ZkDigest,
    commit_zk_basefold, open_zk_basefold, verify_zk_basefold,
};
use dsig_binfield::zk_bitpcs::{self, ZkBitCommitment, ZkBitError, ZkBitParams, ZkBitProof, ZkBitState};
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_binfield::zk_pcs::ZkCommitment;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;

use crate::params::{BoundaryClaim, LANE_VARS, TwistError, UmemRoot};
use crate::zk::boundary_blinding_rank;

/// Total bit variables of a blinded `umem` memory snapshot (`6` lane bits + `log_k` address bits + `1` blinding bit).
#[inline]
pub const fn umem_bit_vars(log_k: usize) -> usize {
    LANE_VARS + log_k + 1
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UmemError {
    Shape,
    /// Two chained turns disagree on the shared boundary root (`turn1.final_root != turn2.init_root`),
    /// or a root does not match the verifier's security profile.
    BoundaryMismatch,
    /// The opened boundary claims do not satisfy the joint `GF(2)` blinding-span condition.
    BlindingSpan,
    Twist(TwistError),
    BaseFold(ZkBaseFoldError),
    BitPcs(ZkBitError),
}

impl From<TwistError> for UmemError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<ZkBaseFoldError> for UmemError {
    fn from(e: ZkBaseFoldError) -> Self {
        Self::BaseFold(e)
    }
}

impl From<ZkBitError> for UmemError {
    fn from(e: ZkBitError) -> Self {
        Self::BitPcs(e)
    }
}

/// Blinded `umem` memory image `(M(u, k), B(u, k))` of `2^log_k` 64-bit cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemMemory {
    pub log_k: usize,
    pub data: Vec<u64>,
    pub blind: Vec<u64>,
}

impl UmemMemory {
    /// Pair `data` (`2^log_k` words) with a fresh uniform blinding half drawn from `rng`.
    pub fn random(log_k: usize, data: Vec<u64>, rng: &mut XofRng) -> Result<Self, UmemError> {
        if !(1..=30).contains(&log_k) || data.len() != (1usize << log_k) {
            return Err(UmemError::Shape);
        }
        let blind: Vec<u64> = (0..data.len()).map(|_| rng.next_u64()).collect();
        Ok(Self { log_k, data, blind })
    }

    /// Packed `[data || blind]` word vector (`2 * 2^log_k` words = `6 + log_k + 1` bit variables).
    pub fn packed_words(&self) -> Vec<u64> {
        let mut words = Vec::with_capacity(self.data.len() + self.blind.len());
        words.extend_from_slice(&self.data);
        words.extend_from_slice(&self.blind);
        words
    }
}

fn root_from_basefold(c: &ZkBaseFoldCommitment) -> UmemRoot {
    match c.root {
        ZkDigest::D32(d) => UmemRoot::D32(d),
        ZkDigest::D50(d) => UmemRoot::D50(d),
    }
}

fn basefold_from_root(root: UmemRoot, profile: BinZkProfile) -> Result<ZkBaseFoldCommitment, UmemError> {
    match (root, profile) {
        (UmemRoot::D32(d), BinZkProfile::Everyday80) => {
            Ok(ZkBaseFoldCommitment { profile, root: ZkDigest::D32(d) })
        }
        (UmemRoot::D50(d), BinZkProfile::Standard128) => {
            Ok(ZkBaseFoldCommitment { profile, root: ZkDigest::D50(d) })
        }
        _ => Err(UmemError::BoundaryMismatch),
    }
}

fn check_boundary_claims_span(log_k: usize, claims: &[BoundaryClaim]) -> Result<(), UmemError> {
    let vars = umem_bit_vars(log_k);
    if claims.is_empty() {
        return Err(UmemError::Shape);
    }
    let mut pairs: Vec<(&[BinExt], &[BinExt])> = Vec::with_capacity(claims.len());
    for c in claims {
        if c.point.len() != vars {
            return Err(UmemError::Shape);
        }
        if c.point[vars - 1] == BinExt::ZERO {
            return Err(UmemError::BlindingSpan);
        }
        pairs.push((&c.point[..LANE_VARS], &c.point[LANE_VARS..LANE_VARS + log_k]));
    }
    if boundary_blinding_rank(&pairs) != 640 * claims.len() {
        return Err(UmemError::BlindingSpan);
    }
    Ok(())
}

/// Prover state for a hiding `ZkBaseFold` `umem` memory commitment.
///
/// Consumed on [`open_umem_basefold`] so a commitment's opening mask is never reused.
pub struct UmemBaseFoldState {
    memory: UmemMemory,
    profile: BinZkProfile,
    root: UmemRoot,
    pcs: ZkBaseFoldProverState,
}

impl UmemBaseFoldState {
    #[inline]
    pub fn root(&self) -> UmemRoot {
        self.root
    }

    #[inline]
    pub fn memory(&self) -> &UmemMemory {
        &self.memory
    }

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }
}

/// Commit a `umem` memory snapshot `data` (`2^log_k` words, `log_k >= 3`) under hiding
/// Disjoint-Coset Interleaved ZK BaseFold (`O(log K)` verifier).
pub fn commit_umem_basefold(
    log_k: usize,
    data: Vec<u64>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<(UmemRoot, UmemBaseFoldState), UmemError> {
    let memory = UmemMemory::random(log_k, data, rng)?;
    let params = ZkBaseFoldParams::new(umem_bit_vars(log_k), profile)?;
    let packed = memory.packed_words();
    let (comm, pcs) = commit_zk_basefold(&params, &packed, rng)?;
    let root = root_from_basefold(&comm);
    Ok((root, UmemBaseFoldState { memory, profile, root, pcs }))
}

/// Open one or more boundary claims on a committed `umem` memory snapshot in ONE hiding
/// `ZkBaseFold` proof (e.g. `[turn1.final_claim, turn2.init_claim]` on a shared intermediate root).
/// Consumes `state` and refuses if the joint blinding-span rank check fails.
pub fn open_umem_basefold(
    state: UmemBaseFoldState,
    claims: &[BoundaryClaim],
    t: &mut BinTranscript,
) -> Result<ZkBaseFoldProof, UmemError> {
    check_boundary_claims_span(state.memory.log_k, claims)?;
    let raw: Vec<(Vec<BinExt>, BinExt)> = claims.iter().map(|c| (c.point.clone(), c.value)).collect();
    Ok(open_zk_basefold(state.pcs, &raw, t)?)
}

/// Verify a hiding `ZkBaseFold` boundary opening in `O(log K)` time.
pub fn verify_umem_basefold(
    log_k: usize,
    root: UmemRoot,
    claims: &[BoundaryClaim],
    proof: &ZkBaseFoldProof,
    profile: BinZkProfile,
    t: &mut BinTranscript,
) -> Result<(), UmemError> {
    let vars = umem_bit_vars(log_k);
    if claims.is_empty() || claims.iter().any(|c| c.point.len() != vars || c.point[vars - 1] == BinExt::ZERO) {
        return Err(UmemError::Shape);
    }
    let commitment = basefold_from_root(root, profile)?;
    let params = ZkBaseFoldParams::new(vars, profile)?;
    let raw: Vec<(Vec<BinExt>, BinExt)> = claims.iter().map(|c| (c.point.clone(), c.value)).collect();
    Ok(verify_zk_basefold(&params, &commitment, &raw, proof, t)?)
}

/// Prover state for a hiding `ZkBitPcs` (`QROM-128`, 50-byte root) `umem` memory commitment.
///
/// Requires `6 + log_k + 1 >= 18` (`log_k >= 11`). Consumed on [`open_umem_bitpcs`].
pub struct UmemBitPcsState {
    memory: UmemMemory,
    root: UmemRoot,
    pcs: ZkBitState,
}

impl UmemBitPcsState {
    #[inline]
    pub fn root(&self) -> UmemRoot {
        self.root
    }

    #[inline]
    pub fn memory(&self) -> &UmemMemory {
        &self.memory
    }
}

/// Commit a `umem` memory snapshot `data` (`2^log_k` words, `log_k >= 11`) under `QROM-128`
/// `dsig_binfield::zk_bitpcs` (`O(log K)` verifier).
pub fn commit_umem_bitpcs(
    log_k: usize,
    data: Vec<u64>,
    rng: &mut XofRng,
) -> Result<(UmemRoot, UmemBitPcsState), UmemError> {
    let memory = UmemMemory::random(log_k, data, rng)?;
    let params = ZkBitParams::qrom_128(umem_bit_vars(log_k)).map_err(ZkBitError::Pcs)?;
    let packed = memory.packed_words();
    let pcs = zk_bitpcs::commit(&params, &packed, || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
    let root = UmemRoot::D50(pcs.commitment().0.root);
    Ok((root, UmemBitPcsState { memory, root, pcs }))
}

/// Open a single boundary claim against a `ZkBitPcs` `umem` memory commitment (enforcing
/// `zk_bitpcs::blinding_spans`). Consumes `state`.
pub fn open_umem_bitpcs(
    state: UmemBitPcsState,
    claim: &BoundaryClaim,
    t: &mut BinTranscript,
) -> Result<ZkBitProof, UmemError> {
    check_boundary_claims_span(state.memory.log_k, core::slice::from_ref(claim))?;
    Ok(zk_bitpcs::open(state.pcs, &claim.point, claim.value, t)?)
}

/// Verify a `ZkBitPcs` boundary opening in `O(log K)` time.
pub fn verify_umem_bitpcs(
    log_k: usize,
    root: UmemRoot,
    claim: &BoundaryClaim,
    proof: &ZkBitProof,
    t: &mut BinTranscript,
) -> Result<(), UmemError> {
    let UmemRoot::D50(digest) = root else {
        return Err(UmemError::BoundaryMismatch);
    };
    let params = ZkBitParams::qrom_128(umem_bit_vars(log_k)).map_err(ZkBitError::Pcs)?;
    let commitment = ZkBitCommitment(ZkCommitment { root: digest });
    Ok(zk_bitpcs::verify(&params, &commitment, &claim.point, claim.value, proof, t)?)
}
