//! Constant-Norm Transparent Updatable Lattice Vector Commitment (`AjtaiVerkle71`) over
//! `Ring71 = Z_{p61}[X] / Phi_71(X) = GF(p61^70)`.
//!
//! # Architecture & Cryptographic Properties
//!
//! 1. **Transparent `32 B` Seed-Only Setup (Zero Trusted Setup / Zero Trapdoors):**
//!    Unlike flat trapdoor / BASIS lattice vector commitments (which require trusted setup of
//!    `O(b^2)` short preimage matrices and suffer `O(U)` witness-norm blowup across `U` updates),
//!    `AjtaiVerkle71` expands every level/slot Module-SIS matrix block `A_{lvl, slot}`
//!    deterministically from a single 32-byte `TurboSHAKE256` CRS seed.
//! 2. **Exact `O(1)` Additive `Ring71` Delta Updates With Strictly Constant Witness Norm:**
//!    Each internal node commits `arity` children (default `256`; depth `3` gives `256^3 = 2^24`
//!    leaves) by canonically decomposing every child into balanced base-`2^b` digits
//!    `G^{-1}(v) in (-2^{b-1}, 2^{b-1}]^d` (`b = 11`, `d = 6`, `B_gadget = 1024`) and computing
//!    `C = sum_{j < arity} A_{lvl, j} * G^{-1}(child_j) (mod p61)`.
//!    When leaf `idx` updates `v_old -> v_new`, each ancestor on the root path updates in `O(1)`
//!    ring operations (independent of `arity = 256`!) via
//!    `C' = C + A_{lvl, slot} * (G^{-1}(v_new) - G^{-1}(v_old)) (mod p61)`,
//!    while storing fresh canonical gadget decompositions `G^{-1}(child_cur)` at every level so
//!    the witness digit norm stays **strictly `<= B_gadget` (`1024`) across `10^12+` updates**.
//! 3. **Homomorphic Batch Folding (`RLC` + Succinct `OuterLab`):**
//!    - [`AjtaiVerkleTree::prove_batch_rlc`] / [`verify_batch_rlc`] fold multiple openings across
//!      slots or epochs with short Fiat–Shamir challenges `gamma_t in C_{t1, t2}` (`C_{28, 9}` for
//!      `Everyday80`, `C_{30, 11}` for `Standard128`), isolating the union of queried slots `U`
//!      before drawing `gamma_t` so cross-slot witness absorption is impossible, and checking the
//!      proven `Phi_71` operator-norm bound (`CHAL71_OP2_CEIL` / `CHAL71_STD128_OP2_CEIL`).
//!    - [`AjtaiVerkleTree::prove_batch_outer_lab`] / [`verify_batch_outer_lab`] fold all touched
//!      nodes across all levels into a single succinct [`OuterLabProof`] over `GF(p61^70)`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};

use crate::jl::{ProveError, TailError, ceil_sqrt};
use crate::outer_lab::{
    OuterLabCrs, OuterLabPlan, OuterLabProof, prove_outer_lab, verify_outer_lab,
};
use crate::params::DECOMP_BITS;
use crate::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier,
    decompose_balanced71, dot71_acc, exact_decomp_params, sample_chal71_for_tier,
    sample_uniform71, sis_rank_ring71_for_tier,
};

/// Default branching factor of `AjtaiVerkle71` (`256^3 = 2^24` leaves at depth 3).
pub const DEFAULT_ARITY: usize = 256;
/// Default tree depth (`256^3 = 16,777,216` leaves).
pub const DEFAULT_DEPTH: usize = 3;
/// Default balanced digit bit-width (`[-1023, 1024]`, `6` digits per `Fp61` coefficient).
pub const DEFAULT_DIGIT_BITS: u32 = DECOMP_BITS;
/// Default maximum batch folding count sized into the Module-SIS rank `kappa`.
pub const DEFAULT_MAX_BATCH_FOLD: usize = 64;

const DOMAIN_SLOT_SEED: u8 = 0x1F;
const DOMAIN_ROOT_HASH: u8 = 0x1E;
const DOMAIN_OUTER_LAB_CRS: u8 = 0x1D;
const MAX_SIS_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);

/// Error conditions returned by `AjtaiVerkle71` setup, updates, proving, and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AjtaiVerkleError {
    InvalidConfig,
    IndexOutOfRange,
    EmptyBatch,
    BatchTooLarge,
    MalformedCommitment,
    MalformedProof,
    NormBoundExceeded,
    CommitmentMismatch,
    OuterLabPlanUnavailable,
    OuterLabProve(ProveError),
    OuterLabVerify(TailError),
}

/// Configuration of an `AjtaiVerkle71` transparent lattice vector commitment tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleConfig {
    /// Branching factor `b >= 2` (e.g., `256`).
    pub arity: usize,
    /// Number of levels `d >= 1` (`capacity = arity^depth`).
    pub depth: usize,
    /// Balanced base-`2^digit_bits` gadget width (`6..=16`, default `11` -> `B_gadget = 1024`).
    pub digit_bits: u32,
    /// Core-SVP Module-SIS security tier (`Everyday80` or `Standard128`).
    pub tier: SecurityTier,
    /// Maximum number of openings folded in one homomorphic RLC batch proof (`>= 1`).
    pub max_batch_fold: usize,
}

impl AjtaiVerkleConfig {
    /// Standard branching-256, depth-3 (`2^24` leaves) configuration at the given [`SecurityTier`].
    pub const fn branching_256(depth: usize, tier: SecurityTier) -> Self {
        Self {
            arity: DEFAULT_ARITY,
            depth,
            digit_bits: DEFAULT_DIGIT_BITS,
            tier,
            max_batch_fold: DEFAULT_MAX_BATCH_FOLD,
        }
    }

    /// Total number of addressable leaves `arity^depth` (if representable in `u64`).
    pub fn capacity(&self) -> Option<u64> {
        (self.arity as u64).checked_pow(self.depth as u32)
    }
}

impl Default for AjtaiVerkleConfig {
    fn default() -> Self {
        Self::branching_256(DEFAULT_DEPTH, SecurityTier::Standard128)
    }
}

/// Transparent public parameters of `AjtaiVerkle71` derived solely from a 32-byte seed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleParams {
    pub config: AjtaiVerkleConfig,
    /// 32-byte transparent `TurboSHAKE256` CRS seed (zero trusted setup).
    pub crs_seed: [u8; 32],
    /// Module-SIS rank `kappa` sized via [`sis_rank_ring71_for_tier`] for both direct node
    /// openings and `max_batch_fold`-way homomorphic RLC extractions.
    pub kappa: usize,
    /// Balanced base-`2^digit_bits` digit count per `Ring71` element (`6` for `digit_bits = 11`).
    pub d_digits: usize,
    /// Worst-case per-coefficient squared digit sum (`exact_decomp_params(digit_bits).1`).
    pub sq_1: u128,
    /// Strict per-digit infinity norm ceiling `B_gadget = 2^(digit_bits - 1)` (`1024` for `b = 11`).
    pub gadget_inf_bound: u64,
    /// Worst-case squared `l_2` norm of a single leaf-level node witness.
    pub leaf_node_l2_sq: u128,
    /// Worst-case squared `l_2` norm of a single internal-level node witness.
    pub internal_node_l2_sq: u128,
    /// Extracted Module-SIS squared lift norm bound certified by `kappa`.
    pub beta_sis_sq: u128,
}

impl AjtaiVerkleParams {
    /// Derive transparent `AjtaiVerkle71` parameters deterministically from `crs_seed`.
    pub fn setup(config: AjtaiVerkleConfig, crs_seed: [u8; 32]) -> Result<Self, AjtaiVerkleError> {
        if config.arity < 2
            || config.depth == 0
            || !(6..=16).contains(&config.digit_bits)
            || config.max_batch_fold == 0
            || config.capacity().is_none()
        {
            return Err(AjtaiVerkleError::InvalidConfig);
        }

        let (d_digits, sq_1) = exact_decomp_params(config.digit_bits);
        let gadget_inf_bound = 1u64 << (config.digit_bits - 1);
        let op2_ceil = config.tier.chal71_op2_ceil() as u128;
        let fold_factor = 1u128
            .checked_add(((config.max_batch_fold - 1) as u128).checked_mul(op2_ceil).ok_or(AjtaiVerkleError::InvalidConfig)?)
            .ok_or(AjtaiVerkleError::InvalidConfig)?;

        let leaf_node_l2_sq = (config.arity as u128)
            .checked_mul(DEG71 as u128)
            .and_then(|v| v.checked_mul(sq_1))
            .ok_or(AjtaiVerkleError::InvalidConfig)?;

        let mut kappa = 4usize;
        let mut converged = false;
        let mut internal_node_l2_sq = leaf_node_l2_sq;
        let mut beta_sis_sq = 0u128;

        for _ in 0..12 {
            internal_node_l2_sq = if config.depth == 1 {
                leaf_node_l2_sq
            } else {
                leaf_node_l2_sq
                    .checked_mul(kappa as u128)
                    .ok_or(AjtaiVerkleError::InvalidConfig)?
            };
            let max_node_sq = leaf_node_l2_sq.max(internal_node_l2_sq);
            let max_node_l2 = ceil_sqrt(max_node_sq);
            // Two-transcript extraction collision norm for a `max_batch_fold`-way RLC fold:
            // `||w_fold - w'_fold||_2 <= 2 * (1 + (K - 1) * L) * B_node`.
            let beta_sis = max_node_l2
                .checked_mul(fold_factor)
                .and_then(|v| v.checked_mul(2))
                .ok_or(AjtaiVerkleError::InvalidConfig)?;
            beta_sis_sq = beta_sis.checked_mul(beta_sis).ok_or(AjtaiVerkleError::InvalidConfig)?;
            if beta_sis_sq >= MAX_SIS_BETA_SQ {
                return Err(AjtaiVerkleError::InvalidConfig);
            }
            let new_kappa = sis_rank_ring71_for_tier(beta_sis_sq, 1, config.tier);
            if new_kappa == kappa {
                converged = true;
                break;
            }
            kappa = new_kappa;
        }

        if !converged {
            return Err(AjtaiVerkleError::InvalidConfig);
        }

        Ok(Self {
            config,
            crs_seed,
            kappa,
            d_digits,
            sq_1,
            gadget_inf_bound,
            leaf_node_l2_sq,
            internal_node_l2_sq,
            beta_sis_sq,
        })
    }

    /// Derive transparent `AjtaiVerkle71` parameters with fresh OS CSPRNG (`/dev/urandom`) seed.
    #[cfg(feature = "std")]
    pub fn setup_os(config: AjtaiVerkleConfig) -> Result<Self, AjtaiVerkleError> {
        let mut rng = XofRng::from_os().map_err(|_| AjtaiVerkleError::InvalidConfig)?;
        let mut seed = [0u8; 32];
        rng.fill(&mut seed);
        Self::setup(config, seed)
    }

    /// Number of raw `Ring71` elements represented by one child slot at `level`
    /// (`1` at leaf level `0`, `kappa` at internal levels `>= 1`).
    #[inline]
    pub const fn raw_rings_per_slot(&self, level: usize) -> usize {
        if level == 0 { 1 } else { self.kappa }
    }

    /// Number of balanced-digit `Ring71` columns for one child slot at `level`.
    #[inline]
    pub const fn cols_per_slot(&self, level: usize) -> usize {
        self.raw_rings_per_slot(level) * self.d_digits
    }

    /// Worst-case squared `l_2` norm of a canonical node witness at `level`.
    #[inline]
    pub const fn node_l2_sq(&self, level: usize) -> u128 {
        if level == 0 { self.leaf_node_l2_sq } else { self.internal_node_l2_sq }
    }

    /// Deterministic `TurboSHAKE256`-expanded `Ring71Ntt` matrix block `A_{level, slot}` of shape
    /// `kappa x cols_per_slot(level)`.
    pub fn slot_matrix_ntt(&self, level: usize, slot: usize) -> Vec<Vec<Ring71Ntt>> {
        debug_assert!(level < self.config.depth && slot < self.config.arity);
        let cols = self.cols_per_slot(level);
        let mut msg = Vec::with_capacity(28 + 32 + 16);
        msg.extend_from_slice(b"dsig/ajtai-verkle71/slot/v1");
        msg.extend_from_slice(&self.crs_seed);
        msg.extend_from_slice(&(level as u64).to_le_bytes());
        msg.extend_from_slice(&(slot as u64).to_le_bytes());
        let mut slot_seed = [0u8; 32];
        turboshake256(&msg, DOMAIN_SLOT_SEED, &mut slot_seed);
        let mut rng = XofRng::from_seed(slot_seed);
        let mut mat = Vec::with_capacity(self.kappa);
        for _ in 0..self.kappa {
            let mut row = Vec::with_capacity(cols);
            for _ in 0..cols {
                let elem = Ring71Coeff(core::array::from_fn(|_| rng.fp()));
                row.push(elem.to_ntt());
            }
            mat.push(row);
        }
        mat
    }

    /// Canonical transcript binding of all public parameters and the 32-byte transparent seed.
    pub fn absorb_into<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_bytes(b"ajtai-verkle71/seed", &self.crs_seed);
        tr.absorb_words(
            b"ajtai-verkle71/params",
            &[
                self.config.arity as u64,
                self.config.depth as u64,
                self.config.digit_bits as u64,
                self.config.tier as u64,
                self.config.max_batch_fold as u64,
                self.kappa as u64,
                self.d_digits as u64,
            ],
        );
    }

    /// Multiply `A_{level, slot}` by a slice of `cols_per_slot(level)` digit rings.
    pub fn mul_slot(&self, mat: &[Vec<Ring71Ntt>], digits: &[Ring71Coeff]) -> AjtaiVerkleCommit {
        debug_assert_eq!(mat.len(), self.kappa);
        let cols = self.cols_per_slot(0).max(digits.len());
        let _ = cols;
        if digits.iter().all(Ring71Coeff::is_zero) {
            return AjtaiVerkleCommit::zero(self.kappa);
        }
        let ntt_vec: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
        let rings = mat
            .iter()
            .map(|row| dot71_acc(&row[..ntt_vec.len()], &ntt_vec).reduce())
            .collect();
        AjtaiVerkleCommit(rings)
    }

    /// Canonical gadget decomposition `G^{-1}(val)` of a leaf `Ring71Coeff` (`d_digits` rings).
    pub fn decompose_leaf(&self, val: &Ring71Coeff) -> Vec<Ring71Coeff> {
        decompose_balanced71(val, self.config.digit_bits, self.d_digits)
    }

    /// Canonical gadget decomposition `G^{-1}(commit)` of a child commitment (`kappa * d_digits` rings).
    pub fn decompose_commit(&self, commit: &AjtaiVerkleCommit) -> Vec<Ring71Coeff> {
        debug_assert_eq!(commit.0.len(), self.kappa);
        let mut out = Vec::with_capacity(self.kappa * self.d_digits);
        for ring in &commit.0 {
            out.extend(decompose_balanced71(ring, self.config.digit_bits, self.d_digits));
        }
        out
    }

    /// Recompose `d_digits` balanced digits back into a `Ring71Coeff`.
    pub fn recompose_ring(&self, digits: &[Ring71Coeff]) -> Result<Ring71Coeff, AjtaiVerkleError> {
        if digits.len() != self.d_digits {
            return Err(AjtaiVerkleError::MalformedProof);
        }
        let mut acc = [Fp::ZERO; DEG71];
        for (l, limb) in digits.iter().enumerate() {
            let scale = Fp::new(1u64 << (self.config.digit_bits * l as u32));
            for i in 0..DEG71 {
                acc[i] += limb.0[i] * scale;
            }
        }
        Ok(Ring71Coeff(acc))
    }

    /// Folded `l_infinity` norm bound for `num_nodes` canonical nodes folded with short challenges.
    pub const fn folded_inf_bound(&self, num_nodes: usize) -> u64 {
        if num_nodes <= 1 {
            return self.gadget_inf_bound;
        }
        // `||c * u||_inf <= 2 * ||c||_1 * ||u||_inf` in `Z[X] / Phi_71(X)`.
        let factor = 1 + 2 * ((num_nodes - 1) as u64) * self.config.tier.chal71_l1();
        factor.saturating_mul(self.gadget_inf_bound)
    }

    /// Folded squared `l_2` norm bound for `num_nodes` canonical nodes at `level`.
    pub fn folded_l2_bound_sq(&self, level: usize, num_nodes: usize) -> Result<u128, AjtaiVerkleError> {
        let base_l2 = ceil_sqrt(self.node_l2_sq(level));
        let op2 = self.config.tier.chal71_op2_ceil() as u128;
        let factor = 1u128 + ((num_nodes.saturating_sub(1)) as u128) * op2;
        let bound = base_l2.checked_mul(factor).ok_or(AjtaiVerkleError::NormBoundExceeded)?;
        bound.checked_mul(bound).ok_or(AjtaiVerkleError::NormBoundExceeded)
    }
}

/// An `AjtaiVerkle71` node or root commitment (`kappa` `Ring71` elements).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleCommit(pub Vec<Ring71Coeff>);

impl AjtaiVerkleCommit {
    pub fn zero(kappa: usize) -> Self {
        Self(vec![Ring71Coeff::ZERO; kappa])
    }

    pub fn is_zero(&self) -> bool {
        self.0.iter().all(Ring71Coeff::is_zero)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.0.len(), rhs.0.len());
        Self(self.0.iter().zip(&rhs.0).map(|(a, b)| a.add(b)).collect())
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.0.len(), rhs.0.len());
        Self(self.0.iter().zip(&rhs.0).map(|(a, b)| a.sub(b)).collect())
    }

    pub fn mul_scalar_ring(&self, s: &Ring71Coeff) -> Self {
        let s_ntt = s.to_ntt();
        Self(self.0.iter().map(|r| r.to_ntt().mul(&s_ntt).reduce()).collect())
    }

    pub fn wire_bytes(&self) -> usize {
        self.0.len() * RING71_WIRE_BYTES
    }

    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        for ring in &self.0 {
            out.extend_from_slice(&ring.to_wire_bytes());
        }
        out
    }

    pub fn from_wire_bytes(kappa: usize, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != kappa * RING71_WIRE_BYTES {
            return None;
        }
        let mut rings = Vec::with_capacity(kappa);
        for chunk in bytes.chunks_exact(RING71_WIRE_BYTES) {
            rings.push(Ring71Coeff::from_wire_bytes(chunk.try_into().ok()?)?);
        }
        Some(Self(rings))
    }

    /// Compact 32-byte `TurboSHAKE256` digest of the root commitment (for compact anchors).
    pub fn digest32(&self) -> [u8; 32] {
        let wire = self.to_wire_bytes();
        let mut out = [0u8; 32];
        turboshake256(&wire, DOMAIN_ROOT_HASH, &mut out);
        out
    }

    pub fn absorb_into<T: WordChannel>(&self, tr: &mut T, domain: &[u8]) {
        for ring in &self.0 {
            tr.absorb_bytes(domain, &ring.to_wire_bytes());
        }
    }
}

/// Receipt emitted by [`AjtaiVerkleTree::update_leaf`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaUpdateReceipt {
    pub index: u64,
    pub old_root: AjtaiVerkleCommit,
    pub new_root: AjtaiVerkleCommit,
    /// Maximum witness digit infinity norm observed on the updated path (`<= B_gadget`).
    pub max_path_digit_inf: u64,
    pub levels_updated: usize,
}

/// Convert a 32-byte value cleanly into a `Ring71Coeff` leaf (4 little-endian `u64` words split
/// into 8 `u32` `Fp61` coefficients in slots `0..8`).
pub fn leaf_from_bytes32(bytes: &[u8; 32]) -> Ring71Coeff {
    let mut c = [Fp::ZERO; DEG71];
    for i in 0..8 {
        let w = u32::from_le_bytes(bytes[4 * i..4 * (i + 1)].try_into().expect("4 bytes"));
        c[i] = Fp::new(u64::from(w));
    }
    Ring71Coeff(c)
}

/// Convert a single `u64` into a `Ring71Coeff` leaf (split into two 32-bit `Fp61` limbs).
pub fn leaf_from_u64(v: u64) -> Ring71Coeff {
    let mut c = [Fp::ZERO; DEG71];
    c[0] = Fp::new(v & 0xFFFF_FFFF);
    c[1] = Fp::new(v >> 32);
    Ring71Coeff(c)
}

fn ring_l2_sq(r: &Ring71Coeff) -> u128 {
    r.centered()
        .iter()
        .map(|&v| {
            let a = v.unsigned_abs() as u128;
            a * a
        })
        .sum()
}

fn vec_norm_inf(vs: &[Ring71Coeff]) -> u64 {
    vs.iter().map(Ring71Coeff::norm_inf).max().unwrap_or(0)
}

fn vec_l2_sq(vs: &[Ring71Coeff]) -> u128 {
    vs.iter().map(ring_l2_sq).sum()
}

fn sub_digit_vecs(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    debug_assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| x.sub(y)).collect()
}

/// Sparse transparent `AjtaiVerkle71` tree maintaining exact commitments under `O(1)` additive
/// `Ring71` delta updates with strictly constant canonical gadget-digit norm.
pub struct AjtaiVerkleTree {
    params: AjtaiVerkleParams,
    leaves: BTreeMap<u64, Ring71Coeff>,
    /// `nodes[level]` maps `node_id` to its non-zero commitment (`level = depth - 1, id = 0` is root).
    nodes: Vec<BTreeMap<u64, AjtaiVerkleCommit>>,
    /// Lazy cache of expanded slot matrices `A_{level, slot}`.
    slot_cache: BTreeMap<(usize, usize), Vec<Vec<Ring71Ntt>>>,
    update_count: u64,
}

impl AjtaiVerkleTree {
    /// Construct an empty sparse `AjtaiVerkle71` tree (all leaves initialized to zero; root = 0).
    pub fn new(params: AjtaiVerkleParams) -> Self {
        let depth = params.config.depth;
        Self {
            params,
            leaves: BTreeMap::new(),
            nodes: vec![BTreeMap::new(); depth],
            slot_cache: BTreeMap::new(),
            update_count: 0,
        }
    }

    pub fn params(&self) -> &AjtaiVerkleParams {
        &self.params
    }

    pub fn update_count(&self) -> u64 {
        self.update_count
    }

    pub fn root(&self) -> AjtaiVerkleCommit {
        let top = self.params.config.depth - 1;
        self.nodes[top]
            .get(&0)
            .cloned()
            .unwrap_or_else(|| AjtaiVerkleCommit::zero(self.params.kappa))
    }

    pub fn get_leaf(&self, index: u64) -> Ring71Coeff {
        self.leaves.get(&index).copied().unwrap_or(Ring71Coeff::ZERO)
    }

    pub fn get_node(&self, level: usize, node_id: u64) -> AjtaiVerkleCommit {
        self.nodes[level]
            .get(&node_id)
            .cloned()
            .unwrap_or_else(|| AjtaiVerkleCommit::zero(self.params.kappa))
    }

    fn cached_slot_matrix<'a>(
        params: &AjtaiVerkleParams,
        cache: &'a mut BTreeMap<(usize, usize), Vec<Vec<Ring71Ntt>>>,
        level: usize,
        slot: usize,
    ) -> &'a [Vec<Ring71Ntt>] {
        cache
            .entry((level, slot))
            .or_insert_with(|| params.slot_matrix_ntt(level, slot))
    }

    fn path_coords(&self, index: u64) -> Result<Vec<(u64, usize)>, AjtaiVerkleError> {
        let cap = self.params.config.capacity().ok_or(AjtaiVerkleError::InvalidConfig)?;
        if index >= cap {
            return Err(AjtaiVerkleError::IndexOutOfRange);
        }
        let arity = self.params.config.arity as u64;
        let mut cur = index;
        let mut coords = Vec::with_capacity(self.params.config.depth);
        for _ in 0..self.params.config.depth {
            let slot = (cur % arity) as usize;
            let parent_id = cur / arity;
            coords.push((parent_id, slot));
            cur = parent_id;
        }
        Ok(coords)
    }

    /// Update leaf `index` to `new_val` using exact `O(1)` additive `Ring71` delta updates up the
    /// path (`C' = C + A_{lvl, slot} * (G^{-1}(v_new) - G^{-1}(v_old))`).
    ///
    /// Canonical gadget re-decomposition at every level guarantees that every node witness digit
    /// norm stays strictly `<= B_gadget` regardless of how many updates have been applied.
    pub fn update_leaf(
        &mut self,
        index: u64,
        new_val: Ring71Coeff,
    ) -> Result<DeltaUpdateReceipt, AjtaiVerkleError> {
        let coords = self.path_coords(index)?;
        let old_root = self.root();
        let old_val = self.get_leaf(index);

        if old_val == new_val {
            return Ok(DeltaUpdateReceipt {
                index,
                old_root: old_root.clone(),
                new_root: old_root,
                max_path_digit_inf: vec_norm_inf(&self.params.decompose_leaf(&new_val)),
                levels_updated: 0,
            });
        }

        if new_val.is_zero() {
            self.leaves.remove(&index);
        } else {
            self.leaves.insert(index, new_val);
        }

        let d_old_leaf = self.params.decompose_leaf(&old_val);
        let d_new_leaf = self.params.decompose_leaf(&new_val);
        let mut max_path_digit_inf = vec_norm_inf(&d_new_leaf);
        let mut cur_delta_digits = sub_digit_vecs(&d_new_leaf, &d_old_leaf);

        for (level, &(node_id, slot)) in coords.iter().enumerate() {
            let old_commit = self.get_node(level, node_id);
            let mat = Self::cached_slot_matrix(&self.params, &mut self.slot_cache, level, slot);
            let delta_commit = self.params.mul_slot(mat, &cur_delta_digits);
            let new_commit = old_commit.add(&delta_commit);

            if new_commit.is_zero() {
                self.nodes[level].remove(&node_id);
            } else {
                self.nodes[level].insert(node_id, new_commit.clone());
            }

            if level + 1 < self.params.config.depth {
                // Canonical gadget re-decomposition keeps witness norm strictly <= B_gadget
                // across unbounded update sequences.
                let next_d_old = self.params.decompose_commit(&old_commit);
                let next_d_new = self.params.decompose_commit(&new_commit);
                max_path_digit_inf = max_path_digit_inf.max(vec_norm_inf(&next_d_new));
                cur_delta_digits = sub_digit_vecs(&next_d_new, &next_d_old);
            }
        }

        self.update_count += 1;
        Ok(DeltaUpdateReceipt {
            index,
            old_root,
            new_root: self.root(),
            max_path_digit_inf,
            levels_updated: self.params.config.depth,
        })
    }

    /// Reference full recomputation of node `(level, node_id)` directly from its current children.
    pub fn full_recommit_node(&mut self, level: usize, node_id: u64) -> AjtaiVerkleCommit {
        let arity = self.params.config.arity as u64;
        let base = node_id * arity;
        let mut acc = vec![Ring71Acc::ZERO; self.params.kappa];
        if level == 0 {
            let active: Vec<(usize, Ring71Coeff)> = self
                .leaves
                .range(base..base + arity)
                .map(|(&idx, &v)| ((idx - base) as usize, v))
                .collect();
            for (slot, val) in active {
                let digits = self.params.decompose_leaf(&val);
                let ntt_vec: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
                let mat = Self::cached_slot_matrix(&self.params, &mut self.slot_cache, 0, slot);
                for r in 0..self.params.kappa {
                    acc[r].add_assign(&dot71_acc(&mat[r][..ntt_vec.len()], &ntt_vec));
                }
            }
        } else {
            let active: Vec<(usize, AjtaiVerkleCommit)> = self.nodes[level - 1]
                .range(base..base + arity)
                .map(|(&cid, c)| ((cid - base) as usize, c.clone()))
                .collect();
            for (slot, child_c) in active {
                let digits = self.params.decompose_commit(&child_c);
                let ntt_vec: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
                let mat = Self::cached_slot_matrix(&self.params, &mut self.slot_cache, level, slot);
                for r in 0..self.params.kappa {
                    acc[r].add_assign(&dot71_acc(&mat[r][..ntt_vec.len()], &ntt_vec));
                }
            }
        }
        AjtaiVerkleCommit(acc.iter().map(Ring71Acc::reduce).collect())
    }

    /// Reference full bottom-up recomputation of the entire tree root from all populated leaves.
    pub fn full_recommit_root(&mut self) -> AjtaiVerkleCommit {
        let arity = self.params.config.arity as u64;
        let mut level_commits: BTreeMap<u64, AjtaiVerkleCommit> = BTreeMap::new();
        // Group populated leaves by parent id.
        let mut touched_parents: BTreeSet<u64> = self.leaves.keys().map(|&idx| idx / arity).collect();
        for &pid in &touched_parents {
            let c = self.full_recommit_node(0, pid);
            if !c.is_zero() {
                level_commits.insert(pid, c);
            }
        }
        for level in 1..self.params.config.depth {
            let next_parents: BTreeSet<u64> = level_commits.keys().map(|&cid| cid / arity).collect();
            let mut next_commits = BTreeMap::new();
            for &pid in &next_parents {
                let base = pid * arity;
                let mut acc = vec![Ring71Acc::ZERO; self.params.kappa];
                for (&cid, child_c) in level_commits.range(base..base + arity) {
                    let slot = (cid - base) as usize;
                    let digits = self.params.decompose_commit(child_c);
                    let ntt_vec: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
                    let mat = Self::cached_slot_matrix(&self.params, &mut self.slot_cache, level, slot);
                    for r in 0..self.params.kappa {
                        acc[r].add_assign(&dot71_acc(&mat[r][..ntt_vec.len()], &ntt_vec));
                    }
                }
                let c = AjtaiVerkleCommit(acc.iter().map(Ring71Acc::reduce).collect());
                if !c.is_zero() {
                    next_commits.insert(pid, c);
                }
            }
            level_commits = next_commits;
            touched_parents = next_parents;
        }
        let _ = touched_parents;
        level_commits
            .remove(&0)
            .unwrap_or_else(|| AjtaiVerkleCommit::zero(self.params.kappa))
    }

    /// Maximum infinity norm across all canonical witness digits currently stored in the tree.
    pub fn max_witness_inf_norm(&self) -> u64 {
        let mut m = 0u64;
        for v in self.leaves.values() {
            m = m.max(vec_norm_inf(&self.params.decompose_leaf(v)));
        }
        for level in 0..self.params.config.depth.saturating_sub(1) {
            for c in self.nodes[level].values() {
                m = m.max(vec_norm_inf(&self.params.decompose_commit(c)));
            }
        }
        m
    }

    /// Extract the canonical non-zero child digit blocks of node `(level, node_id)`.
    fn node_child_digits(&self, level: usize, node_id: u64) -> BTreeMap<usize, Vec<Ring71Coeff>> {
        let arity = self.params.config.arity as u64;
        let base = node_id * arity;
        let mut out = BTreeMap::new();
        if level == 0 {
            for (&idx, &v) in self.leaves.range(base..base + arity) {
                out.insert((idx - base) as usize, self.params.decompose_leaf(&v));
            }
        } else {
            for (&cid, c) in self.nodes[level - 1].range(base..base + arity) {
                out.insert((cid - base) as usize, self.params.decompose_commit(c));
            }
        }
        out
    }

    /// Produce a single-path opening for leaf `index`.
    pub fn open_single(&mut self, index: u64) -> Result<AjtaiVerkleOpening, AjtaiVerkleError> {
        let coords = self.path_coords(index)?;
        let value = self.get_leaf(index);
        let mut levels = Vec::with_capacity(self.params.config.depth);
        for (level, &(node_id, slot)) in coords.iter().enumerate() {
            let commit = self.get_node(level, node_id);
            let mut siblings = self.node_child_digits(level, node_id);
            siblings.remove(&slot);
            levels.push(AjtaiVerkleLevelOpening {
                slot,
                node_commit: commit,
                sibling_digits: siblings.into_iter().collect(),
            });
        }
        Ok(AjtaiVerkleOpening { index, value, levels })
    }

    /// Fold `K` point openings into a single homomorphic RLC batch proof across all levels.
    ///
    /// At each level `l`, all touched nodes are deduplicated, the union of queried slots `U_l` is
    /// isolated (committing any cross-slot digits `w_t[s]` for `s in U_l \ S_t` *before* squeezing
    /// short challenges `gamma_t in C_{t1, t2}`), and all unqueried sibling columns `[0..arity) \ U_l`
    /// fold into one compact ring vector verified against the proven `Phi_71` operator-norm bound.
    pub fn prove_batch_rlc(
        &mut self,
        indices: &[u64],
    ) -> Result<AjtaiVerkleBatchRlcProof, AjtaiVerkleError> {
        if indices.is_empty() {
            return Err(AjtaiVerkleError::EmptyBatch);
        }
        if indices.len() > self.params.config.max_batch_fold {
            return Err(AjtaiVerkleError::BatchTooLarge);
        }
        let mut unique_indices: Vec<u64> = indices.to_vec();
        unique_indices.sort_unstable();
        unique_indices.dedup();

        let mut items = Vec::with_capacity(unique_indices.len());
        let mut paths = Vec::with_capacity(unique_indices.len());
        for &idx in &unique_indices {
            paths.push(self.path_coords(idx)?);
            items.push((idx, self.get_leaf(idx)));
        }

        let root = self.root();
        let depth = self.params.config.depth;
        let mut tr = Transcript::new(b"dsig/ajtai-verkle71/batch-rlc/v1");
        self.params.absorb_into(&mut tr);
        root.absorb_into(&mut tr, b"av71/root");
        tr.absorb(b"av71/count", &(items.len() as u64).to_le_bytes());
        for &(idx, ref val) in &items {
            tr.absorb(b"av71/idx", &idx.to_le_bytes());
            tr.absorb(b"av71/val", &val.to_wire_bytes());
        }

        let mut level_proofs = Vec::with_capacity(depth);
        for level in 0..depth {
            // Map each touched `node_id` at `level` to the set of queried slots `S_t`.
            let mut node_slots: BTreeMap<u64, BTreeSet<usize>> = BTreeMap::new();
            for path in &paths {
                let (node_id, slot) = path[level];
                node_slots.entry(node_id).or_default().insert(slot);
            }
            let union_slots: BTreeSet<usize> =
                node_slots.values().flat_map(|s| s.iter().copied()).collect();
            let cols = self.params.cols_per_slot(level);

            let mut node_records = Vec::with_capacity(node_slots.len());
            let mut all_node_digits: Vec<BTreeMap<usize, Vec<Ring71Coeff>>> =
                Vec::with_capacity(node_slots.len());

            for (&node_id, queried_s) in &node_slots {
                let commit = self.get_node(level, node_id);
                let digits_map = self.node_child_digits(level, node_id);
                let mut cross_slot_digits = Vec::new();
                for &s in &union_slots {
                    if !queried_s.contains(&s) {
                        if let Some(d) = digits_map.get(&s) {
                            cross_slot_digits.push((s, d.clone()));
                        }
                    }
                }
                node_records.push(BatchRlcNodeRecord {
                    node_id,
                    commit,
                    cross_slot_digits,
                });
                all_node_digits.push(digits_map);
            }

            // Absorb all node commitments and cross-slot digits BEFORE drawing challenges `gamma_t`.
            tr.absorb(b"av71/level", &(level as u64).to_le_bytes());
            for rec in &node_records {
                tr.absorb(b"av71/nid", &rec.node_id.to_le_bytes());
                rec.commit.absorb_into(&mut tr, b"av71/nc");
                tr.absorb(b"av71/ncross", &(rec.cross_slot_digits.len() as u64).to_le_bytes());
                for (s, ds) in &rec.cross_slot_digits {
                    tr.absorb(b"av71/cs", &(*s as u64).to_le_bytes());
                    for r in ds {
                        tr.absorb(b"av71/cd", &r.to_wire_bytes());
                    }
                }
            }

            let num_nodes = node_records.len();
            let mut gammas = Vec::with_capacity(num_nodes);
            for t in 0..num_nodes {
                let g = if t == 0 {
                    Ring71Coeff::one()
                } else {
                    sample_chal71_for_tier(
                        &mut tr,
                        b"av71/gamma",
                        &[level as u8, (t & 0xFF) as u8, ((t >> 8) & 0xFF) as u8],
                        self.params.config.tier,
                    )
                };
                gammas.push(g);
            }
            let gammas_ntt: Vec<Ring71Ntt> = gammas.iter().map(Ring71Coeff::to_ntt).collect();

            // Fold all unqueried sibling columns `j not in union_slots` across the `num_nodes` nodes.
            let mut folded_map: BTreeMap<usize, Vec<Ring71Acc>> = BTreeMap::new();
            for (t, dmap) in all_node_digits.iter().enumerate() {
                for (&slot, digits) in dmap {
                    if union_slots.contains(&slot) {
                        continue;
                    }
                    let entry = folded_map
                        .entry(slot)
                        .or_insert_with(|| vec![Ring71Acc::ZERO; cols]);
                    for (k, d) in digits.iter().enumerate() {
                        entry[k].add_assign(&gammas_ntt[t].mul(&d.to_ntt()));
                    }
                }
            }

            let folded_siblings: Vec<(usize, Vec<Ring71Coeff>)> = folded_map
                .into_iter()
                .filter_map(|(slot, accs)| {
                    let rings: Vec<Ring71Coeff> = accs.iter().map(Ring71Acc::reduce).collect();
                    (!rings.iter().all(Ring71Coeff::is_zero)).then_some((slot, rings))
                })
                .collect();

            level_proofs.push(BatchRlcLevelProof {
                nodes: node_records,
                folded_siblings,
            });
        }

        Ok(AjtaiVerkleBatchRlcProof { items, levels: level_proofs })
    }

    /// Fold `K` point openings across ALL levels into a single succinct [`OuterLabProof`].
    ///
    /// Every touched node `u` omits its queried child slots `S_u` from the witness (the verifier
    /// subtracts `sum_{s in S_u} A_{lvl, s} * G^{-1}(child_{u, s})` directly from `c_u`), so forged
    /// leaf/child values cannot be absorbed into sibling slots. All residual `Ring71` equations
    /// across all levels batch into one `<lane, W> = rhs` relation over `GF(p61^70)`.
    pub fn prove_batch_outer_lab(
        &mut self,
        indices: &[u64],
    ) -> Result<AjtaiVerkleOuterLabProof, AjtaiVerkleError> {
        if indices.is_empty() {
            return Err(AjtaiVerkleError::EmptyBatch);
        }
        let mut unique_indices: Vec<u64> = indices.to_vec();
        unique_indices.sort_unstable();
        unique_indices.dedup();

        let mut items = Vec::with_capacity(unique_indices.len());
        let mut paths = Vec::with_capacity(unique_indices.len());
        for &idx in &unique_indices {
            paths.push(self.path_coords(idx)?);
            items.push((idx, self.get_leaf(idx)));
        }

        let depth = self.params.config.depth;
        let root = self.root();
        let mut level_nodes: Vec<Vec<(u64, AjtaiVerkleCommit)>> = Vec::with_capacity(depth);
        let mut level_active_slots: Vec<Vec<(u64, Vec<usize>)>> = Vec::with_capacity(depth);
        let mut witness = Vec::<Ring71Coeff>::new();
        let mut raw_rings_total = 0usize;

        for level in 0..depth {
            let mut node_slots: BTreeMap<u64, BTreeSet<usize>> = BTreeMap::new();
            for path in &paths {
                let (node_id, slot) = path[level];
                node_slots.entry(node_id).or_default().insert(slot);
            }
            let mut nodes_out = Vec::with_capacity(node_slots.len());
            let mut active_out = Vec::with_capacity(node_slots.len());
            for (&node_id, queried_s) in &node_slots {
                let commit = self.get_node(level, node_id);
                let digits_map = self.node_child_digits(level, node_id);
                let mut sib_slots = Vec::new();
                for (slot, digits) in digits_map {
                    if !queried_s.contains(&slot) {
                        sib_slots.push(slot);
                        witness.extend_from_slice(&digits);
                        raw_rings_total += self.params.raw_rings_per_slot(level);
                    }
                }
                nodes_out.push((node_id, commit));
                active_out.push((node_id, sib_slots));
            }
            level_nodes.push(nodes_out);
            level_active_slots.push(active_out);
        }

        if witness.is_empty() {
            // Every populated child was directly opened: trivial zero witness (verified algebraically).
            return Ok(AjtaiVerkleOuterLabProof {
                items,
                level_nodes,
                active_sibling_slots: level_active_slots,
                witness_rings: 0,
                in_bound_sq: 0,
                outer_proof: None,
            });
        }

        // Pad tiny witnesses to at least 4 rings so OuterLab has >= 2 blocks of >= 2 rings.
        while witness.len() < 4 {
            witness.push(Ring71Coeff::ZERO);
        }
        let witness_rings = witness.len();
        let in_bound_sq = (raw_rings_total as u128)
            .checked_mul(DEG71 as u128)
            .and_then(|v| v.checked_mul(self.params.sq_1))
            .ok_or(AjtaiVerkleError::NormBoundExceeded)?
            .max(1);

        let plan = OuterLabPlan::build_for_tier(witness_rings, in_bound_sq, self.params.config.tier)
            .ok_or(AjtaiVerkleError::OuterLabPlanUnavailable)?;
        let olab_crs = derive_outer_lab_crs(&self.params, &plan);

        let (mut tr, lane, rhs) = build_outer_lab_batch_statement(
            &self.params,
            &root,
            &items,
            &level_nodes,
            &level_active_slots,
            witness_rings,
        )?;
        let proof = prove_outer_lab(&olab_crs, &plan, &mut tr, witness, lane, rhs, None)
            .map_err(AjtaiVerkleError::OuterLabProve)?;

        Ok(AjtaiVerkleOuterLabProof {
            items,
            level_nodes,
            active_sibling_slots: level_active_slots,
            witness_rings,
            in_bound_sq,
            outer_proof: Some(proof),
        })
    }
}

/// Single-level witness inside an [`AjtaiVerkleOpening`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleLevelOpening {
    pub slot: usize,
    pub node_commit: AjtaiVerkleCommit,
    /// Non-zero sibling child canonical digits `(sibling_slot, digits)`.
    pub sibling_digits: Vec<(usize, Vec<Ring71Coeff>)>,
}

/// Single-path opening proof for one leaf of `AjtaiVerkle71`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleOpening {
    pub index: u64,
    pub value: Ring71Coeff,
    pub levels: Vec<AjtaiVerkleLevelOpening>,
}

/// Verify a single-path [`AjtaiVerkleOpening`] against `root` and transparent `params`.
pub fn verify_single(
    params: &AjtaiVerkleParams,
    root: &AjtaiVerkleCommit,
    opening: &AjtaiVerkleOpening,
) -> Result<(), AjtaiVerkleError> {
    if root.0.len() != params.kappa || opening.levels.len() != params.config.depth {
        return Err(AjtaiVerkleError::MalformedProof);
    }
    let cap = params.config.capacity().ok_or(AjtaiVerkleError::InvalidConfig)?;
    if opening.index >= cap {
        return Err(AjtaiVerkleError::IndexOutOfRange);
    }
    let arity = params.config.arity as u64;
    let mut cur_id = opening.index;
    let mut child_digits = params.decompose_leaf(&opening.value);

    for (level, lvl_open) in opening.levels.iter().enumerate() {
        let expected_slot = (cur_id % arity) as usize;
        cur_id /= arity;
        if lvl_open.slot != expected_slot || lvl_open.node_commit.0.len() != params.kappa {
            return Err(AjtaiVerkleError::MalformedProof);
        }
        let cols = params.cols_per_slot(level);
        if child_digits.len() != cols || vec_norm_inf(&child_digits) > params.gadget_inf_bound {
            return Err(AjtaiVerkleError::NormBoundExceeded);
        }

        let mut acc = vec![Ring71Acc::ZERO; params.kappa];
        // Add claimed slot contribution.
        let slot_mat = params.slot_matrix_ntt(level, expected_slot);
        let child_ntt: Vec<Ring71Ntt> = child_digits.iter().map(Ring71Coeff::to_ntt).collect();
        for r in 0..params.kappa {
            acc[r].add_assign(&dot71_acc(&slot_mat[r], &child_ntt));
        }

        // Add strictly bounded sibling contributions (reject duplicate or claimed-slot entries).
        let mut seen = BTreeSet::new();
        seen.insert(expected_slot);
        for (sib_slot, digits) in &lvl_open.sibling_digits {
            if *sib_slot >= params.config.arity || !seen.insert(*sib_slot) || digits.len() != cols {
                return Err(AjtaiVerkleError::MalformedProof);
            }
            if vec_norm_inf(digits) > params.gadget_inf_bound {
                return Err(AjtaiVerkleError::NormBoundExceeded);
            }
            let sib_mat = params.slot_matrix_ntt(level, *sib_slot);
            let sib_ntt: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
            for r in 0..params.kappa {
                acc[r].add_assign(&dot71_acc(&sib_mat[r], &sib_ntt));
            }
        }

        let recomputed = AjtaiVerkleCommit(acc.iter().map(Ring71Acc::reduce).collect());
        if recomputed != lvl_open.node_commit {
            return Err(AjtaiVerkleError::CommitmentMismatch);
        }
        if level + 1 < params.config.depth {
            child_digits = params.decompose_commit(&lvl_open.node_commit);
        } else if &lvl_open.node_commit != root {
            return Err(AjtaiVerkleError::CommitmentMismatch);
        }
    }
    Ok(())
}

/// Per-node record committed prior to Fiat–Shamir folding challenges in [`AjtaiVerkleBatchRlcProof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchRlcNodeRecord {
    pub node_id: u64,
    pub commit: AjtaiVerkleCommit,
    /// Canonical digits for slots in `U_level \ S_node` (committed before `gamma_t` is drawn).
    pub cross_slot_digits: Vec<(usize, Vec<Ring71Coeff>)>,
}

/// Single-level folded homomorphic RLC opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchRlcLevelProof {
    pub nodes: Vec<BatchRlcNodeRecord>,
    /// Single homomorphically folded sibling witness `sum_t gamma_t * w_t|_{\bar{U}}`.
    pub folded_siblings: Vec<(usize, Vec<Ring71Coeff>)>,
}

/// Homomorphic RLC batch proof opening `K` leaves against one `AjtaiVerkle71` root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiVerkleBatchRlcProof {
    pub items: Vec<(u64, Ring71Coeff)>,
    pub levels: Vec<BatchRlcLevelProof>,
}

/// Verify a homomorphic RLC batch proof [`AjtaiVerkleBatchRlcProof`] against `root`.
pub fn verify_batch_rlc(
    params: &AjtaiVerkleParams,
    root: &AjtaiVerkleCommit,
    proof: &AjtaiVerkleBatchRlcProof,
) -> Result<(), AjtaiVerkleError> {
    if proof.items.is_empty()
        || proof.items.len() > params.config.max_batch_fold
        || proof.levels.len() != params.config.depth
        || root.0.len() != params.kappa
    {
        return Err(AjtaiVerkleError::MalformedProof);
    }
    let cap = params.config.capacity().ok_or(AjtaiVerkleError::InvalidConfig)?;
    let arity = params.config.arity as u64;
    if proof.items.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err(AjtaiVerkleError::MalformedProof);
    }
    let mut paths = Vec::with_capacity(proof.items.len());
    for &(idx, _) in &proof.items {
        if idx >= cap {
            return Err(AjtaiVerkleError::IndexOutOfRange);
        }
        let mut cur = idx;
        let mut path = Vec::with_capacity(params.config.depth);
        for _ in 0..params.config.depth {
            let slot = (cur % arity) as usize;
            cur /= arity;
            path.push((cur, slot));
        }
        paths.push(path);
    }

    let mut tr = Transcript::new(b"dsig/ajtai-verkle71/batch-rlc/v1");
    params.absorb_into(&mut tr);
    root.absorb_into(&mut tr, b"av71/root");
    tr.absorb(b"av71/count", &(proof.items.len() as u64).to_le_bytes());
    for &(idx, ref val) in &proof.items {
        tr.absorb(b"av71/idx", &idx.to_le_bytes());
        tr.absorb(b"av71/val", &val.to_wire_bytes());
    }

    // Track claimed child values from the previous level (`child_id -> digits`).
    let mut child_digits_map: BTreeMap<u64, Vec<Ring71Coeff>> = BTreeMap::new();
    for &(idx, ref val) in &proof.items {
        child_digits_map.insert(idx, params.decompose_leaf(val));
    }

    for level in 0..params.config.depth {
        let lvl_pf = &proof.levels[level];
        let cols = params.cols_per_slot(level);

        let mut expected_node_slots: BTreeMap<u64, BTreeSet<usize>> = BTreeMap::new();
        for path in &paths {
            let (node_id, slot) = path[level];
            expected_node_slots.entry(node_id).or_default().insert(slot);
        }
        let union_slots: BTreeSet<usize> =
            expected_node_slots.values().flat_map(|s| s.iter().copied()).collect();

        if lvl_pf.nodes.len() != expected_node_slots.len() {
            return Err(AjtaiVerkleError::MalformedProof);
        }

        // Absorb commitments + cross-slot digits and validate strict canonical digit norms.
        tr.absorb(b"av71/level", &(level as u64).to_le_bytes());
        let mut next_child_digits: BTreeMap<u64, Vec<Ring71Coeff>> = BTreeMap::new();
        for (rec, (&expected_nid, queried_s)) in lvl_pf.nodes.iter().zip(expected_node_slots.iter()) {
            if rec.node_id != expected_nid || rec.commit.0.len() != params.kappa {
                return Err(AjtaiVerkleError::MalformedProof);
            }
            if level + 1 == params.config.depth && (rec.node_id != 0 || &rec.commit != root) {
                return Err(AjtaiVerkleError::CommitmentMismatch);
            }
            let mut seen_cross = BTreeSet::new();
            for (s, ds) in &rec.cross_slot_digits {
                if !union_slots.contains(s)
                    || queried_s.contains(s)
                    || !seen_cross.insert(*s)
                    || ds.len() != cols
                {
                    return Err(AjtaiVerkleError::MalformedProof);
                }
                if vec_norm_inf(ds) > params.gadget_inf_bound {
                    return Err(AjtaiVerkleError::NormBoundExceeded);
                }
            }
            tr.absorb(b"av71/nid", &rec.node_id.to_le_bytes());
            rec.commit.absorb_into(&mut tr, b"av71/nc");
            tr.absorb(b"av71/ncross", &(rec.cross_slot_digits.len() as u64).to_le_bytes());
            for (s, ds) in &rec.cross_slot_digits {
                tr.absorb(b"av71/cs", &(*s as u64).to_le_bytes());
                for r in ds {
                    tr.absorb(b"av71/cd", &r.to_wire_bytes());
                }
            }
            if level + 1 < params.config.depth {
                next_child_digits.insert(rec.node_id, params.decompose_commit(&rec.commit));
            }
        }

        let num_nodes = lvl_pf.nodes.len();
        let mut gammas = Vec::with_capacity(num_nodes);
        for t in 0..num_nodes {
            let g = if t == 0 {
                Ring71Coeff::one()
            } else {
                sample_chal71_for_tier(
                    &mut tr,
                    b"av71/gamma",
                    &[level as u8, (t & 0xFF) as u8, ((t >> 8) & 0xFF) as u8],
                    params.config.tier,
                )
            };
            gammas.push(g);
        }

        // Compute folded residual commitment: `sum_t gamma_t * (c_t - sum_{s in U} A_{l, s} w_t[s])`.
        let mut rhs_folded = AjtaiVerkleCommit::zero(params.kappa);
        for (t, (rec, (&node_id, queried_s))) in
            lvl_pf.nodes.iter().zip(expected_node_slots.iter()).enumerate()
        {
            let mut sub_acc = vec![Ring71Acc::ZERO; params.kappa];
            let base = node_id * arity;
            for &s in queried_s {
                let cid = base + s as u64;
                let ds = child_digits_map.get(&cid).ok_or(AjtaiVerkleError::MalformedProof)?;
                let mat = params.slot_matrix_ntt(level, s);
                let ntt: Vec<Ring71Ntt> = ds.iter().map(Ring71Coeff::to_ntt).collect();
                for r in 0..params.kappa {
                    sub_acc[r].add_assign(&dot71_acc(&mat[r], &ntt));
                }
            }
            for (s, ds) in &rec.cross_slot_digits {
                let mat = params.slot_matrix_ntt(level, *s);
                let ntt: Vec<Ring71Ntt> = ds.iter().map(Ring71Coeff::to_ntt).collect();
                for r in 0..params.kappa {
                    sub_acc[r].add_assign(&dot71_acc(&mat[r], &ntt));
                }
            }
            let subtracted = AjtaiVerkleCommit(sub_acc.iter().map(Ring71Acc::reduce).collect());
            let residual = rec.commit.sub(&subtracted);
            rhs_folded = rhs_folded.add(&residual.mul_scalar_ring(&gammas[t]));
        }

        // Verify folded witness norm bounds (both `l_inf` and exact `Phi_71` `l_2^2`) and linear eq.
        let max_inf = params.folded_inf_bound(num_nodes);
        let max_l2_sq = params.folded_l2_bound_sq(level, num_nodes)?;
        let mut total_l2_sq = 0u128;
        let mut lhs_acc = vec![Ring71Acc::ZERO; params.kappa];
        let mut seen_folded = BTreeSet::new();
        for (slot, digits) in &lvl_pf.folded_siblings {
            if *slot >= params.config.arity
                || union_slots.contains(slot)
                || !seen_folded.insert(*slot)
                || digits.len() != cols
            {
                return Err(AjtaiVerkleError::MalformedProof);
            }
            if vec_norm_inf(digits) > max_inf {
                return Err(AjtaiVerkleError::NormBoundExceeded);
            }
            total_l2_sq = total_l2_sq
                .checked_add(vec_l2_sq(digits))
                .ok_or(AjtaiVerkleError::NormBoundExceeded)?;
            if total_l2_sq > max_l2_sq {
                return Err(AjtaiVerkleError::NormBoundExceeded);
            }
            let mat = params.slot_matrix_ntt(level, *slot);
            let ntt: Vec<Ring71Ntt> = digits.iter().map(Ring71Coeff::to_ntt).collect();
            for r in 0..params.kappa {
                lhs_acc[r].add_assign(&dot71_acc(&mat[r], &ntt));
            }
        }

        let lhs_folded = AjtaiVerkleCommit(lhs_acc.iter().map(Ring71Acc::reduce).collect());
        if lhs_folded != rhs_folded {
            return Err(AjtaiVerkleError::CommitmentMismatch);
        }
        child_digits_map = next_child_digits;
    }
    Ok(())
}

/// Succinct `OuterLab`-folded batch proof opening `K` leaves across all levels of `AjtaiVerkle71`.
#[derive(Clone, Debug)]
pub struct AjtaiVerkleOuterLabProof {
    pub items: Vec<(u64, Ring71Coeff)>,
    pub level_nodes: Vec<Vec<(u64, AjtaiVerkleCommit)>>,
    pub active_sibling_slots: Vec<Vec<(u64, Vec<usize>)>>,
    pub witness_rings: usize,
    pub in_bound_sq: u128,
    pub outer_proof: Option<OuterLabProof>,
}

fn derive_outer_lab_crs(params: &AjtaiVerkleParams, plan: &OuterLabPlan) -> OuterLabCrs {
    let mut msg = Vec::with_capacity(64 + 64);
    msg.extend_from_slice(b"dsig/ajtai-verkle71/olab-crs/v1");
    msg.extend_from_slice(&params.crs_seed);
    msg.extend_from_slice(&plan.transcript_bytes());
    let mut seed = [0u8; 32];
    turboshake256(&msg, DOMAIN_OUTER_LAB_CRS, &mut seed);
    OuterLabCrs::setup(plan, seed)
}

fn build_outer_lab_batch_statement(
    params: &AjtaiVerkleParams,
    root: &AjtaiVerkleCommit,
    items: &[(u64, Ring71Coeff)],
    level_nodes: &[Vec<(u64, AjtaiVerkleCommit)>],
    active_sibling_slots: &[Vec<(u64, Vec<usize>)>],
    witness_rings: usize,
) -> Result<(Transcript, Vec<Ring71Ntt>, Ring71Coeff), AjtaiVerkleError> {
    let depth = params.config.depth;
    let arity = params.config.arity as u64;
    let cap = params.config.capacity().ok_or(AjtaiVerkleError::InvalidConfig)?;

    if items.is_empty()
        || items.windows(2).any(|w| w[0].0 >= w[1].0)
        || level_nodes.len() != depth
        || active_sibling_slots.len() != depth
        || root.0.len() != params.kappa
    {
        return Err(AjtaiVerkleError::MalformedProof);
    }

    let mut paths = Vec::with_capacity(items.len());
    for &(idx, _) in items {
        if idx >= cap {
            return Err(AjtaiVerkleError::IndexOutOfRange);
        }
        let mut cur = idx;
        let mut path = Vec::with_capacity(depth);
        for _ in 0..depth {
            let slot = (cur % arity) as usize;
            cur /= arity;
            path.push((cur, slot));
        }
        paths.push(path);
    }

    let mut tr = Transcript::new(b"dsig/ajtai-verkle71/batch-outer-lab/v1");
    params.absorb_into(&mut tr);
    root.absorb_into(&mut tr, b"av71-olab/root");
    tr.absorb(b"av71-olab/count", &(items.len() as u64).to_le_bytes());
    for &(idx, ref val) in items {
        tr.absorb(b"av71-olab/idx", &idx.to_le_bytes());
        tr.absorb(b"av71-olab/val", &val.to_wire_bytes());
    }
    for level in 0..depth {
        tr.absorb(b"av71-olab/lvl", &(level as u64).to_le_bytes());
        for (nid, c) in &level_nodes[level] {
            tr.absorb(b"av71-olab/nid", &nid.to_le_bytes());
            c.absorb_into(&mut tr, b"av71-olab/nc");
        }
        for (nid, slots) in &active_sibling_slots[level] {
            tr.absorb(b"av71-olab/anid", &nid.to_le_bytes());
            tr.absorb(b"av71-olab/aslen", &(slots.len() as u64).to_le_bytes());
            for &s in slots {
                tr.absorb(b"av71-olab/as", &(s as u64).to_le_bytes());
            }
        }
    }

    let mut child_digits_map: BTreeMap<u64, Vec<Ring71Coeff>> = BTreeMap::new();
    for &(idx, ref val) in items {
        child_digits_map.insert(idx, params.decompose_leaf(val));
    }

    let mut lane = Vec::<Ring71Ntt>::with_capacity(witness_rings);
    let mut rhs = Ring71Coeff::ZERO;

    for level in 0..depth {
        let mut expected_node_slots: BTreeMap<u64, BTreeSet<usize>> = BTreeMap::new();
        for path in &paths {
            let (node_id, slot) = path[level];
            expected_node_slots.entry(node_id).or_default().insert(slot);
        }
        if level_nodes[level].len() != expected_node_slots.len()
            || active_sibling_slots[level].len() != expected_node_slots.len()
        {
            return Err(AjtaiVerkleError::MalformedProof);
        }
        let cols = params.cols_per_slot(level);
        let mut next_child_digits: BTreeMap<u64, Vec<Ring71Coeff>> = BTreeMap::new();

        for (((nid, commit), (anid, sib_slots)), (&expected_nid, queried_s)) in level_nodes[level]
            .iter()
            .zip(active_sibling_slots[level].iter())
            .zip(expected_node_slots.iter())
        {
            if *nid != expected_nid || *anid != expected_nid || commit.0.len() != params.kappa {
                return Err(AjtaiVerkleError::MalformedProof);
            }
            if level + 1 == depth && (*nid != 0 || commit != root) {
                return Err(AjtaiVerkleError::CommitmentMismatch);
            }

            // Compute residual `c_u - sum_{s in S_u} A_{lvl, s} * G^{-1}(child_{u, s})`.
            let mut sub_acc = vec![Ring71Acc::ZERO; params.kappa];
            let base = (*nid) * arity;
            for &s in queried_s {
                let cid = base + s as u64;
                let ds = child_digits_map.get(&cid).ok_or(AjtaiVerkleError::MalformedProof)?;
                let mat = params.slot_matrix_ntt(level, s);
                let ntt: Vec<Ring71Ntt> = ds.iter().map(Ring71Coeff::to_ntt).collect();
                for r in 0..params.kappa {
                    sub_acc[r].add_assign(&dot71_acc(&mat[r], &ntt));
                }
            }
            let residual = commit.sub(&AjtaiVerkleCommit(
                sub_acc.iter().map(Ring71Acc::reduce).collect(),
            ));

            // Draw uniform `GF(p61^70)` row-batching weights `alpha_{u, r}` (`< 2^-4200` error!).
            let alphas: Vec<Ring71Coeff> = (0..params.kappa)
                .map(|r| {
                    sample_uniform71(
                        &mut tr,
                        &[level as u8, (*nid & 0xFF) as u8, r as u8],
                    )
                })
                .collect();
            let alphas_ntt: Vec<Ring71Ntt> = alphas.iter().map(Ring71Coeff::to_ntt).collect();
            for r in 0..params.kappa {
                rhs = rhs.add(&alphas_ntt[r].mul(&residual.0[r].to_ntt()).reduce());
            }

            // For each claimed active sibling slot `s not in S_u`, append `sum_r alpha_r * A[r, s]` to `lane`.
            let mut seen = BTreeSet::new();
            for &s in sib_slots {
                if s >= params.config.arity || queried_s.contains(&s) || !seen.insert(s) {
                    return Err(AjtaiVerkleError::MalformedProof);
                }
                let mat = params.slot_matrix_ntt(level, s);
                for c in 0..cols {
                    let mut acc = Ring71Acc::ZERO;
                    for r in 0..params.kappa {
                        acc.add_assign(&alphas_ntt[r].mul(&mat[r][c]));
                    }
                    lane.push(acc.reduce().to_ntt());
                }
            }

            if level + 1 < depth {
                next_child_digits.insert(*nid, params.decompose_commit(commit));
            }
        }
        child_digits_map = next_child_digits;
    }

    if witness_rings > 0 {
        if lane.len() > witness_rings {
            return Err(AjtaiVerkleError::MalformedProof);
        }
        lane.resize(witness_rings, Ring71Ntt::ZERO);
    }

    Ok((tr, lane, rhs))
}

/// Verify a succinct [`AjtaiVerkleOuterLabProof`] against `root` and transparent `params`.
pub fn verify_batch_outer_lab(
    params: &AjtaiVerkleParams,
    root: &AjtaiVerkleCommit,
    proof: &AjtaiVerkleOuterLabProof,
) -> Result<(), AjtaiVerkleError> {
    let (mut tr, lane, rhs) = build_outer_lab_batch_statement(
        params,
        root,
        &proof.items,
        &proof.level_nodes,
        &proof.active_sibling_slots,
        proof.witness_rings,
    )?;

    if proof.witness_rings == 0 {
        if proof.outer_proof.is_some() || !lane.is_empty() {
            return Err(AjtaiVerkleError::MalformedProof);
        }
        return if rhs.is_zero() {
            Ok(())
        } else {
            Err(AjtaiVerkleError::CommitmentMismatch)
        };
    }

    // Recompute exact canonical honest squared `l_2` bound from declared active sibling counts.
    let mut expected_raw_rings = 0usize;
    for (level, entries) in proof.active_sibling_slots.iter().enumerate() {
        let per_slot = params.raw_rings_per_slot(level);
        for (_, slots) in entries {
            expected_raw_rings += slots.len() * per_slot;
        }
    }
    let expected_bound_sq = (expected_raw_rings as u128)
        .checked_mul(DEG71 as u128)
        .and_then(|v| v.checked_mul(params.sq_1))
        .ok_or(AjtaiVerkleError::NormBoundExceeded)?
        .max(1);
    if proof.in_bound_sq != expected_bound_sq {
        return Err(AjtaiVerkleError::NormBoundExceeded);
    }

    let olab_pf = proof.outer_proof.as_ref().ok_or(AjtaiVerkleError::MalformedProof)?;
    let plan = OuterLabPlan::build_for_tier(proof.witness_rings, proof.in_bound_sq, params.config.tier)
        .ok_or(AjtaiVerkleError::OuterLabPlanUnavailable)?;
    let olab_crs = derive_outer_lab_crs(params, &plan);
    verify_outer_lab(&olab_crs, &plan, &mut tr, lane, rhs, olab_pf, None)
        .map_err(AjtaiVerkleError::OuterLabVerify)
}

/// Diagnostic tracker contrasting flat trapdoor/BASIS `O(U)` linear witness-norm growth against
/// `AjtaiVerkle71`'s strictly constant `<= B_gadget` norm invariance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlatTrapdoorNormTracker {
    pub step_norm: u128,
    pub sis_ceiling: u128,
    pub accumulated_norm: u128,
    pub updates: u64,
}

impl FlatTrapdoorNormTracker {
    pub const fn new(step_norm: u128, sis_ceiling: u128) -> Self {
        Self { step_norm, sis_ceiling, accumulated_norm: 0, updates: 0 }
    }

    /// Apply `count` additive trapdoor proof updates without canonical re-digitization.
    pub fn apply_updates(&mut self, count: u64) {
        self.updates = self.updates.saturating_add(count);
        self.accumulated_norm = self
            .accumulated_norm
            .saturating_add((count as u128).saturating_mul(self.step_norm));
    }

    /// True once accumulated proof norm exceeds the Module-SIS binding ceiling (`O(U)` failure).
    pub const fn sis_broken(&self) -> bool {
        self.accumulated_norm > self.sis_ceiling
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring71::root_hermite_delta0_ring71;

    #[test]
    fn transparent_setup_sizes_sis_ranks_for_branching_256_depth_3() {
        let cfg80 = AjtaiVerkleConfig::branching_256(3, SecurityTier::Everyday80);
        let cfg128 = AjtaiVerkleConfig::branching_256(3, SecurityTier::Standard128);
        assert_eq!(cfg128.capacity(), Some(1u64 << 24));

        let p80 = AjtaiVerkleParams::setup(cfg80, [0xA1; 32]).unwrap();
        let p128 = AjtaiVerkleParams::setup(cfg128, [0xA1; 32]).unwrap();

        assert!(root_hermite_delta0_ring71(p80.beta_sis_sq, p80.kappa) <= 1.0045);
        assert!(root_hermite_delta0_ring71(p128.beta_sis_sq, p128.kappa) <= 1.003409);
        assert!(p128.kappa > p80.kappa);
        assert_eq!(p128.gadget_inf_bound, 1024);
        assert_eq!(p128.d_digits, 6);
    }

    #[test]
    fn additive_delta_updates_match_full_recommit_and_keep_constant_norm() {
        // Full branching-256, depth-3 (`2^24` leaves!) tree under Standard128.
        let cfg = AjtaiVerkleConfig::branching_256(3, SecurityTier::Standard128);
        let params = AjtaiVerkleParams::setup(cfg, [0x71; 32]).unwrap();
        let mut tree = AjtaiVerkleTree::new(params.clone());
        assert!(tree.root().is_zero());

        let mut rng = XofRng::from_seed([0x55; 32]);
        let test_indices: [u64; 8] = [0, 1, 255, 256, 65_535, 65_536, 1_234_567, (1 << 24) - 1];

        // Perform repeated overwrites (simulating heavy churn on the same & distinct leaves).
        for round in 0..32u64 {
            let idx = test_indices[(round as usize) % test_indices.len()];
            let mut bytes = [0u8; 32];
            rng.fill(&mut bytes);
            let val = if round == 20 {
                Ring71Coeff::ZERO
            } else {
                leaf_from_bytes32(&bytes)
            };
            let receipt = tree.update_leaf(idx, val).unwrap();
            assert!(
                receipt.max_path_digit_inf <= params.gadget_inf_bound,
                "round {round} exceeded B_gadget: {}",
                receipt.max_path_digit_inf
            );
            // Exact bit-for-bit equivalence with full bottom-up recomputation!
            let full = tree.full_recommit_root();
            assert_eq!(
                tree.root(),
                full,
                "delta update diverged from full recommit at round {round}"
            );
        }

        // Strict constant witness-norm invariance: `<= 1024` across all updates.
        assert!(tree.max_witness_inf_norm() <= params.gadget_inf_bound);

        // Contrast against flat trapdoor O(U) norm growth:
        let mut trapdoor = FlatTrapdoorNormTracker::new(
            params.gadget_inf_bound as u128 * 1000,
            ceil_sqrt(params.beta_sis_sq),
        );
        trapdoor.apply_updates(1_000_000_000_000u64); // 10^12 updates
        assert!(trapdoor.sis_broken(), "flat trapdoor must overflow SIS ceiling across 10^12 updates");
        assert!(
            tree.max_witness_inf_norm() <= params.gadget_inf_bound,
            "AjtaiVerkle71 stays strictly <= B_gadget"
        );
    }

    #[test]
    fn single_and_homomorphic_rlc_and_outer_lab_batch_openings_verify_and_reject_tamper() {
        let cfg = AjtaiVerkleConfig {
            arity: 16,
            depth: 3,
            digit_bits: DEFAULT_DIGIT_BITS,
            tier: SecurityTier::Everyday80,
            max_batch_fold: 16,
        };
        let params = AjtaiVerkleParams::setup(cfg, [0xB3; 32]).unwrap();
        let mut tree = AjtaiVerkleTree::new(params.clone());

        // Populate 10 leaves spanning multiple branches.
        let indices = [0u64, 1, 5, 16, 17, 255, 256, 1000, 2048, 4095];
        for (i, &idx) in indices.iter().enumerate() {
            tree.update_leaf(idx, leaf_from_u64(0xDEAD_0000 + i as u64)).unwrap();
        }
        let root = tree.root();
        assert_eq!(root, tree.full_recommit_root());

        // 1. Single-path opening & tamper rejection.
        let single = tree.open_single(256).unwrap();
        verify_single(&params, &root, &single).unwrap();
        let mut bad_single = single.clone();
        bad_single.value = leaf_from_u64(999_999);
        assert_eq!(verify_single(&params, &root, &bad_single), Err(AjtaiVerkleError::CommitmentMismatch));

        // 2. Homomorphic RLC batch opening across 6 slots spanning distinct subtrees.
        let batch_ids = [0u64, 5, 17, 255, 256, 4095];
        let rlc = tree.prove_batch_rlc(&batch_ids).unwrap();
        verify_batch_rlc(&params, &root, &rlc).unwrap();

        // Tamper 1: mutate a claimed leaf value -> rejected.
        let mut bad_rlc = rlc.clone();
        bad_rlc.items[2].1 = leaf_from_u64(42);
        assert_eq!(
            verify_batch_rlc(&params, &root, &bad_rlc),
            Err(AjtaiVerkleError::CommitmentMismatch)
        );

        // Tamper 2: inject out-of-norm folded sibling digit -> rejected by NormBoundExceeded.
        let mut norm_bad = rlc.clone();
        if let Some((_, digits)) = norm_bad.levels[0].folded_siblings.first_mut() {
            digits[0].0[0] = Fp::new((P - 1) / 2);
            assert_eq!(
                verify_batch_rlc(&params, &root, &norm_bad),
                Err(AjtaiVerkleError::NormBoundExceeded)
            );
        }

        // 3. Succinct OuterLab batch proof across all levels.
        let olab_pf = tree.prove_batch_outer_lab(&batch_ids).unwrap();
        verify_batch_outer_lab(&params, &root, &olab_pf).unwrap();

        let mut bad_olab = olab_pf.clone();
        bad_olab.items[0].1 = leaf_from_u64(1337);
        assert!(verify_batch_outer_lab(&params, &root, &bad_olab).is_err());
    }
}
