//! 0-Round Post-Quantum Module/Ring-LWE Inner-Product Functional Encryption (`RLWE-IPFE`)
//! over `Ring71 = Z_{p61}[X] / Phi_71(X)` with Explicit Smudging & `QuerySubspaceGuard`.
//!
//! # Cryptographic Architecture
//!
//! 1. **Agrawal–Libert–Stehlé Ring/Module-LWE Inner-Product Functional Encryption (`Ring71`):**
//!    - Operates over the zero-divisor-free prime-cyclotomic field ring
//!      `R_q = Z_{p61}[X] / Phi_71(X)` (`deg = 70`, `q = p61 = 2^61 - 2^54 + 1`) scaled by
//!      module rank `k` ([`SecurityTier::Everyday80`] `k = 4` -> `280` lattice dimensions;
//!      [`SecurityTier::Standard128`] `k = 8` -> `560` lattice dimensions).
//!    - Master public key `mpk = (crs_seed, {b_i}_{i < d})` with `b_i = A^T * s_i + e_{p, i} in R_q^k`
//!      and short master secret `msk = {s_i}_{i < d}` (`||s_i||_inf <= eta_secret`), sampled by
//!      default from operating-system CSPRNG entropy (`XofRng::from_os()`, `/dev/urandom`).
//!    - **0-Round Encryption (`encrypt`):** Encrypts bounded integer feature / memory-embedding /
//!      portfolio vector `x in [-B_x, B_x]^d` (`d` up to `256..1024+`) once onto untrusted storage
//!      as `u = A * r + e_u in R_q^k` and `d` smudged scalar carriers
//!      `v_i = (<b_i, r>)_0 + e_{v, i} + Delta * x_i (mod p61)` (`|e_{v, i}| <= B_smudge`).
//!    - **0-Round Non-Interactive Inner-Product Evaluation (`eval_inner_product`):** Given a
//!      restricted functional secret key `sk_w = sum_{i < d} w_i * s_i in R^k` for query vector
//!      `w in [-B_w, B_w]^d`, evaluates
//!      `round_Delta(centered_{p61}(sum_{i < d} w_i * v_i - (<sk_w, u>)_0)) == <w, x>`
//!      in **0 rounds** whenever `|<w, x>| <= d * B_x * B_w < p61 / 4 - noise_bound` and
//!      `2 * noise_bound < Delta`, leaking zero components of `x` orthogonal to `span(W)`.
//!
//! 2. **Exact Fraction-Free `QuerySubspaceGuard` (Subspace Rank & Protected-Direction Isolation):**
//!    - Issuing `d` linearly independent functional keys would allow reconstructing all of `x` by
//!      solving `W * x = y` (`Dsig.Crypto.RlweIpfeAndPqAdaptor.tooth_full_rank_ipfe_queries_recover_x`).
//!    - [`QuerySubspaceGuard`] maintains primitive exact `BigInt` row-echelon bases both globally
//!      across the master key (`rank < max_subspace_rank < d`) and per [`IpfePolicyScope`]
//!      (`scope_rank <= max_scope_rank`), and checks whether any scope-protected direction
//!      `f in forbidden_directions` would fall into `span_Q(W union {w})` (catching multi-query
//!      linear-combination reconstruction attacks such as querying `e_0 + e_1` followed by `e_1`).

use core::fmt;
use std::collections::BTreeMap;
use std::sync::Mutex;

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::ring71::{
    DEG71, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp, fp_from_signed,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};

use crate::lwe_estimator::{assert_lwe_security_tier, uniform_lwe_sigma, zeroize_rings};

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`).
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Quarter-modulus safety threshold `floor(p61 / 4)`.
pub const QUARTER_MODULUS: u128 = (P / 4) as u128;

/// Maximum supported vector dimension `d` in a single `IpfeParams` instance.
pub const MAX_IPFE_DIMENSION: usize = 4096;

/// Worst-case `Ring71` power-basis coefficient-0 product expansion factor `2 * DEG71 = 140`
/// (`|(a * b)_0| <= 138 * ||a||_inf * ||b||_inf <= 140 * ||a||_inf * ||b||_inf`).
pub const RING71_COEFF0_EXPANSION: u128 = (2 * DEG71) as u128;

/// Errors returned by `RLWE-IPFE` key generation, functional key derivation, encryption, or
/// 0-round inner-product evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IpfeError {
    /// Invalid dimensions, non-positive bounds, or `max_subspace_rank >= dimension`.
    InvalidParameters,
    /// Worst-case deterministic decryption noise violates `2 * noise_bound < Delta` or
    /// `d * B_x * B_w >= p61 / 4 - noise_bound`.
    NoiseBudgetExceeded,
    /// Operating-system CSPRNG (`/dev/urandom`) read failed.
    Entropy,
    /// Vector length does not match `params.dimension`.
    DimensionMismatch { expected: usize, got: usize },
    /// Plaintext `x` or query `w` exceeds its configured infinity-norm bound (`B_x` or `B_w`).
    NormBoundExceeded { limit: i64, got: i64 },
    /// All-zero query vector `w == 0` is rejected as trivial / uninformative.
    ZeroQueryVector,
    /// Issuing `sk_w` would push `dim(span_Q(W union {w}))` past the global or per-scope rank cap.
    SubspaceRankExceeded { current_rank: usize, max_rank: usize },
    /// `span_Q(W union {w})` would contain a protected direction declared in `forbidden_directions`.
    ProtectedSubspaceLeakage,
    /// Ciphertext and functional key were generated under incompatible [`IpfeParams`].
    ParamsMismatch,
    /// Decrypted residual exceeded the valid noise ball or message interval (tampered ciphertext/key).
    DecryptionOutOfRange,
    /// Internal subspace guard mutex was poisoned.
    GuardPoisoned,
}

/// Public cryptographic and norm parameters for `0`-round `RLWE-IPFE` over `Ring71`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IpfeParams {
    /// Post-quantum Module-LWE security tier (`Everyday80` -> `k = 4`, `Standard128` -> `k = 8`).
    pub tier: SecurityTier,
    /// Embedding / feature vector dimension `d` (`2 <= d <= MAX_IPFE_DIMENSION`, e.g. `256..1024`).
    pub dimension: usize,
    /// Plaintext infinity-norm bound `B_x >= 1` (`x in [-B_x, B_x]^d`).
    pub bound_x: i64,
    /// Query infinity-norm bound `B_w >= 1` (`w in [-B_w, B_w]^d`).
    pub bound_w: i64,
    /// Short master-key secret & public-key noise bound `eta_secret >= 1`.
    pub eta_secret: i64,
    /// Short ciphertext randomness & header noise bound `eta_encrypt >= 1`.
    pub eta_encrypt: i64,
    /// Explicit noise-flooding / smudging bound `B_smudge >= 1` on `e_{v, i} in [-B_smudge, B_smudge]`.
    pub smudging_bound: i64,
    /// Hard global upper bound `< dimension` on `dim(span_Q(W))` across all issued functional keys.
    pub max_subspace_rank: usize,
}

impl Default for IpfeParams {
    fn default() -> Self {
        Self {
            tier: SecurityTier::Standard128,
            dimension: 256,
            bound_x: 128,
            bound_w: 128,
            eta_secret: 4,
            eta_encrypt: 4,
            smudging_bound: 32_768,
            max_subspace_rank: 64,
        }
    }
}

impl IpfeParams {
    /// Construct validated `Standard128` (`k = 43`, `3010` secret dimensions) IPFE parameters.
    pub fn standard128(
        dimension: usize,
        bound_x: i64,
        bound_w: i64,
        max_subspace_rank: usize,
    ) -> Result<Self, IpfeError> {
        let p = Self {
            tier: SecurityTier::Standard128,
            dimension,
            bound_x,
            bound_w,
            eta_secret: 4,
            eta_encrypt: 4,
            smudging_bound: 32_768,
            max_subspace_rank,
        };
        p.validate()?;
        Ok(p)
    }

    /// Construct validated `Everyday80` (`k = 31`, `2170` secret dimensions) IPFE parameters.
    pub fn everyday80(
        dimension: usize,
        bound_x: i64,
        bound_w: i64,
        max_subspace_rank: usize,
    ) -> Result<Self, IpfeError> {
        let p = Self {
            tier: SecurityTier::Everyday80,
            dimension,
            bound_x,
            bound_w,
            eta_secret: 4,
            eta_encrypt: 4,
            smudging_bound: 32_768,
            max_subspace_rank,
        };
        p.validate()?;
        Ok(p)
    }

    /// Module rank `k` over `Ring71` (`31` for `Everyday80`, `43` for `Standard128`).
    pub const fn module_rank(&self) -> usize {
        match self.tier {
            SecurityTier::Everyday80 => 31,
            SecurityTier::Standard128 => 43,
        }
    }

    /// Maximum inner-product magnitude `K_max = d * B_x * B_w`.
    pub const fn max_inner_product(&self) -> u128 {
        if self.bound_x <= 0 || self.bound_w <= 0 {
            return 0;
        }
        (self.dimension as u128)
            .saturating_mul(self.bound_x as u128)
            .saturating_mul(self.bound_w as u128)
    }

    /// Worst-case per-coordinate LWE + smudging noise magnitude
    /// `2 * k * 140 * eta_secret * eta_encrypt + B_smudge`.
    pub const fn per_coord_noise_bound(&self) -> u128 {
        if self.eta_secret <= 0 || self.eta_encrypt <= 0 || self.smudging_bound <= 0 {
            return 0;
        }
        let lwe = 2u128
            .saturating_mul(self.module_rank() as u128)
            .saturating_mul(RING71_COEFF0_EXPANSION)
            .saturating_mul(self.eta_secret as u128)
            .saturating_mul(self.eta_encrypt as u128);
        lwe.saturating_add(self.smudging_bound as u128)
    }

    /// Worst-case inner-product decryption noise magnitude `noise_bound = d * B_w * per_coord_noise_bound`.
    pub const fn noise_bound(&self) -> u128 {
        if self.bound_w <= 0 {
            return 0;
        }
        (self.dimension as u128)
            .saturating_mul(self.bound_w as u128)
            .saturating_mul(self.per_coord_noise_bound())
    }

    /// Quantization grid step `Delta = floor(p61 / (2 * K_max + 2))`.
    pub const fn encoding_step_delta(&self) -> u128 {
        let denom = 2u128.saturating_mul(self.max_inner_product()).saturating_add(2);
        if denom == 0 {
            0
        } else {
            (P as u128) / denom
        }
    }

    /// Worst-case infinity norm `d * B_w * eta_secret` of a valid functional secret key `sk_w`.
    pub const fn max_functional_key_norm(&self) -> u128 {
        if self.bound_w <= 0 || self.eta_secret <= 0 {
            return 0;
        }
        (self.dimension as u128)
            .saturating_mul(self.bound_w as u128)
            .saturating_mul(self.eta_secret as u128)
    }

    /// True iff `d * B_x * B_w < floor(p61 / 4) - noise_bound`, `2 * noise_bound < Delta`, and
    /// `Delta * K_max + noise_bound <= (p61 - 1) / 2`.
    pub const fn satisfies_exact_recovery_bound(&self) -> bool {
        let k_max = self.max_inner_product();
        let nb = self.noise_bound();
        let delta = self.encoding_step_delta();
        let half_p = ((P - 1) / 2) as u128;
        if delta < 2 || nb == 0 || nb >= QUARTER_MODULUS {
            return false;
        }
        let cond_quarter = k_max < (QUARTER_MODULUS - nb);
        let cond_round = 2u128.saturating_mul(nb) < delta;
        let cond_wrap = delta.saturating_mul(k_max).saturating_add(nb) <= half_p;
        let cond_sk = self.max_functional_key_norm() < (half_p / 2);
        cond_quarter && cond_round && cond_wrap && cond_sk
    }

    /// Validate all structural, noise-budget, and primal-uSVP BKZ Core-SVP invariants.
    pub fn validate(&self) -> Result<(), IpfeError> {
        if self.dimension < 2
            || self.dimension > MAX_IPFE_DIMENSION
            || self.max_subspace_rank == 0
            || self.max_subspace_rank >= self.dimension
            || self.bound_x <= 0
            || self.bound_w <= 0
            || self.eta_secret <= 0
            || self.eta_encrypt <= 0
            || self.smudging_bound <= 0
        {
            return Err(IpfeError::InvalidParameters);
        }
        let n_sec = self.module_rank() * DEG71;
        let min_beta = match self.tier {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let beta_mpk = assert_lwe_security_tier(
            n_sec,
            n_sec,
            P as u128,
            uniform_lwe_sigma(self.eta_secret),
            self.tier,
        )
        .map_err(|_| IpfeError::InvalidParameters)?;
        let beta_ct = assert_lwe_security_tier(
            n_sec,
            n_sec + self.dimension,
            P as u128,
            uniform_lwe_sigma(self.eta_encrypt.min(self.smudging_bound)),
            self.tier,
        )
        .map_err(|_| IpfeError::InvalidParameters)?;
        if beta_mpk < min_beta || beta_ct < min_beta {
            return Err(IpfeError::InvalidParameters);
        }
        if !self.satisfies_exact_recovery_bound() {
            return Err(IpfeError::NoiseBudgetExceeded);
        }
        Ok(())
    }

    /// Canonical 32-byte domain-separated digest pinning every [`IpfeParams`] field, derived grid
    /// step `encoding_step_delta`, `noise_bound`, `max_functional_key_norm`, and `crs_seed`.
    pub fn binding_digest(&self, crs_seed: &[u8; 32]) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/RLWE-IPFE/PARAMS/v2");
        h.absorb(&[self.tier as u8]);
        h.absorb_u64(self.module_rank() as u64);
        h.absorb_u64(self.dimension as u64);
        h.absorb_u64(self.bound_x as u64);
        h.absorb_u64(self.bound_w as u64);
        h.absorb_u64(self.eta_secret as u64);
        h.absorb_u64(self.eta_encrypt as u64);
        h.absorb_u64(self.smudging_bound as u64);
        h.absorb_u64(self.max_subspace_rank as u64);
        h.absorb_u64(self.encoding_step_delta() as u64);
        h.absorb_u64(self.noise_bound() as u64);
        h.absorb_u64(self.max_functional_key_norm() as u64);
        h.absorb(crs_seed);
        h.digest32()
    }
}

/// Policy scope governing functional key issuance for a caller / tenant / capability domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IpfePolicyScope {
    /// Canonical 32-byte scope identifier.
    pub scope_id: [u8; 32],
    /// Maximum linear subspace rank allowed within this scope (`1 <= max_scope_rank <= max_subspace_rank`).
    pub max_scope_rank: usize,
    /// Sensitive directions `f in Z^d` that must NEVER become reconstructible from `span_Q(W)`.
    pub forbidden_directions: Vec<Vec<i64>>,
}

impl IpfePolicyScope {
    /// Create a policy scope from a human-readable label and per-scope rank ceiling.
    pub fn new(label: &[u8], max_scope_rank: usize) -> Self {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/RLWE-IPFE/SCOPE/v1");
        h.absorb_u64(label.len() as u64);
        h.absorb(label);
        Self {
            scope_id: h.digest32(),
            max_scope_rank,
            forbidden_directions: Vec::new(),
        }
    }

    /// Attach a protected / forbidden linear direction `f in Z^d` that `span_Q(W)` must never span.
    pub fn with_forbidden_direction(mut self, dir: Vec<i64>) -> Self {
        self.forbidden_directions.push(dir);
        self
    }
}

/// Primitive exact `BigInt` row-echelon basis over `Q^d` (zero floating-point drift, zero overflow).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct EchelonBasis {
    dimension: usize,
    /// Sorted by `pivot_col` strictly ascending; `row[pivot_col] > 0` and `gcd(row) == 1`.
    pivots: Vec<(usize, Vec<BigInt>)>,
}

impl EchelonBasis {
    fn new(dimension: usize) -> Self {
        Self {
            dimension,
            pivots: Vec::new(),
        }
    }

    fn rank(&self) -> usize {
        self.pivots.len()
    }

    /// Reduce `vec_i64` against existing pivot rows; returns `None` iff `vec_i64 in span_Q(self)`,
    /// or `Some((new_pivot_col, normalized_row))` otherwise.
    fn reduce_candidate(&self, vec_i64: &[i64]) -> Option<(usize, Vec<BigInt>)> {
        let mut cur: Vec<BigInt> = vec_i64.iter().map(|&v| BigInt::from(v)).collect();
        normalize_primitive_row(&mut cur);
        for (piv_col, piv_row) in &self.pivots {
            if !cur[*piv_col].is_zero() {
                let g = cur[*piv_col].gcd(&piv_row[*piv_col]);
                let mul_cur = &piv_row[*piv_col] / &g;
                let mul_piv = &cur[*piv_col] / &g;
                for c in 0..self.dimension {
                    cur[c] = &cur[c] * &mul_cur - &piv_row[c] * &mul_piv;
                }
                normalize_primitive_row(&mut cur);
            }
        }
        let first_nz = cur.iter().position(|x| !x.is_zero())?;
        if cur[first_nz].is_negative() {
            for x in &mut cur {
                *x = -x.clone();
            }
        }
        Some((first_nz, cur))
    }

    fn contains_in_span(&self, vec_i64: &[i64]) -> bool {
        self.reduce_candidate(vec_i64).is_none()
    }

    fn insert_reduced(&mut self, piv_col: usize, row: Vec<BigInt>) {
        let pos = self
            .pivots
            .binary_search_by_key(&piv_col, |(c, _)| *c)
            .expect_err("reduced pivot column must be fresh");
        self.pivots.insert(pos, (piv_col, row));
    }
}

fn normalize_primitive_row(row: &mut [BigInt]) {
    let mut g = BigInt::zero();
    for x in row.iter() {
        if !x.is_zero() {
            g = if g.is_zero() { x.abs() } else { g.gcd(x) };
            if g == BigInt::from(1u8) {
                return;
            }
        }
    }
    if g > BigInt::from(1u8) {
        for x in row.iter_mut() {
            if !x.is_zero() {
                *x /= &g;
            }
        }
    }
}

/// Stateful linear-algebraic subspace guard preventing functional key queries `W` from reaching a
/// disallowed rank or spanning protected sensitive directions of `x`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuerySubspaceGuard {
    dimension: usize,
    max_global_rank: usize,
    global_basis: EchelonBasis,
    scope_bases: BTreeMap<[u8; 32], EchelonBasis>,
    issued_count: usize,
}

impl QuerySubspaceGuard {
    /// Construct a fresh subspace guard for dimension `d` with hard global ceiling `max_global_rank < d`.
    pub fn new(dimension: usize, max_global_rank: usize) -> Result<Self, IpfeError> {
        if dimension < 2 || max_global_rank == 0 || max_global_rank >= dimension {
            return Err(IpfeError::InvalidParameters);
        }
        Ok(Self {
            dimension,
            max_global_rank,
            global_basis: EchelonBasis::new(dimension),
            scope_bases: BTreeMap::new(),
            issued_count: 0,
        })
    }

    /// Current global subspace rank `dim(span_Q(W_all))`.
    pub fn global_rank(&self) -> usize {
        self.global_basis.rank()
    }

    /// Maximum permitted global subspace rank (`< dimension`).
    pub fn max_global_rank(&self) -> usize {
        self.max_global_rank
    }

    /// Total number of admitted functional key derivations.
    pub fn issued_count(&self) -> usize {
        self.issued_count
    }

    /// Current subspace rank `dim(span_Q(W_scope))` within `scope_id`.
    pub fn scope_rank(&self, scope_id: &[u8; 32]) -> usize {
        self.scope_bases.get(scope_id).map_or(0, EchelonBasis::rank)
    }

    /// True iff `vec_i64` already lies in the global issued query subspace `span_Q(W_all)`.
    pub fn is_in_global_span(&self, vec_i64: &[i64]) -> Result<bool, IpfeError> {
        if vec_i64.len() != self.dimension {
            return Err(IpfeError::DimensionMismatch {
                expected: self.dimension,
                got: vec_i64.len(),
            });
        }
        Ok(self.global_basis.contains_in_span(vec_i64))
    }

    /// Validate and atomically record query `w` under `policy_scope`, rejecting if rank limits or
    /// protected directions would be violated.
    pub fn check_and_record(
        &mut self,
        w: &[i64],
        policy_scope: &IpfePolicyScope,
    ) -> Result<(), IpfeError> {
        if w.len() != self.dimension {
            return Err(IpfeError::DimensionMismatch {
                expected: self.dimension,
                got: w.len(),
            });
        }
        if policy_scope.max_scope_rank == 0 || policy_scope.max_scope_rank > self.max_global_rank {
            return Err(IpfeError::InvalidParameters);
        }
        if w.iter().all(|&c| c == 0) {
            return Err(IpfeError::ZeroQueryVector);
        }
        for f in &policy_scope.forbidden_directions {
            if f.len() != self.dimension {
                return Err(IpfeError::DimensionMismatch {
                    expected: self.dimension,
                    got: f.len(),
                });
            }
            if f.iter().all(|&c| c == 0) {
                return Err(IpfeError::InvalidParameters);
            }
        }

        let global_red = self.global_basis.reduce_candidate(w);
        if global_red.is_some() && self.global_basis.rank() + 1 > self.max_global_rank {
            return Err(IpfeError::SubspaceRankExceeded {
                current_rank: self.global_basis.rank(),
                max_rank: self.max_global_rank,
            });
        }

        let cur_scope_basis = self
            .scope_bases
            .get(&policy_scope.scope_id)
            .cloned()
            .unwrap_or_else(|| EchelonBasis::new(self.dimension));
        let scope_red = cur_scope_basis.reduce_candidate(w);
        if scope_red.is_some() && cur_scope_basis.rank() + 1 > policy_scope.max_scope_rank {
            return Err(IpfeError::SubspaceRankExceeded {
                current_rank: cur_scope_basis.rank(),
                max_rank: policy_scope.max_scope_rank,
            });
        }

        // Trial-update bases to test whether any forbidden direction falls into `span_Q(W union {w})`.
        let mut next_global = self.global_basis.clone();
        if let Some((piv, row)) = global_red {
            next_global.insert_reduced(piv, row);
        }
        let mut next_scope = cur_scope_basis;
        if let Some((piv, row)) = scope_red {
            next_scope.insert_reduced(piv, row);
        }
        for f in &policy_scope.forbidden_directions {
            if next_scope.contains_in_span(f) || next_global.contains_in_span(f) {
                return Err(IpfeError::ProtectedSubspaceLeakage);
            }
        }

        self.global_basis = next_global;
        self.scope_bases.insert(policy_scope.scope_id, next_scope);
        self.issued_count += 1;
        Ok(())
    }
}

/// Master public key `mpk` for `0`-round `RLWE-IPFE` encryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IpfeMasterPublicKey {
    pub params: IpfeParams,
    pub crs_seed: [u8; 32],
    pub params_digest: [u8; 32],
    /// Pre-expanded NTT matrix `A in R_q^{k x k}` (row-major).
    a_ntt: Vec<Ring71Ntt>,
    /// Public Module-LWE columns `b_i = A^T * s_i + e_{p, i} in R_q^k` (`d * k` elements, column-major by `i`).
    pub b_cols: Vec<Ring71Coeff>,
}

/// Master secret key `msk` paired with an inline thread-safe [`QuerySubspaceGuard`]
/// (secret columns redacted in `Debug` and zeroized on `Drop`).
pub struct IpfeMasterKey {
    pub params: IpfeParams,
    pub crs_seed: [u8; 32],
    pub params_digest: [u8; 32],
    /// Secret short columns `s_i in [-eta_secret, eta_secret]^{70 * k}` (`d * k` ring elements).
    s_cols: Vec<Ring71Coeff>,
    guard: Mutex<QuerySubspaceGuard>,
}

impl fmt::Debug for IpfeMasterKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IpfeMasterKey")
            .field("params", &self.params)
            .field("crs_seed", &self.crs_seed)
            .field("params_digest", &self.params_digest)
            .field("s_cols", &"<redacted>")
            .finish()
    }
}

impl Drop for IpfeMasterKey {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s_cols);
    }
}

/// Compact `0`-round `RLWE-IPFE` ciphertext encrypting `x in [-B_x, B_x]^d`.
///
/// Note: ALS16 linear `RLWE-IPFE` is an IND-CPA linear functional encryption primitive; parameter
/// fields (`dimension`, `bound_x`, `bound_w`, `encoding_delta`, `noise_bound`) are cryptographically
/// verified against `params_digest` during [`eval_inner_product`], while callers requiring
/// chosen-ciphertext non-malleability on `v_i` should authenticate ciphertexts externally.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IpfeCiphertext {
    pub params_digest: [u8; 32],
    pub dimension: usize,
    pub bound_x: i64,
    pub bound_w: i64,
    pub encoding_delta: u64,
    pub noise_bound: u64,
    /// Module-LWE header `u = A * r + e_u in R_q^k` (`k` ring elements).
    pub u: Vec<Ring71Coeff>,
    /// `d` smudged scalar payload carriers `v_i = (<b_i, r>)_0 + e_{v, i} + Delta * x_i (mod p61)`.
    pub v: Vec<Fp>,
}

/// Restricted functional secret key `sk_w` authorizing evaluation of `<w, x>` and nothing orthogonal
/// (`sk_w` secret redacted in `Debug` and zeroized on `Drop`).
#[derive(Clone, PartialEq, Eq)]
pub struct IpfeFunctionalKey {
    pub params: IpfeParams,
    pub crs_seed: [u8; 32],
    pub params_digest: [u8; 32],
    pub scope_id: [u8; 32],
    pub max_key_norm: u64,
    /// Bound query weights `w in [-B_w, B_w]^d`.
    pub w: Vec<i64>,
    /// Linear functional secret `sk_w = sum_{i < d} w_i * s_i in R^k`.
    pub sk_w: Vec<Ring71Coeff>,
}

impl fmt::Debug for IpfeFunctionalKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IpfeFunctionalKey")
            .field("params", &self.params)
            .field("params_digest", &self.params_digest)
            .field("scope_id", &self.scope_id)
            .field("max_key_norm", &self.max_key_norm)
            .field("w", &self.w)
            .field("sk_w", &"<redacted>")
            .finish()
    }
}

impl Drop for IpfeFunctionalKey {
    fn drop(&mut self) {
        zeroize_rings(&mut self.sk_w);
    }
}

impl IpfeMasterKey {
    /// Generate `(mpk, msk)` using operating-system CSPRNG (`/dev/urandom` via [`XofRng::from_os`])
    /// and [`IpfeParams::default`] (`Standard128`, `d = 256`).
    pub fn keygen_default() -> Result<(IpfeMasterPublicKey, Self), IpfeError> {
        Self::keygen(IpfeParams::default())
    }

    /// Generate `(mpk, msk)` for `params` using operating-system CSPRNG (`/dev/urandom`).
    pub fn keygen(params: IpfeParams) -> Result<(IpfeMasterPublicKey, Self), IpfeError> {
        let mut rng = XofRng::from_os().map_err(|_| IpfeError::Entropy)?;
        Self::keygen_with_rng(params, &mut rng)
    }

    /// Deterministic-RNG entrypoint for [`Self::keygen`] (used internally and for reproducible KATs).
    pub fn keygen_with_rng(
        params: IpfeParams,
        rng: &mut XofRng,
    ) -> Result<(IpfeMasterPublicKey, Self), IpfeError> {
        params.validate()?;
        let k = params.module_rank();
        let d = params.dimension;
        let mut crs_seed = [0u8; 32];
        rng.fill(&mut crs_seed);
        let params_digest = params.binding_digest(&crs_seed);

        let a_coeff = expand_ipfe_crs_matrix(&crs_seed, k);
        let a_ntt: Vec<Ring71Ntt> = a_coeff.iter().map(Ring71Coeff::to_ntt).collect();
        // Precompute `A^T` in NTT form (`a_t_ntt[r * k + c] = a_ntt[c * k + r]`).
        let mut a_t_ntt = Vec::with_capacity(k * k);
        for r in 0..k {
            for c in 0..k {
                a_t_ntt.push(a_ntt[c * k + r]);
            }
        }

        let s_cols = sample_bounded_rings(rng, d * k, params.eta_secret);
        let mut e_cols = sample_bounded_rings(rng, d * k, params.eta_secret);
        let b_chunks: Vec<Vec<Ring71Coeff>> = dsig_field::par::map_range(d, 8, |i| {
            let s_slice = &s_cols[i * k..(i + 1) * k];
            let e_slice = &e_cols[i * k..(i + 1) * k];
            mul_matrix_vec_plus_e(&a_t_ntt, k, k, s_slice, e_slice)
        });
        zeroize_rings(&mut e_cols);
        let mut b_cols = Vec::with_capacity(d * k);
        for chunk in b_chunks {
            b_cols.extend_from_slice(&chunk);
        }

        let guard = QuerySubspaceGuard::new(d, params.max_subspace_rank)?;
        let mpk = IpfeMasterPublicKey {
            params,
            crs_seed,
            params_digest,
            a_ntt,
            b_cols,
        };
        let msk = Self {
            params,
            crs_seed,
            params_digest,
            s_cols,
            guard: Mutex::new(guard),
        };
        Ok((mpk, msk))
    }

    /// Snapshot the current [`QuerySubspaceGuard`] state for audit / inspection.
    pub fn snapshot_guard(&self) -> Result<QuerySubspaceGuard, IpfeError> {
        self.guard
            .lock()
            .map(|g| g.clone())
            .map_err(|_| IpfeError::GuardPoisoned)
    }
}

/// Encrypt bounded integer vector `x in [-B_x, B_x]^d` in **0 rounds** using OS CSPRNG (`/dev/urandom`).
pub fn encrypt(mpk: &IpfeMasterPublicKey, x: &[i64]) -> Result<IpfeCiphertext, IpfeError> {
    let mut rng = XofRng::from_os().map_err(|_| IpfeError::Entropy)?;
    encrypt_with_rng(mpk, x, &mut rng)
}

/// Deterministic-RNG entrypoint for [`encrypt`].
pub fn encrypt_with_rng(
    mpk: &IpfeMasterPublicKey,
    x: &[i64],
    rng: &mut XofRng,
) -> Result<IpfeCiphertext, IpfeError> {
    mpk.params.validate()?;
    let d = mpk.params.dimension;
    let k = mpk.params.module_rank();
    if x.len() != d {
        return Err(IpfeError::DimensionMismatch {
            expected: d,
            got: x.len(),
        });
    }
    for &xi in x {
        if xi.unsigned_abs() > (mpk.params.bound_x as u64) {
            return Err(IpfeError::NormBoundExceeded {
                limit: mpk.params.bound_x,
                got: xi,
            });
        }
    }

    let mut r_vec = sample_bounded_rings(rng, k, mpk.params.eta_encrypt);
    let mut e_u = sample_bounded_rings(rng, k, mpk.params.eta_encrypt);
    let u = mul_matrix_vec_plus_e(&mpk.a_ntt, k, k, &r_vec, &e_u);
    zeroize_rings(&mut e_u);

    let delta_u64 = mpk.params.encoding_step_delta() as u64;
    let delta_fp = Fp::new(delta_u64);
    let mut v = Vec::with_capacity(d);
    for (i, &xi) in x.iter().enumerate() {
        let b_i = &mpk.b_cols[i * k..(i + 1) * k];
        let br0 = dot71_coeff0(b_i, &r_vec);
        let e_vi = sample_bounded_scalar(rng, mpk.params.smudging_bound);
        let msg_term = delta_fp * fp_from_signed(xi);
        v.push(br0 + fp_from_signed(e_vi) + msg_term);
    }
    zeroize_rings(&mut r_vec);

    Ok(IpfeCiphertext {
        params_digest: mpk.params_digest,
        dimension: d,
        bound_x: mpk.params.bound_x,
        bound_w: mpk.params.bound_w,
        encoding_delta: delta_u64,
        noise_bound: mpk.params.noise_bound() as u64,
        u,
        v,
    })
}

/// Derive a restricted functional secret key `sk_w` for `w in [-B_w, B_w]^d`, enforcing `||w||_inf <= B_w`
/// and atomically checking/recording `w` inside `msk`'s [`QuerySubspaceGuard`].
pub fn derive_functional_key(
    msk: &IpfeMasterKey,
    w: &[i64],
    policy_scope: &IpfePolicyScope,
) -> Result<IpfeFunctionalKey, IpfeError> {
    msk.params.validate()?;
    let d = msk.params.dimension;
    let k = msk.params.module_rank();
    if w.len() != d {
        return Err(IpfeError::DimensionMismatch {
            expected: d,
            got: w.len(),
        });
    }
    for &wi in w {
        if wi.unsigned_abs() > (msk.params.bound_w as u64) {
            return Err(IpfeError::NormBoundExceeded {
                limit: msk.params.bound_w,
                got: wi,
            });
        }
    }

    {
        let mut guard = msk.guard.lock().map_err(|_| IpfeError::GuardPoisoned)?;
        guard.check_and_record(w, policy_scope)?;
    }

    let mut sk_w = vec![Ring71Coeff::ZERO; k];
    for (i, &wi) in w.iter().enumerate() {
        if wi == 0 {
            continue;
        }
        let wi_fp = fp_from_signed(wi);
        let s_i = &msk.s_cols[i * k..(i + 1) * k];
        for r in 0..k {
            for c in 0..DEG71 {
                sk_w[r].0[c] += s_i[r].0[c] * wi_fp;
            }
        }
    }

    Ok(IpfeFunctionalKey {
        params: msk.params,
        crs_seed: msk.crs_seed,
        params_digest: msk.params_digest,
        scope_id: policy_scope.scope_id,
        max_key_norm: msk.params.max_functional_key_norm() as u64,
        w: w.to_vec(),
        sk_w,
    })
}

/// Evaluate `<w, x>` non-interactively in **0 rounds** from `(ct, sk_w)` via exact grid rounding.
pub fn eval_inner_product(
    ct: &IpfeCiphertext,
    sk_w: &IpfeFunctionalKey,
) -> Result<i64, IpfeError> {
    sk_w.params.validate()?;
    let expected_digest = sk_w.params.binding_digest(&sk_w.crs_seed);
    if ct.params_digest != expected_digest
        || sk_w.params_digest != expected_digest
        || ct.dimension != sk_w.params.dimension
        || ct.bound_x != sk_w.params.bound_x
        || ct.bound_w != sk_w.params.bound_w
        || ct.encoding_delta != (sk_w.params.encoding_step_delta() as u64)
        || ct.noise_bound != (sk_w.params.noise_bound() as u64)
        || sk_w.max_key_norm != (sk_w.params.max_functional_key_norm() as u64)
    {
        return Err(IpfeError::ParamsMismatch);
    }
    if ct.v.len() != ct.dimension || sk_w.w.len() != ct.dimension {
        return Err(IpfeError::DimensionMismatch {
            expected: ct.dimension,
            got: sk_w.w.len(),
        });
    }
    if ct.u.len() != sk_w.params.module_rank() || ct.u.len() != sk_w.sk_w.len() || ct.encoding_delta < 2 {
        return Err(IpfeError::InvalidParameters);
    }
    for &wi in &sk_w.w {
        if wi.unsigned_abs() > (ct.bound_w as u64) {
            return Err(IpfeError::NormBoundExceeded {
                limit: ct.bound_w,
                got: wi,
            });
        }
    }
    if sk_w.sk_w.iter().any(|r| r.norm_inf() > sk_w.max_key_norm) {
        return Err(IpfeError::DecryptionOutOfRange);
    }

    let mut wv_acc = Fp::ZERO;
    for (&wi, &vi) in sk_w.w.iter().zip(ct.v.iter()) {
        if wi != 0 {
            wv_acc += fp_from_signed(wi) * vi;
        }
    }
    let sku0 = dot71_coeff0(&sk_w.sk_w, &ct.u);
    let noisy_centered = centered_fp(wv_acc - sku0) as i128;
    let delta = ct.encoding_delta as i128;

    // Nearest integer grid rounding `((2 * noisy + delta).div_euclid(2 * delta))`.
    let decoded = (2 * noisy_centered + delta).div_euclid(2 * delta);
    let residual = (noisy_centered - decoded * delta).unsigned_abs();
    let k_max = (ct.dimension as i128) * (ct.bound_x as i128) * (ct.bound_w as i128);
    if residual > (ct.noise_bound as u128) || 2 * residual >= (delta as u128) || decoded.abs() > k_max {
        return Err(IpfeError::DecryptionOutOfRange);
    }
    i64::try_from(decoded).map_err(|_| IpfeError::DecryptionOutOfRange)
}

/// Quantize a floating-point vector into a bounded integer embedding in `[-scale, scale]^d` by
/// unit-`l_2` normalization (`cosine(a, b) * scale^2 ~= <q(a), q(b)>`).
pub fn quantize_unit_embedding_i64(vec_f64: &[f64], scale: i64) -> Result<Vec<i64>, IpfeError> {
    if vec_f64.len() < 2 || scale <= 0 {
        return Err(IpfeError::InvalidParameters);
    }
    let norm_sq: f64 = vec_f64.iter().map(|&v| v * v).sum();
    if !norm_sq.is_finite() || norm_sq <= 0.0 {
        return Err(IpfeError::InvalidParameters);
    }
    let inv_norm = 1.0 / norm_sq.sqrt();
    let s = scale as f64;
    Ok(vec_f64
        .iter()
        .map(|&v| {
            let q = (v * inv_norm * s).round();
            (q as i64).clamp(-scale, scale)
        })
        .collect())
}

fn expand_ipfe_crs_matrix(crs_seed: &[u8; 32], k: usize) -> Vec<Ring71Coeff> {
    let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
    xof.absorb(b"DRG/RLWE-IPFE/CRS-A/v1");
    xof.absorb(crs_seed);
    xof.absorb_u32(k as u32);
    (0..(k * k))
        .map(|_| Ring71Coeff(core::array::from_fn(|_| xof.squeeze_fp())))
        .collect()
}

fn sample_bounded_scalar(rng: &mut XofRng, bound: i64) -> i64 {
    debug_assert!(bound >= 0);
    let span = (2 * (bound as u64)) + 1;
    let limit = u64::MAX - (u64::MAX % span);
    let r = loop {
        let v = rng.next_u64();
        if v < limit {
            break v % span;
        }
    };
    (r as i64) - bound
}

fn sample_bounded_rings(rng: &mut XofRng, count: usize, bound: i64) -> Vec<Ring71Coeff> {
    debug_assert!(bound >= 0);
    let span = (2 * (bound as u64)) + 1;
    let limit = u64::MAX - (u64::MAX % span);
    (0..count)
        .map(|_| {
            let coeffs: [Fp; DEG71] = core::array::from_fn(|_| {
                let r = loop {
                    let v = rng.next_u64();
                    if v < limit {
                        break v % span;
                    }
                };
                fp_from_signed((r as i64) - bound)
            });
            Ring71Coeff(coeffs)
        })
        .collect()
}

fn mul_matrix_vec_plus_e(
    m_ntt: &[Ring71Ntt],
    rows: usize,
    cols: usize,
    x: &[Ring71Coeff],
    e: &[Ring71Coeff],
) -> Vec<Ring71Coeff> {
    debug_assert_eq!(m_ntt.len(), rows * cols);
    debug_assert_eq!(x.len(), cols);
    debug_assert_eq!(e.len(), rows);
    let x_ntt: Vec<Ring71Ntt> = x.iter().map(Ring71Coeff::to_ntt).collect();
    let mut out = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut acc = Ring71Acc::ZERO;
        for c in 0..cols {
            acc.add_assign(&m_ntt[r * cols + c].mul(&x_ntt[c]));
        }
        out.push(acc.reduce().add(&e[r]));
    }
    out
}

/// Direct coefficient-0 evaluator `(<a, b>)_0 in F_{p61}` over `Ring71` (`Phi_71(X)`), avoiding
/// inverse CRT NTTs on every ciphertext coordinate (`35 * P^2 < 2^128` per chunk -> zero overflow).
fn dot71_coeff0(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Fp {
    debug_assert_eq!(a.len(), b.len());
    const MID: usize = 36;
    let mut total = Fp::ZERO;
    for (ai, bi) in a.iter().zip(b.iter()) {
        let mut pos_lo = (ai.0[0].value() as u128) * (bi.0[0].value() as u128);
        for j in 2..MID {
            pos_lo += (ai.0[j].value() as u128) * (bi.0[71 - j].value() as u128);
        }
        let mut pos_hi = 0u128;
        for j in MID..DEG71 {
            pos_hi += (ai.0[j].value() as u128) * (bi.0[71 - j].value() as u128);
        }

        let mut neg_lo = 0u128;
        for j in 1..MID {
            neg_lo += (ai.0[j].value() as u128) * (bi.0[70 - j].value() as u128);
        }
        let mut neg_hi = 0u128;
        for j in MID..DEG71 {
            neg_hi += (ai.0[j].value() as u128) * (bi.0[70 - j].value() as u128);
        }

        let h0 = Fp::from_u128(pos_lo) + Fp::from_u128(pos_hi);
        let h70 = Fp::from_u128(neg_lo) + Fp::from_u128(neg_hi);
        total += h0 - h70;
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_lattice_pcs::ring71::dot71;

    #[test]
    fn dot71_coeff0_matches_full_ntt_and_max_limb_extremes() {
        let mut rng = XofRng::from_seed([0x41; 32]);
        for len in [1usize, 4, 8] {
            let a: Vec<Ring71Coeff> = (0..len)
                .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())))
                .collect();
            let b: Vec<Ring71Coeff> = (0..len)
                .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())))
                .collect();
            let a_ntt: Vec<Ring71Ntt> = a.iter().map(Ring71Coeff::to_ntt).collect();
            let b_ntt: Vec<Ring71Ntt> = b.iter().map(Ring71Coeff::to_ntt).collect();
            assert_eq!(dot71_coeff0(&a, &b), dot71(&a_ntt, &b_ntt).0[0]);
        }
        // Extreme all-(P - 1) limbs must never overflow u128 accumulators.
        let max_ring = Ring71Coeff([Fp::new(P - 1); DEG71]);
        let a_max = vec![max_ring; 8];
        let a_max_ntt: Vec<Ring71Ntt> = a_max.iter().map(Ring71Coeff::to_ntt).collect();
        assert_eq!(
            dot71_coeff0(&a_max, &a_max),
            dot71(&a_max_ntt, &a_max_ntt).0[0]
        );
    }

    #[test]
    fn rlwe_ipfe_zero_round_recall_d256_and_d1024_os_csprng() {
        // Default OS CSPRNG flow at d = 256 (cosine / dot-product recall).
        let (mpk256, msk256) = IpfeMasterKey::keygen_default().expect("OS keygen d=256");
        let raw_emb: Vec<f64> = (0..256).map(|i| ((i as f64) * 0.13).sin()).collect();
        let raw_q1: Vec<f64> = (0..256).map(|i| ((i as f64) * 0.13).sin()).collect();
        let raw_q2: Vec<f64> = (0..256).map(|i| ((i as f64) * 0.37).cos()).collect();
        let x256 = quantize_unit_embedding_i64(&raw_emb, 128).expect("quantize x");
        let w1 = quantize_unit_embedding_i64(&raw_q1, 128).expect("quantize w1");
        let w2 = quantize_unit_embedding_i64(&raw_q2, 128).expect("quantize w2");

        let ct256 = encrypt(&mpk256, &x256).expect("OS encrypt d=256");
        let scope = IpfePolicyScope::new(b"memory-recall-v1", 8);
        let sk_w1 = derive_functional_key(&msk256, &w1, &scope).expect("sk_w1");
        let sk_w2 = derive_functional_key(&msk256, &w2, &scope).expect("sk_w2");

        let want1: i64 = w1.iter().zip(&x256).map(|(a, b)| a * b).sum();
        let want2: i64 = w2.iter().zip(&x256).map(|(a, b)| a * b).sum();
        let got1 = eval_inner_product(&ct256, &sk_w1).expect("eval 1");
        let got2 = eval_inner_product(&ct256, &sk_w2).expect("eval 2");
        assert_eq!(got1, want1);
        assert_eq!(got2, want2);
        assert!(got1 > got2, "aligned cosine recall score must exceed unrelated query");

        // High-dimensional d = 1024 Standard128 profile including negative boundaries [-128, 128].
        let params1024 = IpfeParams::standard128(1024, 128, 128, 128).expect("params d=1024");
        let mut rng = XofRng::from_seed([0x77; 32]);
        let (mpk1024, msk1024) = IpfeMasterKey::keygen_with_rng(params1024, &mut rng).expect("kg");
        let x1024: Vec<i64> = (0..1024)
            .map(|i| ((i as i64 * 37) % 257) - 128)
            .collect();
        let w1024: Vec<i64> = (0..1024)
            .map(|i| 128 - ((i as i64 * 53) % 257))
            .collect();
        let ct1024 = encrypt_with_rng(&mpk1024, &x1024, &mut rng).expect("enc 1024");
        let scope1024 = IpfePolicyScope::new(b"rag-1024", 16);
        let sk1024 = derive_functional_key(&msk1024, &w1024, &scope1024).expect("sk 1024");
        let want1024: i64 = w1024.iter().zip(&x1024).map(|(a, b)| a * b).sum();
        assert_eq!(eval_inner_product(&ct1024, &sk1024).expect("eval 1024"), want1024);
    }

    #[test]
    fn subspace_guard_blocks_rank_exhaustion_linear_combo_leak_and_tampering() {
        let params = IpfeParams::everyday80(8, 64, 64, 3).expect("d=8, max_rank=3");
        let (mpk, msk) = IpfeMasterKey::keygen(params).expect("keygen");
        let x = vec![42, -17, 63, -64, 11, 0, -5, 29];
        let ct = encrypt(&mpk, &x).expect("encrypt");

        // Protect coordinate 0 (`e_0`) from ever being reconstructed via linear combinations!
        let mut e0 = vec![0i64; 8];
        e0[0] = 1;
        let scope = IpfePolicyScope::new(b"guarded-tenant", 3).with_forbidden_direction(e0.clone());

        // Direct query for `e_0` is immediately refused.
        assert_eq!(
            derive_functional_key(&msk, &e0, &scope),
            Err(IpfeError::ProtectedSubspaceLeakage)
        );

        // Two-step linear-combination attack: query `w_a = e_0 + e_1` (allowed: rank 1, `e_0` not
        // yet in span), then try `w_b = e_1` (which would put `e_0 = w_a - w_b` in span!).
        let mut w_a = vec![0i64; 8];
        w_a[0] = 1;
        w_a[1] = 1;
        let sk_a = derive_functional_key(&msk, &w_a, &scope).expect("e0 + e1 admitted");
        assert_eq!(eval_inner_product(&ct, &sk_a).expect("eval"), 42 - 17);

        let mut w_b = vec![0i64; 8];
        w_b[1] = 1;
        assert_eq!(
            derive_functional_key(&msk, &w_b, &scope),
            Err(IpfeError::ProtectedSubspaceLeakage)
        );

        // Re-issuing a linearly dependent vector `2 * w_a` inside `span(W)` does NOT consume rank!
        let w_dep: Vec<i64> = w_a.iter().map(|v| 2 * v).collect();
        let sk_dep = derive_functional_key(&msk, &w_dep, &scope).expect("dependent query");
        assert_eq!(eval_inner_product(&ct, &sk_dep).expect("eval"), 2 * (42 - 17));
        assert_eq!(msk.snapshot_guard().expect("guard").global_rank(), 1);

        // Fill remaining rank budget (2 more independent directions -> rank 3 == max_subspace_rank).
        let mut w_c = vec![0i64; 8];
        w_c[2] = 1;
        let mut w_d = vec![0i64; 8];
        w_d[3] = 1;
        derive_functional_key(&msk, &w_c, &scope).expect("rank 2");
        derive_functional_key(&msk, &w_d, &scope).expect("rank 3");

        // 4th independent direction MUST fail with SubspaceRankExceeded!
        let mut w_e = vec![0i64; 8];
        w_e[4] = 1;
        assert_eq!(
            derive_functional_key(&msk, &w_e, &scope),
            Err(IpfeError::SubspaceRankExceeded {
                current_rank: 3,
                max_rank: 3
            })
        );

        // Norm-bound & tamper checks.
        let mut w_big = vec![0i64; 8];
        w_big[5] = 65;
        assert_eq!(
            derive_functional_key(&msk, &w_big, &scope),
            Err(IpfeError::NormBoundExceeded { limit: 64, got: 65 })
        );

        let mut tampered_ct = ct.clone();
        tampered_ct.v[0] += Fp::new(ct.encoding_delta / 2);
        assert_eq!(
            eval_inner_product(&tampered_ct, &sk_a),
            Err(IpfeError::DecryptionOutOfRange)
        );

        let (_, other_msk) = IpfeMasterKey::keygen(params).expect("other keygen");
        let other_scope = IpfePolicyScope::new(b"other", 2);
        let other_sk = derive_functional_key(&other_msk, &w_c, &other_scope).expect("other sk");
        assert_eq!(eval_inner_product(&ct, &other_sk), Err(IpfeError::ParamsMismatch));

        // M15 regression: tampering with `encoding_delta`, `noise_bound`, or `bound_x` while keeping
        // `params_digest` unchanged MUST be rejected as `ParamsMismatch`.
        let mut bad_delta_ct = ct.clone();
        bad_delta_ct.encoding_delta += 1;
        assert_eq!(eval_inner_product(&bad_delta_ct, &sk_a), Err(IpfeError::ParamsMismatch));

        let mut bad_noise_ct = ct.clone();
        bad_noise_ct.noise_bound += 1;
        assert_eq!(eval_inner_product(&bad_noise_ct, &sk_a), Err(IpfeError::ParamsMismatch));

        let mut bad_bound_ct = ct;
        bad_bound_ct.bound_x += 1;
        assert_eq!(eval_inner_product(&bad_bound_ct, &sk_a), Err(IpfeError::ParamsMismatch));

        // M8 & C2 regression: Debug redaction and BKZ rejection of weak `eta = 2` parameters.
        assert!(format!("{msk:?}").contains("<redacted>"));
        assert!(format!("{sk_a:?}").contains("<redacted>"));
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let weak = IpfeParams {
                tier,
                eta_secret: 2,
                eta_encrypt: 2,
                ..IpfeParams::default()
            };
            assert_eq!(weak.validate(), Err(IpfeError::InvalidParameters));
            assert!(IpfeMasterKey::keygen(weak).is_err());
        }
    }
}
