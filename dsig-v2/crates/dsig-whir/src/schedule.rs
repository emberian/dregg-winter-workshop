//! The soundness calculator: from `(num_vars, folding factor, regime, target, zk)` to a WHIR
//! schedule (fold sizes, domains, code dimensions, queries, out-of-domain samples) together with
//! every round-by-round (RBR) error term, the QROM and classical levels at `2^64` queries, and
//! an upper bound on the proof size.
//!
//! Errors are carried as bits (`-log2 eps`) in `f64`; every logarithm that enters an error is
//! taken of an upper bound, and the field is credited with `log2 |E| >= 304.942`.
//!
//! # Proximity regimes
//!
//! For a Reed–Solomon code of rate `rho` on a domain of `n` points (dimension `D = rho n`):
//!
//! * [`Regime::UniqueDecoding`]: `delta = (1 - rho) / 2`, query error `(1 - delta)^q`, list size
//!   `1`, mutual correlated agreement error `n / |E|` ([BCIKS20] Theorem 1.4 as used by WHIR in
//!   the unique-decoding regime). No out-of-domain sample is needed for soundness.
//! * [`Regime::Johnson`]: `delta = 1 - sqrt(rho) - eta`, query error `(1 - delta)^q`, list size
//!   `1 / (2 eta sqrt(rho))`, correlated agreement error
//!   `(m + 1/2)^7 n^2 / (3 rho^(3/2) |E|)` with `m = max(ceil(sqrt(rho) / (2 eta)), 3)`
//!   ([BCIKS20] Theorem 1.5 shape, in its mutual form [BCGM25] Lemma 9.3). `eta` is optimised per
//!   round. With `|E| ~ 2^305` and a QROM target that needs ~264 RBR bits, the `n^2` term makes
//!   this regime infeasible beyond domains of about `2^10` points; the calculator reports that
//!   rather than hiding it.
//! * [`Regime::ChaiFan`]: Chai and Fan (ePrint 2026/858) claim, for `delta` in
//!   `(delta_J, 1 - rho)`, `eps <= n R / |E| + (1 - delta / 2)^q` with the protocol unchanged.
//!   Since `delta < 1 - rho`, the per-query factor is `1 - delta/2 > (1 + rho) / 2`, which is
//!   exactly the unique-decoding factor; and `(1 + rho)/2 >= sqrt(rho)` (AM–GM) puts it above the
//!   Johnson factor too. The regime therefore never needs fewer queries than unique decoding at
//!   any rate. It is computed for comparison (with `delta = (1 - rho)(1 - 2^-8)` and `R` the total
//!   number of folded variables) and is never chosen by [`Schedule::cheapest_proven`].
//!
//! # WHIR round-by-round terms ([ACFY24], ePrint 2024/1586, Theorem 5.2)
//!
//! With `l` the list size and `err*` the correlated agreement error of the current code:
//! out-of-domain sampling `l^2/2 (D/|E|)^s`; claim combination `l (c + s) / |E|`; every
//! sumcheck/fold variable `3 l / |E| + err*`; shift queries `(1 - delta)^t + l' (t + s' + 1)/|E|`
//! (the second part is the combination of the new constraints); final queries `(1 - delta)^t`.
//! In zero-knowledge mode one extra round, the mask line `g = Fold(f_0) + beta R` (see
//! [`crate::zk`]), costs `err*(L_0^(2^k)) + (l + 1) / |E|`: a correlated agreement on the line
//! plus one root per list pair of the linear equation in `beta`.
//!
//! # QROM envelope ([CDHZ25] Theorems 6.10, 8.3, 11.3, as instantiated by the donor zk-Hem v2)
//!
//! `eps_QROM(t) <= 2^0.023 (320 (t + k + 1)(t + k) eps_RBR + 6380 t^3 / 2^400)` for 400-bit digests,
//! `k < 2^9` challenge rounds, `q_V + k <= 2^15` verifier queries, Merkle depth `<= 28` and
//! `t >= 2^24`. The `2^0.023` slack absorbs the lower-order terms, the largest of which is
//! `4 (t + k + 1) k / |E|`; over our field that is `< 2^-230` at `t = 2^64`, still far below
//! `0.016 * 2^-128`, so the donor's constants carry over unchanged to `|E| = 2^304.94`. A QROM
//! level of 128 bits at `t = 2^64` needs `eps_RBR <= 2^-264.35`.

use dsig_field::ext5::EXT_MILLIBITS;

/// A lower bound on `log2 (|E| - 1)`.
pub const FIELD_BITS: f64 = (EXT_MILLIBITS - 1) as f64 / 1000.0;
/// Merkle digest length in bits (`50`-byte `TurboSHAKE256` Merkle trees).
pub const DIGEST_BITS: f64 = 400.0;
/// `log2 320` rounded up.
pub const QROM_RBR_CONST: f64 = 8.322;
/// `log2 6380` rounded up.
pub const QROM_MERKLE_CONST: f64 = 12.640;
/// Multiplicative slack of the envelope, in bits.
pub const QROM_ROUND_SLACK: f64 = 0.023;
/// `log2` of the adversary's query budget at which levels are reported.
pub const LOG_QUERY_BUDGET: f64 = 64.0;
/// Most evaluation claims one opening may batch (enters the combination term).
pub const MAX_CLAIMS: usize = 1 << 16;
/// Out-of-domain samples of the committed oracle in zero-knowledge mode (see [`crate::zk`]).
pub const ZK_OOD: usize = 2;
/// Largest initial rate accepted in zero-knowledge mode before the domain is doubled.
pub const ZK_MAX_RATE: f64 = 9.0 / 16.0;
/// Variables of the final polynomial, sent in the clear.
pub const FINAL_VARS: usize = 6;
/// Default folding factor.
pub const DEFAULT_FOLD: usize = 4;
/// Default proof-of-work grinding bits for shipped plans (`< 3 ms` with multi-way SIMD Keccak).
pub const DEFAULT_GRIND_BITS: usize = 16;
/// Default security target: QROM bits at `2^64` queries.
pub const DEFAULT_TARGET_BITS: f64 = 128.0;
/// Bytes of a Merkle digest (`50`-byte `400`-bit `TurboSHAKE256`), salt, tree nonce and extension element on the wire.
pub const DIGEST_BYTES: usize = 50;
pub const SALT_BYTES: usize = 32;
pub const EXT_BYTES: usize = 40;

/// A proximity regime (see the module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Regime {
    UniqueDecoding,
    Johnson,
    /// Linear-`n` mutual correlated agreement up to Johnson: Dao–Kominers–Thaler
    /// (`ePrint 2026/2056`, Theorem 5.12 of its September 2026 version and Theorem 4.4 of that of
    /// 2 November 2026, extending `[BCHKS25]` STOC 2026; formalized in ArkLib as
    /// `ReedSolomon.mcaError_affineLine_johnson_le`, at the revision that `lean-proximity` pins;
    /// `johnson_lineMCA_probability` at `a5aa267`):
    /// `err* <= (8/3) * n * (m + 1/2)^3 / (rho_- * |E|)`, `rho_- = (dim - 1) / n`,
    /// `m = max(ceil(sqrt(rho_-) / (2 eta_0)), 3)` at agreement `sqrt(rho_-) + eta_0`.
    JohnsonLinear,
    ChaiFan,
}

impl Regime {
    pub const ALL: [Regime; 4] =
        [Regime::UniqueDecoding, Regime::Johnson, Regime::JohnsonLinear, Regime::ChaiFan];

    pub fn label(self) -> &'static str {
        match self {
            Regime::UniqueDecoding => "unique-decoding [BCIKS20 Thm 1.4]",
            Regime::Johnson => "Johnson [BCIKS20 Thm 1.5 / BCGM25 L9.3]",
            Regime::JohnsonLinear => "Johnson linear-n [DKT ePrint 2026/2056 Thm 5.12]",
            Regime::ChaiFan => "Chai-Fan threshold halving [ePrint 2026/858, cited]",
        }
    }

    /// Whether the regime's proximity bound is proved: `UniqueDecoding` and `Johnson` by
    /// refereed papers ([BCIKS20] Theorems 1.4 and 1.5), `JohnsonLinear` by a machine-checked proof
    /// in ArkLib. The WHIR soundness theorems here take the bound as a hypothesis (`CodeBounds`)
    /// (ArkLib `a5aa267`, `ReedSolomon.johnson_lineMCA_probability` with
    /// `johnsonE0_lt_closed`; axioms `propext`, `Classical.choice`, `Quot.sound`). `ChaiFan`
    /// (ePrint 2026/858) is a cited claim only.
    pub fn is_proven(self) -> bool {
        matches!(self, Regime::UniqueDecoding | Regime::Johnson | Regime::JohnsonLinear)
    }

    pub fn tag(self) -> u8 {
        match self {
            Regime::UniqueDecoding => 1,
            Regime::Johnson => 2,
            Regime::ChaiFan => 3,
            Regime::JohnsonLinear => 4,
        }
    }
}

/// What a round-by-round term bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TermKind {
    OutOfDomain,
    Combine,
    /// Sumcheck variable `j` (0-based) of the round.
    Fold(usize),
    MaskLine,
    Shift,
    Final,
    /// The challenge `xi` that adds the two round-0 claims of a [`PairSchedule`].
    Batch,
    /// The row challenge `r` of a lifted opening ([`crate::lift`]): the committed rows are
    /// replaced by their combination `sum_i r_i U_i`.
    Lift,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RbrTerm {
    pub round: usize,
    pub kind: TermKind,
    pub bits: f64,
}

/// One WHIR round: the oracle `f_i` on `L_i` (`2^log_domain` points, code dimension `dim`),
/// folded by `2^fold_vars`, queried `queries` times.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RoundSpec {
    pub fold_vars: usize,
    pub log_domain: usize,
    pub dim: usize,
    pub queries: usize,
    /// Out-of-domain samples of the next oracle (`0` in the last round).
    pub ood_next: usize,
    /// Largest rate of the codes met while folding this round.
    pub rate: f64,
    pub delta: f64,
    pub eta: f64,
    pub list: f64,
    pub per_query_bits: f64,
    /// Proof-of-work bits on this round's query challenge: the prover absorbs a nonce before the
    /// queries are squeezed and the squeeze must start with `grind_bits` zero bits (see
    /// [`Schedule::from_plan_grinding`]). `0` is no nonce.
    pub grind_bits: usize,
}

impl RoundSpec {
    pub(crate) fn folded_dim(&self) -> usize {
        ceil_div_pow2(self.dim, self.fold_vars)
    }

    /// Leaves (folding fibers) of this round's tree.
    pub fn fibers(&self) -> usize {
        1 << (self.log_domain - self.fold_vars)
    }
}

/// Calculator input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Config {
    pub num_vars: usize,
    pub fold: usize,
    pub regime: Regime,
    /// QROM bits at `2^64` queries.
    pub target_bits: f64,
    pub zk: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScheduleError {
    /// `num_vars` too small for the folding geometry or too large for the field's 2-adicity.
    Size,
    /// Folding factor outside `1..=8`.
    Fold,
    /// The regime cannot reach the target: some field-size term alone exceeds the budget.
    Infeasible { round: usize },
    /// The zero-knowledge blinding does not fit in any domain up to `2^6` times larger.
    Blinding,
    /// The schedule violates a hypothesis of the QROM envelope.
    QromHypotheses,
    /// Grinding bits outside `0..=MAX_GRIND_BITS`.
    Grinding,
}

/// The largest proof-of-work per round a schedule may ask for (the honest prover's expected work
/// is `2^grind_bits` transcript squeezes per round).
pub const MAX_GRIND_BITS: usize = 30;

#[derive(Clone, Debug, PartialEq)]
pub struct Schedule {
    pub config: Config,
    /// Variables of the committed polynomial: `num_vars + zk`.
    pub vars: usize,
    /// Uniform base-field coefficients appended in zero-knowledge mode.
    pub blind_cells: usize,
    /// Extension-field coefficients of the mask polynomial `R` (zero-knowledge mode).
    pub mask_dim: usize,
    pub ood0: usize,
    pub rounds: Vec<RoundSpec>,
    pub final_vars: usize,
    pub final_dim: usize,
    pub terms: Vec<RbrTerm>,
    pub required_rbr_bits: f64,
    pub rbr_bits: f64,
    pub qrom_bits: f64,
    pub classical_bits: f64,
    pub challenge_rounds: usize,
    pub proof_bytes_max: usize,
}

/// `-log2(2^-a + 2^-b)`.
pub fn sum_bits(a: f64, b: f64) -> f64 {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    if hi == f64::INFINITY {
        return lo;
    }
    lo - (1.0 + (lo - hi).exp2()).log2()
}

/// QROM soundness in bits at `2^log_t` queries for an RBR error of `2^-rbr` over `k` challenge
/// rounds and 400-bit (`50 B`) `TurboSHAKE256` Merkle trees (`[CDHZ25]` Thms 6.10, 8.3, 11.3):
/// `2^0.023 * (320 * (t + k + 1)(t + k) * eps_RBR + 6380 * t^3 / 2^400)`.
///
/// Includes the full quantum BHT Merkle collision term (`6380 * t^3 / 2^400 <= 2^-195.36` at
/// `t = 2^64`) directly inside the envelope.
pub fn qrom_bits(rbr: f64, k: usize, log_t: f64) -> f64 {
    // log2((t + k + 1)(t + k)) <= 2 log_t + (2k + 1) / (t ln 2), the excess far below f64 ulp;
    // it is added anyway as an explicit upper bound.
    let pair = 2.0 * log_t + (2.0 * k as f64 + 1.0) * (-log_t).exp2() * std::f64::consts::LOG2_E;
    let rbr_term = rbr - QROM_RBR_CONST - pair;
    let merkle_term = DIGEST_BITS - QROM_MERKLE_CONST - 3.0 * log_t;
    sum_bits(rbr_term, merkle_term) - QROM_ROUND_SLACK
}

/// Multi-target QROM second-preimage security in bits of 400-bit Merkle digests at `2^log_t`
/// queries: `t^2 / 2^400` -> `272.0` bits at `t = 2^64`.
pub fn qrom_merkle_preimage_bits(log_t: f64) -> f64 {
    DIGEST_BITS - 2.0 * log_t
}

/// Two-way Quantum Invertible Permutation Model (`QIPM`) sponge collision bound in bits (`-log2 p_col`)
/// for `TurboSHAKE256` with `DIGEST_BITS`-bit output (`d = 400`, `c = 512`, `b = 1600`), from
/// Carolan & Majenz (*Compressed Permutation Oracles Revisited*, `arXiv:2609.28469` /
/// `ePrint 2026/2135`, Theorem 5.5, Eq. 94, valid for `T <= 2^798`):
///
/// `p_col <= 32 * T^3 / 2^d + 128 * T^3 / 2^512 + 32768 * T^2 / 2^1600`, where `T = 2*q + 2*L`.
pub fn qipm_sponge_collision_bits(log_q: f64, verifier_blocks: usize) -> f64 {
    // log2(T) = log2(2 * (2^log_q + L)) = 1 + log_q + log2(1 + L * 2^-log_q).
    let log_big_t = 1.0 + log_q + (1.0 + (verifier_blocks as f64) * (-log_q).exp2()).log2();
    let term_digest = DIGEST_BITS - 5.0 - 3.0 * log_big_t; // 32 * T^3 / 2^d
    let term_cap = 512.0 - 7.0 - 3.0 * log_big_t; // 128 * T^3 / 2^512
    let term_perm = 1600.0 - 15.0 - 2.0 * log_big_t; // 32768 * T^2 / 2^1600
    sum_bits(term_digest, sum_bits(term_cap, term_perm))
}

/// Two-way QIPM sponge preimage bound in bits (`-log2 p_pre`) for `TurboSHAKE256` (`d = 400, c = 512, b = 1600`),
/// Carolan & Majenz `arXiv:2609.28469` Theorem 5.5, Eq. 95:
/// `p_pre <= 64 * T^2 / 2^d + 128 * T^3 / 2^512 + 32768 * T^2 / 2^1600` with `T = 2*q + 2*L`.
pub fn qipm_sponge_preimage_bits(log_q: f64, verifier_blocks: usize) -> f64 {
    let log_big_t = 1.0 + log_q + (1.0 + (verifier_blocks as f64) * (-log_q).exp2()).log2();
    let term_digest = DIGEST_BITS - 6.0 - 2.0 * log_big_t; // 64 * T^2 / 2^d
    let term_cap = 512.0 - 7.0 - 3.0 * log_big_t; // 128 * T^3 / 2^512
    let term_perm = 1600.0 - 15.0 - 2.0 * log_big_t; // 32768 * T^2 / 2^1600
    sum_bits(term_digest, sum_bits(term_cap, term_perm))
}

/// Combined QROM RBR + Carolan–Majenz QIPM sponge collision bound in bits over two-way
/// `Keccak-p[1600, 12]` queries (`T = 2*q + 2*L`) for 400-bit (`50 B`) digests.
pub fn qrom_cpo_bits(rbr: f64, k: usize, log_q: f64, verifier_blocks: usize) -> f64 {
    sum_bits(
        qrom_bits(rbr, k, log_q),
        qipm_sponge_collision_bits(log_q, verifier_blocks) - QROM_ROUND_SLACK,
    )
}

/// Classical (ROM) bits at `2^log_t` queries: `t eps_RBR + 4 t^2 / 2^400`.
pub fn classical_bits(rbr: f64, log_t: f64) -> f64 {
    sum_bits(rbr - log_t, DIGEST_BITS - 2.0 - 2.0 * log_t)
}

/// The smallest RBR level whose QROM level reaches `target` (bisection on [`qrom_bits`]).
pub fn required_rbr_bits(target: f64, k: usize, log_t: f64) -> f64 {
    let (mut lo, mut hi) = (0.0f64, 2.0 * FIELD_BITS);
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if qrom_bits(mid, k, log_t) >= target {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

/// Proximity parameters of one code.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Radius {
    pub delta: f64,
    pub eta: f64,
    pub per_query_bits: f64,
    pub list: f64,
    /// `-log2 err*` of the correlated agreement on a domain of `2^log_domain` points.
    pub mca_bits: f64,
}

/// The radius of `regime` at rate `rho` on `2^log_domain` points. `eta` is used by Johnson
/// only; `total_folds` by Chai–Fan only.
pub fn radius(regime: Regime, rho: f64, log_domain: usize, eta: f64, total_folds: usize) -> Radius {
    let n = log_domain as f64;
    match regime {
        Regime::UniqueDecoding => {
            let delta = (1.0 - rho) / 2.0;
            Radius { delta, eta: 0.0, per_query_bits: -(1.0 - delta).log2(), list: 1.0, mca_bits: FIELD_BITS - n }
        }
        Regime::Johnson | Regime::JohnsonLinear => {
            let s = rho.sqrt();
            let delta = 1.0 - s - eta;
            let log_err = if regime == Regime::Johnson {
                let m = ((s / (2.0 * eta)).ceil()).max(3.0);
                7.0 * (m + 0.5).log2() + 2.0 * n - 3f64.log2() - 1.5 * rho.log2()
            } else {
                // [DKT26] Theorem 5.12 is stated for degree `D = dim - 1`, `rho = (D + 1)/n`,
                // agreement `a = sqrt(rho_-) + eta_0` with `rho_- = D / n`, and bounds the line
                // exceptional set by `8 n t^3 / (3 rho_-)`, `t = max(ceil(sqrt(rho_-) / (2 eta_0)), 3) + 1/2`.
                // The agreement here is `a = sqrt(rho) + eta`.
                let rho_minus = rho - (-n).exp2();
                let s_minus = rho_minus.sqrt();
                let eta0 = s + eta - s_minus;
                let m = ((s_minus / (2.0 * eta0)).ceil()).max(3.0);
                (8.0f64 / 3.0).log2() + n + 3.0 * (m + 0.5).log2() - rho_minus.log2()
            };
            Radius {
                delta,
                eta,
                per_query_bits: -(s + eta).log2(),
                list: (1.0 / (2.0 * eta * s)).ceil(),
                mca_bits: FIELD_BITS - log_err,
            }
        }
        Regime::ChaiFan => {
            let delta = (1.0 - rho) * (1.0 - 1.0 / 256.0);
            Radius {
                delta,
                eta: 0.0,
                per_query_bits: -(1.0 - delta / 2.0).log2(),
                list: 1.0,
                mca_bits: FIELD_BITS - n - (total_folds.max(1) as f64).log2(),
            }
        }
    }
}

/// The smallest `t` with `sum_bits(t * per_query, field) >= target`, if any.
pub fn min_queries(per_query_bits: f64, field_bits: f64, target: f64) -> Option<usize> {
    min_queries_grinding(per_query_bits, field_bits, target, 0)
}

/// The smallest `t` with `sum_bits(t * per_query + grind, field) >= target`, if any: the query
/// part of the term is behind `grind` bits of proof of work, the field part is not.
pub fn min_queries_grinding(per_query_bits: f64, field_bits: f64, target: f64, grind: usize) -> Option<usize> {
    if field_bits <= target || per_query_bits <= 0.0 {
        return None;
    }
    let g = grind as f64;
    let mut t = (((target - g) / per_query_bits).ceil().max(1.0)) as usize;
    while t > 1 && sum_bits((t - 1) as f64 * per_query_bits + g, field_bits) >= target {
        t -= 1;
    }
    while sum_bits(t as f64 * per_query_bits + g, field_bits) < target {
        t += 1;
    }
    Some(t)
}

/// Fold sizes: `fold` per round, the last round takes the remainder, `FINAL_VARS` stay.
pub fn fold_sizes(vars: usize, fold: usize) -> Vec<usize> {
    let total = vars - FINAL_VARS;
    let rounds = total.div_ceil(fold);
    let mut out = vec![fold; rounds];
    out[rounds - 1] = total - fold * (rounds - 1);
    out
}

/// Exact worst-case Steiner-deduplicated Merkle siblings (`MerkleTree::open`) for `q` distinct
/// leaves of a tree of `2^height` leaves.
pub fn max_siblings(q: usize, height: usize) -> usize {
    if q == 0 || height == 0 || q >= (1usize << height) {
        return 0;
    }
    let k = q.ilog2() as usize;
    if k + 1 == height {
        (1usize << height) - q
    } else {
        q * (height - k - 2) + (1usize << (k + 1))
    }
}

/// Bytes of the proof-of-work nonces of `rounds` query challenges: none without grinding, else
/// a count and one 8-byte nonce each (the trailing section of [`crate::WhirProof::to_bytes`]).
pub fn grinding_nonce_bytes(rounds: usize, grind_bits: usize) -> usize {
    if grind_bits == 0 { 0 } else { 4 + 8 * rounds }
}

fn ceil_div_pow2(x: usize, k: usize) -> usize {
    x.div_ceil(1 << k)
}

/// The least multiple of `2^k` that is at least `x`.
fn ceil_to_pow2_multiple(x: usize, k: usize) -> usize {
    ceil_div_pow2(x, k) << k
}

/// Every round's dimension is `2^fold` times the next one's. The verifier fixes only the final
/// polynomial's length, so it holds a round to `final_dim * 2^(folds left)` coefficients; those
/// are the dimensions the rounds are analysed at exactly when every division by `2^fold` is exact.
fn dims_exact(rounds: &[RoundSpec]) -> bool {
    rounds.iter().all(|r| r.dim % (1usize << r.fold_vars) == 0)
}

/// Largest rate of the codes met while folding a dimension-`dim` code on `2^log_domain` points
/// by `2^k` (dimensions round up at every halving).
fn max_rate(dim: usize, log_domain: usize, k: usize) -> f64 {
    (0..=k)
        .map(|j| ceil_div_pow2(dim, j) as f64 / (1usize << (log_domain - j)) as f64)
        .fold(0.0, f64::max)
}

/// `-log2 err*` over every code met while folding a dimension-`dim` code on `2^log_domain`
/// points by `2^k` (code `j` has dimension `ceil(dim / 2^j)` on `2^(log_domain - j)` points), at
/// the fixed agreement `1 - delta`. The correlated agreement bound is a per-code statement, and
/// its size and rate both move with `j`, so the weakest code is taken rather than one code with
/// the largest domain and the largest rate.
fn codes_mca_bits(regime: Regime, dim: usize, log_domain: usize, k: usize, rho: f64, eta: f64, total_folds: usize) -> f64 {
    (0..=k)
        .map(|j| {
            let rho_j = ceil_div_pow2(dim, j) as f64 / (1usize << (log_domain - j)) as f64;
            // The agreement `sqrt(rho) + eta` is fixed; `eta_j = eta + (sqrt(rho) - sqrt(rho_j))`
            // is exact when the rates are equal, where `1 - delta - sqrt(rho_j)` would round and
            // move `ceil(sqrt(rho) / (2 eta))` across an integer.
            let eta_j = match regime {
                Regime::Johnson | Regime::JohnsonLinear => eta + (rho.sqrt() - rho_j.sqrt()),
                _ => 0.0,
            };
            radius(regime, rho_j, log_domain - j, eta_j, total_folds).mca_bits
        })
        .fold(f64::INFINITY, f64::min)
}

/// Bits of a fold (sumcheck variable) term.
fn fold_term(r: &Radius) -> f64 {
    sum_bits(FIELD_BITS - (3.0 * r.list).log2(), r.mca_bits)
}

/// Bits of the row-combination term of a lifted opening over `rows` committed rows
/// ([`crate::lift`]): `(rows - 1) err* + (l + 1) / |E|`.
///
/// The combination `sum_i r_i f_i` of `rows` words by independent coefficients is `rows - 1`
/// lines, `r_i f_i + (sum_{j > i} r_j f_j)` for `i < rows`, each exceptional with probability
/// `err*`, and a last word `r_rows f_rows` that stands for `f_rows` unless `r_rows = 0`. Outside
/// those events every polynomial close to the combination is the combination of a candidate of
/// the interleaved list, so a wrong statement survives only when a candidate that fails a claim
/// as a vector of `rows` values passes it combined: one hyperplane in `r` per candidate, `l / |E|`.
fn lift_term(r: &Radius, rows: usize) -> f64 {
    sum_bits(r.mca_bits - ((rows - 1) as f64).log2(), FIELD_BITS - (r.list + 1.0).log2())
}

/// Bits of the mask-line term on the folded domain of round 0.
fn mask_term(r: &Radius, folded_mca_bits: f64) -> f64 {
    sum_bits(folded_mca_bits, FIELD_BITS - (r.list + 1.0).log2())
}

/// Radius and query count for one round; for Johnson, `eta` minimises the queries subject to
/// the round's field-size terms meeting `target`.
fn choose_round(
    regime: Regime,
    dim: usize,
    rho: f64,
    log_domain: usize,
    fold_vars: usize,
    total_folds: usize,
    mask: bool,
    rows: usize,
    target: f64,
    grind: usize,
) -> Option<(Radius, usize)> {
    let evaluate = |eta: f64| -> Option<(Radius, usize)> {
        let mut r = radius(regime, rho, log_domain, eta, total_folds);
        if r.delta <= 0.0 {
            return None;
        }
        r.mca_bits = codes_mca_bits(regime, dim, log_domain, fold_vars, rho, r.eta, total_folds);
        if fold_term(&r) < target {
            return None;
        }
        if rows > 1 && lift_term(&r, rows) < target {
            return None;
        }
        if mask {
            let folded = codes_mca_bits(regime, ceil_div_pow2(dim, fold_vars), log_domain - fold_vars, 0, rho, r.eta, total_folds);
            if mask_term(&r, folded) < target {
                return None;
            }
        }
        // The shift combination term `l' (t + s' + 1) / |E|` is checked when all rounds are
        // known; here the query term carries a field share of `log2(2048 l)`.
        let t = min_queries_grinding(r.per_query_bits, FIELD_BITS - (2048.0 * r.list).log2(), target, grind)?;
        Some((r, t))
    };
    match regime {
        Regime::Johnson | Regime::JohnsonLinear => {
            let s = rho.sqrt();
            // Upper bound where `delta = 1 - s * (1 + j / 1024) > 0`: inside `1..hi`, `fold_term`
            // and `mask_term` are monotone increasing in `j` while `per_query_bits` decreases.
            let max_j = (((1.0 / s - 1.0) * 1024.0).ceil() as usize).min(1024);
            let mut lo = 1usize;
            let mut hi = max_j;
            while lo < hi {
                let mid = (lo + hi) / 2;
                if evaluate(s * mid as f64 / 1024.0).is_some() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            if lo >= max_j {
                return None;
            }
            (lo..(lo + 8).min(max_j))
                .filter_map(|j| evaluate(s * j as f64 / 1024.0))
                .min_by_key(|(_, t)| *t)
        }
        _ => evaluate(0.0),
    }
}

/// Bits of the out-of-domain term for list size `l`, dimension `dim`, `s` samples.
fn ood_term(list: f64, dim: usize, s: usize) -> f64 {
    if list <= 1.0 {
        return f64::INFINITY;
    }
    s as f64 * (FIELD_BITS - (dim as f64).log2()) - 2.0 * list.log2() + 1.0
}

fn ood_samples(list: f64, dim: usize, target: f64, at_least: usize) -> usize {
    (at_least..).find(|&s| ood_term(list, dim, s) >= target).expect("finite")
}

impl Schedule {
    /// The schedule for `config` (see the module docs for every term).
    pub fn new(config: Config) -> Result<Self, ScheduleError> {
        if !(1..=8).contains(&config.fold) {
            return Err(ScheduleError::Fold);
        }
        if config.num_vars <= FINAL_VARS || config.num_vars + 7 > dsig_field::fp::TWO_ADICITY {
            return Err(ScheduleError::Size);
        }
        let base = 1usize << config.num_vars;
        let mut vars = config.num_vars + config.zk as usize;
        loop {
            let folds = fold_sizes(vars, config.fold);
            let total_folds = vars - FINAL_VARS;
            let k = Self::challenge_round_bound(&folds, config.zk);
            let target = required_rbr_bits(config.target_bits, k, LOG_QUERY_BUDGET);
            let (log_domain0, b) = if config.zk {
                Self::blinding_from(config.num_vars, config.num_vars + 1, folds[0], config.regime, total_folds, target, 0)?
            } else {
                (config.num_vars + 1, 0)
            };
            let need = ((base + b).next_power_of_two().trailing_zeros() as usize).max(vars);
            if need == vars {
                return Self::from_plan(config, log_domain0, folds);
            }
            vars = need;
        }
    }

    /// Construct and verify a schedule for explicit `(min_log_domain0, folds)`.
    pub fn from_plan(config: Config, min_log_domain0: usize, folds: Vec<usize>) -> Result<Self, ScheduleError> {
        Self::from_plan_grinding(config, min_log_domain0, folds, 0)
    }

    /// [`Schedule::from_plan`] with `grind` bits of proof of work on every round's query
    /// challenge and standard `-1` domain step per round.
    pub fn from_plan_grinding(
        config: Config,
        min_log_domain0: usize,
        folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        if min_log_domain0 < folds.len() + 1 {
            return Err(ScheduleError::Size);
        }
        let log_domains: Vec<usize> = (0..folds.len()).map(|i| min_log_domain0 - i).collect();
        Self::from_plan_with_domains(config, log_domains, folds, grind)
    }

    /// Construct and verify a schedule with explicit per-round `(log_domains, folds)` and `grind`
    /// bits of proof of work on every round's query challenge.
    ///
    /// For every round `i < folds.len() - 1`, domain inclusion requires
    /// `log_domains[i] - folds[i] <= log_domains[i + 1] < log_domains[i]`, so the folded domain
    /// `L_i^(2^k_i)` is a subgroup of `L_{i+1}`. Adaptive shrinkage (`log_domains[i] - log_domains[i+1] > 1`)
    /// prevents `rho` from collapsing exponentially and blowing up `[DKT26]`'s `1 / rho` term at large `n`.
    pub fn from_plan_with_domains(
        config: Config,
        log_domains: Vec<usize>,
        folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        Self::from_plan_rows(config, log_domains, folds, grind, 1)
    }

    /// [`Schedule::from_plan_with_domains`] for the folded row of a lifted opening over `rows`
    /// committed rows ([`crate::lift`]; `rows = 1` is a plain schedule). The round-0 radius also
    /// meets the row-combination term [`TermKind::Lift`], that term is among `terms`, and the row
    /// challenge is one more challenge round. `ood0` counts the out-of-domain points of the
    /// commitment, which pin one candidate of the interleaved list exactly as they pin one of a
    /// single word's list.
    pub(crate) fn from_plan_rows(
        config: Config,
        mut log_domains: Vec<usize>,
        folds: Vec<usize>,
        grind: usize,
        rows: usize,
    ) -> Result<Self, ScheduleError> {
        let Config { num_vars: n, fold, regime, target_bits, zk } = config;
        if rows == 0 || (rows > 1 && zk) {
            return Err(ScheduleError::Size);
        }
        if grind > MAX_GRIND_BITS {
            return Err(ScheduleError::Grinding);
        }
        if !(1..=8).contains(&fold) || folds.is_empty() || folds.iter().any(|&kv| !(1..=8).contains(&kv)) {
            return Err(ScheduleError::Fold);
        }
        if log_domains.len() != folds.len() {
            return Err(ScheduleError::Size);
        }
        let min_log_domain0 = log_domains[0];
        if n <= FINAL_VARS || min_log_domain0 <= n || min_log_domain0 > dsig_field::fp::TWO_ADICITY {
            return Err(ScheduleError::Size);
        }
        for i in 0..folds.len() {
            if log_domains[i] <= folds[i] || log_domains[i] > dsig_field::fp::TWO_ADICITY {
                return Err(ScheduleError::Size);
            }
            if i + 1 < folds.len() {
                if log_domains[i + 1] >= log_domains[i] || log_domains[i + 1] < log_domains[i] - folds[i] {
                    return Err(ScheduleError::Size);
                }
            }
        }
        let base = 1usize << n;
        let total_folds: usize = folds.iter().sum();
        let k_bound = Self::challenge_round_bound(&folds, zk) + (rows > 1) as usize;
        let target = required_rbr_bits(target_bits, k_bound, LOG_QUERY_BUDGET);
        let (log_domain0, blind_cells) = if zk {
            Self::blinding_from(n, min_log_domain0, folds[0], regime, total_folds, target, grind)?
        } else {
            (min_log_domain0, 0)
        };
        if log_domain0 > min_log_domain0 {
            let shift = log_domain0 - min_log_domain0;
            for d in &mut log_domains {
                *d += shift;
                if *d > dsig_field::fp::TWO_ADICITY {
                    return Err(ScheduleError::Size);
                }
            }
        }
        let vars = ((base + blind_cells).next_power_of_two().trailing_zeros() as usize).max(n + zk as usize);
        if total_folds >= vars {
            return Err(ScheduleError::Size);
        }
        let final_vars = vars - total_folds;
        if !(2..=8).contains(&final_vars) {
            return Err(ScheduleError::Size);
        }

        let mut rounds = Vec::with_capacity(folds.len());
        let mut dim = base + blind_cells;
        for (i, (&kv, &log_domain)) in folds.iter().zip(&log_domains).enumerate() {
            if log_domain <= kv || dim >= (1usize << log_domain) {
                return Err(ScheduleError::Size);
            }
            let rho = max_rate(dim, log_domain, kv);
            let lifted = if i == 0 { rows } else { 1 };
            let (r, t) = choose_round(regime, dim, rho, log_domain, kv, total_folds, zk && i == 0, lifted, target, grind)
                .ok_or(ScheduleError::Infeasible { round: i })?;
            rounds.push(RoundSpec {
                fold_vars: kv,
                log_domain,
                dim,
                queries: t,
                ood_next: 0,
                rate: rho,
                delta: r.delta,
                eta: r.eta,
                list: r.list,
                per_query_bits: r.per_query_bits,
                grind_bits: grind,
            });
            dim = ceil_div_pow2(dim, kv);
        }
        if !dims_exact(&rounds) {
            return Err(ScheduleError::Size);
        }
        let final_dim = dim;
        let mask_dim = if zk { rounds.get(1).map_or(final_dim, |r| r.dim) } else { 0 };
        let ood0 = {
            let s = ood_samples(rounds[0].list, rounds[0].dim, target, 0);
            if zk { s.max(ZK_OOD) } else { s }
        };
        for i in 0..rounds.len() - 1 {
            rounds[i].ood_next = ood_samples(rounds[i + 1].list, rounds[i + 1].dim, target, 0);
        }

        let terms = Self::terms(regime, &rounds, ood0, zk, total_folds, rows);
        let rbr_bits = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
        let challenge_rounds = Self::challenge_rounds(&rounds, ood0, zk) + (rows > 1) as usize;
        let verifier_queries: usize = rounds.iter().map(|r| r.queries).sum();
        let max_depth = rounds.iter().map(|r| r.log_domain - r.fold_vars).max().unwrap_or(0);
        if challenge_rounds >= 1 << 9 || verifier_queries + challenge_rounds > 1 << 15 || max_depth > 28 {
            return Err(ScheduleError::QromHypotheses);
        }
        let mut s = Schedule {
            config,
            vars,
            blind_cells,
            mask_dim,
            ood0,
            rounds,
            final_vars,
            final_dim,
            terms,
            required_rbr_bits: target,
            rbr_bits,
            qrom_bits: qrom_bits(rbr_bits, challenge_rounds, LOG_QUERY_BUDGET),
            classical_bits: classical_bits(rbr_bits, LOG_QUERY_BUDGET),
            challenge_rounds,
            proof_bytes_max: 0,
        };
        s.proof_bytes_max = s.proof_bytes_bound();
        if s.rbr_bits < s.required_rbr_bits || s.qrom_bits < target_bits {
            return Err(ScheduleError::Infeasible { round: s.rounds.len() - 1 });
        }
        Ok(s)
    }

    /// Derive per-round `log_domains` from `(d0, folds)` with optional `max_neg_log_rate` cap
    /// (`None` = standard `-1` per round; `Some(c)` shrinks by `1..=k` to keep `log_domain - dim_bits <= c`).
    pub fn adaptive_domains(dim0_bits: usize, d0: usize, folds: &[usize], max_neg_log_rate: Option<usize>) -> Vec<usize> {
        let mut out = Vec::with_capacity(folds.len());
        let mut ld = d0;
        let mut rem_bits = dim0_bits;
        for &kv in folds {
            out.push(ld);
            rem_bits = rem_bits.saturating_sub(kv);
            let step = match max_neg_log_rate {
                None => 1,
                Some(cap) => {
                    let target_ld = rem_bits + cap;
                    if target_ld < ld { (ld - target_ld).clamp(1, kv) } else { 1 }
                }
            };
            ld = ld.saturating_sub(step);
        }
        out
    }

    /// Optimize `(log_domains, per-round fold_vars)` for `(num_vars, regime, target_bits, zk)`
    /// without grinding (for callers without PoW grinding such as `dsig-dark-coord`).
    pub fn optimized(
        num_vars: usize,
        regime: Regime,
        target_bits: f64,
        zk: bool,
    ) -> Result<Self, ScheduleError> {
        Self::optimized_with_grinding(num_vars, regime, target_bits, zk, 0)
    }

    /// Optimize `(log_domains, per-round fold_vars)` with `grind` bits of proof of work, searching
    /// initial rates `1/2..1/16` and adaptive domain shrinkage to minimize [`Schedule::proof_bytes_max`].
    pub fn optimized_with_grinding(
        num_vars: usize,
        regime: Regime,
        target_bits: f64,
        zk: bool,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        let cfg = Config { num_vars, fold: DEFAULT_FOLD, regime, target_bits, zk };
        let mut best: Option<Schedule> = if grind == 0 { Self::new(cfg).ok() } else { None };
        let mut last_err = ScheduleError::Infeasible { round: 0 };
        let vars_est = num_vars + zk as usize;

        fn search(
            cfg: Config,
            d0: usize,
            grind: usize,
            rem_min: usize,
            rem_max: usize,
            cur: &mut Vec<usize>,
            best: &mut Option<Schedule>,
            last_err: &mut ScheduleError,
        ) {
            let used: usize = cur.iter().sum();
            if !cur.is_empty() && used >= rem_min && used <= rem_max {
                for cap in [None, Some(9), Some(7), Some(5), Some(4), Some(3)] {
                    let lds = Schedule::adaptive_domains(cfg.num_vars, d0, cur, cap);
                    match Schedule::from_plan_with_domains(cfg, lds, cur.clone(), grind) {
                        Ok(s) => {
                            if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                                *best = Some(s);
                            }
                        }
                        Err(e) => *last_err = e,
                    }
                }
            }
            if cur.len() >= 6 || used >= rem_max {
                return;
            }
            let k_range = if cur.is_empty() { 3..=7 } else { 2..=6 };
            for kv in k_range {
                if used + kv <= rem_max {
                    cur.push(kv);
                    search(cfg, d0, grind, rem_min, rem_max, cur, best, last_err);
                    cur.pop();
                }
            }
        }

        let rem_min = vars_est.saturating_sub(8).max(1);
        let rem_max = vars_est.saturating_sub(2).max(1);
        let max_extra = if num_vars <= 21 {
            4
        } else if num_vars <= 25 {
            3
        } else {
            2
        };
        for d0 in (num_vars + 1)..=(num_vars + max_extra).min(dsig_field::fp::TWO_ADICITY) {
            let mut cur = Vec::new();
            search(cfg, d0, grind, rem_min, rem_max, &mut cur, &mut best, &mut last_err);
        }
        best.ok_or(last_err)
    }

    /// The first domain from `2^min_d0` up on which the zero-knowledge blinding fits, and the
    /// blinding `b`: the least fixed point of `b = pad((min(t0, fibers) + 5 ZK_OOD) 2^k0)`, where
    /// `t0` is round 0's query count at dimension `2^n + b` and `pad` raises `2^n + b` to a
    /// multiple of `2^total_folds`. The padding makes every round's dimension the one the verifier
    /// enforces ([`dims_exact`]); the extra cells are uniform blinders like the rest.
    fn blinding_from(
        n: usize,
        min_d0: usize,
        k0: usize,
        regime: Regime,
        total_folds: usize,
        target: f64,
        grind: usize,
    ) -> Result<(usize, usize), ScheduleError> {
        let base = 1usize << n;
        'domains: for log_domain in min_d0.max(n + 1)..=(n + 9).min(dsig_field::fp::TWO_ADICITY) {
            if log_domain <= k0 {
                continue;
            }
            let fibers = 1usize << (log_domain - k0);
            let mut b = 0usize;
            for _ in 0..64 {
                let rho = max_rate(base + b, log_domain, k0);
                if rho > ZK_MAX_RATE {
                    continue 'domains;
                }
                let (_, t0) = choose_round(regime, base + b, rho, log_domain, k0, total_folds, true, 1, target, grind)
                    .ok_or(ScheduleError::Infeasible { round: 0 })?;
                let next = ceil_to_pow2_multiple(base + ((t0.min(fibers) + 5 * ZK_OOD) << k0), total_folds) - base;
                if next == b {
                    return Ok((log_domain, b));
                }
                b = next;
            }
        }
        Err(ScheduleError::Blinding)
    }

    /// The shipped schedule of `num_vars` ([`crate::plans`]): the row's regime, per-round domains,
    /// fold plan, and grinding bits. A size without a row is refused, not given a schedule.
    pub fn shipped(num_vars: usize, zk: bool) -> Result<Self, ScheduleError> {
        let p = crate::plans::plan(num_vars, zk).ok_or(ScheduleError::Size)?;
        let config = Config { num_vars, fold: DEFAULT_FOLD, regime: p.regime, target_bits: DEFAULT_TARGET_BITS, zk };
        let s = Self::from_plan_with_domains(config, p.log_domains.to_vec(), p.folds.to_vec(), p.grind_bits)?;
        if s.rounds[0].log_domain != p.log_domains[0] {
            return Err(ScheduleError::Blinding);
        }
        Ok(s)
    }

    /// The deployed schedule of `num_vars` at `tier` ([`crate::SecurityTier`]), matching the
    /// formalized schedules in `Dsig.ConcreteSecurity.SecurityTier`.
    pub fn for_tier(num_vars: usize, zk: bool, tier: crate::SecurityTier) -> Result<Self, ScheduleError> {
        if tier == crate::SecurityTier::Standard128 {
            return Self::shipped(num_vars, zk);
        }
        let p = crate::plans::plan(num_vars, zk).ok_or(ScheduleError::Size)?;
        let config = Config {
            num_vars,
            fold: DEFAULT_FOLD,
            regime: p.regime,
            target_bits: tier.config_target_bits(),
            zk,
        };
        let s = Self::from_plan_with_domains(config, p.log_domains.to_vec(), p.folds.to_vec(), p.grind_bits)?;
        if s.rounds[0].log_domain != p.log_domains[0] {
            return Err(ScheduleError::Blinding);
        }
        debug_assert!(qrom_bits(s.rbr_bits, s.challenge_rounds, tier.log_quantum_queries()) >= tier.target_qrom_bits());
        debug_assert!(s.classical_bits >= tier.target_rom_bits());
        Ok(s)
    }

    /// The proven regime ([`Regime::is_proven`]) with the smallest proof-size bound at fold
    /// `fold` (a calculator entry point; shipped schedules come from [`Schedule::shipped`]).
    pub fn cheapest_proven(num_vars: usize, fold: usize, target_bits: f64, zk: bool) -> Result<Self, ScheduleError> {
        let mut best: Option<Schedule> = None;
        let mut last_err = ScheduleError::Size;
        for regime in Regime::ALL.into_iter().filter(|r| r.is_proven()) {
            match Self::new(Config { num_vars, fold, regime, target_bits, zk }) {
                Ok(s) if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) => best = Some(s),
                Ok(_) => {}
                Err(e) => last_err = e,
            }
        }
        best.ok_or(last_err)
    }

    /// An upper bound on the challenge rounds used before the queries are known (the OOD rounds
    /// are counted whether or not they are used).
    fn challenge_round_bound(folds: &[usize], zk: bool) -> usize {
        2 + folds.iter().sum::<usize>() + zk as usize + 3 * folds.len()
    }

    fn challenge_rounds(rounds: &[RoundSpec], ood0: usize, zk: bool) -> usize {
        let mut k = (ood0 > 0) as usize + 1 + zk as usize;
        for r in rounds {
            k += r.fold_vars + (r.ood_next > 0) as usize + 2;
        }
        k
    }

    fn terms(regime: Regime, rounds: &[RoundSpec], ood0: usize, zk: bool, total_folds: usize, rows: usize) -> Vec<RbrTerm> {
        let mut terms = Vec::new();
        let last = rounds.len() - 1;
        let r0 = &rounds[0];
        let ood = ood_term(r0.list, r0.dim, ood0);
        if ood.is_finite() {
            terms.push(RbrTerm { round: 0, kind: TermKind::OutOfDomain, bits: ood });
        }
        let combine = FIELD_BITS - (r0.list * (MAX_CLAIMS + ood0) as f64).log2();
        terms.push(RbrTerm { round: 0, kind: TermKind::Combine, bits: combine });
        for (i, r) in rounds.iter().enumerate() {
            let mut rad = radius(regime, r.rate, r.log_domain, r.eta, total_folds);
            rad.mca_bits = codes_mca_bits(regime, r.dim, r.log_domain, r.fold_vars, r.rate, r.eta, total_folds);
            if rows > 1 && i == 0 {
                terms.push(RbrTerm { round: 0, kind: TermKind::Lift, bits: lift_term(&rad, rows) });
            }
            for j in 0..r.fold_vars {
                terms.push(RbrTerm { round: i, kind: TermKind::Fold(j), bits: fold_term(&rad) });
            }
            if zk && i == 0 {
                let folded =
                    codes_mca_bits(regime, ceil_div_pow2(r.dim, r.fold_vars), r.log_domain - r.fold_vars, 0, r.rate, r.eta, total_folds);
                terms.push(RbrTerm { round: 0, kind: TermKind::MaskLine, bits: mask_term(&rad, folded) });
            }
            let query = r.queries as f64 * r.per_query_bits + r.grind_bits as f64;
            if i < last {
                let next = &rounds[i + 1];
                let ood = ood_term(next.list, next.dim, r.ood_next);
                if ood.is_finite() {
                    terms.push(RbrTerm { round: i + 1, kind: TermKind::OutOfDomain, bits: ood });
                }
                let comb = FIELD_BITS - (next.list * (r.queries + r.ood_next + 1) as f64).log2();
                let field = if regime == Regime::ChaiFan { sum_bits(comb, rad.mca_bits) } else { comb };
                terms.push(RbrTerm { round: i, kind: TermKind::Shift, bits: sum_bits(query, field) });
            } else {
                let bits = if regime == Regime::ChaiFan { sum_bits(query, rad.mca_bits) } else { query };
                terms.push(RbrTerm { round: i, kind: TermKind::Final, bits });
            }
        }
        terms
    }

    /// An upper bound on [`crate::WhirProof::to_bytes`] length: exact except for the Merkle
    /// siblings, which take their worst case [`max_siblings`].
    pub fn proof_bytes_bound(&self) -> usize {
        let zk = self.config.zk;
        let mut bytes = 8 + EXT_BYTES * self.ood0;
        let last = self.rounds.len() - 1;
        for (i, r) in self.rounds.iter().enumerate() {
            let q = r.queries.min(r.fibers());
            let leaf = 1usize << r.fold_vars;
            bytes += 4 + 2 * EXT_BYTES * r.fold_vars;
            bytes += 1 + if zk && i == 0 { EXT_BYTES } else { 0 };
            bytes += 1 + if i < last { DIGEST_BYTES } else { 0 };
            bytes += 4 + EXT_BYTES * r.ood_next;
            // Opening: base values, extension values, salts, siblings (each length-prefixed).
            bytes += 16;
            if i == 0 {
                bytes += 8 * leaf * q;
                if zk {
                    bytes += (EXT_BYTES + SALT_BYTES) * q;
                }
            } else {
                // Free leaf syndrome compression on the final round: `Fold(leaf) = final_poly(y)`
                // recovers 1 `Ext5` (40 B) per queried leaf.
                let sent = if i == last { leaf - 1 } else { leaf };
                bytes += EXT_BYTES * sent * q;
            }
            bytes += DIGEST_BYTES * max_siblings(q, r.log_domain - r.fold_vars);
        }
        bytes + 4 + EXT_BYTES * self.final_dim + grinding_nonce_bytes(self.rounds.len(), self.rounds[0].grind_bits)
    }

    /// The weakest term.
    pub fn weakest(&self) -> RbrTerm {
        *self.terms.iter().min_by(|a, b| a.bits.total_cmp(&b.bits)).expect("terms")
    }

    /// Blinding overhead: appended coefficients over witness coefficients.
    pub fn blind_overhead(&self) -> f64 {
        self.blind_cells as f64 / (1u64 << self.config.num_vars) as f64
    }

    /// Committed leaf data overhead of zero knowledge: base-field limbs added to every round-0
    /// leaf (the `R` value) over the witness limbs of a plain leaf, plus the blinding.
    pub fn leaf_overhead(&self) -> f64 {
        if !self.config.zk {
            return 0.0;
        }
        let r0 = &self.rounds[0];
        let plain_cells = 1u64 << (self.config.num_vars + 1);
        let committed = (1u64 << r0.log_domain) as f64 * (1.0 + 5.0 / (1u64 << r0.fold_vars) as f64);
        committed / plain_cells as f64 - 1.0
    }
}

/// Optional third commitment (e.g. a split-batch remainder) merged into a staggered pair at round
/// `merge_g_round` (`1 <= merge_g_round < g_rounds.len()`) of the stacked oracle `G`.
#[derive(Clone, Debug, PartialEq)]
pub struct RemSchedule {
    /// Index in `g_rounds` right BEFORE which the remainder's round-0 folded polynomial stacks
    /// into `G` (`G_new(b, x) = (1 - b) fold(G_{merge-1})(x) + b g_rem(x)`).
    pub merge_g_round: usize,
    /// Parameters of the remainder commitment (`single.rounds[0]` is its round 0).
    pub single: Schedule,
}

/// The calculator of a shared-rounds (equal-size or staggered unequal-size) opening of two
/// commitments (plus an optional third split-batch remainder commitment) into one combined WHIR
/// oracle ([`crate::pair`]).
///
/// Primary commitment `A` (`single`, `num_vars = n_a`) runs `prefix_rounds >= 1` rounds (`A`'s
/// round 0 plus `prefix_rounds - 1` ordinary WHIR rounds on `A` alone) down to `m_merge`
/// variables. Secondary commitment `B` (`b_single`, `num_vars = n_b <= n_a`) runs round 0 down to
/// the exact same `m_merge` variables. Challenge `xi` combines their running claims and stacks
/// `G(b, x) = (1 - b) f_A(x) + b g_B(x)` (`m_merge + 1` variables); both `A`'s last prefix tree
/// and `B`'s round-0 tree are opened against `G`'s domain, and `g_rounds` folds `G` down to
/// `final_poly`. When `rem` is present, right before `g_rounds[rem.merge_g_round]` commits, the
/// remainder commitment runs its round 0 down to the current `G` variable count and stacks into
/// `G` via a fresh challenge `xi_rem`.
#[derive(Clone, Debug, PartialEq)]
pub struct PairSchedule {
    pub config: Config,
    /// Primary commitment `A`'s parameters. Rounds `0..prefix_rounds` are run before merging with `B`.
    pub single: Schedule,
    /// Secondary commitment `B`'s parameters (`b_single == single` when `n_a == n_b` and equal domains/folds).
    pub b_single: Schedule,
    /// Number of rounds of `A` run before stacking with `B` (`>= 1`; `1` when `n_a - n_b <= 4`).
    pub prefix_rounds: usize,
    /// Optional third commitment (split-batch remainder) merged into `G` at `rem.merge_g_round`.
    pub rem: Option<RemSchedule>,
    /// Rounds of the stacked oracle `G`.
    pub g_rounds: Vec<RoundSpec>,
    /// Out-of-domain samples of `G`.
    pub g_ood: usize,
    pub final_vars: usize,
    pub final_dim: usize,
    pub terms: Vec<RbrTerm>,
    pub required_rbr_bits: f64,
    pub rbr_bits: f64,
    pub qrom_bits: f64,
    pub challenge_rounds: usize,
    pub proof_bytes_max: usize,
}

impl PairSchedule {
    /// Equal-size pair at initial domain `2^d0`, round-0 fold `k0`, standard `-1` domain steps, no grinding.
    pub fn new(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>) -> Result<Self, ScheduleError> {
        Self::with_grinding(config, d0, k0, g_folds, 0)
    }

    /// Equal-size pair with `grind` bits of proof of work and standard `-1` domain steps.
    pub fn with_grinding(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>, grind: usize) -> Result<Self, ScheduleError> {
        if d0 < g_folds.len() + 2 {
            return Err(ScheduleError::Size);
        }
        let g_domains: Vec<usize> = (0..g_folds.len()).map(|i| d0 - 1 - i).collect();
        Self::with_domains_grinding(config, d0, k0, g_domains, g_folds, grind)
    }

    /// Equal-size pair with explicit `g_log_domains` and `grind` bits of proof of work.
    pub fn with_domains_grinding(
        config: Config,
        d0: usize,
        k0: usize,
        g_log_domains: Vec<usize>,
        g_folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        Self::staggered(config, vec![d0], vec![k0], config.num_vars, d0, k0, None, g_log_domains, g_folds, grind)
    }

    /// General staggered pair (`n_a >= n_b`) with optional split-batch remainder `(n_rem, rem_d0, rem_k0, merge_g_round)`.
    ///
    /// - `a_prefix_domains` / `a_prefix_folds` (`len >= 1`): `A`'s round 0 and any staggered prefix rounds before merging with `B`.
    /// - `n_b`, `b_d0`, `b_k0`: `B`'s size, initial log-domain, and round-0 fold (`vars_b - b_k0 == vars_a - sum(a_prefix_folds)`).
    /// - `rem`: optional `(n_rem, rem_d0, rem_k0, merge_g_round)` with `1 <= merge_g_round < g_folds.len()`.
    /// - `g_log_domains` / `g_folds`: the shared WHIR rounds on the stacked oracle `G`.
    #[allow(clippy::too_many_arguments)]
    pub fn staggered(
        config: Config,
        a_prefix_domains: Vec<usize>,
        a_prefix_folds: Vec<usize>,
        n_b: usize,
        b_d0: usize,
        b_k0: usize,
        rem: Option<(usize, usize, usize, usize)>,
        g_log_domains: Vec<usize>,
        g_folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        if grind > MAX_GRIND_BITS {
            return Err(ScheduleError::Grinding);
        }
        if a_prefix_folds.is_empty()
            || a_prefix_domains.len() != a_prefix_folds.len()
            || g_folds.is_empty()
            || g_log_domains.len() != g_folds.len()
            || a_prefix_folds.iter().any(|&k| !(1..=8).contains(&k))
            || !(1..=8).contains(&b_k0)
            || g_folds.iter().any(|&k| !(1..=8).contains(&k))
        {
            return Err(ScheduleError::Fold);
        }
        let valid_domain = |d: usize, k: usize| k < d && d <= dsig_field::fp::TWO_ADICITY;
        let valid_vars = |n: usize| (FINAL_VARS + 1..dsig_field::fp::TWO_ADICITY).contains(&n);
        if n_b > config.num_vars
            || !valid_vars(config.num_vars) || !valid_vars(n_b)
            || !valid_domain(b_d0, b_k0)
            || a_prefix_domains.iter().zip(&a_prefix_folds).any(|(&d, &k)| !valid_domain(d, k))
            || g_log_domains.iter().zip(&g_folds).any(|(&d, &k)| !valid_domain(d, k))
            || rem.is_some_and(|(n, d, k, _)| !valid_vars(n) || !valid_domain(d, k))
        {
            return Err(ScheduleError::Size);
        }
        let prefix_rounds = a_prefix_folds.len();
        let is_equal_simple = n_b == config.num_vars
            && prefix_rounds == 1
            && a_prefix_domains[0] == b_d0
            && a_prefix_folds[0] == b_k0
            && rem.is_none();

        // The variables `G` ends at: `A` after its prefix, plus the stacking variable and one per
        // remainder merge, less `G`'s folds.
        let pre_fold_sum: usize = a_prefix_folds.iter().sum();
        let g_fold_sum: usize = g_folds.iter().sum();
        let final_g = (config.num_vars + config.zk as usize + 1 + rem.is_some() as usize)
            .checked_sub(pre_fold_sum + g_fold_sum)
            .filter(|f| (2..=8).contains(f))
            .ok_or(ScheduleError::Size)?;
        // Build canonical commitment schedules for `A` (and `B`, and optional `rem`), sized one
        // target bit higher to cover the merge union bound cleanly. Each folds down to `G`'s final
        // variables, so its blinding pads its dimension to a multiple of `2^(vars - final_g)`, as
        // deep as the pair folds it: then every dimension of `G` is the one the verifier enforces.
        let build_commit_sched = |n: usize, pre_doms: &[usize], pre_folds: &[usize]| -> Result<Schedule, ScheduleError> {
            let cfg = Config { num_vars: n, target_bits: config.target_bits + 1.0, ..config };
            let vars_est = n + cfg.zk as usize;
            let pre_sum: usize = pre_folds.iter().sum();
            if pre_sum >= vars_est {
                return Err(ScheduleError::Size);
            }
            let try_once = |doms: &[usize]| -> Result<Schedule, ScheduleError> {
                let mut last_err = ScheduleError::Size;
                for floor_pad in [2usize, 4] {
                    let mut full_folds = pre_folds.to_vec();
                    let mut full_doms = doms.to_vec();
                    let mut rem_v = vars_est - pre_sum;
                    let mut ld = *doms.last().unwrap();
                    let mut ok = true;
                    while rem_v > final_g {
                        let prev_k = *full_folds.last().unwrap();
                        let min_ld = ld.saturating_sub(prev_k);
                        let next_ld = min_ld.max(rem_v + floor_pad).min(ld.saturating_sub(1));
                        let kv = rem_v.saturating_sub(6).clamp(1, 4).min(rem_v - final_g).min(next_ld.saturating_sub(2));
                        if kv == 0 || next_ld <= kv || next_ld >= ld || next_ld < min_ld {
                            ok = false;
                            break;
                        }
                        full_folds.push(kv);
                        full_doms.push(next_ld);
                        rem_v -= kv;
                        ld = next_ld;
                    }
                    if !ok || rem_v < 2 {
                        continue;
                    }
                    match Schedule::from_plan_with_domains(cfg, full_doms, full_folds, grind) {
                        Ok(s) => return Ok(s),
                        Err(e) => last_err = e,
                    }
                }
                Err(last_err)
            };
            // Canonicalize when ZK blinding widens `rounds[0].log_domain` beyond `pre_doms[0]`
            // so re-invoking `PairSchedule::staggered` with the emitted prefix domains is strictly
            // idempotent (`verify_pair_with_rem` checks `*ps == canonical`).
            let mut cur_doms = pre_doms.to_vec();
            for _ in 0..3 {
                let s = try_once(&cur_doms)?;
                let actual: Vec<usize> = s.rounds[..pre_doms.len()].iter().map(|r| r.log_domain).collect();
                if actual == cur_doms {
                    return Ok(s);
                }
                cur_doms = actual;
            }
            Err(ScheduleError::Blinding)
        };

        let single = if is_equal_simple {
            // Preserve the exact `single` tail structure of equal-size `PairSchedule`.
            let mut single_folds = vec![a_prefix_folds[0]];
            single_folds.extend_from_slice(&g_folds);
            let mut single_doms = vec![a_prefix_domains[0]];
            single_doms.extend_from_slice(&g_log_domains);
            let last = single_folds.len() - 1;
            single_folds[last] -= 1;
            if single_folds[last] == 0 {
                single_folds.pop();
                single_doms.pop();
            }
            if single_folds.len() < 2 {
                return Err(ScheduleError::Size);
            }
            // Clamp domain inclusion on `single`'s tail (not used by the pair beyond round 0).
            for i in 0..single_folds.len() - 1 {
                if single_doms[i + 1] < single_doms[i] - single_folds[i] {
                    single_doms[i + 1] = single_doms[i] - single_folds[i];
                }
                if single_doms[i + 1] >= single_doms[i] {
                    single_doms[i + 1] = single_doms[i] - 1;
                }
            }
            Schedule::from_plan_with_domains(
                Config { target_bits: config.target_bits + 1.0, ..config },
                single_doms,
                single_folds,
                grind,
            )?
        } else {
            build_commit_sched(config.num_vars, &a_prefix_domains, &a_prefix_folds)?
        };
        let b_single = if is_equal_simple {
            single.clone()
        } else {
            build_commit_sched(n_b, &[b_d0], &[b_k0])?
        };
        let rem_sched: Option<RemSchedule> = match rem {
            None => None,
            Some((n_r, r_d0, r_k0, merge_g_round)) => {
                if !(1..=8).contains(&r_k0) || merge_g_round == 0 || merge_g_round >= g_folds.len() {
                    return Err(ScheduleError::Size);
                }
                let rs = build_commit_sched(n_r, &[r_d0], &[r_k0])?;
                Some(RemSchedule { merge_g_round, single: rs })
            }
        };

        let regime = config.regime;
        let a_pre = &single.rounds[..prefix_rounds];
        let a_last = a_pre[prefix_rounds - 1];
        let b0 = b_single.rounds[0];

        let a_pre_fold_sum: usize = a_pre.iter().map(|r| r.fold_vars).sum();
        if a_pre_fold_sum >= single.vars || b0.fold_vars >= b_single.vars {
            return Err(ScheduleError::Size);
        }
        let a_merge_vars = single.vars - a_pre_fold_sum;
        let b_merge_vars = b_single.vars - b0.fold_vars;
        if a_merge_vars != b_merge_vars {
            return Err(ScheduleError::Size);
        }
        // Check `G_0`'s domain contains both `A`'s folded domain and `B`'s folded domain.
        let a_folded_log = a_last.log_domain - a_last.fold_vars;
        let b_folded_log = b0.log_domain - b0.fold_vars;
        if g_log_domains[0] < a_folded_log.max(b_folded_log) || g_log_domains[0] > dsig_field::fp::TWO_ADICITY {
            return Err(ScheduleError::Size);
        }

        // Track remaining variables across `g_rounds`, accounting for optional `rem` merge (+1 var).
        let mut cur_vars = a_merge_vars + 1;
        for (i, &kv) in g_folds.iter().enumerate() {
            if let Some(rm) = &rem_sched {
                if rm.merge_g_round == i {
                    let r0 = rm.single.rounds[0];
                    if rm.single.vars <= r0.fold_vars || rm.single.vars - r0.fold_vars != cur_vars {
                        return Err(ScheduleError::Size);
                    }
                    let r_folded_log = r0.log_domain - r0.fold_vars;
                    if g_log_domains[i] < r_folded_log {
                        return Err(ScheduleError::Size);
                    }
                    cur_vars += 1;
                }
            }
            if kv >= cur_vars {
                return Err(ScheduleError::Size);
            }
            cur_vars -= kv;
            if i + 1 < g_folds.len() {
                if g_log_domains[i + 1] >= g_log_domains[i]
                    || g_log_domains[i + 1] < g_log_domains[i] - kv
                    || g_log_domains[i + 1] > dsig_field::fp::TWO_ADICITY
                {
                    return Err(ScheduleError::Size);
                }
            }
        }
        let final_vars = cur_vars;
        if !(2..=8).contains(&final_vars) {
            return Err(ScheduleError::Size);
        }

        let total_folds: usize = a_pre_fold_sum + g_folds.iter().sum::<usize>();
        let k_bound = a_pre_fold_sum
            + 3 * prefix_rounds
            + b0.fold_vars
            + 6
            + rem_sched.as_ref().map_or(0, |rm| rm.single.rounds[0].fold_vars + 4)
            + 1
            + 3
            + g_folds.iter().sum::<usize>()
            + 3 * g_folds.len();
        let target = required_rbr_bits(config.target_bits, k_bound, LOG_QUERY_BUDGET);

        let a_merge_dim = ceil_div_pow2(a_last.dim, a_last.fold_vars);
        let b_merge_dim = ceil_div_pow2(b0.dim, b0.fold_vars);
        let mut dim = 2 * a_merge_dim.max(b_merge_dim);
        let mut g_rounds = Vec::with_capacity(g_folds.len());
        for (i, (&kv, &log_domain)) in g_folds.iter().zip(&g_log_domains).enumerate() {
            if let Some(rm) = &rem_sched {
                if rm.merge_g_round == i {
                    let r0 = rm.single.rounds[0];
                    let r_merge_dim = ceil_div_pow2(r0.dim, r0.fold_vars);
                    dim = 2 * dim.max(r_merge_dim);
                }
            }
            if log_domain <= kv || dim >= (1usize << log_domain) {
                return Err(ScheduleError::Size);
            }
            let rho = max_rate(dim, log_domain, kv);
            // If `rem` merges right after round `i`, charge one extra target bit on round `i` for the merge union bound.
            let round_target = if rem_sched.as_ref().is_some_and(|rm| rm.merge_g_round == i + 1) {
                required_rbr_bits(config.target_bits + 1.0, k_bound, LOG_QUERY_BUDGET)
            } else {
                target
            };
            let (r, t) = choose_round(regime, dim, rho, log_domain, kv, total_folds, false, 1, round_target, grind)
                .ok_or(ScheduleError::Infeasible { round: prefix_rounds + i })?;
            g_rounds.push(RoundSpec {
                fold_vars: kv,
                log_domain,
                dim,
                queries: t,
                ood_next: 0,
                rate: rho,
                delta: r.delta,
                eta: r.eta,
                list: r.list,
                per_query_bits: r.per_query_bits,
                grind_bits: grind,
            });
            dim = ceil_div_pow2(dim, kv);
        }
        let used = a_pre.iter().chain([&b0]).chain(rem_sched.iter().map(|rm| &rm.single.rounds[0])).copied();
        if !dims_exact(&g_rounds) || !dims_exact(&used.collect::<Vec<_>>()) {
            return Err(ScheduleError::Size);
        }
        let final_dim = dim;
        let g_ood = ood_samples(g_rounds[0].list, g_rounds[0].dim, target, 0);
        for i in 0..g_rounds.len() - 1 {
            g_rounds[i].ood_next = ood_samples(g_rounds[i + 1].list, g_rounds[i + 1].dim, target, 0);
        }

        // Collect every RBR term:
        // 1. All terms of `A`'s prefix rounds `0..prefix_rounds` (dropping the last prefix round's Shift/Final, replaced by the merge Shift).
        let mut terms: Vec<RbrTerm> = single
            .terms
            .iter()
            .filter(|t| t.round < prefix_rounds && !(t.round == prefix_rounds - 1 && matches!(t.kind, TermKind::Shift | TermKind::Final)))
            .copied()
            .collect();
        // 2. Round 0 terms of `B` (dropping Shift/Final, replaced by the merge Shift).
        terms.extend(
            b_single
                .terms
                .iter()
                .filter(|t| t.round == 0 && !matches!(t.kind, TermKind::Shift | TermKind::Final))
                .copied(),
        );
        // 3. `xi` batching term and merge Shift term (union bound over `A`'s last prefix tree and `B`'s round-0 tree).
        terms.push(RbrTerm {
            round: prefix_rounds - 1,
            kind: TermKind::Batch,
            bits: FIELD_BITS - (a_last.list.log2() + b0.list.log2()),
        });
        let g0 = &g_rounds[0];
        let qa_bits = a_last.queries as f64 * a_last.per_query_bits + a_last.grind_bits as f64;
        let qb_bits = b0.queries as f64 * b0.per_query_bits + b0.grind_bits as f64;
        let query = sum_bits(qa_bits, qb_bits);
        // Each missing coefficient of the smaller projection is batched as a zero
        // claim. Its power follows the OOD and shift claims, with the same gamma.
        let padding = a_merge_dim.abs_diff(b_merge_dim);
        let comb = FIELD_BITS - (g0.list * (a_last.queries + b0.queries + g_ood + 1 + padding) as f64).log2();
        terms.push(RbrTerm { round: prefix_rounds - 1, kind: TermKind::Shift, bits: sum_bits(query, comb) });
        // 4. Optional `rem` round-0 terms + merge batching/shift terms.
        let mut g_terms = Schedule::terms(regime, &g_rounds, g_ood, false, total_folds, 1);
        if let Some(rm) = &rem_sched {
            let r0 = rm.single.rounds[0];
            let mr = rm.merge_g_round;
            let g_prev = &g_rounds[mr - 1];
            let g_next = &g_rounds[mr];
            terms.extend(
                rm.single
                    .terms
                    .iter()
                    .filter(|t| t.round == 0 && !matches!(t.kind, TermKind::Shift | TermKind::Final))
                    .copied(),
            );
            terms.push(RbrTerm {
                round: prefix_rounds + mr - 1,
                kind: TermKind::Batch,
                bits: FIELD_BITS - (g_prev.list.log2() + r0.list.log2()),
            });
            // Replace round `mr - 1`'s plain Shift term with the merged `(g_prev, rem0)` Shift term.
            g_terms.retain(|t| !(t.round == mr - 1 && t.kind == TermKind::Shift));
            let qg_bits = g_prev.queries as f64 * g_prev.per_query_bits + g_prev.grind_bits as f64;
            let qr_bits = r0.queries as f64 * r0.per_query_bits + r0.grind_bits as f64;
            let q_merge = sum_bits(qg_bits, qr_bits);
            let padding = g_prev.folded_dim().abs_diff(r0.folded_dim());
            let comb_merge = FIELD_BITS - (g_next.list * (g_prev.queries + r0.queries + g_prev.ood_next + 1 + padding) as f64).log2();
            terms.push(RbrTerm { round: prefix_rounds + mr - 1, kind: TermKind::Shift, bits: sum_bits(q_merge, comb_merge) });
        }
        terms.extend(g_terms.into_iter().map(|t| RbrTerm { round: t.round + prefix_rounds, ..t }));

        let rbr_bits = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
        let a_pre_challenges = (single.ood0 > 0) as usize
            + 1
            + config.zk as usize
            + a_pre[..prefix_rounds - 1]
                .iter()
                .map(|r| r.fold_vars + (r.ood_next > 0) as usize + 2)
                .sum::<usize>()
            + a_pre[prefix_rounds - 1].fold_vars;
        let challenge_rounds = a_pre_challenges
            + ((b_single.ood0 > 0) as usize + 1 + b0.fold_vars + config.zk as usize)
            + rem_sched.as_ref().map_or(0, |rm| {
                (rm.single.ood0 > 0) as usize + 1 + rm.single.rounds[0].fold_vars + config.zk as usize + 1
            })
            + 1
            + Schedule::challenge_rounds(&g_rounds, g_ood, false);
        if challenge_rounds > k_bound {
            return Err(ScheduleError::QromHypotheses);
        }
        let verifier_queries: usize = a_pre.iter().map(|r| r.queries).sum::<usize>()
            + b0.queries
            + rem_sched.as_ref().map_or(0, |rm| rm.single.rounds[0].queries)
            + g_rounds.iter().map(|r| r.queries).sum::<usize>();
        let max_depth = g_rounds
            .iter()
            .chain(a_pre.iter())
            .chain([&b0])
            .chain(rem_sched.iter().map(|rm| &rm.single.rounds[0]))
            .map(|r| r.log_domain - r.fold_vars)
            .max()
            .unwrap_or(0);
        if challenge_rounds >= 1 << 9 || verifier_queries + challenge_rounds > 1 << 15 || max_depth > 28 {
            return Err(ScheduleError::QromHypotheses);
        }
        let mut s = Self {
            config,
            single,
            b_single,
            prefix_rounds,
            rem: rem_sched,
            g_rounds,
            g_ood,
            final_vars,
            final_dim,
            terms,
            required_rbr_bits: target,
            rbr_bits,
            qrom_bits: qrom_bits(rbr_bits, challenge_rounds, LOG_QUERY_BUDGET),
            challenge_rounds,
            proof_bytes_max: 0,
        };
        s.proof_bytes_max = s.proof_bytes_bound();
        if s.rbr_bits < s.required_rbr_bits || s.qrom_bits < config.target_bits {
            return Err(ScheduleError::Infeasible { round: prefix_rounds + s.g_rounds.len() - 1 });
        }
        Ok(s)
    }

    /// Automatic canonical search for the smallest proven staggered schedule for `(n_a, n_b)`
    /// (`n_a >= n_b`, zero-knowledge mode) with optional split-batch remainder `n_rem` and `grind`
    /// bits of proof of work at `Standard128` (`128`-bit QROM at `2^64` queries).
    pub fn staggered_auto(n_a: usize, n_b: usize, n_rem: Option<usize>, grind: usize) -> Result<Self, ScheduleError> {
        Self::staggered_auto_for_tier(n_a, n_b, n_rem, grind, crate::SecurityTier::Standard128)
    }

    /// Automatic canonical search for the smallest proven staggered schedule at `tier`
    /// ([`crate::SecurityTier::Everyday80`] default or [`crate::SecurityTier::Standard128`] reference).
    pub fn staggered_auto_for_tier(
        n_a: usize,
        n_b: usize,
        n_rem: Option<usize>,
        grind: usize,
        tier: crate::SecurityTier,
    ) -> Result<Self, ScheduleError> {
        let target_bits = tier.config_target_bits();
        // Rebuild these measured geometries through the usual soundness and hiding checks.
        if tier == crate::SecurityTier::Standard128 {
            let linked_cfg = Config { num_vars: n_a, fold: DEFAULT_FOLD, regime: Regime::JohnsonLinear,
                target_bits, zk: true };
            match (n_a, n_b, n_rem, grind) {
                // DSIG call-tree JSON. Cold readers rebuild this exact plan instead
                // of repeating the full search on each fresh verifier instance.
                (21, 21, Some(18), 16) => return Self::staggered(linked_cfg, vec![24], vec![5], n_b, 24, 5,
                    Some((18, 21, 4, 1)), vec![23, 22, 21], vec![3, 4, 4], grind),
                (21, 19, Some(14), 16) => return Self::staggered(linked_cfg, vec![25], vec![5], n_b, 25, 3,
                    Some((14, 21, 3, 2)), vec![24, 23, 22, 19], vec![3, 3, 3, 2], grind),
                (20, 20, Some(18), 16) => return Self::staggered(linked_cfg, vec![24], vec![4], n_b, 24, 4,
                    Some((18, 21, 4, 1)), vec![23, 22, 21, 20], vec![3, 3, 3, 2], grind),
                (20, 17, Some(13), 16 | 22 | 24) => return Self::staggered(linked_cfg, vec![26], vec![6], n_b, 24, 3,
                    Some((13, 20, 4, 2)), vec![23, 22, 21], vec![3, 3, 3], grind),
                _ => {}
            }
        }
        if n_b > n_a {
            return Err(ScheduleError::Size);
        }
        // Fast path: equal size with no remainder and standard grind uses shipped `PAIR_PLANS`.
        if n_a == n_b && n_rem.is_none() && grind == DEFAULT_GRIND_BITS {
            if let Some(p) = crate::plans::pair_plan(n_a) {
                let cfg = Config { num_vars: n_a, fold: DEFAULT_FOLD, regime: p.regime, target_bits, zk: true };
                if let Ok(s) = Self::with_domains_grinding(
                    cfg,
                    p.log_domain0,
                    p.k0,
                    p.g_log_domains.to_vec(),
                    p.g_folds.to_vec(),
                    p.grind_bits,
                ) {
                    return Ok(s);
                }
            }
        }
        Self::search_staggered(n_a, n_b, n_rem, grind, target_bits)
    }

    // Separate the canonical fallback from the fast paths so tests can
    // recompute a pinned geometry through the original search.
    fn search_staggered(
        n_a: usize,
        n_b: usize,
        n_rem: Option<usize>,
        grind: usize,
        target_bits: f64,
    ) -> Result<Self, ScheduleError> {
        let mut best: Option<PairSchedule> = None;
        let regimes = [Regime::JohnsonLinear, Regime::UniqueDecoding];
        let vars_a = n_a + 1;
        let vars_b = n_b + 1;
        let delta = vars_a - vars_b;

        let extra_a_range: &[usize] = if n_a <= 20 {
            &[2, 3, 4]
        } else if n_a == 21 {
            &[2, 3]
        } else {
            &[2]
        };
        let extra_b_range: &[usize] = if n_b <= 20 {
            &[2, 3, 4]
        } else if n_b == 21 {
            &[2, 3]
        } else {
            &[2]
        };

        for regime in regimes {
            // Skip UniqueDecoding if JohnsonLinear already found a valid schedule.
            if regime == Regime::UniqueDecoding && best.is_some() {
                break;
            }
            let cfg = Config { num_vars: n_a, fold: DEFAULT_FOLD, regime, target_bits, zk: true };
            for &ea in extra_a_range {
                let da0 = n_a + ea;
                for &eb in extra_b_range {
                    let db0 = n_b + eb;
                    // Build candidate `(a_prefix_domains, a_prefix_folds, b_k0)` reaching `m_merge = vars_b - b_k0`.
                    let mut pre_cands: Vec<(Vec<usize>, Vec<usize>, usize)> = Vec::new();
                    for b_k0 in 2..=6usize {
                        if b_k0 >= vars_b {
                            continue;
                        }
                        let need_a = delta + b_k0;
                        if (2..=7).contains(&need_a) && da0 > need_a {
                            pre_cands.push((vec![da0], vec![need_a], b_k0));
                        } else if need_a > 7 {
                            // 2-round prefix on A (or 3-round for huge delta).
                            for k0 in 4..=7usize {
                                if k0 >= need_a || da0 <= k0 {
                                    continue;
                                }
                                let rem_a = need_a - k0;
                                if (2..=6).contains(&rem_a) {
                                    let d1 = (da0 - 1).max(da0 - k0);
                                    if d1 > rem_a {
                                        pre_cands.push((vec![da0, d1], vec![k0, rem_a], b_k0));
                                    }
                                } else if rem_a > 6 {
                                    for k1 in 3..=6usize {
                                        if k1 >= rem_a {
                                            continue;
                                        }
                                        let k2 = rem_a - k1;
                                        if (2..=6).contains(&k2) {
                                            let d1 = da0 - 1;
                                            let d2 = d1 - 1;
                                            if d2 > k2 {
                                                pre_cands.push((vec![da0, d1, d2], vec![k0, k1, k2], b_k0));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    for (a_doms, a_folds, b_k0) in pre_cands {
                        let m_merge = vars_b - b_k0;
                        let g_vars0 = m_merge + 1;
                        let a_folded = *a_doms.last().unwrap() - *a_folds.last().unwrap();
                        let b_folded = db0 - b_k0;
                        let g_d0_min = a_folded.max(b_folded);
                        let g_d0_default = (*a_doms.last().unwrap() - 1).max(g_d0_min);

                        // Candidate `g_folds` + optional `rem` placement.
                        let mut g_cands: Vec<(Vec<usize>, Option<(usize, usize, usize, usize)>)> = Vec::new();
                        if let Some(nr) = n_rem {
                            let vars_r = nr + 1;
                            let dr0 = nr + if nr <= 21 { 3 } else { 2 };
                            // Try merging `rem` at `merge_g_round = 1` (after `g_folds[0]`) or `2`.
                            for r_k0 in 3..=6usize {
                                if r_k0 >= vars_r {
                                    continue;
                                }
                                let m_rem = vars_r - r_k0;
                                // Merge at g_round 1: `g_vars0 - gf0 == m_rem`.
                                if g_vars0 > m_rem {
                                    let gf0 = g_vars0 - m_rem;
                                    if (2..=6).contains(&gf0) {
                                        let after = m_rem + 1; // +1 selector bit from stacking rem
                                        for tail in tail_fold_plans(after) {
                                            let mut gf = vec![gf0];
                                            gf.extend(tail);
                                            g_cands.push((gf, Some((nr, dr0, r_k0, 1))));
                                        }
                                    }
                                }
                                // Merge at g_round 2: `g_vars0 - gf0 - gf1 == m_rem`.
                                if g_vars0 > m_rem + 3 {
                                    let sum01 = g_vars0 - m_rem;
                                    for gf0 in 3..=5usize {
                                        if sum01 > gf0 {
                                            let gf1 = sum01 - gf0;
                                            if (2..=5).contains(&gf1) {
                                                let after = m_rem + 1;
                                                for tail in tail_fold_plans(after) {
                                                    let mut gf = vec![gf0, gf1];
                                                    gf.extend(tail);
                                                    g_cands.push((gf, Some((nr, dr0, r_k0, 2))));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else {
                            for gf in tail_fold_plans(g_vars0) {
                                g_cands.push((gf, None));
                            }
                        }

                        for (g_folds, rem_opt) in g_cands {
                            for cap in [None, Some(9), Some(7), Some(5), Some(4)] {
                                let mut g_doms = Schedule::adaptive_domains(g_vars0, g_d0_default, &g_folds, cap);
                                if let Some((_, dr0, r_k0, mr)) = rem_opt {
                                    let r_folded = dr0 - r_k0;
                                    if g_doms[mr] < r_folded {
                                        continue;
                                    }
                                }
                                // Ensure valid domain steps even if adaptive_domains hit floor.
                                let mut ok_doms = g_doms[0] >= g_d0_min;
                                for i in 0..g_doms.len() {
                                    if g_doms[i] <= g_folds[i] {
                                        ok_doms = false;
                                        break;
                                    }
                                    if i + 1 < g_doms.len()
                                        && (g_doms[i + 1] >= g_doms[i] || g_doms[i + 1] < g_doms[i] - g_folds[i])
                                    {
                                        g_doms[i + 1] = (g_doms[i] - 1).max(g_doms[i] - g_folds[i]);
                                    }
                                }
                                if !ok_doms {
                                    continue;
                                }
                                if let Ok(s) = Self::staggered(
                                    cfg,
                                    a_doms.clone(),
                                    a_folds.clone(),
                                    n_b,
                                    db0,
                                    b_k0,
                                    rem_opt,
                                    g_doms,
                                    g_folds.clone(),
                                    grind,
                                ) {
                                    if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                                        best = Some(s);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        best.ok_or(ScheduleError::Infeasible { round: 0 })
    }

    /// An upper bound on [`crate::pair::PairProof::to_bytes`]: exact except for the Merkle
    /// siblings, which take their worst case.
    pub fn proof_bytes_bound(&self) -> usize {
        let zk = self.config.zk;
        let round0_bytes = |s: &Schedule| -> usize {
            let r0 = s.rounds[0];
            let q0 = r0.queries.min(r0.fibers());
            let leaf0 = 1usize << r0.fold_vars;
            let mut one = 4 + EXT_BYTES * s.ood0 + 4 + 2 * EXT_BYTES * r0.fold_vars + 1 + if zk { EXT_BYTES } else { 0 } + 16;
            one += 8 * leaf0 * q0 + if zk { (EXT_BYTES + SALT_BYTES) * q0 } else { 0 };
            one += DIGEST_BYTES * max_siblings(q0, r0.log_domain - r0.fold_vars);
            one
        };
        let mut bytes = round0_bytes(&self.single) + round0_bytes(&self.b_single) + 4 + 1;
        // Any extra staggered prefix rounds on `A` (`1..prefix_rounds`):
        if self.prefix_rounds > 1 {
            for r in &self.single.rounds[1..self.prefix_rounds] {
                let q = r.queries.min(r.fibers());
                bytes += 4 + 2 * EXT_BYTES * r.fold_vars + 1 + 1 + DIGEST_BYTES + 4 + EXT_BYTES * r.ood_next + 16;
                bytes += EXT_BYTES * (1usize << r.fold_vars) * q;
                bytes += DIGEST_BYTES * max_siblings(q, r.log_domain - r.fold_vars);
            }
        }
        // Optional third remainder commitment's round 0:
        if let Some(rm) = &self.rem {
            bytes += round0_bytes(&rm.single);
        }
        bytes += DIGEST_BYTES + 4 + EXT_BYTES * self.g_ood + 4;
        let last = self.g_rounds.len() - 1;
        for (i, r) in self.g_rounds.iter().enumerate() {
            let q = r.queries.min(r.fibers());
            let leaf = 1usize << r.fold_vars;
            let sent = if i == last { leaf - 1 } else { leaf };
            bytes += 4 + 2 * EXT_BYTES * r.fold_vars + 1 + 1 + if i < last { DIGEST_BYTES } else { 0 };
            bytes += 4 + EXT_BYTES * r.ood_next + 16;
            bytes += EXT_BYTES * sent * q;
            bytes += DIGEST_BYTES * max_siblings(q, r.log_domain - r.fold_vars);
        }
        // Nonces: one per prefix round (merging round shares one nonce for A + B) plus one per G round.
        let n_nonces = self.prefix_rounds + self.g_rounds.len();
        bytes + 4 + EXT_BYTES * self.final_dim + grinding_nonce_bytes(n_nonces, self.single.rounds[0].grind_bits)
    }

    /// The weakest term.
    pub fn weakest(&self) -> RbrTerm {
        *self.terms.iter().min_by(|a, b| a.bits.total_cmp(&b.bits)).expect("terms")
    }

    /// Every number the pair protocol depends on.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-whir/pair/v2".to_vec();
        out.extend_from_slice(&crate::params::WhirParams { schedule: self.single.clone() }.descriptor());
        out.extend_from_slice(&crate::params::WhirParams { schedule: self.b_single.clone() }.descriptor());
        let put = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
        put(&mut out, self.prefix_rounds);
        match &self.rem {
            None => out.push(0),
            Some(rm) => {
                out.push(1);
                put(&mut out, rm.merge_g_round);
                out.extend_from_slice(&crate::params::WhirParams { schedule: rm.single.clone() }.descriptor());
            }
        }
        put(&mut out, self.g_ood);
        put(&mut out, self.g_rounds.len());
        for r in &self.g_rounds {
            put(&mut out, r.fold_vars);
            put(&mut out, r.log_domain);
            put(&mut out, r.dim);
            put(&mut out, r.queries);
            put(&mut out, r.ood_next);
        }
        put(&mut out, self.final_vars);
        put(&mut out, self.final_dim);
        let grinds = self.single.rounds.iter().chain(&self.g_rounds).any(|r| r.grind_bits > 0);
        if grinds {
            out.extend_from_slice(b"whir/pow");
            for r in &self.g_rounds {
                out.extend_from_slice(&(r.grind_bits as u64).to_le_bytes());
            }
        }
        out
    }
}

/// Compact set of candidate fold sequences reducing `vars` down to `final_vars in 2..=8`.
fn tail_fold_plans(vars: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    fn rec(rem: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if (2..=8).contains(&rem) && !cur.is_empty() {
            out.push(cur.clone());
        }
        if cur.len() >= 5 || rem <= 2 {
            return;
        }
        for k in 2..=5usize {
            if rem > k && rem - k >= 2 {
                cur.push(k);
                rec(rem - k, cur, out);
                cur.pop();
            }
        }
    }
    rec(vars, &mut Vec::new(), &mut out);
    // Fallback for small `vars` where fold=1 is needed.
    if out.is_empty() && vars > 2 {
        out.push(vec![vars - 2]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn calltree_preset_matches_canonical_search() {
        let tier = crate::SecurityTier::Standard128;
        let preset = PairSchedule::staggered_auto_for_tier(21, 21, Some(18), 16, tier).unwrap();
        let optimum = PairSchedule::search_staggered(21, 21, Some(18), 16, tier.config_target_bits()).unwrap();
        assert_eq!(preset.descriptor(), optimum.descriptor());
        assert_eq!(preset, optimum);
    }

    fn close(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() <= tol
    }

    #[test]
    fn envelope_matches_hand_values() {
        assert!(close(sum_bits(10.0, 10.0), 9.0, 1e-12));
        assert_eq!(sum_bits(7.0, f64::INFINITY), 7.0);
        // 128 + 2*64 + log2(320) + 0.023 = 264.345 bits of RBR security for 128-bit QROM soundness
        // (with 400-bit Merkle BHT term 6380 * t^3 / 2^400 ~ 2^-195.36 included inside qrom_bits).
        let need = required_rbr_bits(128.0, 60, 64.0);
        assert!(close(need, 264.345, 1e-9), "{need}");
        assert!(close(qrom_bits(264.345, 60, 64.0), 128.0, 1e-9));
        assert!(close(qrom_merkle_preimage_bits(64.0), 272.0, 1e-9));
        assert!(close(classical_bits(264.345, 64.0), 200.345, 1e-9));
    }

    #[test]
    fn radii_match_hand_values() {
        let u = radius(Regime::UniqueDecoding, 0.5, 20, 0.0, 0);
        assert!(close(u.delta, 0.25, 1e-15) && close(u.per_query_bits, 0.415_037_499_278_843_8, 1e-12));
        assert!(close(u.mca_bits, FIELD_BITS - 20.0, 1e-12) && u.list == 1.0);
        // Johnson at rho = 1/4, eta = 0.05 on 2^10 points: delta 0.45, -log2(0.55), list
        // ceil(1 / (2 * 0.05 * 0.5)) = 20, m = 5, err* = 5.5^7 2^20 / (3 * 2^-3) / |E|.
        let j = radius(Regime::Johnson, 0.25, 10, 0.05, 0);
        assert!(close(j.delta, 0.45, 1e-12) && close(j.per_query_bits, 0.862_496_476_250_065, 1e-12));
        assert_eq!(j.list, 20.0);
        assert!(close(j.mca_bits, 266.310_941_170_260_1, 1e-9), "{}", j.mca_bits);
    }

    /// [DKT26] Theorem 5.12 at rate 1/4 on 2^10 points (`D = 255`), agreement 0.55: `rho_- =
    /// 255/1024`, `eta_0 = 0.55 - sqrt(rho_-) = 0.05098`, `m = 5`, `|E| < 8 * 2^10 * 5.5^3 / (3
    /// rho_-) = 2^20.79898`. Charging `rho = 1/4` in the denominator (the calculator before this
    /// test) gives 2^20.79333 and credits 0.0056 bits the theorem does not give.
    #[test]
    fn johnson_linear_charges_rho_minus() {
        let j = radius(Regime::JohnsonLinear, 0.25, 10, 0.05, 0);
        assert!(close(j.mca_bits, FIELD_BITS - 20.798_978_918_331_876, 1e-9), "{}", j.mca_bits);
        assert!(j.mca_bits < FIELD_BITS - 20.793_332_355_190_735 - 0.005);
        // The codes met while folding: `ceil(d / 2^j) - 1 <= (d - 1) / 2^j`, so `rho_-` never
        // grows and the domain halves, and for this bound the unfolded code is always the
        // weakest (`codes_mca_bits` takes the minimum anyway; the Johnson bound's `rho^(-3/2)`
        // uses `dim / n`, which rounding can raise). At `dim = 2^9 + 1` on `2^10` points folded
        // by 2 the minimum is the round-0 code's own bound.
        let (rho, eta) = (513.0 / 1024.0, 0.75 - (513.0f64 / 1024.0).sqrt());
        let round0 = radius(Regime::JohnsonLinear, rho, 10, eta, 0).mca_bits;
        let all = codes_mca_bits(Regime::JohnsonLinear, 513, 10, 2, rho, eta, 0);
        assert_eq!(all, round0);
    }

    /// At rate 1/2: Johnson (eta -> 0) needs 256 queries for 128 bits, unique decoding 309, and
    /// Chai–Fan, whose factor 1 - delta/2 exceeds (1 + rho)/2 for every admissible delta, 310.
    /// At the QROM level (264.345 RBR bits) the counts are 637 (unique) and 640 (Chai–Fan).
    #[test]
    fn chai_fan_is_dominated_by_unique_decoding() {
        let inf = f64::INFINITY;
        let j = 0.5; // -log2 sqrt(1/2), the Johnson limit
        assert_eq!(min_queries(j, inf, 128.0), Some(256));
        let u = radius(Regime::UniqueDecoding, 0.5, 20, 0.0, 0).per_query_bits;
        let c = radius(Regime::ChaiFan, 0.5, 20, 0.0, 10).per_query_bits;
        assert_eq!(min_queries(u, inf, 128.0), Some(309));
        assert_eq!(min_queries(c, inf, 128.0), Some(310));
        assert_eq!(min_queries(u, 284.0, 264.345), Some(637));
        assert_eq!(min_queries(c, 284.0, 264.345), Some(640));
        for k in 1..64 {
            let rho = k as f64 / 64.0;
            let u = radius(Regime::UniqueDecoding, rho, 20, 0.0, 0).per_query_bits;
            let c = radius(Regime::ChaiFan, rho, 20, 0.0, 10).per_query_bits;
            assert!(c < u && u < -(rho.sqrt()).log2(), "rho={rho}");
        }
    }

    #[test]
    fn johnson_field_terms_cap_the_rbr_level() {
        // Best Johnson err* on 2^17 points at rate 1/2 (m = 3): 304.942 - (7 log2 3.5 + 34 -
        // log2 3 + 0.75) = 258.375 bits < 264.345, so n = 16 is infeasible at the QROM target.
        let best = radius(Regime::Johnson, 0.5, 17, 0.5f64.sqrt() / 6.0, 0);
        assert!(close(best.mca_bits, 258.375_478_046_317_9, 1e-9));
        let cfg = Config { num_vars: 16, fold: 4, regime: Regime::Johnson, target_bits: 128.0, zk: false };
        assert_eq!(Schedule::new(cfg), Err(ScheduleError::Infeasible { round: 0 }));
        // At a classical-only target it is feasible and cheaper per query than unique decoding.
        let low = Schedule::new(Config { target_bits: 40.0, ..cfg }).unwrap();
        let uniq = Schedule::new(Config { target_bits: 40.0, regime: Regime::UniqueDecoding, ..cfg }).unwrap();
        assert!(low.rounds[0].queries < uniq.rounds[0].queries);
    }

    #[test]
    fn default_schedules_are_pinned() {
        // The fixed-fold unique-decoding schedules (what `WhirParams::new` shipped before
        // `crate::plans`).
        let ud = |zk| Schedule::new(Config { num_vars: 20, fold: 4, regime: Regime::UniqueDecoding, target_bits: 128.0, zk });
        let s = ud(true).unwrap();
        assert_eq!(s.config.regime, Regime::UniqueDecoding);
        assert_eq!(s.vars, 21);
        assert_eq!(s.rounds.iter().map(|r| r.fold_vars).collect::<Vec<_>>(), [4, 4, 4, 3]);
        assert_eq!(s.rounds.iter().map(|r| r.queries).collect::<Vec<_>>(), [661, 291, 268, 265]);
        // 2^4 (661 + 5 * 2) = 10,736 cells, raised so that 2^20 + b is a multiple of 2^15 (the
        // folds): b = 2^15 and rate (2^20 + 2^15) / 2^21; every round's dimension is exact.
        assert_eq!(s.blind_cells, 32_768);
        assert!(close(s.rounds[0].rate, (1048576.0 + 32768.0) / 2097152.0, 1e-12));
        assert_eq!(s.rounds.iter().map(|r| r.dim).collect::<Vec<_>>(), [33 << 15, 33 << 11, 33 << 7, 33 << 3]);
        assert_eq!((s.ood0, s.final_dim, s.mask_dim), (2, 33, 33 << 11));
        assert!(s.rbr_bits >= s.required_rbr_bits && s.qrom_bits >= 128.0);
        let plain = ud(false).unwrap();
        assert_eq!(plain.rounds.iter().map(|r| r.queries).collect::<Vec<_>>(), [637, 290, 268, 265]);
        assert_eq!((plain.ood0, plain.blind_cells, plain.rounds[0].rate), (0, 0, 0.5));
        // Every term of every shipped schedule meets the requirement.
        for n in [10, 14, 18, 22, 24] {
            for zk in [false, true] {
                let s = Schedule::shipped(n, zk).unwrap();
                assert!(s.terms.iter().all(|t| t.bits >= s.required_rbr_bits), "n={n} zk={zk}");
            }
        }
    }

    #[test]
    fn sibling_bound() {
        assert_eq!(max_siblings(1, 10), 10);
        assert_eq!(max_siblings(2, 3), 4);
        assert_eq!(max_siblings(4, 3), 4);
        assert_eq!(max_siblings(8, 3), 0);
        assert_eq!(fold_sizes(21, 4), [4, 4, 4, 3]);
        assert_eq!(fold_sizes(11, 4), [4, 1]);
    }

    #[test]
    fn carolan_majenz_cpo_sponge_bound_closes_indifferentiability_gap() {
        // Black-box sponge indifferentiability `q^9 * 2^{-c/4}` (`c = 512` => `2^-128`) hits 1 at `q = 2^(128/9) < 2^15`.
        let bb_indiff_bits_at_2_15 = 512.0 / 4.0 - 9.0 * 15.0;
        assert!(bb_indiff_bits_at_2_15 < 0.0);

        // Carolan & Majenz (`arXiv:2609.28469` Theorem 5.5) direct CPO sponge bounds for d = 400 at `q = 2^64`:
        // `T = 2*(2^64 + 2^15) ~ 2^65`: preimage `64 * T^2 / 2^400 = 2^(6 + 130 - 400) = 2^-264.0`,
        // collision `32 * T^3 / 2^400 = 2^(5 + 195 - 400) = 2^-200.0`.
        let col = qipm_sponge_collision_bits(64.0, 1 << 15);
        let pre = qipm_sponge_preimage_bits(64.0, 1 << 15);
        assert!(close(col, 200.0, 1e-6), "col={col}");
        assert!(close(pre, 264.0, 1e-6), "pre={pre}");
        let cpo = qrom_cpo_bits(264.345, 60, 64.0, 1 << 15);
        assert!(close(cpo, 128.0, 1e-6), "cpo={cpo}");
    }

    #[test]
    fn optimized_schedules_cut_proof_bytes_at_n20_and_n24() {
        let s20_ud = Schedule::optimized(20, Regime::UniqueDecoding, 128.0, false).unwrap();
        assert!(s20_ud.proof_bytes_max <= 700 * 1024, "n=20 UD opt={}", s20_ud.proof_bytes_max);
        assert!(s20_ud.qrom_bits >= 128.0);

        let s20_jl = Schedule::optimized(20, Regime::JohnsonLinear, 128.0, false).unwrap();
        assert!(s20_jl.proof_bytes_max <= 280 * 1024, "n=20 JL opt={}", s20_jl.proof_bytes_max);
        assert!(s20_jl.qrom_bits >= 128.0);

        let s24_jl = Schedule::optimized(24, Regime::JohnsonLinear, 128.0, false).unwrap();
        assert!(s24_jl.proof_bytes_max <= 460 * 1024, "n=24 JL opt={}", s24_jl.proof_bytes_max);
        assert!(s24_jl.qrom_bits >= 128.0);
    }

    #[test]
    fn grinding_buys_its_bits_on_the_query_term_only() {
        // Unique decoding at rate 1/2: 0.415 bits a query; 20 bits of work cover 49 queries.
        let u = radius(Regime::UniqueDecoding, 0.5, 20, 0.0, 0).per_query_bits;
        let inf = f64::INFINITY;
        assert_eq!(min_queries_grinding(u, inf, 264.345, 0), min_queries(u, inf, 264.345));
        assert_eq!(min_queries_grinding(u, inf, 264.345, 20), min_queries(u, inf, 244.345));
        assert_eq!(min_queries(u, inf, 264.345), Some(637));
        assert_eq!(min_queries(u, inf, 244.345), Some(589));
        // The field share is not behind the proof of work.
        assert_eq!(min_queries_grinding(u, 264.0, 264.345, 30), None);

        // Without zero knowledge the dimensions do not depend on the queries, so every term but
        // the query terms must stay put.
        let p = crate::plans::plan(20, false).unwrap();
        let cfg = Config { num_vars: 20, fold: DEFAULT_FOLD, regime: p.regime, target_bits: DEFAULT_TARGET_BITS, zk: false };
        let plain = Schedule::from_plan_with_domains(cfg, p.log_domains.to_vec(), p.folds.to_vec(), 0).unwrap();
        assert_eq!(Schedule::from_plan_with_domains(cfg, p.log_domains.to_vec(), p.folds.to_vec(), 0).unwrap(), plain);
        assert_eq!(Schedule::from_plan_with_domains(cfg, p.log_domains.to_vec(), p.folds.to_vec(), MAX_GRIND_BITS + 1), Err(ScheduleError::Grinding));
        let g = Schedule::from_plan_with_domains(cfg, p.log_domains.to_vec(), p.folds.to_vec(), 20).unwrap();
        assert!(g.rbr_bits >= g.required_rbr_bits && g.qrom_bits >= DEFAULT_TARGET_BITS);
        assert_eq!(g.challenge_rounds, plain.challenge_rounds, "the nonce adds no challenge round");
        for (a, b) in g.terms.iter().zip(&plain.terms) {
            assert_eq!((a.round, a.kind), (b.round, b.kind));
            match a.kind {
                TermKind::Shift | TermKind::Final => {}
                // Every other term is a field-size term and does not move.
                _ => assert_eq!(a.bits, b.bits, "{a:?}"),
            }
        }
        // Each round's query count is the least that meets the target with the 20 bits: one
        // query fewer and the round's query term falls below it.
        for (i, r) in g.rounds.iter().enumerate() {
            let mut short = g.rounds.clone();
            short[i].queries -= 1;
            let terms = Schedule::terms(cfg.regime, &short, g.ood0, false, g.rounds.iter().map(|r| r.fold_vars).sum(), 1);
            let rbr = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
            assert!(rbr < g.required_rbr_bits, "round {i}: {} queries are not the least", r.queries);
            // And without the grinding bits the round's own count is short of the target.
            let mut unground = g.rounds.clone();
            unground[i].grind_bits = 0;
            let terms = Schedule::terms(cfg.regime, &unground, g.ood0, false, g.rounds.iter().map(|r| r.fold_vars).sum(), 1);
            assert!(terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min) < g.required_rbr_bits);
        }
        assert!(g.proof_bytes_max < plain.proof_bytes_max);
    }

    #[test]
    fn everyday80_and_standard128_tiers_meet_formalized_bounds() {
        use crate::SecurityTier;
        assert_eq!(SecurityTier::default(), SecurityTier::Everyday80);

        // Exact query counts formalized in `lean/Dsig/ConcreteSecurity/SecurityTier.lean`
        // (`everyday80ZkRows`, `n = 8..=20`, JohnsonLinear, grind = 16).
        let lean_everyday80_queries: &[(usize, &[usize])] = &[
            (8, &[57, 57]),
            (9, &[63, 63]),
            (10, &[74]),
            (11, &[87, 56]),
            (12, &[87, 47]),
            (13, &[82, 46]),
            (14, &[79, 45]),
            (15, &[79, 39]),
            (16, &[78, 39]),
            (17, &[77, 39, 31]),
            (18, &[77, 39, 31]),
            (19, &[77, 39, 31]),
            (20, &[77, 39, 28]),
        ];
        for &(n, expected_q) in lean_everyday80_queries {
            let s80 = Schedule::for_tier(n, true, SecurityTier::Everyday80).unwrap();
            let s128 = Schedule::for_tier(n, true, SecurityTier::Standard128).unwrap();
            let got_q: Vec<usize> = s80.rounds.iter().map(|r| r.queries).collect();
            assert_eq!(got_q, expected_q, "Everyday80 n={n} queries must match Lean SecurityTier.everyday80ZkRows");
            let qrom80 = qrom_bits(s80.rbr_bits, s80.challenge_rounds, SecurityTier::Everyday80.log_quantum_queries());
            assert!(qrom80 >= 80.0, "Everyday80 n={n} qrom@2^40={qrom80}");
            assert!(s80.classical_bits >= 104.0, "Everyday80 n={n} rom@2^64={}", s80.classical_bits);
            assert!(s128.qrom_bits >= 128.0, "Standard128 n={n} qrom@2^64={}", s128.qrom_bits);
            assert!(s128.classical_bits >= 200.0, "Standard128 n={n} rom@2^64={}", s128.classical_bits);
            assert!(
                s80.proof_bytes_max < s128.proof_bytes_max,
                "Everyday80 n={n} ({}) must be smaller than Standard128 ({})",
                s80.proof_bytes_max,
                s128.proof_bytes_max
            );
        }

        // Staggered pair tier comparison.
        let p80 = crate::pair::PairParams::staggered_for_tier(14, 13, None, SecurityTier::Everyday80).unwrap();
        let p128 = crate::pair::PairParams::staggered_for_tier(14, 13, None, SecurityTier::Standard128).unwrap();
        let pq80 = qrom_bits(p80.schedule.rbr_bits, p80.schedule.challenge_rounds, 40.0);
        assert!(pq80 >= 80.0, "pair Everyday80 qrom@2^40={pq80}");
        assert!(classical_bits(p80.schedule.rbr_bits, LOG_QUERY_BUDGET) >= 104.0);
        assert!(p128.schedule.qrom_bits >= 128.0);
        assert!(p80.schedule.proof_bytes_max < p128.schedule.proof_bytes_max);
    }
}
