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
/// Merkle digest length in bits.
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
/// Default security target: QROM bits at `2^64` queries.
pub const DEFAULT_TARGET_BITS: f64 = 128.0;
/// Bytes of a Merkle digest, salt, tree nonce and extension element on the wire.
pub const DIGEST_BYTES: usize = 50;
pub const SALT_BYTES: usize = 32;
pub const EXT_BYTES: usize = 40;

/// A proximity regime (see the module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Regime {
    UniqueDecoding,
    Johnson,
    /// Linear-`n` mutual correlated agreement up to Johnson: Dao–Kominers–Thaler
    /// (`ePrint 2026/2056` Theorem 5.12, extending `[BCHKS25]` STOC 2026, formalized in ArkLib
    /// `a5aa267` as `ReedSolomon.johnson_lineMCA_probability`):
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

/// QROM bits at `2^log_t` queries for an RBR error of `2^-rbr` over `k` challenge rounds.
pub fn qrom_bits(rbr: f64, k: usize, log_t: f64) -> f64 {
    // log2((t + k + 1)(t + k)) <= 2 log_t + (2k + 1) / (t ln 2), the excess far below f64 ulp;
    // it is added anyway as an explicit upper bound.
    let pair = 2.0 * log_t + (2.0 * k as f64 + 1.0) * (-log_t).exp2() * std::f64::consts::LOG2_E;
    let rbr_term = rbr - QROM_RBR_CONST - pair;
    let merkle_term = DIGEST_BITS - QROM_MERKLE_CONST - 3.0 * log_t;
    sum_bits(rbr_term, merkle_term) - QROM_ROUND_SLACK
}

/// Two-way Quantum Invertible Permutation Model (`QIPM`) sponge collision bound in bits (`-log2 p_col`)
/// for `TurboSHAKE256` with 400-bit output (`d = 400`, `c = 512`, `b = 1600`), from Carolan & Majenz
/// (*Compressed Permutation Oracles Revisited*, `arXiv:2609.28469` / `ePrint 2026/2135`, Theorem 5.5,
/// Eq. 94, valid for `T <= 2^798`):
///
/// `p_col <= 32 * T^3 / 2^400 + 128 * T^3 / 2^512 + 32768 * T^2 / 2^1600`, where `T = 2*q + 2*L`
/// (`q = 2^log_q` adversary permutation queries, `L` verifier sponge blocks, factor `2` from standard
/// XOR <-> swap oracle simulation).
///
/// Note why this direct Compressed Permutation Oracle (`CPO`) bound is required: black-box quantum
/// sponge indifferentiability (`Alagic et al. 2025/731`, `O(ell^3 q^9 2^{-min(r,c)/4})`) has base
/// `2^{-512/4} = 2^{-128}` and becomes vacuous (`> 1`) at `q >= 2^15`, whereas Carolan–Majenz's direct
/// CPO analysis yields `200.00` bits of sponge collision security at `q = 2^64`!
pub fn qipm_sponge_collision_bits(log_q: f64, verifier_blocks: usize) -> f64 {
    // log2(T) = log2(2 * (2^log_q + L)) = 1 + log_q + log2(1 + L * 2^-log_q).
    let log_big_t = 1.0 + log_q + (1.0 + (verifier_blocks as f64) * (-log_q).exp2()).log2();
    let term_digest = DIGEST_BITS - 5.0 - 3.0 * log_big_t; // 32 * T^3 / 2^400
    let term_cap = 512.0 - 7.0 - 3.0 * log_big_t; // 128 * T^3 / 2^512
    let term_perm = 1600.0 - 15.0 - 2.0 * log_big_t; // 32768 * T^2 / 2^1600
    sum_bits(term_digest, sum_bits(term_cap, term_perm))
}

/// Two-way QIPM sponge preimage bound in bits (`-log2 p_pre`) for `TurboSHAKE256` (`d = 400, c = 512, b = 1600`),
/// Carolan & Majenz `arXiv:2609.28469` Theorem 5.5, Eq. 95:
/// `p_pre <= 64 * T^2 / 2^400 + 128 * T^3 / 2^512 + 32768 * T^2 / 2^1600` with `T = 2*q + 2*L`.
pub fn qipm_sponge_preimage_bits(log_q: f64, verifier_blocks: usize) -> f64 {
    let log_big_t = 1.0 + log_q + (1.0 + (verifier_blocks as f64) * (-log_q).exp2()).log2();
    let term_digest = DIGEST_BITS - 6.0 - 2.0 * log_big_t; // 64 * T^2 / 2^400
    let term_cap = 512.0 - 7.0 - 3.0 * log_big_t; // 128 * T^3 / 2^512
    let term_perm = 1600.0 - 15.0 - 2.0 * log_big_t; // 32768 * T^2 / 2^1600
    sum_bits(term_digest, sum_bits(term_cap, term_perm))
}

/// Full QIPM/CPO soundness in bits combining `[CDHZ25]` with Carolan–Majenz `arXiv:2609.28469` Thm 5.5
/// over two-way `Keccak-p[1600, 12]` queries (`T = 2*q + 2*L`).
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
            (1..1024).filter_map(|j| evaluate(s * j as f64 / 1024.0)).min_by_key(|(_, t)| *t)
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
    /// challenge.
    ///
    /// Accounting: grinding is the protocol whose round-`i` query challenge is `(w, queries)`
    /// with `w` a uniform `grind`-bit string and the verifier rejecting unless `w = 0`. Taking
    /// the round-by-round state function of the plain protocol and setting the state to 1 only
    /// when also `w = 0`, the probability of moving from state 0 to state 1 at that challenge is
    /// `eps_query * 2^-grind`: the query part of the round's Shift (or Final) term gains `grind`
    /// bits and no other term changes form (the nonce is a prover message; `w` and the queries
    /// come from one squeeze, so the challenge-round count `k` is unchanged). The other terms are
    /// recomputed as always from the round's counts; with zero knowledge fewer round-0 queries
    /// also mean fewer blinding cells, so dimensions and the terms that read them move too. The QROM envelope
    /// ([`qrom_bits`], [CDHZ25]) is applied to those errors as to any other, so a quantum
    /// adversary's Grover search for a nonce is already charged by its `t^2` factor: the
    /// envelope's target stays `required_rbr_bits`, about 264 bits, and grinding lowers the
    /// queries by `grind / per_query_bits`, not to a 128-bit classical count. Soundness needs no
    /// completeness, so the interactive protocol rejecting honest provers with probability
    /// `1 - 2^-grind` does not matter; the non-interactive prover retries nonces.
    pub fn from_plan_grinding(
        config: Config,
        min_log_domain0: usize,
        folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        let Config { num_vars: n, fold, regime, target_bits, zk } = config;
        if grind > MAX_GRIND_BITS {
            return Err(ScheduleError::Grinding);
        }
        if !(1..=8).contains(&fold) || folds.is_empty() || folds.iter().any(|&kv| !(1..=8).contains(&kv)) {
            return Err(ScheduleError::Fold);
        }
        if n <= FINAL_VARS || min_log_domain0 <= n || min_log_domain0 > dsig_field::fp::TWO_ADICITY {
            return Err(ScheduleError::Size);
        }
        let base = 1usize << n;
        let total_folds: usize = folds.iter().sum();
        let k_bound = Self::challenge_round_bound(&folds, zk);
        let target = required_rbr_bits(target_bits, k_bound, LOG_QUERY_BUDGET);
        let (log_domain0, blind_cells) = if zk {
            Self::blinding_from(n, min_log_domain0, folds[0], regime, total_folds, target, grind)?
        } else {
            (min_log_domain0, 0)
        };
        let vars = ((base + blind_cells).next_power_of_two().trailing_zeros() as usize).max(n + zk as usize);
        if total_folds >= vars {
            return Err(ScheduleError::Size);
        }
        let final_vars = vars - total_folds;
        if !(2..=8).contains(&final_vars) || log_domain0 < folds.len() + 1 {
            return Err(ScheduleError::Size);
        }

        let mut rounds = Vec::with_capacity(folds.len());
        let mut dim = base + blind_cells;
        let mut log_domain = log_domain0;
        for (i, &kv) in folds.iter().enumerate() {
            if log_domain <= kv {
                return Err(ScheduleError::Size);
            }
            let rho = max_rate(dim, log_domain, kv);
            let (r, t) = choose_round(regime, dim, rho, log_domain, kv, total_folds, zk && i == 0, target, grind)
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
            log_domain -= 1;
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

        let terms = Self::terms(regime, &rounds, ood0, zk, total_folds);
        let rbr_bits = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
        let challenge_rounds = Self::challenge_rounds(&rounds, ood0, zk);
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

    /// Optimize `(log_domain0, per-round fold_vars)` for `(num_vars, regime, target_bits, zk)` to
    /// minimize [`Schedule::proof_bytes_max`] (`k_0` larger on 8-byte `Fp` leaves, `k_i` smaller on
    /// 40-byte `Ext5` leaves).
    pub fn optimized(
        num_vars: usize,
        regime: Regime,
        target_bits: f64,
        zk: bool,
    ) -> Result<Self, ScheduleError> {
        let cfg = Config { num_vars, fold: DEFAULT_FOLD, regime, target_bits, zk };
        let mut best: Option<Schedule> = Self::new(cfg).ok();
        let mut last_err = ScheduleError::Infeasible { round: 0 };
        let vars_est = num_vars + zk as usize;

        fn search(
            cfg: Config,
            d0: usize,
            rem_min: usize,
            rem_max: usize,
            cur: &mut Vec<usize>,
            best: &mut Option<Schedule>,
            last_err: &mut ScheduleError,
        ) {
            let used: usize = cur.iter().sum();
            if !cur.is_empty() && used >= rem_min && used <= rem_max {
                match Schedule::from_plan(cfg, d0, cur.clone()) {
                    Ok(s) => {
                        if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                            *best = Some(s);
                        }
                    }
                    Err(e) => *last_err = e,
                }
            }
            if cur.len() >= 6 || used >= rem_max {
                return;
            }
            let k_range = if cur.is_empty() { 3..=7 } else { 2..=6 };
            for kv in k_range {
                if used + kv <= rem_max {
                    cur.push(kv);
                    search(cfg, d0, rem_min, rem_max, cur, best, last_err);
                    cur.pop();
                }
            }
        }

        let rem_min = vars_est.saturating_sub(8).max(1);
        let rem_max = vars_est.saturating_sub(2).max(1);
        let max_extra = if num_vars <= 20 { 4 } else { 3 };
        for d0 in (num_vars + 1)..=(num_vars + max_extra).min(dsig_field::fp::TWO_ADICITY) {
            let mut cur = Vec::new();
            search(cfg, d0, rem_min, rem_max, &mut cur, &mut best, &mut last_err);
        }
        best.ok_or(last_err)
    }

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
        'domains: for log_domain in min_d0.max(n + 1)..=(n + 7).min(dsig_field::fp::TWO_ADICITY) {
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
                let (_, t0) = choose_round(regime, base + b, rho, log_domain, k0, total_folds, true, target, grind)
                    .ok_or(ScheduleError::Infeasible { round: 0 })?;
                let next = (t0.min(fibers) + 5 * ZK_OOD) << k0;
                if next == b {
                    return Ok((log_domain, b));
                }
                b = next;
            }
        }
        Err(ScheduleError::Blinding)
    }

    /// The shipped schedule of `num_vars` ([`crate::plans`]): the row's regime and fold plan at
    /// the row's initial domain. A size without a row is refused, not given a schedule.
    pub fn shipped(num_vars: usize, zk: bool) -> Result<Self, ScheduleError> {
        let p = crate::plans::plan(num_vars, zk).ok_or(ScheduleError::Size)?;
        let config = Config { num_vars, fold: DEFAULT_FOLD, regime: p.regime, target_bits: DEFAULT_TARGET_BITS, zk };
        let s = Self::from_plan_grinding(config, p.log_domain0, p.folds.to_vec(), p.grind_bits)?;
        if s.rounds[0].log_domain != p.log_domain0 {
            return Err(ScheduleError::Blinding);
        }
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

    fn terms(regime: Regime, rounds: &[RoundSpec], ood0: usize, zk: bool, total_folds: usize) -> Vec<RbrTerm> {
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
                bytes += EXT_BYTES * leaf * q;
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

/// The calculator of a shared-rounds opening of two commitments made with the same
/// parameters ([`crate::pair`]).
///
/// Round 0 runs once per commitment, exactly as in a single opening ([`Schedule`] round 0:
/// out-of-domain samples, claim combination, `k0` sumcheck variables, the mask line), with the
/// same query positions for both trees. Then a challenge `xi` adds the two running claims, and
/// the next oracle is the stacked `G(b, x) = (1 - b) g_A(x) + b g_B(x)` (`b` the lowest
/// variable, code dimension `2 D_1`), and every later round is plain WHIR on `G`.
///
/// Error terms beyond the single schedule's round 0:
/// * `Batch`: `xi` makes a false pair of claims true for some pair of list elements with
///   probability at most `l_0^2 / |E|`;
/// * round-0 `Shift`: one query set checks two oracles, so the query part is charged twice
///   (`2 (1 - delta_0)^t`), and the combination of the `2 t + s + 1` new constraints on `G` costs
///   `l_G (2 t + s + 1) / |E|`;
/// * the terms of the rounds of `G` ([`Schedule`]'s, with `G`'s out-of-domain samples and lists,
///   reported as rounds `1..`).
#[derive(Clone, Debug, PartialEq)]
pub struct PairSchedule {
    pub config: Config,
    /// The parameters both commitments are made with. Only round 0 is used by the pair; its
    /// queries are those of a schedule one target bit higher, which pays the union bound.
    pub single: Schedule,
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
    /// `config` (zero knowledge or not) at initial domain `2^d0`, round-0 fold `k0` and the
    /// folds of `G`, which cover `vars - k0 + 1` variables down to `final_vars` in `2..=8`.
    pub fn new(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>) -> Result<Self, ScheduleError> {
        Self::with_grinding(config, d0, k0, g_folds, 0)
    }

    /// [`PairSchedule::new`] with `grind` bits of proof of work on every query challenge (the
    /// shared round-0 queries and every round of `G`), accounted as in
    /// [`Schedule::from_plan_grinding`].
    pub fn with_grinding(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>, grind: usize) -> Result<Self, ScheduleError> {
        if grind > MAX_GRIND_BITS {
            return Err(ScheduleError::Grinding);
        }
        if g_folds.is_empty() || g_folds.iter().any(|&k| !(1..=8).contains(&k)) || !(1..=8).contains(&k0) {
            return Err(ScheduleError::Fold);
        }
        let mut single_folds = vec![k0];
        single_folds.extend_from_slice(&g_folds);
        let last = single_folds.len() - 1;
        single_folds[last] -= 1;
        if single_folds[last] == 0 {
            single_folds.pop();
        }
        if single_folds.len() < 2 {
            return Err(ScheduleError::Size);
        }
        let single = Schedule::from_plan_grinding(Config { target_bits: config.target_bits + 1.0, ..config }, d0, single_folds, grind)?;
        let regime = config.regime;
        let r0 = single.rounds[0];
        let total_folds: usize = k0 + g_folds.iter().sum::<usize>();
        let g_vars = single.vars - k0 + 1;
        let g_total: usize = g_folds.iter().sum();
        if g_total >= g_vars || !(2..=8).contains(&(g_vars - g_total)) {
            return Err(ScheduleError::Size);
        }
        let final_vars = g_vars - g_total;
        // Per commitment: out-of-domain, gamma, `k0` sumcheck, mask; then `xi`; then `G`'s
        // out-of-domain, the round-0 queries, `gamma_G`; then per round of `G` its sumcheck,
        // out-of-domain, queries and combination (none after the final queries).
        // `Schedule::challenge_rounds` of `G`'s rounds counts those with one combination too many
        // in the last round, which only lowers `qrom_bits`.
        let k_bound = 2 * (k0 + 3) + 1 + 3 + g_folds.iter().sum::<usize>() + 3 * g_folds.len();
        let target = required_rbr_bits(config.target_bits, k_bound, LOG_QUERY_BUDGET);

        let mut g_rounds = Vec::with_capacity(g_folds.len());
        let mut dim = 2 * ceil_div_pow2(r0.dim, k0);
        let mut log_domain = r0.log_domain - 1;
        for (i, &kv) in g_folds.iter().enumerate() {
            if log_domain <= kv {
                return Err(ScheduleError::Size);
            }
            let rho = max_rate(dim, log_domain, kv);
            let (r, t) = choose_round(regime, dim, rho, log_domain, kv, total_folds, false, target, grind)
                .ok_or(ScheduleError::Infeasible { round: i + 1 })?;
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
            log_domain -= 1;
        }
        let final_dim = dim;
        let g_ood = ood_samples(g_rounds[0].list, g_rounds[0].dim, target, 0);
        for i in 0..g_rounds.len() - 1 {
            g_rounds[i].ood_next = ood_samples(g_rounds[i + 1].list, g_rounds[i + 1].dim, target, 0);
        }

        let mut terms: Vec<RbrTerm> = single
            .terms
            .iter()
            .filter(|t| t.round == 0 && t.kind != TermKind::Shift && t.kind != TermKind::Final)
            .copied()
            .collect();
        terms.push(RbrTerm { round: 0, kind: TermKind::Batch, bits: FIELD_BITS - 2.0 * r0.list.log2() });
        let g0 = &g_rounds[0];
        let query = r0.queries as f64 * r0.per_query_bits - 1.0 + r0.grind_bits as f64;
        let comb = FIELD_BITS - (g0.list * (2 * r0.queries + g_ood + 1) as f64).log2();
        terms.push(RbrTerm { round: 0, kind: TermKind::Shift, bits: sum_bits(query, comb) });
        terms.extend(
            Schedule::terms(regime, &g_rounds, g_ood, false, total_folds)
                .into_iter()
                .map(|t| RbrTerm { round: t.round + 1, ..t }),
        );
        let rbr_bits = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
        let challenge_rounds = 2 * ((single.ood0 > 0) as usize + 1 + k0 + config.zk as usize)
            + 1
            + Schedule::challenge_rounds(&g_rounds, g_ood, false);
        if challenge_rounds > k_bound {
            return Err(ScheduleError::QromHypotheses);
        }
        let verifier_queries: usize = r0.queries + g_rounds.iter().map(|r| r.queries).sum::<usize>();
        let max_depth = g_rounds.iter().map(|r| r.log_domain - r.fold_vars).chain([r0.log_domain - k0]).max().unwrap_or(0);
        if challenge_rounds >= 1 << 9 || 2 * verifier_queries + challenge_rounds > 1 << 15 || max_depth > 28 {
            return Err(ScheduleError::QromHypotheses);
        }
        let mut s = Self {
            config,
            single,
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
            return Err(ScheduleError::Infeasible { round: s.g_rounds.len() });
        }
        Ok(s)
    }

    /// An upper bound on [`crate::pair::PairProof::to_bytes`]: exact except for the Merkle
    /// siblings, which take their worst case.
    pub fn proof_bytes_bound(&self) -> usize {
        let s = &self.single;
        let zk = s.config.zk;
        let r0 = s.rounds[0];
        let q0 = r0.queries.min(r0.fibers());
        let leaf0 = 1usize << r0.fold_vars;
        let mut one = 4 + EXT_BYTES * s.ood0 + 4 + 2 * EXT_BYTES * r0.fold_vars + 1 + if zk { EXT_BYTES } else { 0 } + 16;
        one += 8 * leaf0 * q0 + if zk { (EXT_BYTES + SALT_BYTES) * q0 } else { 0 };
        one += DIGEST_BYTES * max_siblings(q0, r0.log_domain - r0.fold_vars);
        let mut bytes = 2 * one + DIGEST_BYTES + 4 + EXT_BYTES * self.g_ood + 4;
        let last = self.g_rounds.len() - 1;
        for (i, r) in self.g_rounds.iter().enumerate() {
            let q = r.queries.min(r.fibers());
            bytes += 4 + 2 * EXT_BYTES * r.fold_vars + 1 + 1 + if i < last { DIGEST_BYTES } else { 0 };
            bytes += 4 + EXT_BYTES * r.ood_next + 16;
            bytes += EXT_BYTES * (1usize << r.fold_vars) * q;
            bytes += DIGEST_BYTES * max_siblings(q, r.log_domain - r.fold_vars);
        }
        // One nonce for the shared round-0 queries and one per round of `G`.
        bytes + 4 + EXT_BYTES * self.final_dim + grinding_nonce_bytes(1 + self.g_rounds.len(), self.single.rounds[0].grind_bits)
    }

    /// The weakest term.
    pub fn weakest(&self) -> RbrTerm {
        *self.terms.iter().min_by(|a, b| a.bits.total_cmp(&b.bits)).expect("terms")
    }

    /// Every number the pair protocol depends on.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-whir/pair/v1".to_vec();
        out.extend_from_slice(&crate::params::WhirParams { schedule: self.single.clone() }.descriptor());
        let mut put = |x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
        put(self.g_ood);
        put(self.g_rounds.len());
        for r in &self.g_rounds {
            put(r.fold_vars);
            put(r.log_domain);
            put(r.dim);
            put(r.queries);
            put(r.ood_next);
        }
        put(self.final_vars);
        put(self.final_dim);
        // Grinding bits of `G`'s rounds when any round of the pair grinds (round 0's are in the
        // single schedule's descriptor above); nothing without grinding.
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

#[cfg(test)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() <= tol
    }

    #[test]
    fn envelope_matches_hand_values() {
        assert!(close(sum_bits(10.0, 10.0), 9.0, 1e-12));
        assert_eq!(sum_bits(7.0, f64::INFINITY), 7.0);
        // 128 + 2*64 + log2(320) + 0.023; the Merkle term 400 - 12.64 - 192 = 195.36 is
        // 67 bits further away and moves it by < 1e-19.
        let need = required_rbr_bits(128.0, 60, 64.0);
        assert!(close(need, 264.345, 1e-9), "{need}");
        assert!(close(qrom_bits(264.345, 60, 64.0), 128.0, 1e-9));
        assert!(close(qrom_bits(400.0, 60, 64.0), 195.36 - QROM_ROUND_SLACK, 1e-9));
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
        assert_eq!(s.rounds.iter().map(|r| r.queries).collect::<Vec<_>>(), [645, 290, 268, 265]);
        // b = 2^4 (645 + 5 * 2) and rate (2^20 + b) / 2^21.
        assert_eq!(s.blind_cells, 10_480);
        assert!(close(s.rounds[0].rate, (1048576.0 + 10480.0) / 2097152.0, 1e-12));
        assert_eq!((s.ood0, s.final_dim, s.mask_dim), (2, (1048576 + 10480usize).div_ceil(1 << 15), 66_191));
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

        // Carolan & Majenz (`arXiv:2609.28469` Theorem 5.5) direct CPO sponge bounds at `q = 2^64`:
        // `T = 2*(2^64 + 2^15) ~ 2^65`, so `32 * T^3 / 2^400 = 2^(5 + 195 - 400) = 2^-200.0`!
        let col = qipm_sponge_collision_bits(64.0, 1 << 15);
        let pre = qipm_sponge_preimage_bits(64.0, 1 << 15);
        assert!(close(col, 200.0, 1e-6), "col={col}");
        assert!(close(pre, 264.0, 1e-6), "pre={pre}");
        let cpo = qrom_cpo_bits(264.345, 60, 64.0, 1 << 15);
        assert!(close(cpo, 128.0, 1e-8), "cpo={cpo}");
    }

    #[test]
    fn optimized_schedules_cut_proof_bytes_at_n20_and_n24() {
        let s20_ud = Schedule::optimized(20, Regime::UniqueDecoding, 128.0, false).unwrap();
        assert!(s20_ud.proof_bytes_max <= 810 * 1024, "n=20 UD opt={}", s20_ud.proof_bytes_max);
        assert!(s20_ud.qrom_bits >= 128.0);

        let s20_jl = Schedule::optimized(20, Regime::JohnsonLinear, 128.0, false).unwrap();
        assert!(s20_jl.proof_bytes_max <= 280 * 1024, "n=20 JL opt={}", s20_jl.proof_bytes_max);
        assert!(s20_jl.qrom_bits >= 128.0);

        let s24_jl = Schedule::optimized(24, Regime::JohnsonLinear, 128.0, false).unwrap();
        assert!(s24_jl.proof_bytes_max <= 535 * 1024, "n=24 JL opt={}", s24_jl.proof_bytes_max);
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
        let plain = Schedule::from_plan(cfg, p.log_domain0, p.folds.to_vec()).unwrap();
        assert_eq!(Schedule::from_plan_grinding(cfg, p.log_domain0, p.folds.to_vec(), 0).unwrap(), plain);
        assert_eq!(Schedule::from_plan_grinding(cfg, p.log_domain0, p.folds.to_vec(), MAX_GRIND_BITS + 1), Err(ScheduleError::Grinding));
        let g = Schedule::from_plan_grinding(cfg, p.log_domain0, p.folds.to_vec(), 20).unwrap();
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
            let terms = Schedule::terms(cfg.regime, &short, g.ood0, false, g.rounds.iter().map(|r| r.fold_vars).sum());
            let rbr = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
            assert!(rbr < g.required_rbr_bits, "round {i}: {} queries are not the least", r.queries);
            // And without the grinding bits the round's own count is short of the target.
            let mut unground = g.rounds.clone();
            unground[i].grind_bits = 0;
            let terms = Schedule::terms(cfg.regime, &unground, g.ood0, false, g.rounds.iter().map(|r| r.fold_vars).sum());
            assert!(terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min) < g.required_rbr_bits);
        }
        assert!(g.proof_bytes_max < plain.proof_bytes_max);
    }
}
