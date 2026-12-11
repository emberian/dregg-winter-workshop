//! The soundness accounting and the size estimate shared by the two BaseFold openings, the
//! transparent [`crate::pcs`] and the hiding [`crate::zk_basefold`].
//!
//! Proximity is analysed at the unique-decoding radius ([`proximity_radius`]). A shape with `q`
//! queries, `g` grinding bits credited and an initial domain of `2^d0` points has
//! round-by-round soundness `-log2(((1 + rho)/2)^q 2^-g + 2^d0 / |E|)` bits ([`rbr_bits`]:
//! the query term and `[BCIKS20]` Theorem 1.4's correlated-agreement term `n / |E|`, with
//! `|E| = 2^320`). Against an adversary making `2^log_t` queries that becomes
//!
//! * QROM ([`qrom_bits`], `[CDHZ25]`): `-log2(2^8.322 t^2 e^((2k+1)/t) eps + 2^12.640 t^3 / 2^D)`
//!   less `0.023` bits, for `k` challenge rounds and `D`-bit Merkle digests;
//!   `2^8.322 >= 320`, `2^12.640 >= 6380` and `t^2 e^((2k+1)/t) >= (t + k + 1)(t + k)`, so this
//!   is at most the exact `slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^D)` with
//!   `slack >= 2^0.023` that `Dsig.ConcreteSecurity.Whir.qromEnvelope` states;
//! * classical ROM ([`classical_bits`]): `-log2(t eps + 4 t^2 / 2^D)` at `t = 2^64`.
//!
//! These are `f64` computations. The transparent opening's deployed shapes do not run them: they
//! are read from a generated table (`crate::pcs_plans`), and the Lean module
//! `Dsig.ConcreteSecurity.BinPcsShipped` proves every row in exact arithmetic.

use crate::ext::BIN_FIELD_BITS;

/// `log2(320)` rounded up.
const QROM_RBR_CONST: f64 = 8.322;
/// `log2(6380)` rounded up.
const QROM_MERKLE_CONST: f64 = 12.640;
/// The `2^0.023` slack of the `[CDHZ25]` envelope, in bits.
const QROM_SLACK: f64 = 0.023;
/// `log2` of the classical adversary's query budget.
pub const CLASSICAL_LOG_QUERY_BUDGET: f64 = 64.0;

/// The proximity radius both openings are analysed at: the unique-decoding radius `(1 - rho)/2`,
/// where `[BCIKS20]` Theorem 1.4 bounds mutual correlated agreement on lines by `n / |E|` over
/// every field, characteristic 2 and additive domains included. It is below the Johnson radius
/// `1 - sqrt(rho)` at every supported rate. Nothing beyond Johnson may be used here: on additive
/// domains in a proper subfield of the challenge field, the case of `GF(2^64)` domains and
/// `GF(2^320)` challenges, Dao-Kominers-Thaler-Zheng (ePrint 2026/2424, Lean-checked) give
/// `(N - 1)(N - 2)/6` exceptional challenges at the Johnson threshold itself (rate 1/16) and
/// superpolynomial exceptions below it on dense domains.
pub fn proximity_radius(log_inv_rate: usize) -> f64 {
    (1.0 - 0.5f64.powi(log_inv_rate as i32)) * 0.5
}

/// Bits one query buys at [`proximity_radius`]: `-log2((1 + rho)/2)`.
pub fn per_query_bits(log_inv_rate: usize) -> f64 {
    -(1.0 - proximity_radius(log_inv_rate)).log2()
}

/// Bits of the correlated-agreement term `2^d0 / |E|` on an initial domain of `2^d0` points.
pub fn mca_bits(d0: usize) -> f64 {
    BIN_FIELD_BITS - d0 as f64
}

/// `-log2(2^-a + 2^-b)`.
pub fn sum_bits(a: f64, b: f64) -> f64 {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    if hi == f64::INFINITY {
        return lo;
    }
    lo - (1.0 + (lo - hi).exp2()).log2()
}

/// Round-by-round bits of `queries` queries with `pow_credit` grinding bits on a `2^d0` domain.
pub fn rbr_bits(queries: usize, log_inv_rate: usize, pow_credit: f64, d0: usize) -> f64 {
    sum_bits(queries as f64 * per_query_bits(log_inv_rate) + pow_credit, mca_bits(d0))
}

/// `[CDHZ25]` QROM bits at `2^log_t` queries for round-by-round bits `rbr`, `k` challenge
/// rounds and `digest_bits`-bit Merkle digests.
pub fn qrom_bits(rbr: f64, k: usize, log_t: f64, digest_bits: f64) -> f64 {
    let pair = 2.0 * log_t + (2.0 * k as f64 + 1.0) * (-log_t).exp2() * std::f64::consts::LOG2_E;
    let rbr_term = rbr - QROM_RBR_CONST - pair;
    let merkle_term = digest_bits - QROM_MERKLE_CONST - 3.0 * log_t;
    sum_bits(rbr_term, merkle_term) - QROM_SLACK
}

/// Classical ROM bits at `2^64` queries (`t eps + 4 t^2 / 2^digest_bits`).
pub fn classical_bits(rbr: f64, digest_bits: f64) -> f64 {
    sum_bits(rbr - CLASSICAL_LOG_QUERY_BUDGET, digest_bits - 2.0 - 2.0 * CLASSICAL_LOG_QUERY_BUDGET)
}

/// The least query count `q` with `meets(q)`, if the most useful count
/// `ceil((mca_bits + 64) / per_query_bits)` (past which the correlated-agreement term dominates)
/// meets it; `meets` is monotone in `q`.
pub fn least_queries(log_inv_rate: usize, d0: usize, meets: impl Fn(usize) -> bool) -> Option<usize> {
    let q_max = ((mca_bits(d0) + 64.0) / per_query_bits(log_inv_rate)).ceil() as usize;
    if !meets(q_max) {
        return None;
    }
    (1..=q_max).find(|&q| meets(q))
}

/// The expected number of distinct leaves among `q` uniform samples of `leaves` leaves.
pub fn expected_distinct(leaves: usize, q: f64) -> f64 {
    (leaves as f64) * (1.0 - (1.0 - 1.0 / (leaves as f64)).powf(q))
}

/// The expected Merkle siblings of an Octopus multi-opening of a `leaves`-leaf tree at `q`
/// uniform samples: at the level of subtrees of `s` leaves, a subtree whose own leaves are all
/// missed while its sibling subtree's are not sends one sibling.
pub fn expected_siblings(leaves: usize, q: f64) -> f64 {
    let n = leaves as f64;
    let height = leaves.trailing_zeros() as usize;
    let mut sibs = 0.0f64;
    for k in 0..height {
        let s = (1usize << k) as f64;
        let p_none_one = (1.0 - s / n).powf(q);
        let p_none_both = (1.0 - (2.0 * s) / n).max(0.0).powf(q);
        sibs += (n / s) * (p_none_one - p_none_both);
    }
    sibs
}
