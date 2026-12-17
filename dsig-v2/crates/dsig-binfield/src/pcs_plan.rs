//! The shapes of the transparent opening [`crate::pcs`]: a calculator and the generated table.
//!
//! A shape is a rate `2^-log_inv_rate`, a fold per stage, a final size `2^final_vars` and
//! pre-query grinding bits. Under the accounting of [`BinPcsParams`] (which this module does not
//! change) the rate and the grinding fix the query count, up to the challenge-round count the
//! QROM envelope charges. [`best_schedule`] finds, for a rate and a grinding level, the folds and
//! final size with the fewest expected proof bytes ([`BinPcsParams::expected_proof_bytes`]).
//! Which rate and grinding level a size uses is a trade against prover and verifier time, which
//! a calculator cannot see; the generator (`examples/binpcs_plan_table.rs`) applies the rule
//! and writes [`rows`] and the Lean rows (`Dsig.ConcreteSecurity.BinPcsRows`) together.
//!
//! The table carries every integer the wire depends on (rate, folds, final size, grinding,
//! queries), so the opening's parameters are rebuilt from it without floating point.

use crate::pcs::{BinPcsError, BinPcsParams, BinTarget, FINAL_VARS};

#[path = "pcs_plan_rows.rs"]
pub mod rows;

#[path = "pcs_uniform_rows.rs"]
pub mod hiding_rows;

/// One shipped shape: everything [`BinPcsParams`] needs, queries included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinPlan {
    pub bit_vars: usize,
    pub target: BinTarget,
    pub log_inv_rate: usize,
    pub folds: &'static [usize],
    pub final_vars: usize,
    pub pow_bits: u32,
    /// The proximity witness ([`crate::accounting::proximity`]): query agreement
    /// `agreement / 2^AGREEMENT_BITS` and the interpolation pair `(mca_m, mca_d)`.
    pub agreement: u32,
    pub mca_m: u32,
    pub mca_d: u32,
    pub queries: usize,
}

/// The table row for `(bit_vars, target)`.
pub fn plan(bit_vars: usize, target: BinTarget) -> Option<&'static BinPlan> {
    rows::BIN_PLANS.iter().find(|p| p.bit_vars == bit_vars && p.target == target)
}

/// The hiding plan's rows for `(bit_vars, target)`, in the order a hiding table tries them
/// ([`hiding_rows::HIDING_ROWS`], Lean `Dsig.ConcreteSecurity.HidingRows`): each a first fold of
/// its own, the later ones holding more data at more bytes.
pub fn hiding_plans(bit_vars: usize, target: BinTarget) -> impl Iterator<Item = &'static BinPlan> {
    hiding_rows::HIDING_ROWS.iter().filter(move |p| p.bit_vars == bit_vars && p.target == target)
}

/// Largest final size and fold the calculator considers (the limits of
/// [`BinPcsParams::new_with_schedule`]).
pub const MAX_FINAL_VARS: usize = 12;
pub const MAX_FOLD: usize = 8;

/// The folds and final size with the fewest expected proof bytes for one claim, at the given
/// rate and grinding bits; ties go to the fewer stages, then the smaller final size, then the
/// lexicographically larger fold list. `None` when no schedule reaches the target.
///
/// For a fixed final size and stage count the query count is fixed, and the expected bytes
/// are a sum over stages of a cost that depends only on the stage's fold, its tree size and
/// whether it is stage 0, so the folds come from a shortest path over (stage, folds so far).
pub fn best_schedule(bit_vars: usize, target: BinTarget, log_inv_rate: usize, pow_bits: u32) -> Option<BinPcsParams> {
    let word_vars = bit_vars.checked_sub(6)?;
    let mut best: Option<(f64, BinPcsParams)> = None;
    for final_vars in FINAL_VARS..=MAX_FINAL_VARS.min(word_vars.saturating_sub(1)) {
        let total = word_vars - final_vars;
        for stages in total.div_ceil(MAX_FOLD)..=total.min(64) {
            let Some(folds) = shortest_folds(word_vars, log_inv_rate, final_vars, stages, target, pow_bits) else {
                continue;
            };
            let Ok(p) = BinPcsParams::new_with_schedule(bit_vars, log_inv_rate, folds, final_vars, target, pow_bits) else {
                continue;
            };
            let bytes = p.expected_proof_bytes(1).total();
            if best.as_ref().is_none_or(|(b, _)| bytes < *b) {
                best = Some((bytes, p));
            }
        }
    }
    best.map(|(_, p)| p)
}

/// The fold list of `stages` stages over `word_vars - final_vars` folds that minimizes the
/// expected bytes at the query count of that stage count.
fn shortest_folds(
    word_vars: usize,
    log_inv_rate: usize,
    final_vars: usize,
    stages: usize,
    target: BinTarget,
    pow_bits: u32,
) -> Option<Vec<usize>> {
    let total = word_vars - final_vars;
    // Any schedule with this stage count has the queries of the uniform-looking probe.
    let probe = probe_schedule(total, stages)?;
    let q = BinPcsParams::new_with_schedule(word_vars + 6, log_inv_rate, probe, final_vars, target, pow_bits).ok()?.queries;
    let d0 = word_vars + log_inv_rate;
    let stage_cost = |i: usize, done: usize, k: usize| -> f64 {
        let leaves = 1usize << (d0 - done - k);
        let sym = if i == 0 { 8.0 } else { 40.0 };
        let fibers = crate::accounting::expected_distinct(leaves, q as f64) * (1usize << k) as f64 * sym;
        fibers + crate::accounting::expected_siblings(leaves, q as f64) * crate::merkle::BIN_DIGEST_BYTES as f64
    };
    // cost[i][c]: least cost of stages 0..i having folded c variables.
    let inf = f64::INFINITY;
    let mut cost = vec![vec![inf; total + 1]; stages + 1];
    let mut arg = vec![vec![0usize; total + 1]; stages + 1];
    cost[0][0] = 0.0;
    for i in 0..stages {
        for c in 0..=total {
            if cost[i][c] == inf {
                continue;
            }
            for k in 1..=MAX_FOLD.min(total - c) {
                let v = cost[i][c] + stage_cost(i, c, k);
                // Prefer the larger fold on ties (fewer, wider early stages).
                if v < cost[i + 1][c + k] || (v == cost[i + 1][c + k] && k > arg[i + 1][c + k]) {
                    cost[i + 1][c + k] = v;
                    arg[i + 1][c + k] = k;
                }
            }
        }
    }
    if cost[stages][total] == inf {
        return None;
    }
    let mut folds = vec![0; stages];
    let mut c = total;
    for i in (0..stages).rev() {
        folds[i] = arg[i + 1][c];
        c -= folds[i];
    }
    Some(folds)
}

/// Some schedule of `stages` stages over `total` folds with every fold in `1..=MAX_FOLD`.
fn probe_schedule(total: usize, stages: usize) -> Option<Vec<usize>> {
    if stages == 0 || stages > total || total > stages * MAX_FOLD {
        return None;
    }
    let (base, extra) = (total / stages, total % stages);
    Some((0..stages).map(|i| base + usize::from(i < extra)).collect())
}

impl BinPcsParams {
    /// The parameters of a table row, built from its integers: no query search, no floating
    /// point decides anything. The `f64` levels are filled in for reporting.
    pub fn from_row(row: &BinPlan) -> Result<Self, BinPcsError> {
        Self::with_queries(
            row.bit_vars,
            row.log_inv_rate,
            row.folds.to_vec(),
            row.final_vars,
            row.target,
            row.pow_bits,
            (row.agreement, row.mca_m, row.mca_d),
            row.queries,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::accounting;
    use crate::merkle::BinMerkleTree;
    use crate::pcs::{self, OpenedCounts};
    use crate::poly::mle_eval_bits;
    use crate::transcript::BinTranscript;
    use crate::ext::BinExt;
    use crate::gf64::GF2_64;
    use dsig_field::rng::SplitMix64;

    const TARGETS: [BinTarget; 2] = [BinTarget::Classical128, BinTarget::Qrom128];

    fn level(p: &BinPcsParams) -> f64 {
        match p.target {
            BinTarget::Qrom128 | BinTarget::Qrom148 => p.qrom_bits,
            _ => p.classical_bits,
        }
    }

    /// Every row builds from its integers; the accounting's own search gives the row's witness
    /// and query count for its shape, which meets the target exactly, and one query fewer does
    /// not; the verifier's `canonical` returns the row.
    #[test]
    fn every_row_is_the_accountings_least_query_count() {
        assert!(!rows::BIN_PLANS.is_empty());
        for row in rows::BIN_PLANS {
            let p = BinPcsParams::from_row(row).unwrap_or_else(|e| panic!("{row:?}: {e:?}"));
            let searched =
                BinPcsParams::new_with_schedule(row.bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, row.target, row.pow_bits)
                    .unwrap();
            assert_eq!(searched, p, "{row:?}");
            assert!(level(&p) >= 128.0, "{row:?}");
            let qrom = (row.target == BinTarget::Qrom128).then_some(p.challenge_rounds());
            let credit = if row.target == BinTarget::Qrom128 { row.pow_bits / 2 } else { row.pow_bits };
            let prox = p.proximity();
            assert!(accounting::meets(&accounting::rbr(&prox, row.queries, credit, crate::pcs::MAX_CLAIMS), qrom), "{row:?}");
            assert!(!accounting::meets(&accounting::rbr(&prox, row.queries - 1, credit, crate::pcs::MAX_CLAIMS), qrom), "{row:?}");
            assert_eq!(p.canonical().unwrap(), p, "{row:?}");
        }
    }

    /// One row per size and target, for every size the legacy shape accepted, and none outside.
    #[test]
    fn rows_cover_every_supported_size_once() {
        for target in TARGETS {
            let sizes: Vec<usize> = rows::BIN_PLANS.iter().filter(|p| p.target == target).map(|p| p.bit_vars).collect();
            let want: Vec<usize> = (13..=66).filter(|&n| BinPcsParams::new(n, 2, 3, target).is_ok()).collect();
            assert_eq!(sizes, want, "{target:?}");
            assert_eq!(BinPcsParams::for_target(12, target), Err(BinPcsError::Size));
            assert_eq!(BinPcsParams::for_target(65, target), Err(BinPcsError::Size));
        }
    }

    /// No row is larger than the legacy shape at its size, by the expected bytes.
    #[test]
    fn rows_are_no_larger_than_the_legacy_shape() {
        for row in rows::BIN_PLANS {
            let p = BinPcsParams::from_row(row).unwrap();
            let legacy = BinPcsParams::new(row.bit_vars, 2, 3, row.target).unwrap();
            assert!(p.expected_proof_bytes(1).total() <= legacy.expected_proof_bytes(1).total(), "{row:?}");
        }
    }

    /// The descriptor (bound into every transcript) tells every row apart, and every row from the
    /// legacy shape at its size.
    #[test]
    fn descriptors_distinguish_rows() {
        let mut seen = std::collections::BTreeSet::new();
        for row in rows::BIN_PLANS {
            let p = BinPcsParams::from_row(row).unwrap();
            assert!(seen.insert(p.descriptor_words()), "{row:?}");
            let legacy = BinPcsParams::new(row.bit_vars, 2, 3, row.target).unwrap();
            assert_ne!(p.descriptor_words(), legacy.descriptor_words(), "{row:?}");
        }
    }

    fn claim(words: &[u64], n: usize, rng: &mut SplitMix64) -> Vec<(Vec<BinExt>, BinExt)> {
        let z: Vec<BinExt> = (0..n).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        vec![(z.clone(), mle_eval_bits(words, &z))]
    }

    /// Every row up to `2^18` bits opens and verifies a claim; the proof decodes to itself; its
    /// bytes are the size formula's; a false claim, and a verifier holding the other target's row
    /// or the legacy shape, refuse it.
    #[test]
    fn small_rows_round_trip_and_refuse_other_shapes() {
        let mut rng = SplitMix64::new(0xB1_9A_17);
        for n in 13..=18 {
            let words: Vec<u64> = (0..1usize << (n - 6)).map(|_| rng.next_u64()).collect();
            let claims = claim(&words, n, &mut rng);
            for target in TARGETS {
                let p = BinPcsParams::for_target(n, target).unwrap();
                let (comm, state) = pcs::commit(&p, &words);
                let proof = pcs::open(&p, &state, &claims, &mut BinTranscript::new(b"plan-rt")).unwrap();
                let wire = proof.to_bytes();
                assert_eq!(pcs::BinPcsProof::from_bytes(&wire).as_ref(), Some(&proof));
                let formula = p.proof_bytes(1, &OpenedCounts::of(&p, &proof), proof.pow_nonce != 0).total();
                assert_eq!(formula, wire.len() as f64, "n = {n} {target:?}");
                pcs::verify(&p, &comm, &claims, &proof, &mut BinTranscript::new(b"plan-rt")).unwrap();

                let mut bad = claims.clone();
                bad[0].1 ^= BinExt::ONE;
                assert!(pcs::verify(&p, &comm, &bad, &proof, &mut BinTranscript::new(b"plan-rt")).is_err());
                let other = TARGETS.into_iter().find(|&t| t != target).unwrap();
                let q = BinPcsParams::for_target(n, other).unwrap();
                assert!(pcs::verify(&q, &comm, &claims, &proof, &mut BinTranscript::new(b"plan-rt")).is_err(), "n = {n} {target:?}");
                let legacy = BinPcsParams::new(n, 2, 3, target).unwrap();
                assert!(pcs::verify(&legacy, &comm, &claims, &proof, &mut BinTranscript::new(b"plan-rt")).is_err(), "n = {n} {target:?}");
            }
        }
    }

    /// The per-stage counts of a query set are the opening's: distinct fibers, and the siblings
    /// `BinMerkleTree::open` sends; their mean over many query sets is the expectation the size
    /// formula uses.
    #[test]
    fn opened_counts_match_merkle_open_and_their_expectation() {
        let p = BinPcsParams::new_with_schedule(24, 3, vec![5, 3], 10, BinTarget::Classical128, 0).unwrap();
        let bits = p.stage_leaf_bits();
        let mut rng = SplitMix64::new(77);
        let trials = 400;
        let mut sum = vec![(0.0f64, 0.0f64); bits.len()];
        for trial in 0..trials {
            let sampled: Vec<usize> = (0..p.queries).map(|_| (rng.next_u64() as usize) & ((1 << bits[0]) - 1)).collect();
            let counts = OpenedCounts::of_queries(&p, &sampled);
            if trial < 4 {
                let mut q = sampled.clone();
                for (i, &h) in bits.iter().enumerate() {
                    if i > 0 {
                        q.iter_mut().for_each(|x| *x >>= p.fold_schedule[i]);
                    }
                    q.sort_unstable();
                    q.dedup();
                    let tree = BinMerkleTree::new(i as u64, vec![[0u8; crate::merkle::BIN_DIGEST_BYTES]; 1 << h]);
                    assert_eq!(counts[i], OpenedCounts { fibers: q.len(), siblings: tree.open(&q).len() });
                }
            }
            for (s, c) in sum.iter_mut().zip(&counts) {
                s.0 += c.fibers as f64;
                s.1 += c.siblings as f64;
            }
        }
        for (i, &h) in bits.iter().enumerate() {
            let (f, s) = (sum[i].0 / trials as f64, sum[i].1 / trials as f64);
            let (ef, es) = (crate::accounting::expected_distinct(1 << h, p.queries as f64), crate::accounting::expected_siblings(1 << h, p.queries as f64));
            assert!((f - ef).abs() < 0.01 * ef && (s - es).abs() < 0.01 * es, "stage {i}: {f} vs {ef}, {s} vs {es}");
        }
    }
}
