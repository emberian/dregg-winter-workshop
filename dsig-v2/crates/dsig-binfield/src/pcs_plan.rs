//! The shapes of the transparent opening [`crate::pcs`]: the generated table.
//!
//! A shape is a rate `2^-log_inv_rate`, a fold per stage, a final size `2^final_vars` and
//! pre-query grinding bits. Under the accounting of [`BinPcsParams`] the rate and the grinding fix
//! the query count, up to the challenge-round count the QROM envelope charges. The table is
//! chosen and written in Lean: `cost-model plan-table-write` (`dsig-v2/lean`,
//! `Dsig.Cost.PlanTable`) finds each rate and grinding level's byte-optimal folds and final size,
//! applies the rule that trades proof bytes against the prover and verifier times measured by
//! `examples/binpcs_plan_table.rs`, and writes [`rows`] and the Lean rows
//! (`Dsig.ConcreteSecurity.BinPcsShipped`) together.
//!
//! The table carries every integer the wire depends on (rate, folds, final size, grinding,
//! queries), so the opening's parameters are rebuilt from it without floating point.
//!
//! [`BinTarget::Everyday80`] (the default hiding tier) and [`BinTarget::Common128`] (the comparison
//! profile) have two rows a size, one per [`Destination`], written with the Lean rows
//! (`Dsig.ConcreteSecurity.EverydayRows`, `Dsig.ConcreteSecurity.CommonRows`) by `cost-model
//! everyday-rows-write` and `profile-rows-write` ([`everyday_rows`], [`common_rows`]). The other
//! targets have one row a size and take no notice of the destination. No destination is assumed:
//! a protocol names its own on both sides ([`BinPcsParams::for_destination`], dsig-slab
//! `PlanChoice::Table`), and [`BinPcsParams::for_target`] serves only the one-row tiers.

use crate::pcs::{BinPcsError, BinPcsParams, BinTarget};

#[path = "pcs_plan_rows.rs"]
pub mod rows;

#[path = "pcs_uniform_rows.rs"]
pub mod hiding_rows;

#[path = "pcs_common_rows.rs"]
pub mod common_rows;

#[path = "pcs_everyday_rows.rs"]
pub mod everyday_rows;

#[path = "pcs_shaped_rows.rs"]
pub mod shaped_rows;

/// Where a proof goes, which decides what its opening's row minimises (Lean
/// `Dsig.ConcreteSecurity.Destination`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Destination {
    /// Posted to or verified on a chain, or inside a recursion node, whose verifier pays for every
    /// byte, query and Merkle node: fewest bytes within a cap on one-core prover time.
    Chain,
    /// Checked natively by a receiver only: prover time first, bytes at 0.3 ms a kilobyte.
    Offchain,
}

/// The transparent rows of `target` for `dest`, every size.
fn transparent_table(target: BinTarget, dest: Destination) -> &'static [BinPlan] {
    match (target, dest) {
        (BinTarget::Common128, Destination::Chain) => common_rows::COMMON_CHAIN_ROWS,
        (BinTarget::Common128, Destination::Offchain) => common_rows::COMMON_OFFCHAIN_ROWS,
        (BinTarget::Everyday80, Destination::Chain) => everyday_rows::EVERYDAY_CHAIN_ROWS,
        (BinTarget::Everyday80, Destination::Offchain) => everyday_rows::EVERYDAY_OFFCHAIN_ROWS,
        _ => rows::BIN_PLANS,
    }
}

/// The hiding rows of `target` for `dest`, every size.
fn hiding_table(target: BinTarget, dest: Destination) -> &'static [BinPlan] {
    match (target, dest) {
        (BinTarget::Common128, Destination::Chain) => common_rows::COMMON_HIDING_CHAIN_ROWS,
        (BinTarget::Common128, Destination::Offchain) => common_rows::COMMON_HIDING_OFFCHAIN_ROWS,
        (BinTarget::Everyday80, Destination::Chain) => everyday_rows::EVERYDAY_HIDING_CHAIN_ROWS,
        (BinTarget::Everyday80, Destination::Offchain) => everyday_rows::EVERYDAY_HIDING_OFFCHAIN_ROWS,
        _ => hiding_rows::HIDING_ROWS,
    }
}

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

/// The table row for `(bit_vars, target)` at `dest`.
pub fn plan(bit_vars: usize, target: BinTarget, dest: Destination) -> Option<&'static BinPlan> {
    transparent_table(target, dest).iter().find(|p| p.bit_vars == bit_vars && p.target == target)
}

/// The rows whose shape a protocol chose for itself, a set each ([`shaped_rows`], Lean
/// `Dsig.ConcreteSecurity.ShapedRows`).
pub const SHAPED: [&[BinPlan]; 9] = [
    shaped_rows::L1_EVERYDAY_ROWS,
    shaped_rows::L1_EVERYDAY_LOW_ROWS,
    shaped_rows::L1_COMMON_ROWS,
    shaped_rows::L1_COMMON_LOW_ROWS,
    shaped_rows::LAST_WIRE_ROWS,
    shaped_rows::SMALL_TABLE_ROWS,
    shaped_rows::PAYMENT_ROWS,
    shaped_rows::MICRO_ROWS,
    shaped_rows::SHEETPAN_ROWS,
];

/// The rows for `(bit_vars, target)` that [`BinPcsParams::canonical`] recognises by their shape:
/// each destination's transparent one, and those of [`SHAPED`].
pub fn transparent_plans(bit_vars: usize, target: BinTarget) -> impl Iterator<Item = &'static BinPlan> {
    [Destination::Chain, Destination::Offchain]
        .into_iter()
        .filter_map(move |d| plan(bit_vars, target, d))
        .chain(SHAPED.into_iter().flatten().filter(move |p| p.bit_vars == bit_vars && p.target == target))
}

/// Every row there is for `(bit_vars, target)`: [`transparent_plans`] and the hiding plans'.
pub(crate) fn plans(bit_vars: usize, target: BinTarget) -> impl Iterator<Item = &'static BinPlan> {
    transparent_plans(bit_vars, target).chain([Destination::Chain, Destination::Offchain].into_iter().flat_map(move |d| hiding_plans(bit_vars, target, d)))
}

/// The hiding plan's rows for `(bit_vars, target)` at `dest`, in the order a hiding table tries
/// them ([`hiding_rows::HIDING_ROWS`], Lean `Dsig.ConcreteSecurity.HidingRows`;
/// [`common_rows`], Lean `Dsig.ConcreteSecurity.CommonRows`): each a first fold of its own, the
/// later ones holding more data at more bytes.
pub fn hiding_plans(bit_vars: usize, target: BinTarget, dest: Destination) -> impl Iterator<Item = &'static BinPlan> {
    hiding_table(target, dest).iter().filter(move |p| p.bit_vars == bit_vars && p.target == target)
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

    /// Whether these parameters are a row's, witness and query count included: then Lean's
    /// `Row.OpeningSound` is of them, and their count is not the result of a search in this crate
    /// alone.
    pub fn is_row(&self) -> bool {
        self.canonical().as_ref() == Ok(self)
            && plans(self.bit_vars, self.target).any(|row| {
                (row.log_inv_rate, row.folds, row.final_vars, row.pow_bits, row.queries)
                    == (self.log_inv_rate, self.fold_schedule.as_slice(), self.final_vars, self.pow_bits, self.queries)
            })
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

    /// Every row of the destination tiers, transparent and hiding, at both destinations: built
    /// from its integers it is what the accounting's search gives for its shape (so `canonical`
    /// recognises it), it meets its tier (`Common128`: `2^-128` a round, grinding in full;
    /// `Everyday80`: `2^-168` a round and both envelopes at 32-byte digests, grinding at half) and
    /// one query fewer misses it; its digests are 32 bytes.
    #[test]
    fn every_destination_row_is_the_accountings_least_query_count() {
        let tables = [
            common_rows::COMMON_CHAIN_ROWS,
            common_rows::COMMON_OFFCHAIN_ROWS,
            common_rows::COMMON_HIDING_CHAIN_ROWS,
            common_rows::COMMON_HIDING_OFFCHAIN_ROWS,
            everyday_rows::EVERYDAY_CHAIN_ROWS,
            everyday_rows::EVERYDAY_OFFCHAIN_ROWS,
            everyday_rows::EVERYDAY_HIDING_CHAIN_ROWS,
            everyday_rows::EVERYDAY_HIDING_OFFCHAIN_ROWS,
        ];
        for row in tables.into_iter().flatten() {
            let p = BinPcsParams::from_row(row).unwrap_or_else(|e| panic!("{row:?}: {e:?}"));
            let searched =
                BinPcsParams::new_with_schedule(row.bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, row.target, row.pow_bits)
                    .unwrap();
            assert_eq!(searched, p, "{row:?}");
            assert_eq!(p.digest_width(), crate::merkle::DigestWidth::W32, "{row:?}");
            let prox = p.proximity();
            let k = p.challenge_rounds();
            let ok = |q: usize| match row.target {
                BinTarget::Common128 => accounting::meets_common(&accounting::rbr(&prox, q, row.pow_bits, crate::pcs::MAX_CLAIMS)),
                BinTarget::Everyday80 => accounting::meets_everyday80(&accounting::rbr(&prox, q, row.pow_bits / 2, crate::pcs::MAX_CLAIMS), k),
                t => panic!("{t:?} has one row a size"),
            };
            assert!(ok(row.queries), "{row:?}");
            assert!(!ok(row.queries - 1), "{row:?}");
            assert_eq!(p.canonical().unwrap(), p, "{row:?}");
        }
    }

    /// A row whose shape a protocol chose is what the accounting's search gives for it at every
    /// target, and [`BinPcsParams::is_row`] knows it, with Keccak trees too. One query fewer is no
    /// row, and neither is a shape that nobody uses.
    #[test]
    fn a_shape_that_a_protocol_chose_is_a_row() {
        for row in SHAPED.into_iter().flatten() {
            let p = BinPcsParams::from_row(row).unwrap();
            let searched =
                BinPcsParams::new_with_schedule(row.bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, row.target, row.pow_bits)
                    .unwrap();
            assert_eq!(searched, p, "{row:?}");
            assert!(p.is_row() && p.clone().with_keccak_merkle().is_row(), "{row:?}");
            let fewer = BinPcsParams::from_row(&BinPlan { queries: row.queries - 1, ..*row }).unwrap();
            assert!(!fewer.is_row(), "{row:?}");
            let other = BinPcsParams::new_with_schedule(row.bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, row.target, 1).unwrap();
            assert!(!other.is_row(), "{row:?}");
        }
    }

    /// The destination picks the row of `Everyday80` and `Common128`, and only theirs; one
    /// transparent row per destination and size.
    #[test]
    fn destination_selects_rows_of_the_destination_tiers_only() {
        for n in 13..=40 {
            for tier in [BinTarget::Everyday80, BinTarget::Common128] {
                let chain = plan(n, tier, Destination::Chain).unwrap();
                let off = plan(n, tier, Destination::Offchain).unwrap();
                assert_eq!((chain.bit_vars, off.bit_vars, chain.target, off.target), (n, n, tier, tier));
                assert_eq!(BinPcsParams::for_destination(n, tier, Destination::Chain).unwrap(), BinPcsParams::from_row(chain).unwrap());
                assert_eq!(BinPcsParams::for_destination(n, tier, Destination::Offchain).unwrap(), BinPcsParams::from_row(off).unwrap());
                assert_eq!(BinPcsParams::for_target(n, tier), Err(BinPcsError::Size));
            }
            for t in TARGETS {
                assert_eq!(plan(n, t, Destination::Chain), plan(n, t, Destination::Offchain));
            }
        }
        assert_eq!(plan(12, BinTarget::Common128, Destination::Chain), None);
        assert_eq!(plan(41, BinTarget::Common128, Destination::Offchain), None);
    }

    /// One row per size and target, for every size the legacy shape accepted, and none outside.
    #[test]
    fn rows_cover_every_supported_size_once() {
        for target in TARGETS {
            let sizes: Vec<usize> = rows::BIN_PLANS.iter().filter(|p| p.target == target).map(|p| p.bit_vars).collect();
            for table in [
                common_rows::COMMON_CHAIN_ROWS,
                common_rows::COMMON_OFFCHAIN_ROWS,
                everyday_rows::EVERYDAY_CHAIN_ROWS,
                everyday_rows::EVERYDAY_OFFCHAIN_ROWS,
            ] {
                let common: Vec<usize> = table.iter().map(|p| p.bit_vars).collect();
                assert_eq!(common, (13..=40).collect::<Vec<_>>());
            }
            let want: Vec<usize> = (13..=66).filter(|&n| BinPcsParams::new(n, 2, 3, target).is_ok()).collect();
            assert_eq!(sizes, want, "{target:?}");
            assert_eq!(BinPcsParams::for_target(12, target), Err(BinPcsError::Size));
            assert_eq!(BinPcsParams::for_target(65, target), Err(BinPcsError::Size));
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

    /// Every row up to `2^18` bits opens and verifies a claim; the proof decodes to itself; a false
    /// claim, and a verifier holding the other target's row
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
                assert_eq!(pcs::BinPcsProof::from_bytes(&wire, p.digest_width()).as_ref(), Some(&proof));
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
        let p = BinPcsParams::new_with_schedule(24, 3, vec![5, 3], 10, BinTarget::Everyday80, 0).unwrap();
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
