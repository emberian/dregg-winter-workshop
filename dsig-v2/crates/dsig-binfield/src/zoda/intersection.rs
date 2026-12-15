//! Public-data codec experiment. Keep the proof's original transcript and all Merkle paths.
//! A sampled row X[i] yields (G Y[:,j])[i] for every sampled column j by re-encoding
//! X[i] with G'. Only the missing evaluations of each Y column need to travel.

use super::*;
use dsig_field::rng::SplitMix64;
use std::time::Instant;

/// Every column has the same known positions. Interpolate only the missing prefix
/// values, then use the ordinary inverse LCH. Costs one O(n²) setup across columns.
struct PrefixInterpolation {
    direct: Vec<(usize, usize)>,
    missing: Vec<(usize, Vec<GF2_64>)>,
    domain_log: usize,
}

impl PrefixInterpolation {
    fn new(plan: &TensorZodaPlan, indices: &[usize]) -> Self {
        let n = plan.rows();
        assert_eq!(indices.len(), n);
        // The LCH coset offset cancels in each difference x_i + x_j = i XOR j.
        // Only public positions occur here. This table has at most 16n entries.
        let inv: Vec<_> = (0..plan.encoded_rows()).map(|i| GF2_64(i as u64).inverse()).collect();
        let mut direct = Vec::new();
        let mut present = vec![false; n];
        let mut weights = Vec::with_capacity(n);
        for (j, &x) in indices.iter().enumerate() {
            if x < n {
                direct.push((x, j));
                present[x] = true;
            }
            let mut w = GF2_64::ONE;
            for &y in indices {
                if x != y {
                    w *= inv[x ^ y];
                }
            }
            weights.push(w);
        }
        let mut missing = Vec::new();
        for (i, &known) in present.iter().enumerate() {
            if !known {
                let num = indices.iter().fold(GF2_64::ONE, |v, &x| v * GF2_64((i ^ x) as u64));
                // Lagrange basis L_j(i) = product_k(i + x_k) * w_j / (i + x_j).
                let coeff = indices
                    .iter()
                    .zip(&weights)
                    .map(|(&x, &w)| num * w * inv[i ^ x])
                    .collect();
                missing.push((i, coeff));
            }
        }
        Self {
            direct,
            missing,
            domain_log: plan.row_vars + plan.log_inv_rate_r,
        }
    }

    fn decode(&self, values: &[GF2_64]) -> Vec<GF2_64> {
        let mut prefix = vec![GF2_64::ZERO; values.len()];
        for &(i, j) in &self.direct {
            prefix[i] = values[j];
        }
        for (i, row) in &self.missing {
            prefix[*i] = row.iter().zip(values).fold(GF2_64::ZERO, |a, (&w, &x)| a ^ (w * x));
        }
        lch_inverse_prefix(&prefix, self.domain_log)
    }
}

/// The prover and decoder independently derive these positions. None are transmitted.
struct Queries {
    rows: Vec<usize>,
    cols: Vec<usize>,
    extra: Vec<usize>,
}

impl Queries {
    fn derive(
        state: (&TensorZodaPlan, &ZodaCommitment),
        point: (&[BinExt], &[BinExt]),
        proof: &ZodaSampleProof,
        transcript: &BinTranscript,
    ) -> Result<Self, ZodaError> {
        let (plan, com) = state;
        let mut t = transcript.clone();
        absorb_zoda_header(plan, com, &mut t);
        let (rows, cols) = verified_query_indices(plan, point.0, point.1, proof, true, &mut t)?;
        let extra = (0..plan.encoded_rows())
            .filter(|i| rows.binary_search(i).is_err())
            .take(plan.rows().saturating_sub(rows.len()))
            .collect();
        Ok(Self { rows, cols, extra })
    }

    /// Replace the columns by a column-major vector of canonical extra symbols.
    fn compact(&self, plan: &TensorZodaPlan, proof: &mut ZodaSampleProof) -> Vec<GF2_64> {
        let cols = core::mem::take(&mut proof.y_cols);
        let mut extra = Vec::with_capacity(cols.len() * self.extra.len());
        if !self.extra.is_empty() {
            for col in cols {
                let encoded = lch_encode_gf64(&col, plan.log_inv_rate_r);
                extra.extend(self.extra.iter().map(|&i| encoded[i]));
            }
        }
        extra
    }

    fn expand(&self, plan: &TensorZodaPlan, proof: &mut ZodaSampleProof, extra: &[GF2_64]) -> Result<(), ZodaError> {
        if !proof.y_cols.is_empty()
            || proof.x_rows.len() != self.rows.len()
            || proof.x_rows.iter().any(|r| r.len() != plan.cols())
            || extra.len() != self.extra.len() * self.cols.len()
        {
            return Err(ZodaError::Shape);
        }
        let count = self.rows.len().min(plan.rows());
        let z_rows = par::map_range(count, 16, |i| lch_encode_gf64(&proof.x_rows[i], plan.log_inv_rate_c));
        let indices: Vec<_> = self.rows[..count].iter().chain(&self.extra).copied().collect();
        let interpolation = PrefixInterpolation::new(plan, &indices);
        proof.y_cols = par::map_range(self.cols.len(), 4, |j| {
            let mut known = Vec::with_capacity(plan.rows());
            known.extend(z_rows.iter().map(|row| row[self.cols[j]]));
            let start = j * self.extra.len();
            known.extend_from_slice(&extra[start..start + self.extra.len()]);
            interpolation.decode(&known)
        });
        Ok(())
    }
}

/// Separate layout probe. Hold the sampled positions fixed to price a shared
/// path. A real protocol would absorb a different header and resample.
fn measure_joint_rows(state: &ZodaProverState, rows: &[usize], proof: &ZodaSampleProof) {
    const TREE_XZ: u64 = 0xD3;
    let plan = state.plan();
    let height = plan.row_vars + plan.log_inv_rate_r;
    let leaf = |i: usize, x: &[GF2_64]| {
        let mut words = plan.descriptor_words().map(GF2_64).to_vec();
        words.extend_from_slice(x);
        words.extend(lch_encode_gf64(x, plan.log_inv_rate_c));
        hash_leaf_gf64(TREE_XZ, i as u64, &words)
    };
    let tree = BinMerkleTree::new(
        TREE_XZ,
        par::map_range(plan.encoded_rows(), 4, |i| leaf(i, state.x_row(i))),
    );
    let siblings = tree.open(rows);
    assert_eq!(siblings.len(), proof.siblings_x.len());
    assert_eq!(siblings.len(), proof.siblings_z.len());
    let mut leaves: Vec<_> = rows.iter().zip(&proof.x_rows).map(|(&i, x)| (i, leaf(i, x))).collect();
    let root = |opened: &[(usize, BinDigest)]| bin_root_from_opening(TREE_XZ, height, opened, &siblings);
    assert_eq!(root(&leaves), Some(tree.root()));
    let mut changed = proof.x_rows[0].clone();
    changed[0] ^= GF2_64::ONE;
    leaves[0].1 = leaf(rows[0], &changed);
    assert_ne!(root(&leaves), Some(tree.root()));
    eprintln!(
        "{}x{} X+Z sibling bytes={} joint sibling bytes={} (roots excluded)",
        plan.rows(),
        plan.cols(),
        (proof.siblings_x.len() + proof.siblings_z.len()) * BIN_DIGEST_BYTES,
        siblings.len() * BIN_DIGEST_BYTES
    );
}

fn measure(row_vars: usize, col_vars: usize, expect_extra: bool) {
    let plan = TensorZodaPlan::with_options(
        row_vars,
        col_vars,
        2,
        2,
        ZodaSecurityTarget::Qrom128,
        ZodaRadiusMode::ReedSolomonHalf,
        18,
    )
    .unwrap();
    let mut rng = SplitMix64::new(0x20da_c0de);
    let data: Vec<_> = (0..plan.total_data_words()).map(|_| GF2_64(rng.next_u64())).collect();
    let (com, state) = commit_zoda(&plan, &data).unwrap();
    let mut t = BinTranscript::new(b"zoda/public-intersection/v1");
    absorb_zoda_header(&plan, &com, &mut t);
    let r_row: Vec<_> = (0..row_vars).map(|_| t.challenge_ext()).collect();
    let r_col: Vec<_> = (0..col_vars).map(|_| t.challenge_ext()).collect();
    let mut prover = t.clone();
    let (proof, eval) = open_zoda_mle(&state, &r_row, &r_col, &mut prover).unwrap();
    let mut packet = proof.clone();
    let queries = |p: &ZodaSampleProof| Queries::derive((&plan, &com), (&r_row, &r_col), p, &t).unwrap();
    let extra = queries(&proof).compact(&plan, &mut packet);
    let decoder = queries(&packet);
    assert_eq!(!decoder.extra.is_empty(), expect_extra);
    let compact = packet.byte_len() + extra.len() * 8;
    let saved = decoder.rows.len().min(plan.rows()) * decoder.cols.len() * 8;
    assert_eq!(proof.byte_len(), compact + saved);
    if !extra.is_empty() {
        assert!(decoder.expand(&plan, &mut packet, &extra[1..]).is_err());
    }
    let start = Instant::now();
    decoder.expand(&plan, &mut packet, &extra).unwrap();
    let elapsed = start.elapsed();
    // Independently decode the first column using the general Newton routine.
    // Keep this control outside the timed shared-interpolation measurement.
    let mut samples: Vec<_> = decoder
        .rows
        .iter()
        .zip(&packet.x_rows)
        .take(plan.rows())
        .map(|(&i, row)| (i, lch_encode_gf64(row, plan.log_inv_rate_c)[decoder.cols[0]]))
        .collect();
    samples.extend(decoder.extra.iter().copied().zip(extra.iter().copied()));
    assert_eq!(
        lch_erasure_decode(row_vars, plan.log_inv_rate_r, &samples).unwrap(),
        packet.y_cols[0]
    );
    assert_eq!(packet, proof);
    let start = Instant::now();
    assert_eq!(
        verify_zoda_mle(&plan, &com, &r_row, &r_col, &packet, &mut t).unwrap(),
        eval
    );
    let verify = start.elapsed();
    assert_eq!(prover.challenge_ext(), t.challenge_ext());
    measure_joint_rows(&state, &decoder.rows, &proof);
    eprintln!(
        "{}x{} rows={} cols={} extra/col={} original={} compact={} saved={} decode={elapsed:?} verify={verify:?}",
        plan.rows(),
        plan.cols(),
        decoder.rows.len(),
        decoder.cols.len(),
        decoder.extra.len(),
        proof.byte_len(),
        compact,
        saved
    );
}

#[test]
fn covered_columns() {
    measure(7, 7, false);
}

#[test]
fn partly_covered_columns() {
    measure(9, 7, true);
}
