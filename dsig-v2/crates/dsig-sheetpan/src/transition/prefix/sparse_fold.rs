//! Sumcheck for a public Boolean incidence tensor. Duplicate indices add
//! in characteristic two. The support may be much smaller than the cube.
//!
//! At a block [a,b), with prior challenges r and request p, compute
//! M(r, x, p[b..]) for the 2^(b-a) local Boolean x. This contracts every
//! later coordinate against its equality weight in one sparse pass. The
//! remaining weight is alpha * eq(r,p[..a]) * eq(x,p[a..b]). Thus the
//! local degree-two messages are exactly those of the full dense product.
//! After this block, recompute from the original support with the new r.

use dsig_binfield::{
    BinExt as E, BinTranscript,
    ext::{fold_slice, mul_add_slice, pair_products_c02},
    poly::{eq_eval, eq_table},
};
use dsig_field::par;

const ROUND: &[u8] = b"dsig-slab/carried-matrix/fold/round";

/// Range links supply both values of the low selector. Their sum has
/// coefficient one at every selector challenge. Unpaired entries still
/// carry the genuine low factor. No divisions or distinctness premises.
fn separate(mut indices: Vec<u64>) -> (Vec<u64>, Vec<u64>) {
    indices.sort_unstable();
    let mut single = Vec::new();
    let mut pairs = 0;
    let mut i = 0;
    while i < indices.len() {
        let x = indices[i];
        if x & 1 == 0 && indices.get(i + 1) == Some(&(x + 1)) {
            indices[pairs] = x;
            pairs += 1;
            i += 2;
        } else {
            single.push(x);
            i += 1;
        }
    }
    indices.truncate(pairs);
    (indices, single)
}

/// Delete the local block from the address to index equality tables
/// over the already bound prefix and still unbound suffix together.
fn contract(indices: &[u64], outside: &[E], start: usize, width: usize, dst: &mut [E]) {
    if indices.is_empty() {
        return;
    }
    let size = 1usize << width;
    let low = (1u64 << start) - 1;
    let tables: Vec<_> = outside.chunks(16).map(eq_table).collect();
    let end = start + width;
    let workers = par::threads().min(indices.len().div_ceil(1 << 17));
    let chunk = indices.len().div_ceil(workers);
    let parts = par::map_range(workers, 1, |worker| {
        let mut row = vec![E::ZERO; size];
        // Sorted support makes adjacent outer products share their
        // high factors. Reuse those within a worker's slice.
        let mut prev = u64::MAX;
        let mut high = E::ONE;
        let from = worker * chunk;
        for &x in &indices[from..indices.len().min(from + chunk)] {
            let j = ((x >> start) as usize) & (size - 1);
            let z = (x & low) | ((x >> end) << start);
            let v = if let Some(first) = tables.first() {
                let upper = z >> 16;
                if upper != prev {
                    high = tables.iter().skip(1).enumerate().fold(E::ONE, |p, (i, t)| {
                        let v = t[((upper >> (16 * i)) & 65535) as usize];
                        if i == 0 { v } else { p * v }
                    });
                    prev = upper;
                }
                let value = first[(z & 65535) as usize];
                if tables.len() == 1 {
                    value
                } else {
                    value * high
                }
            } else {
                E::ONE
            };
            row[j] ^= v;
        }
        row
    });
    for part in parts {
        for (x, y) in dst.iter_mut().zip(part) {
            *x ^= y;
        }
    }
}

pub(super) fn prove(
    n: usize,
    indices: Vec<u64>,
    points: &[&[E]],
    alphas: &[E],
    t: &mut BinTranscript,
) -> (Vec<[E; 2]>, Vec<E>, E) {
    assert!(n <= 63 && indices.iter().all(|&i| i < 1u64 << n));
    assert_eq!(points.len(), alphas.len());
    assert!(points.iter().all(|p| p.len() == n));
    if n == 0 {
        return (vec![], vec![], E::from_bit(indices.len() & 1 != 0));
    }
    // Equal-sized blocks keep scratch at most 2^16 rows per claim.
    // The 56-coordinate link matrix requires four 14-bit blocks.
    let width = n.div_ceil(n.div_ceil(16));
    let (pairs, single) = separate(indices);
    let mut rounds = Vec::with_capacity(n);
    let mut rho = Vec::with_capacity(n);
    for start in (0..n).step_by(width) {
        let end = (start + width).min(n);
        let bits = end - start;
        let size = 1usize << bits;
        // The last block has no suffix. Use a single matrix, sum the
        // weights, and extract the actual matrix evaluation at the end.
        let count = if end == n { 1 } else { points.len() };
        let mut matrix = vec![E::ZERO; count * size];
        let mut weight = vec![E::ZERO; count * size];
        for (j, dst) in matrix.chunks_mut(size).enumerate() {
            let mut outside = rho.clone();
            if end != n {
                outside.extend_from_slice(&points[j][end..]);
            }
            if !pairs.is_empty() {
                // Paired indices retain a zero selector bit. After its
                // round, eq(0,0) supplies the required unit factor.
                if start > 0 {
                    outside[0] = E::ZERO;
                }
                contract(&pairs, &outside, start, bits, dst);
                if start == 0 {
                    for pair in dst.chunks_exact_mut(2) {
                        pair[1] = pair[0];
                    }
                } else {
                    outside[0] = rho[0];
                }
            }
            contract(&single, &outside, start, bits, dst);
        }
        for (i, (&p, &alpha)) in points.iter().zip(alphas).enumerate() {
            let off = if end == n { 0 } else { i * size };
            let scale = alpha * eq_eval(&rho, &p[..start]);
            mul_add_slice(
                scale,
                &eq_table(&p[start..end]),
                &mut weight[off..off + size],
            );
        }

        // Adjacent pairs never straddle two claims while a block has
        // at least one remaining coordinate, so SIMD handles all k at once.
        let mut len = matrix.len();
        let mut m = vec![E::ZERO; len / 2];
        let mut w = vec![E::ZERO; len / 2];
        for _ in start..end {
            let msg = pair_products_c02(&matrix[..len], &weight[..len]);
            t.absorb_ext(ROUND, &msg);
            let r = t.challenge_ext();
            rounds.push(msg);
            rho.push(r);
            fold_slice(&matrix[..len], r, &mut m[..len / 2]);
            fold_slice(&weight[..len], r, &mut w[..len / 2]);
            core::mem::swap(&mut m, &mut matrix);
            core::mem::swap(&mut w, &mut weight);
            len /= 2;
        }
        if end == n {
            return (rounds, rho, matrix[0]);
        }
    }
    unreachable!()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::carried_public::{
        DenseMatrixOracle, PublicMatrixClaim, PublicMatrixFoldProof, PublicMatrixOracle,
        decide_public_matrix_claim, fold_public_matrix_claims, prove_fold_public_matrix_claims,
    };

    struct Incidence {
        dense: DenseMatrixOracle,
        indices: Vec<u64>,
    }
    impl PublicMatrixOracle for Incidence {
        fn matrix_id(&self) -> dsig_binfield::BinDigest {
            self.dense.matrix_id()
        }
        fn kind(&self) -> dsig_slab::carried_public::PublicMatrixKind {
            self.dense.kind()
        }
        fn eval(&self, x: &[E]) -> E {
            self.dense.eval(x)
        }
        fn prove_fold_sumcheck(
            &self,
            points: &[&[E]],
            alphas: &[E],
            t: &mut BinTranscript,
        ) -> (Vec<[E; 2]>, Vec<E>, E) {
            prove(self.num_vars(), self.indices.clone(), points, alphas, t)
        }
    }

    #[test]
    fn sparse_fold_matches_dense_including_duplicates_and_false_claims() {
        let mut rng = SplitMix64::new(17);
        for n in [1, 6, 17] {
            let mask = (1u64 << n) - 1;
            let mut indices: Vec<_> = (0..(1usize << n.min(12)))
                .map(|_| rng.next_u64() & mask)
                .collect();
            indices.extend([mask, mask, 0, 0, 1, mask - 1, mask]);
            let mut values = vec![E::ZERO; 1 << n];
            for &i in &indices {
                values[i as usize] ^= E::ONE;
            }
            let oracle = Incidence {
                dense: DenseMatrixOracle::new(b"link-incidence", values),
                indices,
            };
            let mut t = BinTranscript::new(b"matrix-fold-dense");
            let mut claims: Vec<_> = (0..3)
                .map(|i| {
                    let point = match i {
                        0 => vec![E::ZERO; n],
                        1 => vec![E::ONE; n],
                        _ => t.challenge_exts(n),
                    };
                    PublicMatrixClaim {
                        matrix_id: oracle.matrix_id(),
                        kind: oracle.kind(),
                        claimed_val: oracle.eval(&point),
                        point,
                    }
                })
                .collect();
            for false_claim in [false, true] {
                if false_claim {
                    claims[1].claimed_val ^= E::ONE;
                }
                let (mut sparse, mut dense, mut verifier) = (t.clone(), t.clone(), t.clone());
                let (candidate, root) =
                    prove_fold_public_matrix_claims(&oracle, &claims, &mut sparse).unwrap();
                let reference =
                    prove_fold_public_matrix_claims(&oracle.dense, &claims, &mut dense).unwrap();
                assert_eq!((&candidate, &root), (&reference.0, &reference.1));
                assert_eq!(sparse.challenge_ext(), dense.challenge_ext());
                let wire = PublicMatrixFoldProof::from_bytes(&candidate.to_bytes()).unwrap();
                let checked = fold_public_matrix_claims(&claims, &wire, &mut verifier)
                    .and_then(|c| decide_public_matrix_claim(&oracle.dense, &c));
                assert_eq!(checked.is_err(), false_claim);
            }
        }
    }

    #[test]
    fn sparse_fold_wide_messages_match_literal_point_masses() {
        use dsig_binfield::poly::eq_at_index;
        for n in [0, 33, 56, 63] {
            let hi = (1u64 << n) - 1;
            let mut indices = vec![hi, hi, 0];
            if n > 0 {
                indices.extend([hi - 1, hi, 0, 1, 1, 9, hi / 3]);
            }
            let mut t = BinTranscript::new(b"matrix-fold-wide");
            let p = t.challenge_exts(n);
            let q = vec![E::ZERO; n];
            let points = [p.as_slice(), q.as_slice(), p.as_slice()];
            let alphas = [E::ONE, t.challenge_ext(), E::ZERO];
            let mut control = t.clone();
            let (rounds, rho, value) = prove(n, indices.clone(), &points, &alphas, &mut t);
            let mass = |z: &[E], i: u64| eq_at_index(z, i as usize);
            for (j, &msg) in rounds.iter().enumerate() {
                let mut want = [E::ZERO; 2];
                for (&point, a) in points.iter().zip(alphas) {
                    let scale = a * eq_eval(&rho[..j], &point[..j]);
                    for &index in &indices {
                        let e = scale
                            * mass(&rho[..j], index)
                            * mass(&point[j + 1..], index >> (j + 1));
                        if (index >> j) & 1 == 0 {
                            want[0] ^= e * (E::ONE ^ point[j]);
                        }
                        want[1] ^= e;
                    }
                }
                assert_eq!(msg, want);
                control.absorb_ext(ROUND, &want);
                assert_eq!(rho[j], control.challenge_ext());
            }
            assert_eq!(
                value,
                indices.iter().fold(E::ZERO, |a, &i| a ^ mass(&rho, i))
            );
        }
    }
}
