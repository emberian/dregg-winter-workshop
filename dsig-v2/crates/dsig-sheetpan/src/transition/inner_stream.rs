//! Bounded-memory binary inner reduction. The low four coordinates are
//! eliminated before storing both children's weights together. The left
//! prefix runs again on a private copy of its original transcript.

use super::{
    LABEL_UNI_INNER, add_prior_claim, finish_quad_bits_par, fold_prefix_in_place,
};
use dsig_binfield::{
    BinExt, BinTranscript,
    ext::scale_slice,
    poly::{eq_eval, eq_table},
};
use dsig_field::par;
use dsig_slab::Claim;

const LOW: usize = 4;
const BLOCK: usize = 1 << LOW;
type Inner = (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt);

// Entry [j][i] is the sum over high addresses h of M[h,j] W[h,i].
// This orientation lets each set bit select an entire contiguous row.
struct Cross([[BinExt; BLOCK]; BLOCK]);

impl Cross {
    fn zero() -> Self {
        Self([[BinExt::ZERO; BLOCK]; BLOCK])
    }

    fn project(w: &[BinExt], words: &[u64]) -> Self {
        debug_assert_eq!(w.len(), words.len() * 64);
        *par::fold_range(
            words.len(),
            1024,
            || Box::new(Self::zero()),
            |mut acc, k| {
                let word = words[k];
                if word != 0 {
                    for offset in (0..64).step_by(BLOCK) {
                        let mut mask = (word >> offset) as u16;
                        let start = k * 64 + offset;
                        let row = &w[start..start + BLOCK];
                        while mask != 0 {
                            let j = mask.trailing_zeros() as usize;
                            for (dst, &v) in acc.0[j].iter_mut().zip(row) {
                                *dst ^= v;
                            }
                            mask &= mask - 1;
                        }
                    }
                }
                acc
            },
            |mut a, b| {
                for (x, y) in a.0.iter_mut().flatten().zip(b.0.iter().flatten()) {
                    *x ^= *y;
                }
                a
            },
        )
    }

    // eq(z,(h,i)) factors across the block boundary. Project each of
    // the 64 bit positions against the high word coordinates once,
    // then contract the two intra-word block coordinates.
    fn add_boundary(&mut self, words: &[u64], z: &[BinExt], c: BinExt) {
        assert_eq!(words.len(), 1 << (z.len() - 6));
        let high = eq_table(&z[6..]);
        let by_bit = par::fold_range(
            words.len(),
            1024,
            || Box::new([BinExt::ZERO; 64]),
            |mut sums, k| {
                let mut word = words[k];
                if high[k] != BinExt::ZERO {
                    while word != 0 {
                        sums[word.trailing_zeros() as usize] ^= high[k];
                        word &= word - 1;
                    }
                }
                sums
            },
            |mut a, b| {
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    *x ^= y;
                }
                a
            },
        );
        let block = eq_table(&z[LOW..6]);
        let low = eq_table(&z[..LOW]);
        for (j, row) in self.0.iter_mut().enumerate() {
            let mut value = BinExt::ZERO;
            for (k, &e) in block.iter().enumerate() {
                value ^= e * by_bit[k * BLOCK + j];
            }
            value *= c;
            for (dst, &e) in row.iter_mut().zip(&low) {
                *dst ^= value * e;
            }
        }
    }

    // Once both axes have been contracted at the previous challenges,
    // the diagonally aligned 2x2 blocks give all current pair products.
    fn message(&self, half: usize) -> [BinExt; 2] {
        let mut c0 = BinExt::ZERO;
        let mut c2 = BinExt::ZERO;
        for j in (0..2 * half).step_by(2) {
            c0 ^= self.0[j][j];
            c2 ^= self.0[j][j] ^ self.0[j][j + 1] ^ self.0[j + 1][j] ^ self.0[j + 1][j + 1];
        }
        [c0, c2]
    }

    fn bind(&mut self, half: usize, r: BinExt) {
        for j in 0..half {
            for i in 0..half {
                let a = self.0[2 * j][2 * i];
                let b = self.0[2 * j][2 * i + 1];
                let c = self.0[2 * j + 1][2 * i];
                let d = self.0[2 * j + 1][2 * i + 1];
                self.0[j][i] = a ^ r * (b ^ c ^ r * (a ^ b ^ c ^ d));
            }
        }
    }
}

/// The caller supplies the existing prefix and mixing procedures. Prefix
/// must be deterministic, including its additions into a zero weight table.
pub(crate) fn binary_inner<P: Eq, E>(
    words: &[u64],
    boundary: &[Claim],
    t: &mut BinTranscript,
    prefix: impl Fn(usize, &[u64], &mut BinTranscript, &mut [BinExt]) -> Result<P, E>,
    mix: impl FnOnce(&mut BinTranscript) -> (BinExt, Vec<BinExt>),
) -> Result<(Vec<P>, Inner), E> {
    assert!(words.len() >= 2 && words.len().is_power_of_two());
    let (left, right) = words.split_at(words.len() / 2);
    let width = left.len() * 64;
    let mut replay = t.clone();
    let mut w = vec![BinExt::ZERO; width];
    let p = prefix(0, left, t, &mut w)?;
    let mut joint = Cross::project(&w, left);
    drop(w);

    let mut w = vec![BinExt::ZERO; width];
    let q = prefix(1, right, t, &mut w)?;
    let (m, coeffs) = mix(t);
    assert_eq!(coeffs.len(), boundary.len());
    let rhs = Cross::project(&w, right);
    for (x, y) in joint.0.iter_mut().flatten().zip(rhs.0.iter().flatten()) {
        *x ^= m * *y;
    }
    for ((z, _), &c) in boundary.iter().zip(&coeffs) {
        joint.add_boundary(words, z, c);
    }
    let mut rounds = Vec::new();
    let mut point = Vec::new();
    for j in 0..LOW {
        let half = BLOCK >> (j + 1);
        let msg = joint.message(half);
        t.absorb_ext(LABEL_UNI_INNER, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        joint.bind(half, r);
        fold_prefix_in_place(&mut w, r);
    }

    // Apply the mixer only after folding. Retain just width / 16 entries
    // for the right child across the second execution of the left prefix.
    let mut saved = vec![BinExt::ZERO; w.len()];
    par::for_each_aligned_chunk_mut(&mut saved, 4096, 4, |off, dst| {
        scale_slice(m, &w[off..off + dst.len()], dst);
    });
    drop(w);
    let mut w = vec![BinExt::ZERO; width];
    let again = prefix(0, left, &mut replay, &mut w)?;
    assert!(p == again, "nondeterministic binary prefix");
    for &r in &point {
        fold_prefix_in_place(&mut w, r);
    }
    w.extend_from_slice(&saved);
    drop(saved);
    for ((z, _), c) in boundary.iter().zip(coeffs) {
        let (lo, hi) = z.split_at(LOW);
        add_prior_claim(&mut w, hi, c * eq_eval(lo, &point));
    }
    let inner = finish_quad_bits_par(w, words, LABEL_UNI_INNER, t, rounds, point);
    Ok((vec![p, q], inner))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::prove_quad_bits_par;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn joint_matches_dense_transcript() {
        let mut rng = SplitMix64::new(0x5d62);
        for vars in [7, 9, 13, 18] {
            let width = 1usize << (vars - 1);
            let words: Vec<_> = (0..width / 32)
                .map(|i| match i % 6 {
                    1 => 0,
                    2 => u64::MAX,
                    _ => rng.next_u64(),
                })
                .collect();
            let mut t = BinTranscript::new(b"stream joint");
            let mut boundary: Vec<_> = (0..4)
                .map(|_| (t.challenge_exts(vars), t.challenge_ext()))
                .collect();
            // Exercise a lifted segment with a non-Boolean view bit, a
            // fully Boolean address and a point confined to the right.
            boundary[0].0[5..vars - 1].fill(BinExt::ZERO);
            boundary[1].0.fill(BinExt::ONE);
            boundary[2].0[vars - 1] = BinExt::ONE;
            let prefix = |i: usize, part: &[u64], t: &mut BinTranscript, w: &mut [BinExt]| {
                assert_eq!(part, &words[i * width / 64..(i + 1) * width / 64]);
                t.absorb_count(b"child", i);
                for v in w.iter_mut() {
                    *v ^= t.challenge_ext();
                }
                Ok::<_, ()>(t.challenge_ext())
            };
            let mix = |t: &mut BinTranscript| {
                for (z, v) in &boundary {
                    t.absorb_ext(b"point", z);
                    t.absorb_ext(b"value", &[*v]);
                }
                (t.challenge_ext(), t.challenge_exts(boundary.len()))
            };
            let mut dense = t.clone();
            let (proofs, inner) = binary_inner(&words, &boundary, &mut t, prefix, mix).unwrap();

            let mut w = vec![BinExt::ZERO; 2 * width];
            for (i, dst) in w.chunks_mut(width).enumerate() {
                let part = &words[i * width / 64..(i + 1) * width / 64];
                assert_eq!(prefix(i, part, &mut dense, dst), Ok(proofs[i]));
            }
            let (m, coeffs) = mix(&mut dense);
            for x in &mut w[width..] {
                *x *= m;
            }
            for ((z, _), c) in boundary.iter().zip(coeffs) {
                add_prior_claim(&mut w, z, c);
            }
            let expected = prove_quad_bits_par(w, &words, LABEL_UNI_INNER, &mut dense);
            assert_eq!(inner, expected);
            assert_eq!(t.challenge_ext(), dense.challenge_ext());
        }
    }
}
