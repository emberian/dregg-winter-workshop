//! Additive weight representations for the same inner polynomial.
//! Projection happens before field expansion; proof and verifier stay unchanged.
use dsig_binfield::{
    BinExt,
    ext::pair_products_c02,
    poly::{WordBitMap, eq_eval, eq_table, fold, transpose64},
};
use dsig_field::par;
use dsig_slab::hidden::Tx;

/// An accumulator for public linear weights. Implementations can specialize
/// already bound variables instead of materializing the entire bit cube.
pub trait WeightSink {
    fn len(&self) -> usize;
    fn add(&mut self, index: usize, value: BinExt);
    /// The callback must XOR-add contributions to its slice.
    fn expand<const N: usize>(&mut self, offset: usize, f: impl FnOnce(&mut [BinExt])) {
        let mut block = [BinExt::ZERO; N];
        f(&mut block);
        for (i, v) in block.into_iter().enumerate() {
            if v != BinExt::ZERO {
                self.add(offset + i, v);
            }
        }
    }
    /// Add a sum of word weights sharing one 64-bit factor. Each
    /// emitted address receives the same coefficient, with multiplicity.
    /// The default implementation expands the tensor literally.
    fn add_word_product(
        &mut self,
        bits: &[BinExt],
        emit: impl FnOnce(&mut dyn FnMut(&[usize], BinExt)),
    ) {
        assert_eq!(bits.len(), 64);
        emit(&mut |addresses, value| {
            for &word in addresses {
                for (i, &b) in bits.iter().enumerate() {
                    self.add(word * 64 + i, b * value);
                }
            }
        });
    }
    /// Batch a whole stream of GF(2^64) words under the same X basis.
    fn add_gf64_product(&mut self, emit: impl FnOnce(&mut dyn FnMut(&[usize], BinExt))) {
        let mut basis = [BinExt::ZERO; 64];
        crate::structured::expand_gf64_frob_weights(&mut basis, 0, BinExt::ONE);
        self.add_word_product(&basis, emit);
    }
    /// Factor the 320 identity-Frobenius basis weights into five
    /// Y powers and one shared 64-element X basis. Each emitted pair
    /// is the word address of limb zero and its extension coefficient.
    /// Slot storage uses stride 1, planar FFT storage uses the plane size.
    fn add_extension_product(
        &mut self,
        stride: usize,
        emit: impl FnOnce(&mut dyn FnMut(usize, BinExt)),
    ) {
        self.add_gf64_product(|add| {
            emit(&mut |base, mut c| {
                for k in 0..5 {
                    add(&[base + k * stride], c);
                    if k < 4 {
                        c = c.mul_y();
                    }
                }
            });
        });
    }
    /// Add `rows[r] * c` at word `base + stride * r + q` for every `(q, c)` in `words` (`q <
    /// stride`), all under one 64-bit factor: bit `i` of each word weighs `bits[i]`. The weights
    /// of a segment's slots or records, a row weight times a word weight. The default expands it
    /// through [`Self::add_word_product`].
    fn add_word_grid(&mut self, bits: &[BinExt; 64], base: usize, stride: usize, rows: &[BinExt], words: &[(usize, BinExt)]) {
        self.add_word_product(bits, |add| {
            for (r, &w) in rows.iter().enumerate() {
                if w != BinExt::ZERO {
                    for &(q, c) in words {
                        add(&[base + stride * r + q], w * c);
                    }
                }
            }
        });
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt);
}
impl WeightSink for [BinExt] {
    fn len(&self) -> usize {
        <[BinExt]>::len(self)
    }
    fn add(&mut self, i: usize, v: BinExt) {
        self[i] ^= v;
    }
    fn expand<const N: usize>(&mut self, offset: usize, f: impl FnOnce(&mut [BinExt])) {
        f(&mut self[offset..offset + N]);
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt) {
        crate::unified::add_prior_claim(self, z, scale);
    }
}
impl WeightSink for Vec<BinExt> {
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn add(&mut self, i: usize, v: BinExt) {
        self[i] ^= v;
    }
    fn expand<const N: usize>(&mut self, offset: usize, f: impl FnOnce(&mut [BinExt])) {
        self.as_mut_slice().expand::<N>(offset, f);
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt) {
        self.as_mut_slice().add_eq(z, scale);
    }
}

pub(crate) struct Cross<'a> {
    words: &'a [u64],
    entries: Vec<BinExt>,
}
impl<'a> Cross<'a> {
    pub fn new(words: &'a [u64]) -> Self {
        Self {
            words,
            entries: vec![BinExt::ZERO; 4096],
        }
    }
    /// Entry (i,j) sums W[h,i] M[h,j] over word addresses h. The view
    /// selector is part of h, so mixing the two matrices is linear.
    /// Future equality additions must see the entire concatenated table.
    pub fn add_view(&mut self, index: usize, view: Self, scale: BinExt) {
        let n = view.words.len();
        assert!(std::ptr::eq(
            &self.words[index * n..(index + 1) * n],
            view.words
        ));
        for (x, y) in self.entries.iter_mut().zip(view.entries) {
            *x ^= scale * y;
        }
    }

    /// The first six inner rounds, sent through `tx`; the messages as sent and the point.
    pub fn rounds(
        mut self,
        label: &[u8],
        tx: &mut Tx<'_>,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>) {
        let mut rounds = vec![];
        let mut point = vec![];
        for k in 0..6 {
            let n = 64 >> k;
            let mut c = [BinExt::ZERO; 2];
            for i in (0..n).step_by(2) {
                let p = i * n + i;
                c[0] ^= self.entries[p];
                c[1] ^= self.entries[p]
                    ^ self.entries[p + 1]
                    ^ self.entries[p + n]
                    ^ self.entries[p + n + 1];
            }
            let r = {
                rounds.push(tx.send_pair(label, c));
                tx.draw_challenge()
            };
            point.push(r);
            let half = n / 2;
            for i in 0..half {
                for j in 0..half {
                    let p = 2 * (i * n + j);
                    let a = self.entries[p];
                    let b = self.entries[p + 1] ^ self.entries[p + n];
                    let d = self.entries[p + n + 1];
                    self.entries[i * half + j] = a ^ r * (b ^ r * (a ^ b ^ d));
                }
            }
        }
        (rounds, point)
    }
}
impl WeightSink for Cross<'_> {
    fn len(&self) -> usize {
        self.words.len() * 64
    }
    fn add(&mut self, i: usize, v: BinExt) {
        if v == BinExt::ZERO {
            return;
        }
        let row = &mut self.entries[64 * (i % 64)..][..64];
        let mut mask = self.words[i / 64];
        while mask != 0 {
            row[mask.trailing_zeros() as usize] ^= v;
            mask &= mask - 1;
        }
    }
    fn add_word_product(
        &mut self,
        bits: &[BinExt],
        emit: impl FnOnce(&mut dyn FnMut(&[usize], BinExt)),
    ) {
        assert_eq!(bits.len(), 64);
        // Project the word combination before taking the outer product.
        // Correct even for false witnesses and repeated addresses.
        let mut sums = [BinExt::ZERO; 64];
        emit(&mut |addresses, value| {
            let mut mask = addresses.iter().fold(0u64, |m, &i| m ^ self.words[i]);
            while mask != 0 {
                sums[mask.trailing_zeros() as usize] ^= value;
                mask &= mask - 1;
            }
        });
        for (i, &bit) in bits.iter().enumerate() {
            for (j, &sum) in sums.iter().enumerate() {
                self.entries[i * 64 + j] ^= bit * sum;
            }
        }
    }
    /// Per word position `q`, the 64 sums `sum_r rows[r] bit_j(word(base + stride r + q))`, 64 rows
    /// at a time through a transpose and a [`WordBitMap`] of their weights, the blocks as tasks of
    /// the pool; then one product per position and sum.
    fn add_word_grid(&mut self, bits: &[BinExt; 64], base: usize, stride: usize, rows: &[BinExt], words: &[(usize, BinExt)]) {
        let table = self.words;
        let fresh = || vec![[BinExt::ZERO; 64]; words.len()];
        let per_word = par::fold_range(
            rows.len().div_ceil(64),
            4,
            fresh,
            |mut acc, blk| {
                let r0 = 64 * blk;
                let n = (rows.len() - r0).min(64);
                let mut weights = [BinExt::ZERO; 64];
                weights[..n].copy_from_slice(&rows[r0..r0 + n]);
                if weights.iter().all(|&x| x == BinExt::ZERO) {
                    return acc;
                }
                let map = WordBitMap::new(&weights);
                for (sums, &(q, _)) in acc.iter_mut().zip(words) {
                    let mut planes = [0u64; 64];
                    let mut any = 0u64;
                    for (k, plane) in planes.iter_mut().take(n).enumerate() {
                        *plane = table[base + stride * (r0 + k) + q];
                        any |= *plane;
                    }
                    if any == 0 {
                        continue;
                    }
                    transpose64(&mut planes);
                    for c in 0..8 {
                        let chunk: &[u64; 8] = planes[8 * c..8 * c + 8].try_into().expect("eight planes");
                        if chunk.iter().any(|&x| x != 0) {
                            let vals = map.eval8(chunk);
                            for i in 0..8 {
                                sums[8 * c + i] ^= vals[i];
                            }
                        }
                    }
                }
                acc
            },
            |mut x, y| {
                for (a, b) in x.iter_mut().zip(&y) {
                    for j in 0..64 {
                        a[j] ^= b[j];
                    }
                }
                x
            },
        );
        let mut sums = [BinExt::ZERO; 64];
        for (s, &(_, c)) in per_word.iter().zip(words) {
            for j in 0..64 {
                sums[j] ^= c * s[j];
            }
        }
        for (i, &bit) in bits.iter().enumerate() {
            if bit != BinExt::ZERO {
                for (j, &sum) in sums.iter().enumerate() {
                    self.entries[i * 64 + j] ^= bit * sum;
                }
            }
        }
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt) {
        if scale == BinExt::ZERO {
            return;
        }
        assert_eq!(self.len(), 1 << z.len());
        let sums = dsig_binfield::pcs::lane_evals(self.words.len(), |i| self.words[i], &z[6..]);
        let low = eq_table(&z[..6]);
        for i in 0..64 {
            let s = scale * low[i];
            for (j, &v) in sums.iter().enumerate() {
                self.entries[64 * i + j] ^= s * v;
            }
        }
    }
}
/// Project directly into a caller-owned slice, one coefficient per word.
/// A view multiplier can be absorbed into the 64 low weights once.
pub(crate) struct Bound<'a> {
    low: &'a [BinExt],
    scale: BinExt,
    eq: Vec<BinExt>,
    weights: &'a mut [BinExt],
}
impl<'a> Bound<'a> {
    pub fn new(low: &'a [BinExt], weights: &'a mut [BinExt]) -> Self {
        Self::scaled(low, weights, BinExt::ONE)
    }

    pub fn scaled(low: &'a [BinExt], weights: &'a mut [BinExt], scale: BinExt) -> Self {
        assert_eq!(low.len(), 6);
        let mut eq = eq_table(low);
        if scale != BinExt::ONE {
            for v in &mut eq {
                *v *= scale;
            }
        }
        Self {
            low,
            scale,
            eq,
            weights,
        }
    }
}
impl WeightSink for Bound<'_> {
    fn len(&self) -> usize {
        self.weights.len() * 64
    }
    fn add(&mut self, i: usize, v: BinExt) {
        if v != BinExt::ZERO {
            self.weights[i / 64] ^= self.eq[i % 64] * v;
        }
    }
    fn add_word_product(
        &mut self,
        bits: &[BinExt],
        emit: impl FnOnce(&mut dyn FnMut(&[usize], BinExt)),
    ) {
        assert_eq!(bits.len(), 64);
        // eq already includes the binary view multiplier.
        let scale = self
            .eq
            .iter()
            .zip(bits)
            .fold(BinExt::ZERO, |z, (&a, &b)| z ^ a * b);
        emit(&mut |addresses, value| {
            let contribution = scale * value;
            for &word in addresses {
                self.weights[word] ^= contribution;
            }
        });
    }
    /// One product per word of the grid, the rows split across the pool (their words are
    /// disjoint).
    fn add_word_grid(&mut self, bits: &[BinExt; 64], base: usize, stride: usize, rows: &[BinExt], words: &[(usize, BinExt)]) {
        if rows.is_empty() {
            return;
        }
        let scale = self.eq.iter().zip(bits).fold(BinExt::ZERO, |z, (&a, &b)| z ^ a * b);
        let scaled: Vec<(usize, BinExt)> = words.iter().map(|&(q, c)| (q, scale * c)).collect();
        let end = (base + stride * rows.len()).min(self.weights.len());
        par::for_each_aligned_chunk_mut(&mut self.weights[base..end], stride, 1 << 10, |off, part| {
            for (i, slot) in part.chunks_mut(stride).enumerate() {
                let w = rows[off / stride + i];
                if w != BinExt::ZERO {
                    for &(q, c) in &scaled {
                        if q < slot.len() {
                            slot[q] ^= w * c;
                        }
                    }
                }
            }
        });
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt) {
        assert_eq!(self.len(), 1 << z.len());
        crate::unified::add_prior_claim(
            self.weights,
            &z[6..],
            self.scale * scale * eq_eval(self.low, &z[..6]),
        );
    }
}

/// The remaining inner rounds after [`Cross::rounds`], sent through `tx`; the messages as sent,
/// the point and the table's value there.
pub(crate) fn finish(
    mut w: Vec<BinExt>,
    words: &[u64],
    label: &[u8],
    tx: &mut Tx<'_>,
    mut rounds: Vec<[BinExt; 2]>,
    mut point: Vec<BinExt>,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let map = WordBitMap::new(&eq_table(&point).try_into().unwrap());
    let mut m = par::map_range(words.len(), 1024, |i| map.eval(words[i]));
    while w.len() > 1 {
        let msg = if w.len() >= 4096 {
            dsig_field::sumcheck::quadratic_message(&w, &m)
        } else {
            pair_products_c02(&w, &m)
        };
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    #[test]
    fn factored_basis_matches_slot_and_planar_expansion() {
        let mut t = BinTranscript::new(b"slot-layout");
        let coeffs = t.challenge_exts(7);
        for stride in [1, 8] {
            let mut dense = vec![BinExt::ZERO; 64 * 64];
            let mut got = dense.clone();
            let emit = |f: &mut dyn FnMut(usize, BinExt)| {
                for (j, &c) in coeffs.iter().enumerate() {
                    f(if stride == 1 { j * 8 } else { j }, c);
                }
                f(0, coeffs[1]);
            };
            emit(&mut |off, c| {
                let mut tmp = [BinExt::ZERO; 320];
                crate::structured::expand_binext_frob_weights(&mut tmp, 0, c);
                for (i, v) in tmp.into_iter().enumerate() {
                    dense[(off + (i / 64) * stride) * 64 + i % 64] ^= v;
                }
            });
            got.add_extension_product(stride, emit);
            assert_eq!(got, dense);
        }
    }

    #[test]
    fn word_products_match_expansion_on_overlaps_and_nonzero_residuals() {
        let mut tx = BinTranscript::new(b"word-product");
        let words = [0, 1, u64::MAX, 0xcafe, 0xcafe, 0xdead, 0xf0, 0x80];
        let bits = tx.challenge_exts(64);
        let terms = tx.challenge_exts(6);
        let emit = |f: &mut dyn FnMut(&[usize], BinExt)| {
            f(&[0], terms[0]);
            f(&[1, 2], terms[1]);
            f(&[3, 4], terms[2]);
            f(&[2, 5, 5], terms[3]);
            f(&[7, 6, 1], terms[4]);
            f(&[1, 2], terms[5]);
        };
        let mut dense = vec![BinExt::ZERO; 512];
        dense.add_word_product(&bits, emit);
        let mut ref_cross = Cross::new(&words);
        for (i, &v) in dense.iter().enumerate() {
            ref_cross.add(i, v);
        }
        let mut cross = Cross::new(&words);
        cross.add_word_product(&bits, emit);
        assert_eq!(cross.entries, ref_cross.entries);
        for point in [
            tx.challenge_exts(6),
            vec![BinExt::ZERO; 6],
            vec![BinExt::ONE; 6],
        ] {
            for scale in [tx.challenge_ext(), BinExt::ZERO, BinExt::ONE] {
                let mut expected = [BinExt::ZERO; 8];
                let mut actual = expected;
                let mut bound = Bound::scaled(&point, &mut expected, scale);
                for (i, &v) in dense.iter().enumerate() {
                    bound.add(i, v);
                }
                Bound::scaled(&point, &mut actual, scale).add_word_product(&bits, emit);
                assert_eq!(actual, expected);
            }
        }
    }

    /// A grid of row and word weights equals its literal word products on the dense, projected
    /// and bound sinks, with zero rows, a partial last block of 64 rows and repeated positions.
    #[test]
    fn word_grids_match_their_word_products() {
        let mut tx = BinTranscript::new(b"word-grid");
        let words: Vec<u64> = (0..1usize << 12).map(|i| match i % 7 {
            0 => 0,
            1 => u64::MAX,
            _ => (i as u64 + 3).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        }).collect();
        let bits: [BinExt; 64] = tx.challenge_exts(64).try_into().unwrap();
        for (base, stride, n_rows) in [(0usize, 8usize, 300usize), (40, 8, 64), (17, 3, 129), (0, 1, 4096)] {
            let mut rows = tx.challenge_exts(n_rows);
            for r in (0..n_rows).step_by(5) {
                rows[r] = BinExt::ZERO;
            }
            let grid: Vec<(usize, BinExt)> = (0..stride).filter(|q| q % 2 == 0 || stride < 3).map(|q| (q, tx.challenge_ext())).chain([(0, BinExt::ONE)]).collect();
            let emit = |add: &mut dyn FnMut(&[usize], BinExt)| {
                for (r, &w) in rows.iter().enumerate() {
                    if w != BinExt::ZERO {
                        for &(q, c) in &grid {
                            add(&[base + stride * r + q], w * c);
                        }
                    }
                }
            };
            let mut dense = vec![BinExt::ZERO; words.len() * 64];
            dense.add_word_product(&bits, emit);
            let mut dense_grid = vec![BinExt::ZERO; words.len() * 64];
            dense_grid.add_word_grid(&bits, base, stride, &rows, &grid);
            assert_eq!(dense, dense_grid);
            let mut cross = Cross::new(&words);
            cross.add_word_product(&bits, emit);
            let mut cross_grid = Cross::new(&words);
            cross_grid.add_word_grid(&bits, base, stride, &rows, &grid);
            assert_eq!(cross.entries, cross_grid.entries, "projected, base {base} stride {stride} rows {n_rows}");
            for point in [tx.challenge_exts(6), vec![BinExt::ZERO; 6], vec![BinExt::ONE; 6]] {
                let scale = tx.challenge_ext();
                let mut expected = vec![BinExt::ZERO; words.len()];
                let mut actual = expected.clone();
                Bound::scaled(&point, &mut expected, scale).add_word_product(&bits, emit);
                Bound::scaled(&point, &mut actual, scale).add_word_grid(&bits, base, stride, &rows, &grid);
                assert_eq!(actual, expected, "bound, base {base} stride {stride} rows {n_rows}");
            }
        }
    }

    #[test]
    fn projected_inner_matches_dense_messages_and_challenges() {
        for vars in [6, 7, 10, 14, 18] {
            let words: Vec<_> = (0..1usize << (vars - 6))
                .map(|i| (i as u64 + 7).wrapping_mul(0xa34d67ef98))
                .collect();
            let mut source = BinTranscript::new(b"weight-sink-source");
            let random = source.challenge_exts(20);
            let mut points = vec![source.challenge_exts(vars), source.challenge_exts(vars)];
            points[1][vars - 1] = BinExt::ONE;
            let mut dense = vec![BinExt::ZERO; 1 << vars];
            let mut cross = Cross::new(&words);
            for i in 0..dense.len() {
                let v = random[i % 20];
                if i % 3 == 0 {
                    dense.add(i, v);
                    cross.add(i, v);
                }
            }
            dense.expand::<64>(0, |dst| {
                crate::structured::expand_gf64_frob_weights(dst, 7, random[1])
            });
            cross.expand::<64>(0, |dst| {
                crate::structured::expand_gf64_frob_weights(dst, 7, random[1])
            });
            for z in &points {
                dense.add_eq(z, random[0]);
                cross.add_eq(z, random[0]);
            }
            let mut a = BinTranscript::new(b"sink-inner");
            let mut b = a.clone();
            let expected = crate::structured::prove_quad_bits(dense, &words, b"inner", &mut a);
            let (rounds, point) = cross.rounds(b"inner", &mut Tx::plain(&mut b));
            let mut weights = vec![BinExt::ZERO; words.len()];
            let mut bound = Bound::new(&point, &mut weights);
            for i in 0..1 << vars {
                if i % 3 == 0 {
                    bound.add(i, random[i % 20]);
                }
            }
            bound.expand::<64>(0, |dst| {
                crate::structured::expand_gf64_frob_weights(dst, 7, random[1])
            });
            for z in &points {
                bound.add_eq(z, random[0]);
            }
            let actual = finish(weights, &words, b"inner", &mut Tx::plain(&mut b), rounds, point);
            assert_eq!(actual, expected);
            assert_eq!(a.challenge_ext(), b.challenge_ext());
        }
    }
}
