//! Additive weight representations for the same inner polynomial.
//! Projection happens before field expansion; proof and verifier stay unchanged.
use dsig_binfield::{
    BinExt, BinTranscript,
    ext::pair_products_c02,
    poly::{WordBitMap, eq_eval, eq_table, fold},
};
use dsig_field::par;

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
    pub fn rounds(
        mut self,
        label: &[u8],
        t: &mut BinTranscript,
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
            t.absorb_ext(label, &c);
            let r = t.challenge_ext();
            rounds.push(c);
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
pub(crate) struct Bound {
    low: Vec<BinExt>,
    eq: Vec<BinExt>,
    pub weights: Vec<BinExt>,
}
impl Bound {
    pub fn new(low: &[BinExt], words: usize) -> Self {
        assert_eq!(low.len(), 6);
        Self {
            low: low.to_vec(),
            eq: eq_table(low),
            weights: vec![BinExt::ZERO; words],
        }
    }
}
impl WeightSink for Bound {
    fn len(&self) -> usize {
        self.weights.len() * 64
    }
    fn add(&mut self, i: usize, v: BinExt) {
        if v != BinExt::ZERO {
            self.weights[i / 64] ^= self.eq[i % 64] * v;
        }
    }
    fn add_eq(&mut self, z: &[BinExt], scale: BinExt) {
        assert_eq!(self.len(), 1 << z.len());
        crate::unified::add_prior_claim(
            &mut self.weights,
            &z[6..],
            scale * eq_eval(&self.low, &z[..6]),
        );
    }
}

pub(crate) fn finish(
    mut w: Vec<BinExt>,
    words: &[u64],
    label: &[u8],
    t: &mut BinTranscript,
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
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

#[cfg(test)]
mod tests {
    use super::*;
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
            let expected = crate::unified::prove_quad_bits_par(dense, &words, b"inner", &mut a);
            let (rounds, point) = cross.rounds(b"inner", &mut b);
            let mut bound = Bound::new(&point, words.len());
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
            let actual = finish(bound.weights, &words, b"inner", &mut b, rounds, point);
            assert_eq!(actual, expected);
            assert_eq!(a.challenge_ext(), b.challenge_ext());
        }
    }
}
