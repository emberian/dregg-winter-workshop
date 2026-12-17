//! Linear claims `<V, w> = claim` on a committed vector of `2^log_len` base-field slots, with the
//! weight vector `w` kept as a sum of structured [`Term`]s so a verifier never builds it.
//!
//! A term is a sparse table on the low `low_bits` bits times a product table of per-bit pairs on
//! the bits above (Lean `Dsig.Sidecar.Succinct.termVal`): an `eq(point, ·)` table is a term with no
//! sparse bits, a list of slots is a term with no product bits, and a pin of one slot in every
//! copy's block is a one-entry sparse table under an `eq` over the copy bits.
//!
//! The prover materializes the vector ([`LinearForm::materialize`]); the BaseFold verifier needs
//! only `w` folded by every sum-check challenge, which [`LinearForm::fold_eval`] computes per term
//! in closed form (`foldAll_term_le`, `foldAll_term_gt`): `O(sparse entries + 2^(log_len - M))`
//! per term for `M` challenges, never `O(2^log_len)`.

use crate::domain::eq_table;
use crate::field::Scalar;

/// `sparse(j mod 2^low_bits) * Π_t high[t](bit low_bits + t of j)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term<S: Scalar> {
    pub low_bits: usize,
    /// `(x, c)` with `x < 2^low_bits`; repeated `x` add.
    pub sparse: Vec<(usize, S)>,
    /// `[value at bit 0, value at bit 1]` of each bit above `low_bits`, lowest first.
    pub high: Vec<[S; 2]>,
}

/// `Σ terms`, over `2^log_len` slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearForm<S: Scalar> {
    pub log_len: usize,
    pub terms: Vec<Term<S>>,
}

/// The pairs of `eq(point, ·)`.
pub fn eq_pairs<S: Scalar>(point: &[S]) -> impl Iterator<Item = [S; 2]> + '_ {
    point.iter().map(|&p| [S::ONE - p, p])
}

/// The pairs of the indicator of `value` on `bits` bits.
pub fn index_pairs<S: Scalar>(value: usize, bits: usize) -> impl Iterator<Item = [S; 2]> {
    (0..bits).map(move |t| if (value >> t) & 1 == 1 { [S::ZERO, S::ONE] } else { [S::ONE, S::ZERO] })
}

/// `eq(point, idx)`: `Π_t (bit t of idx ? point_t : 1 - point_t)` (Lean `eqIdx`).
pub fn eq_at<S: Scalar>(point: &[S], idx: usize) -> S {
    let mut acc = S::ONE;
    for (t, &p) in point.iter().enumerate() {
        acc *= if (idx >> t) & 1 == 1 { p } else { S::ONE - p };
    }
    acc
}

/// `eq(point, ·)` at many indices below `2^point.len()`: two half tables, one product each.
struct EqLookup<S: Scalar> {
    split: usize,
    lo: Vec<S>,
    hi: Vec<S>,
}

impl<S: Scalar> EqLookup<S> {
    fn new(point: &[S]) -> Self {
        let split = point.len() / 2;
        Self { split, lo: eq_table(&point[..split]), hi: eq_table(&point[split..]) }
    }
    #[inline]
    fn at(&self, idx: usize) -> S {
        self.lo[idx & ((1usize << self.split) - 1)] * self.hi[idx >> self.split]
    }
}

/// `Π_t pairs[t](bit t of i)` for every `i < 2^pairs.len()`.
fn product_table<S: Scalar>(pairs: &[[S; 2]]) -> Vec<S> {
    let mut tab = Vec::with_capacity(1usize << pairs.len());
    tab.push(S::ONE);
    for p in pairs {
        let n = tab.len();
        for j in 0..n {
            let v = tab[j];
            tab.push(v * p[1]);
            tab[j] = v * p[0];
        }
    }
    tab
}

/// The nonzero entries `(index, value)` of a product table: bits whose pair has a zero side are
/// fixed (their value folds into the scale), so a region's indicator costs nothing.
fn product_support<S: Scalar>(pairs: &[[S; 2]]) -> (Vec<usize>, Vec<S>) {
    let mut base = 0usize;
    let mut scale = S::ONE;
    let mut free = Vec::new();
    for (t, p) in pairs.iter().enumerate() {
        match (p[0].is_zero(), p[1].is_zero()) {
            (true, true) => return (Vec::new(), Vec::new()),
            (false, true) => scale *= p[0],
            (true, false) => {
                scale *= p[1];
                base |= 1usize << t;
            }
            (false, false) => free.push(t),
        }
    }
    let mut idx = Vec::with_capacity(1usize << free.len());
    let mut val = Vec::with_capacity(1usize << free.len());
    idx.push(base);
    val.push(scale);
    for &t in &free {
        let n = idx.len();
        for j in 0..n {
            let (i, v) = (idx[j], val[j]);
            idx.push(i | (1usize << t));
            val.push(v * pairs[t][1]);
            val[j] = v * pairs[t][0];
        }
    }
    (idx, val)
}

impl<S: Scalar> LinearForm<S> {
    pub fn new(log_len: usize) -> Self {
        Self { log_len, terms: Vec::new() }
    }

    /// `scale * Π_t pairs[t](bit t)` over all `log_len` bits.
    pub fn add_product(&mut self, scale: S, pairs: Vec<[S; 2]>) {
        debug_assert_eq!(pairs.len(), self.log_len);
        if !scale.is_zero() {
            self.terms.push(Term { low_bits: 0, sparse: vec![(0, scale)], high: pairs });
        }
    }

    /// `scale * eq(point, ·)`.
    pub fn add_eq(&mut self, scale: S, point: &[S]) {
        self.add_product(scale, eq_pairs(point).collect());
    }

    /// Weights on single slots.
    pub fn add_points(&mut self, points: Vec<(usize, S)>) {
        if !points.is_empty() {
            self.terms.push(Term { low_bits: self.log_len, sparse: points, high: Vec::new() });
        }
    }

    pub fn add_term(&mut self, term: Term<S>) {
        debug_assert_eq!(term.low_bits + term.high.len(), self.log_len);
        debug_assert!(term.sparse.iter().all(|&(x, _)| x < 1usize << term.low_bits));
        self.terms.push(term);
    }

    /// Append `scale * other`.
    pub fn add_scaled(&mut self, scale: S, other: LinearForm<S>) {
        debug_assert_eq!(other.log_len, self.log_len);
        for mut term in other.terms {
            for s in &mut term.sparse {
                s.1 *= scale;
            }
            self.terms.push(term);
        }
    }

    /// The weight vector, `2^log_len` entries (the prover's).
    pub fn materialize(&self) -> Vec<S> {
        let mut w = vec![S::ZERO; 1usize << self.log_len];
        for term in &self.terms {
            if term.high.is_empty() {
                for &(x, c) in &term.sparse {
                    w[x] += c;
                }
                continue;
            }
            let (idx, val) = product_support(&term.high);
            let m = term.low_bits;
            for &(x, c) in &term.sparse {
                for (&i, &v) in idx.iter().zip(&val) {
                    w[x + (i << m)] += c * v;
                }
            }
        }
        w
    }

    /// `<w, v>` on a base-field vector (tests and the prover's self-check).
    pub fn eval_dense(&self, v: &[S::Base]) -> S {
        let w = self.materialize();
        let mut acc = S::wide_zero();
        for (&wi, &vi) in w.iter().zip(v) {
            S::wide_add_prod_base(&mut acc, wi, vi);
        }
        S::wide_reduce(acc)
    }

    /// `w` folded pairwise by `challenges` in order (`w'(i) = w(2i) + r (w(2i+1) - w(2i))`), the
    /// `2^(log_len - challenges.len())` values BaseFold's last check pairs with the clear
    /// coefficients. Lean `foldAll` of `termVal`, by `foldAll_term_le` / `foldAll_term_gt`.
    pub fn fold_eval(&self, challenges: &[S]) -> Vec<S> {
        let big_m = challenges.len();
        assert!(big_m <= self.log_len);
        let rest = self.log_len - big_m;
        let mut out = vec![S::ZERO; 1usize << rest];
        let mut lookup: Option<EqLookup<S>> = None;
        for term in &self.terms {
            let m = term.low_bits;
            if m <= big_m {
                // Σ c eq(r[..m], x) · Π_{t=m}^{M-1} (h0 (1 - r_t) + h1 r_t) · prodAt(high[M-m..], i).
                let r_lo = &challenges[..m];
                let mut s = S::ZERO;
                if term.sparse.len() * m > (1usize << m) {
                    let tab = eq_table(r_lo);
                    for &(x, c) in &term.sparse {
                        s += c * tab[x];
                    }
                } else {
                    for &(x, c) in &term.sparse {
                        s += c * eq_at(r_lo, x);
                    }
                }
                for (h, &r) in term.high[..big_m - m].iter().zip(&challenges[m..]) {
                    s *= h[0] + r * (h[1] - h[0]);
                }
                if s.is_zero() {
                    continue;
                }
                let tab = product_table(&term.high[big_m - m..]);
                for (o, &v) in out.iter_mut().zip(&tab) {
                    *o += s * v;
                }
            } else {
                // Each sparse entry lands at output `x >> M` (plus the high bits' table above
                // `m - M`), weighted by `eq(r, x mod 2^M)`.
                let d = m - big_m;
                let high = product_table(&term.high);
                let mask = (1usize << big_m) - 1;
                let direct = term.sparse.len() < 64;
                if !direct && lookup.is_none() {
                    lookup = Some(EqLookup::new(challenges));
                }
                for &(x, c) in &term.sparse {
                    let e = if direct { eq_at(challenges, x & mask) } else { lookup.as_ref().unwrap().at(x & mask) };
                    let val = c * e;
                    let lo = x >> big_m;
                    for (ih, &hv) in high.iter().enumerate() {
                        out[lo + (ih << d)] += val * hv;
                    }
                }
            }
        }
        out
    }
}

/// Push the weight of a scalar stored as `S::BASE_SLOTS` base slots from `slot` (the sparse form
/// of [`Scalar::add_slot_weight`]).
pub fn push_slot_weight<S: Scalar>(points: &mut Vec<(usize, S)>, weight: S, slot: usize) {
    if weight.is_zero() {
        return;
    }
    if S::BASE_SLOTS == 1 {
        points.push((slot, weight));
    } else {
        let mut pair = [S::ZERO; 2];
        S::add_slot_weight(weight, 0, &mut pair);
        points.push((slot, pair[0]));
        points.push((slot + 1, pair[1]));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::fold_scalar_in_place;
    use crate::field::PrimeField;
    use crate::fields::{Fp25519, Fp25519Ext2};
    use dsig_field::rng::XofRng;

    fn fold_dense<S: Scalar>(w: &[S], rs: &[S]) -> Vec<S> {
        let mut w = w.to_vec();
        for &r in rs {
            fold_scalar_in_place(&mut w, r);
        }
        w
    }

    fn check<S: Scalar<Base = Fp25519>>() {
        let mut rng = XofRng::from_seed([0x1f; 32]);
        let l = 10;
        let mut form = LinearForm::<S>::new(l);
        let point: Vec<S> = (0..l).map(|_| S::sample_rng(&mut rng)).collect();
        form.add_eq(S::sample_rng(&mut rng), &point);
        // A region indicator above an eq on the low bits.
        let mut pairs: Vec<[S; 2]> = eq_pairs(&point[..4]).collect();
        pairs.extend(index_pairs::<S>(5, 6));
        form.add_product(S::from_base(Fp25519::from_u64(3)), pairs);
        // A pinned slot in every block of 2^3 over 2^4 blocks, under an eq over the block bits.
        let mut high: Vec<[S; 2]> = eq_pairs(&point[3..7]).collect();
        high.extend(index_pairs::<S>(1, 3));
        form.add_term(Term { low_bits: 3, sparse: vec![(0, S::from_base(Fp25519::from_u64(7))), (5, S::ONE)], high });
        form.add_points((0..40).map(|i| ((i * 37) % (1 << l), S::sample_rng(&mut rng))).collect());
        form.add_points(vec![(3, S::from_base(Fp25519::from_u64(2))), (1000, S::from_base(Fp25519::from_u64(5))), (3, S::ONE)]);
        let dense = form.materialize();
        for big_m in 0..=l {
            let rs: Vec<S> = (0..big_m).map(|_| S::sample_rng(&mut rng)).collect();
            assert_eq!(form.fold_eval(&rs), fold_dense(&dense, &rs), "M = {big_m}");
        }
        let v: Vec<Fp25519> = (0..1 << l).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
        let mut acc = S::ZERO;
        for (&wi, &vi) in dense.iter().zip(&v) {
            acc += wi.mul_base(vi);
        }
        assert_eq!(form.eval_dense(&v), acc);
    }

    #[test]
    fn linear_form_fold_eval_matches_folding_the_materialized_weights() {
        check::<Fp25519>();
        check::<Fp25519Ext2>();
    }
}
