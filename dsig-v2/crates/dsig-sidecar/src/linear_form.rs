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

use dsig_field::par;

use crate::domain::eq_table;
use crate::field::Scalar;
use crate::slices;

/// Entries of a term below which [`LinearForm::materialize`] adds it on the calling thread.
const PAR_MIN_ENTRIES: usize = 1 << 14;

/// `sparse(j mod 2^low_bits) * Π_t high[t](bit low_bits + t of j)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term<S: Scalar> {
    pub low_bits: usize,
    /// `(x, c)` with `x < 2^low_bits`; repeated `x` add.
    pub sparse: Vec<(usize, S)>,
    /// `[value at bit 0, value at bit 1]` of each bit above `low_bits`, lowest first.
    pub high: Vec<[S; 2]>,
}

/// `Σ terms + Σ chains`, over `2^log_len` slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearForm<S: Scalar> {
    pub log_len: usize,
    pub terms: Vec<Term<S>>,
    pub chains: Vec<ChainTerm<S>>,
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

/// The entries `(base | bits, scale Π_t pairs[t](bit t))` over every setting of the bits `free`.
fn expand_support<S: Scalar>(pairs: &[[S; 2]], free: &[usize], base: usize, scale: S) -> (Vec<usize>, Vec<S>) {
    let mut idx = Vec::with_capacity(1usize << free.len());
    let mut val = Vec::with_capacity(1usize << free.len());
    idx.push(base);
    val.push(scale);
    for &t in free {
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

/// The nonzero entries `(index, value)` of a product table as the products of two halves: bits
/// whose pair has a zero side are fixed (their value folds into the scale, so a region's indicator
/// costs nothing), and the entries are `(lo_idx[a] | hi_idx[b], lo_val[a] hi_val[b])` over every
/// `a`, `b`, the free bits split in two. `None` when every entry is zero.
#[allow(clippy::type_complexity)]
fn product_support_halves<S: Scalar>(pairs: &[[S; 2]]) -> Option<((Vec<usize>, Vec<S>), (Vec<usize>, Vec<S>))> {
    let mut base = 0usize;
    let mut scale = S::ONE;
    let mut free = Vec::new();
    for (t, p) in pairs.iter().enumerate() {
        match (p[0].is_zero(), p[1].is_zero()) {
            (true, true) => return None,
            (false, true) => scale *= p[0],
            (true, false) => {
                scale *= p[1];
                base |= 1usize << t;
            }
            (false, false) => free.push(t),
        }
    }
    let (lo, hi) = free.split_at(free.len() / 2);
    Some((expand_support(pairs, lo, base, scale), expand_support(pairs, hi, 0, S::ONE)))
}

impl<S: Scalar> LinearForm<S> {
    pub fn new(log_len: usize) -> Self {
        Self { log_len, terms: Vec::new(), chains: Vec::new() }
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
        for mut chain in other.chains {
            for x in &mut chain.row {
                *x *= scale;
            }
            self.chains.push(chain);
        }
    }

    /// Add a chain term ([`ChainTerm`]).
    pub fn add_chain(&mut self, chain: ChainTerm<S>) {
        debug_assert!(chain.blocks.iter().all(|b| b.digits_ok(self.log_len)));
        self.chains.push(chain);
    }

    /// The weight vector, `2^log_len` entries (the prover's).
    ///
    /// The vector is first touched by the worker pool, and a term with product bits is added by
    /// it: entry `(x, i)` of the term lies in block `i` of `2^low_bits` slots, so the pool's
    /// chunks of whole blocks each add the term's entries of their own blocks, found by binary
    /// search in the two halves of the product's support ([`product_support_halves`]). Field
    /// arithmetic is exact, so the vector does not depend on the order of the additions or of a
    /// product's factors.
    pub fn materialize(&self) -> Vec<S> {
        let mut phase = crate::sidecar::Phases::new();
        let mut w = par::fill_vec(1usize << self.log_len, S::ZERO, 1 << 14, |_, _| {});
        phase.mark("fill");
        for term in &self.terms {
            if term.high.is_empty() {
                for &(x, c) in &term.sparse {
                    w[x] += c;
                }
                continue;
            }
            // The support as the products of two halves of its free bits: nothing of its size is
            // built on the calling thread.
            let Some(((lo_idx, lo_val), (hi_idx, hi_val))) = product_support_halves(&term.high) else { continue };
            let m = term.low_bits;
            let block = 1usize << m;
            let work = term.sparse.len() * lo_idx.len() * hi_idx.len();
            let (lo_min, lo_max) = (lo_idx[0], lo_idx[lo_idx.len() - 1]);
            // Entry `(a, b)` is at block `lo_idx[a] | hi_idx[b]`, ascending in `(b, a)`: the high
            // half's bits lie above the low half's free bits, and the fixed bits are in every index.
            let ascending = lo_idx.is_sorted() && hi_idx.is_sorted() && hi_idx.get(1).is_none_or(|&h| (lo_max ^ lo_min) < h);
            let blocks_ok = m < self.log_len && ascending && term.sparse.iter().all(|&(x, _)| x < block);
            if work < PAR_MIN_ENTRIES || !blocks_ok {
                for (&h, &hv) in hi_idx.iter().zip(&hi_val) {
                    for (&l, &lv) in lo_idx.iter().zip(&lo_val) {
                        let (i, v) = (l | h, lv * hv);
                        for &(x, c) in &term.sparse {
                            w[x + (i << m)] += c * v;
                        }
                    }
                }
                continue;
            }
            // A product term's low support is a run of slots: whole runs are added by the slice pass.
            let run = m == 0 && term.sparse.len() == 1 && lo_max - lo_min + 1 == lo_idx.len();
            par::for_each_aligned_chunk_mut(&mut w, block, 1, |off, part| {
                let (b0, b1) = (off >> m, (off + part.len()) >> m);
                let (h0, h1) = (hi_idx.partition_point(|&h| (h | lo_max) < b0), hi_idx.partition_point(|&h| (h | lo_min) < b1));
                for (&h, &hv) in hi_idx[h0..h1].iter().zip(&hi_val[h0..h1]) {
                    let (a0, a1) = (lo_idx.partition_point(|&l| (l | h) < b0), lo_idx.partition_point(|&l| (l | h) < b1));
                    if run && a0 < a1 {
                        let at = (lo_idx[a0] | h) - off;
                        slices::axpy(&lo_val[a0..a1], hv * term.sparse[0].1, &mut part[at..at + a1 - a0]);
                        continue;
                    }
                    for (&l, &lv) in lo_idx[a0..a1].iter().zip(&lo_val[a0..a1]) {
                        let (at, v) = (((l | h) << m) - off, lv * hv);
                        for &(x, c) in &term.sparse {
                            part[at + x] += c * v;
                        }
                    }
                }
            });
        }
        phase.mark("terms");
        let mut cache = LiftCache::default();
        for chain in &self.chains {
            chain.materialize_into(&mut w, &mut cache);
        }
        phase.mark("chains");
        phase.print_as(|| format!("linear form log_len={} terms={} chains={}", self.log_len, self.terms.len(), self.chains.len()));
        w
    }

    /// The terms as a device builds the weight vector ([`crate::accel::FormTerm`]), `None` for a
    /// form with chain terms or a scalar field of more than one slot or without device words.
    pub fn device_terms(&self) -> Option<Vec<crate::accel::FormTerm>> {
        if !self.chains.is_empty() || S::BASE_SLOTS != 1 {
            return None;
        }
        let words = |v: &[S]| -> Option<Vec<u64>> {
            let base: Vec<S::Base> = v.iter().map(|x| {
                let mut b = [<S::Base as crate::field::PrimeField>::ZERO];
                x.write_base_slots(&mut b);
                b[0]
            }).collect();
            Some(<S::Base as crate::field::PrimeField>::device_words(&base)?.to_vec())
        };
        let mut out = Vec::with_capacity(self.terms.len());
        for term in &self.terms {
            // Repeated sparse slots add.
            let mut sparse: Vec<(usize, S)> = term.sparse.clone();
            sparse.sort_unstable_by_key(|e| e.0);
            let mut merged: Vec<(usize, S)> = Vec::with_capacity(sparse.len());
            for (x, c) in sparse {
                match merged.last_mut() {
                    Some(last) if last.0 == x => last.1 += c,
                    _ => merged.push((x, c)),
                }
            }
            let Some(((lo_idx, lo_val), (hi_idx, hi_val))) = product_support_halves(&term.high) else { continue };
            if merged.is_empty() {
                continue;
            }
            let u32s = |v: &[usize]| v.iter().map(|&i| i as u32).collect();
            out.push(crate::accel::FormTerm {
                low_bits: term.low_bits,
                sparse_idx: merged.iter().map(|e| e.0 as u32).collect(),
                sparse_val: words(&merged.iter().map(|e| e.1).collect::<Vec<_>>())?,
                lo_idx: u32s(&lo_idx),
                lo_val: words(&lo_val)?,
                hi_idx: u32s(&hi_idx),
                hi_val: words(&hi_val)?,
            });
        }
        Some(out)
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
        let mut cache = LiftCache::default();
        for chain in &self.chains {
            chain.fold_into(challenges, self.log_len, &mut out, &mut cache);
        }
        out
    }
}

/// One factor of a chain digit: a map on 128-entry vectors that is the integer lift of a
/// `GF(2)`-linear map (`Dsig.Sidecar.ParityLink.liftVec`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LiftOp {
    /// `v'[a + 2^d] = v[a]`: multiplying by `z^(2^d)` on vectors supported below `2^d`, the only
    /// vectors it meets (the bit `ℓ` of a position is built from `e_0` by these).
    Shift(u32),
    /// The 0/1 matrix of multiplying by `g` in `GF(2^128)`: column `a` holds the bits of `g z^a`.
    Mul(u128),
}

/// One binary digit of a chain term's index.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Digit {
    /// Either bit, with the ops of bit 0 and of bit 1 (applied in order).
    Free(Vec<LiftOp>, Vec<LiftOp>),
    /// Only this bit, with its ops; indices with the other bit weigh 0.
    Fixed(bool, Vec<LiftOp>),
}

impl Digit {
    fn ops(&self, bit: bool) -> Option<&[LiftOp]> {
        match self {
            Digit::Free(z, o) => Some(if bit { o } else { z }),
            Digit::Fixed(b, ops) => (*b == bit).then_some(ops.as_slice()),
        }
    }

    fn shift_only(&self) -> bool {
        let only = |ops: &[LiftOp]| ops.iter().all(|o| matches!(o, LiftOp::Shift(_)));
        [false, true].into_iter().all(|b| self.ops(b).is_none_or(only))
    }
}

/// Indices `low | high << low_len` for every `low` digit list of `low` and every one of `high`
/// (each list a disjoint set of indices: a subcube with some digits fixed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainBlock {
    pub low: Vec<Vec<Digit>>,
    pub high: Vec<Vec<Digit>>,
}

impl ChainBlock {
    fn low_len(&self) -> usize {
        self.low.first().map_or(0, Vec::len)
    }

    fn digits_ok(&self, log_len: usize) -> bool {
        let e = self.low_len();
        self.low.iter().all(|l| l.len() == e) && self.high.iter().all(|h| h.len() + e == log_len)
    }
}

/// `w(i) = row · (ops of i's digits, lowest digit first) e_0` summed over the blocks' subcubes
/// holding `i`: the weights of the parity link ([`crate::parity_link`]), whose entries are a
/// product of `GF(2^128)` multiplication matrices taken as integer matrices. Folding by `M`
/// challenges applies each digit's ops weighted by `eq(r_t, bit)` to one vector, so the verifier
/// pays a 128-entry vector per digit and subcube, never a table of `2^log_len` entries
/// (`Dsig.Sidecar.SuccinctChain`: `foldAll_block_ge` and `foldAll_block_lt` are the two branches
/// of `fold_into`, over any commutative ring, using only that the ops are linear).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainTerm<S: Scalar> {
    /// 128 entries.
    pub row: Vec<S>,
    pub blocks: Vec<ChainBlock>,
}

type Lv<S> = Box<[S; 128]>;

/// The columns of multiplying by each `g` met.
#[derive(Default)]
struct LiftCache {
    cols: std::collections::HashMap<u128, Box<[u128; 128]>>,
}

/// `a · z` in `GF(2^128) = GF(2)[z] / (z^128 + z^7 + z^2 + z + 1)`.
#[inline]
pub fn gf128_mul_z(a: u128) -> u128 {
    (a << 1) ^ ((a >> 127) * 0x87)
}

impl LiftCache {
    fn cols(&mut self, g: u128) -> &[u128; 128] {
        self.cols.entry(g).or_insert_with(|| {
            let mut c = Box::new([0u128; 128]);
            let mut x = g;
            for col in c.iter_mut() {
                *col = x;
                x = gf128_mul_z(x);
            }
            c
        })
    }

    fn apply<S: Scalar>(&mut self, op: &LiftOp, v: &[S; 128]) -> Lv<S> {
        let mut out = Box::new([S::ZERO; 128]);
        match *op {
            LiftOp::Shift(d) => {
                let s = 1usize << d;
                out[s..].copy_from_slice(&v[..128 - s]);
            }
            LiftOp::Mul(g) => {
                let cols = self.cols(g);
                for (a, &va) in v.iter().enumerate() {
                    if va.is_zero() {
                        continue;
                    }
                    let mut m = cols[a];
                    while m != 0 {
                        out[m.trailing_zeros() as usize] += va;
                        m &= m - 1;
                    }
                }
            }
        }
        out
    }

    /// `row · op` (the row vector the op's transpose gives).
    fn apply_row<S: Scalar>(&mut self, op: &LiftOp, row: &[S; 128]) -> Lv<S> {
        let mut out = Box::new([S::ZERO; 128]);
        match *op {
            LiftOp::Shift(d) => {
                let s = 1usize << d;
                out[..128 - s].copy_from_slice(&row[s..]);
            }
            LiftOp::Mul(g) => {
                let cols = self.cols(g);
                for (a, o) in out.iter_mut().enumerate() {
                    let mut m = cols[a];
                    let mut acc = S::ZERO;
                    while m != 0 {
                        acc += row[m.trailing_zeros() as usize];
                        m &= m - 1;
                    }
                    *o = acc;
                }
            }
        }
        out
    }

    fn apply_seq<S: Scalar>(&mut self, ops: &[LiftOp], v: &[S; 128]) -> Lv<S> {
        let mut cur: Lv<S> = Box::new(*v);
        for op in ops {
            cur = self.apply(op, &cur);
        }
        cur
    }

    fn apply_row_seq<S: Scalar>(&mut self, ops: &[LiftOp], row: &[S; 128]) -> Lv<S> {
        let mut cur: Lv<S> = Box::new(*row);
        for op in ops.iter().rev() {
            cur = self.apply_row(op, &cur);
        }
        cur
    }

    /// `Σ_bit eq(r, bit) · ops(bit) v`.
    fn fold_digit<S: Scalar>(&mut self, d: &Digit, r: S, v: &[S; 128]) -> Lv<S> {
        let mut out = Box::new([S::ZERO; 128]);
        for (bit, e) in [(false, S::ONE - r), (true, r)] {
            if let Some(ops) = d.ops(bit) {
                let x = self.apply_seq(ops, v);
                for (o, &xi) in out.iter_mut().zip(x.iter()) {
                    *o += e * xi;
                }
            }
        }
        out
    }

    fn fold_all<S: Scalar>(&mut self, digits: &[Digit], rs: &[S], v: Lv<S>) -> Lv<S> {
        digits.iter().zip(rs).fold(v, |v, (d, &r)| self.fold_digit(d, r, &v))
    }

    /// The vectors at every assignment of `digits` (bit `t` of the index for `digits[t]`).
    fn expand<S: Scalar>(&mut self, v: Lv<S>, digits: &[Digit]) -> Vec<Option<Lv<S>>> {
        let mut tab = vec![Some(v)];
        for (t, d) in digits.iter().enumerate() {
            let mut next: Vec<Option<Lv<S>>> = (0..tab.len() << 1).map(|_| None).collect();
            for (idx, x) in tab.into_iter().enumerate() {
                let Some(x) = x else { continue };
                for bit in [false, true] {
                    if let Some(ops) = d.ops(bit) {
                        next[idx | ((bit as usize) << t)] = Some(self.apply_seq(ops, &x));
                    }
                }
            }
            tab = next;
        }
        tab
    }
}

fn unit0<S: Scalar>() -> Lv<S> {
    let mut v = Box::new([S::ZERO; 128]);
    v[0] = S::ONE;
    v
}

fn add_into<S: Scalar>(acc: &mut Option<Lv<S>>, x: &[S; 128]) {
    match acc {
        Some(a) => a.iter_mut().zip(x.iter()).for_each(|(a, &b)| *a += b),
        None => *acc = Some(Box::new(*x)),
    }
}

fn dot128<S: Scalar>(row: &[S], x: &[S; 128]) -> S {
    let mut acc = S::wide_zero();
    for (&a, &b) in row.iter().zip(x.iter()) {
        if !b.is_zero() {
            S::wide_add_prod(&mut acc, a, b);
        }
    }
    S::wide_reduce(acc)
}

impl<S: Scalar> ChainTerm<S> {
    /// `out[i] += Σ_{x < 2^M} eq(rs, x) w(x + 2^M i)`: [`LinearForm::fold_eval`]'s share.
    fn fold_into(&self, rs: &[S], log_len: usize, out: &mut [S], cache: &mut LiftCache) {
        let big_m = rs.len();
        for b in &self.blocks {
            debug_assert!(b.digits_ok(log_len));
            let e = b.low_len();
            if big_m >= e {
                let mut v: Option<Lv<S>> = None;
                for lo in &b.low {
                    add_into(&mut v, &cache.fold_all(lo, &rs[..e], unit0()));
                }
                let Some(v) = v else { continue };
                let mut groups: Vec<(&[Digit], Option<Lv<S>>)> = Vec::new();
                for hi in &b.high {
                    let w = cache.fold_all(&hi[..big_m - e], &rs[e..], v.clone());
                    let rest = &hi[big_m - e..];
                    match groups.iter_mut().find(|(r, _)| *r == rest) {
                        Some((_, acc)) => add_into(acc, &w),
                        None => groups.push((rest, Some(w))),
                    }
                }
                for (rest, w) in groups {
                    for (idx, x) in cache.expand(w.expect("summed"), rest).into_iter().enumerate() {
                        if let Some(x) = x {
                            out[idx] += dot128(&self.row, &x);
                        }
                    }
                }
            } else {
                let mut low: Vec<Option<Lv<S>>> = (0..1usize << (e - big_m)).map(|_| None).collect();
                for lo in &b.low {
                    let v = cache.fold_all(&lo[..big_m], rs, unit0());
                    for (idx, x) in cache.expand(v, &lo[big_m..]).into_iter().enumerate() {
                        if let Some(x) = x {
                            add_into(&mut low[idx], &x);
                        }
                    }
                }
                for hi in &b.high {
                    for (idx, x) in low.iter().enumerate() {
                        let Some(x) = x else { continue };
                        for (j, y) in cache.expand(x.clone(), hi).into_iter().enumerate() {
                            if let Some(y) = y {
                                out[idx + (j << (e - big_m))] += dot128(&self.row, &y);
                            }
                        }
                    }
                }
            }
        }
    }

    /// `w[i] += ` this term's weight, for every `i` (the prover's).
    fn materialize_into(&self, w: &mut [S], cache: &mut LiftCache) {
        let row0: Lv<S> = Box::new(core::array::from_fn(|a| self.row[a]));
        for b in &self.blocks {
            let e = b.low_len();
            // Rows `row · ops(high digits)`, top digit first.
            let mut highs: Vec<(usize, Lv<S>)> = Vec::new();
            for hi in &b.high {
                let mut front = vec![(0usize, row0.clone())];
                for t in (0..hi.len()).rev() {
                    let mut next = Vec::with_capacity(front.len() * 2);
                    for (idx, rho) in &front {
                        for bit in [false, true] {
                            if let Some(ops) = hi[t].ops(bit) {
                                next.push((idx | ((bit as usize) << t), cache.apply_row_seq(ops, rho)));
                            }
                        }
                    }
                    front = next;
                }
                highs.extend(front);
            }
            for lo in &b.low {
                // Digits below `s` move only `e_0`'s one entry: their weight is a row entry.
                let s = lo.iter().take_while(|d| d.shift_only()).count();
                for (hidx, rho) in &highs {
                    let mut front = vec![(0usize, rho.clone())];
                    for t in (s..e).rev() {
                        let mut next = Vec::with_capacity(front.len() * 2);
                        for (idx, r) in &front {
                            for bit in [false, true] {
                                if let Some(ops) = lo[t].ops(bit) {
                                    next.push((idx | ((bit as usize) << t), cache.apply_row_seq(ops, r)));
                                }
                            }
                        }
                        front = next;
                    }
                    for (idx, r) in &front {
                        for x in 0..1usize << s {
                            let mut ell = 0usize;
                            let mut ok = true;
                            for (t, d) in lo[..s].iter().enumerate() {
                                match d.ops((x >> t) & 1 == 1) {
                                    Some(ops) => {
                                        for op in ops {
                                            if let LiftOp::Shift(sh) = op {
                                                ell += 1usize << sh;
                                            }
                                        }
                                    }
                                    None => ok = false,
                                }
                            }
                            if ok && ell < 128 {
                                w[(hidx << e) | idx | x] += r[ell];
                            }
                        }
                    }
                }
            }
        }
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
