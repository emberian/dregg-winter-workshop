//! Security with abort against one actively deviating custodian, for the replicated evaluation.
//!
//! [`Checked`] runs the semi-honest engine underneath and records every word `AND` and every
//! `Fp` product `(x, y, z)`. Before any value is opened, and whenever [`CHUNK`] products of one
//! kind are pending, it verifies them (postponed verification with sacrificed triples, as in
//! Furukawa, Lindell, Nof and Weinstein, Eurocrypt 2017, and Araki et al., S&P 2017):
//!
//! 1. **Triples.** `m B` random triples `(a, b, c = a b)` are produced by the same semi-honest
//!    multiplication, so a deviating custodian can only add a fixed error `e` to `c`.
//! 2. **Cut and choose, then buckets.** Coins opened after the triples are fixed give a uniform
//!    permutation. The first `B` triples are opened and must satisfy `c = a b`; the rest fall
//!    into `M = max(m, MIN_BUCKETS)` buckets of `B`. In each bucket the first triple is checked
//!    against every other: with `ρ = a_0 - a_j`, `σ = b_0 - b_j` opened,
//!    `c_0 - c_j - σ a_j - ρ b_j - ρ σ = e_0 - e_j` must open to zero. Without the opened triples
//!    a custodian that adds one error to every triple and every product passes every check.
//! 3. **Gates.** The `q`-th pending product is checked with the first triple of bucket `q`: with
//!    `ρ = x - a_0`, `σ = y - b_0` opened, `z - c_0 - σ a_0 - ρ b_0 - ρ σ = e_z - e_0` must open to
//!    zero.
//!
//! Every opening fills in the missing component from one holder and hashes it against the other
//! holder's chain ([`Physical::compare_views`]); the views are compared after the `ρ, σ` openings
//! and before the checks that depend on them are opened, since a forwarded `ρ + δ` would open
//! `δ b_0` and with it the masked input.
//!
//! **Soundness.** A product with an error passes only if it is checked with a triple carrying
//! the same error, a bucket passes only if all its triples carry the same error, and an opened
//! triple passes only without one. So a deviation goes unnoticed only if the set of erroneous
//! triples misses the opened ones and is a union of whole buckets. For `k B` such triples among
//! `n = M B + B` that happens with probability `C(M, k) / C(n, k B)` under the uniform
//! permutation; [`bucket_size`] picks the least `B` for which the maximum over `1 <= k <= M` is
//! at most `2^-(STAT + 32)`, computed exactly in logarithms. Errors are fixed when the messages are
//! sent, before the permutation coins are opened, and the coins' third tape is held only by the
//! two other custodians.
//!
//! **Who learns what.** Each opened `ρ, σ` is a product input or a sacrificed triple value
//! masked by a uniform triple value used once; the opened checks are zero unless a custodian
//! deviated, and then they are that custodian's own error.
use crate::Error;
use crate::circuit::{Circuit, Shares};
use crate::committee::Physical;
use dsig_field::{Fp, keccak::hash_leaf, rng::XofRng};

/// Pending products of one kind verified together.
pub(crate) const CHUNK: usize = 1 << 16;
/// Across both product types a session verifies at most 2^32 chunks.
pub(crate) const STAT: f64 = 128.0;
const CHUNK_BUDGET_BITS: u32 = 32;
const PER_CHUNK_BITS: f64 = STAT + CHUNK_BUDGET_BITS as f64;
/// Fewest buckets per verification, so that a handful of pending products does not need a
/// large bucket (the outputs of the buckets beyond the pending products are discarded).
pub(crate) const MIN_BUCKETS: usize = 4096;

/// The arithmetic of one kind of product: `GF(2)^64` words (`AND`) or `Fp`.
pub(crate) trait Lane: Copy + PartialEq + core::fmt::Debug {
    const ZERO: Self;
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    fn mul(self, o: Self) -> Self;
    fn word(self) -> u64;
    fn from_word(w: u64) -> Option<Self>;
    fn random<C: Physical>(c: &mut C) -> Shares<Self>;
    fn products<C: Physical>(c: &mut C, a: &[Shares<Self>], b: &[Shares<Self>]) -> Vec<Shares<Self>>;
}
impl Lane for u64 {
    const ZERO: Self = 0;
    fn add(self, o: Self) -> Self {
        self ^ o
    }
    fn sub(self, o: Self) -> Self {
        self ^ o
    }
    fn mul(self, o: Self) -> Self {
        self & o
    }
    fn word(self) -> u64 {
        self
    }
    fn from_word(w: u64) -> Option<Self> {
        Some(w)
    }
    fn random<C: Physical>(c: &mut C) -> Shares<Self> {
        c.coin_word()
    }
    fn products<C: Physical>(c: &mut C, a: &[Shares<Self>], b: &[Shares<Self>]) -> Vec<Shares<Self>> {
        c.and_vec(a, b)
    }
}
impl Lane for Fp {
    const ZERO: Self = Fp::ZERO;
    fn add(self, o: Self) -> Self {
        self + o
    }
    fn sub(self, o: Self) -> Self {
        self - o
    }
    fn mul(self, o: Self) -> Self {
        self * o
    }
    fn word(self) -> u64 {
        self.value()
    }
    fn from_word(w: u64) -> Option<Self> {
        Fp::from_canonical(w)
    }
    fn random<C: Physical>(c: &mut C) -> Shares<Self> {
        c.coin_fp()
    }
    fn products<C: Physical>(c: &mut C, a: &[Shares<Self>], b: &[Shares<Self>]) -> Vec<Shares<Self>> {
        c.mul_fp_vec(a, b)
    }
}

fn sub<L: Lane>(a: Shares<L>, b: Shares<L>) -> Shares<L> {
    Shares(core::array::from_fn(|i| a.0[i].sub(b.0[i])))
}
fn scale<L: Lane>(a: Shares<L>, k: L) -> Shares<L> {
    Shares(a.0.map(|v| v.mul(k)))
}
/// Subtract a public value (carried by component 0, as `Shares::public` does).
fn sub_public<L: Lane>(mut a: Shares<L>, k: L) -> Shares<L> {
    a.0[0] = a.0[0].sub(k);
    a
}

/// Open shared values: complete the missing component, validate canonical encoding, then add the three.
pub(crate) fn open<L: Lane, C: Physical>(c: &mut C, xs: &[Shares<L>]) -> Result<Vec<L>, Error> {
    let words: Vec<Shares<u64>> = xs.iter().map(|x| Shares(x.0.map(L::word))).collect();
    c.complete(&words)
        .into_iter()
        .map(|w| {
            let v0 = L::from_word(w.0[0]).ok_or(Error::Deviation)?;
            let v1 = L::from_word(w.0[1]).ok_or(Error::Deviation)?;
            let v2 = L::from_word(w.0[2]).ok_or(Error::Deviation)?;
            Ok(v0.add(v1).add(v2))
        })
        .collect()
}

/// `ln C(n, k)`.
fn ln_choose(n: u64, k: u64) -> f64 {
    (0..k).map(|i| ((n - i) as f64 / (i + 1) as f64).ln()).sum()
}

/// `log2 max_{1 <= k <= m} C(m, k) / C(n, k b)` with `n = m b + opened`, by the ratio of
/// consecutive terms `T(k+1) / T(k) = ((m - k) / (k + 1)) / Π_{i<b} (n - k b - i) / (k b + i + 1)`.
pub(crate) fn escape_log2(m: u64, b: u64, opened: u64) -> f64 {
    let n = m * b + opened;
    let mut ln_t = (m as f64).ln() - ln_choose(n, b);
    let mut best = ln_t;
    for k in 1..m {
        let up = ((m - k) as f64 / (k + 1) as f64).ln();
        let down: f64 = (0..b).map(|i| ((n - k * b - i) as f64 / (k * b + i + 1) as f64).ln()).sum();
        ln_t += up - down;
        best = best.max(ln_t);
    }
    best / core::f64::consts::LN_2
}

/// The least bucket size `B >= 2` with [`escape_log2`]`(M, B, B) <= -PER_CHUNK_BITS` for the
/// `M = max(m, MIN_BUCKETS)` buckets that verify `m` products.
pub(crate) fn bucket_size(m: usize) -> usize {
    let buckets = m.max(MIN_BUCKETS) as u64;
    (2..64)
        .find(|&b| escape_log2(buckets, b, b) <= -PER_CHUNK_BITS)
        .expect("a bucket of 64 is far below the bound at MIN_BUCKETS") as usize
}

/// [`bucket_size`]`(CHUNK)`, computed once: full chunks are the common case.
fn chunk_bucket_size() -> usize {
    static B: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *B.get_or_init(|| bucket_size(CHUNK))
}

/// A uniform permutation of `0..n` from coins opened after the triples are fixed.
fn permutation<C: Physical>(c: &mut C, n: usize) -> Result<Vec<usize>, Error> {
    let coins: Vec<Shares<Fp>> = (0..4).map(|_| c.coin_fp()).collect();
    let opened = open(c, &coins);
    c.compare_views()?;
    let opened = opened?;
    let mut data = b"dark-coord/buckets/v1".to_vec();
    for v in opened {
        data.extend(v.to_bytes());
    }
    data.extend((n as u64).to_le_bytes());
    let mut seed = [0; 32];
    seed.copy_from_slice(&hash_leaf(&data)[..32]);
    let mut rng = XofRng::from_seed(seed);
    let mut perm: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        // Rejection sampling: uniform in `0..=i`.
        let bound = i as u64 + 1;
        let zone = u64::MAX - u64::MAX % bound;
        let j = loop {
            let r = rng.next_u64();
            if r < zone {
                break (r % bound) as usize;
            }
        };
        perm.swap(i, j);
    }
    Ok(perm)
}

/// Pending products `z = x y` of one lane.
struct Pending<L> {
    x: Vec<Shares<L>>,
    y: Vec<Shares<L>>,
    z: Vec<Shares<L>>,
}
impl<L> Pending<L> {
    fn new() -> Self {
        Self { x: Vec::new(), y: Vec::new(), z: Vec::new() }
    }
}

/// Verify the pending products of one lane in chunks of at most [`CHUNK`].
fn verify<L: Lane, C: Physical>(c: &mut C, p: &mut Pending<L>, skip: Skip, remaining: &mut u64) -> Result<(), Error> {
    let (x, y, z) = (std::mem::take(&mut p.x), std::mem::take(&mut p.y), std::mem::take(&mut p.z));
    for start in (0..z.len()).step_by(CHUNK) {
        let end = (start + CHUNK).min(z.len());
        *remaining = remaining.checked_sub(1).ok_or(Error::Shape)?;
        verify_chunk(c, &x[start..end], &y[start..end], &z[start..end], skip)?;
    }
    Ok(())
}

/// Verify `z_q = x_q y_q` for one chunk (module docs, steps 1 to 3).
fn verify_chunk<L: Lane, C: Physical>(
    c: &mut C,
    x: &[Shares<L>],
    y: &[Shares<L>],
    z: &[Shares<L>],
    skip: Skip,
) -> Result<(), Error> {
    let m = z.len();
    let b = if m == CHUNK { chunk_bucket_size() } else { bucket_size(m) };
    let buckets = m.max(MIN_BUCKETS);
    let n = buckets * b + b;
    let ta: Vec<Shares<L>> = (0..n).map(|_| L::random(c)).collect();
    let tb: Vec<Shares<L>> = (0..n).map(|_| L::random(c)).collect();
    let tc = L::products(c, &ta, &tb);
    c.status()?;
    let perm = permutation(c, n)?;
    let (cut, rest) = perm.split_at(b);
    // Opened triples: `a, b, c` of each, checked in the clear.
    let mut masked = Vec::with_capacity(2 * n + b);
    for &t in cut {
        masked.extend([ta[t], tb[t], tc[t]]);
    }
    for q in 0..buckets {
        let t0 = rest[q * b];
        for &tj in &rest[q * b + 1..(q + 1) * b] {
            masked.push(sub(ta[t0], ta[tj]));
            masked.push(sub(tb[t0], tb[tj]));
        }
        if q < m {
            masked.push(sub(x[q], ta[t0]));
            masked.push(sub(y[q], tb[t0]));
        }
    }
    let opened = open(c, &masked);
    // A forwarded `ρ + δ` would make the check below open `δ b_0`: compare first.
    if !skip.drops(Skip::MidViews) {
        c.compare_views()?;
    }
    let opened = opened?;
    let (clear, opened) = opened.split_at(3 * b);
    let cut_ok = skip.drops(Skip::Cut) || clear.chunks_exact(3).all(|t| t[0].mul(t[1]) == t[2]);
    let mut checks = Vec::with_capacity(n);
    let mut pairs = opened.chunks_exact(2);
    for q in 0..buckets {
        let t0 = rest[q * b];
        let mut check = |prod: Shares<L>, a: Shares<L>, bb: Shares<L>, c0: Shares<L>, keep: bool| {
            let rs = pairs.next().expect("two openings per check");
            let (rho, sigma) = (rs[0], rs[1]);
            let v = sub(sub(sub(prod, c0), scale(a, sigma)), scale(bb, rho));
            if keep {
                checks.push(sub_public(v, rho.mul(sigma)));
            }
        };
        for &tj in &rest[q * b + 1..(q + 1) * b] {
            check(tc[t0], ta[tj], tb[tj], tc[tj], !skip.drops(Skip::Buckets));
        }
        if q < m {
            check(z[q], ta[t0], tb[t0], tc[t0], true);
        }
    }
    let zeros = open(c, &checks);
    c.compare_views()?;
    let zeros = zeros?;
    if cut_ok && zeros.iter().all(|v| *v == L::ZERO) {
        Ok(())
    } else {
        Err(Error::Deviation)
    }
}

/// Which verification step is dropped. Outside the tests the only constructor is
/// [`Checked::new`], with [`Skip::None`]; the other modes exist so the falsifiers can show what each
/// dropped step lets through.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) enum Skip {
    None,
    /// No product is verified.
    Products,
    /// The views are not compared after an application opening.
    Views,
    /// The views are not compared between the `ρ, σ` openings and the checks.
    MidViews,
    /// The opened triples are not checked.
    Cut,
    /// The bucket members are not checked against the head.
    Buckets,
}
impl Skip {
    fn drops(self, step: Skip) -> bool {
        self == step
    }
}

/// The semi-honest engine `C` with every product verified before any opening.
pub(crate) struct Checked<'a, C: Physical> {
    inner: &'a mut C,
    words: Pending<u64>,
    fps: Pending<Fp>,
    remaining_chunks: u64,
    failed: Option<Error>,
    skip: Skip,
    /// Circuit multiplications so far (word `AND`s and `Fp` products, not verification ones),
    /// in the order the semi-honest engine counts them.
    #[cfg(test)]
    circuit_products: u64,
    /// Test-only: custodian `party` XORs (`Fp`: adds) `delta` into its message of circuit
    /// multiplication `index`, so a deviation found on the semi-honest run lands on the same
    /// circuit gate here.
    #[cfg(test)]
    pub gate_deviation: Option<(u64, usize, u64)>,
}
impl<'a, C: Physical> Checked<'a, C> {
    pub fn new(inner: &'a mut C) -> Self {
        Self::build(inner, Skip::None)
    }
    #[cfg(test)]
    pub fn with_skip(inner: &'a mut C, skip: Skip) -> Self {
        Self::build(inner, skip)
    }
    fn build(inner: &'a mut C, skip: Skip) -> Self {
        Self {
            inner,
            words: Pending::new(),
            fps: Pending::new(),
            remaining_chunks: 1 << CHUNK_BUDGET_BITS,
            failed: None,
            skip,
            #[cfg(test)]
            circuit_products: 0,
            #[cfg(test)]
            gate_deviation: None,
        }
    }
    /// The party and delta of a test deviation in the next circuit multiplication, if any.
    #[allow(unused_variables, unused_mut)]
    fn deviation(&mut self, count: u64) -> Option<(usize, u64, u64)> {
        let mut hit = None;
        #[cfg(test)]
        {
            let first = self.circuit_products;
            self.circuit_products += count;
            if let Some((index, party, delta)) = self.gate_deviation
                && (first..self.circuit_products).contains(&index)
            {
                hit = Some((party, delta, index - first));
            }
        }
        hit
    }
    fn record_words(&mut self, x: Shares<u64>, y: Shares<u64>, z: Shares<u64>) {
        self.words.x.push(x);
        self.words.y.push(y);
        self.words.z.push(z);
        if self.words.z.len() >= CHUNK {
            self.verify_lane_words();
        }
    }
    fn verify_lane_words(&mut self) {
        if self.failed.is_none() && !self.skip.drops(Skip::Products) {
            if let Err(e) = verify(self.inner, &mut self.words, self.skip, &mut self.remaining_chunks) {
                self.failed = Some(e);
            }
        } else {
            self.words = Pending::new();
        }
    }
    fn verify_lane_fps(&mut self) {
        if self.failed.is_none() && !self.skip.drops(Skip::Products) {
            if let Err(e) = verify(self.inner, &mut self.fps, self.skip, &mut self.remaining_chunks) {
                self.failed = Some(e);
            }
        } else {
            self.fps = Pending::new();
        }
    }
    /// Verify everything pending; an error from any earlier chunk is reported here.
    fn flush(&mut self) -> Result<(), Error> {
        self.verify_lane_words();
        self.verify_lane_fps();
        match self.failed {
            Some(e) => Err(e),
            None => self.inner.status(),
        }
    }
    fn views(&mut self) -> Result<(), Error> {
        if self.skip.drops(Skip::Views) {
            return Ok(());
        }
        self.inner.compare_views()
    }
    fn words_out(&mut self, a: &[Shares<u64>], b: &[Shares<u64>], mut z: Vec<Shares<u64>>) -> Vec<Shares<u64>> {
        if let Some((party, delta, k)) = self.deviation(z.len() as u64) {
            z[k as usize].0[party] ^= delta;
        }
        for i in 0..z.len() {
            self.record_words(a[i], b[i], z[i]);
        }
        z
    }
}
impl<C: Physical> Circuit for Checked<'_, C> {
    type W = Shares<u64>;
    fn and(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let z = self.inner.and(a, b);
        self.words_out(&[a], &[b], vec![z])[0]
    }
}
impl<C: Physical> Physical for Checked<'_, C> {
    fn products<const N: usize>(&mut self, a: [Shares<u64>; N], b: [Shares<u64>; N]) -> [Shares<u64>; N] {
        let z = self.inner.products(a, b);
        let z = self.words_out(&a, &b, z.to_vec());
        core::array::from_fn(|i| z[i])
    }
    fn and_vec(&mut self, a: &[Shares<u64>], b: &[Shares<u64>]) -> Vec<Shares<u64>> {
        let z = self.inner.and_vec(a, b);
        self.words_out(a, b, z)
    }
    fn coin_word(&mut self) -> Shares<u64> {
        self.inner.coin_word()
    }
    /// Not an opening path: a completion here would release values while products are still
    /// unverified. Openings go through [`Physical::reveal_vec`] and [`Physical::reveal_fp_vec`],
    /// which verify first; the verification itself completes on the inner engine.
    fn complete(&mut self, _: &[Shares<u64>]) -> Vec<Shares<u64>> {
        panic!("Checked opens only through reveal_vec / reveal_fp_vec, which verify first")
    }
    fn compare_views(&mut self) -> Result<(), Error> {
        self.views()
    }
    fn reveal_vec(&mut self, ws: &[Shares<u64>]) -> Result<Vec<u64>, Error> {
        self.flush()?;
        let v = open(self.inner, ws);
        self.views()?;
        v
    }
    fn coin_fp(&mut self) -> Shares<Fp> {
        self.inner.coin_fp()
    }
    fn mul_fp_vec(&mut self, a: &[Shares<Fp>], b: &[Shares<Fp>]) -> Vec<Shares<Fp>> {
        let mut z = self.inner.mul_fp_vec(a, b);
        if let Some((party, delta, k)) = self.deviation(z.len() as u64) {
            z[k as usize].0[party] += Fp::new(delta);
        }
        self.fps.x.extend_from_slice(a);
        self.fps.y.extend_from_slice(b);
        self.fps.z.extend_from_slice(&z);
        if self.fps.z.len() >= CHUNK {
            self.verify_lane_fps();
        }
        z
    }
    fn reveal_fp_vec(&mut self, xs: &[Shares<Fp>]) -> Result<Vec<Fp>, Error> {
        self.flush()?;
        let v = open(self.inner, xs);
        self.views()?;
        v
    }
    fn count(&self) -> u64 {
        self.inner.count()
    }
    fn status(&self) -> Result<(), Error> {
        match self.failed {
            Some(e) => Err(e),
            None => self.inner.status(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Deviation, Replicated, share_word};

    /// [`escape_log2`] against exhaustive enumeration: for `m = 3` buckets of `b = 2`, the share of
    /// all `6!` permutations that place a fixed set of `k b` triples onto whole buckets, maximized
    /// over `k`.
    #[test]
    fn escape_bound_matches_enumeration() {
        let (m, b, cut) = (2usize, 2usize, 2usize);
        let n = m * b + cut;
        fn extend(prefix: Vec<usize>, n: usize, out: &mut Vec<Vec<usize>>) {
            if prefix.len() == n {
                out.push(prefix);
                return;
            }
            for v in (0..n).filter(|v| !prefix.contains(v)) {
                extend([&prefix[..], &[v]].concat(), n, out);
            }
        }
        let mut perms = vec![];
        extend(vec![], n, &mut perms);
        assert_eq!(perms.len(), 720);
        let mut best = 0f64;
        for k in 1..=m {
            let bad: Vec<usize> = (0..k * b).collect();
            let whole = perms
                .iter()
                .filter(|p| {
                    let rest = &p[cut..];
                    !p[..cut].iter().any(|t| bad.contains(t))
                        && (0..m).all(|q| {
                            let hit = rest[q * b..(q + 1) * b].iter().filter(|t| bad.contains(t)).count();
                            hit == 0 || hit == b
                        })
                })
                .count();
            best = best.max(whole as f64 / perms.len() as f64);
        }
        assert!((escape_log2(m as u64, b as u64, cut as u64) - best.log2()).abs() < 1e-9);
        // Without opened triples, corrupting every triple always escapes.
        assert_eq!(escape_log2(m as u64, b as u64, 0), 0.0);
        let b = chunk_bucket_size() as u64;
        assert!(escape_log2(CHUNK as u64, b, b) + f64::from(CHUNK_BUDGET_BITS) <= -STAT);
        assert!(escape_log2(CHUNK as u64, b - 1, b - 1) > -PER_CHUNK_BITS);
        assert_eq!(bucket_size(1), bucket_size(MIN_BUCKETS));
        assert!(bucket_size(MIN_BUCKETS) >= bucket_size(CHUNK));
    }

    const GATES: usize = 100;
    /// `GATES` word `AND`s and `GATES` `Fp` products of fresh inputs, then one opening of all
    /// outputs, on the checked engine over a simulation with `deviation`.
    fn toy(deviation: Option<Deviation>, skip: Skip) -> (Result<(Vec<u64>, Vec<Fp>), Error>, Vec<u64>, Vec<Fp>) {
        let (got, w, f, _, _) = toy_counted(deviation, skip);
        (got, w, f)
    }
    /// [`toy`], also returning the numbers of multiplications and of openings the engine ran.
    #[allow(clippy::type_complexity)]
    fn toy_counted(
        deviation: Option<Deviation>,
        skip: Skip,
    ) -> (Result<(Vec<u64>, Vec<Fp>), Error>, Vec<u64>, Vec<Fp>, u64, u64) {
        let mut rng = XofRng::from_seed([61; 32]);
        let mut engine = Replicated::new(&mut rng);
        engine.deviation = deviation;
        let xs: Vec<u64> = (0..2 * GATES).map(|_| rng.next_u64()).collect();
        let fs: Vec<Fp> = (0..2 * GATES).map(|_| rng.fp()).collect();
        let want_w: Vec<u64> = (0..GATES).map(|i| xs[2 * i] & xs[2 * i + 1]).collect();
        let want_f: Vec<Fp> = (0..GATES).map(|i| fs[2 * i] * fs[2 * i + 1]).collect();
        let share_fp = |v: Fp, rng: &mut XofRng| {
            let (a, b) = (rng.fp(), rng.fp());
            Shares([a, b, v - a - b])
        };
        let ws: Vec<Shares<u64>> = xs.iter().map(|&v| share_word(v, &mut rng)).collect();
        let fsh: Vec<Shares<Fp>> = fs.iter().map(|&v| share_fp(v, &mut rng)).collect();
        let mut c = Checked::with_skip(&mut engine, skip);
        let z: Vec<Shares<u64>> = (0..GATES).map(|i| c.and(ws[2 * i], ws[2 * i + 1])).collect();
        let (fa, fb): (Vec<_>, Vec<_>) = (0..GATES).map(|i| (fsh[2 * i], fsh[2 * i + 1])).unzip();
        let fz = c.mul_fp_vec(&fa, &fb);
        let got = c.reveal_vec(&z).and_then(|w| Ok((w, c.reveal_fp_vec(&fz)?)));
        (got, want_w, want_f, engine.gates, engine.opens)
    }

    #[test]
    fn honest_products_verify_and_open() {
        let (got, w, f) = toy(None, Skip::None);
        assert_eq!(got.unwrap(), (w, f));
    }

    /// Falsifier: one custodian's message in one `AND` carries a flipped bit. The checked engine
    /// refuses before opening; without the product checks the wrong word is opened.
    #[test]
    fn deviating_and_is_caught() {
        for party in 0..3 {
            let d = Some(Deviation::And { index: 17, party, delta: 1 << 9 });
            assert_eq!(toy(d, Skip::None).0, Err(Error::Deviation), "party {party}");
            let (got, w, _) = toy(d, Skip::Products);
            let (opened, _) = got.unwrap();
            assert_eq!(opened[17], w[17] ^ (1 << 9));
        }
    }

    /// Falsifier: the deviation is in the triple generation (multiplication number `2 GATES + 5`,
    /// after the circuit's `GATES` word `AND`s and `GATES` `Fp` products, which share the
    /// counter), so the gates are honest and only the triple checks see it: without the bucket
    /// checks the same run opens the right values and passes. The honest run's count shows the
    /// index lies in the word triples (`2 GATES` circuit products, then `n` word triples).
    #[test]
    fn deviating_triple_is_caught() {
        let index = 2 * GATES as u64 + 5;
        let d = Some(Deviation::And { index, party: 1, delta: 1 });
        assert_eq!(toy(d, Skip::None).0, Err(Error::Deviation));
        let (got, w, f) = toy(d, Skip::Buckets);
        assert_eq!(got.unwrap(), (w, f));
        let (got, _, _, gates, _) = toy_counted(None, Skip::None);
        assert!(got.is_ok());
        let b = bucket_size(GATES) as u64;
        assert_eq!(gates, 2 * GATES as u64 + 2 * (MIN_BUCKETS as u64 * b + b));
    }

    /// A plain opening on the engine itself (the collaborative prover's preflight opens this
    /// way, outside [`Checked`]) also compares views: custodian 1 forwarding a wrong component
    /// makes it fail, where completing alone would hand party 0 the forwarded value.
    #[test]
    fn plain_openings_compare_views() {
        let mut rng = XofRng::from_seed([63; 32]);
        let mut engine = Replicated::new(&mut rng);
        let xs: Vec<Shares<Fp>> = (0..8).map(|_| engine.coin_fp()).collect();
        let honest = engine.reveal_fp_vec(&xs).unwrap();
        let lie = Deviation::Open { index: engine.opens, party: 1, delta: 1 };
        engine.deviation = Some(lie);
        assert_eq!(engine.reveal_fp_vec(&xs), Err(Error::Deviation));
        let mut engine = Replicated::new(&mut XofRng::from_seed([63; 32]));
        let xs: Vec<Shares<Fp>> = (0..8).map(|_| engine.coin_fp()).collect();
        engine.deviation = Some(Deviation::Open { index: 0, party: 1, delta: 1 });
        let completed = open(&mut engine, &xs).unwrap();
        assert_ne!(completed, honest);
    }

    #[test]
    fn non_canonical_fp_wire_word_rejected_as_deviation() {
        // Flipping bit 62 turns a canonical `Fp` word `< P` into `>= P`; `open` must reject
        // with `Error::Deviation` instead of silently reducing modulo `P`.
        let mut rng = XofRng::from_seed([64; 32]);
        let mut engine = Replicated::new(&mut rng);
        let xs = [engine.coin_fp()];
        engine.deviation = Some(Deviation::Open { index: 0, party: 1, delta: 1u64 << 62 });
        assert_eq!(open(&mut engine, &xs), Err(Error::Deviation));
    }

    /// One `mul_fp_vec` call of `CHUNK + 1` products is verified as two chunks (three openings
    /// each, then the reveal), so no verification is larger than a chunk; a deviation in the
    /// lone product of the second chunk is refused.
    #[test]
    fn an_oversized_fp_batch_is_verified_in_chunks() {
        let run = |deviation: Option<Deviation>| {
            let mut rng = XofRng::from_seed([62; 32]);
            let mut engine = Replicated::new(&mut rng);
            engine.deviation = deviation;
            let xs: Vec<Shares<Fp>> = (0..CHUNK + 1).map(|_| engine.coin_fp()).collect();
            let mut c = Checked::new(&mut engine);
            let z = c.mul_fp_vec(&xs, &xs);
            let got = c.reveal_fp_vec(&z[..1]).map(|_| ());
            (got, engine.opens)
        };
        assert_eq!(run(None), (Ok(()), 7));
        let d = Deviation::Fp { index: CHUNK as u64, party: 0, delta: 9 };
        assert_eq!(run(Some(d)).0, Err(Error::Deviation));
    }

    /// Falsifier of the comparison between the `ρ, σ` openings and the checks: custodian 1 forwards
    /// a wrong component in opening 1 (the words' masks; opening 0 is the permutation coins).
    /// With the comparison the run stops there, before opening 2 (the checks, which would carry
    /// `δ b_0`); without it opening 2 happens and only the later comparison refuses the run.
    #[test]
    fn lie_in_a_mask_stops_before_the_dependent_opening() {
        let d = Some(Deviation::Open { index: 1, party: 1, delta: 1 << 5 });
        let (got, _, _, _, opens) = toy_counted(d, Skip::None);
        assert_eq!((got, opens), (Err(Error::Deviation), 2));
        let (got, _, _, _, opens) = toy_counted(d, Skip::MidViews);
        assert_eq!((got, opens), (Err(Error::Deviation), 3));
    }

    /// Falsifier of the cut and choose: custodian 0 adds the same error to every word `AND` from
    /// the first, the circuit's gates and all triples alike, so every bucket and every gate check
    /// passes. Only the opened triples refuse it.
    #[test]
    fn uniform_error_in_every_and_needs_the_opened_triples() {
        let d = Some(Deviation::AndFrom { from: 0, party: 0, delta: 1 << 3 });
        assert_eq!(toy(d, Skip::None).0, Err(Error::Deviation));
        let (got, w, _) = toy(d, Skip::Cut);
        let (opened, _) = got.unwrap();
        assert_eq!(opened[0], w[0] ^ (1 << 3));
    }

    /// Falsifier: one `Fp` product message offset by one.
    #[test]
    fn deviating_fp_product_is_caught() {
        let d = Some(Deviation::Fp { index: GATES as u64 + 3, party: 2, delta: 1 });
        assert_eq!(toy(d, Skip::None).0, Err(Error::Deviation));
        let (got, _, f) = toy(d, Skip::Products);
        assert_eq!(got.unwrap().1[3], f[3] + Fp::ONE);
    }

    /// Falsifier of the view comparison: custodian 1 forwards a wrong component in the final
    /// opening of the `AND` outputs. Every product is honest, so only the comparison of party
    /// 0's received chain with party 2's own chain refuses it; without it party 0 opens a wrong
    /// value.
    #[test]
    fn lie_in_an_opening_is_caught() {
        let (got, w, _) = toy(None, Skip::None);
        assert!(got.is_ok());
        // Each verified lane opens three times (permutation coins, masks, checks): the words,
        // then the `Fp` products, then the word reveal is opening 6.
        let words_open = 6;
        let d = Some(Deviation::Open { index: words_open, party: 1, delta: 4 });
        assert_eq!(toy(d, Skip::None).0, Err(Error::Deviation));
        let (got, _, _) = toy(d, Skip::Views);
        assert_eq!(got.unwrap().0[0], w[0] ^ 4);
    }
}
