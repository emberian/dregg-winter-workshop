//! Elliptic-curve FFT domains (Ben-Sasson, Carmon, Kopparty, Levit: ECFFT part I, arXiv
//! 2107.08473; part II, ECCC TR22-110) for prime fields without two-adic structure.
//!
//! A curve `E_0 : y^2 = x^3 + a2 x^2 + a4 x + a6` over `F_p` carries a point `g` of order `2^K` and
//! a point `P` with `[2^(K+1)] P != O`. For a domain of size `2^m` the chain is walked `K - m`
//! 2-isogenies down, to `E` with `g'` of order `2^m` and `P'`; the domain is the `x`-coordinates of
//! the coset `P' + <g'>`,
//!
//! ```text
//!     x_0(i) = x(P' + [bitrev_m(i)] g'),
//! ```
//!
//! so positions `2b` and `2b + 1` differ by the order-2 point `[2^(m-1)] g'`, the kernel of the
//! next 2-isogeny `phi`, whose `x`-map `psi` (a degree-2 rational function) sends both to
//! `x_1(b)`. Layer `s` twiddles are `x_s(2b)` and `x_s(2b + 1)`.
//!
//! The code at each layer is a generalized Reed–Solomon code on the layer's `x`-coordinates: with
//! `psi = u / v`, `deg u = 2`, `deg v = 1`, every polynomial `f` of degree `< n` is uniquely
//! `v^(n/2-1) (f_0(psi) + x f_1(psi))` with `deg f_i < n/2` (ECFFT part II, eq. 34), so the
//! codeword `c(i) = c_lo(i >> 1) + x_0(i) c_hi(i >> 1)` that [`FoldDomain`] encodes is the
//! evaluation of a degree-`< 2^d` polynomial times a fixed nonzero column weight, and its fold is
//! the fold of ECFFT part II, Appendix B. The Reed–Solomon proximity analysis ([BCIKS20]) applies
//! unchanged; only `|F|` differs from the circle instance.
//!
//! The coset `C = P' + <g'>` satisfies `C != -C` because `2 P'` has a component of odd order, so
//! the `2^m` `x`-coordinates are distinct, no pair's members coincide, and no domain point is a
//! pole of `psi` (a pole is the kernel point's `x`, which lies in `<g'>`). [`ecfft_domain`]
//! asserts all three while building.

use dsig_field::par;

use crate::domain::{FoldDomain, PathTwiddles};
use crate::field::{MontFp, MontParams, PrimeField, Scalar};

/// A Weierstrass curve `y^2 = x^3 + a2 x^2 + a4 x + a6`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Curve<B: PrimeField> {
    pub a2: B,
    pub a4: B,
    pub a6: B,
}

/// An affine point, `None` the point at infinity.
pub type Pt<B> = Option<(B, B)>;

impl<B: PrimeField> Curve<B> {
    pub fn rhs(&self, x: B) -> B {
        ((x + self.a2) * x + self.a4) * x + self.a6
    }

    pub fn on_curve(&self, p: Pt<B>) -> bool {
        match p {
            None => true,
            Some((x, y)) => y * y == self.rhs(x),
        }
    }

    pub fn neg(&self, p: Pt<B>) -> Pt<B> {
        p.map(|(x, y)| (x, -y))
    }

    pub fn add(&self, p: Pt<B>, q: Pt<B>) -> Pt<B> {
        let (Some((x1, y1)), Some((x2, y2))) = (p, q) else {
            return p.or(q);
        };
        let lambda = if x1 == x2 {
            if y1 == -y2 {
                return None;
            }
            let three = B::from_u64(3);
            (three * x1 * x1 + PrimeField::double(self.a2 * x1) + self.a4) * PrimeField::inverse(PrimeField::double(y1))
        } else {
            (y2 - y1) * PrimeField::inverse(x2 - x1)
        };
        let x3 = lambda * lambda - self.a2 - x1 - x2;
        Some((x3, lambda * (x1 - x3) - y1))
    }

    pub fn dbl(&self, p: Pt<B>) -> Pt<B> {
        self.add(p, p)
    }

    /// `[2^k] p`.
    pub fn dbl_n(&self, mut p: Pt<B>, k: usize) -> Pt<B> {
        for _ in 0..k {
            p = self.dbl(p);
        }
        p
    }
}

/// One 2-isogeny with kernel `(xk, 0)`: writing `X = x - xk`, the curve is
/// `y^2 = X (X^2 + A X + B)`, the image `Y^2 = X'^3 - 2 A X'^2 + (A^2 - 4 B) X'`, and
/// `phi(x, y) = (y^2 / X^2, y (B - X^2) / X^2)`, `psi(x) = (X^2 + A X + B) / X`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Iso2<B: PrimeField> {
    pub xk: B,
    pub a: B,
    pub b: B,
}

impl<B: PrimeField> Iso2<B> {
    /// The isogeny of `curve` whose kernel is the order-2 point with `x`-coordinate `xk`.
    pub fn new(curve: &Curve<B>, xk: B) -> Self {
        assert!(PrimeField::is_zero(curve.rhs(xk)), "kernel point must have order 2");
        let three = B::from_u64(3);
        let a = three * xk + curve.a2;
        let b = three * xk * xk + PrimeField::double(curve.a2 * xk) + curve.a4;
        assert!(!PrimeField::is_zero(b), "the curve is singular at the kernel point");
        Self { xk, a, b }
    }

    pub fn image(&self) -> Curve<B> {
        Curve { a2: -PrimeField::double(self.a), a4: self.a * self.a - PrimeField::double(PrimeField::double(self.b)), a6: B::ZERO }
    }

    pub fn map(&self, p: Pt<B>) -> Pt<B> {
        let (x, y) = p?;
        let xx = x - self.xk;
        if PrimeField::is_zero(xx) {
            return None;
        }
        let inv = PrimeField::inverse(xx * xx);
        Some((y * y * inv, y * (self.b - xx * xx) * inv))
    }
}

/// Elements per parallel task of the domain construction.
const PAR_CHUNK: usize = 1 << 12;

/// The pinned data of an ECFFT tree over `B`.
#[derive(Clone, Copy, Debug)]
pub struct EcfftParams<B: PrimeField> {
    pub curve: Curve<B>,
    /// A point of order exactly `2^log_order`.
    pub g: (B, B),
    /// The coset offset, with `[2^(log_order + 1)] p != O`.
    pub p: (B, B),
    pub log_order: usize,
}

impl<B: PrimeField> EcfftParams<B> {
    /// Check the pinned data: both points on the curve, `g` of order exactly `2^log_order`,
    /// `[2^(log_order + 1)] p != O`.
    pub fn check(&self) -> bool {
        let c = &self.curve;
        let g = Some(self.g);
        let p = Some(self.p);
        if !c.on_curve(g) || !c.on_curve(p) {
            return false;
        }
        let half = c.dbl_n(g, self.log_order - 1);
        half.is_some() && c.dbl(half).is_none() && c.dbl_n(p, self.log_order + 1).is_some()
    }
}

/// Indices `0..2^m` in bit-reversed order.
fn bitrev(i: usize, m: usize) -> usize {
    if m == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - m) }
}

/// The `x`-coordinates of `P + [j] g` for `j in 0..2^m`, `g` of order `2^m`, as `(x_j)` for
/// `j < 2^(m - 1)` and `(x_(j + 2^(m - 1)))`: one batch inversion per doubling of the table, and for
/// the last one the translation by the order-2 point `(xk, 0)`, `x -> xk + B / (x - xk)`.
fn coset_xs<B: PrimeField + Scalar<Base = B>>(curve: &Curve<B>, p: (B, B), g: (B, B), m: usize) -> [Vec<B>; 2] {
    let zero = <B as PrimeField>::ZERO;
    let mut pts = par::fill_vec(1usize << (m - 1), [zero; 2], PAR_CHUNK, |_, _| {});
    pts[0] = [p.0, p.1];
    let mut step = g;
    for t in 0..m - 1 {
        let (old, new) = pts[..2usize << t].split_at_mut(1usize << t);
        par::for_each_chunk_mut(new, PAR_CHUNK, |off, new| add_point(curve, &old[off..off + new.len()], step, new));
        step = curve.dbl(Some(step)).expect("g has order at least 2^m");
    }
    // `step` is now the order-2 point.
    let iso = Iso2::new(curve, step.0);
    let first = par::map_range(pts.len(), PAR_CHUNK, |j| pts[j][0]);
    let mut second = par::map_range(pts.len(), PAR_CHUNK, |j| first[j] - iso.xk);
    assert!(par::fold_range(second.len(), PAR_CHUNK, || true, |ok, j| ok & !PrimeField::is_zero(second[j]), |a, b| a & b), "a coset point of order 2");
    par::for_each_chunk_mut(&mut second, PAR_CHUNK, |_, chunk| {
        B::batch_inverse(chunk);
        for x in chunk {
            *x = iso.xk + iso.b * *x;
        }
    });
    [first, second]
}

/// `out[i] = pts[i] + s` on affine points, none of them `s` or `-s`; one inversion.
fn add_point<B: PrimeField + Scalar<Base = B>>(curve: &Curve<B>, pts: &[[B; 2]], s: (B, B), out: &mut [[B; 2]]) {
    let done = crate::slices::add_point(curve.a2, pts, s, out);
    let (pts, out) = (&pts[done..], &mut out[done..]);
    let mut den: Vec<B> = pts.iter().map(|p| s.0 - p[0]).collect();
    assert!(den.iter().all(|d| !PrimeField::is_zero(*d)), "coset point equals a step multiple");
    B::batch_inverse(&mut den);
    for ((o, &[x, y]), &d) in out.iter_mut().zip(pts).zip(&den) {
        let lambda = (s.1 - y) * d;
        let x3 = lambda * lambda - curve.a2 - x - s.0;
        *o = [x3, lambda * (x - x3) - y];
    }
}

/// The folding domain of size `2^m` from the pinned tree, foldable `min(m, log_order)` times.
///
/// For `m <= log_order` it is one coset `P' + <g'>` of the subgroup of order `2^m`. Beyond the
/// tree's order it is the union of `2^(m - K)` cosets `[2c + 1] P + <g>` (`K = log_order`), the
/// coset index in the high position bits (ECFFT part II: an evaluation domain is any union of
/// disjoint basic subsets): the `x`-map of each 2-isogeny is one rational function, so every coset
/// folds within itself and the layer codes stay Reed–Solomon codes on the union. Only the first
/// `K` layers carry twiddles ([`FoldDomain::fold_depth`]), so codewords of up to `2^K` coefficients
/// at any rate encode and fold.
pub fn ecfft_domain<B: PrimeField + Scalar<Base = B>>(params: &EcfftParams<B>, m: usize) -> FoldDomain<B> {
    assert!(m >= 1, "empty domain");
    assert!(params.check(), "pinned ECFFT parameters fail their check");
    let mut phase = crate::sidecar::Phases::new();
    let k = m.min(params.log_order);
    let mut curve = params.curve;
    let mut g = Some(params.g);
    let mut p = Some(params.p);
    let mut order = params.log_order;
    // Walk down to the curve whose image of `<g>` has order `2^k`.
    while order > k {
        let kx = curve.dbl_n(g, order - 1).expect("order-2 point").0;
        let iso = Iso2::new(&curve, kx);
        g = iso.map(g);
        p = iso.map(p);
        curve = iso.image();
        order -= 1;
        debug_assert!(curve.on_curve(g) && curve.on_curve(p));
    }
    let g = g.expect("generator");
    let p = p.expect("coset offset");
    let cosets = 1usize << (m - k);
    // Each coset's pairs in position order: position `2 b + e` holds the point of index
    // `bitrev(2 b + e) = bitrev(b) + e 2^(k - 1)`.
    let half = 1usize << (k - 1);
    let mut first: [Vec<B>; 2] = [Vec::new(), Vec::new()];
    let p2 = curve.dbl(Some(p));
    let mut offset = Some(p);
    for _ in 0..cosets {
        let xs = coset_xs(&curve, offset.expect("coset offset"), g, k);
        for (all, xs) in first.iter_mut().zip(&xs) {
            let ordered = par::map_range(half, PAR_CHUNK, |b| xs[bitrev(b, k - 1)]);
            if cosets == 1 { *all = ordered } else { all.extend(ordered) }
        }
        offset = curve.add(offset, p2);
    }
    phase.mark("cosets");

    let mut tw0 = Vec::with_capacity(k);
    let mut tw1 = Vec::with_capacity(k);
    let [x0, x1] = first;
    tw0.push(x0);
    tw1.push(x1);
    let mut g = Some(g);
    for s in 0..k {
        if s + 1 == k {
            break;
        }
        // Kernel of the next isogeny: the order-2 point of the current `<g>`.
        let kx = curve.dbl_n(g, k - s - 1).expect("order-2 point").0;
        let iso = Iso2::new(&curve, kx);
        // The members of a pair share their image: with `X = x - xk`, `psi = X + A + B / X`, so
        // `psi(x0) = psi(x1)` for `X0 != X1` exactly when `X0 X1 = B`; then `B / X0 = X1`, and the
        // pair's image is `X0 + X1 + A`, without an inversion.
        let (t0, t1) = (&tw0[s], &tw1[s]);
        let shared = par::fold_range(
            t0.len(),
            PAR_CHUNK,
            || true,
            |ok, b| ok && (t0[b] - iso.xk) * (t1[b] - iso.xk) == iso.b,
            |x, y| x && y,
        );
        assert!(shared, "a pair of layer {s} does not share its image");
        let shift = iso.a - PrimeField::double(iso.xk);
        let image = |b: usize| t0[b] + t1[b] + shift;
        let next0 = par::map_range(t0.len() / 2, PAR_CHUNK, |b| image(2 * b));
        let next1 = par::map_range(t0.len() / 2, PAR_CHUNK, |b| image(2 * b + 1));
        tw0.push(next0);
        tw1.push(next1);
        g = iso.map(g);
        curve = iso.image();
    }
    phase.mark("layers");
    // The points are distinct: the last layer's coordinates are, the members of a pair differ at
    // every layer (`FoldDomain::general`), and two equal coordinates of a layer have equal images,
    // so by induction they lie in one pair.
    assert_distinct(&tw0[k - 1], &tw1[k - 1]);
    phase.mark("distinct");
    let dom = FoldDomain::general(m, tw0, tw1);
    phase.mark("pairs");
    phase.print_as(|| format!("ecfft domain m={m} k={k}"));
    dom
}

/// What a device needs to build [`ecfft_domain`]`(params, m)` itself: the curve after the walk
/// down (its `a2`), the steps `[2^t] g'` of the coset tables, the coset offsets `[2c + 1] P'`, and
/// the isogeny of each layer to the next as `(xk, A, B)` (`psi(x) = X + A + B / X`, `X = x - xk`).
/// The device then forms each coset `P' + [j] g'` by doubling its table (`[2^t] g'` added to the
/// first `2^t` points), takes the `x`-coordinates in bit-reversed order as layer 0, and each next
/// layer as `psi` of the previous layer's first pair members: the twiddles of [`ecfft_domain`].
#[derive(Clone, Debug)]
pub struct DevicePlan<B: PrimeField> {
    pub layers: usize,
    pub a2: B,
    pub steps: Vec<(B, B)>,
    pub offsets: Vec<(B, B)>,
    pub isos: Vec<(B, B, B)>,
}

/// The [`DevicePlan`] of [`ecfft_domain`]`(params, m)`: `O(log^2 N)` curve operations.
pub fn device_plan<B: PrimeField + Scalar<Base = B>>(params: &EcfftParams<B>, m: usize) -> DevicePlan<B> {
    assert!(m >= 1, "empty domain");
    assert!(params.check(), "pinned ECFFT parameters fail their check");
    let k = m.min(params.log_order);
    let mut curve = params.curve;
    let mut g = Some(params.g);
    let mut p = Some(params.p);
    let mut order = params.log_order;
    while order > k {
        let kx = curve.dbl_n(g, order - 1).expect("order-2 point").0;
        let iso = Iso2::new(&curve, kx);
        g = iso.map(g);
        p = iso.map(p);
        curve = iso.image();
        order -= 1;
    }
    let a2 = curve.a2;
    let mut steps = Vec::with_capacity(k);
    let mut step = g;
    for _ in 0..k {
        steps.push(step.expect("g has order at least 2^k"));
        step = curve.dbl(step);
    }
    let p2 = curve.dbl(p);
    let mut offsets = Vec::with_capacity(1usize << (m - k));
    let mut offset = p;
    for _ in 0..1usize << (m - k) {
        offsets.push(offset.expect("coset offset"));
        offset = curve.add(offset, p2);
    }
    let mut isos = Vec::with_capacity(k.saturating_sub(1));
    for s in 0..k.saturating_sub(1) {
        let kx = curve.dbl_n(g, k - s - 1).expect("order-2 point").0;
        let iso = Iso2::new(&curve, kx);
        isos.push((iso.xk, iso.a, iso.b));
        g = iso.map(g);
        curve = iso.image();
    }
    DevicePlan { layers: k, a2, steps, offsets, isos }
}

/// Assert that the coordinates `a ++ b` are pairwise distinct.
fn assert_distinct<B: PrimeField>(a: &[B], b: &[B]) {
    let encode = |x: &B| {
        let mut k = vec![0u8; B::BYTES];
        x.write_le(&mut k);
        k
    };
    let mut keys: Vec<Vec<u8>> = a.iter().chain(b).map(encode).collect();
    keys.sort_unstable();
    assert!(keys.windows(2).all(|w| w[0] != w[1]), "domain x-coordinates must be distinct");
}

/// One layer of [`PathChain`]: the curve, the isogeny to the next layer, the kernel `e` and
/// `f'(e)`, and the multiples `[d 2^(k - s - w_s)] g_s`, `d < 2^w_s`.
struct ChainLayer<B: PrimeField> {
    iso: Iso2<B>,
    e: B,
    fprime: B,
    ws: usize,
    tors: Vec<Pt<B>>,
    curve: Curve<B>,
}

/// What [`path_twiddles`] needs that depends only on the curve's parameters, the domain size
/// `2^m`, the window `w` and the layer count, not on the queries: the isogeny walk down to the
/// domain's curve (`K - m` isogenies, each found by `K - 1` doublings), each layer's isogeny and
/// small-order multiples, the layer-0 multiples `[2^t] g'` and the coset offsets `[2c + 1] P'`.
/// Every curve operation here is affine, with its own field inversion; [`path_chain`] makes them
/// once per process instead of once per opening checked.
struct PathChain<B: PrimeField> {
    /// The domain's curve `E` (layer 0).
    curve: Curve<B>,
    layers: Vec<ChainLayer<B>>,
    g_pows: Vec<Pt<B>>,
    offsets: Vec<Pt<B>>,
}

impl<B: PrimeField> PathChain<B> {
    fn new(params: &EcfftParams<B>, m: usize, w: usize, max_layer: usize) -> Self {
        let k = m.min(params.log_order);
        let mut curve = params.curve;
        let mut g = Some(params.g);
        let mut p = Some(params.p);
        let mut order = params.log_order;
        while order > k {
            let kx = curve.dbl_n(g, order - 1).expect("order-2 point").0;
            let iso = Iso2::new(&curve, kx);
            g = iso.map(g);
            p = iso.map(p);
            curve = iso.image();
            order -= 1;
        }
        let mut layers = Vec::with_capacity(max_layer);
        let mut gs = g;
        let mut cs = curve;
        for s in 0..max_layer {
            let kx = cs.dbl_n(gs, k - s - 1).expect("order-2 point").0;
            let iso = Iso2::new(&cs, kx);
            let ws = w.min(k - s);
            let h = cs.dbl_n(gs, k - s - ws);
            let mut tors = Vec::with_capacity(1usize << ws);
            let mut acc: Pt<B> = None;
            for _ in 0..1usize << ws {
                tors.push(acc);
                acc = cs.add(acc, h);
            }
            layers.push(ChainLayer { iso, e: kx, fprime: iso.b, ws, tors, curve: cs });
            gs = iso.map(gs);
            cs = iso.image();
        }
        let g_pows = (0..k)
            .scan(g, |acc, _| {
                let cur = *acc;
                *acc = curve.dbl(cur);
                Some(cur)
            })
            .collect();
        let p2 = curve.dbl(p);
        let offsets = (0..1usize << (m - k))
            .scan(p, |acc, _| {
                let cur = *acc;
                *acc = curve.add(cur, p2);
                Some(cur)
            })
            .collect();
        Self { curve, layers, g_pows, offsets }
    }
}

/// The [`PathChain`] of `(params, m, w, max_layer)`, made on first use and kept for the process
/// (a pure function of its arguments, keyed by the field's type and the parameters' bytes).
fn path_chain<B: PrimeField>(params: &EcfftParams<B>, m: usize, w: usize, max_layer: usize) -> std::sync::Arc<PathChain<B>> {
    use std::any::{Any, TypeId};
    use std::collections::HashMap;
    use std::sync::{Arc, Mutex, OnceLock};
    type Key = (TypeId, Vec<u8>, usize, usize, usize);
    type Chains = Mutex<HashMap<Key, Arc<dyn Any + Send + Sync>>>;
    static CHAINS: OnceLock<Chains> = OnceLock::new();
    let c = &params.curve;
    let mut enc = vec![0u8; 7 * B::BYTES];
    for (v, out) in [c.a2, c.a4, c.a6, params.g.0, params.g.1, params.p.0, params.p.1].into_iter().zip(enc.chunks_exact_mut(B::BYTES)) {
        v.write_le(out);
    }
    enc.extend_from_slice(&(params.log_order as u64).to_le_bytes());
    let key: Key = (TypeId::of::<B>(), enc, m, w, max_layer);
    let chains = CHAINS.get_or_init(Default::default);
    if let Some(hit) = chains.lock().unwrap().get(&key) {
        return Arc::clone(hit).downcast::<PathChain<B>>().expect("keyed by the field's type");
    }
    let chain = Arc::new(PathChain::new(params, m, w, max_layer));
    chains.lock().unwrap().insert(key, Arc::clone(&chain) as Arc<dyn Any + Send + Sync>);
    chain
}

/// The twiddles of the pairs `needs` lists for each query, without building the domain: a
/// verifier's view of [`ecfft_domain`]`(params, m)`, `O(log N)` curve operations per pair.
///
/// Each query gives a layer-0 position `i` on its path and the pairs `(s, b)` it reads. Position
/// `i` is the point `P_0 = [2c + 1] P' + [bitrev_k(i mod 2^k)] g'` (`c = i >> k`); its images
/// `P_s` under the isogenies are position `i >> s` of layer `s`. A pair `b` near the path is
/// `P_s` plus a multiple of a small-order point of layer `s` (positions that differ in their low
/// `w` bits differ by a multiple of `[2^(k - s - w)] g_s`), and its second member is the first
/// translated by the layer's kernel point `T_s = (e, 0)`: `x(Q + T_s) = e + f'(e) / (x(Q) - e)`.
pub fn path_twiddles<B: PrimeField + Scalar<Base = B>>(
    params: &EcfftParams<B>,
    m: usize,
    queries: &[(usize, Vec<(usize, usize)>)],
) -> PathTwiddles<B> {
    let k = m.min(params.log_order);
    let max_layer = queries.iter().flat_map(|q| q.1.iter().map(|&(s, _)| s)).max().map_or(0, |s| s + 1);
    assert!(max_layer <= k, "a pair beyond the tree's depth");
    // Window: the most low bits in which a needed pair's position differs from the path.
    let mut w = 1usize;
    for (pos0, needs) in queries {
        for &(s, b) in needs {
            let d = (2 * b) ^ ((pos0 >> s) & !1);
            w = w.max((usize::BITS - d.leading_zeros()) as usize + 1);
        }
    }
    let chain = path_chain(params, m, w, max_layer);
    let (curve, layers, g_pows, offsets) = (chain.curve, &chain.layers, &chain.g_pows, &chain.offsets);
    let mask_k = (1usize << k) - 1;

    // Every inversion below is batched across the queries (one field inversion per step).
    let live: Vec<usize> = (0..queries.len()).filter(|&q| !queries[q].1.is_empty()).collect();
    // Layer-0 path points `[2c + 1] P' + Σ_t bit_t(bitrev(i)) [2^t] g'`, one batched addition per bit.
    let mut pts: Vec<(B, B)> = live.iter().map(|&q| offsets[queries[q].0 >> k].expect("coset offset")).collect();
    let js: Vec<usize> = live.iter().map(|&q| bitrev(queries[q].0 & mask_k, k)).collect();
    for (t, gp) in g_pows.iter().enumerate() {
        let gp = gp.expect("generator multiple");
        let sel: Vec<usize> = (0..live.len()).filter(|&u| (js[u] >> t) & 1 == 1).collect();
        let sums = batch_add(&curve, &sel.iter().map(|&u| (pts[u], gp)).collect::<Vec<_>>());
        for (&u, p) in sel.iter().zip(sums) {
            pts[u] = p;
        }
    }

    let mut out = PathTwiddles { log_size: m, pairs: std::collections::HashMap::new() };
    for (s, l) in layers.iter().enumerate() {
        let span = k - s;
        let mask = (1usize << span) - 1;
        // The window's first members: the path point plus a small-order multiple.
        let mut jobs: Vec<(usize, (B, B), Pt<B>)> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for (u, &q) in live.iter().enumerate() {
            let (pos0, needs) = &queries[q];
            let ps = pos0 >> s;
            for &(ls, b) in needs {
                if ls != s || !seen.insert(b) {
                    continue;
                }
                let qpos = 2 * b;
                debug_assert_eq!(qpos >> l.ws, ps >> l.ws, "pair outside the query's window");
                let d = bitrev(qpos & mask, span).wrapping_sub(bitrev(ps & mask, span)) & mask;
                debug_assert_eq!(d & ((1usize << (span - l.ws)) - 1), 0);
                jobs.push((b, pts[u], l.tors[d >> (span - l.ws)]));
            }
        }
        let adds: Vec<usize> = (0..jobs.len()).filter(|&i| jobs[i].2.is_some()).collect();
        let sums = batch_add(&l.curve, &adds.iter().map(|&i| (jobs[i].1, jobs[i].2.unwrap())).collect::<Vec<_>>());
        let mut x0s: Vec<B> = jobs.iter().map(|j| j.1.0).collect();
        for (&i, p) in adds.iter().zip(sums) {
            x0s[i] = p.0;
        }
        // Second members `e + f'(e) / (x0 - e)`, then `(x0 - x1)^-1`.
        let mut den: Vec<B> = x0s.iter().map(|&x| x - l.e).collect();
        assert!(den.iter().all(|d| !PrimeField::is_zero(*d)), "a domain point at the kernel");
        B::batch_inverse(&mut den);
        let x1s: Vec<B> = den.iter().map(|&d| l.e + l.fprime * d).collect();
        let mut diff: Vec<B> = x0s.iter().zip(&x1s).map(|(&a, &b)| a - b).collect();
        assert!(diff.iter().all(|d| !PrimeField::is_zero(*d)), "a pair's members coincide");
        B::batch_inverse(&mut diff);
        for (((j, &x0), &x1), &inv) in jobs.iter().zip(&x0s).zip(&x1s).zip(&diff) {
            out.pairs.insert((s, j.0), (x0, x1, inv));
        }
        // The path points' images on the next layer: `(y^2 / X^2, y (B - X^2) / X^2)`, `X = x - xk`.
        if s + 1 < layers.len() {
            let mut inv: Vec<B> = pts.iter().map(|&(x, _)| (x - l.iso.xk) * (x - l.iso.xk)).collect();
            assert!(inv.iter().all(|d| !PrimeField::is_zero(*d)), "a path point at the kernel");
            B::batch_inverse(&mut inv);
            for (p, &iv) in pts.iter_mut().zip(&inv) {
                let (x, y) = *p;
                let xx = x - l.iso.xk;
                *p = (y * y * iv, y * (l.iso.b - xx * xx) * iv);
            }
        }
    }
    out
}

/// `p + q` for each pair (no two with equal `x`), with one batched inversion.
fn batch_add<B: PrimeField>(curve: &Curve<B>, pairs: &[((B, B), (B, B))]) -> Vec<(B, B)> {
    let mut den: Vec<B> = pairs.iter().map(|&((x1, _), (x2, _))| x2 - x1).collect();
    assert!(den.iter().all(|d| !PrimeField::is_zero(*d)), "an addition of points with equal x");
    B::batch_inverse(&mut den);
    pairs
        .iter()
        .zip(&den)
        .map(|(&((x1, y1), (x2, y2)), &inv)| {
            let lambda = (y2 - y1) * inv;
            let x3 = lambda * lambda - curve.a2 - x1 - x2;
            (x3, lambda * (x1 - x3) - y1)
        })
        .collect()
}

// ------------------------------------------------------------------------------------------------
// Curve search
// ------------------------------------------------------------------------------------------------

/// Search outcome: a Legendre-form curve `y^2 = x (x - 1) (x - lambda)` with a point of order
/// `2^log_order`.
#[derive(Clone, Copy, Debug)]
pub struct Found<const N: usize, P: MontParams<N>> {
    pub lambda: MontFp<N, P>,
    pub params: EcfftParams<MontFp<N, P>>,
}

/// The halves of `q` on `curve` (points `h` with `2 h = q`), given the curve's three 2-torsion
/// abscissae. A point is halvable iff `x(q) - e_i` is a square for every root `e_i`
/// (Washington, Theorem 4.2).
fn halves<const N: usize, P: MontParams<N>>(
    curve: &Curve<MontFp<N, P>>,
    roots: &[MontFp<N, P>; 3],
    q: (MontFp<N, P>, MontFp<N, P>),
) -> Vec<(MontFp<N, P>, MontFp<N, P>)> {
    let mut r = [MontFp::<N, P>::ZERO; 3];
    for i in 0..3 {
        match (q.0 - roots[i]).sqrt() {
            Some(s) => r[i] = s,
            None => return Vec::new(),
        }
    }
    let mut out = Vec::new();
    for signs in 0..4u32 {
        let r1 = r[0];
        let r2 = if signs & 1 == 1 { -r[1] } else { r[1] };
        let r3 = if signs & 2 == 2 { -r[2] } else { r[2] };
        let x = q.0 + r1 * r2 + r1 * r3 + r2 * r3;
        if let Some(y) = curve.rhs(x).sqrt() {
            for cand in [(x, y), (x, -y)] {
                if curve.dbl(Some(cand)) == Some(q) && !out.contains(&cand) {
                    out.push(cand);
                }
            }
        }
    }
    out
}

/// Whether `x(q) - e_i` is a square for all three roots (so `q` has halves in `E(F_p)`).
fn halvable<const N: usize, P: MontParams<N>>(roots: &[MontFp<N, P>; 3], x: MontFp<N, P>) -> bool {
    roots.iter().all(|&e| (x - e).legendre() >= 0)
}

/// A halving chain from `q`, up to `limit` steps, taking a halvable half whenever one exists:
/// returns `h` with `[2^depth] h = q` and `depth`. In `E(F_p)[2^inf] = Z/2^a x Z/2^b` the halvable
/// halves of a point all reach the same depth, so the first one is as good as any.
fn deepest_half<const N: usize, P: MontParams<N>>(
    curve: &Curve<MontFp<N, P>>,
    roots: &[MontFp<N, P>; 3],
    q: (MontFp<N, P>, MontFp<N, P>),
    limit: usize,
) -> ((MontFp<N, P>, MontFp<N, P>), usize) {
    let mut cur = q;
    let mut depth = 0;
    while depth < limit && halvable(roots, cur.0) {
        let hs = halves(curve, roots, cur);
        let Some(&first) = hs.first() else { break };
        cur = hs.iter().copied().find(|h| halvable(roots, h.0)).unwrap_or(first);
        depth += 1;
    }
    (cur, depth)
}

/// Try `lambda`: a point of order `2^target` above one of the three 2-torsion points, if any.
pub fn try_lambda<const N: usize, P: MontParams<N>>(lambda: MontFp<N, P>, target: usize) -> Option<Found<N, P>> {
    let one = MontFp::<N, P>::ONE;
    if PrimeField::is_zero(lambda) || lambda == one {
        return None;
    }
    let curve = Curve { a2: -(one + lambda), a4: lambda, a6: MontFp::<N, P>::ZERO };
    let roots = [MontFp::<N, P>::ZERO, one, lambda];
    for &e in &roots {
        let (g, depth) = deepest_half(&curve, &roots, (e, MontFp::<N, P>::ZERO), target - 1);
        if depth + 1 >= target {
            // A coset offset: the first `x = 2, 3, ...` on the curve with `[2^(target+1)] p != O`.
            let mut x = MontFp::<N, P>::from_u64_const(2);
            loop {
                if let Some(y) = curve.rhs(x).sqrt() {
                    let params = EcfftParams { curve, g, p: (x, y), log_order: target };
                    if params.check() {
                        return Some(Found { lambda, params });
                    }
                }
                x = x + one;
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::FpBls381;

    /// A tree's domain read out of a larger one is the domain built for its size.
    #[test]
    fn a_larger_domain_holds_the_smaller_ones() {
        fn check<B: PrimeField + Scalar<Base = B>>(params: EcfftParams<B>) {
            let big = ecfft_domain(&params, 13);
            for m in [1, 6, 12] {
                let (a, b) = (big.smaller(m).unwrap(), ecfft_domain(&params, m));
                assert_eq!((a.log_size, a.tw0.len()), (m, b.tw0.len()));
                for s in 0..m {
                    assert_eq!(a.tw0[s][..], b.tw0[s][..], "m {m} layer {s}");
                    assert_eq!(a.tw1.as_ref().unwrap()[s][..], b.tw1.as_ref().unwrap()[s][..], "m {m} layer {s}");
                }
            }
            // Position `i` holds the `x` of `P' + [bitrev i] g'`, by repeated addition.
            let plan = device_plan(&params, 13);
            let mut curve = params.curve;
            let (mut g, mut p) = (Some(params.g), Some(params.p));
            for order in (14..=params.log_order).rev() {
                let iso = Iso2::new(&curve, curve.dbl_n(g, order - 1).unwrap().0);
                (g, p, curve) = (iso.map(g), iso.map(p), iso.image());
            }
            assert_eq!(plan.offsets[0], p.unwrap());
            for j in 0..1usize << 13 {
                assert_eq!(big.twiddle(0, bitrev(j, 13)), p.unwrap().0, "point {j}");
                p = curve.add(p, g);
            }
        }
        check(MontFp::<4, crate::fields::P25519>::ecfft_params());
        check(MontFp::<4, crate::fields::PSecp256k1>::ecfft_params());
        check(MontFp::<6, crate::fields::PBls381>::ecfft_params());
    }

    /// The distinctness check passes on distinct coordinates (two sharing their first 17 bytes) and
    /// fails on a repeat across the two halves.
    #[test]
    fn domain_distinctness_check_finds_a_repeated_coordinate() {
        let f = |v: u64| FpBls381::from_u64(v);
        let a: Vec<FpBls381> = (0..5000u64).map(|i| f(i << 8)).collect();
        let mut b: Vec<FpBls381> = (0..3000u64).map(|i| f((i << 8) | 1)).collect();
        let mut wide = [0u8; 48];
        wide[20] = 1;
        b.push(FpBls381::read_le(&wide).unwrap());
        assert_distinct(&a, &b);
        b.push(a[4321]);
        assert!(std::panic::catch_unwind(|| assert_distinct(&a, &b)).is_err());
    }
}
