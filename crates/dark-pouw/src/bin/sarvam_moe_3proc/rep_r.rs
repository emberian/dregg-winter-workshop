//! `dark_attention_3proc/rep.rs` over the wire ring `R` (`bonsai27b_full_layer0_3proc/ring.rs`): replicated copies of
//! authenticated values, local products of replicated operands, and the Freivalds check of those products against
//! the authenticated operands. The protocol and its soundness argument are `rep.rs`'s (see its module doc); at
//! `R = Zm` every message carries both planes of each element (`Ring::enc`), every product is computed in each plane
//! with that plane's arithmetic, and the Freivalds test is one zero test per plane under that plane's MAC key, with
//! the same public coins (integers below `p61`, so the same integers in both planes).
//!
//! At `R = Fp61` every function sends exactly `rep.rs`'s messages and returns its values: same stream labels, same
//! draw order (`R::rands` is `Stream::fps` there), same layout (test `rep_r_at_fp61_is_byte_identical_to_rep`).

use super::mpc::ring::{Arith, Aw, Ring};
use super::mpc::Party;
use super::net::*;
use super::rep::{Layout, RepSeeds};

type E<R> = <R as Arith>::E;

/// `F(s_{p,p+1}) - F(s_{p+2,p})` in ring `R`: sums to zero over the custodians ([`RepSeeds::zero`]).
pub fn zero_r<R: Ring>(seeds: &mut RepSeeds, label: &str, len: usize) -> Vec<E<R>> {
    let c = seeds.call;
    seeds.call += 1;
    let (nx, pv) = ((seeds.id + 1) % 3, (seeds.id + 2) % 3);
    R::vsub(&R::rands(&mut Stream::new(&seeds.pair[nx], label, c), len), &R::rands(&mut Stream::new(&seeds.pair[pv], label, c), len))
}

/// Custodian `p`'s replicated copy of a secret matrix: `own = X'_p`, `next = X'_{p+1}`, `sum = own + next`.
pub struct RepR<R: Arith> {
    pub own: Vec<E<R>>,
    pub next: Vec<E<R>>,
    pub sum: Vec<E<R>>,
}

impl<R: Arith> Clone for RepR<R> {
    fn clone(&self) -> Self {
        Self { own: self.own.clone(), next: self.next.clone(), sum: self.sum.clone() }
    }
}

impl<R: Arith> Default for RepR<R> {
    fn default() -> Self {
        Self { own: Vec::new(), next: Vec::new(), sum: Vec::new() }
    }
}

impl<R: Arith> RepR<R> {
    #[allow(dead_code)]
    pub fn extend(&mut self, o: &Self) {
        self.own.extend_from_slice(&o.own);
        self.next.extend_from_slice(&o.next);
        self.sum.extend_from_slice(&o.sum);
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Self {
        Self { own: self.own[r.clone()].to_vec(), next: self.next[r.clone()].to_vec(), sum: self.sum[r].to_vec() }
    }
    /// `m x n` row-major -> `n x m`.
    pub fn transpose(&self, m: usize, n: usize) -> Self {
        Self { own: transpose(&self.own, m, n), next: transpose(&self.next, m, n), sum: transpose(&self.sum, m, n) }
    }
}

pub fn transpose<T: Copy + Default>(x: &[T], m: usize, n: usize) -> Vec<T> {
    assert_eq!(x.len(), m * n);
    let mut y = vec![T::default(); m * n];
    for i in 0..m {
        for j in 0..n {
            y[j * m + i] = x[i * n + j];
        }
    }
    y
}

/// [`super::rep::replicate`] in ring `R`.
pub fn replicate_r<R: Ring>(p: &mut Party, seeds: &mut RepSeeds, x: &Aw<R>, class: &str, delta: u64) -> RepR<R> {
    let (nx, pv) = ((p.id + 1) % 3, (p.id + 2) % 3);
    let own = R::vadd(&x.v, &zero_r::<R>(seeds, "rep/x", x.len()));
    let mut send = own.clone();
    if p.fire(class) {
        send[0] = R::add(send[0], R::from_i128(delta as i128));
    }
    let next = wire_value(R::dec(&p.net.exchange(vec![(pv, R::enc(&send))], &[nx], Traffic::Online).pop().unwrap()));
    assert_eq!(next.len(), x.len(), "replicate: forwarded share has the wrong length");
    let sum = R::vadd(&own, &next);
    RepR { own, next, sum }
}

/// `x a + x2 b` for `x`, `x2` (`m x k`) and `a`, `b` (`k x n`) row-major, in ring `R` ([`super::rep::gemm2_nn`]).
pub fn gemm2_nn_r<R: Arith>(x: &[E<R>], a: &[E<R>], x2: &[E<R>], b: &[E<R>], m: usize, k: usize, n: usize) -> Vec<E<R>> {
    assert!(x.len() == m * k && x2.len() == m * k && a.len() == k * n && b.len() == k * n);
    let rows = dark_pouw::par::par_map(m, |i| {
        let mut acc = vec![R::Acc::default(); n];
        let mut out = vec![R::zero(); n];
        for t in 0..k {
            let (xv, x2v) = (x[i * k + t], x2[i * k + t]);
            let (ar, br) = (&a[t * n..(t + 1) * n], &b[t * n..(t + 1) * n]);
            for j in 0..n {
                acc[j] = R::acc(R::acc(acc[j], xv, ar[j]), x2v, br[j]);
            }
            // two products per step: fold after 16 steps (32 products), as `rep.rs`
            if t % 16 == 15 || t == k - 1 {
                for j in 0..n {
                    out[j] = R::add(out[j], R::fold(acc[j]));
                    acc[j] = R::Acc::default();
                }
            }
        }
        out
    });
    rows.concat()
}

/// [`super::rep::local_product`] in ring `R`. `Layout::Transposed` transposes `Y` first (same values).
#[allow(clippy::too_many_arguments)]
pub fn local_product_r<R: Ring>(p: &mut Party, seeds: &mut RepSeeds, x: &RepR<R>, y: &RepR<R>, layout: Layout, m: usize, k: usize, n: usize, class: &str, delta: u64, at: usize) -> Vec<E<R>> {
    let z = match layout {
        Layout::Rows => gemm2_nn_r::<R>(&x.own, &y.sum, &x.next, &y.own, m, k, n),
        Layout::Transposed => {
            let (ys, yo) = (transpose(&y.sum, n, k), transpose(&y.own, n, k));
            gemm2_nn_r::<R>(&x.own, &ys, &x.next, &yo, m, k, n)
        }
    };
    let mut z = R::vadd(&z, &zero_r::<R>(seeds, "rep/z", m * n));
    if p.fire(class) {
        z[at] = R::add(z[at], R::from_i128(delta as i128));
    }
    z
}

/// `s^T M` for `M` (`t x k`) in ring `R`.
pub fn vec_mat_r<R: Arith>(s: &[E<R>], m: &[E<R>], t: usize, k: usize) -> Vec<E<R>> {
    let mut acc = vec![R::Acc::default(); k];
    let mut out = vec![R::zero(); k];
    for i in 0..t {
        for c in 0..k {
            acc[c] = R::acc(acc[c], s[i], m[i * k + c]);
        }
        if i % 32 == 31 || i == t - 1 {
            for c in 0..k {
                out[c] = R::add(out[c], R::fold(acc[c]));
                acc[c] = R::Acc::default();
            }
        }
    }
    out
}

/// `M r` for `M` (`t x k`) in ring `R`.
pub fn mat_vec_r<R: Arith>(m: &[E<R>], r: &[E<R>], t: usize, k: usize) -> Vec<E<R>> {
    (0..t).map(|i| dot_r::<R>(&m[i * k..(i + 1) * k], r)).collect()
}

pub fn dot_r<R: Arith>(a: &[E<R>], b: &[E<R>]) -> E<R> {
    let mut res = R::zero();
    for c0 in (0..a.len()).step_by(32) {
        let acc = (c0..(c0 + 32).min(a.len())).fold(R::Acc::default(), |acc, c| R::acc(acc, a[c], b[c]));
        res = R::add(res, R::fold(acc));
    }
    res
}

/// The public coins as ring elements (integers below `p61`, the same integer in every plane).
pub fn coins_r<R: Arith>(c: &[u64]) -> Vec<E<R>> {
    c.iter().map(|&v| R::from_i128(v as i128)).collect()
}

/// One product `Z = X Y` to check, with `X` (`m x k`) and `Y` the authenticated operands.
pub struct ItemR<'a, R: Ring> {
    pub x: &'a Aw<R>,
    pub y: &'a Aw<R>,
    pub layout: Layout,
    pub z: Aw<R>,
    pub m: usize,
    pub k: usize,
    pub n: usize,
}

/// [`super::rep::ProdCheck`] in ring `R`.
pub struct ProdCheckR<'a, R: Ring> {
    coin: ([u8; 32], [[u8; 32]; 3]),
    pub items: Vec<ItemR<'a, R>>,
}

impl<'a, R: Ring> ProdCheckR<'a, R> {
    pub fn new(p: &mut Party, label: &str) -> Self {
        Self { coin: p.coin_commit(label), items: Vec::new() }
    }

    /// [`super::rep::ProdCheck::verify`] in ring `R`: a wrong `Z_j` in either plane survives that plane's zero test with
    /// probability at most `2 / p` over the coin.
    pub fn verify(self, p: &mut Party) -> usize {
        let n_coin: usize = self.items.iter().map(|it| it.m + it.n).sum();
        let coin = coins_r::<R>(&p.coin_reveal(self.coin, n_coin));
        if !p.checks.freivalds || self.items.is_empty() {
            p.flush();
            return 0;
        }
        let mut u = Aw::<R>::default();
        let mut wr = Aw::<R>::default();
        let mut zs = Aw::<R>::zeros(1);
        let mut off = 0;
        for it in &self.items {
            let (m, k, n) = (it.m, it.k, it.n);
            assert_eq!(it.x.len(), m * k, "check: X is not m x k");
            assert_eq!(it.y.len(), k * n, "check: Y is not k x n");
            assert_eq!(it.z.len(), m * n, "check: Z is not m x n");
            let (s, r) = (&coin[off..off + m], &coin[off + m..off + m + n]);
            off += m + n;
            u.v.extend(vec_mat_r::<R>(s, &it.x.v, m, k));
            u.m.extend(vec_mat_r::<R>(s, &it.x.m, m, k));
            match it.layout {
                Layout::Rows => {
                    wr.v.extend(mat_vec_r::<R>(&it.y.v, r, k, n));
                    wr.m.extend(mat_vec_r::<R>(&it.y.m, r, k, n));
                }
                Layout::Transposed => {
                    wr.v.extend(vec_mat_r::<R>(r, &it.y.v, n, k));
                    wr.m.extend(vec_mat_r::<R>(r, &it.y.m, n, k));
                }
            }
            zs.v[0] = R::add(zs.v[0], dot_r::<R>(s, &mat_vec_r::<R>(&it.z.v, r, m, n)));
            zs.m[0] = R::add(zs.m[0], dot_r::<R>(s, &mat_vec_r::<R>(&it.z.m, r, m, n)));
        }
        const DEALER: usize = 0;
        let ktot = u.len();
        let u = p.to_pair_r(&u, DEALER);
        let wr = p.to_pair_r(&wr, DEALER);
        let dotp = p.matmul_pair_r(DEALER, &[u], &[wr], 1, ktot, 1, false).pop().unwrap();
        p.zero_test_r(&dotp.sub(&zs));
        p.flush();
        self.items.len()
    }
}
