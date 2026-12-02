//! Replicated copies of authenticated values, local products of replicated operands, and the Freivalds check of
//! those products against the authenticated operands.
//!
//! A custodian holds every secret twice: the authenticated additive share (`Au`) and a 2-of-3 replicated copy
//! (`Rep`) made by [`replicate`]. Products of two replicated operands are local (each custodian's three cross terms,
//! the nine terms `x'_i y'_j` once each over the custodians), then authenticated by one `auth3`. A corrupt custodian
//! can forward a wrong copy or authenticate a wrong local product; [`ProdCheck`] catches both by testing
//! `s^T Z r = (s^T X) (Y r)` with `X`, `Y` the *authenticated* operands, so the replicated copies never enter the
//! check (they are made by the custodians, and an honest receiver's copy of a forged share would pass any check
//! that trusted it).

use super::mpc::{Au, Party};
use super::net::*;
use dark_nonlin::field61::{fp61_add, fp61_reduce128, fp61_sub};

pub fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_add(x, y)).collect()
}

pub fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_sub(x, y)).collect()
}

/// Pair seeds for the zero sharings of this module (exchanged at setup, separate from the `Party`'s own).
pub struct RepSeeds {
    pub id: usize,
    pub pair: [[u8; 32]; 3],
    pub call: u64,
}

impl RepSeeds {
    /// `F(s_{p,p+1}) - F(s_{p+2,p})`: sums to zero over the custodians.
    pub fn zero(&mut self, label: &str, len: usize) -> Vec<u64> {
        let c = self.call;
        self.call += 1;
        let (nx, pv) = ((self.id + 1) % 3, (self.id + 2) % 3);
        vsub(&Stream::new(&self.pair[nx], label, c).fps(len), &Stream::new(&self.pair[pv], label, c).fps(len))
    }
}

/// Custodian `p`'s replicated copy of a secret matrix: `own = X'_p`, `next = X'_{p+1}`, `sum = own + next`.
#[derive(Clone, Default)]
pub struct Rep {
    pub own: Vec<u64>,
    pub next: Vec<u64>,
    pub sum: Vec<u64>,
}

impl Rep {
    pub fn extend(&mut self, o: &Rep) {
        self.own.extend_from_slice(&o.own);
        self.next.extend_from_slice(&o.next);
        self.sum.extend_from_slice(&o.sum);
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Rep {
        Rep { own: self.own[r.clone()].to_vec(), next: self.next[r.clone()].to_vec(), sum: self.sum[r].to_vec() }
    }
    /// `m x n` row-major -> `n x m`.
    pub fn transpose(&self, m: usize, n: usize) -> Rep {
        Rep { own: transpose(&self.own, m, n), next: transpose(&self.next, m, n), sum: transpose(&self.sum, m, n) }
    }
}

pub fn transpose(x: &[u64], m: usize, n: usize) -> Vec<u64> {
    assert_eq!(x.len(), m * n);
    let mut y = vec![0u64; m * n];
    for i in 0..m {
        for j in 0..n {
            y[j * m + i] = x[i * n + j];
        }
    }
    y
}

/// Re-randomize this custodian's value share with a zero sharing and send it to `p - 1` (one message of `len`
/// elements); receive `X'_{p+1}` from `p + 1`. `class` names the suite's deviation that forwards a wrong copy, adding
/// `delta` to its first element.
pub fn replicate(p: &mut Party, seeds: &mut RepSeeds, x: &Au, class: &str, delta: u64) -> Rep {
    let (nx, pv) = ((p.id + 1) % 3, (p.id + 2) % 3);
    let own = vadd(&x.v, &seeds.zero("rep/x", x.len()));
    let mut send = own.clone();
    if p.fire(class) {
        send[0] = fp61_add(send[0], delta);
    }
    let next = wire_value(dec_u64(&p.net.exchange(vec![(pv, enc_u64(&send))], &[nx], Traffic::Online).pop().unwrap()));
    assert_eq!(next.len(), x.len(), "replicate: forwarded share has the wrong length");
    let sum = vadd(&own, &next);
    Rep { own, next, sum }
}

/// `x a + x2 b` for `x`, `x2` (`m x k`) and `a`, `b` (`k x n`) row-major, over `Fp61`.
pub fn gemm2_nn(x: &[u64], a: &[u64], x2: &[u64], b: &[u64], m: usize, k: usize, n: usize) -> Vec<u64> {
    assert!(x.len() == m * k && x2.len() == m * k && a.len() == k * n && b.len() == k * n);
    let rows = dark_pouw::par::par_map(m, |i| {
        let mut acc = vec![0u128; n];
        let mut out = vec![0u64; n];
        for t in 0..k {
            let (xv, x2v) = (x[i * k + t] as u128, x2[i * k + t] as u128);
            let (ar, br) = (&a[t * n..(t + 1) * n], &b[t * n..(t + 1) * n]);
            for j in 0..n {
                acc[j] += xv * ar[j] as u128 + x2v * br[j] as u128;
            }
            if t % 16 == 15 || t == k - 1 {
                for j in 0..n {
                    out[j] = fp61_add(out[j], fp61_reduce128(acc[j]));
                    acc[j] = 0;
                }
            }
        }
        out
    });
    rows.concat()
}

/// How a product's right operand is stored.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    /// `Y` is `k x n` row-major.
    Rows,
    /// `Y = G^T` with `G` stored `n x k` row-major (a key cache multiplied as `q K^T`).
    Transposed,
}

/// This custodian's share of `X Y` from replicated `X` (`m x k`) and `Y` (layout as given), plus a zero sharing:
/// `x'_p (y'_p + y'_{p+1}) + x'_{p+1} y'_p`. `class` names the suite's deviation that adds `delta` to entry `at`
/// before authentication.
#[allow(clippy::too_many_arguments)]
pub fn local_product(p: &mut Party, seeds: &mut RepSeeds, x: &Rep, y: &Rep, layout: Layout, m: usize, k: usize, n: usize, class: &str, delta: u64, at: usize) -> Vec<u64> {
    let z = match layout {
        Layout::Rows => gemm2_nn(&x.own, &y.sum, &x.next, &y.own, m, k, n),
        Layout::Transposed => super::mpc::rss::gemm2_nt(&x.own, &y.sum, &x.next, &y.own, m, k, n),
    };
    let mut z = vadd(&z, &seeds.zero("rep/z", m * n));
    if p.fire(class) {
        z[at] = fp61_add(z[at], delta);
    }
    z
}

/// `s^T M` for `M` (`t x k`).
pub fn vec_mat(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
    let mut acc = vec![0u128; k];
    let mut out = vec![0u64; k];
    for i in 0..t {
        let si = s[i] as u128;
        for c in 0..k {
            acc[c] += si * m[i * k + c] as u128;
        }
        if i % 32 == 31 || i == t - 1 {
            for c in 0..k {
                out[c] = fp61_add(out[c], fp61_reduce128(acc[c]));
                acc[c] = 0;
            }
        }
    }
    out
}

/// `M r` for `M` (`t x k`).
pub fn mat_vec(m: &[u64], r: &[u64], t: usize, k: usize) -> Vec<u64> {
    (0..t)
        .map(|i| {
            let mut res = 0u64;
            for c0 in (0..k).step_by(32) {
                let acc: u128 = (c0..(c0 + 32).min(k)).map(|c| m[i * k + c] as u128 * r[c] as u128).sum();
                res = fp61_add(res, fp61_reduce128(acc));
            }
            res
        })
        .collect()
}

pub fn dot(a: &[u64], b: &[u64]) -> u64 {
    let mut res = 0u64;
    for c0 in (0..a.len()).step_by(32) {
        let acc: u128 = (c0..(c0 + 32).min(a.len())).map(|c| a[c] as u128 * b[c] as u128).sum();
        res = fp61_add(res, fp61_reduce128(acc));
    }
    res
}

/// One product `Z = X Y` to check, with `X` (`m x k`) and `Y` the authenticated operands.
pub struct Item<'a> {
    pub x: &'a Au,
    pub y: &'a Au,
    pub layout: Layout,
    pub z: Au,
    pub m: usize,
    pub k: usize,
    pub n: usize,
}

/// Products checked together by one Freivalds test. The coin is committed at [`ProdCheck::new`], so create the
/// check before the first product it covers.
pub struct ProdCheck<'a> {
    coin: ([u8; 32], [[u8; 32]; 3]),
    pub items: Vec<Item<'a>>,
}

impl<'a> ProdCheck<'a> {
    pub fn new(p: &mut Party, label: &str) -> Self {
        Self { coin: p.coin_commit(label), items: Vec::new() }
    }

    /// Reveal the coin and zero-test `sum_j s_j^T Z_j r_j - (s_j^T X_j) . (Y_j r_j)` (one Beaver inner product of the
    /// concatenated `k_j`-vectors with dealer 0, one zero test), then flush the MAC checks. A wrong `Z_j` survives
    /// with probability at most `2 / p61` over the coin. Returns the number of products checked (`0` under
    /// `--weaken freivalds`).
    pub fn verify(self, p: &mut Party) -> usize {
        let n_coin: usize = self.items.iter().map(|it| it.m + it.n).sum();
        let coin = p.coin_reveal(self.coin, n_coin);
        if !p.checks.freivalds || self.items.is_empty() {
            p.flush();
            return 0;
        }
        let mut u = Au { v: Vec::new(), m: Vec::new() };
        let mut wr = Au { v: Vec::new(), m: Vec::new() };
        let mut zs = Au::zeros(1);
        let mut off = 0;
        for it in &self.items {
            let (m, k, n) = (it.m, it.k, it.n);
            assert_eq!(it.x.len(), m * k, "check: X is not m x k");
            assert_eq!(it.y.len(), k * n, "check: Y is not k x n");
            assert_eq!(it.z.len(), m * n, "check: Z is not m x n");
            let (s, r) = (&coin[off..off + m], &coin[off + m..off + m + n]);
            off += m + n;
            u.v.extend(vec_mat(s, &it.x.v, m, k));
            u.m.extend(vec_mat(s, &it.x.m, m, k));
            match it.layout {
                Layout::Rows => {
                    wr.v.extend(mat_vec(&it.y.v, r, k, n));
                    wr.m.extend(mat_vec(&it.y.m, r, k, n));
                }
                Layout::Transposed => {
                    wr.v.extend(vec_mat(r, &it.y.v, n, k));
                    wr.m.extend(vec_mat(r, &it.y.m, n, k));
                }
            }
            zs.v[0] = fp61_add(zs.v[0], dot(s, &mat_vec(&it.z.v, r, m, n)));
            zs.m[0] = fp61_add(zs.m[0], dot(s, &mat_vec(&it.z.m, r, m, n)));
        }
        const DEALER: usize = 0;
        let ktot = u.len();
        let u = p.to_pair(&u, DEALER);
        let wr = p.to_pair(&wr, DEALER);
        let dotp = p.matmul_pair(DEALER, &[u], &[wr], 1, ktot, 1, false).pop().unwrap();
        // the dealer's output share is zero, so the 3-way `zs` is subtracted under the original sharing
        let diff = Au { v: vsub(&dotp.v, &zs.v), m: vsub(&dotp.m, &zs.m) };
        p.zero_test(&diff);
        p.flush();
        self.items.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `replicate` on a value pair-held by custodians 1 and 2 (custodian 0 holds zero, as after a pair primitive):
    /// custodian 1 receives `X'_2` and holds its own share and the seed it shares with 2, which together do not give
    /// the value; the forwarded copies still sum to it. Dropping the zero sharing would make `x_1 + X'_2 = X`.
    #[test]
    fn replicated_copy_of_a_pair_held_value_does_not_give_it_to_the_receiver() {
        const X: u64 = 123_456_789;
        let r = 987_654_321u64;
        let dir = std::env::temp_dir().join(format!("rep-hand-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 21; 32]);
                    let kvpair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 41; 32]);
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 70; 32]);
                    let mut seeds = RepSeeds { id, pair: kvpair, call: 0 };
                    let share = match id {
                        1 => r,
                        2 => fp61_sub(X, r),
                        _ => 0,
                    };
                    let x = Au { v: vec![share], m: vec![0] };
                    let rep = replicate(&mut p, &mut seeds, &x, "none", 0);
                    // Custodian 1's readings: own raw share plus the received copy, with and without the term of the
                    // copy's zero sharing it can expand (the seed of the pair {1, 2}).
                    let readings = (id == 1).then(|| {
                        let plain = fp61_add(r, rep.next[0]);
                        [plain, fp61_add(plain, Stream::new(&kvpair[2], "rep/x", 0).fps(1)[0])]
                    });
                    (rep.own[0], readings)
                })
            })
            .collect();
        let per: Vec<(u64, Option<[u64; 2]>)> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(fp61_add(fp61_add(per[0].0, per[1].0), per[2].0), X, "the re-randomized copies still sum to the value");
        assert!(!per[1].1.unwrap().contains(&X), "custodian 1 reads the value off its share and the forwarded copy");
    }
}
