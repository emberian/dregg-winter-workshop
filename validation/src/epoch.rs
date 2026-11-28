use crate::*;
use std::io;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Ext(pub [u64; 5]);
impl Ext {
    pub fn random(r: &mut Entropy) -> Self {
        Self(std::array::from_fn(|_| r.field()))
    }
    pub fn plus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| add(self.0[i], b.0[i])))
    }
    pub fn minus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| sub(self.0[i], b.0[i])))
    }
    pub fn scale(self, v: u64) -> Self {
        Self(self.0.map(|a| mul(a, v)))
    }
    pub fn times(self, b: Self) -> Self {
        let mut c = [0u128; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += (self.0[i] as u128) * (b.0[j] as u128);
            }
        }
        let mut r = c.map(reduce_p61_u128);
        for k in (5..9).rev() {
            r[k - 4] = add(r[k - 4], r[k]);
            r[k - 5] = add(r[k - 5], mul(5, r[k]));
        }
        Self([r[0], r[1], r[2], r[3], r[4]])
    }
    pub fn base(v: u64) -> Self {
        Self([v, 0, 0, 0, 0])
    }
}

pub struct ProductSum {
    pub f: Vec<Ext>,
    pub g: Vec<Ext>,
}
impl ProductSum {
    pub fn range(opening: &[u64]) -> Self {
        let n = (opening.len() * 27).next_power_of_two();
        let mut f = vec![Ext::default(); n];
        let mut g = f.clone();
        for (i, &x) in opening.iter().enumerate() {
            for j in 0..27 {
                f[27 * i + j] = Ext::base((x >> j) & 1);
                g[27 * i + j] = Ext::base(1 << j);
            }
        }
        Self { f, g }
    }
    pub fn remaining(&self) -> usize {
        self.f.len()
    }
    pub fn polynomial(&self) -> [Ext; 3] {
        let mut s = [Ext::default(); 3];
        for (a, b) in self.f.as_chunks::<2>().0.iter().zip(self.g.as_chunks::<2>().0) {
            s[0] = s[0].plus(a[0].times(b[0]));
            s[1] = s[1].plus(a[1].times(b[1]));
            s[2] = s[2].plus(
                a[1].plus(a[1])
                    .minus(a[0])
                    .times(b[1].plus(b[1]).minus(b[0])),
            );
        }
        s
    }
    pub fn fold(&mut self, r: Ext) {
        for v in [&mut self.f, &mut self.g] {
            let half = v.len() / 2;
            for i in 0..half {
                v[i] = v[2 * i].plus(r.times(v[2 * i + 1].minus(v[2 * i])));
            }
            v.truncate(half);
        }
    }
    pub fn terminal(&self) -> Ext {
        assert_eq!(self.remaining(), 1);
        self.f[0].times(self.g[0])
    }
}

pub fn check_round(claim: Ext, p: [Ext; 3], r: Ext) -> io::Result<Ext> {
    ensure(p[0].plus(p[1]) == claim, "range sumcheck rejected")?;
    let second = p[2].minus(p[1].plus(p[1])).plus(p[0]).scale(P.div_ceil(2));
    Ok(p[0].plus(r.times(p[1].minus(p[0]).plus(r.minus(Ext::base(1)).times(second)))))
}

pub fn range_claim(values: &[u64]) -> io::Result<Ext> {
    let sum: u128 = values.iter().map(|&x| x as u128).sum();
    ensure(sum < P as u128, "opening sum outside field")?;
    Ok(Ext::base(sum as u64))
}

fn dot(weights: &[Ext], values: &[u64]) -> Ext {
    assert_eq!(weights.len(), values.len());
    weights
        .iter()
        .zip(values)
        .fold(Ext::default(), |s, (&w, &v)| s.plus(w.scale(v)))
}

/// Reverse-time rank-1 adjoint factors checking BOTH `p_s = S^{(s)} k_s` (weighted by `mu[s]`)
/// and `y_s = S^{(s+1)} q_s` (weighted by `gamma[s]`), where `S^{(s+1)} = S^{(s)} + u_s k_s^T`.
/// Notice `g[s] = <w, u_s>` is strictly linear in `u_s`, so when `u_s = sum_{c=0}^2 u_{s,c}` is
/// secret-shared across 3 custodians, each custodian computes `(f, g_c)` locally with zero
/// cleartext `u_s` exposure!
pub fn adjoint_factors(
    keys: &[u64],
    updates: &[u64],
    queries: &[u64],
    r: &[Ext],
    w: &[Ext],
    gamma: &[Ext],
    mu: &[Ext],
) -> (ProductSum, Vec<Ext>) {
    let d = r.len();
    let t = gamma.len();
    assert!(
        d > 0
            && t > 0
            && w.len() == d
            && mu.len() == t
            && [keys, updates, queries].iter().all(|v| v.len() == d * t)
    );
    let mut f = vec![Ext::default(); t.next_power_of_two()];
    let mut g = f.clone();
    let mut a = r.to_vec();
    for s in (0..t).rev() {
        let range = s * d..(s + 1) * d;
        for (v, &q) in a.iter_mut().zip(&queries[range.clone()]) {
            *v = v.plus(gamma[s].scale(q));
        }
        f[s] = dot(&a, &keys[range.clone()]);
        g[s] = dot(w, &updates[range.clone()]);
        for (v, &k) in a.iter_mut().zip(&keys[range]) {
            *v = v.plus(mu[s].scale(k));
        }
    }
    (ProductSum { f, g }, a)
}

#[allow(clippy::too_many_arguments)]
pub fn adjoint_claim(
    initial: &[u64],
    end: &[u64],
    p_reads: &[u64],
    y_reads: &[u64],
    r: &[Ext],
    w: &[Ext],
    gamma: &[Ext],
    mu: &[Ext],
    a: &[Ext],
) -> Ext {
    let d = r.len();
    assert!(
        initial.len() == d * d
            && end.len() == d * d
            && p_reads.len() == d * mu.len()
            && y_reads.len() == d * gamma.len()
    );
    let mut total = Ext::default();
    for (i, &w_i) in w.iter().enumerate() {
        let row = i * d..(i + 1) * d;
        let delta = dot(r, &end[row.clone()]).minus(dot(a, &initial[row]));
        total = total.plus(w_i.times(delta));
    }
    for (y, &weight) in y_reads.chunks_exact(d).zip(gamma) {
        total = total.plus(weight.times(dot(w, y)));
    }
    for (p, &weight) in p_reads.chunks_exact(d).zip(mu) {
        total = total.plus(weight.times(dot(w, p)));
    }
    total
}

pub struct Trace {
    pub d: usize,
    pub start: Vec<u64>,
    pub end: Vec<u64>,
    pub k: Vec<u64>,
    pub v: Vec<u64>,
    pub p: Vec<u64>,
    pub u: Vec<u64>,
    pub q: Vec<u64>,
    pub y: Vec<u64>,
}
impl Trace {
    pub fn fixture(d: usize, t: usize, head: usize) -> Self {
        let mut seed = 1 + head as u64;
        let mut entries = |n: usize, mask: u64| {
            (0..n)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    1 + ((seed >> 60) & mask)
                })
                .collect::<Vec<_>>()
        };
        let start = entries(d * d, 7);
        let (k, u, q) = (entries(t * d, 3), entries(t * d, 3), entries(t * d, 3));
        let mut end = start.clone();
        let mut p = Vec::with_capacity(d * t);
        let mut v = Vec::with_capacity(d * t);
        let mut y = Vec::with_capacity(d * t);
        for s in 0..t {
            for i in 0..d {
                let row = &mut end[i * d..(i + 1) * d];
                let mut pre_dot = 0u64;
                for (&rj, &kj) in row.iter().zip(&k[s * d..(s + 1) * d]) {
                    pre_dot += rj * kj;
                }
                let ui = u[s * d + i];
                p.push(pre_dot);
                v.push(pre_dot + ui);
                let mut post_dot = 0u64;
                for (j, rj) in row.iter_mut().enumerate() {
                    *rj += ui * k[s * d + j];
                    post_dot += *rj * q[s * d + j];
                }
                y.push(post_dot);
            }
        }
        assert!((8 + 16 * t as u128) * 4 * (d as u128) < P as u128);
        Self {
            d,
            start,
            end,
            k,
            v,
            p,
            u,
            q,
            y,
        }
    }

    pub fn advance_epoch(&mut self) {
        let d = self.d;
        let t = self.u.len() / d;
        self.start = self.end.clone();
        self.p.clear();
        self.v.clear();
        self.y.clear();
        for s in 0..t {
            for i in 0..d {
                let row = &mut self.end[i * d..(i + 1) * d];
                let mut pre_dot = 0u64;
                for (&rj, &kj) in row.iter().zip(&self.k[s * d..(s + 1) * d]) {
                    pre_dot += rj * kj;
                }
                let ui = self.u[s * d + i];
                self.p.push(pre_dot);
                self.v.push(pre_dot + ui);
                let mut post_dot = 0u64;
                for (j, rj) in row.iter_mut().enumerate() {
                    *rj += ui * self.k[s * d + j];
                    post_dot += *rj * self.q[s * d + j];
                }
                self.y.push(post_dot);
            }
        }
    }

    pub fn full_witness(&self) -> Vec<u8> {
        let d = self.d;
        let mut s = self.start.clone();
        let mut out = Vec::with_capacity(8 * d * self.u.len());
        for (k, u) in self.k.chunks_exact(d).zip(self.u.chunks_exact(d)) {
            for (row, &uv) in s.chunks_exact_mut(d).zip(u) {
                for (x, &key) in row.iter_mut().zip(k) {
                    *x = add(*x, mul(uv, key));
                    out.extend_from_slice(&x.to_le_bytes());
                }
            }
        }
        out
    }

    pub fn verify_full(&self, witness: &[u8]) -> bool {
        let d = self.d;
        if witness.len() != 8 * d * self.u.len() {
            return false;
        }
        let mut s = self.start.clone();
        let mut words = witness
            .as_chunks::<8>()
            .0
            .iter()
            .map(|&b| u64::from_le_bytes(b));
        for step in 0..self.u.len() / d {
            for i in 0..d {
                let mut p_acc = 0;
                for j in 0..d {
                    p_acc = add(p_acc, mul(s[i * d + j], self.k[step * d + j]));
                }
                if p_acc != self.p[step * d + i]
                    || self.u[step * d + i] != sub(self.v[step * d + i], p_acc)
                {
                    return false;
                }
                let mut y = 0;
                for j in 0..d {
                    let v = words.next().unwrap();
                    let idx = i * d + j;
                    if v != add(s[idx], mul(self.u[step * d + i], self.k[step * d + j])) {
                        return false;
                    }
                    s[idx] = v;
                    y = add(y, mul(v, self.q[step * d + j]));
                }
                if y != self.y[step * d + i] {
                    return false;
                }
            }
        }
        s == self.end
    }
}
