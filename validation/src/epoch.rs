use crate::*;
use std::io;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Ext(pub [u64; 5]);
impl Ext {
    pub fn random(r: &mut Entropy) -> Self {
        Self(std::array::from_fn(|_| r.field()))
    }
    fn plus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| add(self.0[i], b.0[i])))
    }
    fn minus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| sub(self.0[i], b.0[i])))
    }
    fn scale(self, v: u64) -> Self {
        Self(self.0.map(|a| mul(a, v)))
    }
    fn times(self, b: Self) -> Self {
        let mut c = [0; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] = add(c[i + j], mul(self.0[i], b.0[j]));
            }
        }
        for k in (5..9).rev() {
            c[k - 4] = add(c[k - 4], c[k]);
            c[k - 5] = add(c[k - 5], mul(5, c[k]));
        }
        Self(c[..5].try_into().unwrap())
    }
    fn base(v: u64) -> Self {
        Self([v, 0, 0, 0, 0])
    }
}
pub struct ProductSum {
    f: Vec<Ext>,
    g: Vec<Ext>,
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
        for (a, b) in self.f.chunks_exact(2).zip(self.g.chunks_exact(2)) {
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
            for i in 0..v.len() / 2 {
                v[i] = v[2 * i].plus(r.times(v[2 * i + 1].minus(v[2 * i])));
            }
            v.truncate(v.len() / 2);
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
// The time-indexed summands are <k_t,a_t> * <w,u_t> with
// a_t = r + sum_{j>=t} gamma_j q_j. Zero-pad the time domain for sumcheck.
pub fn adjoint_factors(
    keys: &[u64],
    updates: &[u64],
    queries: &[u64],
    r: &[Ext],
    w: &[Ext],
    gamma: &[Ext],
) -> (ProductSum, Vec<Ext>) {
    let d = r.len();
    let t = gamma.len();
    assert!(
        d > 0 && t > 0 && w.len() == d && [keys, updates, queries].iter().all(|v| v.len() == d * t)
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
        g[s] = dot(w, &updates[range]);
    }
    (ProductSum { f, g }, a)
}
pub fn adjoint_claim(
    initial: &[u64],
    end: &[u64],
    reads: &[u64],
    r: &[Ext],
    w: &[Ext],
    gamma: &[Ext],
    a: &[Ext],
) -> Ext {
    let d = r.len();
    assert!(initial.len() == d * d && end.len() == d * d && reads.len() == d * gamma.len());
    let mut total = Ext::default();
    for i in 0..d {
        let row = i * d..(i + 1) * d;
        let delta = dot(r, &end[row.clone()]).minus(dot(a, &initial[row]));
        total = total.plus(w[i].times(delta));
    }
    for (y, &weight) in reads.chunks_exact(d).zip(gamma) {
        total = total.plus(weight.times(dot(w, y)));
    }
    total
}
pub struct Trace {
    pub d: usize,
    pub start: Vec<u64>,
    pub end: Vec<u64>,
    pub k: Vec<u64>,
    pub u: Vec<u64>,
    pub q: Vec<u64>,
    pub y: Vec<u64>,
}
impl Trace {
    pub fn fixture(d: usize, t: usize, head: usize) -> Self {
        let mut seed = 1 + head as u64;
        let mut entries = |n: usize| {
            (0..n)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    1 + (seed >> 60)
                })
                .collect::<Vec<_>>()
        };
        let start = entries(d * d);
        let (k, u, q) = (entries(t * d), entries(t * d), entries(t * d));
        let mut end = start.clone();
        let mut y = Vec::with_capacity(d * t);
        for s in 0..t {
            for i in 0..d {
                let row = &mut end[i * d..(i + 1) * d];
                let mut dot = 0;
                for j in 0..d {
                    row[j] += u[s * d + i] * k[s * d + j];
                    dot += row[j] * q[s * d + j];
                }
                y.push(dot);
            }
        }
        // Positive fixture bounds make the integer generation identical to F_p.
        assert!((16 + 256 * t as u128) * 16 * (d as u128) < P as u128);
        Self {
            d,
            start,
            end,
            k,
            u,
            q,
            y,
        }
    }
    pub fn full_witness(&self) -> Vec<u8> {
        let d = self.d;
        let mut s = self.start.clone();
        let mut out = Vec::with_capacity(8 * d * self.u.len());
        for (k, u) in self.k.chunks_exact(d).zip(self.u.chunks_exact(d)) {
            for (row, &v) in s.chunks_exact_mut(d).zip(u) {
                for (x, &key) in row.iter_mut().zip(k) {
                    *x = add(*x, mul(v, key));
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
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()));
        for step in 0..self.u.len() / d {
            for i in 0..d {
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
