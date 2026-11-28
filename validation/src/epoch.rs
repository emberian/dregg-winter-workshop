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

#[derive(Clone)]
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

/// Owner-chosen inputs of one epoch: per step `k_s`, `v_s`, `q_s` (`t * d` words each).
pub struct Workload {
    pub d: usize,
    pub k: Vec<u64>,
    pub v: Vec<u64>,
    pub q: Vec<u64>,
}

fn small_entries(seed: &mut u64, n: usize, mask: u64) -> Vec<u64> {
    (0..n)
        .map(|_| {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            1 + ((*seed >> 60) & mask)
        })
        .collect()
}

/// Initial `d x d` state with entries in `[1, 8]`.
pub fn small_state(d: usize, seed: u64) -> Vec<u64> {
    small_entries(&mut seed.clone(), d * d, 7)
}

impl Workload {
    /// Delta-rule inputs with `k, q in [1, 4]^d` and target residual `u in [1, 4]^d`:
    /// `v_s = S^{(s)} k_s + u_s`, predicted from the owner's clear copy of `start`.
    pub fn delta_rule(start: &[u64], d: usize, t: usize, seed: u64) -> Self {
        let mut seed = seed;
        let k = small_entries(&mut seed, t * d, 3);
        let u = small_entries(&mut seed, t * d, 3);
        let q = small_entries(&mut seed, t * d, 3);
        let mut w = Self { d, k, v: u.clone(), q };
        let mut s = start.to_vec();
        for step in 0..t {
            let kk = &w.k[step * d..(step + 1) * d];
            for i in 0..d {
                let p = dot_p61(&s[i * d..(i + 1) * d], kk);
                w.v[step * d + i] = add(p, u[step * d + i]);
                for j in 0..d {
                    s[i * d + j] = add(s[i * d + j], mul(u[step * d + i], kk[j]));
                }
            }
        }
        w
    }

    pub fn steps(&self) -> usize {
        self.k.len() / self.d
    }
}

/// One epoch of the delta-rule recurrence `p_s = S k_s`, `u_s = v_s - p_s`,
/// `S <- S + u_s k_s^T`, `y_s = S q_s` over `F_p61`.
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
    /// Clear reference execution of `w` from `start`.
    pub fn execute(start: &[u64], w: &Workload) -> Self {
        let d = w.d;
        let t = w.steps();
        assert!(start.len() == d * d && [&w.v, &w.q].iter().all(|x| x.len() == t * d));
        let mut s = start.to_vec();
        let mut p = Vec::with_capacity(t * d);
        let mut u = Vec::with_capacity(t * d);
        let mut y = Vec::with_capacity(t * d);
        for step in 0..t {
            let r = step * d..(step + 1) * d;
            for i in 0..d {
                let row = &mut s[i * d..(i + 1) * d];
                let pi = dot_p61(row, &w.k[r.clone()]);
                let ui = sub(w.v[step * d + i], pi);
                for (x, &kj) in row.iter_mut().zip(&w.k[r.clone()]) {
                    *x = add(*x, mul(ui, kj));
                }
                p.push(pi);
                u.push(ui);
                y.push(dot_p61(row, &w.q[r.clone()]));
            }
        }
        Self { d, start: start.to_vec(), end: s, k: w.k.clone(), v: w.v.clone(), p, u, q: w.q.clone(), y }
    }

    /// The trace an execution of `w` from `start` reported: the readouts `p`, `y` as opened,
    /// `u = v - p` as the custodians applied it, and `end` the state those updates produce.
    pub fn executed(start: &[u64], w: &Workload, p: &[u64], y: &[u64]) -> Self {
        let d = w.d;
        let t = w.steps();
        assert!(start.len() == d * d && p.len() == t * d && y.len() == t * d && w.v.len() == t * d);
        let u: Vec<u64> = w.v.iter().zip(p).map(|(&v, &p)| sub(v, p)).collect();
        let mut s = start.to_vec();
        for step in 0..t {
            for i in 0..d {
                let ui = u[step * d + i];
                for (x, &kj) in s[i * d..(i + 1) * d].iter_mut().zip(&w.k[step * d..(step + 1) * d]) {
                    *x = add(*x, mul(ui, kj));
                }
            }
        }
        Self { d, start: start.to_vec(), end: s, k: w.k.clone(), v: w.v.clone(), p: p.to_vec(), u, q: w.q.clone(), y: y.to_vec() }
    }

    pub fn workload(&self) -> Workload {
        Workload { d: self.d, k: self.k.clone(), v: self.v.clone(), q: self.q.clone() }
    }

    /// Adaptive lie at readout `idx`: `p_idx + 1`, with `u`, every later `p`, `y` and `end`
    /// recomputed consistently from the forged value.
    pub fn forge_p(&self, idx: usize) -> Self {
        let d = self.d;
        let w = self.workload();
        let mut s = self.start.clone();
        let mut p = Vec::with_capacity(self.p.len());
        let mut y = Vec::with_capacity(self.y.len());
        for step in 0..w.steps() {
            let r = step * d..(step + 1) * d;
            for i in 0..d {
                let row = &mut s[i * d..(i + 1) * d];
                let mut pi = dot_p61(row, &w.k[r.clone()]);
                if step * d + i == idx {
                    pi = add(pi, 1);
                }
                let ui = sub(w.v[step * d + i], pi);
                for (x, &kj) in row.iter_mut().zip(&w.k[r.clone()]) {
                    *x = add(*x, mul(ui, kj));
                }
                p.push(pi);
                y.push(dot_p61(row, &w.q[r.clone()]));
            }
        }
        Self::executed(&self.start, &w, &p, &y)
    }

    /// Synthetic trace for tests: small random start and delta-rule workload.
    pub fn fixture(d: usize, t: usize, head: usize) -> Self {
        let start = small_state(d, 1 + head as u64);
        let w = Workload::delta_rule(&start, d, t, 0x5eed ^ head as u64);
        Self::execute(&start, &w)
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

/// Adjoint sumcheck in which the prover folds the factors of `prover` (`k`, `u`, `q`) and
/// every verifier checks the same rounds against its own claim from `claimed`
/// (`start`, `end`, `p`, `y`), ending at the prover's terminal value. Returns per-claim
/// acceptance and the proof bytes.
pub fn adjoint_sumcheck(prover: &Trace, claims: &[&Trace], r: &mut Entropy) -> (Vec<bool>, usize) {
    let d = prover.d;
    let t = prover.u.len() / d;
    let vr: Vec<Ext> = (0..d).map(|_| Ext::random(r)).collect();
    let w: Vec<Ext> = (0..d).map(|_| Ext::random(r)).collect();
    let gamma: Vec<Ext> = (0..t).map(|_| Ext::random(r)).collect();
    let mu: Vec<Ext> = (0..t).map(|_| Ext::random(r)).collect();
    let (mut table, a) = adjoint_factors(&prover.k, &prover.u, &prover.q, &vr, &w, &gamma, &mu);
    let mut state: Vec<Option<Ext>> = claims
        .iter()
        .map(|c| {
            (c.d == d && c.k == prover.k && c.q == prover.q)
                .then(|| adjoint_claim(&c.start, &c.end, &c.p, &c.y, &vr, &w, &gamma, &mu, &a))
        })
        .collect();
    let mut bytes = 0;
    while table.remaining() > 1 {
        let poly = table.polynomial();
        bytes += 120;
        let chal = Ext::random(r);
        for c in state.iter_mut() {
            *c = c.and_then(|v| check_round(v, poly, chal).ok());
        }
        table.fold(chal);
    }
    let term = table.terminal();
    (state.into_iter().map(|c| c == Some(term)).collect(), bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn executed_trace_reconstructs_reference_run() {
        let (d, t) = (8, 5);
        let start = small_state(d, 3);
        let w = Workload::delta_rule(&start, d, t, 17);
        let reference = Trace::execute(&start, &w);
        assert!(reference.u.iter().all(|&u| (1..=4).contains(&u)));
        let ex = Trace::executed(&start, &w, &reference.p, &reference.y);
        assert_eq!(ex.u, reference.u);
        assert_eq!(ex.end, reference.end);
        let mut p = reference.p.clone();
        p[d + 1] = add(p[d + 1], 1);
        assert_ne!(Trace::executed(&start, &w, &p, &reference.y).end, reference.end);
        assert!(reference.verify_full(&reference.full_witness()));
    }

    #[test]
    fn adjoint_rejects_traces_other_than_the_executed_one() {
        let mut r = Entropy::open().unwrap();
        let (d, t) = (8, 4);
        let start = small_state(d, 5);
        let w = Workload::delta_rule(&start, d, t, 23);
        let ex = Trace::execute(&start, &w);
        let n = t * d;

        let mut y_forged = Trace::executed(&start, &w, &ex.p, &ex.y);
        y_forged.y[n / 2] = add(y_forged.y[n / 2], 1);
        let mut end_forged = Trace::executed(&start, &w, &ex.p, &ex.y);
        end_forged.end[3] = add(end_forged.end[3], 1);
        let p_lie = ex.forge_p(d + 2);
        let mut other_start = start.clone();
        other_start[0] += 1;
        let other_run = Trace::execute(&other_start, &w);
        let fixture = Trace::fixture(d, t, 9);

        for _ in 0..4 {
            let (ok, bytes) =
                adjoint_sumcheck(&ex, &[&ex, &y_forged, &end_forged, &p_lie, &other_run, &fixture], &mut r);
            assert_eq!(ok, [true, false, false, false, false, false]);
            assert_eq!(bytes, 120 * 2);
            // a prover holding the adaptive lie cannot prove it either
            assert_eq!(adjoint_sumcheck(&p_lie, &[&p_lie], &mut r).0, [false]);
        }
    }

    #[test]
    fn adjoint_single_step_epoch() {
        let mut r = Entropy::open().unwrap();
        let start = small_state(4, 8);
        let w = Workload::delta_rule(&start, 4, 1, 2);
        let ex = Trace::execute(&start, &w);
        let lie = ex.forge_p(1);
        assert_eq!(adjoint_sumcheck(&ex, &[&ex, &lie], &mut r).0, [true, false]);
    }
}
