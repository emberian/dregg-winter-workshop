//! The QAP of a system (Praxis, Definition 4.6 and Lemma 4.7).
//!
//! All evaluation points lie in the subgroup `H` of order `m = 2^ceil(log2 D)`, listed as the
//! powers of a generator `h` in bit-reversed order: point `i` is `h^{rev(i)}`. The constraint
//! cosets come first (coset `t` is points `t nu .. (t+1) nu`), then `d_0, ..., d_N`, then `rho`.
//! An aligned block of `k = 2^a` consecutive indices starting at a multiple of `k` is a coset of
//! the subgroup of order `k` (its low index bits become the high exponent bits), so its
//! vanishing polynomial is the binomial `X^k - h^{k rev(i)}`. Every range of indices is a
//! union of at most `2 log m` such blocks, which gives vanishing polynomials, exact divisions
//! and interpolation on a prefix of the order in `O(m log m)`.

use crate::bqs::Bqs;
use crate::params::Layout;
use crate::poly;
use anyhow::{ensure, Result};
use ark_bn254::Fr;
use ark_ff::{batch_inversion, Field, One, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use rayon::prelude::*;

pub struct Domain {
    fft: Radix2EvaluationDomain<Fr>,
    m: usize,
    bits: u32,
}

impl Domain {
    pub fn new(m: usize) -> Result<Self> {
        ensure!(m.is_power_of_two(), "domain size must be a power of two");
        let fft = Radix2EvaluationDomain::<Fr>::new(m).ok_or_else(|| anyhow::anyhow!("no subgroup of order {m}"))?;
        ensure!(fft.size() == m, "domain size");
        Ok(Domain { fft, m, bits: m.trailing_zeros() })
    }
    pub fn size(&self) -> usize {
        self.m
    }
    /// The exponent of `h` at index `i`, which is also its position in natural-order FFT output.
    pub fn pos(&self, i: usize) -> usize {
        if self.bits == 0 {
            0
        } else {
            i.reverse_bits() >> (usize::BITS - self.bits)
        }
    }
    pub fn point(&self, i: usize) -> Fr {
        self.fft.group_gen.pow([self.pos(i) as u64])
    }
    /// The aligned blocks of `[start, end)` as binomials `X^k - c`.
    pub fn blocks(&self, start: usize, end: usize) -> Vec<(usize, Fr)> {
        assert!(start <= end && end <= self.m);
        let mut out = vec![];
        let mut i = start;
        while i < end {
            let mut k = if i == 0 { self.m } else { 1 << i.trailing_zeros() };
            while i + k > end {
                k >>= 1;
            }
            out.push((k, self.point(i).pow([k as u64])));
            i += k;
        }
        out
    }
    /// Vanishing polynomial of the points `[start, end)`.
    pub fn vanishing(&self, start: usize, end: usize) -> Vec<Fr> {
        let mut p = vec![Fr::one()];
        for (k, c) in self.blocks(start, end) {
            let old = p.len();
            p.resize(old + k, Fr::zero());
            for i in (0..old).rev() {
                let v = p[i];
                p[i + k] += v;
                p[i] = -v * c;
            }
        }
        p
    }
    pub fn vanishing_at(&self, start: usize, end: usize, x: Fr) -> Fr {
        self.blocks(start, end).iter().map(|(k, c)| x.pow([*k as u64]) - c).product()
    }
    /// Exact division by the vanishing polynomial of `[start, end)`.
    pub fn divide(&self, mut a: Vec<Fr>, start: usize, end: usize) -> Result<Vec<Fr>> {
        for (k, c) in self.blocks(start, end) {
            a = poly::div_binomial_exact(&a, k, c)?;
        }
        Ok(a)
    }
    /// Values on all of `H` (indexed by natural position) of a polynomial of any degree.
    pub fn values(&self, p: &[Fr]) -> Vec<Fr> {
        let mut v = poly::reduce(p, self.m, Fr::one());
        self.fft.fft_in_place(&mut v);
        v
    }
    /// The polynomial of degree below `values.len()` taking `values[i]` at point `i`.
    pub fn interpolate(&self, values: &[Fr]) -> Result<Vec<Fr>> {
        let s = values.len();
        ensure!(s <= self.m, "more values than points");
        if s == 0 {
            return Ok(vec![]);
        }
        // f Zc, with Zc the vanishing polynomial of the other points, has degree below m and
        // vanishes off the prefix: an inverse FFT recovers it, and Zc divides it exactly.
        let zc = self.values(&self.vanishing(s, self.m));
        let mut full = vec![Fr::zero(); self.m];
        for (i, v) in values.iter().enumerate() {
            let p = self.pos(i);
            full[p] = *v * zc[p];
        }
        self.fft.ifft_in_place(&mut full);
        poly::trim(&mut full);
        self.divide(full, s, self.m)
    }
    /// `L_i(x)` for every point `i < s` of the prefix, with `x` off the prefix:
    /// `L_i(x) = Z(x) p_i Zc(p_i) / (m (x - p_i))`, from `X^m - 1 = Z Zc`.
    pub fn lagrange_at(&self, s: usize, x: Fr) -> Result<Vec<Fr>> {
        let z = self.vanishing_at(0, s, x);
        ensure!(!z.is_zero(), "evaluation point lies on the domain");
        let zc = self.values(&self.vanishing(s, self.m));
        let mut den: Vec<Fr> = (0..s).into_par_iter().map(|i| x - self.point(i)).collect();
        batch_inversion(&mut den);
        let minv = Fr::from(self.m as u64).inverse().unwrap();
        den.par_iter_mut().enumerate().for_each(|(i, d)| *d *= z * self.point(i) * zc[self.pos(i)] * minv);
        Ok(den)
    }
}

/// The QAP polynomials at the encryptor's point `tau`.
pub struct AtTau {
    pub a: Vec<Fr>,
    pub b: Vec<Fr>,
    /// `Z(tau)`, the vanishing polynomial of every point but `rho`.
    pub z: Fr,
    /// `Z_0(tau)`, the vanishing polynomial of `d_0, ..., d_N, rho`.
    pub z0: Fr,
    pub l_rho: Fr,
}

pub fn at_tau(s: &Bqs, l: &Layout, tau: Fr) -> Result<AtTau> {
    at_tau_with(s, l, tau, true)
}

/// `booleanity = false` drops the Booleanity points `d_1 .. d_N` from the table (both `A` and
/// `B` zero there). Only the `insecure-ablation` negative tests use it.
pub(crate) fn at_tau_with(s: &Bqs, l: &Layout, tau: Fr, booleanity: bool) -> Result<AtTau> {
    let dom = Domain::new(l.domain)?;
    let lag = dom.lagrange_at(l.points, tau)?;
    let base = l.base();
    let z0v = dom.values(&dom.vanishing(base, l.points));
    let mut a = vec![Fr::zero(); s.unknowns + 1];
    let mut b = vec![Fr::zero(); s.unknowns + 1];
    for (t, c) in s.constraints.iter().enumerate() {
        ensure!(c.products.len() < l.nu, "constraint {t} has more products than its coset holds");
        for (f, (af, bf)) in c.products.iter().enumerate() {
            let j = t * l.nu + f;
            let la = lag[j] * z0v[dom.pos(j)];
            for (i, v) in af {
                a[*i as usize] += la * v;
            }
            for (i, v) in bf {
                b[*i as usize] += lag[j] * v;
            }
        }
        let j = t * l.nu + c.products.len();
        a[0] += lag[j] * z0v[dom.pos(j)];
        for (i, v) in &c.c {
            b[*i as usize] -= lag[j] * v;
        }
    }
    // Padding constraints 0 = 0 have one product of zero vectors (Definition 4.6): only
    // their point p'_t, at offset 1 in the coset, carries A = Z_0(p'_t) e_0.
    for t in s.constraints.len()..l.constraints {
        let j = t * l.nu + 1;
        a[0] += lag[j] * z0v[dom.pos(j)];
    }
    b[0] += lag[base];
    for i in (1..=s.unknowns).filter(|_| booleanity) {
        let li = lag[base + i];
        a[i] += li;
        a[0] -= li;
        b[i] += li;
    }
    let rho = l.points - 1;
    a[0] += lag[rho];
    b[0] += lag[rho];
    Ok(AtTau {
        a,
        b,
        z: dom.vanishing_at(0, rho, tau),
        z0: dom.vanishing_at(base, l.points, tau),
        l_rho: lag[rho],
    })
}

/// Whether `tau` is one of the evaluation points.
pub fn on_points(l: &Layout, tau: Fr) -> Result<bool> {
    Ok(Domain::new(l.domain)?.vanishing_at(0, l.points, tau).is_zero())
}

/// The quotients and remainder of Equation (4): `h_key`, `h_oth` and `R_w`.
pub struct Quotients {
    pub key: Vec<Fr>,
    pub other: Vec<Fr>,
    pub rem: Vec<Fr>,
}

/// How [`quotients`] treats a non-exact division.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Division {
    /// Refuse any assignment that is not a witness.
    Exact,
    /// Drop remainders and forbidden coefficients: what a cheating decryptor with a
    /// non-witness can at best compute. Used only by negative tests.
    Truncating,
}

/// The quotients for an assignment `w` (any field values; a witness is Boolean).
pub fn quotients(s: &Bqs, l: &Layout, w: &[Fr], mode: Division) -> Result<Quotients> {
    quotients_with(s, l, w, mode, true)
}

pub(crate) fn quotients_with(s: &Bqs, l: &Layout, w: &[Fr], mode: Division, booleanity: bool) -> Result<Quotients> {
    ensure!(w.len() == s.unknowns + 1, "assignment length");
    let dot = |f: &[(u32, Fr)]| -> Fr { f.iter().map(|(i, c)| *c * w[*i as usize]).sum() };
    let dom = Domain::new(l.domain)?;
    let base = l.base();
    let z0 = dom.vanishing(base, l.points);
    let z0v = dom.values(&z0);
    let mut av = vec![Fr::zero(); l.points];
    let mut bv = vec![Fr::zero(); l.points];
    let mut rv = vec![Fr::zero(); base];
    for (t, c) in s.constraints.iter().enumerate() {
        for (f, (af, bf)) in c.products.iter().enumerate() {
            let j = t * l.nu + f;
            let (x, y) = (dot(af), dot(bf));
            av[j] = z0v[dom.pos(j)] * x;
            bv[j] = y;
            rv[j] = x * y;
        }
        let j = t * l.nu + c.products.len();
        av[j] = z0v[dom.pos(j)];
        bv[j] = -dot(&c.c);
        rv[j] = bv[j];
    }
    for t in s.constraints.len()..l.constraints {
        let j = t * l.nu + 1;
        av[j] = z0v[dom.pos(j)];
    }
    bv[base] = Fr::one();
    for i in (1..=s.unknowns).filter(|_| booleanity) {
        av[base + i] = w[i] - Fr::one();
        bv[base + i] = w[i];
    }
    let rho_i = l.points - 1;
    av[rho_i] = Fr::one();
    bv[rho_i] = Fr::one();
    let mut rem = dom.interpolate(&rv)?;
    let forbidden = rem.iter().enumerate().any(|(k, x)| k % l.nu == 0 && !x.is_zero());
    match mode {
        Division::Exact => ensure!(!forbidden, "remainder is not allowed: a constraint fails"),
        Division::Truncating => rem.iter_mut().step_by(l.nu).for_each(|x| *x = Fr::zero()),
    }
    let aw = dom.interpolate(&av)?;
    let bw = dom.interpolate(&bv)?;
    let residual = poly::sub(&poly::mul(&aw, &bw)?, &poly::mul(&z0, &rem)?);
    let other = match mode {
        Division::Exact => dom.divide(residual, 0, rho_i)?,
        Division::Truncating => {
            let mut a = residual;
            for (k, c) in dom.blocks(0, rho_i) {
                a = poly::div_binomial(&a, k, c).0;
            }
            a
        }
    };
    // h_key = (h_oth - 1/Z(rho)) / (X - rho), exact exactly when h_oth(rho) Z(rho) = 1.
    let rho = dom.point(rho_i);
    let zrho_inv = dom.vanishing_at(0, rho_i, rho).inverse().expect("rho is not a root of Z");
    let mut shifted = other.clone();
    if shifted.is_empty() {
        shifted.push(Fr::zero());
    }
    shifted[0] -= zrho_inv;
    let key = match mode {
        Division::Exact => poly::div_binomial_exact(&shifted, 1, rho)
            .map_err(|_| anyhow::anyhow!("corner term: h_oth(rho) Z(rho) != 1"))?,
        Division::Truncating => poly::div_binomial(&shifted, 1, rho).0,
    };
    Ok(Quotients { key, other, rem })
}
