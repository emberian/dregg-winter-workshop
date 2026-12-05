//! Dense polynomials over `F_q`, coefficients in increasing degree.

use anyhow::{ensure, Result};
use ark_bn254::Fr;
use ark_ff::{One, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use rayon::prelude::*;

pub fn trim(p: &mut Vec<Fr>) {
    while p.last().is_some_and(|x| x.is_zero()) {
        p.pop();
    }
}

pub fn eval(p: &[Fr], x: Fr) -> Fr {
    p.iter().rev().fold(Fr::zero(), |acc, c| acc * x + c)
}

/// `p(x X)`.
pub fn substitute(p: &[Fr], x: Fr) -> Vec<Fr> {
    let mut pow = Fr::one();
    p.iter()
        .map(|c| {
            let v = *c * pow;
            pow *= x;
            v
        })
        .collect()
}

pub fn sub(a: &[Fr], b: &[Fr]) -> Vec<Fr> {
    let mut c = a.to_vec();
    if c.len() < b.len() {
        c.resize(b.len(), Fr::zero());
    }
    for (x, y) in c.iter_mut().zip(b) {
        *x -= y;
    }
    trim(&mut c);
    c
}

pub fn scale(a: &[Fr], s: Fr) -> Vec<Fr> {
    let mut c: Vec<Fr> = a.par_iter().map(|x| *x * s).collect();
    trim(&mut c);
    c
}

pub fn mul(a: &[Fr], b: &[Fr]) -> Result<Vec<Fr>> {
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    let len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= 64 {
        let mut c = vec![Fr::zero(); len];
        for (i, x) in a.iter().enumerate() {
            if x.is_zero() {
                continue;
            }
            for (j, y) in b.iter().enumerate() {
                c[i + j] += *x * y;
            }
        }
        trim(&mut c);
        return Ok(c);
    }
    let d = Radix2EvaluationDomain::<Fr>::new(len).ok_or_else(|| anyhow::anyhow!("FFT size {len} unsupported"))?;
    let mut av = a.to_vec();
    d.fft_in_place(&mut av);
    let mut bv = b.to_vec();
    d.fft_in_place(&mut bv);
    av.par_iter_mut().zip(bv.par_iter()).for_each(|(x, y)| *x *= y);
    drop(bv);
    d.ifft_in_place(&mut av);
    av.truncate(len);
    trim(&mut av);
    Ok(av)
}

/// Division by `X^k - c`: `(quotient, remainder)` with `deg remainder < k`.
pub fn div_binomial(a: &[Fr], k: usize, c: Fr) -> (Vec<Fr>, Vec<Fr>) {
    assert!(k > 0);
    let mut r = a.to_vec();
    let mut q = vec![Fr::zero(); a.len().saturating_sub(k)];
    for i in (k..r.len()).rev() {
        let v = r[i];
        q[i - k] = v;
        r[i - k] += c * v;
    }
    r.truncate(k);
    trim(&mut r);
    trim(&mut q);
    (q, r)
}

/// Exact division by `X^k - c`.
pub fn div_binomial_exact(a: &[Fr], k: usize, c: Fr) -> Result<Vec<Fr>> {
    let (q, r) = div_binomial(a, k, c);
    ensure!(r.is_empty(), "division by X^{k} - c is not exact");
    Ok(q)
}

/// `a mod (X^n - c)`, as `n` coefficients.
pub fn reduce(a: &[Fr], n: usize, c: Fr) -> Vec<Fr> {
    let mut r = div_binomial(a, n, c).1;
    r.resize(n, Fr::zero());
    r
}
