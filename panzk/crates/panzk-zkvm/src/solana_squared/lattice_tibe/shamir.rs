// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shamir sharing over `F_q` on a radix-2 evaluation domain, Lagrange interpolation,
//! and interleaved Reed-Solomon decoding with an agreement threshold (`pqtr-c1/src/shamir.rs`).
//!
//! 100% `no_std`/`alloc`-only, `#![forbid(unsafe_code)]`.

use super::alloc::vec;
use super::alloc::vec::Vec;

use zeroize::Zeroize;

use super::field::ModCtx;
use super::gauss::ShakeRng;
use super::ntt::Fft62;
use super::ring::{Hash32, primitive_root_of_unity};
use super::rs::{self, Points};

/// Random column combinations per interleaved decoding (`m * q^-3 < 2^-128` for `q > 2^50`).
pub const COMBINATIONS: usize = 3;

const SHARE_BATCH: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    NotYetDecodable,
    BadInput,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decoded {
    pub value_at_zero: Vec<u64>,
    pub agree: Vec<usize>,
    pub off: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct ShamirCtx {
    pub m: ModCtx,
    pub n: usize,
    domain: Fft62,
    pub alphas: Vec<u64>,
}

impl rs::Field for ModCtx {
    type Element = u64;
    fn zero(&self) -> u64 {
        0
    }
    fn one(&self) -> u64 {
        1
    }
    fn add(&self, a: u64, b: u64) -> u64 {
        ModCtx::add(*self, a, b)
    }
    fn sub(&self, a: u64, b: u64) -> u64 {
        ModCtx::sub(*self, a, b)
    }
    fn mul(&self, a: u64, b: u64) -> u64 {
        ModCtx::mul(*self, a, b)
    }
    fn inv(&self, a: u64) -> u64 {
        ModCtx::inv(*self, a).expect("nonzero modulo a prime")
    }
}

impl ShamirCtx {
    pub fn new(q: u64, n: usize) -> Self {
        assert!((1..2048).contains(&n));
        let m = ModCtx::new(q);
        let n_fft = (n + 1).next_power_of_two().max(4);
        let omega = primitive_root_of_unity(m, n_fft as u64);
        let mut alphas = Vec::with_capacity(n);
        let mut cur = omega;
        for _ in 0..n {
            alphas.push(cur);
            cur = m.mul(cur, omega);
        }
        Self {
            m,
            n,
            domain: Fft62::new(q, n_fft, omega),
            alphas,
        }
    }

    pub fn share_with_coeffs(
        &self,
        secrets: &[u64],
        degree: usize,
        rng: &mut ShakeRng,
    ) -> (Vec<Vec<u64>>, Vec<u64>) {
        let (width, size) = (degree + 1, self.domain.n());
        assert!(degree < size);
        let mut shares = vec![vec![0u64; secrets.len()]; self.n];
        let mut coeffs = vec![0u64; secrets.len() * width];
        let mut values = vec![0u64; SHARE_BATCH * size];
        for (batch, (secs, coef_rows)) in secrets
            .chunks(SHARE_BATCH)
            .zip(coeffs.chunks_mut(SHARE_BATCH * width))
            .enumerate()
        {
            for ((&sec, row), buf) in secs
                .iter()
                .zip(coef_rows.chunks_exact_mut(width))
                .zip(values.chunks_exact_mut(size))
            {
                row[0] = sec;
                for slot in &mut row[1..] {
                    *slot = rng.next_mod_q(self.m.q, self.m.q_bits);
                }
                buf[..width].copy_from_slice(row);
                buf[width..].fill(0);
                self.domain.evaluate(buf);
            }
            let first = batch * SHARE_BATCH;
            for (p, row) in shares.iter_mut().enumerate() {
                for (k, slot) in row[first..first + secs.len()].iter_mut().enumerate() {
                    *slot = values[k * size + p + 1];
                }
            }
        }
        values.zeroize();
        (shares, coeffs)
    }

    pub fn share(&self, secrets: &[u64], degree: usize, rng: &mut ShakeRng) -> Vec<Vec<u64>> {
        let (shares, mut coeffs) = self.share_with_coeffs(secrets, degree, rng);
        coeffs.zeroize();
        shares
    }

    fn points_of(&self, parties: &[usize]) -> Option<Vec<u64>> {
        let mut seen = vec![false; self.n];
        let mut xs = Vec::with_capacity(parties.len());
        for &p in parties {
            if p >= self.n || seen[p] {
                return None;
            }
            seen[p] = true;
            xs.push(self.alphas[p]);
        }
        Some(xs)
    }

    pub fn lagrange_at_zero_points(&self, xs: &[u64]) -> Option<Vec<u64>> {
        let m = self.m;
        let mut prod_all = 1u64;
        for &x in xs {
            prod_all = m.mul(prod_all, m.neg(x));
        }
        let mut denoms = Vec::with_capacity(xs.len());
        for (r, &xr) in xs.iter().enumerate() {
            let mut d = m.neg(xr);
            for (s, &x) in xs.iter().enumerate() {
                if s != r {
                    d = m.mul(d, m.sub(xr, x));
                }
            }
            denoms.push(d);
        }
        let inv = m.batch_inv(&denoms)?;
        Some(inv.into_iter().map(|i| m.mul(prod_all, i)).collect())
    }

    pub fn lagrange_at_zero(&self, parties: &[usize]) -> Option<Vec<u64>> {
        self.lagrange_at_zero_points(&self.points_of(parties)?)
    }

    pub fn interpolate_at_zero(&self, parties: &[usize], rows: &[&[u64]]) -> Option<Vec<u64>> {
        if parties.len() != rows.len() || parties.is_empty() {
            return None;
        }
        let weights = self.lagrange_at_zero(parties)?;
        let cols = rows[0].len();
        let mut out = vec![0u64; cols];
        for (&w, row) in weights.iter().zip(rows) {
            if row.len() != cols {
                return None;
            }
            for (dst, &v) in out.iter_mut().zip(row.iter()) {
                *dst = self.m.add(*dst, self.m.mul(w, v));
            }
        }
        Some(out)
    }

    pub fn interpolate_at_party(
        &self,
        parties: &[usize],
        rows: &[&[u64]],
        at: usize,
    ) -> Option<Vec<u64>> {
        if parties.len() != rows.len() || parties.is_empty() || at >= self.n {
            return None;
        }
        let m = self.m;
        let xs = self.points_of(parties)?;
        let x0 = self.alphas[at];
        let mut nums = Vec::with_capacity(xs.len());
        let mut dens = Vec::with_capacity(xs.len());
        for (i, &xi) in xs.iter().enumerate() {
            let mut num = 1u64;
            let mut den = 1u64;
            for (j, &xj) in xs.iter().enumerate() {
                if i != j {
                    num = m.mul(num, m.sub(x0, xj));
                    den = m.mul(den, m.sub(xi, xj));
                }
            }
            nums.push(num);
            dens.push(den);
        }
        let inv = m.batch_inv(&dens)?;
        let cols = rows[0].len();
        let mut out = vec![0u64; cols];
        for ((&num, &iv), row) in nums.iter().zip(&inv).zip(rows) {
            let w = m.mul(num, iv);
            for (dst, &v) in out.iter_mut().zip(row.iter()) {
                *dst = m.add(*dst, m.mul(w, v));
            }
        }
        Some(out)
    }

    pub fn error_positions(&self, xs: &[u64], ys: &[u64], k: usize) -> Option<Vec<usize>> {
        Points::new(self.m, xs.to_vec())?.errors(k, ys)
    }

    pub fn combination_coeffs(&self, seed: &Hash32, cols: usize) -> Vec<u64> {
        let mut rng = ShakeRng::from_parts(&[b"c1v2/rs-combine", seed]);
        (0..COMBINATIONS * cols)
            .map(|_| rng.next_mod_q(self.m.q, self.m.q_bits))
            .collect()
    }

    /// Decode interleaved rows as evaluations of a vector polynomial of degree `<= degree`,
    /// accepting only if at least `agree_min` rows lie on it.
    pub fn decode_interleaved(
        &self,
        degree: usize,
        agree_min: usize,
        parties: &[usize],
        rows: &[&[u64]],
        seed: &Hash32,
    ) -> Result<Decoded, DecodeError> {
        let k = degree + 1;
        if parties.len() != rows.len() {
            return Err(DecodeError::BadInput);
        }
        let xs = self.points_of(parties).ok_or(DecodeError::BadInput)?;
        let m_pts = xs.len();
        if m_pts < agree_min || m_pts < k {
            return Err(DecodeError::NotYetDecodable);
        }
        let cols = rows[0].len();
        if rows.iter().any(|r| r.len() != cols) {
            return Err(DecodeError::BadInput);
        }
        let (agree, off) = self.agreeing_rows(k, &xs, rows, seed)?;
        if agree.len() < agree_min || agree.len() < k {
            return Err(DecodeError::NotYetDecodable);
        }
        let chosen: Vec<usize> = agree[..k].iter().map(|&r| parties[r]).collect();
        let basis_rows: Vec<&[u64]> = agree[..k].iter().map(|&r| rows[r]).collect();
        let value_at_zero = self
            .interpolate_at_zero(&chosen, &basis_rows)
            .ok_or(DecodeError::BadInput)?;
        Ok(Decoded {
            value_at_zero,
            agree,
            off,
        })
    }

    fn agreeing_rows(
        &self,
        k: usize,
        xs: &[u64],
        rows: &[&[u64]],
        seed: &Hash32,
    ) -> Result<(Vec<usize>, Vec<usize>), DecodeError> {
        let m = self.m;
        let m_pts = xs.len();
        let cols = rows[0].len();
        let coeffs = self.combination_coeffs(seed, cols);
        let mut ys = vec![vec![0u64; m_pts]; COMBINATIONS];
        for (r, row) in rows.iter().enumerate() {
            for j in 0..COMBINATIONS {
                let cj = &coeffs[j * cols..(j + 1) * cols];
                let mut acc = 0u64;
                for (&c, &v) in cj.iter().zip(row.iter()) {
                    acc = m.add(acc, m.mul(c, v));
                }
                ys[j][r] = acc;
            }
        }
        let pts = Points::new(m, xs.to_vec()).ok_or(DecodeError::BadInput)?;
        let mut bad = vec![false; m_pts];
        for y in &ys {
            let errs = pts.errors(k, y).ok_or(DecodeError::NotYetDecodable)?;
            for idx in errs {
                bad[idx] = true;
            }
        }
        let mut agree = Vec::with_capacity(m_pts);
        let mut off = Vec::new();
        for (i, &is_bad) in bad.iter().enumerate() {
            if is_bad {
                off.push(i);
            } else {
                agree.push(i);
            }
        }
        // Double-check every agreeing row against the exact basis on all COMBINATIONS combinations
        // so rows whose errors only showed in another combination are also classified cleanly.
        if agree.len() >= k {
            let basis_pts: Vec<u64> = agree[..k].iter().map(|&i| xs[i]).collect();
            let mut confirmed_agree = Vec::with_capacity(agree.len());
            let mut extra_off = Vec::new();
            for &idx in &agree {
                // Verify each combined value equals the Lagrange interpolation of basis_pts.
                let mut ok = true;
                for y in &ys {
                    let bvals: Vec<u64> = agree[..k].iter().map(|&bi| y[bi]).collect();
                    let expect = interp_scalar(m, &basis_pts, &bvals, xs[idx]);
                    if expect != y[idx] {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    confirmed_agree.push(idx);
                } else {
                    extra_off.push(idx);
                }
            }
            if !extra_off.is_empty() {
                off.extend(extra_off);
                off.sort_unstable();
                agree = confirmed_agree;
            }
        }
        Ok((agree, off))
    }
}

fn interp_scalar(m: ModCtx, xs: &[u64], ys: &[u64], x0: u64) -> u64 {
    let k = xs.len();
    let mut nums = Vec::with_capacity(k);
    let mut dens = Vec::with_capacity(k);
    for i in 0..k {
        let mut num = 1u64;
        let mut den = 1u64;
        for j in 0..k {
            if i != j {
                num = m.mul(num, m.sub(x0, xs[j]));
                den = m.mul(den, m.sub(xs[i], xs[j]));
            }
        }
        nums.push(num);
        dens.push(den);
    }
    let inv = m.batch_inv(&dens).expect("distinct basis points");
    let mut acc = 0u64;
    for i in 0..k {
        let w = m.mul(nums[i], inv[i]);
        acc = m.add(acc, m.mul(w, ys[i]));
    }
    acc
}
