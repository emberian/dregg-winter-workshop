// SPDX-License-Identifier: AGPL-3.0-or-later
//! `R_q = Z_q[X]/(X^d + 1)` for a power-of-two `d`, with a full negacyclic NTT ([`Ntt62`])
//! and domain-separated SHAKE256 hashing (`Hasher`) matching `pqtr-c1/src/{ring,msg}.rs` bit-for-bit.

use super::alloc::vec;
use super::alloc::vec::Vec;

use dsig_field::keccak::Shake256;
use zeroize::Zeroize;

use super::field::ModCtx;
use super::ntt::Ntt62;
use super::params::C1Params;

pub type Hash32 = [u8; 32];

/// Domain-separated SHAKE256 hasher matching `pqtr-c1::msg::Hasher` bit-for-bit.
pub struct Hasher(Shake256);

impl Hasher {
    pub fn new(ctx: &[u8]) -> Self {
        let mut s = Shake256::new();
        s.update(&(ctx.len() as u64).to_le_bytes());
        s.update(ctx);
        Self(s)
    }

    pub fn u64(mut self, v: u64) -> Self {
        self.0.update(&v.to_le_bytes());
        self
    }

    pub fn hash(mut self, h: &Hash32) -> Self {
        self.0.update(h);
        self
    }

    pub fn bytes(mut self, b: &[u8]) -> Self {
        self.0.update(&(b.len() as u64).to_le_bytes());
        self.0.update(b);
        self
    }

    pub fn u64s(mut self, xs: &[u64]) -> Self {
        self.0.update(&(xs.len() as u64).to_le_bytes());
        for &x in xs {
            self.0.update(&x.to_le_bytes());
        }
        self
    }

    pub fn finish(self) -> Hash32 {
        let mut out = [0u8; 32];
        self.0.finalize_into(&mut out);
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly(pub Vec<u64>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NttPoly(pub Vec<u64>);

impl Zeroize for Poly {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Zeroize for NttPoly {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

#[derive(Clone, Debug)]
pub struct RingCtx {
    pub params: C1Params,
    pub m: ModCtx,
    pub d: usize,
    transform: Ntt62,
}

/// Smallest primitive `order`-th root of unity mod `q` (`g^((q-1)/order)` for smallest QNR `g >= 2`).
pub fn primitive_root_of_unity(m: ModCtx, order: u64) -> u64 {
    assert!(order.is_power_of_two() && (m.q - 1) % order == 0);
    for g in 2u64..1000 {
        if m.pow_ct(g, (m.q - 1) / 2, 64) == m.q - 1 {
            let w = m.pow_ct(g, (m.q - 1) / order, 64);
            debug_assert_eq!(m.pow_ct(w, order / 2, 64), m.q - 1);
            return w;
        }
    }
    unreachable!("a quadratic non-residue below 1000 exists for the supported primes")
}

impl RingCtx {
    pub fn new(params: C1Params) -> Self {
        let d = params.d;
        assert!(d.is_power_of_two() && (256..=4096).contains(&d));
        let m = ModCtx::new(params.q);
        assert_eq!(m.q_bits, params.q_bits);
        let psi = primitive_root_of_unity(m, 2 * d as u64);
        assert_eq!(m.pow_ct(psi, d as u64, 64), params.q - 1);
        Self {
            params,
            m,
            d,
            transform: Ntt62::new(params.q, d, psi),
        }
    }

    pub fn zero(&self) -> Poly {
        Poly(vec![0u64; self.d])
    }

    pub fn ntt(&self, p: &Poly) -> NttPoly {
        assert_eq!(p.0.len(), self.d);
        let mut a = p.0.clone();
        self.transform.forward(&mut a);
        NttPoly(a)
    }

    pub fn inv_ntt(&self, p: &NttPoly) -> Poly {
        assert_eq!(p.0.len(), self.d);
        let mut a = p.0.clone();
        self.transform.inverse(&mut a);
        Poly(a)
    }

    pub fn add(&self, a: &Poly, b: &Poly) -> Poly {
        Poly(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| self.m.add(x, y))
                .collect(),
        )
    }

    pub fn sub(&self, a: &Poly, b: &Poly) -> Poly {
        Poly(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| self.m.sub(x, y))
                .collect(),
        )
    }

    pub fn ntt_add(&self, a: &NttPoly, b: &NttPoly) -> NttPoly {
        NttPoly(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| self.m.add(x, y))
                .collect(),
        )
    }

    pub fn ntt_mul(&self, a: &NttPoly, b: &NttPoly) -> NttPoly {
        NttPoly(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| self.m.mul(x, y))
                .collect(),
        )
    }

    pub fn mul(&self, a: &NttPoly, b: &Poly) -> Poly {
        self.inv_ntt(&self.ntt_mul(a, &self.ntt(b)))
    }

    pub fn constant(&self, c: u64) -> Poly {
        let mut p = self.zero();
        p.0[0] = c;
        p
    }

    /// Uniform element of `R_q` by rejection sampling from SHAKE256 over length-prefixed `parts`.
    pub fn sample_uniform(&self, parts: &[&[u8]]) -> Vec<u64> {
        let mut h = Shake256::new();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        let mask = (1u64 << self.params.q_bits) - 1;
        let mut out = Vec::with_capacity(self.d);
        let mut buf = [0u8; 8 * 64];
        while out.len() < self.d {
            h.squeeze(&mut buf);
            for chunk in buf.chunks_exact(8) {
                let cand = u64::from_le_bytes(chunk.try_into().unwrap()) & mask;
                if cand < self.params.q && out.len() < self.d {
                    out.push(cand);
                }
            }
        }
        out
    }

    pub fn expand_a(&self, rho_a: &Hash32) -> NttPoly {
        NttPoly(self.sample_uniform(&[b"c1v2/H_a", rho_a]))
    }

    pub fn expand_t(&self, rho_t: &Hash32) -> Poly {
        Poly(self.sample_uniform(&[b"c1v2/H_t", rho_t]))
    }

    pub fn expand_h_id(&self, id: &[u8]) -> NttPoly {
        NttPoly(self.sample_uniform(&[b"c1v2/H_id", id]))
    }

    pub fn norm_sq(&self, polys: &[&Poly]) -> f64 {
        let mut sum = 0.0f64;
        for p in polys {
            for &c in &p.0 {
                let x = self.m.to_centered(c) as f64;
                sum += x * x;
            }
        }
        sum
    }

    pub fn decomp(&self, c: &Poly) -> (Poly, Poly) {
        let bb = self.params.beta_bits;
        let mut c0 = Vec::with_capacity(self.d);
        let mut c1 = Vec::with_capacity(self.d);
        for &x in &c.0 {
            let (hi, lo) = self.m.decomp_beta(x, bb);
            c0.push(self.m.from_centered(hi));
            c1.push(self.m.from_centered(lo));
        }
        (Poly(c0), Poly(c1))
    }
}
