// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Negacyclic NTT over `F_p61` for `R = F_p61[X]/(X^N + 1)` (`2N | p61 - 1 = 127 * 2^54`).

use crate::field::{self, P61};

/// `3` generates `F_p61^*` (Lucas certificate in `lean/Hfhss/DeepSoundness.lean`).
pub const GENERATOR: u64 = 3;

pub struct Ntt {
    pub n: usize,
    psi_pows: Vec<u64>,
    psi_inv_pows: Vec<u64>,
    roots: Vec<u64>,
    inv_roots: Vec<u64>,
    n_inv: u64,
}

impl Ntt {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (P61 - 1) % (2 * n as u64) == 0);
        let psi = field::pow(GENERATOR, (P61 - 1) / (2 * n as u64));
        assert_eq!(field::pow(psi, n as u64), P61 - 1, "psi must be a primitive 2N-th root");
        let omega = field::mul(psi, psi);
        let psi_inv = field::inv(psi);
        let omega_inv = field::inv(omega);
        let mut psi_pows = vec![1u64; n];
        let mut psi_inv_pows = vec![1u64; n];
        for i in 1..n {
            psi_pows[i] = field::mul(psi_pows[i - 1], psi);
            psi_inv_pows[i] = field::mul(psi_inv_pows[i - 1], psi_inv);
        }
        let mut roots = vec![1u64; n / 2];
        let mut inv_roots = vec![1u64; n / 2];
        for i in 1..n / 2 {
            roots[i] = field::mul(roots[i - 1], omega);
            inv_roots[i] = field::mul(inv_roots[i - 1], omega_inv);
        }
        Self { n, psi_pows, psi_inv_pows, roots, inv_roots, n_inv: field::inv(n as u64) }
    }

    fn cyclic(&self, a: &mut [u64], roots: &[u64]) {
        let n = self.n;
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j |= bit;
            if i < j {
                a.swap(i, j);
            }
        }
        let mut len = 2;
        while len <= n {
            let step = n / len;
            for start in (0..n).step_by(len) {
                for k in 0..len / 2 {
                    let w = roots[k * step];
                    let u = a[start + k];
                    let v = field::mul(a[start + k + len / 2], w);
                    a[start + k] = field::add(u, v);
                    a[start + k + len / 2] = field::sub(u, v);
                }
            }
            len <<= 1;
        }
    }

    /// Coefficients -> evaluations at the `N` primitive `2N`-th roots (the `N` CRT slots).
    pub fn forward(&self, a: &mut [u64]) {
        for (x, &p) in a.iter_mut().zip(&self.psi_pows) {
            *x = field::mul(*x, p);
        }
        self.cyclic(a, &self.roots);
    }

    pub fn inverse(&self, a: &mut [u64]) {
        self.cyclic(a, &self.inv_roots);
        for (x, &p) in a.iter_mut().zip(&self.psi_inv_pows) {
            *x = field::mul(field::mul(*x, p), self.n_inv);
        }
    }
}
