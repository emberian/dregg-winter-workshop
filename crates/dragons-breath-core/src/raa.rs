//! Repeat-Accumulate-Accumulate (RAA) code over `M31`, used as the Dual-LPN mask generator, and the
//! per-weight hint that lets the client unmask and check responses without touching the weight again.
//!
//! `G^T` is the encoder `Rep_r, P1, Acc, P2, Acc` (`k -> N = r k`, about `4N` field operations); `G`, its
//! transpose, maps an `N`-vector to a `k`-vector and produces the mask `G e` of a sparse noise vector `e`.
//!
//! ## Weight hint
//! For a public weight `W` (`k x n`) the client holds `HW = G^T W` (`N x n`), so the worker's product with a
//! masked query can be unmasked by `(G e)^T W = e^T HW`: a sparse combination of `HW`'s rows. The hint also
//! holds a bank of secret probe vectors with their images under `W`. Both depend only on the weight and
//! client-private seed, so one hint serves every stage that uses the same weight. It stays on the client:
//! a worker that learned the probe bank could forge responses that pass the check.

use crate::field::{fadd, matmul, Mat, Xof};
use crate::security::Params;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Clone, Debug)]
pub struct RaaCode {
    pub k: usize,
    pub rep: usize,
    p1: Vec<u32>,
    p2: Vec<u32>,
}

fn perm(n: usize, x: &mut Xof) -> Vec<u32> {
    let mut p: Vec<u32> = (0..n as u32).collect();
    for i in (1..n).rev() {
        let j = x.below(i as u64 + 1) as usize;
        p.swap(i, j);
    }
    p
}

impl RaaCode {
    pub fn new(k: usize, rep: usize, seed: &[u8]) -> RaaCode {
        assert!(k >= 1 && rep >= 1);
        let mut x = Xof::new(&[b"DRGBRTH1/RAA", &(k as u64).to_le_bytes(), &(rep as u64).to_le_bytes(), seed]);
        let n = k * rep;
        RaaCode { k, rep, p1: perm(n, &mut x), p2: perm(n, &mut x) }
    }

    /// Code length `N = rep * k`.
    pub fn n(&self) -> usize {
        self.k * self.rep
    }

    /// `G^T w`: the codeword of a message `w` of length `k`.
    pub fn encode(&self, w: &[u32]) -> Vec<u32> {
        assert_eq!(w.len(), self.k);
        let n = self.n();
        let mut a: Vec<u32> = (0..n).map(|i| w[self.p1[i] as usize % self.k]).collect();
        for i in 1..n {
            a[i] = fadd(a[i], a[i - 1]);
        }
        let mut b: Vec<u32> = (0..n).map(|i| a[self.p2[i] as usize]).collect();
        for i in 1..n {
            b[i] = fadd(b[i], b[i - 1]);
        }
        b
    }

    /// `G^T M` for a `k x c` matrix, one codeword per column, computed on whole rows.
    pub fn encode_rows(&self, m: &Mat) -> Mat {
        assert_eq!(m.r, self.k);
        let (n, c) = (self.n(), m.c);
        let mut a = Mat::zeros(n, c);
        for i in 0..n {
            a.row_mut(i).copy_from_slice(m.row(self.p1[i] as usize % self.k));
        }
        for i in 1..n {
            let (head, tail) = a.d.split_at_mut(i * c);
            for (t, &h) in tail[..c].iter_mut().zip(&head[(i - 1) * c..]) {
                *t = fadd(*t, h);
            }
        }
        let mut b = Mat::zeros(n, c);
        for i in 0..n {
            b.row_mut(i).copy_from_slice(a.row(self.p2[i] as usize));
        }
        for i in 1..n {
            let (head, tail) = b.d.split_at_mut(i * c);
            for (t, &h) in tail[..c].iter_mut().zip(&head[(i - 1) * c..]) {
                *t = fadd(*t, h);
            }
        }
        b
    }

    /// `G e`: the mask of an `N`-vector `e`.
    pub fn syndrome(&self, e: &[u32]) -> Vec<u32> {
        let n = self.n();
        assert_eq!(e.len(), n);
        let mut s = e.to_vec();
        for i in (0..n - 1).rev() {
            s[i] = fadd(s[i], s[i + 1]);
        }
        let mut u = vec![0u32; n];
        for i in 0..n {
            u[self.p2[i] as usize] = s[i];
        }
        for i in (0..n - 1).rev() {
            u[i] = fadd(u[i], u[i + 1]);
        }
        let mut out = vec![0u32; self.k];
        for i in 0..n {
            let z = u[i];
            let slot = self.p1[i] as usize % self.k;
            out[slot] = fadd(out[slot], z);
        }
        out
    }
}

/// Number of secret probe vectors held per hint; a stage mixes them with its own random coefficients.
pub const PROBE_BANK: usize = 8;

/// Per-weight client material: the weight, the RAA generator, `HW = G^T W`, and the probe bank with its
/// images under `W`.
pub struct WeightHint {
    pub(crate) w: Mat,
    pub(crate) raa: RaaCode,
    pub(crate) hw: Mat,
    /// `n x PROBE_BANK`.
    pub(crate) bank: Mat,
    /// `W * bank`, `k x PROBE_BANK`.
    pub(crate) wbank: Mat,
}

impl WeightHint {
    /// Build the hint for `w` (`inner_dim x n`) under `params`. `seed` keys the probe bank and the RAA
    /// permutations and must stay with the client.
    pub fn new(w: Mat, params: &Params, seed: &[u8; 32]) -> WeightHint {
        assert_eq!(w.r, params.inner_dim, "weight rows must equal params.inner_dim");
        let raa = RaaCode::new(w.r, params.rep, seed);
        let hw = raa.encode_rows(&w);
        let mut x = Xof::new(&[b"DRGBRTH1/BANK", seed]);
        let bank = Mat::rand(w.c, PROBE_BANK, &mut x);
        let wbank = matmul(&w, &bank);
        WeightHint { w, raa, hw, bank, wbank }
    }

    pub fn weight(&self) -> &Mat {
        &self.w
    }
    pub fn inner_dim(&self) -> usize {
        self.w.r
    }
    pub fn out_dim(&self) -> usize {
        self.w.c
    }
    pub fn raa(&self) -> &RaaCode {
        &self.raa
    }
    /// Bytes of client memory the hint holds.
    pub fn bytes(&self) -> usize {
        4 * (self.w.d.len() + self.hw.d.len() + self.bank.d.len() + self.wbank.d.len())
    }
}

/// `sum_i a_i b_i` over `M31`, lazily reduced: three products always fit a `u64`.
pub fn dot(a: &[u32], b: &[u32]) -> u32 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = 0u64;
    let (ca, cb) = (a.chunks_exact(3), b.chunks_exact(3));
    let (ra, rb) = (ca.remainder(), cb.remainder());
    for (x, y) in ca.zip(cb) {
        acc += x[0] as u64 * y[0] as u64 + x[1] as u64 * y[1] as u64 + x[2] as u64 * y[2] as u64;
        acc = (acc & crate::field::P as u64) + (acc >> 31);
    }
    for (&x, &y) in ra.iter().zip(rb) {
        acc += x as u64 * y as u64;
        acc = (acc & crate::field::P as u64) + (acc >> 31);
    }
    crate::field::fred(acc)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::fmul;

    fn rnd(n: usize, x: &mut Xof) -> Vec<u32> {
        (0..n).map(|_| x.m31()).collect()
    }

    #[test]
    fn syndrome_is_the_transpose_of_encode() {
        let mut x = Xof::new(&[b"raa-test"]);
        for (k, rep) in [(5usize, 3usize), (16, 4), (33, 2)] {
            let c = RaaCode::new(k, rep, b"s");
            let (a, e) = (rnd(k, &mut x), rnd(c.n(), &mut x));
            assert_eq!(dot(&c.encode(&a), &e), dot(&a, &c.syndrome(&e)));
        }
    }

    #[test]
    fn encode_rows_matches_columnwise_encode() {
        let mut x = Xof::new(&[b"raa-rows"]);
        let c = RaaCode::new(12, 4, b"s");
        let m = Mat::rand(12, 7, &mut x);
        let hw = c.encode_rows(&m);
        for j in 0..7 {
            let col: Vec<u32> = (0..12).map(|i| m.at(i, j)).collect();
            let enc = c.encode(&col);
            assert!((0..c.n()).all(|i| hw.at(i, j) == enc[i]));
        }
    }

    #[test]
    fn encode_is_linear_and_injective_on_samples() {
        let mut x = Xof::new(&[b"raa-lin"]);
        let c = RaaCode::new(10, 4, b"s");
        let (a, b) = (rnd(10, &mut x), rnd(10, &mut x));
        let ab: Vec<u32> = a.iter().zip(&b).map(|(&p, &q)| fadd(p, q)).collect();
        let (ea, eb, eab) = (c.encode(&a), c.encode(&b), c.encode(&ab));
        assert!((0..c.n()).all(|i| fadd(ea[i], eb[i]) == eab[i]));
        assert_ne!(ea, eb);
    }

    #[test]
    fn dot_matches_naive() {
        let mut x = Xof::new(&[b"dot"]);
        for n in [0usize, 1, 2, 3, 4, 7, 1536] {
            let (a, b) = (rnd(n, &mut x), rnd(n, &mut x));
            let naive = a.iter().zip(&b).fold(0u32, |s, (&p, &q)| fadd(s, fmul(p, q)));
            assert_eq!(dot(&a, &b), naive);
        }
    }
}
