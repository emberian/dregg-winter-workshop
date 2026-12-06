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

use crate::field::{add_slices_into, fadd, matmul, Mat, Xof};
#[cfg(test)]
use crate::field::dot;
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

    /// A code with no permutations drawn, for the weightless mode that never encodes or takes a syndrome.
    pub fn unkeyed(k: usize, rep: usize) -> RaaCode {
        assert!(k >= 1 && rep >= 1);
        RaaCode { k, rep, p1: Vec::new(), p2: Vec::new() }
    }

    /// Words of permutation key held.
    pub fn key_len(&self) -> usize {
        self.p1.len() + self.p2.len()
    }

    /// Code length `N = rep * k`.
    pub fn n(&self) -> usize {
        self.k * self.rep
    }

    /// `G^T w`: the codeword of a message `w` of length `k`.
    pub fn encode(&self, w: &[u32]) -> Vec<u32> {
        assert_eq!(w.len(), self.k);
        assert!(!self.p1.is_empty(), "unkeyed RAA code");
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

    /// `G^T M` for a `k x c` matrix, one codeword per column, fused single-pass AVX2 accumulate.
    pub fn encode_rows(&self, m: &Mat) -> Mat {
        assert_eq!(m.r, self.k);
        assert!(!self.p1.is_empty(), "unkeyed RAA code");
        let (n, c) = (self.n(), m.c);
        if n == 0 || c == 0 {
            return Mat::zeros(n, c);
        }
        // Fused permute + prefix-sum in one pass keeps row `i - 1` hot in L1d and avoids 2x full sweeps.
        let mut a = Mat::zeros(n, c);
        a.row_mut(0).copy_from_slice(m.row(self.p1[0] as usize % self.k));
        for i in 1..n {
            let (head, tail) = a.d.split_at_mut(i * c);
            let prev = &head[(i - 1) * c..];
            let src = m.row(self.p1[i] as usize % self.k);
            add_slices_into(&mut tail[..c], prev, src);
        }
        let mut b = Mat::zeros(n, c);
        b.row_mut(0).copy_from_slice(a.row(self.p2[0] as usize));
        for i in 1..n {
            let (head, tail) = b.d.split_at_mut(i * c);
            let prev = &head[(i - 1) * c..];
            let src = a.row(self.p2[i] as usize);
            add_slices_into(&mut tail[..c], prev, src);
        }
        b
    }

    /// Allocation-free `out += G e` for a strictly-sorted sparse `N`-vector `sparse` (`[(pos, val)]`),
    /// reusing a single caller-supplied `u` scratch slice of length `self.n()`.
    pub(crate) fn syndrome_sparse_add(&self, sparse: &[(u32, u32)], u: &mut [u32], out: &mut [u32]) {
        let n = self.n();
        debug_assert_eq!(u.len(), n);
        debug_assert_eq!(out.len(), self.k);
        assert!(!self.p1.is_empty(), "unkeyed RAA code");
        let mut running = 0u32;
        let mut sp = sparse.len();
        for i in (0..n).rev() {
            if sp > 0 && sparse[sp - 1].0 as usize == i {
                running = fadd(running, sparse[sp - 1].1);
                sp -= 1;
            }
            u[self.p2[i] as usize] = running;
        }
        for i in (0..n - 1).rev() {
            u[i] = fadd(u[i], u[i + 1]);
        }
        for i in 0..n {
            let slot = self.p1[i] as usize % self.k;
            out[slot] = fadd(out[slot], u[i]);
        }
    }

    /// `G e`: the mask of an `N`-vector `e`.
    pub fn syndrome(&self, e: &[u32]) -> Vec<u32> {
        let n = self.n();
        assert_eq!(e.len(), n);
        assert!(!self.p1.is_empty(), "unkeyed RAA code");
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

/// Per-weight client material: the dimensions of `W`, the RAA generator, `HW = G^T W`, and the probe
/// bank's images under `W`. It holds no part of `W` itself.
///
/// With `params.noise_weight == 0` (pure `Cauchy-Ramp x Output-Column` mode) there is no noise to unmask,
/// so `HW` is empty, the RAA permutations are not drawn, and the probe bank is only `params.probes` wide:
/// the hint is the `k x probes` image of the bank under `W` and a 32-byte seed. The bank itself is
/// re-derived from the seed when a [`Sieve`](crate::spray) is built.
pub struct WeightHint {
    pub rows: usize,
    pub cols: usize,
    pub(crate) raa: RaaCode,
    /// `G^T W`, `N x n`; empty (`0 x 0`) when `noise_weight == 0`.
    pub(crate) hw: Mat,
    pub(crate) seed: [u8; 32],
    pub(crate) bank_w: usize,
    /// `W * bank`, `k x bank_w`.
    pub(crate) wbank: Mat,
}

impl WeightHint {
    /// Build the hint for `w` (`inner_dim x n`) under `params`. `seed` keys the probe bank and the RAA
    /// permutations and must stay with the client. `w` is consumed: only its dimensions and images remain.
    pub fn new(w: Mat, params: &Params, seed: &[u8; 32]) -> WeightHint {
        assert_eq!(w.r, params.inner_dim, "weight rows must equal params.inner_dim");
        let weightless = params.noise_weight == 0;
        let (raa, hw) = if weightless {
            (RaaCode::unkeyed(w.r, params.rep), Mat::zeros(0, 0))
        } else {
            let raa = RaaCode::new(w.r, params.rep, seed);
            let hw = raa.encode_rows(&w);
            (raa, hw)
        };
        let bank_w = if weightless { params.probes.max(1) } else { PROBE_BANK };
        let wbank = matmul(&w, &probe_bank(w.c, bank_w, seed));
        WeightHint { rows: w.r, cols: w.c, raa, hw, seed: *seed, bank_w, wbank }
    }

    pub fn inner_dim(&self) -> usize {
        self.rows
    }
    pub fn out_dim(&self) -> usize {
        self.cols
    }
    pub fn raa(&self) -> &RaaCode {
        &self.raa
    }
    /// The secret probe bank, `n x bank_w`, derived from the seed.
    pub(crate) fn bank(&self) -> Mat {
        probe_bank(self.cols, self.bank_w, &self.seed)
    }
    /// Bytes of client memory the hint holds.
    pub fn bytes(&self) -> usize {
        4 * (self.hw.d.len() + self.wbank.d.len() + self.raa.key_len()) + self.seed.len()
    }
}

fn probe_bank(n: usize, width: usize, seed: &[u8; 32]) -> Mat {
    Mat::rand(n, width, &mut Xof::new(&[b"DRGBRTH1/BANK", seed]))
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
    fn weightless_ramp_hint_is_a_probe_image_only() {
        use crate::security::{Params, SecurityTier};
        let mut p = Params::new(SecurityTier::Everyday80, 576, 4, 2).unwrap();
        p.noise_weight = 0;
        let w = Mat::rand(576, 1536, &mut Xof::new(&[b"w-weightless"]));
        let hint = WeightHint::new(w, &p, &[7u8; 32]);
        assert_eq!((hint.inner_dim(), hint.out_dim()), (576, 1536));
        assert_eq!((hint.hw.r, hint.hw.c), (0, 0));
        assert_eq!(hint.bytes(), 4 * 576 * p.probes + 32);
        assert!(hint.bytes() < 16_384, "hint is {} bytes", hint.bytes());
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
