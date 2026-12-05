//! Cascudo–Cramer–Xing–Yuan $(3, 5)$ Reverse Multiplication-Friendly Embeddings (RMFEs) packing
//! 3 base-field automaton lanes into a single `Ext5` or `BinExt320` extension product.
//!
//! Mirrors `Dsig.Automata.RmfePacking` definition-for-definition:
//! * **Over `Ext5 = Fp61[X] / (X^5 - X - 5)`** (`psiExt5_mul_phiExt5`, `phiExt5_one`,
//!   `psiExt5_phiExt5`, `checkPacked3NfaPaths_sound`):
//!   [`phi_ext5`] interpolates `(u0, u1, u2)` at nodes `(0, 1, 2)` into a degree-`<= 2` element of
//!   `Ext5` (`c3 = c4 = 0`), so `phi_ext5(u) * phi_ext5(v)` has degree `<= 4 < 5` (zero wrap-around
//!   modulo $X^5 - X - 5$!), and [`psi_ext5`] recovers the exact Hadamard product
//!   `(u0 * v0, u1 * v1, u2 * v2)`.
//! * **Over `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)`** (`psiBinExt_mul_phiBinExt`,
//!   `checkPacked3NfaPathsBinExt_sound`):
//!   [`phi_bin_ext`] and [`psi_bin_ext`] interpolate and evaluate at `(0, 1, Z)` over
//!   `GF(2^64) = GF(2)[Z] / (Z^64 + Z^4 + Z^3 + Z + 1)` using the kernel-verified closed-form
//!   inverses `Z^-1 = 0x800000000000000d` and `(Z + 1)^-1 = 0xfffffffffffffff6`.
//! * **Packed 3-Lane NFA Path Prover & Verifier**:
//!   [`synthesize_packed3_nfa_paths`] searches for accepting state traces across 3 independent
//!   NFAs and [`check_packed3_nfa_paths_ext5`] / [`check_packed3_nfa_paths_bin_ext`] verify all
//!   three traces simultaneously via one packed extension-field chain!

use std::collections::VecDeque;

use dsig_field::fp::P;
use dsig_field::{Ext5, Fp};

// ============================================================================
// 1. `(3, 5)` Normal RMFE into `Ext5 = Fp61[X] / (X^5 - X - 5)`
// ============================================================================

/// 3-lane base-field vector over `Fp` (`Dsig.Automata.Triple Fp61`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TripleFp {
    pub l0: Fp,
    pub l1: Fp,
    pub l2: Fp,
}

impl TripleFp {
    pub const ZERO: Self = Self { l0: Fp::ZERO, l1: Fp::ZERO, l2: Fp::ZERO };
    pub const ONE: Self = Self { l0: Fp::ONE, l1: Fp::ONE, l2: Fp::ONE };

    pub fn add_lanes(self, rhs: Self) -> Self {
        Self {
            l0: self.l0 + rhs.l0,
            l1: self.l1 + rhs.l1,
            l2: self.l2 + rhs.l2,
        }
    }

    pub fn hadamard(self, rhs: Self) -> Self {
        Self {
            l0: self.l0 * rhs.l0,
            l1: self.l1 * rhs.l1,
            l2: self.l2 * rhs.l2,
        }
    }
}

/// `2^-1 mod p61 = (p61 + 1) / 2` (`Dsig.Automata.ext5Nodes.invA`).
pub const INV_TWO_FP: Fp = Fp::new((P + 1) / 2);

/// Degree-`<= 2` Lagrange interpolation at `(0, 1, 2)` in `Fp` (`Dsig.Automata.interp3 ext5Nodes`).
#[inline]
pub fn interp3_fp(u: TripleFp) -> (Fp, Fp, Fp) {
    let d1 = u.l1 - u.l0;
    let da = INV_TWO_FP * (u.l2 - u.l0);
    let c2 = da - d1;
    let c1 = d1 - c2;
    (u.l0, c1, c2)
}

/// Horner evaluation of `q0 + t * (q1 + t * (q2 + t * (q3 + t * q4)))` (`Dsig.Automata.evalDeg4`).
#[inline]
pub fn eval_deg4_fp(q0: Fp, q1: Fp, q2: Fp, q3: Fp, q4: Fp, t: Fp) -> Fp {
    q0 + t * (q1 + t * (q2 + t * (q3 + t * q4)))
}

/// RMFE lift $\varphi_{\text{Ext5}} : \mathbb{F}_p^3 \to \text{Ext5}$ (`Dsig.Automata.phiExt5`).
#[inline]
pub fn phi_ext5(u: TripleFp) -> Ext5 {
    let (c0, c1, c2) = interp3_fp(u);
    Ext5([c0, c1, c2, Fp::ZERO, Fp::ZERO])
}

/// RMFE projection $\psi_{\text{Ext5}} : \text{Ext5} \to \mathbb{F}_p^3$ (`Dsig.Automata.psiExt5`).
#[inline]
pub fn psi_ext5(x: Ext5) -> TripleFp {
    let [c0, c1, c2, c3, c4] = x.0;
    TripleFp {
        l0: eval_deg4_fp(c0, c1, c2, c3, c4, Fp::ZERO),
        l1: eval_deg4_fp(c0, c1, c2, c3, c4, Fp::ONE),
        l2: eval_deg4_fp(c0, c1, c2, c3, c4, Fp::TWO),
    }
}

#[inline]
fn bit_fp(b: bool) -> Fp {
    if b { Fp::ONE } else { Fp::ZERO }
}

/// Exact mirror of `Dsig.Automata.evalPackedBoolChainExt5`.
pub fn eval_packed_bool_chain_ext5(triples: &[(bool, bool, bool)]) -> Ext5 {
    let mut acc = Ext5::ONE;
    for &(b0, b1, b2) in triples.iter().rev() {
        let step = phi_ext5(TripleFp {
            l0: bit_fp(b0),
            l1: bit_fp(b1),
            l2: bit_fp(b2),
        });
        let tail_tri = psi_ext5(acc);
        acc = step * phi_ext5(tail_tri);
    }
    acc
}

// ============================================================================
// 2. `(3, 5)` Normal RMFE into `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)`
// ============================================================================

/// Element of `GF(2^64) = GF(2)[Z] / (Z^64 + Z^4 + Z^3 + Z + 1)` (`Dsig.BinField.GF2_64`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Gf2_64(pub u64);

impl Gf2_64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    /// Generator `Z` (`0x2`).
    pub const GEN_Z: Self = Self(2);
    /// `Z^-1 = Z^63 + Z^3 + Z^2 + 1` (`0x800000000000000d`).
    pub const INV_Z: Self = Self(0x8000_0000_0000_000d);
    /// `(Z + 1)^-1 = 0xfffffffffffffff6`.
    pub const INV_Z_PLUS_1: Self = Self(0xffff_ffff_ffff_fff6);

    #[inline]
    pub const fn add_gf(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }

    /// Carryless product in `GF(2)[Z] / (Z^64 + Z^4 + Z^3 + Z + 1)`.
    #[inline]
    pub fn mul_gf(self, rhs: Self) -> Self {
        let mut a = self.0 as u128;
        let mut b = rhs.0;
        let mut prod = 0u128;
        while b != 0 {
            if b & 1 != 0 {
                prod ^= a;
            }
            a <<= 1;
            b >>= 1;
        }
        // Reduce high 64 bits modulo `Z^64 = Z^4 + Z^3 + Z + 1` (`0x1b`).
        let hi = (prod >> 64) as u128;
        // `hi * 0x1b` has degree `<= 63 + 4 = 67`, so fold bits `64..67` once more!
        let mid = (prod & u128::from(u64::MAX)) ^ clmul_small(hi, 0x1b);
        let top4 = (mid >> 64) as u64;
        let lo = (mid as u64) ^ clmul_u64_small(top4, 0x1b);
        Self(lo)
    }
}

#[inline]
fn clmul_small(x: u128, poly: u64) -> u128 {
    let mut acc = 0u128;
    let mut p = poly;
    let mut shift = 0u32;
    while p != 0 {
        if p & 1 != 0 {
            acc ^= x << shift;
        }
        p >>= 1;
        shift += 1;
    }
    acc
}

#[inline]
fn clmul_u64_small(x: u64, poly: u64) -> u64 {
    let mut acc = 0u64;
    let mut p = poly;
    let mut shift = 0u32;
    while p != 0 {
        if p & 1 != 0 {
            acc ^= x << shift;
        }
        p >>= 1;
        shift += 1;
    }
    acc
}

/// Element of `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)` (`Dsig.BinField.BinExt320`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BinExt5(pub [Gf2_64; 5]);

impl BinExt5 {
    pub const ZERO: Self = Self([Gf2_64::ZERO; 5]);
    pub const ONE: Self = Self([
        Gf2_64::ONE,
        Gf2_64::ZERO,
        Gf2_64::ZERO,
        Gf2_64::ZERO,
        Gf2_64::ZERO,
    ]);

    pub fn add_ext(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        Self([
            a0.add_gf(b0),
            a1.add_gf(b1),
            a2.add_gf(b2),
            a3.add_gf(b3),
            a4.add_gf(b4),
        ])
    }

    /// Polynomial multiplication modulo `Y^5 = Y^2 + 1`.
    pub fn mul_ext(self, rhs: Self) -> Self {
        let mut raw = [Gf2_64::ZERO; 9];
        for (i, &ai) in self.0.iter().enumerate() {
            for (j, &bj) in rhs.0.iter().enumerate() {
                raw[i + j] = raw[i + j].add_gf(ai.mul_gf(bj));
            }
        }
        // Fold `Y^8, Y^7, Y^6, Y^5` down via `Y^k = Y^{k-3} + Y^{k-5}`:
        for k in (5..=8).rev() {
            let top = raw[k];
            raw[k - 3] = raw[k - 3].add_gf(top);
            raw[k - 5] = raw[k - 5].add_gf(top);
        }
        Self([raw[0], raw[1], raw[2], raw[3], raw[4]])
    }
}

/// 3-lane binary tower vector (`Dsig.Automata.Triple GF2_64`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TripleGf64 {
    pub l0: Gf2_64,
    pub l1: Gf2_64,
    pub l2: Gf2_64,
}

impl TripleGf64 {
    pub const ZERO: Self = Self {
        l0: Gf2_64::ZERO,
        l1: Gf2_64::ZERO,
        l2: Gf2_64::ZERO,
    };
    pub const ONE: Self = Self {
        l0: Gf2_64::ONE,
        l1: Gf2_64::ONE,
        l2: Gf2_64::ONE,
    };

    pub fn hadamard(self, rhs: Self) -> Self {
        Self {
            l0: self.l0.mul_gf(rhs.l0),
            l1: self.l1.mul_gf(rhs.l1),
            l2: self.l2.mul_gf(rhs.l2),
        }
    }
}

/// Degree-`<= 2` Lagrange interpolation at `(0, 1, Z)` in `GF2_64` (`Dsig.Automata.interp3 binExtNodes`).
#[inline]
pub fn interp3_gf64(u: TripleGf64) -> (Gf2_64, Gf2_64, Gf2_64) {
    let d1 = u.l1.add_gf(u.l0);
    let da = Gf2_64::INV_Z.mul_gf(u.l2.add_gf(u.l0));
    let c2 = Gf2_64::INV_Z_PLUS_1.mul_gf(da.add_gf(d1));
    let c1 = d1.add_gf(c2);
    (u.l0, c1, c2)
}

#[inline]
pub fn eval_deg4_gf64(q0: Gf2_64, q1: Gf2_64, q2: Gf2_64, q3: Gf2_64, q4: Gf2_64, t: Gf2_64) -> Gf2_64 {
    q0.add_gf(t.mul_gf(q1.add_gf(t.mul_gf(q2.add_gf(t.mul_gf(q3.add_gf(t.mul_gf(q4))))))))
}

/// RMFE lift $\varphi_{\text{BinExt}} : \text{GF2\_64}^3 \to \text{BinExt320}$ (`Dsig.Automata.phiBinExt`).
#[inline]
pub fn phi_bin_ext(u: TripleGf64) -> BinExt5 {
    let (c0, c1, c2) = interp3_gf64(u);
    BinExt5([c0, c1, c2, Gf2_64::ZERO, Gf2_64::ZERO])
}

/// RMFE projection $\psi_{\text{BinExt}} : \text{BinExt320} \to \text{GF2\_64}^3$ (`Dsig.Automata.psiBinExt`).
#[inline]
pub fn psi_bin_ext(x: BinExt5) -> TripleGf64 {
    let [c0, c1, c2, c3, c4] = x.0;
    TripleGf64 {
        l0: eval_deg4_gf64(c0, c1, c2, c3, c4, Gf2_64::ZERO),
        l1: eval_deg4_gf64(c0, c1, c2, c3, c4, Gf2_64::ONE),
        l2: eval_deg4_gf64(c0, c1, c2, c3, c4, Gf2_64::GEN_Z),
    }
}

#[inline]
fn bit_gf64(b: bool) -> Gf2_64 {
    if b { Gf2_64::ONE } else { Gf2_64::ZERO }
}

/// Exact mirror of `Dsig.Automata.evalPackedBoolChainBinExt`.
pub fn eval_packed_bool_chain_bin_ext(triples: &[(bool, bool, bool)]) -> BinExt5 {
    let mut acc = BinExt5::ONE;
    for &(b0, b1, b2) in triples.iter().rev() {
        let step = phi_bin_ext(TripleGf64 {
            l0: bit_gf64(b0),
            l1: bit_gf64(b1),
            l2: bit_gf64(b2),
        });
        let tail_tri = psi_bin_ext(acc);
        acc = step.mul_ext(phi_bin_ext(tail_tri));
    }
    acc
}

// ============================================================================
// 3. Packed 3-Lane NFA Path Synthesizer & Verifiers (`checkPacked3NfaPaths`)
// ============================================================================

/// Finite-state NFA (`Dsig.Automata.Nfa`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedNfa<Sym> {
    pub num_states: usize,
    pub init: Vec<bool>,
    pub accept: Vec<bool>,
    pub edges: Vec<(usize, Sym, usize)>,
}

impl<Sym: PartialEq> PackedNfa<Sym> {
    pub fn has_edge(&self, q: usize, sym: &Sym, r: usize) -> bool {
        self.edges
            .iter()
            .any(|(u, a, v)| *u == q && a == sym && *v == r)
    }
}

fn nfa_lane_bits<Sym: PartialEq>(
    aut: &PackedNfa<Sym>,
    word: &[Sym],
    path: &[usize],
) -> Option<Vec<bool>> {
    let n = aut.num_states;
    if aut.init.len() != n || aut.accept.len() != n || path.len() != word.len() + 1 {
        return None;
    }
    if path.iter().any(|&q| q >= n) {
        return None;
    }
    let mut bits = Vec::with_capacity(word.len() + 2);
    bits.push(aut.init[path[0]]);
    for (t, sym) in word.iter().enumerate() {
        bits.push(aut.has_edge(path[t], sym, path[t + 1]));
    }
    bits.push(aut.accept[path[word.len()]]);
    Some(bits)
}

/// Exact mirror of `Dsig.Automata.checkPacked3NfaPaths` (`checkPacked3NfaPaths_sound`).
pub fn check_packed3_nfa_paths_ext5<Sym: PartialEq>(
    a0: &PackedNfa<Sym>,
    a1: &PackedNfa<Sym>,
    a2: &PackedNfa<Sym>,
    w0: &[Sym],
    w1: &[Sym],
    w2: &[Sym],
    p0: &[usize],
    p1: &[usize],
    p2: &[usize],
) -> bool {
    let (Some(b0), Some(b1), Some(b2)) = (
        nfa_lane_bits(a0, w0, p0),
        nfa_lane_bits(a1, w1, p1),
        nfa_lane_bits(a2, w2, p2),
    ) else {
        return false;
    };
    if b0.len() != b1.len() || b1.len() != b2.len() {
        return false;
    }
    let triples: Vec<(bool, bool, bool)> = (0..b0.len()).map(|i| (b0[i], b1[i], b2[i])).collect();
    psi_ext5(eval_packed_bool_chain_ext5(&triples)) == TripleFp::ONE
}

/// Exact mirror of `Dsig.Automata.checkPacked3NfaPathsBinExt` (`checkPacked3NfaPathsBinExt_sound`).
pub fn check_packed3_nfa_paths_bin_ext<Sym: PartialEq>(
    a0: &PackedNfa<Sym>,
    a1: &PackedNfa<Sym>,
    a2: &PackedNfa<Sym>,
    w0: &[Sym],
    w1: &[Sym],
    w2: &[Sym],
    p0: &[usize],
    p1: &[usize],
    p2: &[usize],
) -> bool {
    let (Some(b0), Some(b1), Some(b2)) = (
        nfa_lane_bits(a0, w0, p0),
        nfa_lane_bits(a1, w1, p1),
        nfa_lane_bits(a2, w2, p2),
    ) else {
        return false;
    };
    if b0.len() != b1.len() || b1.len() != b2.len() {
        return false;
    }
    let triples: Vec<(bool, bool, bool)> = (0..b0.len()).map(|i| (b0[i], b1[i], b2[i])).collect();
    psi_bin_ext(eval_packed_bool_chain_bin_ext(&triples)) == TripleGf64::ONE
}

/// Synthesize an accepting state path `[q_0, q_1, ..., q_{|w|}]` for `aut` on `word`.
pub fn synthesize_nfa_path<Sym: PartialEq>(
    aut: &PackedNfa<Sym>,
    word: &[Sym],
) -> Option<Vec<usize>> {
    let n = aut.num_states;
    if n == 0 || aut.init.len() != n || aut.accept.len() != n {
        return None;
    }
    let m = word.len();
    let mut reachable = vec![vec![false; n]; m + 1];
    let mut prev_state = vec![vec![None; n]; m + 1];
    let mut q = VecDeque::new();
    for s in 0..n {
        if aut.init[s] {
            reachable[0][s] = true;
            q.push_back((0usize, s));
        }
    }
    while let Some((t, u)) = q.pop_front() {
        if t == m {
            continue;
        }
        for v in 0..n {
            if !reachable[t + 1][v] && aut.has_edge(u, &word[t], v) {
                reachable[t + 1][v] = true;
                prev_state[t + 1][v] = Some(u);
                q.push_back((t + 1, v));
            }
        }
    }
    let end_q = (0..n).find(|&s| reachable[m][s] && aut.accept[s])?;
    let mut path = vec![0usize; m + 1];
    path[m] = end_q;
    for t in (0..m).rev() {
        path[t] = prev_state[t + 1][path[t + 1]]?;
    }
    Some(path)
}

/// Synthesize a 3-lane packed NFA path witness `(p0, p1, p2)` for equal-length words `(w0, w1, w2)`.
pub fn synthesize_packed3_nfa_paths<Sym: PartialEq>(
    a0: &PackedNfa<Sym>,
    a1: &PackedNfa<Sym>,
    a2: &PackedNfa<Sym>,
    w0: &[Sym],
    w1: &[Sym],
    w2: &[Sym],
) -> Option<(Vec<usize>, Vec<usize>, Vec<usize>)> {
    if w0.len() != w1.len() || w1.len() != w2.len() {
        return None;
    }
    let p0 = synthesize_nfa_path(a0, w0)?;
    let p1 = synthesize_nfa_path(a1, w1)?;
    let p2 = synthesize_nfa_path(a2, w2)?;
    Some((p0, p1, p2))
}
