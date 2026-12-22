// SPDX-License-Identifier: AGPL-3.0-or-later
//! `BabyBear[X]/(X^10 - 11)`, 50-byte cSHAKE256 Merkle multiproofs and the Fiat-Shamir transcript.

use crate::field::{
    badd, binv, bmul, bneg, bsub, pack_bb_31b, unpack_bb_31b, ByteCursor, INV2_BB, P, P_U32,
};
#[allow(unused_imports)]
use crate::par::*;
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::ops::{Add, Mul, Neg, Sub};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{CShake256, CShake256Core};

/// Non-residue `W = 11` for irreducible binomial `X^{10} - 11` over `BabyBear`.
pub const W_EXT10: u32 = 11;

/// 50-byte (`400`-bit) `cSHAKE256` digest (`(400 - 12.663)/3 = 129.11 bits > 128 bits` `[CDHZ25]` QROM).
pub type Digest400 = [u8; 50];

/// Element `c_0 + c_1 X + ... + c_9 X^9` in `BabyBear[X] / (X^{10} - 11)`.
///
/// Algebraically isomorphic to the quadratic extension `K_5[X] / (X^2 - V)` over the quintic
/// subfield `K_5 = F_p[V] / (V^5 - 11)` (`V = X^2`):
/// - even coordinates `(c_0, c_2, c_4, c_6, c_8)` represent `E(V) in K_5`,
/// - odd coordinates `(c_1, c_3, c_5, c_7, c_9)` represent `O(V) in K_5`,
///
/// with `A(X) = E(V) + X · O(V)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ext10(pub [u32; 10]);

#[inline(always)]
fn k5_mul_unreduced_u128(a: [u64; 5], b: [u64; 5]) -> [u128; 5] {
    let b11_1 = 11u128 * (b[1] as u128);
    let b11_2 = 11u128 * (b[2] as u128);
    let b11_3 = 11u128 * (b[3] as u128);
    let b11_4 = 11u128 * (b[4] as u128);

    let (a0, a1, a2, a3, a4) = (
        a[0] as u128,
        a[1] as u128,
        a[2] as u128,
        a[3] as u128,
        a[4] as u128,
    );
    let (b0, b1, b2, b3, b4) = (
        b[0] as u128,
        b[1] as u128,
        b[2] as u128,
        b[3] as u128,
        b[4] as u128,
    );

    [
        a0 * b0 + a1 * b11_4 + a2 * b11_3 + a3 * b11_2 + a4 * b11_1,
        a0 * b1 + a1 * b0 + a2 * b11_4 + a3 * b11_3 + a4 * b11_2,
        a0 * b2 + a1 * b1 + a2 * b0 + a3 * b11_4 + a4 * b11_3,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b11_4,
        a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
    ]
}

/// Fast constant-reciprocal reduction `x mod P` for `x < 2^{92}` (`0` software `u128` divisions).
#[inline(always)]
pub(crate) fn reduce_u128_bb(x: u128) -> u32 {
    const R62: u64 = ((1u128 << 62) % (P as u128)) as u64;
    debug_assert!(x < (1u128 << 92));
    let lo = (x as u64) & ((1u64 << 62) - 1);
    let hi = (x >> 62) as u64;
    ((lo + hi * R62) % P) as u32
}

#[inline]
fn k5_mul(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let u = k5_mul_unreduced_u128(
        [
            a[0] as u64,
            a[1] as u64,
            a[2] as u64,
            a[3] as u64,
            a[4] as u64,
        ],
        [
            b[0] as u64,
            b[1] as u64,
            b[2] as u64,
            b[3] as u64,
            b[4] as u64,
        ],
    );
    [
        reduce_u128_bb(u[0]),
        reduce_u128_bb(u[1]),
        reduce_u128_bb(u[2]),
        reduce_u128_bb(u[3]),
        reduce_u128_bb(u[4]),
    ]
}

#[inline]
fn k5_frob(a: [u32; 5], k: usize) -> [u32; 5] {
    // Powers `ZETA5_BB^m mod P` for `m = 0..5`:
    const Z5_POWS: [u32; 5] = [1, 645_581_151, 1_956_349_769, 609_564_788, 815_036_133];
    [
        a[0],
        bmul(a[1], Z5_POWS[k % 5]),
        bmul(a[2], Z5_POWS[(2 * k) % 5]),
        bmul(a[3], Z5_POWS[(3 * k) % 5]),
        bmul(a[4], Z5_POWS[(4 * k) % 5]),
    ]
}

#[inline]
fn k5_inv(y: [u32; 5]) -> Option<[u32; 5]> {
    if y == [0, 0, 0, 0, 0] {
        return None;
    }
    let y1 = k5_frob(y, 1);
    let y2 = k5_frob(y, 2);
    let y12 = k5_mul(y1, y2);
    let y34 = k5_frob(y12, 2);
    let y1234 = k5_mul(y12, y34);
    // Norm `N_{K_5 / F_p}(y) = (y * y1234)_0 in F_p`:
    let p = P as u128;
    let n_u128 = (y[0] as u128) * (y1234[0] as u128)
        + 11u128
            * ((y[1] as u128) * (y1234[4] as u128)
                + (y[2] as u128) * (y1234[3] as u128)
                + (y[3] as u128) * (y1234[2] as u128)
                + (y[4] as u128) * (y1234[1] as u128));
    let n_bb = (n_u128 % p) as u32;
    let inv_n = binv(n_bb)?;
    Some([
        bmul(y1234[0], inv_n),
        bmul(y1234[1], inv_n),
        bmul(y1234[2], inv_n),
        bmul(y1234[3], inv_n),
        bmul(y1234[4], inv_n),
    ])
}

impl Ext10 {
    pub const ZERO: Self = Self([0; 10]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

    #[inline(always)]
    pub const fn from_bb(x: u32) -> Self {
        Self([x, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub const fn basis(idx: usize) -> Self {
        let mut arr = [0u32; 10];
        arr[idx] = 1;
        Self(arr)
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        self.0 == [0; 10]
    }

    #[inline(always)]
    pub fn is_base(&self) -> bool {
        self.0[1..] == [0; 9]
    }

    #[inline(always)]
    pub fn is_canonical(&self) -> bool {
        self.0.iter().all(|&v| v < P_U32)
    }

    /// Basefield scalar times `Ext10` (`10` BabyBear multiplications).
    #[inline(always)]
    pub fn scale_bb(self, c: u32) -> Self {
        let cc = c as u64;
        Self([
            (((self.0[0] as u64) * cc) % P) as u32,
            (((self.0[1] as u64) * cc) % P) as u32,
            (((self.0[2] as u64) * cc) % P) as u32,
            (((self.0[3] as u64) * cc) % P) as u32,
            (((self.0[4] as u64) * cc) % P) as u32,
            (((self.0[5] as u64) * cc) % P) as u32,
            (((self.0[6] as u64) * cc) % P) as u32,
            (((self.0[7] as u64) * cc) % P) as u32,
            (((self.0[8] as u64) * cc) % P) as u32,
            (((self.0[9] as u64) * cc) % P) as u32,
        ])
    }

    #[inline]
    pub fn sq(self) -> Self {
        self * self
    }

    /// Quadratic-over-quintic tower inversion in `F_p[X]/(X^{10} - 11)` using 1 single `binv`.
    pub fn inv(self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let even = [self.0[0], self.0[2], self.0[4], self.0[6], self.0[8]];
        let odd = [self.0[1], self.0[3], self.0[5], self.0[7], self.0[9]];

        let e_sq = k5_mul(even, even);
        let o_sq = k5_mul(odd, odd);
        // `N_{Ext10 / K_5}(E + X O) = E^2 - V · O^2`, where `V · O^2 = (11 * o_sq[4], o_sq[0..4])`:
        let norm_k5 = [
            bsub(e_sq[0], bmul(W_EXT10, o_sq[4])),
            bsub(e_sq[1], o_sq[0]),
            bsub(e_sq[2], o_sq[1]),
            bsub(e_sq[3], o_sq[2]),
            bsub(e_sq[4], o_sq[3]),
        ];
        let inv_norm = k5_inv(norm_k5)?;
        let res_even = k5_mul(even, inv_norm);
        let neg_odd = [
            bneg(odd[0]),
            bneg(odd[1]),
            bneg(odd[2]),
            bneg(odd[3]),
            bneg(odd[4]),
        ];
        let res_odd = k5_mul(neg_odd, inv_norm);
        Some(Self([
            res_even[0],
            res_odd[0],
            res_even[1],
            res_odd[1],
            res_even[2],
            res_odd[2],
            res_even[3],
            res_odd[3],
            res_even[4],
            res_odd[4],
        ]))
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        for i in 0..10 {
            out[4 * i..4 * (i + 1)].copy_from_slice(&self.0[i].to_le_bytes());
        }
        out
    }

    #[inline]
    pub fn from_bytes(bytes: &[u8; 40]) -> Result<Self, String> {
        let mut c = [0u32; 10];
        for i in 0..10 {
            let v = u32::from_le_bytes(bytes[4 * i..4 * (i + 1)].try_into().unwrap());
            if v >= P_U32 {
                return Err(format!("non-canonical Ext10 limb {v} >= {P_U32}"));
            }
            c[i] = v;
        }
        Ok(Self(c))
    }
}

impl Add for Ext10 {
    type Output = Self;

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            badd(self.0[0], rhs.0[0]),
            badd(self.0[1], rhs.0[1]),
            badd(self.0[2], rhs.0[2]),
            badd(self.0[3], rhs.0[3]),
            badd(self.0[4], rhs.0[4]),
            badd(self.0[5], rhs.0[5]),
            badd(self.0[6], rhs.0[6]),
            badd(self.0[7], rhs.0[7]),
            badd(self.0[8], rhs.0[8]),
            badd(self.0[9], rhs.0[9]),
        ])
    }
}

impl Sub for Ext10 {
    type Output = Self;

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self([
            bsub(self.0[0], rhs.0[0]),
            bsub(self.0[1], rhs.0[1]),
            bsub(self.0[2], rhs.0[2]),
            bsub(self.0[3], rhs.0[3]),
            bsub(self.0[4], rhs.0[4]),
            bsub(self.0[5], rhs.0[5]),
            bsub(self.0[6], rhs.0[6]),
            bsub(self.0[7], rhs.0[7]),
            bsub(self.0[8], rhs.0[8]),
            bsub(self.0[9], rhs.0[9]),
        ])
    }
}

impl Neg for Ext10 {
    type Output = Self;

    #[inline(always)]
    fn neg(self) -> Self {
        Self([
            bneg(self.0[0]),
            bneg(self.0[1]),
            bneg(self.0[2]),
            bneg(self.0[3]),
            bneg(self.0[4]),
            bneg(self.0[5]),
            bneg(self.0[6]),
            bneg(self.0[7]),
            bneg(self.0[8]),
            bneg(self.0[9]),
        ])
    }
}

impl Mul for Ext10 {
    type Output = Self;

    /// Quadratic-over-quintic Karatsuba multiplication (`75` integer products, `0` inner reductions,
    /// `10` hardware `u64` constant-reciprocal reductions via `reduce_u128_bb`).
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let ea = [
            self.0[0] as u64,
            self.0[2] as u64,
            self.0[4] as u64,
            self.0[6] as u64,
            self.0[8] as u64,
        ];
        let oa = [
            self.0[1] as u64,
            self.0[3] as u64,
            self.0[5] as u64,
            self.0[7] as u64,
            self.0[9] as u64,
        ];
        let eb = [
            rhs.0[0] as u64,
            rhs.0[2] as u64,
            rhs.0[4] as u64,
            rhs.0[6] as u64,
            rhs.0[8] as u64,
        ];
        let ob = [
            rhs.0[1] as u64,
            rhs.0[3] as u64,
            rhs.0[5] as u64,
            rhs.0[7] as u64,
            rhs.0[9] as u64,
        ];
        let sa = [
            ea[0] + oa[0],
            ea[1] + oa[1],
            ea[2] + oa[2],
            ea[3] + oa[3],
            ea[4] + oa[4],
        ];
        let sb = [
            eb[0] + ob[0],
            eb[1] + ob[1],
            eb[2] + ob[2],
            eb[3] + ob[3],
            eb[4] + ob[4],
        ];

        let p0 = k5_mul_unreduced_u128(ea, eb);
        let p1 = k5_mul_unreduced_u128(oa, ob);
        let ps = k5_mul_unreduced_u128(sa, sb);

        Self([
            reduce_u128_bb(p0[0] + 11u128 * p1[4]),
            reduce_u128_bb(ps[0] - p0[0] - p1[0]),
            reduce_u128_bb(p0[1] + p1[0]),
            reduce_u128_bb(ps[1] - p0[1] - p1[1]),
            reduce_u128_bb(p0[2] + p1[1]),
            reduce_u128_bb(ps[2] - p0[2] - p1[2]),
            reduce_u128_bb(p0[3] + p1[2]),
            reduce_u128_bb(ps[3] - p0[3] - p1[3]),
            reduce_u128_bb(p0[4] + p1[3]),
            reduce_u128_bb(ps[4] - p0[4] - p1[4]),
        ])
    }
}

pub fn pack_ext10_slice(xs: &[Ext10], out: &mut Vec<u8>) {
    let mut flat = Vec::with_capacity(xs.len() * 10);
    for x in xs {
        flat.extend_from_slice(&x.0);
    }
    pack_bb_31b(&flat, out);
}

pub fn unpack_ext10_slice(
    cur: &mut ByteCursor<'_>,
    max_ext_len: usize,
) -> Result<Vec<Ext10>, String> {
    let max_felts = max_ext_len
        .checked_mul(10)
        .ok_or_else(|| "Ext10 max length overflow".to_string())?;
    let flat = unpack_bb_31b(cur, max_felts)?;
    if flat.len() % 10 != 0 {
        return Err("packed Ext10 slice not divisible by 10".into());
    }
    Ok(flat
        .as_chunks::<10>()
        .0
        .iter()
        .copied()
        .map(Ext10)
        .collect())
}

pub fn read_ext10_raw(cur: &mut ByteCursor<'_>) -> Result<Ext10, String> {
    let raw: [u8; 40] = cur.read_exact(40)?.try_into().unwrap();
    Ext10::from_bytes(&raw)
}

pub fn read_digest50(cur: &mut ByteCursor<'_>) -> Result<Digest400, String> {
    Ok(cur.read_exact(50)?.try_into().unwrap())
}

#[inline]
pub fn eq_lin_ext10(r: Ext10, x: Ext10) -> Ext10 {
    let one_m_r = Ext10::ONE.sub(r);
    let one_m_x = Ext10::ONE.sub(x);
    one_m_r.mul(one_m_x).add(r.mul(x))
}

pub fn eq_mle_ext10(z: &[Ext10], x: &[Ext10]) -> Ext10 {
    assert_eq!(z.len(), x.len());
    z.iter()
        .zip(x.iter())
        .fold(Ext10::ONE, |acc, (&zj, &xj)| acc.mul(eq_lin_ext10(zj, xj)))
}

pub fn build_eq_table_lsb_ext10(r: &[Ext10]) -> Vec<Ext10> {
    let k = r.len();
    if k == 0 {
        return vec![Ext10::ONE];
    }
    let mut tbl = Vec::with_capacity(1usize << k);
    tbl.push(Ext10::ONE.sub(r[0]));
    tbl.push(r[0]);
    for &ri in &r[1..] {
        let cur_len = tbl.len();
        for idx in 0..cur_len {
            let base = tbl[idx];
            let hi = base.mul(ri);
            let lo = base.sub(hi);
            tbl[idx] = lo;
            tbl.push(hi);
        }
    }
    tbl
}

#[inline]
pub fn eval_poly_ext10(coeffs: &[Ext10], x: Ext10) -> Ext10 {
    let mut acc = Ext10::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc.mul(x).add(c);
    }
    acc
}

#[inline]
pub fn eval_poly_ext10_at_bb(coeffs: &[Ext10], x: u32) -> Ext10 {
    let mut acc = Ext10::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc.scale_bb(x).add(c);
    }
    acc
}

/// Evaluate degree-`<= 3` polynomial from `{p(0), p(1), p(2), p(∞)}` at `x ∈ Ext10` (`0` inversions).
#[inline]
pub fn eval_cubic_zero_one_two_inf_ext10(
    p0: Ext10,
    p1: Ext10,
    p2: Ext10,
    p_inf: Ext10,
    x: Ext10,
) -> Ext10 {
    let six_c3 = p_inf.scale_bb(6);
    let two_p1 = p1.add(p1);
    let two_c2 = p2.sub(two_p1).add(p0).sub(six_c3);
    let c2 = two_c2.scale_bb(INV2_BB);
    let c1 = p1.sub(p0).sub(c2).sub(p_inf);
    let x2 = x.sq();
    let x3 = x2.mul(x);
    p0.add(c1.mul(x)).add(c2.mul(x2)).add(p_inf.mul(x3))
}

#[inline]
fn dot_ext10_bb_chunk(weights: &[Ext10], vals: &[u32]) -> [u128; 10] {
    let mut acc = [0u128; 10];
    for (&w, &v) in weights.iter().zip(vals.iter()) {
        if v != 0 {
            let vv = v as u128;
            for (slot, &wl) in acc.iter_mut().zip(w.0.iter()) {
                *slot += vv * (wl as u128);
            }
        }
    }
    acc
}

pub fn dot_ext10_bb(weights: &[Ext10], vals: &[u32]) -> Ext10 {
    assert_eq!(weights.len(), vals.len());
    let parts: Vec<[u128; 10]> = weights
        .chunks(4096)
        .zip(vals.chunks(4096))
        .collect::<Vec<_>>()
        .into_par_iter()
        .map(|(w, v)| dot_ext10_bb_chunk(w, v))
        .collect();
    let mut acc = [0u128; 10];
    for part in &parts {
        for (a, p) in acc.iter_mut().zip(part) {
            *a += p;
        }
    }
    Ext10(core::array::from_fn(|l| reduce_u128_bb(acc[l])))
}

pub fn mle_eval_bb_at_ext10(tab: &[u32], pt: &[Ext10]) -> Ext10 {
    assert_eq!(tab.len(), 1usize << pt.len());
    if pt.is_empty() {
        return Ext10::from_bb(tab[0] % P_U32);
    }
    let eq = build_eq_table_lsb_ext10(pt);
    dot_ext10_bb(&eq, tab)
}

/// Compute 50-byte (`400`-bit) NIST SP 800-185 `cSHAKE256(data, 400, "", customization)`.
#[inline]
pub fn cshake256_50(customization: &[u8], data: &[u8]) -> Digest400 {
    let mut h = CShake256::from_core(CShake256Core::new(customization));
    h.update(data);
    let mut reader = h.finalize_xof();
    let mut out = [0u8; 50];
    XofReader::read(&mut reader, &mut out);
    out
}

/// Node hashes of one tree. The sponge has absorbed the domain once for all of them.
struct NodeHasher<'a> {
    sponge: CShake256,
    tree_nonce: &'a [u8; 32],
}

impl NodeHasher<'_> {
    fn hash(&self, level: u8, idx: u32, left: &Digest400, right: &Digest400) -> Digest400 {
        let mut h = self.sponge.clone();
        h.update(self.tree_nonce);
        h.update(&[level]);
        h.update(&idx.to_le_bytes());
        h.update(left);
        h.update(right);
        let mut out = [0u8; 50];
        XofReader::read(&mut h.finalize_xof(), &mut out);
        out
    }
}

/// Deduplicated bottom-up 50-byte (`400`-bit) `cSHAKE256` Merkle multiproof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleMultiProof50 {
    pub aux_hashes: Vec<Digest400>,
}

impl MerkleMultiProof50 {
    /// Verify against `(domain, tree_nonce, expected_root, n_leaves)` and return the exact count
    /// of internal Merkle node hashes evaluated (`None` on failure).
    pub fn verify_counted(
        &self,
        domain: &[u8],
        tree_nonce: &[u8; 32],
        expected_root: &Digest400,
        n_leaves: usize,
        sorted_indices: &[usize],
        leaf_hashes: &[Digest400],
    ) -> Option<usize> {
        if !n_leaves.is_power_of_two()
            || sorted_indices.is_empty()
            || sorted_indices.len() != leaf_hashes.len()
        {
            return None;
        }
        for w in sorted_indices.windows(2) {
            if w[0] >= w[1] {
                return None;
            }
        }
        if *sorted_indices.last().unwrap() >= n_leaves {
            return None;
        }
        let num_levels = n_leaves.trailing_zeros() as usize;
        let nodes = NodeHasher {
            sponge: CShake256::from_core(CShake256Core::new(domain)),
            tree_nonce,
        };
        let mut cur_nodes: Vec<(usize, Digest400)> = sorted_indices
            .iter()
            .copied()
            .zip(leaf_hashes.iter().copied())
            .collect();
        let mut aux_pos = 0usize;
        let mut internal_hashes = 0usize;

        for level in 0..num_levels {
            let mut jobs: Vec<(usize, Digest400, Digest400)> =
                Vec::with_capacity(cur_nodes.len().div_ceil(2));
            let mut k = 0usize;
            while k < cur_nodes.len() {
                let (idx, hash) = cur_nodes[k];
                let sib = idx ^ 1;
                let (left, right) = if k + 1 < cur_nodes.len() && cur_nodes[k + 1].0 == sib {
                    let sh = cur_nodes[k + 1].1;
                    k += 2;
                    if (idx & 1) == 0 {
                        (hash, sh)
                    } else {
                        (sh, hash)
                    }
                } else {
                    if aux_pos >= self.aux_hashes.len() {
                        return None;
                    }
                    let sh = self.aux_hashes[aux_pos];
                    aux_pos += 1;
                    k += 1;
                    if (idx & 1) == 0 {
                        (hash, sh)
                    } else {
                        (sh, hash)
                    }
                };
                jobs.push((idx >> 1, left, right));
            }
            internal_hashes += jobs.len();
            cur_nodes = jobs
                .into_par_iter()
                .map(|(p, left, right)| (p, nodes.hash(level as u8, p as u32, &left, &right)))
                .collect();
        }

        if aux_pos == self.aux_hashes.len()
            && cur_nodes.len() == 1
            && &cur_nodes[0].1 == expected_root
        {
            Some(internal_hashes)
        } else {
            None
        }
    }

    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.aux_hashes.len() as u32).to_le_bytes());
        for h in &self.aux_hashes {
            out.extend_from_slice(h);
        }
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let cnt = cur.read_u32()? as usize;
        if cnt > 200_000 {
            return Err(format!(
                "MerkleMultiProof50 aux_hashes count {cnt} > 200000"
            ));
        }
        let mut aux_hashes = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            aux_hashes.push(read_digest50(cur)?);
        }
        Ok(Self { aux_hashes })
    }
}

/// Domain-separated 512-bit-state `cSHAKE256` Fiat–Shamir challenger over `Ext10` with exact
/// interactive round (`absorb -> squeeze` transition) and oracle-query accounting.
#[derive(Clone, Debug)]
pub struct Ext10Transcript {
    state: [u8; 64],
    squeeze_ctr: u64,
    has_unanswered_absorb: bool,
    interactive_rounds: usize,
    oracle_calls: usize,
}

impl Ext10Transcript {
    pub fn new(protocol_label: &[u8]) -> Self {
        let mut h = CShake256::from_core(CShake256Core::new(b"QW35-FS512-INIT-V2"));
        h.update(protocol_label);
        let mut reader = h.finalize_xof();
        let mut state = [0u8; 64];
        XofReader::read(&mut reader, &mut state);
        Self {
            state,
            squeeze_ctr: 0,
            has_unanswered_absorb: false,
            interactive_rounds: 0,
            oracle_calls: 1,
        }
    }

    #[inline]
    pub fn interactive_rounds(&self) -> usize {
        self.interactive_rounds
    }

    #[inline]
    pub fn oracle_calls(&self) -> usize {
        self.oracle_calls
    }

    /// Account for a parallel squeeze turn performed on a cloned `z_tr` at the current `self.state`.
    #[inline]
    pub fn record_parallel_squeeze_turn(&mut self, extra_oracle_calls: usize) {
        if self.has_unanswered_absorb {
            self.interactive_rounds += 1;
            self.has_unanswered_absorb = false;
        }
        self.oracle_calls += extra_oracle_calls;
    }

    #[inline]
    pub fn add_oracle_calls(&mut self, extra: usize) {
        self.oracle_calls += extra;
    }

    pub fn absorb_bytes(&mut self, label: &[u8], payload: &[u8]) {
        let mut h = CShake256::from_core(CShake256Core::new(b"QW35-FS512-ABSORB-V2"));
        h.update(&self.state);
        h.update(&(label.len() as u32).to_le_bytes());
        h.update(label);
        h.update(&(payload.len() as u64).to_le_bytes());
        h.update(payload);
        let mut reader = h.finalize_xof();
        XofReader::read(&mut reader, &mut self.state);
        self.squeeze_ctr = 0;
        self.has_unanswered_absorb = true;
        self.oracle_calls += 1;
    }

    #[inline]
    pub fn absorb_u32(&mut self, label: &[u8], v: u32) {
        self.absorb_bytes(label, &v.to_le_bytes());
    }

    #[inline]
    pub fn absorb_nonce32(&mut self, label: &[u8], nonce: &[u8; 32]) {
        self.absorb_bytes(label, nonce);
    }

    #[inline]
    pub fn absorb_digest50(&mut self, label: &[u8], root: &Digest400) {
        self.absorb_bytes(label, root);
    }

    #[inline]
    pub fn absorb_ext10(&mut self, label: &[u8], x: Ext10) {
        self.absorb_bytes(label, &x.to_bytes());
    }

    pub fn absorb_ext10_slice(&mut self, label: &[u8], xs: &[Ext10]) {
        let mut buf = Vec::with_capacity(xs.len() * 40);
        for &x in xs {
            buf.extend_from_slice(&x.to_bytes());
        }
        self.absorb_bytes(label, &buf);
    }

    fn xof_reader(&mut self, label: &[u8]) -> sha3::CShake256Reader {
        if self.has_unanswered_absorb {
            self.interactive_rounds += 1;
            self.has_unanswered_absorb = false;
        }
        let mut h = CShake256::from_core(CShake256Core::new(b"QW35-FS512-SQUEEZE-V2"));
        h.update(&self.state);
        h.update(&self.squeeze_ctr.to_le_bytes());
        h.update(&(label.len() as u32).to_le_bytes());
        h.update(label);
        self.squeeze_ctr += 1;
        self.oracle_calls += 1;
        h.finalize_xof()
    }

    #[inline]
    fn sample_bb_from_reader(reader: &mut sha3::CShake256Reader) -> u32 {
        let mut buf = [0u8; 4];
        loop {
            XofReader::read(reader, &mut buf);
            let cand = u32::from_le_bytes(buf) & 0x7FFF_FFFF;
            if cand < P_U32 {
                return cand;
            }
        }
    }

    /// Squeeze an unbiased 309.07-bit challenge in `Ext10` (`nonzero = true` rejects `0`).
    pub fn squeeze_ext10(&mut self, label: &[u8], nonzero: bool) -> Ext10 {
        let mut reader = self.xof_reader(label);
        loop {
            let limbs = core::array::from_fn(|_| Self::sample_bb_from_reader(&mut reader));
            let elem = Ext10(limbs);
            if !nonzero || !elem.is_zero() {
                return elem;
            }
        }
    }

    /// Squeeze `Ext10 \ {0, 1}`.
    pub fn squeeze_non_binary_ext10(&mut self, label: &[u8]) -> Ext10 {
        let mut reader = self.xof_reader(label);
        loop {
            let limbs = core::array::from_fn(|_| Self::sample_bb_from_reader(&mut reader));
            let elem = Ext10(limbs);
            if !elem.is_zero() && elem != Ext10::ONE {
                return elem;
            }
        }
    }

    /// Squeeze `Ext10 \ F_p` (`!elem.is_base()`, size `p^{10} - p > 2^{309.068}`).
    pub fn squeeze_non_base_ext10(&mut self, label: &[u8]) -> Ext10 {
        let mut reader = self.xof_reader(label);
        loop {
            let limbs = core::array::from_fn(|_| Self::sample_bb_from_reader(&mut reader));
            let elem = Ext10(limbs);
            if !elem.is_base() {
                return elem;
            }
        }
    }

    /// Squeeze `len` unbiased challenges in `Ext10` from a single XOF stream (`1` oracle call).
    pub fn squeeze_ext10_vec(&mut self, label: &[u8], len: usize, nonzero: bool) -> Vec<Ext10> {
        let mut reader = self.xof_reader(label);
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            loop {
                let limbs = core::array::from_fn(|_| Self::sample_bb_from_reader(&mut reader));
                let elem = Ext10(limbs);
                if !nonzero || !elem.is_zero() {
                    out.push(elem);
                    break;
                }
            }
        }
        out
    }

    /// Squeeze `count` distinct sorted indices in `[0, domain_size)` (`domain_size` a power of two).
    pub fn squeeze_distinct_indices(
        &mut self,
        label: &[u8],
        domain_size: usize,
        count: usize,
    ) -> Vec<usize> {
        assert!(domain_size.is_power_of_two() && count <= domain_size);
        let mask = domain_size - 1;
        let mut reader = self.xof_reader(label);
        let mut chosen = Vec::with_capacity(count);
        let mut seen = BTreeSet::new();
        let mut buf = [0u8; 4];
        while chosen.len() < count {
            XofReader::read(&mut reader, &mut buf);
            let idx = (u32::from_le_bytes(buf) as usize) & mask;
            if seen.insert(idx) {
                chosen.push(idx);
            }
        }
        chosen.sort_unstable();
        chosen
    }
}
