//! Riesel-61 prime field `Fp61` (`p61 = 2^61 - 2^54 + 1 = 2287828610704211969`),
//! multiplier-free quintic extension `B61Ext5 = Fp61[X]/(X^5 - X - 5)`, and
//! batched 3-custodian SPDZ linear MAC verifier (`1 / p61^5 < 2^-304` soundness).

use crate::turboshake::turboshake128;

pub const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1;

#[inline]
pub fn fp61_add(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    let s = a + b;
    if s >= P61 { s - P61 } else { s }
}

#[inline]
pub fn fp61_sub(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    if a >= b { a - b } else { a + P61 - b }
}

#[inline]
pub fn fp61_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { P61 - a }
}

const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u128 = (1u128 << 61) - 1;
const TWO_P61: u64 = 2 * P61;

/// Multiplier-free shift-subtract reduction, exact on `x <= 2 p61^2 + (2^54 - 1) p61 - 1`
/// (`riesel_series_exact_domain`, `lean/Hfhss/DeepSoundness.lean`). The quotient
/// `q = floor(x / p61)` is the geometric series `u (1 + 2^-7 + 2^-14 + ...)` in `u = x >> 61`, summed with
/// three shift-adds; every product `a * b` of two reduced elements lies in the domain.
#[inline(always)]
pub fn reduce_p61_lt_2p61sq(x: u128) -> u64 {
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u + c1;
    let t1 = s + (s >> 7);
    let t2 = t1 + (t1 >> 14);
    let t3 = t2 + (t2 >> 28);
    let q_sub = (t3 + (t3 >> 56)) >> 7;
    let q = u + q_sub;
    let r = (s + q_sub) - (q_sub << 7);
    let z = (r << 54) + c0 + TWO_P61 - q;
    let z1 = if z >= TWO_P61 { z - TWO_P61 } else { z };
    if z1 >= P61 { z1 - P61 } else { z1 }
}

/// Exact reduction of any `z: u128`: one `2^61 = 2^54 - 1 (mod p61)` pre-fold brings `z` below
/// `2^61 + 2^121 < 2 p61^2`, then [`reduce_p61_lt_2p61sq`]. No division, no multiplication.
#[inline(always)]
pub fn fp61_reduce128(z: u128) -> u64 {
    let h = z >> 61;
    reduce_p61_lt_2p61sq((z & MASK61) + (h << 54) - h)
}

/// `x mod p61` for a `u64`.
#[inline(always)]
pub fn fp61_reduce_u64(x: u64) -> u64 {
    reduce_p61_lt_2p61sq(x as u128)
}

#[inline(always)]
pub fn fp61_mul(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    reduce_p61_lt_2p61sq((a as u128) * (b as u128))
}

/// `sum_i a[i] * b[i] mod p61` for reduced inputs: products accumulate lazily in `u128`, one reduction per
/// 32 products (`32 (p61 - 1)^2 < 2^127`, so the running sum never wraps).
#[inline]
pub fn fp61_dot_lazy(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = 0u64;
    for (ca, cb) in a.chunks(32).zip(b.chunks(32)) {
        let mut s = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            s += (x as u128) * (y as u128);
        }
        acc = fp61_add(acc, fp61_reduce128(s));
    }
    acc
}

/// `sum_i v[i] * tab[(i + rot) mod tab.len()]`: the rotated table is read as two contiguous spans
/// `tab[rot..]` and `tab[..rot]`, each a lazy [`fp61_dot_lazy`] (no wrapped gather, no per-product reduce).
#[inline]
pub fn fp61_dot_rot(v: &[u64], tab: &[u64], rot: usize) -> u64 {
    let k = tab.len();
    debug_assert_eq!(v.len(), k);
    let rot = rot % k;
    let (head, tail) = tab.split_at(rot);
    let (v_lo, v_hi) = v.split_at(k - rot);
    fp61_add(fp61_dot_lazy(v_lo, tail), fp61_dot_lazy(v_hi, head))
}

#[inline]
pub fn fp61_from_i64(v: i64) -> u64 {
    if v >= 0 { fp61_reduce_u64(v as u64) } else { fp61_neg(fp61_reduce_u64(v.unsigned_abs())) }
}

/// `b^e mod p61` by square-and-multiply.
pub fn fp61_pow(mut b: u64, mut e: u64) -> u64 {
    let mut acc = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            acc = fp61_mul(acc, b);
        }
        b = fp61_mul(b, b);
        e >>= 1;
    }
    acc
}

/// `3^((p61 - 1) / 4096)`, a primitive `4096`-th root of unity (`3` generates `Fp61^*`, and
/// `p61 - 1 = 127 * 2^54`). `omega4096` in `lean/Hfhss/MaskBinding.lean`.
pub const OMEGA_4096: u64 = 549_255_990_970_919_638;

/// Primitive `2^k_bits`-th root of unity `OMEGA_4096^(2^(12 - k_bits))`, `k_bits <= 12`.
pub fn fp61_root_of_unity(k_bits: usize) -> u64 {
    assert!(k_bits <= 12, "Fp61 roots of unity are tabulated up to order 2^12");
    fp61_pow(OMEGA_4096, 1u64 << (12 - k_bits))
}

/// Element of `B61Ext5 = Fp61[X] / (X^5 - X - 5)` (`|B61Ext5| = p61^5 > 2^304`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct B61Ext5(pub [u64; 5]);

#[allow(clippy::should_implement_trait)]
impl B61Ext5 {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline]
    pub fn from_base(c0: u64) -> Self { Self([fp61_reduce_u64(c0), 0, 0, 0, 0]) }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| fp61_add(self.0[i], rhs.0[i])))
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| fp61_sub(self.0[i], rhs.0[i])))
    }

    #[inline]
    pub fn scale_base(self, s: u64) -> Self {
        let s = fp61_reduce_u64(s);
        Self(std::array::from_fn(|i| fp61_mul(self.0[i], s)))
    }

    /// Multiplier-free degree-8 -> degree-4 reduction modulo `X^5 - X - 5`.
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let mut c = [0u128; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += (self.0[i] as u128) * (rhs.0[j] as u128);
            }
        }
        let mut r = [0u64; 9];
        for k in 0..9 { r[k] = fp61_reduce128(c[k]); }
        let mul5 = |v: u64| fp61_reduce128((v as u128) * 5);
        Self([
            fp61_add(r[0], mul5(r[5])),
            fp61_add(fp61_add(r[1], r[5]), mul5(r[6])),
            fp61_add(fp61_add(r[2], r[6]), mul5(r[7])),
            fp61_add(fp61_add(r[3], r[7]), mul5(r[8])),
            fp61_add(r[4], r[8]),
        ])
    }

    pub fn from_seed(seed: &[u8], tag: u64) -> Self {
        let mut inp = Vec::with_capacity(seed.len() + 8);
        inp.extend_from_slice(seed);
        inp.extend_from_slice(&tag.to_le_bytes());
        let mut raw = [0u8; 80];
        turboshake128(&inp, 0x1F, &mut raw);
        let mut o = [0u64; 5];
        for i in 0..5 {
            let w = u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap());
            o[i] = fp61_reduce128(w);
        }
        Self(o)
    }
}

/// 3-custodian authenticated share `[v]` over `Fp61` with `B61Ext5` SPDZ MAC (`sum mac_i = alpha * sum val_i`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthShare3 {
    pub val: [u64; 3],
    pub mac: [B61Ext5; 3],
}

#[allow(clippy::should_implement_trait)]
impl AuthShare3 {
    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self {
            val: [fp61_add(self.val[0], rhs.val[0]), fp61_add(self.val[1], rhs.val[1]), fp61_add(self.val[2], rhs.val[2])],
            mac: [self.mac[0].add(rhs.mac[0]), self.mac[1].add(rhs.mac[1]), self.mac[2].add(rhs.mac[2])],
        }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self {
            val: [fp61_sub(self.val[0], rhs.val[0]), fp61_sub(self.val[1], rhs.val[1]), fp61_sub(self.val[2], rhs.val[2])],
            mac: [self.mac[0].sub(rhs.mac[0]), self.mac[1].sub(rhs.mac[1]), self.mac[2].sub(rhs.mac[2])],
        }
    }

    #[inline]
    pub fn add_public(self, pub_c: u64, alpha_shares: &[B61Ext5; 3]) -> Self {
        let c = fp61_reduce_u64(pub_c);
        Self {
            val: [fp61_add(self.val[0], c), self.val[1], self.val[2]],
            mac: [self.mac[0].add(alpha_shares[0].scale_base(c)), self.mac[1].add(alpha_shares[1].scale_base(c)), self.mac[2].add(alpha_shares[2].scale_base(c))],
        }
    }

    #[inline]
    pub fn scale(self, s: u64) -> Self {
        Self {
            val: [fp61_mul(self.val[0], s), fp61_mul(self.val[1], s), fp61_mul(self.val[2], s)],
            mac: [self.mac[0].scale_base(s), self.mac[1].scale_base(s), self.mac[2].scale_base(s)],
        }
    }
}

#[cfg(test)]
mod reduce_tests {
    use super::*;

    /// `OMEGA_4096 = 3^((p61 - 1) / 4096)`, and every `fp61_root_of_unity(k)` has order exactly `2^k`.
    #[test]
    fn roots_of_unity_are_primitive() {
        assert_eq!(OMEGA_4096, fp61_pow(3, (P61 - 1) / 4096));
        assert_eq!(fp61_pow(3, (P61 - 1) / 2), P61 - 1, "3 is a non-residue");
        for k in 1..=12usize {
            let w = fp61_root_of_unity(k);
            assert_eq!(fp61_pow(w, 1 << k), 1, "k = {k}");
            assert_eq!(fp61_pow(w, 1 << (k - 1)), P61 - 1, "k = {k}: omega^(K/2) = -1");
        }
        assert_eq!(fp61_root_of_unity(0), 1);
    }

    #[test]
    fn shift_reducer_matches_rem_on_edges_and_stream() {
        let pm = P61 as u128;
        let mut edges: Vec<u128> = vec![0, 1, pm - 1, pm, pm + 1, 2 * pm - 1, 2 * pm, (pm - 1) * (pm - 1), u64::MAX as u128, u128::MAX, u128::MAX - 1, 1u128 << 127, (1u128 << 122) - 1];
        for k in 0..64 { edges.push(1u128 << (2 * k)); edges.push((1u128 << (2 * k)) - 1); }
        let mut x = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834u128;
        for _ in 0..200_000 {
            x ^= x << 13; x ^= x >> 7; x ^= x << 17;
            edges.push(x);
            edges.push(x % (pm * pm));
        }
        for &z in &edges {
            assert_eq!(fp61_reduce128(z) as u128, z % pm, "z = {z}");
            if z <= (pm - 1) * (pm - 1) { assert_eq!(reduce_p61_lt_2p61sq(z) as u128, z % pm); }
        }
        for &v in &[i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX, -(P61 as i64), P61 as i64] {
            assert_eq!(fp61_from_i64(v) as i128, (v as i128).rem_euclid(P61 as i128));
        }
    }

    #[test]
    fn lazy_rotated_dot_matches_wrapped_scalar_gather() {
        let k = 256;
        let v: Vec<u64> = (0..k as u64).map(|i| fp61_reduce_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)) ).map(|x| P61 - 1 - (x % 7)).collect();
        let t: Vec<u64> = (0..k as u64).map(|i| P61 - 1 - i).collect();
        for rot in [0usize, 1, 5, 127, 255] {
            let want = (0..k).fold(0u64, |s, i| fp61_add(s, fp61_mul(v[i], t[(i + rot) % k])));
            assert_eq!(fp61_dot_rot(&v, &t, rot), want);
        }
    }
}
