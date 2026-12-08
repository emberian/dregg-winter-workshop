//! Riesel-61 prime field `Fp61` (`p61 = 2^61 - 2^54 + 1 = 2287828610704211969`),
//! multiplier-free quintic extension `B61Ext5 = Fp61[X]/(X^5 - X - 5)` re-exported directly from
//! `hfhss-wire::fp61` (`dsig-field`), and batched 3-custodian SPDZ linear MAC verifier
//! (`1 / p61^5 < 2^-304` soundness).

pub use hfhss_wire::fp61::{
    add_p61 as fp61_add, from_i64_p61 as fp61_from_i64, mul_p61 as fp61_mul,
    neg_p61 as fp61_neg, reduce_p61_lt_2p61sq, reduce_p61_u128 as fp61_reduce128,
    sub_p61 as fp61_sub, Ext5 as B61Ext5, Fp, P61,
};

/// `x mod p61` for a `u64`.
#[inline(always)]
pub fn fp61_reduce_u64(x: u64) -> u64 {
    reduce_p61_lt_2p61sq(x as u128)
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
pub fn fp61_pow(b: u64, e: u64) -> u64 {
    Fp::new(b).pow(e).value()
}

/// `3^((p61 - 1) / 4096)`, a primitive `4096`-th root of unity (`3` generates `Fp61^*`, and
/// `p61 - 1 = 127 * 2^54`). `omega4096` in `lean/Hfhss/MaskBinding.lean`.
pub const OMEGA_4096: u64 = Fp::two_adic_generator(12).value();

/// Primitive `2^k_bits`-th root of unity `OMEGA_4096^(2^(12 - k_bits))`, `k_bits <= 12`.
pub fn fp61_root_of_unity(k_bits: usize) -> u64 {
    assert!(k_bits <= 12, "Fp61 roots of unity are tabulated up to order 2^12");
    Fp::two_adic_generator(k_bits).value()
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
            mac: [self.mac[0] + rhs.mac[0], self.mac[1] + rhs.mac[1], self.mac[2] + rhs.mac[2]],
        }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self {
            val: [fp61_sub(self.val[0], rhs.val[0]), fp61_sub(self.val[1], rhs.val[1]), fp61_sub(self.val[2], rhs.val[2])],
            mac: [self.mac[0] - rhs.mac[0], self.mac[1] - rhs.mac[1], self.mac[2] - rhs.mac[2]],
        }
    }

    #[inline]
    pub fn add_public(self, pub_c: u64, alpha_shares: &[B61Ext5; 3]) -> Self {
        let c = fp61_reduce_u64(pub_c);
        Self {
            val: [fp61_add(self.val[0], c), self.val[1], self.val[2]],
            mac: [
                self.mac[0] + alpha_shares[0].mul_base_u64(c),
                self.mac[1] + alpha_shares[1].mul_base_u64(c),
                self.mac[2] + alpha_shares[2].mul_base_u64(c),
            ],
        }
    }

    #[inline]
    pub fn scale(self, s: u64) -> Self {
        Self {
            val: [fp61_mul(self.val[0], s), fp61_mul(self.val[1], s), fp61_mul(self.val[2], s)],
            mac: [
                self.mac[0].mul_base_u64(s),
                self.mac[1].mul_base_u64(s),
                self.mac[2].mul_base_u64(s),
            ],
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
