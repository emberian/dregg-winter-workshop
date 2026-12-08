// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Solana-L1-only strict Ed25519 point validation for host-side checks of keys that Solana's
//! `Ed25519SigVerify` precompile will later verify (stream-receipt and query-authorization
//! signers of a bond-direct dispute, anon-pool attesters). Off-chain protocol identities use `Ed448` (`dregg_id`); this module exists only
//! because Solana L1 mandates Ed25519 for those keys. On-chain code uses `sol_curve_group_op`.

const MASK51: u64 = (1u64 << 51) - 1;

/// Element of `GF(2^255 - 19)` in bounded radix-`2^51` limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fe([u64; 5]);

const FE_ZERO: Fe = Fe([0, 0, 0, 0, 0]);
const FE_ONE: Fe = Fe([1, 0, 0, 0, 0]);

const fn fe_from_le_unchecked(bytes: &[u8; 32]) -> Fe {
    let w0 = u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    let w1 = u64::from_le_bytes([
        bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ]);
    let w2 = u64::from_le_bytes([
        bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
    ]);
    let w3 = u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]);
    Fe([
        w0 & MASK51,
        ((w0 >> 51) | (w1 << 13)) & MASK51,
        ((w1 >> 38) | (w2 << 26)) & MASK51,
        ((w2 >> 25) | (w3 << 39)) & MASK51,
        (w3 >> 12) & MASK51,
    ])
}

/// `d = -121665 / 121666 mod (2^255 - 19)`.
const FE_D: Fe = Fe([
    0x0003_4dca_1359_78a3,
    0x0001_a828_3b15_6ebd,
    0x0005_e7a2_6001_c029,
    0x0007_39c6_63a0_3cbb,
    0x0005_2036_cee2_b6ff,
]);

/// `sqrt(-1) = 2^((p - 1) / 4) mod (2^255 - 19)`.
const FE_SQRT_M1: Fe = Fe([
    0x0006_1b27_4a0e_a0b0,
    0x0000_d5a5_fc8f_189d,
    0x0007_ef5e_9cbd_0c60,
    0x0007_8595_a680_4c9e,
    0x0002_b832_4804_fc1d,
]);

impl Fe {
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        const BIAS0: u64 = 8 * ((1u64 << 51) - 19);
        const BIAS: u64 = 8 * ((1u64 << 51) - 1);
        let mut t0 = (self.0[0] + BIAS0) - rhs.0[0];
        let mut t1 = (self.0[1] + BIAS) - rhs.0[1];
        let mut t2 = (self.0[2] + BIAS) - rhs.0[2];
        let mut t3 = (self.0[3] + BIAS) - rhs.0[3];
        let mut t4 = (self.0[4] + BIAS) - rhs.0[4];
        t1 += t0 >> 51;
        t0 &= MASK51;
        t2 += t1 >> 51;
        t1 &= MASK51;
        t3 += t2 >> 51;
        t2 &= MASK51;
        t4 += t3 >> 51;
        t3 &= MASK51;
        t0 += 19 * (t4 >> 51);
        t4 &= MASK51;
        t1 += t0 >> 51;
        t0 &= MASK51;
        Self([t0, t1, t2, t3, t4])
    }

    #[inline(always)]
    fn neg(self) -> Self {
        FE_ZERO.sub(self)
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let b1_19 = (b[1] as u128) * 19;
        let b2_19 = (b[2] as u128) * 19;
        let b3_19 = (b[3] as u128) * 19;
        let b4_19 = (b[4] as u128) * 19;

        let c0 = (a[0] as u128) * (b[0] as u128)
            + (a[1] as u128) * b4_19
            + (a[2] as u128) * b3_19
            + (a[3] as u128) * b2_19
            + (a[4] as u128) * b1_19;
        let mut c1 = (a[0] as u128) * (b[1] as u128)
            + (a[1] as u128) * (b[0] as u128)
            + (a[2] as u128) * b4_19
            + (a[3] as u128) * b3_19
            + (a[4] as u128) * b2_19;
        let mut c2 = (a[0] as u128) * (b[2] as u128)
            + (a[1] as u128) * (b[1] as u128)
            + (a[2] as u128) * (b[0] as u128)
            + (a[3] as u128) * b4_19
            + (a[4] as u128) * b3_19;
        let mut c3 = (a[0] as u128) * (b[3] as u128)
            + (a[1] as u128) * (b[2] as u128)
            + (a[2] as u128) * (b[1] as u128)
            + (a[3] as u128) * (b[0] as u128)
            + (a[4] as u128) * b4_19;
        let mut c4 = (a[0] as u128) * (b[4] as u128)
            + (a[1] as u128) * (b[3] as u128)
            + (a[2] as u128) * (b[2] as u128)
            + (a[3] as u128) * (b[1] as u128)
            + (a[4] as u128) * (b[0] as u128);

        c1 += c0 >> 51;
        let r0_pre = (c0 as u64) & MASK51;
        c2 += c1 >> 51;
        let mut r1 = (c1 as u64) & MASK51;
        c3 += c2 >> 51;
        let mut r2 = (c2 as u64) & MASK51;
        c4 += c3 >> 51;
        let r3 = (c3 as u64) & MASK51;
        let carry = (c4 >> 51) as u64;
        let r4 = (c4 as u64) & MASK51;

        let r0_wide = r0_pre + carry * 19;
        let r0 = r0_wide & MASK51;
        let r1_wide = r1 + (r0_wide >> 51);
        r1 = r1_wide & MASK51;
        r2 += r1_wide >> 51;

        Self([r0, r1, r2, r3, r4])
    }

    #[inline(never)]
    fn mul_noinline(self, rhs: Self) -> Self {
        self.mul(rhs)
    }

    #[inline(always)]
    fn sq(self) -> Self {
        let a = self.0;
        let a0_2 = (a[0] as u128) << 1;
        let a1_2 = (a[1] as u128) << 1;
        let a1_38 = (a[1] as u128) * 38;
        let a2_38 = (a[2] as u128) * 38;
        let a3_38 = (a[3] as u128) * 38;
        let a3_19 = (a[3] as u128) * 19;
        let a4_19 = (a[4] as u128) * 19;

        let c0 = (a[0] as u128) * (a[0] as u128)
            + a1_38 * (a[4] as u128)
            + a2_38 * (a[3] as u128);
        let mut c1 = a0_2 * (a[1] as u128)
            + a2_38 * (a[4] as u128)
            + a3_19 * (a[3] as u128);
        let mut c2 = a0_2 * (a[2] as u128)
            + (a[1] as u128) * (a[1] as u128)
            + a3_38 * (a[4] as u128);
        let mut c3 = a0_2 * (a[3] as u128)
            + a1_2 * (a[2] as u128)
            + a4_19 * (a[4] as u128);
        let mut c4 = a0_2 * (a[4] as u128)
            + a1_2 * (a[3] as u128)
            + (a[2] as u128) * (a[2] as u128);

        c1 += c0 >> 51;
        let r0_pre = (c0 as u64) & MASK51;
        c2 += c1 >> 51;
        let mut r1 = (c1 as u64) & MASK51;
        c3 += c2 >> 51;
        let mut r2 = (c2 as u64) & MASK51;
        c4 += c3 >> 51;
        let r3 = (c3 as u64) & MASK51;
        let carry = (c4 >> 51) as u64;
        let r4 = (c4 as u64) & MASK51;

        let r0_wide = r0_pre + carry * 19;
        let r0 = r0_wide & MASK51;
        let r1_wide = r1 + (r0_wide >> 51);
        r1 = r1_wide & MASK51;
        r2 += r1_wide >> 51;

        Self([r0, r1, r2, r3, r4])
    }

    #[inline(never)]
    fn sq_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sq();
        }
        self
    }

    /// `self^((p - 5) / 8) = self^(2^252 - 3) mod p`.
    #[inline(never)]
    fn pow_p58(self) -> Self {
        let x2 = self.sq_n(1).mul_noinline(self);
        let x4 = x2.sq_n(2).mul_noinline(x2);
        let x5 = x4.sq_n(1).mul_noinline(self);
        let x10 = x5.sq_n(5).mul_noinline(x5);
        let x20 = x10.sq_n(10).mul_noinline(x10);
        let x25 = x20.sq_n(5).mul_noinline(x5);
        let x50 = x25.sq_n(25).mul_noinline(x25);
        let x100 = x50.sq_n(50).mul_noinline(x50);
        let x200 = x100.sq_n(100).mul_noinline(x100);
        let x250 = x200.sq_n(50).mul_noinline(x50);
        x250.sq_n(2).mul_noinline(self)
    }

    fn to_bytes(self) -> [u8; 32] {
        let mut l = self.0;
        for _ in 0..2 {
            l[1] += l[0] >> 51;
            l[0] &= MASK51;
            l[2] += l[1] >> 51;
            l[1] &= MASK51;
            l[3] += l[2] >> 51;
            l[2] &= MASK51;
            l[4] += l[3] >> 51;
            l[3] &= MASK51;
            l[0] += 19 * (l[4] >> 51);
            l[4] &= MASK51;
        }
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;

        l[0] += 19 * q;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[4] &= MASK51;

        let mut out = [0u8; 32];
        let w0 = l[0] | (l[1] << 51);
        let w1 = (l[1] >> 13) | (l[2] << 38);
        let w2 = (l[2] >> 26) | (l[3] << 25);
        let w3 = (l[3] >> 39) | (l[4] << 12);
        out[0..8].copy_from_slice(&w0.to_le_bytes());
        out[8..16].copy_from_slice(&w1.to_le_bytes());
        out[16..24].copy_from_slice(&w2.to_le_bytes());
        out[24..32].copy_from_slice(&w3.to_le_bytes());
        out
    }

    fn from_canonical_bytes(bytes: &[u8; 32]) -> Option<Self> {
        if (bytes[31] >> 7) != 0 {
            return None;
        }
        let fe = fe_from_le_unchecked(bytes);
        if &fe.to_bytes() != bytes {
            return None;
        }
        Some(fe)
    }

    fn is_zero(self) -> bool {
        self.to_bytes() == [0u8; 32]
    }

    fn eq_mod_p(self, rhs: Self) -> bool {
        self.sub(rhs).is_zero()
    }
}

/// Edwards25519 point in projective `(X : Y : Z)` coordinates.
#[derive(Clone, Copy, Debug)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
}

impl ExtPoint {
    #[inline(never)]
    fn double(self) -> Self {
        let a = self.x.sq();
        let b = self.y.sq();
        let c = self.z.sq();
        let c2 = c.add(c);
        let xpy = self.x.add(self.y).sq();
        let e = xpy.sub(a.add(b));
        let g = b.sub(a);
        let f = g.sub(c2);
        let h = FE_ZERO.sub(a.add(b));
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
        }
    }

    fn is_identity(&self) -> bool {
        self.x.is_zero() && self.y.eq_mod_p(self.z)
    }

    fn is_small_order(&self) -> bool {
        self.double().double().double().is_identity()
    }

    #[inline(never)]
    fn decompress_canonical(bytes: &[u8; 32]) -> Option<Self> {
        let sign = (bytes[31] >> 7) & 1;
        let mut y_bytes = *bytes;
        y_bytes[31] &= 0x7f;
        let y = Fe::from_canonical_bytes(&y_bytes)?;

        let y2 = y.sq_n(1);
        let u = y2.sub(FE_ONE);
        let v = y2.mul_noinline(FE_D).add(FE_ONE);
        let v3 = v.sq_n(1).mul_noinline(v);
        let v7 = v3.sq_n(1).mul_noinline(v);
        let uv7 = u.mul_noinline(v7);
        let mut x = u.mul_noinline(v3).mul_noinline(uv7.pow_p58());

        let vx2 = v.mul_noinline(x.sq_n(1));
        if !vx2.eq_mod_p(u) {
            if vx2.eq_mod_p(u.neg()) {
                x = x.mul_noinline(FE_SQRT_M1);
            } else {
                return None;
            }
        }
        let x_bytes = x.to_bytes();
        if x_bytes == [0u8; 32] && sign == 1 {
            return None;
        }
        if (x_bytes[0] & 1) != sign {
            x = x.neg();
        }
        Some(Self {
            x,
            y,
            z: FE_ONE,
        })
    }
}

/// True iff `bytes` is a canonical encoding of a point on Edwards25519.
pub fn ed25519_is_on_curve(bytes: &[u8; 32]) -> bool {
    ExtPoint::decompress_canonical(bytes).is_some()
}

/// Canonical, decompressible Edwards25519 point outside the small-order subgroup.
pub fn strict_point(bytes: &[u8; 32]) -> bool {
    ExtPoint::decompress_canonical(bytes).is_some_and(|p| !p.is_small_order())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::VerifyingKey;

    #[test]
    fn strict_point_matches_dalek_strict_key_rules() {
        let mut st = 0x0123_4567_89ab_cdefu64;
        let mut accepted = 0;
        for i in 0..4096 {
            let mut b = [0u8; 32];
            for chunk in b.chunks_exact_mut(8) {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                chunk.copy_from_slice(&st.to_le_bytes());
            }
            if i % 7 == 0 {
                b[31] |= 0x7f; // exercise non-canonical y >= p
            }
            let ours = strict_point(&b);
            let y_canonical = {
                let mut y = b;
                y[31] &= 0x7f;
                Fe::from_canonical_bytes(&y).is_some()
            };
            let dalek = y_canonical && VerifyingKey::from_bytes(&b).is_ok_and(|k| !k.is_weak());
            assert_eq!(ours, dalek, "{b:02x?}");
            accepted += usize::from(ours);
        }
        assert!(accepted > 1000);
        let mut identity = [0u8; 32];
        identity[0] = 1;
        assert!(!strict_point(&identity));
        assert!(ed25519_is_on_curve(&identity));
        let base = ed25519_dalek::SigningKey::from_bytes(&[7u8; 32]).verifying_key();
        assert!(strict_point(base.as_bytes()));
    }
}
