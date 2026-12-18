//! Native NIST P-256 base field `F_{p_256}` and quadratic extension `F_{p_256^2} = F[i]/(i^2 + 1)`.
//!
//! `p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`:
//! * `p_256 ≡ 3 (mod 4)`, so `-1` is a quadratic non-residue and `F_{p_256^2} = F[i]/(i^2 + 1)`.
//! * `p_256 ≡ -1 (mod 2^64)`, so `-p_256^{-1} ≡ 1 (mod 2^64)` — Montgomery reduction uses
//!   zero multiplications (`m * p_256` decomposes into pure 32-bit shifts and additions/subtractions).
//! * `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)`, so `C(F_{p_256})` has 2-adicity `96`.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use dsig_field::Transcript;

use crate::domain::FoldDomain;
use crate::field::{PrimeField, Scalar};

/// `p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1` (little-endian 64-bit limbs).
pub const P256_MODULUS: [u64; 4] = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

/// Group order `n` of NIST P-256 (little-endian 64-bit limbs).
pub const P256_ORDER_N: [u64; 4] = [
    0xf3b9_cac2_fc63_2551,
    0xbce6_faad_a717_9e84,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_0000_0000,
];

/// `R = 2^256 mod p_256`.
const MONT_R: [u64; 4] = [
    0x0000_0000_0000_0001,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_fffe,
];

/// `R^2 = 2^512 mod p_256`.
const MONT_R2: [u64; 4] = [
    0x0000_0000_0000_0003,
    0xffff_fffb_ffff_ffff,
    0xffff_ffff_ffff_fffe,
    0x0000_0004_ffff_fffd,
];

/// NIST P-256 curve constant `b` (canonical limbs).
pub const P256_B_LIMBS: [u64; 4] = [
    0x3bce_3c3e_27d2_604b,
    0x651d_06b0_cc53_b0f6,
    0xb3eb_bd55_7698_86bc,
    0x5ac6_35d8_aa3a_93e7,
];

/// NIST P-256 generator `G.x` (canonical limbs).
pub const P256_GX_LIMBS: [u64; 4] = [
    0xf4a1_3945_d898_c296,
    0x7703_7d81_2deb_33a0,
    0xf8bc_e6e5_63a4_40f2,
    0x6b17_d1f2_e12c_4247,
];

/// NIST P-256 generator `G.y` (canonical limbs).
pub const P256_GY_LIMBS: [u64; 4] = [
    0xcbb6_4068_37bf_51f5,
    0x2bce_3357_6b31_5ece,
    0x8ee7_eb4a_7c0f_9e16,
    0x4fe3_42e2_fe1a_7f9b,
];

#[inline(always)]
const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let (s1, c1) = a.overflowing_add(b);
    let (s2, c2) = s1.overflowing_add(carry);
    (s2, (c1 as u64) | (c2 as u64))
}

#[inline(always)]
const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let (d1, b1) = a.overflowing_sub(b);
    let (d2, b2) = d1.overflowing_sub(borrow);
    (d2, (b1 as u64) | (b2 as u64))
}

#[inline(always)]
const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let r = (a as u128)
        .wrapping_add((b as u128).wrapping_mul(c as u128))
        .wrapping_add(carry as u128);
    (r as u64, (r >> 64) as u64)
}

/// Compare two 4-limb little-endian unsigned integers: returns `true` iff `a >= b`.
#[inline(always)]
pub const fn limbs_ge(a: &[u64; 4], b: &[u64; 4]) -> bool {
    if a[3] != b[3] {
        return a[3] > b[3];
    }
    if a[2] != b[2] {
        return a[2] > b[2];
    }
    if a[1] != b[1] {
        return a[1] > b[1];
    }
    a[0] >= b[0]
}

/// Conditional subtract `P256_MODULUS` given a 5-limb value `t < 2 * p_256`.
#[inline(always)]
const fn sub_p_if_needed(t: [u64; 4], t4: u64) -> [u64; 4] {
    let (d0, b0) = sbb(t[0], P256_MODULUS[0], 0);
    let (d1, b1) = sbb(t[1], P256_MODULUS[1], b0);
    let (d2, b2) = sbb(t[2], P256_MODULUS[2], b1);
    let (d3, b3) = sbb(t[3], P256_MODULUS[3], b2);
    let (_, b4) = sbb(t4, 0, b3);
    let mask = 0u64.wrapping_sub(b4);
    [
        (d0 & !mask) | (t[0] & mask),
        (d1 & !mask) | (t[1] & mask),
        (d2 & !mask) | (t[2] & mask),
        (d3 & !mask) | (t[3] & mask),
    ]
}

/// One zero-multiplication P-256 Montgomery reduction step on 4 limbs:
/// returns `((x0 + x1*2^64 + x2*2^128 + x3*2^192) + x0 * p_256) / 2^64`.
#[inline(always)]
const fn mont_reduce_step(x0: u64, x1: u64, x2: u64, x3: u64) -> (u64, u64, u64, u64) {
    let lo = x0 << 32;
    let hi = x0 >> 32;
    let (d3, b) = x0.overflowing_sub(lo);
    let d4 = x0.wrapping_sub(hi).wrapping_sub(b as u64);
    let (r0, c) = adc(x1, lo, 0);
    let (r1, c) = adc(x2, hi, c);
    let (r2, c) = adc(x3, d3, c);
    let r3 = d4.wrapping_add(c);
    (r0, r1, r2, r3)
}

/// Zero-multiplication Montgomery reduction of a 512-bit product `t < p_256 * 2^256`:
/// returns `t * 2^-256 mod p_256` in `[0, p_256)`.
#[inline]
const fn mont_reduce_u512(t: [u64; 8]) -> [u64; 4] {
    let (q0, q1, q2, q3) = mont_reduce_step(t[0], t[1], t[2], t[3]);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    let (r0, c) = adc(t[4], q0, 0);
    let (r1, c) = adc(t[5], q1, c);
    let (r2, c) = adc(t[6], q2, c);
    let (r3, c) = adc(t[7], q3, c);
    sub_p_if_needed([r0, r1, r2, r3], c)
}

/// Zero-multiplication conversion from Montgomery form (`a * R mod p -> a`), strictly `< p_256`.
#[inline]
const fn mont_from_mont(a: [u64; 4]) -> [u64; 4] {
    let (q0, q1, q2, q3) = mont_reduce_step(a[0], a[1], a[2], a[3]);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
    [q0, q1, q2, q3]
}

/// Full 256×256 -> 512-bit schoolbook product `a * b`.
#[inline]
const fn mul_wide_const(a: [u64; 4], b: [u64; 4]) -> [u64; 8] {
    let (r0, c) = mac(0, a[0], b[0], 0);
    let (r1, c) = mac(0, a[1], b[0], c);
    let (r2, c) = mac(0, a[2], b[0], c);
    let (r3, r4) = mac(0, a[3], b[0], c);

    let (r1, c) = mac(r1, a[0], b[1], 0);
    let (r2, c) = mac(r2, a[1], b[1], c);
    let (r3, c) = mac(r3, a[2], b[1], c);
    let (r4, r5) = mac(r4, a[3], b[1], c);

    let (r2, c) = mac(r2, a[0], b[2], 0);
    let (r3, c) = mac(r3, a[1], b[2], c);
    let (r4, c) = mac(r4, a[2], b[2], c);
    let (r5, r6) = mac(r5, a[3], b[2], c);

    let (r3, c) = mac(r3, a[0], b[3], 0);
    let (r4, c) = mac(r4, a[1], b[3], c);
    let (r5, c) = mac(r5, a[2], b[3], c);
    let (r6, r7) = mac(r6, a[3], b[3], c);

    [r0, r1, r2, r3, r4, r5, r6, r7]
}

/// Dedicated 256 -> 512-bit squaring `a^2` using 10 multiplications instead of 16.
#[inline]
const fn sqr_wide_const(a: [u64; 4]) -> [u64; 8] {
    let (r1, c) = mac(0, a[0], a[1], 0);
    let (r2, c) = mac(0, a[0], a[2], c);
    let (r3, r4) = mac(0, a[0], a[3], c);

    let (r3, c) = mac(r3, a[1], a[2], 0);
    let (r4, r5) = mac(r4, a[1], a[3], c);

    let (r5, r6) = mac(r5, a[2], a[3], 0);

    let r7 = r6 >> 63;
    let r6 = (r6 << 1) | (r5 >> 63);
    let r5 = (r5 << 1) | (r4 >> 63);
    let r4 = (r4 << 1) | (r3 >> 63);
    let r3 = (r3 << 1) | (r2 >> 63);
    let r2 = (r2 << 1) | (r1 >> 63);
    let r1 = r1 << 1;

    let (r0, c) = mac(0, a[0], a[0], 0);
    let (r1, c) = adc(r1, c, 0);
    let (r2, c) = mac(r2, a[1], a[1], c);
    let (r3, c) = adc(r3, c, 0);
    let (r4, c) = mac(r4, a[2], a[2], c);
    let (r5, c) = adc(r5, c, 0);
    let (r6, c) = mac(r6, a[3], a[3], c);
    let r7 = r7.wrapping_add(c);

    [r0, r1, r2, r3, r4, r5, r6, r7]
}

/// Subtract two 512-bit products `a, b < p_256^2` modulo `p_256 * 2^256`.
#[inline]
const fn sub_wide_mod_p256(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let (d0, br) = sbb(a[0], b[0], 0);
    let (d1, br) = sbb(a[1], b[1], br);
    let (d2, br) = sbb(a[2], b[2], br);
    let (d3, br) = sbb(a[3], b[3], br);
    let (d4, br) = sbb(a[4], b[4], br);
    let (d5, br) = sbb(a[5], b[5], br);
    let (d6, br) = sbb(a[6], b[6], br);
    let (d7, br) = sbb(a[7], b[7], br);
    let mask = 0u64.wrapping_sub(br);
    let (d4, c) = adc(d4, P256_MODULUS[0] & mask, 0);
    let (d5, c) = adc(d5, P256_MODULUS[1] & mask, c);
    let (d6, c) = adc(d6, P256_MODULUS[2] & mask, c);
    let (d7, _) = adc(d7, P256_MODULUS[3] & mask, c);
    [d0, d1, d2, d3, d4, d5, d6, d7]
}

/// Portable `const fn` Montgomery multiplication `a * b * 2^-256 mod p_256`.
#[inline]
const fn mont_mul_const(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    mont_reduce_u512(mul_wide_const(a, b))
}

/// Portable `const fn` Montgomery squaring `a^2 * 2^-256 mod p_256`.
#[inline]
const fn mont_sqr_const(a: [u64; 4]) -> [u64; 4] {
    mont_reduce_u512(sqr_wide_const(a))
}

// ------------------------------------------------------------------------------------------------
// x86_64 assembly kernels: baseline add/sub + runtime-detected BMI2+ADX CIOS Montgomery arithmetic
// ------------------------------------------------------------------------------------------------

#[cfg(target_arch = "x86_64")]
pub(crate) mod x86 {
    use core::arch::asm;
    use core::sync::atomic::{AtomicU8, Ordering};

    #[inline(always)]
    pub(crate) fn has_bmi2_adx() -> bool {
        static CACHED: AtomicU8 = AtomicU8::new(0);
        let v = CACHED.load(Ordering::Relaxed);
        if v != 0 {
            return v == 2;
        }
        let has = std::is_x86_feature_detected!("bmi2") && std::is_x86_feature_detected!("adx");
        CACHED.store(if has { 2 } else { 1 }, Ordering::Relaxed);
        has
    }

    #[inline(always)]
    pub(crate) fn add_p256(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
        let mut a0 = a[0];
        let mut a1 = a[1];
        let mut a2 = a[2];
        let mut a3 = a[3];
        unsafe {
            asm!(
                "add {a0}, {t0}",
                "adc {a1}, {t1}",
                "adc {a2}, {t2}",
                "adc {a3}, {t3}",
                "mov {c:e}, 0",
                "adc {c}, 0",
                "mov {t0}, {a0}",
                "mov {t1}, {a1}",
                "mov {t2}, {a2}",
                "mov {t3}, {a3}",
                "sub {t0}, -1",
                "mov {p:e}, 0xffffffff",
                "sbb {t1}, {p}",
                "sbb {t2}, 0",
                "mov {p}, 0xffffffff00000001",
                "sbb {t3}, {p}",
                "sbb {c}, 0",
                "cmovnc {a0}, {t0}",
                "cmovnc {a1}, {t1}",
                "cmovnc {a2}, {t2}",
                "cmovnc {a3}, {t3}",
                a0 = inout(reg) a0,
                a1 = inout(reg) a1,
                a2 = inout(reg) a2,
                a3 = inout(reg) a3,
                t0 = inout(reg) b[0] => _,
                t1 = inout(reg) b[1] => _,
                t2 = inout(reg) b[2] => _,
                t3 = inout(reg) b[3] => _,
                c = out(reg) _,
                p = out(reg) _,
                options(pure, nomem, nostack),
            );
        }
        [a0, a1, a2, a3]
    }

    #[inline(always)]
    pub(crate) fn sub_p256(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
        let mut a0 = a[0];
        let mut a1 = a[1];
        let mut a2 = a[2];
        let mut a3 = a[3];
        unsafe {
            asm!(
                "sub {a0}, {b0}",
                "sbb {a1}, {b1}",
                "sbb {a2}, {b2}",
                "sbb {a3}, {b3}",
                "sbb {m}, {m}",
                "mov {t1:e}, 0xffffffff",
                "and {t1}, {m}",
                "mov {t3}, 0xffffffff00000001",
                "and {t3}, {m}",
                "add {a0}, {m}",
                "adc {a1}, {t1}",
                "adc {a2}, 0",
                "adc {a3}, {t3}",
                a0 = inout(reg) a0,
                a1 = inout(reg) a1,
                a2 = inout(reg) a2,
                a3 = inout(reg) a3,
                b0 = in(reg) b[0],
                b1 = in(reg) b[1],
                b2 = in(reg) b[2],
                b3 = in(reg) b[3],
                m = out(reg) _,
                t1 = out(reg) _,
                t3 = out(reg) _,
                options(pure, nomem, nostack),
            );
        }
        [a0, a1, a2, a3]
    }

    /// BMI2+ADX zero-multiplication CIOS Montgomery multiplication `a * b * 2^-256 mod p_256`.
    /// Uses 16 `mulx`, dual `adcx`/`adox` carry chains, zero stack spills, and constant-time
    /// conditional subtraction of `p_256`.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) unsafe fn mont_mul_adx(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
        let (r0, r1, r2, r3): (u64, u64, u64, u64);
        unsafe {
            asm!(
                // --- Iteration 0: [t0=r0, t1=r1, t2=r2, t3=r3, t4=r4] = a * b[0] ---
                "mov rdx, qword ptr [{b}]",
                "mulx {r1}, {r0}, qword ptr [{a}]",
                "mulx {r2}, {lo}, qword ptr [{a} + 8]",
                "add {r1}, {lo}",
                "mulx {r3}, {lo}, qword ptr [{a} + 16]",
                "adc {r2}, {lo}",
                "mulx {r4}, {lo}, qword ptr [{a} + 24]",
                "adc {r3}, {lo}",
                "adc {r4}, 0",
                // Reduce t0=r0 -> rotated [r1, r2, r3, r4, r0]
                "mov {lo}, {r0}",
                "mov {hi}, {r0}",
                "shl {lo}, 32",
                "shr {hi}, 32",
                "mov {m}, {r0}",
                "sub {r0}, {lo}",
                "sbb {m}, {hi}",
                "add {r1}, {lo}",
                "adc {r2}, {hi}",
                "adc {r3}, {r0}",
                "adc {r4}, {m}",
                "mov {r0:e}, 0",
                "adc {r0}, 0",

                // --- Iteration 1: T = [r1, r2, r3, r4, r0] += a * b[1] ---
                "mov rdx, qword ptr [{b} + 8]",
                "xor {lo:e}, {lo:e}",
                "mulx {hi}, {m}, qword ptr [{a}]",
                "adcx {r1}, {m}",
                "adox {r2}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 8]",
                "adcx {r2}, {m}",
                "adox {r3}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 16]",
                "adcx {r3}, {m}",
                "adox {r4}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 24]",
                "adcx {r4}, {m}",
                "adox {r0}, {hi}",
                "adcx {r0}, {lo}",
                // Reduce t0=r1 -> rotated [r2, r3, r4, r0, r1]
                "mov {lo}, {r1}",
                "mov {hi}, {r1}",
                "shl {lo}, 32",
                "shr {hi}, 32",
                "mov {m}, {r1}",
                "sub {r1}, {lo}",
                "sbb {m}, {hi}",
                "add {r2}, {lo}",
                "adc {r3}, {hi}",
                "adc {r4}, {r1}",
                "adc {r0}, {m}",
                "mov {r1:e}, 0",
                "adc {r1}, 0",

                // --- Iteration 2: T = [r2, r3, r4, r0, r1] += a * b[2] ---
                "mov rdx, qword ptr [{b} + 16]",
                "xor {lo:e}, {lo:e}",
                "mulx {hi}, {m}, qword ptr [{a}]",
                "adcx {r2}, {m}",
                "adox {r3}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 8]",
                "adcx {r3}, {m}",
                "adox {r4}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 16]",
                "adcx {r4}, {m}",
                "adox {r0}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 24]",
                "adcx {r0}, {m}",
                "adox {r1}, {hi}",
                "adcx {r1}, {lo}",
                // Reduce t0=r2 -> rotated [r3, r4, r0, r1, r2]
                "mov {lo}, {r2}",
                "mov {hi}, {r2}",
                "shl {lo}, 32",
                "shr {hi}, 32",
                "mov {m}, {r2}",
                "sub {r2}, {lo}",
                "sbb {m}, {hi}",
                "add {r3}, {lo}",
                "adc {r4}, {hi}",
                "adc {r0}, {r2}",
                "adc {r1}, {m}",
                "mov {r2:e}, 0",
                "adc {r2}, 0",

                // --- Iteration 3: T = [r3, r4, r0, r1, r2] += a * b[3] ---
                "mov rdx, qword ptr [{b} + 24]",
                "xor {lo:e}, {lo:e}",
                "mulx {hi}, {m}, qword ptr [{a}]",
                "adcx {r3}, {m}",
                "adox {r4}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 8]",
                "adcx {r4}, {m}",
                "adox {r0}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 16]",
                "adcx {r0}, {m}",
                "adox {r1}, {hi}",
                "mulx {hi}, {m}, qword ptr [{a} + 24]",
                "adcx {r1}, {m}",
                "adox {r2}, {hi}",
                "adcx {r2}, {lo}",
                // Reduce t0=r3 -> final [r4, r0, r1, r2, carry=r3]
                "mov {lo}, {r3}",
                "mov {hi}, {r3}",
                "shl {lo}, 32",
                "shr {hi}, 32",
                "mov {m}, {r3}",
                "sub {r3}, {lo}",
                "sbb {m}, {hi}",
                "add {r4}, {lo}",
                "adc {r0}, {hi}",
                "adc {r1}, {r3}",
                "adc {r2}, {m}",
                "mov {r3:e}, 0",
                "adc {r3}, 0",

                // --- Final conditional subtract P256_MODULUS from [r4, r0, r1, r2 | carry=r3] ---
                "mov {lo}, {r4}",
                "mov {hi}, {r0}",
                "mov {m}, {r1}",
                "mov rdx, {r2}",
                "sub {lo}, -1",
                "mov {p:e}, 0xffffffff",
                "sbb {hi}, {p}",
                "sbb {m}, 0",
                "mov {p}, 0xffffffff00000001",
                "sbb rdx, {p}",
                "sbb {r3}, 0",
                "cmovnc {r4}, {lo}",
                "cmovnc {r0}, {hi}",
                "cmovnc {r1}, {m}",
                "cmovnc {r2}, rdx",
                a = in(reg) a.as_ptr(),
                b = in(reg) b.as_ptr(),
                r4 = out(reg) r0,
                r0 = out(reg) r1,
                r1 = out(reg) r2,
                r2 = out(reg) r3,
                r3 = out(reg) _,
                lo = out(reg) _,
                hi = out(reg) _,
                m = out(reg) _,
                p = lateout(reg) _,
                out("rdx") _,
                options(pure, readonly, nostack),
            );
        }
        [r0, r1, r2, r3]
    }

    /// BMI2+ADX fused multiply-accumulate `acc[0..9] += a * b` (576-bit unsigned accumulator).
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) unsafe fn wide_mul_add_adx(acc: &mut [u64; 9], a: &[u64; 4], b: &[u64; 4]) {
        unsafe {
            asm!(
                // Row 0: acc[0..5] += a * b[0]
                "mov rdx, qword ptr [{b}]",
                "xor {z:e}, {z:e}",
                "mulx {hi}, {lo}, qword ptr [{a}]",
                "adcx {lo}, qword ptr [{acc}]",
                "mov qword ptr [{acc}], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 8]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 8]",
                "mov qword ptr [{acc} + 8], {lo}",
                "mulx {hi}, {lo}, qword ptr [{a} + 16]",
                "adox {lo}, {t}",
                "adcx {lo}, qword ptr [{acc} + 16]",
                "mov qword ptr [{acc} + 16], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 24]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 24]",
                "mov qword ptr [{acc} + 24], {lo}",
                "adox {t}, {z}",
                "adcx {t}, qword ptr [{acc} + 32]",
                "mov qword ptr [{acc} + 32], {t}",
                "mov {lo}, qword ptr [{acc} + 40]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 40], {lo}",
                "mov {lo}, qword ptr [{acc} + 48]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 48], {lo}",
                "mov {lo}, qword ptr [{acc} + 56]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 56], {lo}",
                "mov {lo}, qword ptr [{acc} + 64]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 64], {lo}",

                // Row 1: acc[1..6] += a * b[1]
                "mov rdx, qword ptr [{b} + 8]",
                "xor {z:e}, {z:e}",
                "mulx {hi}, {lo}, qword ptr [{a}]",
                "adcx {lo}, qword ptr [{acc} + 8]",
                "mov qword ptr [{acc} + 8], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 8]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 16]",
                "mov qword ptr [{acc} + 16], {lo}",
                "mulx {hi}, {lo}, qword ptr [{a} + 16]",
                "adox {lo}, {t}",
                "adcx {lo}, qword ptr [{acc} + 24]",
                "mov qword ptr [{acc} + 24], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 24]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 32]",
                "mov qword ptr [{acc} + 32], {lo}",
                "adox {t}, {z}",
                "adcx {t}, qword ptr [{acc} + 40]",
                "mov qword ptr [{acc} + 40], {t}",
                "mov {lo}, qword ptr [{acc} + 48]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 48], {lo}",
                "mov {lo}, qword ptr [{acc} + 56]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 56], {lo}",
                "mov {lo}, qword ptr [{acc} + 64]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 64], {lo}",

                // Row 2: acc[2..7] += a * b[2]
                "mov rdx, qword ptr [{b} + 16]",
                "xor {z:e}, {z:e}",
                "mulx {hi}, {lo}, qword ptr [{a}]",
                "adcx {lo}, qword ptr [{acc} + 16]",
                "mov qword ptr [{acc} + 16], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 8]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 24]",
                "mov qword ptr [{acc} + 24], {lo}",
                "mulx {hi}, {lo}, qword ptr [{a} + 16]",
                "adox {lo}, {t}",
                "adcx {lo}, qword ptr [{acc} + 32]",
                "mov qword ptr [{acc} + 32], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 24]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 40]",
                "mov qword ptr [{acc} + 40], {lo}",
                "adox {t}, {z}",
                "adcx {t}, qword ptr [{acc} + 48]",
                "mov qword ptr [{acc} + 48], {t}",
                "mov {lo}, qword ptr [{acc} + 56]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 56], {lo}",
                "mov {lo}, qword ptr [{acc} + 64]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 64], {lo}",

                // Row 3: acc[3..8] += a * b[3]
                "mov rdx, qword ptr [{b} + 24]",
                "xor {z:e}, {z:e}",
                "mulx {hi}, {lo}, qword ptr [{a}]",
                "adcx {lo}, qword ptr [{acc} + 24]",
                "mov qword ptr [{acc} + 24], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 8]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 32]",
                "mov qword ptr [{acc} + 32], {lo}",
                "mulx {hi}, {lo}, qword ptr [{a} + 16]",
                "adox {lo}, {t}",
                "adcx {lo}, qword ptr [{acc} + 40]",
                "mov qword ptr [{acc} + 40], {lo}",
                "mulx {t}, {lo}, qword ptr [{a} + 24]",
                "adox {lo}, {hi}",
                "adcx {lo}, qword ptr [{acc} + 48]",
                "mov qword ptr [{acc} + 48], {lo}",
                "adox {t}, {z}",
                "adcx {t}, qword ptr [{acc} + 56]",
                "mov qword ptr [{acc} + 56], {t}",
                "mov {lo}, qword ptr [{acc} + 64]",
                "adcx {lo}, {z}",
                "mov qword ptr [{acc} + 64], {lo}",

                acc = in(reg) acc.as_mut_ptr(),
                a = in(reg) a.as_ptr(),
                b = in(reg) b.as_ptr(),
                z = out(reg) _,
                lo = out(reg) _,
                hi = out(reg) _,
                t = out(reg) _,
                out("rdx") _,
                options(nostack),
            );
        }
    }

    /// Karatsuba `Fp256Ext2` multiplication inside a single BMI2+ADX target-feature region.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) unsafe fn ext2_mul_adx(a: super::Fp256Ext2, b: super::Fp256Ext2) -> super::Fp256Ext2 {
        let p0 = unsafe { mont_mul_adx(&a.c0.0, &b.c0.0) };
        let p1 = unsafe { mont_mul_adx(&a.c1.0, &b.c1.0) };
        let s0 = add_p256(a.c0.0, a.c1.0);
        let s1 = add_p256(b.c0.0, b.c1.0);
        let ps = unsafe { mont_mul_adx(&s0, &s1) };
        let c0 = sub_p256(p0, p1);
        let c1 = sub_p256(sub_p256(ps, p0), p1);
        super::Fp256Ext2 { c0: super::Fp256(c0), c1: super::Fp256(c1) }
    }

    /// `Fp256Ext2 * Fp256` inside a single BMI2+ADX target-feature region.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) unsafe fn ext2_mul_base_adx(a: super::Fp256Ext2, s: super::Fp256) -> super::Fp256Ext2 {
        let c0 = unsafe { mont_mul_adx(&a.c0.0, &s.0) };
        let c1 = unsafe { mont_mul_adx(&a.c1.0, &s.0) };
        super::Fp256Ext2 { c0: super::Fp256(c0), c1: super::Fp256(c1) }
    }

    /// `Fp256Ext2` squaring inside a single BMI2+ADX target-feature region.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) unsafe fn ext2_sqr_adx(a: super::Fp256Ext2) -> super::Fp256Ext2 {
        let sum = add_p256(a.c0.0, a.c1.0);
        let diff = sub_p256(a.c0.0, a.c1.0);
        let ab = unsafe { mont_mul_adx(&a.c0.0, &a.c1.0) };
        let c0 = unsafe { mont_mul_adx(&sum, &diff) };
        let c1 = add_p256(ab, ab);
        super::Fp256Ext2 { c0: super::Fp256(c0), c1: super::Fp256(c1) }
    }
}

/// Fast runtime butterfly helper for base-field Circle-FFT blocks (dispatches once to BMI2+ADX).
#[inline]
pub(crate) fn butterfly_base_block(lo: &mut [Fp256], hi: &mut [Fp256], tw: Fp256) {
    debug_assert_eq!(lo.len(), hi.len());
    #[cfg(target_arch = "x86_64")]
    if x86::has_bmi2_adx() {
        #[target_feature(enable = "bmi2,adx")]
        unsafe fn run(lo: &mut [Fp256], hi: &mut [Fp256], tw: Fp256) {
            for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                let u = l.0;
                let t = unsafe { x86::mont_mul_adx(&h.0, &tw.0) };
                l.0 = x86::add_p256(u, t);
                h.0 = x86::sub_p256(u, t);
            }
        }
        unsafe { run(lo, hi, tw); }
        return;
    }
    for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = *l;
        let t = *h * tw;
        *l = u + t;
        *h = u - t;
    }
}

/// Fast runtime butterfly helper for `Fp256Ext2` Circle-FFT blocks.
#[inline]
pub(crate) fn butterfly_ext2_block(lo: &mut [Fp256Ext2], hi: &mut [Fp256Ext2], tw: Fp256) {
    debug_assert_eq!(lo.len(), hi.len());
    #[cfg(target_arch = "x86_64")]
    if x86::has_bmi2_adx() {
        #[target_feature(enable = "bmi2,adx")]
        unsafe fn run(lo: &mut [Fp256Ext2], hi: &mut [Fp256Ext2], tw: Fp256) {
            for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                let u = *l;
                let t = unsafe { x86::ext2_mul_base_adx(*h, tw) };
                *l = Fp256Ext2 {
                    c0: Fp256(x86::add_p256(u.c0.0, t.c0.0)),
                    c1: Fp256(x86::add_p256(u.c1.0, t.c1.0)),
                };
                *h = Fp256Ext2 {
                    c0: Fp256(x86::sub_p256(u.c0.0, t.c0.0)),
                    c1: Fp256(x86::sub_p256(u.c1.0, t.c1.0)),
                };
            }
        }
        unsafe { run(lo, hi, tw); }
        return;
    }
    for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = *l;
        let t = h.mul_base(tw);
        *l = u + t;
        *h = u - t;
    }
}

/// Run L1-resident multi-layer DIF Circle-FFT bottom `num_layers` inside a single BMI2+ADX region.
pub(crate) fn fft_tile_base(tile: &mut [Fp256], block_twiddles: &[&[Fp256]], tile_idx: usize) {
    let num_layers = block_twiddles.len();
    #[cfg(target_arch = "x86_64")]
    if x86::has_bmi2_adx() {
        #[target_feature(enable = "bmi2,adx")]
        unsafe fn run(tile: &mut [Fp256], block_twiddles: &[&[Fp256]], tile_idx: usize) {
            let num_layers = block_twiddles.len();
            for s in (0..num_layers).rev() {
                let half = 1usize << s;
                let block_len = half * 2;
                let sub_blocks = 1usize << (num_layers - 1 - s);
                let tw_off = tile_idx * sub_blocks;
                let tws = block_twiddles[s];
                for (local, block) in tile.chunks_exact_mut(block_len).enumerate() {
                    let tw = tws[tw_off + local];
                    let (lo, hi) = block.split_at_mut(half);
                    for j in 0..half {
                        let u = lo[j].0;
                        let t = unsafe { x86::mont_mul_adx(&hi[j].0, &tw.0) };
                        lo[j].0 = x86::add_p256(u, t);
                        hi[j].0 = x86::sub_p256(u, t);
                    }
                }
            }
        }
        unsafe { run(tile, block_twiddles, tile_idx); }
        return;
    }
    for s in (0..num_layers).rev() {
        let half = 1usize << s;
        let block_len = half * 2;
        let sub_blocks = 1usize << (num_layers - 1 - s);
        let tw_off = tile_idx * sub_blocks;
        let tws = block_twiddles[s];
        for (local, block) in tile.chunks_exact_mut(block_len).enumerate() {
            let tw = tws[tw_off + local];
            let (lo, hi) = block.split_at_mut(half);
            for j in 0..half {
                let u = lo[j];
                let t = hi[j] * tw;
                lo[j] = u + t;
                hi[j] = u - t;
            }
        }
    }
}

/// Run L1-resident multi-layer DIF Circle-FFT bottom `num_layers` on `Fp256Ext2` in BMI2+ADX.
pub(crate) fn fft_tile_ext2(tile: &mut [Fp256Ext2], block_twiddles: &[&[Fp256]], tile_idx: usize) {
    let num_layers = block_twiddles.len();
    #[cfg(target_arch = "x86_64")]
    if x86::has_bmi2_adx() {
        #[target_feature(enable = "bmi2,adx")]
        unsafe fn run(tile: &mut [Fp256Ext2], block_twiddles: &[&[Fp256]], tile_idx: usize) {
            let num_layers = block_twiddles.len();
            for s in (0..num_layers).rev() {
                let half = 1usize << s;
                let block_len = half * 2;
                let sub_blocks = 1usize << (num_layers - 1 - s);
                let tw_off = tile_idx * sub_blocks;
                let tws = block_twiddles[s];
                for (local, block) in tile.chunks_exact_mut(block_len).enumerate() {
                    let tw = tws[tw_off + local];
                    let (lo, hi) = block.split_at_mut(half);
                    for j in 0..half {
                        let u = lo[j];
                        let t = unsafe { x86::ext2_mul_base_adx(hi[j], tw) };
                        lo[j] = Fp256Ext2 {
                            c0: Fp256(x86::add_p256(u.c0.0, t.c0.0)),
                            c1: Fp256(x86::add_p256(u.c1.0, t.c1.0)),
                        };
                        hi[j] = Fp256Ext2 {
                            c0: Fp256(x86::sub_p256(u.c0.0, t.c0.0)),
                            c1: Fp256(x86::sub_p256(u.c1.0, t.c1.0)),
                        };
                    }
                }
            }
        }
        unsafe { run(tile, block_twiddles, tile_idx); }
        return;
    }
    for s in (0..num_layers).rev() {
        let half = 1usize << s;
        let block_len = half * 2;
        let sub_blocks = 1usize << (num_layers - 1 - s);
        let tw_off = tile_idx * sub_blocks;
        let tws = block_twiddles[s];
        for (local, block) in tile.chunks_exact_mut(block_len).enumerate() {
            let tw = tws[tw_off + local];
            let (lo, hi) = block.split_at_mut(half);
            for j in 0..half {
                let u = lo[j];
                let t = hi[j].mul_base(tw);
                lo[j] = u + t;
                hi[j] = u - t;
            }
        }
    }
}

/// Unreduced 576-bit accumulator (`sum_i a_i * b_i`) for lazy Montgomery reduction of dot products
/// and sumcheck inner loops (handles up to `2^63` products before final reduction).
#[derive(Clone, Copy, Default)]
pub struct Fp256WideAcc {
    limbs: [u64; 9],
}

impl Fp256WideAcc {
    pub const ZERO: Self = Self { limbs: [0; 9] };

    #[inline(always)]
    pub fn add_prod(&mut self, a: Fp256, b: Fp256) {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            unsafe { x86::wide_mul_add_adx(&mut self.limbs, &a.0, &b.0); }
            return;
        }
        let p = mul_wide_const(a.0, b.0);
        let (s0, c) = adc(self.limbs[0], p[0], 0);
        let (s1, c) = adc(self.limbs[1], p[1], c);
        let (s2, c) = adc(self.limbs[2], p[2], c);
        let (s3, c) = adc(self.limbs[3], p[3], c);
        let (s4, c) = adc(self.limbs[4], p[4], c);
        let (s5, c) = adc(self.limbs[5], p[5], c);
        let (s6, c) = adc(self.limbs[6], p[6], c);
        let (s7, c) = adc(self.limbs[7], p[7], c);
        self.limbs = [s0, s1, s2, s3, s4, s5, s6, s7, self.limbs[8].wrapping_add(c)];
    }

    #[inline(always)]
    pub fn add_assign_wide(&mut self, rhs: &Self) {
        let (s0, c) = adc(self.limbs[0], rhs.limbs[0], 0);
        let (s1, c) = adc(self.limbs[1], rhs.limbs[1], c);
        let (s2, c) = adc(self.limbs[2], rhs.limbs[2], c);
        let (s3, c) = adc(self.limbs[3], rhs.limbs[3], c);
        let (s4, c) = adc(self.limbs[4], rhs.limbs[4], c);
        let (s5, c) = adc(self.limbs[5], rhs.limbs[5], c);
        let (s6, c) = adc(self.limbs[6], rhs.limbs[6], c);
        let (s7, c) = adc(self.limbs[7], rhs.limbs[7], c);
        self.limbs = [
            s0,
            s1,
            s2,
            s3,
            s4,
            s5,
            s6,
            s7,
            self.limbs[8].wrapping_add(rhs.limbs[8]).wrapping_add(c),
        ];
    }

    /// Reduce `sum_i a_i * b_i * 2^-256 mod p_256` in a single Montgomery pass.
    #[inline]
    pub fn reduce(self) -> Fp256 {
        let (q0, q1, q2, q3) = mont_reduce_step(
            self.limbs[0],
            self.limbs[1],
            self.limbs[2],
            self.limbs[3],
        );
        let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
        let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);
        let (q0, q1, q2, q3) = mont_reduce_step(q0, q1, q2, q3);

        let (u0, c) = adc(self.limbs[4], q0, 0);
        let (u1, c) = adc(self.limbs[5], q1, c);
        let (u2, c) = adc(self.limbs[6], q2, c);
        let (u3, c) = adc(self.limbs[7], q3, c);
        let u4 = self.limbs[8].wrapping_add(c);

        let lo = Fp256(sub_p_if_needed([u0, u1, u2, u3], 0));
        if u4 == 0 {
            lo
        } else {
            lo + Fp256::from_u64(u4)
        }
    }
}

/// Karatsuba lazy 576-bit accumulator for `Fp256Ext2` dot products:
/// `sum (a0 + a1*i)(b0 + b1*i)` costs 3 wide muls per term and only 3 final Montgomery reductions!
#[derive(Clone, Copy, Default)]
pub struct Fp256Ext2WideAcc {
    p00: Fp256WideAcc,
    p11: Fp256WideAcc,
    pss: Fp256WideAcc,
    b0: Fp256WideAcc,
    b1: Fp256WideAcc,
}

impl Fp256Ext2WideAcc {
    pub const ZERO: Self = Self {
        p00: Fp256WideAcc::ZERO,
        p11: Fp256WideAcc::ZERO,
        pss: Fp256WideAcc::ZERO,
        b0: Fp256WideAcc::ZERO,
        b1: Fp256WideAcc::ZERO,
    };

    #[inline(always)]
    pub fn add_prod(&mut self, a: Fp256Ext2, b: Fp256Ext2) {
        self.p00.add_prod(a.c0, b.c0);
        self.p11.add_prod(a.c1, b.c1);
        self.pss.add_prod(a.c0 + a.c1, b.c0 + b.c1);
    }

    #[inline(always)]
    pub fn add_prod_base(&mut self, a: Fp256Ext2, b: Fp256) {
        self.b0.add_prod(a.c0, b);
        self.b1.add_prod(a.c1, b);
    }

    #[inline(always)]
    pub fn add_assign_wide(&mut self, rhs: &Self) {
        self.p00.add_assign_wide(&rhs.p00);
        self.p11.add_assign_wide(&rhs.p11);
        self.pss.add_assign_wide(&rhs.pss);
        self.b0.add_assign_wide(&rhs.b0);
        self.b1.add_assign_wide(&rhs.b1);
    }

    #[inline]
    pub fn reduce(self) -> Fp256Ext2 {
        let p00 = self.p00.reduce();
        let p11 = self.p11.reduce();
        let pss = self.pss.reduce();
        let b0 = self.b0.reduce();
        let b1 = self.b1.reduce();
        Fp256Ext2 {
            c0: (p00 - p11) + b0,
            c1: ((pss - p00) - p11) + b1,
        }
    }
}

/// An element of `F_{p_256}` stored in Montgomery form (`val * 2^256 mod p_256`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Fp256(pub(crate) [u64; 4]);

impl Fp256 {
    pub const ZERO: Self = Self([0; 4]);
    pub const ONE: Self = Self(MONT_R);
    pub const NEG_ONE: Self = Self::ZERO.sub_const(Self::ONE);
    pub const TWO: Self = Self::from_u64(2);
    pub const THREE: Self = Self::from_u64(3);
    pub const INV2: Self = Self::from_limbs([
        0x0000_0000_0000_0000,
        0x0000_0000_8000_0000,
        0x8000_0000_0000_0000,
        0x7fff_ffff_8000_0000,
    ]);
    pub const BYTES: usize = 32;

    pub const CURVE_B: Self = Self::from_limbs(P256_B_LIMBS);
    pub const CURVE_GX: Self = Self::from_limbs(P256_GX_LIMBS);
    pub const CURVE_GY: Self = Self::from_limbs(P256_GY_LIMBS);

    /// Construct from canonical little-endian limbs `< p_256` (reduces mod `p_256` if `>= p_256`).
    #[inline]
    pub const fn from_limbs(limbs: [u64; 4]) -> Self {
        let reduced = sub_p_if_needed(limbs, 0);
        Self(mont_mul_const(reduced, MONT_R2))
    }

    /// Construct from canonical limbs strictly `< p_256`, returning `None` if `>= p_256`.
    #[inline]
    pub const fn from_canonical_limbs(limbs: [u64; 4]) -> Option<Self> {
        if limbs_ge(&limbs, &P256_MODULUS) {
            return None;
        }
        Some(Self(mont_mul_const(limbs, MONT_R2)))
    }

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        let (r0, c) = mac(0, v, MONT_R2[0], 0);
        let (r1, c) = mac(0, v, MONT_R2[1], c);
        let (r2, c) = mac(0, v, MONT_R2[2], c);
        let (r3, r4) = mac(0, v, MONT_R2[3], c);
        Self(mont_reduce_u512([r0, r1, r2, r3, r4, 0, 0, 0]))
    }

    /// Extract canonical little-endian limbs in `[0, p_256)` using zero multiplications.
    #[inline]
    pub const fn to_limbs(self) -> [u64; 4] {
        mont_from_mont(self.0)
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    /// Parse a 32-byte little-endian canonical element (`None` if `>= p_256`).
    #[inline]
    pub fn from_le_bytes(bytes: &[u8; 32]) -> Option<Self> {
        let limbs = [
            u64::from_le_bytes(bytes[0..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_le_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_le_bytes(bytes[24..32].try_into().unwrap()),
        ];
        if limbs_ge(&limbs, &P256_MODULUS) {
            return None;
        }
        Some(Self(limbs) * Self(MONT_R2))
    }

    #[inline]
    pub fn to_le_bytes(self) -> [u8; 32] {
        let limbs = self.to_limbs();
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&limbs[0].to_le_bytes());
        out[8..16].copy_from_slice(&limbs[1].to_le_bytes());
        out[16..24].copy_from_slice(&limbs[2].to_le_bytes());
        out[24..32].copy_from_slice(&limbs[3].to_le_bytes());
        out
    }

    /// Parse a 32-byte big-endian unsigned integer, reducing modulo `p_256` if `>= p_256`.
    #[inline]
    pub fn from_be_bytes_mod(bytes: &[u8; 32]) -> Self {
        let limbs = [
            u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
            u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
        ];
        let reduced = sub_p_if_needed(limbs, 0);
        Self(reduced) * Self(MONT_R2)
    }

    /// Parse a 32-byte big-endian canonical field element (`None` if `>= p_256`).
    #[inline]
    pub fn from_be_bytes_canonical(bytes: &[u8; 32]) -> Option<Self> {
        let limbs = [
            u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
            u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
        ];
        if limbs_ge(&limbs, &P256_MODULUS) {
            return None;
        }
        Some(Self(limbs) * Self(MONT_R2))
    }

    #[inline]
    pub fn to_be_bytes(self) -> [u8; 32] {
        let limbs = self.to_limbs();
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&limbs[3].to_be_bytes());
        out[8..16].copy_from_slice(&limbs[2].to_be_bytes());
        out[16..24].copy_from_slice(&limbs[1].to_be_bytes());
        out[24..32].copy_from_slice(&limbs[0].to_be_bytes());
        out
    }

    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        let (s0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (s1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (s2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (s3, c3) = adc(self.0[3], rhs.0[3], c2);
        Self(sub_p_if_needed([s0, s1, s2, s3], c3))
    }

    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let (d0, b0) = sbb(self.0[0], rhs.0[0], 0);
        let (d1, b1) = sbb(self.0[1], rhs.0[1], b0);
        let (d2, b2) = sbb(self.0[2], rhs.0[2], b1);
        let (d3, b3) = sbb(self.0[3], rhs.0[3], b2);
        let mask = 0u64.wrapping_sub(b3);
        let (r0, c0) = adc(d0, P256_MODULUS[0] & mask, 0);
        let (r1, c1) = adc(d1, P256_MODULUS[1] & mask, c0);
        let (r2, c2) = adc(d2, P256_MODULUS[2] & mask, c1);
        let (r3, _) = adc(d3, P256_MODULUS[3] & mask, c2);
        Self([r0, r1, r2, r3])
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        let nz = ((self.0[0] | self.0[1] | self.0[2] | self.0[3]) != 0) as u64;
        let mask = 0u64.wrapping_sub(nz);
        let (d0, b0) = sbb(P256_MODULUS[0], self.0[0], 0);
        let (d1, b1) = sbb(P256_MODULUS[1], self.0[1], b0);
        let (d2, b2) = sbb(P256_MODULUS[2], self.0[2], b1);
        let (d3, _) = sbb(P256_MODULUS[3], self.0[3], b2);
        Self([d0 & mask, d1 & mask, d2 & mask, d3 & mask])
    }

    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        Self(mont_mul_const(self.0, rhs.0))
    }

    #[inline]
    pub const fn square(self) -> Self {
        Self(mont_sqr_const(self.0))
    }

    #[inline]
    pub const fn double(self) -> Self {
        let s0 = self.0[0] << 1;
        let s1 = (self.0[1] << 1) | (self.0[0] >> 63);
        let s2 = (self.0[2] << 1) | (self.0[1] >> 63);
        let s3 = (self.0[3] << 1) | (self.0[2] >> 63);
        let c3 = self.0[3] >> 63;
        Self(sub_p_if_needed([s0, s1, s2, s3], c3))
    }

    #[inline(always)]
    pub fn square_fast(self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            return Self(unsafe { x86::mont_mul_adx(&self.0, &self.0) });
        }
        self.square()
    }

    #[inline(always)]
    pub fn double_fast(self) -> Self {
        self + self
    }

    /// Exponentiation by a 256-bit little-endian integer.
    pub const fn pow_limbs(self, exp: [u64; 4]) -> Self {
        let mut acc = Self::ONE;
        let mut base = self;
        let mut w = 0;
        while w < 4 {
            let mut bits = exp[w];
            let mut b = 0;
            while b < 64 {
                if (bits & 1) == 1 {
                    acc = acc.mul_const(base);
                }
                base = base.square();
                bits >>= 1;
                b += 1;
            }
            w += 1;
        }
        acc
    }

    /// Multiplicative inverse `self^(p_256 - 2)` (`0^-1 = 0`) using a 255-square + 15-mul chain.
    pub const fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        const fn sq_n(mut x: Fp256, mut n: usize) -> Fp256 {
            while n > 0 {
                x = x.square();
                n -= 1;
            }
            x
        }
        let x1 = self;
        let x2 = x1.square().mul_const(x1); // 2^2 - 1
        let x4 = sq_n(x2, 2).mul_const(x2); // 2^4 - 1
        let x8 = sq_n(x4, 4).mul_const(x4); // 2^8 - 1
        let x16 = sq_n(x8, 8).mul_const(x8); // 2^16 - 1
        let x32 = sq_n(x16, 16).mul_const(x16); // 2^32 - 1

        let t = sq_n(x32, 32).mul_const(x1);
        let t = sq_n(t, 128).mul_const(x32);
        let t = sq_n(t, 32).mul_const(x32);
        let x24 = sq_n(x16, 8).mul_const(x8);
        let x28 = sq_n(x24, 4).mul_const(x4);
        let x30 = sq_n(x28, 2).mul_const(x2);
        let t = sq_n(t, 30).mul_const(x30);
        sq_n(t, 2).mul_const(x1)
    }

    /// Square root in `F_{p_256}` via `self^((p_256 + 1) / 4)` (returns `None` for non-residues).
    pub fn sqrt(self) -> Option<Self> {
        const EXP: [u64; 4] = [
            0x0000_0000_0000_0000,
            0x0000_0000_4000_0000,
            0x4000_0000_0000_0000,
            0x3fff_ffff_c000_0000,
        ];
        let cand = self.pow_limbs(EXP);
        (cand.square_fast() == self).then_some(cand)
    }

    /// Batch inversion via Montgomery's trick (`0` maps to `0`).
    pub fn batch_inverse(vals: &mut [Self]) {
        if vals.is_empty() {
            return;
        }
        let mut prefix = Vec::with_capacity(vals.len());
        let mut acc = Self::ONE;
        for &v in vals.iter() {
            prefix.push(acc);
            if !v.is_zero() {
                acc *= v;
            }
        }
        let mut inv_acc = acc.inverse();
        for i in (0..vals.len()).rev() {
            let v = vals[i];
            if !v.is_zero() {
                vals[i] = inv_acc * prefix[i];
                inv_acc *= v;
            }
        }
    }

    /// Sample a uniform `Fp256` from a Fiat–Shamir transcript (rejection sampling on 256 bits).
    pub fn sample_transcript(t: &mut Transcript) -> Self {
        loop {
            let limbs = [t.next_u64(), t.next_u64(), t.next_u64(), t.next_u64()];
            if !limbs_ge(&limbs, &P256_MODULUS) {
                return Self(limbs) * Self(MONT_R2);
            }
        }
    }

    /// Sample a uniform `Fp256` from an `XofRng`.
    pub fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        loop {
            let limbs = [rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()];
            if !limbs_ge(&limbs, &P256_MODULUS) {
                return Self(limbs) * Self(MONT_R2);
            }
        }
    }
}

impl fmt::Debug for Fp256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let l = self.to_limbs();
        write!(f, "Fp256(0x{:016x}{:016x}{:016x}{:016x})", l[3], l[2], l[1], l[0])
    }
}

impl Add for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            Self(x86::add_p256(self.0, rhs.0))
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            self.add_const(rhs)
        }
    }
}
impl Sub for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            Self(x86::sub_p256(self.0, rhs.0))
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            self.sub_const(rhs)
        }
    }
}
impl Neg for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self.neg_const()
    }
}
impl Mul for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            return Self(unsafe { x86::mont_mul_adx(&self.0, &rhs.0) });
        }
        self.mul_const(rhs)
    }
}
impl AddAssign for Fp256 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl SubAssign for Fp256 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl MulAssign for Fp256 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Quadratic extension `F_{p_256^2} = F_{p_256}[i] / (i^2 + 1)` (`|E| = p_256^2 ≈ 2^512`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Fp256Ext2 {
    pub c0: Fp256,
    pub c1: Fp256,
}

impl Fp256Ext2 {
    pub const ZERO: Self = Self { c0: Fp256::ZERO, c1: Fp256::ZERO };
    pub const ONE: Self = Self { c0: Fp256::ONE, c1: Fp256::ZERO };
    pub const BYTES: usize = 64;

    #[inline(always)]
    pub const fn new(c0: Fp256, c1: Fp256) -> Self {
        Self { c0, c1 }
    }

    #[inline(always)]
    pub const fn from_base(c0: Fp256) -> Self {
        Self { c0, c1: Fp256::ZERO }
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }

    #[inline(always)]
    pub fn mul_base(self, s: Fp256) -> Self {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            return unsafe { x86::ext2_mul_base_adx(self, s) };
        }
        Self { c0: self.c0 * s, c1: self.c1 * s }
    }

    /// Lazy 512-bit Karatsuba multiplication in `F[i]/(i^2 + 1)` (portable `const fn`).
    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let p0 = mul_wide_const(self.c0.0, rhs.c0.0);
        let p1 = mul_wide_const(self.c1.0, rhs.c1.0);
        let s0 = self.c0.add_const(self.c1);
        let s1 = rhs.c0.add_const(rhs.c1);
        let ps = mul_wide_const(s0.0, s1.0);
        let c0_wide = sub_wide_mod_p256(p0, p1);
        let c1_wide = sub_wide_mod_p256(sub_wide_mod_p256(ps, p0), p1);
        Self {
            c0: Fp256(mont_reduce_u512(c0_wide)),
            c1: Fp256(mont_reduce_u512(c1_wide)),
        }
    }

    /// Squaring in `F[i]/(i^2 + 1)` (2 base multiplications).
    #[inline]
    pub const fn square(self) -> Self {
        let sum = self.c0.add_const(self.c1);
        let diff = self.c0.sub_const(self.c1);
        let ab = self.c0.mul_const(self.c1);
        Self { c0: sum.mul_const(diff), c1: ab.double() }
    }

    #[inline(always)]
    pub fn square_fast(self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            return unsafe { x86::ext2_sqr_adx(self) };
        }
        self.square()
    }

    /// Multiplicative inverse `(c0 - c1*i) / (c0^2 + c1^2)` (`0^-1 = 0`).
    #[inline]
    pub const fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let norm = self.c0.square().add_const(self.c1.square());
        let inv_norm = norm.inverse();
        Self {
            c0: self.c0.mul_const(inv_norm),
            c1: self.c1.neg_const().mul_const(inv_norm),
        }
    }

    #[inline]
    pub fn to_le_bytes(self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0..32].copy_from_slice(&self.c0.to_le_bytes());
        out[32..64].copy_from_slice(&self.c1.to_le_bytes());
        out
    }

    #[inline]
    pub fn from_le_bytes(bytes: &[u8; 64]) -> Option<Self> {
        let c0 = Fp256::from_le_bytes(bytes[0..32].try_into().unwrap())?;
        let c1 = Fp256::from_le_bytes(bytes[32..64].try_into().unwrap())?;
        Some(Self { c0, c1 })
    }
}

impl Add for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0 + rhs.c0, c1: self.c1 + rhs.c1 }
    }
}
impl Sub for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0 - rhs.c0, c1: self.c1 - rhs.c1 }
    }
}
impl Neg for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: -self.c0, c1: -self.c1 }
    }
}
impl Mul for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if x86::has_bmi2_adx() {
            return unsafe { x86::ext2_mul_adx(self, rhs) };
        }
        self.mul_const(rhs)
    }
}
impl AddAssign for Fp256Ext2 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.c0 += rhs.c0;
        self.c1 += rhs.c1;
    }
}
impl SubAssign for Fp256Ext2 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        self.c0 -= rhs.c0;
        self.c1 -= rhs.c1;
    }
}
impl MulAssign for Fp256Ext2 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl PrimeField for Fp256 {
    const ZERO: Self = Fp256::ZERO;
    const ONE: Self = Fp256::ONE;
    const NEG_ONE: Self = Fp256::NEG_ONE;
    const INV2: Self = Fp256::INV2;
    const INV6: Self = Fp256::from_u64(6).inverse();
    const INV_FACT: [Self; 16] = {
        let mut fact = Fp256::ONE;
        let mut k = 1;
        while k <= 15 {
            fact = fact.mul_const(Fp256::from_u64(k as u64));
            k += 1;
        }
        let mut out = [Fp256::ZERO; 16];
        out[15] = fact.inverse();
        let mut k = 15;
        while k > 0 {
            out[k - 1] = out[k].mul_const(Fp256::from_u64(k as u64));
            k -= 1;
        }
        out
    };
    const BYTES: usize = 32;
    const MODULUS_BITS: u32 = 256;
    type WideAcc = Fp256WideAcc;

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Fp256::from_u64(v)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        Fp256::is_zero(self)
    }
    #[inline(always)]
    fn square(self) -> Self {
        self.square_fast()
    }
    #[inline(always)]
    fn double(self) -> Self {
        self.double_fast()
    }
    #[inline]
    fn inverse(self) -> Self {
        Fp256::inverse(self)
    }
    fn batch_inverse(vals: &mut [Self]) {
        Fp256::batch_inverse(vals)
    }
    #[inline]
    fn write_le(self, out: &mut [u8]) {
        out[..32].copy_from_slice(&self.to_le_bytes());
    }
    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        Fp256::from_le_bytes(bytes.get(..32)?.try_into().ok()?)
    }
    fn sample_transcript(t: &mut Transcript) -> Self {
        Fp256::sample_transcript(t)
    }
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        Fp256::sample_rng(rng)
    }
    #[inline(always)]
    fn wide_zero() -> Self::WideAcc {
        Fp256WideAcc::ZERO
    }
    #[inline(always)]
    fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self) {
        acc.add_prod(a, b);
    }
    #[inline(always)]
    fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc) {
        dst.add_assign_wide(src);
    }
    #[inline(always)]
    fn wide_reduce(acc: Self::WideAcc) -> Self {
        acc.reduce()
    }
    fn domain(log_size: usize) -> &'static FoldDomain<Self> {
        crate::circle::cached_domain(log_size)
    }
}

impl Scalar for Fp256 {
    type Base = Fp256;
    const ZERO: Self = Fp256::ZERO;
    const ONE: Self = Fp256::ONE;
    const BYTES: usize = 32;
    const BASE_SLOTS: usize = 1;
    type WideAcc = Fp256WideAcc;

    #[inline(always)]
    fn from_base(x: Fp256) -> Self {
        x
    }
    #[inline(always)]
    fn mul_base(self, x: Fp256) -> Self {
        self * x
    }
    #[inline(always)]
    fn square(self) -> Self {
        self.square_fast()
    }
    #[inline]
    fn inverse(self) -> Self {
        Fp256::inverse(self)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        Fp256::is_zero(self)
    }
    #[inline(always)]
    fn double(self) -> Self {
        self.double_fast()
    }
    #[inline(always)]
    fn wide_zero() -> Self::WideAcc {
        Fp256WideAcc::ZERO
    }
    #[inline(always)]
    fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self) {
        acc.add_prod(a, b);
    }
    #[inline(always)]
    fn wide_add_prod_base(acc: &mut Self::WideAcc, a: Self, b: Fp256) {
        acc.add_prod(a, b);
    }
    #[inline(always)]
    fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc) {
        dst.add_assign_wide(src);
    }
    #[inline(always)]
    fn wide_reduce(acc: Self::WideAcc) -> Self {
        acc.reduce()
    }
    #[inline(always)]
    fn butterfly_block(lo: &mut [Self], hi: &mut [Self], tw: Fp256) {
        butterfly_base_block(lo, hi, tw);
    }
    #[inline(always)]
    fn fft_tile(tile: &mut [Self], block_twiddles: &[&[Fp256]], tile_idx: usize) {
        fft_tile_base(tile, block_twiddles, tile_idx);
    }
    #[inline(always)]
    fn write_base_slots(self, dst: &mut [Fp256]) {
        dst[0] = self;
    }
    #[inline(always)]
    fn from_base_slots(slots: &[Fp256]) -> Self {
        slots[0]
    }
    #[inline(always)]
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
        weights[slot] += weight;
    }
    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    #[inline]
    fn read_bytes(input: &mut &[u8]) -> Option<Self> {
        if input.len() < 32 {
            return None;
        }
        let arr: [u8; 32] = input[..32].try_into().ok()?;
        *input = &input[32..];
        Fp256::from_le_bytes(&arr)
    }
    #[inline]
    fn sample_transcript(t: &mut Transcript) -> Self {
        Fp256::sample_transcript(t)
    }
    #[inline]
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        Fp256::sample_rng(rng)
    }
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]) {
        if vals.len() <= 8 {
            let mut stack = [0u8; 256];
            for (i, v) in vals.iter().enumerate() {
                stack[i * 32..(i + 1) * 32].copy_from_slice(&v.to_le_bytes());
            }
            t.absorb(label, &stack[..vals.len() * 32]);
        } else {
            let mut buf = Vec::with_capacity(vals.len() * 32);
            for v in vals {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            t.absorb(label, &buf);
        }
    }
}

impl Scalar for Fp256Ext2 {
    type Base = Fp256;
    const ZERO: Self = Fp256Ext2::ZERO;
    const ONE: Self = Fp256Ext2::ONE;
    const BYTES: usize = 64;
    const BASE_SLOTS: usize = 2;
    type WideAcc = Fp256Ext2WideAcc;

    #[inline(always)]
    fn from_base(x: Fp256) -> Self {
        Fp256Ext2::from_base(x)
    }
    #[inline(always)]
    fn mul_base(self, x: Fp256) -> Self {
        Fp256Ext2::mul_base(self, x)
    }
    #[inline(always)]
    fn square(self) -> Self {
        self.square_fast()
    }
    #[inline]
    fn inverse(self) -> Self {
        Fp256Ext2::inverse(self)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        Fp256Ext2::is_zero(self)
    }
    #[inline(always)]
    fn double(self) -> Self {
        Self { c0: self.c0.double_fast(), c1: self.c1.double_fast() }
    }
    #[inline(always)]
    fn wide_zero() -> Self::WideAcc {
        Fp256Ext2WideAcc::ZERO
    }
    #[inline(always)]
    fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self) {
        acc.add_prod(a, b);
    }
    #[inline(always)]
    fn wide_add_prod_base(acc: &mut Self::WideAcc, a: Self, b: Fp256) {
        acc.add_prod_base(a, b);
    }
    #[inline(always)]
    fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc) {
        dst.add_assign_wide(src);
    }
    #[inline(always)]
    fn wide_reduce(acc: Self::WideAcc) -> Self {
        acc.reduce()
    }
    #[inline(always)]
    fn butterfly_block(lo: &mut [Self], hi: &mut [Self], tw: Fp256) {
        butterfly_ext2_block(lo, hi, tw);
    }
    #[inline(always)]
    fn fft_tile(tile: &mut [Self], block_twiddles: &[&[Fp256]], tile_idx: usize) {
        fft_tile_ext2(tile, block_twiddles, tile_idx);
    }
    #[inline(always)]
    fn write_base_slots(self, dst: &mut [Fp256]) {
        dst[0] = self.c0;
        dst[1] = self.c1;
    }
    #[inline(always)]
    fn from_base_slots(slots: &[Fp256]) -> Self {
        Self { c0: slots[0], c1: slots[1] }
    }
    #[inline(always)]
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
        weights[slot] += weight;
        weights[slot + 1] += Fp256Ext2 { c0: -weight.c1, c1: weight.c0 };
    }
    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    #[inline]
    fn read_bytes(input: &mut &[u8]) -> Option<Self> {
        if input.len() < 64 {
            return None;
        }
        let arr: [u8; 64] = input[..64].try_into().ok()?;
        *input = &input[64..];
        Fp256Ext2::from_le_bytes(&arr)
    }
    #[inline]
    fn sample_transcript(t: &mut Transcript) -> Self {
        let c0 = Fp256::sample_transcript(t);
        let c1 = Fp256::sample_transcript(t);
        Self { c0, c1 }
    }
    #[inline]
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        let c0 = Fp256::sample_rng(rng);
        let c1 = Fp256::sample_rng(rng);
        Self { c0, c1 }
    }
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]) {
        if vals.len() <= 4 {
            let mut stack = [0u8; 256];
            for (i, v) in vals.iter().enumerate() {
                stack[i * 64..(i + 1) * 64].copy_from_slice(&v.to_le_bytes());
            }
            t.absorb(label, &stack[..vals.len() * 64]);
        } else {
            let mut buf = Vec::with_capacity(vals.len() * 64);
            for v in vals {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            t.absorb(label, &buf);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::XofRng;

    #[test]
    fn fp256_field_axioms_and_inverse_and_sqrt() {
        assert_eq!(Fp256::ONE.to_limbs(), [1, 0, 0, 0]);
        assert_eq!(Fp256::TWO * Fp256::INV2, Fp256::ONE);
        assert_eq!(Fp256::ZERO.inverse(), Fp256::ZERO);
        assert_eq!(Fp256::from_canonical_limbs(P256_MODULUS), None);
        assert_eq!(Fp256::from_limbs(P256_MODULUS), Fp256::ZERO);
        assert_eq!(Fp256::ZERO.to_limbs(), [0, 0, 0, 0]);
        assert_eq!((-Fp256::ONE).to_limbs(), [
            P256_MODULUS[0] - 1,
            P256_MODULUS[1],
            P256_MODULUS[2],
            P256_MODULUS[3],
        ]);

        // Adversarial boundary values near 0, 2^32, 2^64, p_256 - 1.
        let pm1 = -Fp256::ONE;
        let edges = [
            Fp256::ZERO,
            Fp256::ONE,
            pm1,
            pm1 - Fp256::ONE,
            Fp256::from_u64(u64::MAX),
            Fp256::from_u64(1u64 << 32),
            Fp256::from_u64((1u64 << 32) - 1),
            Fp256::from_limbs([0, 0, 0, 0xffff_ffff_0000_0000]),
            Fp256::from_limbs([u64::MAX, 0xffff_fffe, 0, 0xffff_ffff_0000_0001]),
            Fp256([u64::MAX - 1, 0xffff_ffff, 0, 0xffff_ffff_0000_0001]),
            Fp256([0, 0, 0, 1]),
            Fp256([1, 0, 0, 0]),
            Fp256::CURVE_GX,
            Fp256::CURVE_GY,
            Fp256::CURVE_B,
        ];
        for &a in &edges {
            for &b in &edges {
                assert_eq!(a + b, a.add_const(b), "add mismatch: {a:?} + {b:?}");
                assert_eq!(a - b, a.sub_const(b), "sub mismatch: {a:?} - {b:?}");
                assert_eq!(a * b, a.mul_const(b), "mul mismatch: {a:?} * {b:?}");
                let mut w = Fp256WideAcc::ZERO;
                w.add_prod(a, b);
                assert_eq!(w.reduce(), a.mul_const(b), "wide single mismatch");
            }
            assert_eq!(a.square_fast(), a.square(), "sqr mismatch: {a:?}");
        }
        // Max-limb wide accumulator stress (512 copies of max raw limb < p_256).
        let max_raw = Fp256([
            P256_MODULUS[0] - 1,
            P256_MODULUS[1],
            P256_MODULUS[2],
            P256_MODULUS[3],
        ]);
        let mut w_stress = Fp256WideAcc::ZERO;
        let mut n_stress = Fp256::ZERO;
        for _ in 0..512 {
            w_stress.add_prod(max_raw, max_raw);
            n_stress = n_stress.add_const(max_raw.mul_const(max_raw));
        }
        assert_eq!(w_stress.reduce(), n_stress);

        assert_eq!(pm1.square(), Fp256::ONE);
        assert_eq!(pm1 * pm1, Fp256::ONE);
        assert_eq!(Fp256::from_u64(u64::MAX), Fp256::from_limbs([u64::MAX, 0, 0, 0]));

        // Generator G is on P-256 curve: y^2 = x^3 - 3x + b.
        let gx = Fp256::CURVE_GX;
        let gy = Fp256::CURVE_GY;
        assert_eq!(gy.square(), gx * gx * gx - Fp256::THREE * gx + Fp256::CURVE_B);

        // -1 is a quadratic non-residue in F_{p_256}.
        assert!((-Fp256::ONE).sqrt().is_none());

        let mut rng = XofRng::from_seed([0x42; 32]);
        let mut wide = Fp256WideAcc::ZERO;
        let mut naive = Fp256::ZERO;
        for _ in 0..10_000 {
            let a = Fp256::sample_rng(&mut rng);
            let b = Fp256::sample_rng(&mut rng);
            assert_eq!(a + b, a.add_const(b));
            assert_eq!(a - b, a.sub_const(b));
            assert_eq!(a * b, a.mul_const(b));
            assert_eq!(a.square_fast(), a.square());
            wide.add_prod(a, b);
            naive += a * b;
        }
        assert_eq!(wide.reduce(), naive);

        for _ in 0..1_000 {
            let a = Fp256::sample_rng(&mut rng);
            let b = Fp256::sample_rng(&mut rng);
            let c = Fp256::sample_rng(&mut rng);
            assert_eq!(a + b, b + a);
            assert_eq!((a + b) - b, a);
            assert_eq!(a + (-a), Fp256::ZERO);
            assert_eq!(a.double_fast(), a + a);
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            assert_eq!(a.square_fast(), a * a);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Fp256::ONE);
                let sq = a.square_fast();
                let r = sq.sqrt().expect("square has sqrt");
                assert!(r == a || r == -a);
            }
            let bytes = a.to_le_bytes();
            assert_eq!(Fp256::from_le_bytes(&bytes), Some(a));
        }
    }

    #[test]
    fn fp256_ext2_axioms_and_inverse() {
        let mut rng = XofRng::from_seed([0x99; 32]);
        let mut wide = Fp256Ext2WideAcc::ZERO;
        let mut naive = Fp256Ext2::ZERO;
        for _ in 0..2_000 {
            let a = Fp256Ext2::sample_rng(&mut rng);
            let b = Fp256Ext2::sample_rng(&mut rng);
            let c = Fp256Ext2::sample_rng(&mut rng);
            let s = Fp256::sample_rng(&mut rng);
            assert_eq!(a * b, a.mul_const(b));
            assert_eq!(a.square_fast(), a.square());
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            assert_eq!(a.square_fast(), a * a);
            wide.add_prod(a, b);
            wide.add_prod_base(c, s);
            naive += a * b + c.mul_base(s);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Fp256Ext2::ONE);
            }
            let bytes = a.to_le_bytes();
            assert_eq!(Fp256Ext2::from_le_bytes(&bytes), Some(a));
        }
        assert_eq!(wide.reduce(), naive);
    }
}
