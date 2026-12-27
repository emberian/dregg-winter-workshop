//! The Wiedemann binary tower `GF(2^16) ⊂ GF(2^64) ⊂ GF(2^192), GF(2^320)`, `#![no_std]`, over tables of `GF(2^16)`'s logarithms
//! that a deployed program carries (`build.rs`), and a module for a browser fills when it starts ([`at_start`]).
//!
//! * Tower hierarchy:
//!   * `T_0 = F_2`
//!   * `T_1 = T_0[X_0] / (X_0^2 + X_0 + 1)`
//!   * `T_2 = T_1[X_1] / (X_1^2 + X_0 X_1 + 1)`
//!   * `T_3 = T_2[X_2] / (X_2^2 + X_1 X_2 + 1)`
//!   * `T_4 = T_3[X_3] / (X_3^2 + X_2 X_3 + 1)` (`u16`, `g = 0x0555` with `g^255 == X_3`)
//!   * `T_5 = T_4[X_4] / (X_4^2 + X_3 X_4 + 1)` (`u32`, 3-mul Karatsuba over `T_4`)
//!   * `T_6 = T_5[X_5] / (X_5^2 + X_4 X_5 + 1)` (`u64`, 3-mul Karatsuba over `T_5` = 9 `T_4` muls)
//!   * `Ext3 = T_6[Y] / (Y^3 + Y + 1)` (`[u64; 3]`, `24 B`, `|Ext3| = 2^192`; irreducible since `gcd(3, 64) = 1`).
//! * A `T_4` product is two loads of logarithms, a sum and a load; a factor of zero is tested for. `X_3`
//!   and `X_3^2` times a product are loads at constant offsets.

use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};

include!(concat!(env!("OUT_DIR"), "/gf16_meta.rs"));

#[repr(C, align(8))]
struct Table<const BYTES: usize>([u8; BYTES]);

/// `LOG16[a]` is the discrete logarithm of `a != 0`, below [`ORDER`]; `LOG16[0]` is no logarithm and never used as one.
/// `EXP16[i] = g^i` for `i < EXP16_LEN`, two periods and [`LOG_X3_SQ`]. Both are `u16` in little-endian order.
#[cfg(not(all(feature = "tables-at-start", target_arch = "wasm32")))]
static LOG16: Table<{ 65536 * 2 }> = Table(*include_bytes!(concat!(env!("OUT_DIR"), "/log16.bin")));
#[cfg(not(all(feature = "tables-at-start", target_arch = "wasm32")))]
static EXP16: Table<{ EXP16_LEN * 2 }> = Table(*include_bytes!(concat!(env!("OUT_DIR"), "/exp16.bin")));
#[cfg(all(feature = "tables-at-start", target_arch = "wasm32"))]
use at_start::{EXP16, LOG16};

/// The two tables from the images of the 16 bits under the generator.
#[cfg(any(test, all(feature = "tables-at-start", target_arch = "wasm32")))]
fn fill_tables(log: &mut [u16; 65536], exp: &mut [u16; EXP16_LEN]) {
    let mut x = 1u16;
    for (i, e) in exp.iter_mut().enumerate() {
        *e = x;
        if i < ORDER {
            log[x as usize] = i as u16;
        }
        x = (0..16).filter(|b| x >> b & 1 == 1).fold(0, |y, b| y ^ GENERATOR_TIMES[b]);
    }
}

/// The tables made before anything of the module runs. They are 400 KB of which half does not pack, and a page fetches the module.
#[cfg(all(feature = "tables-at-start", target_arch = "wasm32"))]
mod at_start {
    use super::{EXP16_LEN, Table, fill_tables};

    pub(super) static mut LOG16: Table<{ 65536 * 2 }> = Table([0; 65536 * 2]);
    pub(super) static mut EXP16: Table<{ EXP16_LEN * 2 }> = Table([0; EXP16_LEN * 2]);

    /// The linker calls what is in this section as the module starts, on its first thread; or, where the module has no start of its own, before each of its exports.
    #[used]
    #[unsafe(link_section = ".init_array")]
    static START: extern "C" fn() = {
        extern "C" fn start() {
            // SAFETY: nothing else of the module runs yet, or the tables are full. Both are aligned for `u16`, and wasm is little-endian.
            let (log, exp) = unsafe { (&mut *(&raw mut LOG16).cast(), &mut *(&raw mut EXP16).cast::<[u16; EXP16_LEN]>()) };
            if exp[0] == 0 {
                fill_tables(log, exp);
            }
        }
        start
    };
}

/// The order of the multiplicative group of `T_4`.
const ORDER: usize = 65535;

/// The offset in `LOG16` of the low 16 bits of `a`, which is zero exactly when they are.
#[inline(always)]
fn log_offset(a: u64) -> usize {
    ((a << 1) & 0x1_fffe) as usize
}

/// The logarithm at an offset of [`log_offset`].
#[inline(always)]
fn log_at(offset: usize) -> usize {
    debug_assert!(offset & 1 == 0 && offset < 65536 * 2);
    // SAFETY: the offset is even and inside the table, which is aligned.
    unsafe { *(((&raw const LOG16) as usize + offset) as *const u16) as usize }
}

/// The offset in `EXP16` of `g^sum`, for the sum of two logarithms.
#[inline(always)]
fn exp_offset(sum: usize) -> usize {
    2 * sum
}

/// `g^MORE` times the value at an offset of [`exp_offset`], for a constant `MORE` that the table's tail covers.
#[inline(always)]
fn exp_at<const MORE: usize>(offset: usize) -> u64 {
    const { assert!(MORE <= LOG_X3_SQ) };
    debug_assert!(offset & 1 == 0 && offset <= 4 * ORDER);
    // SAFETY: the offset is even, `offset / 2` at most the sum of two logarithms, and `2 ORDER + LOG_X3_SQ < EXP16_LEN`.
    unsafe { *(((&raw const EXP16) as usize + offset + 2 * MORE) as *const u16) as u64 }
}

/// The product of the values at two offsets.
#[inline(always)]
fn product_at(a: usize, b: usize) -> u64 {
    if a == 0 || b == 0 { 0 } else { exp_at::<0>(exp_offset(log_at(a) + log_at(b))) }
}

/// The product of the values at two offsets, and `X_3` times it.
#[inline(always)]
fn product_and_x3_at(a: usize, b: usize) -> (u64, u64) {
    if a == 0 || b == 0 {
        return (0, 0);
    }
    let at = exp_offset(log_at(a) + log_at(b));
    (exp_at::<0>(at), exp_at::<LOG_X3>(at))
}

/// Encoded byte width of an [`Ext3`] element (`3 * 8 = 24` bytes).
pub const EXT3_BYTES: usize = 24;

/// Bit width of [`Ext3`] (`192` bits).
pub const EXT3_BITS: usize = 192;

/// Encoded byte width of an [`Ext5`] element (`5 * 8 = 40` bytes).
pub const EXT5_BYTES: usize = 40;

/// Bit width of [`Ext5`] (`320` bits).
pub const EXT5_BITS: usize = 320;

/// `T_4 = GF(2^16)` multiplication.
#[inline(always)]
pub fn gf16_mul(a: u16, b: u16) -> u16 {
    product_at(log_offset(a as u64), log_offset(b as u64)) as u16
}

/// `a * X_3` in `T_4` (`X_3 = 0x0100 = g^LOG_X3`).
#[inline(always)]
pub fn gf16_mul_x3(a: u16) -> u16 {
    if a == 0 { 0 } else { exp_at::<LOG_X3>(exp_offset(log_at(log_offset(a as u64)))) as u16 }
}

/// `a^2` in `T_4`.
#[inline(always)]
pub fn gf16_square(a: u16) -> u16 {
    if a == 0 { 0 } else { exp_at::<0>(exp_offset(2 * log_at(log_offset(a as u64)))) as u16 }
}

/// The inverse in `T_4` (`0^-1 = 0`).
#[inline(always)]
pub fn gf16_inv(a: u16) -> u16 {
    if a == 0 { 0 } else { exp_at::<0>(exp_offset(ORDER - log_at(log_offset(a as u64)))) as u16 }
}

/// The offsets of the Karatsuba factors `[low, high, low ^ high]` of a packed `T_5`. Bits 32 to 64 are ignored, so callers can
/// leave the upper half as it is.
#[inline(always)]
fn offsets32(a: u64) -> [usize; 3] {
    let (lo, hi) = (log_offset(a), log_offset(a >> 16));
    [lo, hi, lo ^ hi]
}

/// The packed `T_5` product from the products of the three factors, the high ones' also times `X_3`.
#[inline(always)]
fn join32(p0: u64, (p1, p1_x3): (u64, u64), pm: u64) -> u64 {
    // The high half is `pm + lo + X_3 p1`, since `X_4^2 = 1 + X_3 X_4`; `lo` goes into both halves at once.
    (p0 ^ p1) * 0x1_0001 ^ ((pm ^ p1_x3) << 16)
}

/// The product of two packed `T_5` values. None of the six Karatsuba factors is zero but for one pair in ten thousand of uniform
/// ones, and [`gf32_mul_sparse`] costs a program no more than what follows the test here.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
fn gf32_mul(a: u64, b: u64) -> u64 {
    let [a0, a1, am] = offsets32(a);
    let [b0, b1, bm] = offsets32(b);
    if a0 == 0 || a1 == 0 || am == 0 || b0 == 0 || b1 == 0 || bm == 0 {
        return gf32_mul_sparse(a, b);
    }
    let p1 = exp_offset(log_at(a1) + log_at(b1));
    join32(
        exp_at::<0>(exp_offset(log_at(a0) + log_at(b0))),
        (exp_at::<0>(p1), exp_at::<LOG_X3>(p1)),
        exp_at::<0>(exp_offset(log_at(am) + log_at(bm))),
    )
}

#[cold]
#[inline(never)]
fn gf32_mul_sparse(a: u64, b: u64) -> u64 {
    let [a0, a1, am] = offsets32(a);
    let [b0, b1, bm] = offsets32(b);
    join32(product_at(a0, b0), product_and_x3_at(a1, b1), product_at(am, bm))
}

/// No logarithm: that of zero, where logarithms are kept.
const NO_LOG: u16 = u16::MAX;

#[inline(always)]
fn log_or_none(offset: usize) -> u16 {
    if offset == 0 { NO_LOG } else { log_at(offset) as u16 }
}

/// [`gf32_mul`] by a factor of which the logarithms of the three Karatsuba factors are known.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
fn pre_gf32_mul(logs: &[u16; 3], b: u64) -> u64 {
    let [b0, b1, bm] = offsets32(b);
    let [l0, l1, lm] = *logs;
    if b0 == 0 || b1 == 0 || bm == 0 || l0 == NO_LOG || l1 == NO_LOG || lm == NO_LOG {
        return pre_gf32_mul_sparse(logs, b);
    }
    let p1 = exp_offset(l1 as usize + log_at(b1));
    join32(
        exp_at::<0>(exp_offset(l0 as usize + log_at(b0))),
        (exp_at::<0>(p1), exp_at::<LOG_X3>(p1)),
        exp_at::<0>(exp_offset(lm as usize + log_at(bm))),
    )
}

#[cold]
#[inline(never)]
fn pre_gf32_mul_sparse(logs: &[u16; 3], b: u64) -> u64 {
    let [b0, b1, bm] = offsets32(b);
    let at = |l: u16, b: usize| (l != NO_LOG && b != 0).then(|| exp_offset(l as usize + log_at(b)));
    let p0 = at(logs[0], b0).map_or(0, exp_at::<0>);
    let p1 = at(logs[1], b1).map_or((0, 0), |s| (exp_at::<0>(s), exp_at::<LOG_X3>(s)));
    let pm = at(logs[2], bm).map_or(0, exp_at::<0>);
    join32(p0, p1, pm)
}

/// All BaseFold domain twiddles are in T5. A T4 scalar acts
/// independently on four T4 limbs; a T5 scalar on both T5 halves.
#[inline(always)]
fn mul_twiddle_limb(a: u64, tw: u32) -> u64 {
    if tw <= u16::MAX as u32 {
        let tw = log_offset(tw as u64);
        let scale = |x: u64| product_at(log_offset(x), tw);
        scale(a) | (scale(a >> 16) << 16) | (scale(a >> 32) << 32) | (scale(a >> 48) << 48)
    } else {
        let logs = offsets32(tw as u64).map(log_or_none);
        pre_gf32_mul(&logs, a) | (pre_gf32_mul(&logs, a >> 32) << 32)
    }
}

/// `T_5 = GF(2^32)` multiplication by `X_4`: `(q0 + q1 X_4) X_4 = q1 + (q0 ^ q1 X_3) X_4`.
#[inline(always)]
fn gf32_mul_x4(p: u32) -> u32 {
    let q0 = p as u16;
    let q1 = (p >> 16) as u16;
    (q1 as u32) | (((q0 ^ gf16_mul_x3(q1)) as u32) << 16)
}

/// `T_5 = GF(2^32)` squaring (used by `gf64_inv`).
#[inline(always)]
fn gf32_square(a: u32) -> u32 {
    let [a0, a1, _] = offsets32(a as u64);
    let s0 = product_at(a0, a0);
    let (s1, s1_x3) = product_and_x3_at(a1, a1);
    (s0 ^ s1 | s1_x3 << 16) as u32
}

/// `T_5 = GF(2^32)` inverse via conjugate norm over `T_4`.
#[inline]
fn gf32_inv(a: u32) -> u32 {
    if a == 0 {
        return 0;
    }
    let (a0, a1) = (a as u16, (a >> 16) as u16);
    let a1_x3 = gf16_mul_x3(a1);
    let conj0 = a0 ^ a1_x3;
    let norm = gf16_mul(a0, conj0) ^ gf16_square(a1);
    let norm_inv = gf16_inv(norm);
    let r0 = gf16_mul(conj0, norm_inv);
    let r1 = gf16_mul(a1, norm_inv);
    (r0 as u32) | ((r1 as u32) << 16)
}

/// Verifier operation counters (`feature = "opcount"`, measurement builds only): every `GF(2^64)`
/// product (`gf64_mul`, `PreMulGf64::mul_u64`), every `GF(2^64)` squaring, and every
/// `Ext3 x Ext3` product (`Ext3::mul_t`, `PreMulExt3::mul`; each is `6` `GF(2^64)` products).
/// Process-global and off until [`enable`]: switch them on around a single-threaded
/// verification only, so a multithreaded prover never contends on them.
#[cfg(feature = "opcount")]
pub mod opcount {
    use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
    pub static GF64_MUL: AtomicU64 = AtomicU64::new(0);
    pub static GF64_SQUARE: AtomicU64 = AtomicU64::new(0);
    pub static EXT3_MUL: AtomicU64 = AtomicU64::new(0);
    pub static EXT5_MUL: AtomicU64 = AtomicU64::new(0);
    pub static EXT5_PRE: AtomicU64 = AtomicU64::new(0);
    pub static GF64_PRE: AtomicU64 = AtomicU64::new(0);
    pub static GF64_LOG: AtomicU64 = AtomicU64::new(0);
    static ENABLED: AtomicBool = AtomicBool::new(false);

    #[inline(always)]
    pub(crate) fn bump(c: &AtomicU64) {
        if ENABLED.load(Relaxed) {
            c.fetch_add(1, Relaxed);
        }
    }

    pub fn enable(on: bool) {
        ENABLED.store(on, Relaxed);
    }

    /// `(gf64_mul, gf64_square, ext3_mul)` since the last [`reset`].
    pub fn snapshot() -> (u64, u64, u64) {
        (GF64_MUL.load(Relaxed), GF64_SQUARE.load(Relaxed), EXT3_MUL.load(Relaxed))
    }

    pub fn reset() {
        for counter in [&EXT5_MUL, &EXT5_PRE, &GF64_PRE, &GF64_LOG] {
            counter.store(0, Relaxed);
        }
        GF64_MUL.store(0, Relaxed);
        GF64_SQUARE.store(0, Relaxed);
        EXT3_MUL.store(0, Relaxed);
    }
}

/// `T_6 = GF(2^64)` Karatsuba multiplication over `T_5` (`3` calls to `gf32_mul`).
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn gf64_mul(a: u64, b: u64) -> u64 {
    #[cfg(feature = "opcount")]
    {
        opcount::bump(&opcount::GF64_MUL);
        dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, 1);
    }
    let (a0, a1) = (a, a >> 32);
    let (b0, b1) = (b, b >> 32);
    let p0 = gf32_mul(a0, b0);
    let p1 = gf32_mul(a1, b1);
    let pm = gf32_mul(a0 ^ a1, b0 ^ b1);
    let lo = p0 ^ p1;
    let hi = pm ^ lo ^ gf32_mul_x4(p1 as u32) as u64;
    lo | (hi << 32)
}

/// `T_6 = GF(2^64)` squaring.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn gf64_square(a: u64) -> u64 {
    #[cfg(feature = "opcount")]
    opcount::bump(&opcount::GF64_SQUARE);
    let square = |w: usize| exp_offset(2 * log_at(w));
    let (w0, w1, w2, w3) = (log_offset(a), log_offset(a >> 16), log_offset(a >> 32), log_offset(a >> 48));
    let s0 = if w0 == 0 { 0 } else { exp_at::<0>(square(w0)) };
    let (s1, s1_x3) = if w1 == 0 {
        (0, 0)
    } else {
        let at = square(w1);
        (exp_at::<0>(at), exp_at::<LOG_X3>(at))
    };
    let s2 = if w2 == 0 { 0 } else { exp_at::<0>(square(w2)) };
    let (s3, s3_x3, s3_x3sq) = if w3 == 0 {
        (0, 0, 0)
    } else {
        let at = square(w3);
        (exp_at::<0>(at), exp_at::<LOG_X3>(at), exp_at::<LOG_X3_SQ>(at))
    };
    let s23 = s2 ^ s3;
    (s0 ^ s1 ^ s23) | ((s1_x3 ^ s3_x3) << 16) | (s3_x3 << 32) | ((s23 ^ s3_x3sq) << 48)
}

/// `T_6` Frobenius `a^(2^16)`, which fixes `T_4`: the limbs of `X_5` and `X_4 X_5` go to constant multiples of themselves.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn gf64_frob16(a: u64) -> u64 {
    let limbs = |w: usize, logs: &[usize; 4]| {
        if w == 0 {
            return 0;
        }
        let l = log_at(w);
        let by = |c: usize| exp_at::<0>(exp_offset(l + c));
        by(logs[0]) | (by(logs[1]) << 16) | (by(logs[2]) << 32) | (by(logs[3]) << 48)
    };
    (a & 0xffff_ffff)
        ^ gf16_mul_x3((a >> 16) as u16) as u64
        ^ limbs(log_offset(a >> 32), &FROB16_C5_LOGS)
        ^ limbs(log_offset(a >> 48), &FROB16_C45_LOGS)
}

/// Exact `T_6` Frobenius `a^(2^32)`: `(a0 + a1 X_5)^(2^32) = (a0 ^ a1 X_4) + a1 X_5` (~10 CU!).
#[inline(always)]
pub fn gf64_frob32(a: u64) -> u64 {
    let a0 = a as u32;
    let a1 = (a >> 32) as u32;
    ((a0 ^ gf32_mul_x4(a1)) as u64) | ((a1 as u64) << 32)
}

/// `T_6 = GF(2^64)` exact inverse via conjugate norm over `T_5`.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn gf64_inv(a: u64) -> u64 {
    if a == 0 {
        return 0;
    }
    let (a0, a1) = (a as u32, (a >> 32) as u32);
    let a1_x4 = gf32_mul_x4(a1);
    let conj0 = a0 ^ a1_x4;
    let norm = gf32_mul(a0 as u64, conj0 as u64) as u32 ^ gf32_square(a1);
    let norm_inv = gf32_inv(norm);
    let r0 = gf32_mul(conj0 as u64, norm_inv as u64) as u32;
    let r1 = gf32_mul(a1 as u64, norm_inv as u64) as u32;
    (r0 as u64) | ((r1 as u64) << 32)
}

/// Pure bit-level tower basis multiplications on `u64` (`T_6`) by `X_0 .. X_5` (zero table loads).
#[inline(always)]
pub const fn mul_x0_u64(x: u64) -> u64 {
    const M: u64 = 0x5555_5555_5555_5555;
    let lo = x & M;
    let hi = (x >> 1) & M;
    hi | ((lo ^ hi) << 1)
}

#[inline(always)]
pub const fn mul_x1_u64(x: u64) -> u64 {
    const M: u64 = 0x3333_3333_3333_3333;
    let lo = x & M;
    let hi = (x >> 2) & M;
    hi | ((lo ^ mul_x0_u64(hi)) << 2)
}

#[inline(always)]
pub const fn mul_x2_u64(x: u64) -> u64 {
    const M: u64 = 0x0F0F_0F0F_0F0F_0F0F;
    let lo = x & M;
    let hi = (x >> 4) & M;
    hi | ((lo ^ mul_x1_u64(hi)) << 4)
}

#[inline(always)]
pub const fn mul_x3_u64(x: u64) -> u64 {
    const M: u64 = 0x00FF_00FF_00FF_00FF;
    let lo = x & M;
    let hi = (x >> 8) & M;
    hi | ((lo ^ mul_x2_u64(hi)) << 8)
}

#[inline(always)]
pub const fn mul_x4_u64(x: u64) -> u64 {
    const M: u64 = 0x0000_FFFF_0000_FFFF;
    let lo = x & M;
    let hi = (x >> 16) & M;
    hi | ((lo ^ mul_x3_u64(hi)) << 16)
}

#[inline(always)]
pub const fn mul_x5_u64(x: u64) -> u64 {
    let lo = x & 0xFFFF_FFFF;
    let hi = x >> 32;
    hi | ((lo ^ mul_x4_u64(hi)) << 32)
}

/// A fixed `GF2_64` factor by the logarithms of its nine Karatsuba factors in `T_4`.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct PreMulGf64 {
    logs: [[u16; 3]; 3],
}

impl PreMulGf64 {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn new(a: GF2_64) -> Self {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::GF64_LOG);
        let a1 = a.0 >> 32;
        Self { logs: [a.0, a1, a.0 ^ a1].map(|x| offsets32(x).map(log_or_none)) }
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_u64(&self, b: u64) -> u64 {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::GF64_PRE);
        #[cfg(feature = "opcount")]
        {
            opcount::bump(&opcount::GF64_MUL);
            dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, 1);
        }
        let b1 = b >> 32;
        let p0 = pre_gf32_mul(&self.logs[0], b);
        let p1 = pre_gf32_mul(&self.logs[1], b1);
        let pm = pre_gf32_mul(&self.logs[2], b ^ b1);
        let lo = p0 ^ p1;
        let hi = pm ^ lo ^ gf32_mul_x4(p1 as u32) as u64;
        lo | (hi << 32)
    }

    #[inline(always)]
    pub fn mul(&self, b: GF2_64) -> GF2_64 {
        GF2_64(self.mul_u64(b.0))
    }
}

// A quadratic is fixed by its values on GF(4) and infinity. For the
// product, interpolation on GF(4) folds the fourth coefficient into
// the first. Reduction by Y³+Y+1 folds it into both first and second.
#[inline(always)]
pub(crate) fn ext3_forms(Ext3([a, b, c]): Ext3) -> [u64; 5] {
    let [p, q, r, s] = eval4([a, b, c, 0]);
    [p, q, r, s, c]
}

#[inline(always)]
pub(crate) fn ext3_combine([a, b, c, d, top]: [u64; 5]) -> Ext3 {
    let [r, s, t, u] = interp4([a, b, c, d]);
    Ext3([r ^ u, s ^ u, t ^ top])
}

/// Pre-logged evaluations of a fixed [`Ext3`] multiplier.
#[derive(Clone, Copy, Debug)]
pub struct PreMulExt3 {
    f: [PreMulGf64; 5],
}

impl PreMulExt3 {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn new(a: Ext3) -> Self {
        Self { f: ext3_forms(a).map(|x| PreMulGf64::new(GF2_64(x))) }
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul(&self, rhs: Ext3) -> Ext3 {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::EXT3_MUL);
        let b = ext3_forms(rhs);
        ext3_combine(core::array::from_fn(|i| self.f[i].mul_u64(b[i])))
    }

    /// Recover the three scaled coefficients from 0, 1 and infinity.
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_gf64(&self, s: GF2_64) -> Ext3 {
        let a = self.f[0].mul_u64(s.0);
        let c = self.f[4].mul_u64(s.0);
        Ext3([a, self.f[1].mul_u64(s.0) ^ a ^ c, c])
    }
}

/// Adding the twiddle shifts all four finite evaluations equally.
/// Cache the leading coefficient and the linear term for base inputs.
#[derive(Clone, Copy, Debug)]
pub struct PreFoldExt3 {
    values: [u64; 4],
    f1: PreMulGf64,
    f2: PreMulGf64,
}

impl PreFoldExt3 {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn new(r: Ext3) -> Self {
        Self {
            values: eval4([r.0[0], r.0[1], r.0[2], 0]),
            f1: PreMulGf64::new(GF2_64(r.0[1])),
            f2: PreMulGf64::new(GF2_64(r.0[2])),
        }
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn fold_pair(&self, lo: Ext3, hi: Ext3, tw: GF2_64) -> Ext3 {
        let b = ext3_forms(lo ^ hi);
        let [a, c, d, e] = core::array::from_fn(|i| gf64_mul(self.values[i] ^ tw.0, b[i]));
        lo ^ ext3_combine([a, c, d, e, self.f2.mul_u64(b[4])])
    }

    /// Evaluate `Ext3::from_gf64(m0) ^ (r ^ tw).mul_gf64(m0 ^ m1)` reusing pre-logged `(r1, r2)`.
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn fold_pair_gf64(&self, m0: GF2_64, m1: GF2_64, tw: GF2_64) -> Ext3 {
        let dm = m0.0 ^ m1.0;
        let a0 = self.values[0] ^ tw.0;
        Ext3([m0.0 ^ gf64_mul(a0, dm), self.f1.mul_u64(dm), self.f2.mul_u64(dm)])
    }
}

/// Element of `T_6 = GF(2^64)` in the Wiedemann / Binius binary tower basis.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct GF2_64(pub u64);

impl GF2_64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    /// Tower generator `X_0` (`X_0^2 + X_0 + 1 = 0`).
    pub const X0: Self = Self(2);
    pub const BYTES: usize = 8;

    #[inline(always)]
    pub const fn new(bits: u64) -> Self {
        Self(bits)
    }

    #[inline(always)]
    pub fn mul_t(self, rhs: Self) -> Self {
        Self(gf64_mul(self.0, rhs.0))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        Self(gf64_square(self.0))
    }

    #[inline(always)]
    pub fn frob16(self) -> Self {
        Self(gf64_frob16(self.0))
    }

    #[inline(always)]
    pub fn frob32(self) -> Self {
        Self(gf64_frob32(self.0))
    }

    #[inline(always)]
    pub fn inverse(self) -> Self {
        Self(gf64_inv(self.0))
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline(always)]
    pub const fn from_bytes(b: &[u8; 8]) -> Self {
        Self(u64::from_le_bytes(*b))
    }
}

impl BitXor for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl BitXorAssign for GF2_64 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}
impl Add for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl AddAssign for GF2_64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}
impl Mul for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_t(rhs)
    }
}
impl MulAssign for GF2_64 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_t(rhs);
    }
}

/// Element `c0 + c1 Y + c2 Y^2` of `Ext3 = T_6[Y] / (Y^3 + Y + 1)` (`|Ext3| = 2^192`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Ext3(pub [u64; 3]);

impl Ext3 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);
    /// `X_0` (`X_0^2 + X_0 + 1 = 0`, so `X_0 * (X_0 + 1) == 1`).
    pub const X0: Self = Self([2, 0, 0]);
    pub const X0_PLUS_ONE: Self = Self([3, 0, 0]);
    pub const Y: Self = Self([0, 1, 0]);

    #[inline(always)]
    pub const fn from_gf64(x: GF2_64) -> Self {
        Self([x.0, 0, 0])
    }

    #[inline(always)]
    pub const fn from_bit(b: bool) -> Self {
        Self([b as u64, 0, 0])
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline(always)]
    pub const fn xor_c(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2]])
    }

    /// Five base products via evaluation on GF(4) and infinity.
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_t(self, rhs: Self) -> Self {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::EXT3_MUL);
        let a = ext3_forms(self);
        let b = ext3_forms(rhs);
        ext3_combine(core::array::from_fn(|i| gf64_mul(a[i], b[i])))
    }

    /// Multiply by a base-field scalar `s in T_6`, pre-logging `s` ONCE across all 3 limbs.
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        let pre = PreMulGf64::new(s);
        Self([pre.mul_u64(self.0[0]), pre.mul_u64(self.0[1]), pre.mul_u64(self.0[2])])
    }

    /// Pure bit-level tower basis multiplications by `X_0 .. X_5` across all 3 limbs.
    #[inline(always)]
    pub const fn mul_x0(self) -> Self {
        Self([mul_x0_u64(self.0[0]), mul_x0_u64(self.0[1]), mul_x0_u64(self.0[2])])
    }
    #[inline(always)]
    pub const fn mul_x1(self) -> Self {
        Self([mul_x1_u64(self.0[0]), mul_x1_u64(self.0[1]), mul_x1_u64(self.0[2])])
    }
    #[inline(always)]
    pub const fn mul_x2(self) -> Self {
        Self([mul_x2_u64(self.0[0]), mul_x2_u64(self.0[1]), mul_x2_u64(self.0[2])])
    }
    #[inline(always)]
    pub const fn mul_x3(self) -> Self {
        Self([mul_x3_u64(self.0[0]), mul_x3_u64(self.0[1]), mul_x3_u64(self.0[2])])
    }
    #[inline(always)]
    pub const fn mul_x4(self) -> Self {
        Self([mul_x4_u64(self.0[0]), mul_x4_u64(self.0[1]), mul_x4_u64(self.0[2])])
    }
    #[inline(always)]
    pub const fn mul_x5(self) -> Self {
        Self([mul_x5_u64(self.0[0]), mul_x5_u64(self.0[1]), mul_x5_u64(self.0[2])])
    }

    /// Squaring in `Ext3`: `(a0 + a1 Y + a2 Y^2)^2 = a0^2 + a2^2 Y + (a1^2 + a2^2) Y^2`.
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn square(self) -> Self {
        let s0 = gf64_square(self.0[0]);
        let s1 = gf64_square(self.0[1]);
        let s2 = gf64_square(self.0[2]);
        Self([s0, s2, s1 ^ s2])
    }

    /// Exact Frobenius `a^(2^16)` in `Ext3` (`16 ≡ 1 (mod 3)` => `Y^(2^16) = Y^2`, `(Y^2)^(2^16) = Y + Y^2`).
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn frob16(self) -> Self {
        let s0 = gf64_frob16(self.0[0]);
        let s1 = gf64_frob16(self.0[1]);
        let s2 = gf64_frob16(self.0[2]);
        Self([s0, s2, s1 ^ s2])
    }

    /// Exact Frobenius `a^(2^32)` in `Ext3` (`32 ≡ 2 (mod 3)` => `Y^(2^32) = Y + Y^2`, `(Y^2)^(2^32) = Y`).
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn frob32(self) -> Self {
        let s0 = gf64_frob32(self.0[0]);
        let s1 = gf64_frob32(self.0[1]);
        let s2 = gf64_frob32(self.0[2]);
        Self([s0, s1 ^ s2, s1])
    }

    /// Relative Frobenius `a^(2^64)` over `T_6`.
    #[inline(always)]
    pub const fn frob1(self) -> Self {
        Self([self.0[0], self.0[2], self.0[1] ^ self.0[2]])
    }

    /// Relative Frobenius `a^(2^128)` over `T_6`.
    #[inline(always)]
    pub const fn frob2(self) -> Self {
        Self([self.0[0], self.0[1] ^ self.0[2], self.0[1]])
    }

    /// Multiplicative inverse in `Ext3` (`0^-1 = 0`).
    pub fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let conj = self.frob1() * self.frob2();
        let norm = GF2_64((self * conj).0[0]);
        conj.mul_gf64(norm.inverse())
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; EXT3_BYTES] {
        let b0 = self.0[0].to_le_bytes();
        let b1 = self.0[1].to_le_bytes();
        let b2 = self.0[2].to_le_bytes();
        [
            b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7],
            b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7],
            b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7],
        ]
    }

    #[inline(always)]
    pub const fn from_bytes(b: &[u8; EXT3_BYTES]) -> Self {
        Self([
            u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
        ])
    }
}

impl BitXor for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl BitXorAssign for Ext3 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0[0] ^= rhs.0[0];
        self.0[1] ^= rhs.0[1];
        self.0[2] ^= rhs.0[2];
    }
}
impl Add for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl AddAssign for Ext3 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self ^= rhs;
    }
}
impl Mul for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_t(rhs)
    }
}
impl MulAssign for Ext3 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_t(rhs);
    }
}

/// Element `c0 + c1 Y + c2 Y^2 + c3 Y^3 + c4 Y^4` of `Ext5 = T_6[Y] / (Y^5 + Y^2 + 1)`
/// (`|Ext5| = 2^320`, `40 B`; irreducible over `T_6 = GF(2^64)` since `gcd(5, 64) = 1`).
///
/// Challenge field for `SolanaSecurityTier::Standard128` (QROM error `<= 2^-128` and
/// classical `<= 2^-210`, both at `2^64` queries), reusing the exact same `T_6` `LOG16` / `EXP16`
/// `.rodata` tables with zero extra static tables.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Ext5(pub [u64; 5]);

impl Ext5 {
    pub const ZERO: Self = Self([0, 0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    /// `X_0` (`X_0^2 + X_0 + 1 = 0`, so `X_0 * (X_0 + 1) == 1`).
    pub const X0: Self = Self([2, 0, 0, 0, 0]);
    pub const X0_PLUS_ONE: Self = Self([3, 0, 0, 0, 0]);
    pub const Y: Self = Self([0, 1, 0, 0, 0]);

    #[inline(always)]
    pub const fn from_gf64(x: GF2_64) -> Self {
        Self([x.0, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub const fn from_bit(b: bool) -> Self {
        Self([b as u64, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4]) == 0
    }

    #[inline(always)]
    pub const fn xor_c(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
            self.0[4] ^ rhs.0[4],
        ])
    }

    /// Direct symmetric bilinear product modulo Y^5 + Y^2 + 1.
    /// Nine base products via two four-point cosets and infinity.
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_t(self, rhs: Self) -> Self {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::EXT5_MUL);
        let a = ext5_forms(self);
        let b = ext5_forms(rhs);
        ext5_combine(core::array::from_fn(|i| gf64_mul(a[i], b[i])))
    }

    /// Multiply by a base-field scalar `s in T_6`, pre-logging `s` ONCE across all 5 limbs.
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        let pre = PreMulGf64::new(s);
        Self([
            pre.mul_u64(self.0[0]),
            pre.mul_u64(self.0[1]),
            pre.mul_u64(self.0[2]),
            pre.mul_u64(self.0[3]),
            pre.mul_u64(self.0[4]),
        ])
    }

    #[inline(always)]
    pub const fn mul_x0(self) -> Self {
        Self([
            mul_x0_u64(self.0[0]),
            mul_x0_u64(self.0[1]),
            mul_x0_u64(self.0[2]),
            mul_x0_u64(self.0[3]),
            mul_x0_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    pub const fn mul_x1(self) -> Self {
        Self([
            mul_x1_u64(self.0[0]),
            mul_x1_u64(self.0[1]),
            mul_x1_u64(self.0[2]),
            mul_x1_u64(self.0[3]),
            mul_x1_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    pub const fn mul_x2(self) -> Self {
        Self([
            mul_x2_u64(self.0[0]),
            mul_x2_u64(self.0[1]),
            mul_x2_u64(self.0[2]),
            mul_x2_u64(self.0[3]),
            mul_x2_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    pub const fn mul_x3(self) -> Self {
        Self([
            mul_x3_u64(self.0[0]),
            mul_x3_u64(self.0[1]),
            mul_x3_u64(self.0[2]),
            mul_x3_u64(self.0[3]),
            mul_x3_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    pub const fn mul_x4(self) -> Self {
        Self([
            mul_x4_u64(self.0[0]),
            mul_x4_u64(self.0[1]),
            mul_x4_u64(self.0[2]),
            mul_x4_u64(self.0[3]),
            mul_x4_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    pub const fn mul_x5(self) -> Self {
        Self([
            mul_x5_u64(self.0[0]),
            mul_x5_u64(self.0[1]),
            mul_x5_u64(self.0[2]),
            mul_x5_u64(self.0[3]),
            mul_x5_u64(self.0[4]),
        ])
    }

    /// Squaring in `Ext5`: `sum c_i^2 Y^{2i} mod (Y^5 + Y^2 + 1)` (`5` `gf64_square`s).
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn square(self) -> Self {
        let s0 = gf64_square(self.0[0]);
        let s1 = gf64_square(self.0[1]);
        let s2 = gf64_square(self.0[2]);
        let s3 = gf64_square(self.0[3]);
        let s4 = gf64_square(self.0[4]);
        Self([s0 ^ s4, s3, s1 ^ s4, s3 ^ s4, s2])
    }

    /// Exact Frobenius `a^(2^16)` in `Ext5` (`16 ≡ 1 (mod 5)` => `Y^(2^16) = Y^2`).
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn frob16(self) -> Self {
        let s0 = gf64_frob16(self.0[0]);
        let s1 = gf64_frob16(self.0[1]);
        let s2 = gf64_frob16(self.0[2]);
        let s3 = gf64_frob16(self.0[3]);
        let s4 = gf64_frob16(self.0[4]);
        Self([s0 ^ s4, s3, s1 ^ s4, s3 ^ s4, s2])
    }

    /// Exact Frobenius `a^(2^32)` in `Ext5` (`32 ≡ 2 (mod 5)` => `Y^(2^32) = Y^4`).
    #[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
    pub fn frob32(self) -> Self {
        let s0 = gf64_frob32(self.0[0]);
        let s1 = gf64_frob32(self.0[1]);
        let s2 = gf64_frob32(self.0[2]);
        let s3 = gf64_frob32(self.0[3]);
        let s4 = gf64_frob32(self.0[4]);
        Self([s0 ^ s2 ^ s4, s3 ^ s4, s2 ^ s3, s2 ^ s3 ^ s4, s1 ^ s4])
    }

    /// Relative Frobenius `a^(2^64)` over `T_6` (`64 ≡ 4 (mod 5)` => `Y^(2^64) = Y^16 = Y^4 + Y^3 + Y + 1`).
    #[inline(always)]
    pub const fn frob1(self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        Self([a0 ^ a1 ^ a3, a1 ^ a2 ^ a3, a4, a1, a1 ^ a3])
    }

    /// Multiplicative inverse in `Ext5` (`0^-1 = 0`) via 5-conjugate norm in `T_6`.
    pub fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let f1 = self.frob1();
        let f2 = f1.frob1();
        let f3 = f2.frob1();
        let f4 = f3.frob1();
        let conj = (f1 * f2) * (f3 * f4);
        let norm = GF2_64((self * conj).0[0]);
        conj.mul_gf64(norm.inverse())
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; EXT5_BYTES] {
        let b0 = self.0[0].to_le_bytes();
        let b1 = self.0[1].to_le_bytes();
        let b2 = self.0[2].to_le_bytes();
        let b3 = self.0[3].to_le_bytes();
        let b4 = self.0[4].to_le_bytes();
        [
            b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7],
            b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7],
            b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7],
            b3[0], b3[1], b3[2], b3[3], b3[4], b3[5], b3[6], b3[7],
            b4[0], b4[1], b4[2], b4[3], b4[4], b4[5], b4[6], b4[7],
        ]
    }

    #[inline(always)]
    pub const fn from_bytes(b: &[u8; EXT5_BYTES]) -> Self {
        Self([
            u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]),
            u64::from_le_bytes([b[32], b[33], b[34], b[35], b[36], b[37], b[38], b[39]]),
        ])
    }
}

impl BitXor for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl BitXorAssign for Ext5 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0[0] ^= rhs.0[0];
        self.0[1] ^= rhs.0[1];
        self.0[2] ^= rhs.0[2];
        self.0[3] ^= rhs.0[3];
        self.0[4] ^= rhs.0[4];
    }
}
impl Add for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl AddAssign for Ext5 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self ^= rhs;
    }
}
impl Mul for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_t(rhs)
    }
}
impl MulAssign for Ext5 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_t(rhs);
    }
}

// Evaluate a cubic on 0, 1, w, 1+w where w=X0 and w²=w+1.
// The two nontrivial points share one packed multiplication by w.
#[inline(always)]
fn eval4([a, b, c, d]: [u64; 4]) -> [u64; 4] {
    let bc = b ^ c;
    let y = a ^ d ^ c ^ mul_x0_u64(bc);
    [a, a ^ d ^ bc, y, y ^ bc]
}

#[inline(always)]
fn interp4([a, b, c, d]: [u64; 4]) -> [u64; 4] {
    let bc = c ^ d;
    let top = a ^ b ^ bc;
    let mid = c ^ a ^ top ^ mul_x0_u64(bc);
    [a, bc ^ mid, mid, top]
}

// Substitute Y+t, t=X1. In this tower t² = 1+w*t and t⁴+t = w.
// In characteristic two the same translation undoes itself.
#[inline(always)]
fn translate4([a, b, c, d]: [u64; 4]) -> [u64; 4] {
    let td = mul_x1_u64(d);
    let linear = b ^ d ^ mul_x0_u64(td);
    [a ^ mul_x1_u64(linear ^ mul_x1_u64(c)), linear, c ^ td, d]
}

// A quartic A = R + e*S with deg(R)<4 and S=Y⁴+Y. S vanishes
// on GF(4) and is w on t+GF(4). The ninth value is A at infinity.
#[inline(always)]
fn ext5_forms(Ext5([a, b, c, d, e]): Ext5) -> [u64; 9] {
    let r = [a, b ^ e, c, d];
    let [u, v, x, y] = eval4(r);
    let mut shifted = translate4(r);
    shifted[0] ^= mul_x0_u64(e);
    let [i, j, k, l] = eval4(shifted);
    [u, v, x, y, i, j, k, l, e]
}

// Write the degree-eight product as R + S*Q + h*S². The first four
// evaluations yield R. The translated four yield R+w*Q+w²*h, so
// Q=(1+w)*(translated+R)+w*h. Reduction is especially cheap here:
// Y*S=1 and S²=1+Y³ modulo Y⁵+Y²+1.
#[inline(always)]
fn ext5_combine([a, b, c, d, e, f, g, h, top]: [u64; 9]) -> Ext5 {
    let r = interp4([a, b, c, d]);
    let shifted = translate4(interp4([e, f, g, h]));
    let mut q: [u64; 4] = core::array::from_fn(|i| {
        let v = r[i] ^ shifted[i];
        v ^ mul_x0_u64(v)
    });
    q[0] ^= mul_x0_u64(top);
    Ext5([
        r[0] ^ q[1] ^ top,
        r[1] ^ q[2] ^ q[0],
        r[2] ^ q[3],
        r[3] ^ top,
        q[0],
    ])
}

#[test]
fn twiddles_match_full_width_products() {
    for tw in [0, 1, 2, 0x5555, 0xffff, 0x10000, 0x12345678, u32::MAX] {
        let s = GF2_64(tw as u64);
        let a = Ext5([0, u64::MAX, 1, 0x3456_1234_fedc_935a, 0x1234_1234_1234_1234]);
        let b = Ext3([a.0[3], a.0[1], a.0[4]]);
        assert_eq!(a.mul_twiddle(tw), a.mul_gf64(s));
        assert_eq!(b.mul_twiddle(tw), b.mul_gf64(s));
    }
}

// Verify every binary basis pair, including the packed subfield maps
// and both flavors of cached multiplication. The independent reference
// reduces a single monomial over the original GF64 multiplier.
#[test]
fn reduced_product_basis_certificate() {
    macro_rules! check {
        ($field:ident, $fixed:ident, $fold:ident, $n:literal, $poly:literal) => {{
            let basis = |k: usize| $field(core::array::from_fn(|l| {
                if k / 64 == l { 1u64 << (k % 64) } else { 0 }
            }));
            for i in 0..64 * $n {
                let a = basis(i);
                let fixed = $fixed::new(a);
                let tw = GF2_64(1u64 << (i % 64));
                let fold = $fold::new(a ^ $field::from_gf64(tw));
                for j in 0..64 * $n {
                    let b = basis(j);
                    let mut reduced = 1u16 << (i / 64 + j / 64);
                    for bit in ($n..2 * $n - 1).rev() {
                        if reduced & (1 << bit) != 0 { reduced ^= $poly << (bit - $n); }
                    }
                    let limb = gf64_mul(1u64 << (i % 64), 1u64 << (j % 64));
                    let want = $field(core::array::from_fn(|k| {
                        if reduced >> k & 1 != 0 { limb } else { 0 }
                    }));
                    assert_eq!(a * b, want);
                    assert_eq!(fixed.mul(b), want);
                    assert_eq!(fold.fold_pair($field::ZERO, b, tw), want);
                    if j < 64 {
                        assert_eq!(fold.fold_pair_gf64(GF2_64::ZERO, GF2_64(b.0[0]), tw), want);
                    }
                }
            }
        }};
    }
    check!(Ext3, PreMulExt3, PreFoldExt3, 3, 0b1011);
    check!(Ext5, PreMulExt5, PreFoldExt5, 5, 0b100101);
}

/// Fixed multiplier using the same nine linear forms as direct multiplication.
#[derive(Clone, Copy, Debug)]
pub struct PreMulExt5 {
    f: [PreMulGf64; 9],
}

impl PreMulExt5 {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn new(a: Ext5) -> Self {
        Self { f: ext5_forms(a).map(|x| PreMulGf64::new(GF2_64(x))) }
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn mul(&self, rhs: Ext5) -> Ext5 {
        #[cfg(feature = "opcount")]
        opcount::bump(&opcount::EXT5_PRE);
        let b = ext5_forms(rhs);
        ext5_combine(core::array::from_fn(|i| self.f[i].mul_u64(b[i])))
    }
}

/// A twiddle added to the constant term shifts all finite evaluations.
/// Keep the leading coefficient pre-logged along with the other three
/// nonconstant limbs for base-field inputs in the first tree.
#[derive(Clone, Copy, Debug)]
pub struct PreFoldExt5 {
    varying: [u64; 8],
    fixed: [PreMulGf64; 4],
}

impl PreFoldExt5 {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn new(r: Ext5) -> Self {
        let values = ext5_forms(r);
        Self {
            varying: core::array::from_fn(|i| values[i]),
            fixed: core::array::from_fn(|i| PreMulGf64::new(GF2_64(r.0[i + 1]))),
        }
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn fold_pair(&self, lo: Ext5, hi: Ext5, tw: GF2_64) -> Ext5 {
        let b = ext5_forms(lo ^ hi);
        let [p, q, r, s, u, v, x, y] =
            core::array::from_fn(|i| gf64_mul(self.varying[i] ^ tw.0, b[i]));
        lo ^ ext5_combine([p, q, r, s, u, v, x, y, self.fixed[3].mul_u64(b[8])])
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub fn fold_pair_gf64(&self, m0: GF2_64, m1: GF2_64, tw: GF2_64) -> Ext5 {
        let dm = m0.0 ^ m1.0;
        Ext5([
            m0.0 ^ gf64_mul(self.varying[0] ^ tw.0, dm),
            self.fixed[0].mul_u64(dm),
            self.fixed[1].mul_u64(dm),
            self.fixed[2].mul_u64(dm),
            self.fixed[3].mul_u64(dm),
        ])
    }
}

/// Extension field over `T_6 = GF(2^64)` shared generically between `Everyday80` ([`Ext3`]) and
/// `Standard128` ([`Ext5`]).
pub trait SlabExt:
    Copy
    + Send
    + Sync
    + Default
    + PartialEq
    + Eq
    + core::fmt::Debug
    + BitXor<Output = Self>
    + BitXorAssign
    + Mul<Output = Self>
    + MulAssign
{
    const BYTES: usize;
    const LIMBS: usize;
    const BITS: usize;
    /// Number of low hypercube variables indexing the limb slots of the HVZK inner-sumcheck mask
    /// (`2` for 3 limbs -> `2^8 = 256` slots; `3` for 5 limbs -> `2^9 = 512` slots).
    const MASK_LIMB_VARS: usize;
    const ZERO: Self;
    const ONE: Self;
    const X0: Self;
    const X0_PLUS_ONE: Self;

    type PreMul: Copy + Sync;
    type PreFold: Copy;

    fn from_gf64(x: GF2_64) -> Self;
    fn from_bit(b: bool) -> Self;
    fn is_zero(self) -> bool;
    fn limb(self, idx: usize) -> u64;
    fn limb_basis(limb: usize) -> Self;
    fn mul_gf64(self, s: GF2_64) -> Self;
    fn mul_twiddle(self, tw: u32) -> Self { self.mul_gf64(GF2_64(tw as u64)) }
    fn mul_pre_gf64(self, pre: &PreMulGf64) -> Self;
    fn mul_x0(self) -> Self;
    fn mul_x1(self) -> Self;
    fn mul_x2(self) -> Self;
    fn mul_x3(self) -> Self;
    fn mul_x4(self) -> Self;
    fn mul_x5(self) -> Self;
    fn square(self) -> Self;
    fn frob16(self) -> Self;
    fn frob32(self) -> Self;
    /// Inverse of the 32-squaring automorphism. One application of
    /// frob32 followed by the inverse of relative Frobenius.
    fn inverse_frob32(self) -> Self {
        let mut x = self.frob32();
        for _ in 1..Self::LIMBS { x = x.frob32().frob32(); }
        x
    }
    fn inverse(self) -> Self;
    fn read_le(buf: &[u8], off: usize) -> Self;
    fn write_le(self, buf: &mut [u8], off: usize);
    fn from_challenge_bytes(raw: &[u8]) -> Self;
    fn pre_mul(self) -> Self::PreMul;
    fn pre_mul_apply(pre: &Self::PreMul, rhs: Self) -> Self;
    fn pre_fold(self) -> Self::PreFold;
    fn pre_fold_pair(pre: &Self::PreFold, lo: Self, hi: Self, tw: GF2_64) -> Self;
    fn pre_fold_pair_gf64(pre: &Self::PreFold, m0: GF2_64, m1: GF2_64, tw: GF2_64) -> Self;
    fn fold_pair_direct(lo: Self, hi: Self, tw: GF2_64, r: Self) -> Self;
}

impl SlabExt for Ext3 {
    const BYTES: usize = EXT3_BYTES;
    const LIMBS: usize = 3;
    const BITS: usize = EXT3_BITS;
    const MASK_LIMB_VARS: usize = 2;
    const ZERO: Self = Ext3::ZERO;
    const ONE: Self = Ext3::ONE;
    const X0: Self = Ext3::X0;
    const X0_PLUS_ONE: Self = Ext3::X0_PLUS_ONE;

    type PreMul = PreMulExt3;
    type PreFold = PreFoldExt3;

    #[inline(always)]
    fn from_gf64(x: GF2_64) -> Self { Ext3::from_gf64(x) }
    #[inline(always)]
    fn from_bit(b: bool) -> Self { Ext3::from_bit(b) }
    #[inline(always)]
    fn is_zero(self) -> bool { Ext3::is_zero(self) }
    #[inline(always)]
    fn limb(self, idx: usize) -> u64 { self.0[idx] }
    #[inline(always)]
    fn limb_basis(limb: usize) -> Self {
        let mut v = [0u64; 3];
        v[limb] = 1;
        Ext3(v)
    }
    #[inline(always)]
    fn mul_gf64(self, s: GF2_64) -> Self { Ext3::mul_gf64(self, s) }
    #[inline(never)]
    fn mul_twiddle(self, tw: u32) -> Self { Self(self.0.map(|x| mul_twiddle_limb(x, tw))) }
    #[inline(always)]
    fn mul_pre_gf64(self, pre: &PreMulGf64) -> Self {
        Ext3([pre.mul_u64(self.0[0]), pre.mul_u64(self.0[1]), pre.mul_u64(self.0[2])])
    }
    #[inline(always)]
    fn mul_x0(self) -> Self { Ext3::mul_x0(self) }
    #[inline(always)]
    fn mul_x1(self) -> Self { Ext3::mul_x1(self) }
    #[inline(always)]
    fn mul_x2(self) -> Self { Ext3::mul_x2(self) }
    #[inline(always)]
    fn mul_x3(self) -> Self { Ext3::mul_x3(self) }
    #[inline(always)]
    fn mul_x4(self) -> Self { Ext3::mul_x4(self) }
    #[inline(always)]
    fn mul_x5(self) -> Self { Ext3::mul_x5(self) }
    #[inline(always)]
    fn square(self) -> Self { Ext3::square(self) }
    #[inline(always)]
    fn frob16(self) -> Self { Ext3::frob16(self) }
    #[inline(always)]
    fn frob32(self) -> Self { Ext3::frob32(self) }
    #[inline(always)]
    fn inverse_frob32(self) -> Self { self.frob32().frob2() }
    #[inline(always)]
    fn inverse(self) -> Self { Ext3::inverse(self) }
    #[inline(always)]
    fn read_le(buf: &[u8], off: usize) -> Self {
        assert!(off + EXT3_BYTES <= buf.len());
        // SAFETY: bounds checked above; unaligned little-endian u64 reads are sound on SBF/host/WASM.
        unsafe {
            let p = buf.as_ptr().add(off).cast::<u64>();
            Ext3([
                u64::from_le(core::ptr::read_unaligned(p)),
                u64::from_le(core::ptr::read_unaligned(p.add(1))),
                u64::from_le(core::ptr::read_unaligned(p.add(2))),
            ])
        }
    }
    #[inline(always)]
    fn write_le(self, buf: &mut [u8], off: usize) {
        assert!(off + EXT3_BYTES <= buf.len());
        // SAFETY: bounds checked above.
        unsafe {
            let p = buf.as_mut_ptr().add(off).cast::<u64>();
            core::ptr::write_unaligned(p, self.0[0].to_le());
            core::ptr::write_unaligned(p.add(1), self.0[1].to_le());
            core::ptr::write_unaligned(p.add(2), self.0[2].to_le());
        }
    }
    #[inline(always)]
    fn from_challenge_bytes(raw: &[u8]) -> Self {
        Ext3::from_bytes(raw[..EXT3_BYTES].try_into().unwrap())
    }
    #[inline(always)]
    fn pre_mul(self) -> Self::PreMul { PreMulExt3::new(self) }
    #[inline(always)]
    fn pre_mul_apply(pre: &Self::PreMul, rhs: Self) -> Self { pre.mul(rhs) }
    #[inline(always)]
    fn pre_fold(self) -> Self::PreFold { PreFoldExt3::new(self) }
    #[inline(always)]
    fn pre_fold_pair(pre: &Self::PreFold, lo: Self, hi: Self, tw: GF2_64) -> Self {
        pre.fold_pair(lo, hi, tw)
    }
    #[inline(always)]
    fn pre_fold_pair_gf64(pre: &Self::PreFold, m0: GF2_64, m1: GF2_64, tw: GF2_64) -> Self {
        pre.fold_pair_gf64(m0, m1, tw)
    }
    #[inline(always)]
    fn fold_pair_direct(lo: Self, hi: Self, tw: GF2_64, r: Self) -> Self {
        let coeff = Ext3([r.0[0] ^ tw.0, r.0[1], r.0[2]]);
        lo ^ (coeff * (lo ^ hi))
    }
}

impl SlabExt for Ext5 {
    const BYTES: usize = EXT5_BYTES;
    const LIMBS: usize = 5;
    const BITS: usize = EXT5_BITS;
    const MASK_LIMB_VARS: usize = 3;
    const ZERO: Self = Ext5::ZERO;
    const ONE: Self = Ext5::ONE;
    const X0: Self = Ext5::X0;
    const X0_PLUS_ONE: Self = Ext5::X0_PLUS_ONE;

    type PreMul = PreMulExt5;
    type PreFold = PreFoldExt5;

    #[inline(always)]
    fn from_gf64(x: GF2_64) -> Self { Ext5::from_gf64(x) }
    #[inline(always)]
    fn from_bit(b: bool) -> Self { Ext5::from_bit(b) }
    #[inline(always)]
    fn is_zero(self) -> bool { Ext5::is_zero(self) }
    #[inline(always)]
    fn limb(self, idx: usize) -> u64 { self.0[idx] }
    #[inline(always)]
    fn limb_basis(limb: usize) -> Self {
        let mut v = [0u64; 5];
        v[limb] = 1;
        Ext5(v)
    }
    #[inline(always)]
    fn mul_gf64(self, s: GF2_64) -> Self { Ext5::mul_gf64(self, s) }
    #[inline(never)]
    fn mul_twiddle(self, tw: u32) -> Self { Self(self.0.map(|x| mul_twiddle_limb(x, tw))) }
    #[inline(always)]
    fn mul_pre_gf64(self, pre: &PreMulGf64) -> Self {
        Ext5([
            pre.mul_u64(self.0[0]),
            pre.mul_u64(self.0[1]),
            pre.mul_u64(self.0[2]),
            pre.mul_u64(self.0[3]),
            pre.mul_u64(self.0[4]),
        ])
    }
    #[inline(always)]
    fn mul_x0(self) -> Self { Ext5::mul_x0(self) }
    #[inline(always)]
    fn mul_x1(self) -> Self { Ext5::mul_x1(self) }
    #[inline(always)]
    fn mul_x2(self) -> Self { Ext5::mul_x2(self) }
    #[inline(always)]
    fn mul_x3(self) -> Self { Ext5::mul_x3(self) }
    #[inline(always)]
    fn mul_x4(self) -> Self { Ext5::mul_x4(self) }
    #[inline(always)]
    fn mul_x5(self) -> Self { Ext5::mul_x5(self) }
    #[inline(always)]
    fn square(self) -> Self { Ext5::square(self) }
    #[inline(always)]
    fn frob16(self) -> Self { Ext5::frob16(self) }
    #[inline(always)]
    fn frob32(self) -> Self { Ext5::frob32(self) }
    #[inline(always)]
    fn inverse_frob32(self) -> Self { self.frob32().frob1().frob1().frob1().frob1() }
    #[inline(always)]
    fn inverse(self) -> Self { Ext5::inverse(self) }
    #[inline(always)]
    fn read_le(buf: &[u8], off: usize) -> Self {
        assert!(off + EXT5_BYTES <= buf.len());
        // SAFETY: bounds checked above.
        unsafe {
            let p = buf.as_ptr().add(off).cast::<u64>();
            Ext5([
                u64::from_le(core::ptr::read_unaligned(p)),
                u64::from_le(core::ptr::read_unaligned(p.add(1))),
                u64::from_le(core::ptr::read_unaligned(p.add(2))),
                u64::from_le(core::ptr::read_unaligned(p.add(3))),
                u64::from_le(core::ptr::read_unaligned(p.add(4))),
            ])
        }
    }
    #[inline(always)]
    fn write_le(self, buf: &mut [u8], off: usize) {
        assert!(off + EXT5_BYTES <= buf.len());
        // SAFETY: bounds checked above.
        unsafe {
            let p = buf.as_mut_ptr().add(off).cast::<u64>();
            core::ptr::write_unaligned(p, self.0[0].to_le());
            core::ptr::write_unaligned(p.add(1), self.0[1].to_le());
            core::ptr::write_unaligned(p.add(2), self.0[2].to_le());
            core::ptr::write_unaligned(p.add(3), self.0[3].to_le());
            core::ptr::write_unaligned(p.add(4), self.0[4].to_le());
        }
    }
    #[inline(always)]
    fn from_challenge_bytes(raw: &[u8]) -> Self {
        Ext5::from_bytes(raw[..EXT5_BYTES].try_into().unwrap())
    }
    #[inline(always)]
    fn pre_mul(self) -> Self::PreMul { PreMulExt5::new(self) }
    #[inline(always)]
    fn pre_mul_apply(pre: &Self::PreMul, rhs: Self) -> Self { pre.mul(rhs) }
    #[inline(always)]
    fn pre_fold(self) -> Self::PreFold { PreFoldExt5::new(self) }
    #[inline(always)]
    fn pre_fold_pair(pre: &Self::PreFold, lo: Self, hi: Self, tw: GF2_64) -> Self {
        pre.fold_pair(lo, hi, tw)
    }
    #[inline(always)]
    fn pre_fold_pair_gf64(pre: &Self::PreFold, m0: GF2_64, m1: GF2_64, tw: GF2_64) -> Self {
        pre.fold_pair_gf64(m0, m1, tw)
    }
    #[inline(always)]
    fn fold_pair_direct(lo: Self, hi: Self, tw: GF2_64, r: Self) -> Self {
        let coeff = Ext5([r.0[0] ^ tw.0, r.0[1], r.0[2], r.0[3], r.0[4]]);
        lo ^ (coeff * (lo ^ hi))
    }
}

/// Generic characteristic-2 quadratic sumcheck update over [`SlabExt`].
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn quad_next_claim_f<F: SlabExt>(claim: F, c0: F, c2: F, r: F) -> F {
    c0 ^ (r * ((claim ^ c2) ^ (r * c2)))
}

/// Generic characteristic-2 degree-3 sumcheck update on `{0, 1, X_0, X_0 + 1}` over [`SlabExt`].
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn deg3_next_claim_f<F: SlabExt>(claim: F, g0: F, g2: F, g3: F, r: F) -> F {
    // X_0^2 + X_0 = 1, hence p23 = p01 + 1. Interpolate each
    // pair using one slope product, then blend using their difference.
    let p01 = r.square() ^ r;
    let a = g0 ^ (claim * r);
    let b = g2 ^ ((g2 ^ g3) * (r ^ F::X0));
    a ^ ((a ^ b) * p01)
}

#[inline]
pub fn eq_eval_f<F: SlabExt>(a: &[F], b: &[F]) -> F {
    debug_assert_eq!(a.len(), b.len());
    if a.is_empty() {
        return F::ONE;
    }
    let mut acc = F::ONE ^ a[0] ^ b[0];
    for i in 1..a.len() {
        acc *= F::ONE ^ a[i] ^ b[i];
    }
    acc
}

#[inline]
pub fn eq_at_index_f<F: SlabExt>(r: &[F], idx: usize) -> F {
    let Some(&first) = r.first() else { return F::ONE };
    let mut acc = if idx & 1 == 1 { first } else { F::ONE ^ first };
    for (bit, &ri) in r.iter().enumerate().skip(1) {
        acc *= if ((idx >> bit) & 1) == 1 { ri } else { F::ONE ^ ri };
    }
    acc
}

pub fn fill_eq_table_f<F: SlabExt>(r: &[F], out: &mut [F]) {
    let len = 1usize << r.len();
    debug_assert!(out.len() >= len);
    out[0] = F::ONE;
    for (var, &rv) in r.iter().enumerate() {
        let half = 1usize << var;
        if half >= 4 {
            let pre = rv.pre_mul();
            for i in 0..half {
                let cur = out[i];
                let hi = F::pre_mul_apply(&pre, cur);
                out[i + half] = hi;
                out[i] = cur ^ hi;
            }
        } else {
            for i in 0..half {
                let cur = out[i];
                let hi = cur * rv;
                out[i + half] = hi;
                out[i] = cur ^ hi;
            }
        }
    }
}

#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn prefix_eq_dot_f<F: SlabExt>(tau: &[F], r: &[F], count: usize) -> F {
    debug_assert_eq!(tau.len(), r.len());
    let vars = tau.len();
    if count == 0 {
        return F::ZERO;
    }
    if count >= (1usize << vars) {
        return eq_eval_f(tau, r);
    }
    // Fold from the low bits. If the next count bit is zero, only the
    // lower half contributes. Otherwise subtract the unselected suffix
    // of the upper half from the complete sum. In characteristic two
    // lo + hi = (1+t)(1+r) + tr = 1+t+r.
    let start = count.trailing_zeros() as usize;
    let last = count.ilog2() as usize;
    let mut full = eq_eval_f(&tau[..start], &r[..start]);
    let mut part = F::ZERO;
    for i in start..vars {
        let hi = tau[i] * r[i];
        let both = F::ONE ^ tau[i] ^ r[i];
        if count >> i & 1 == 0 {
            part *= both ^ hi;
            if i < last { full *= both; }
        } else {
            let missing = hi * (full ^ part);
            full *= both;
            part = full ^ missing;
        }
    }
    part
}

#[inline]
pub fn mle_u64_with_eq_f<F: SlabExt>(mut word: u64, eq_j: &[F]) -> F {
    let mut acc = F::ZERO;
    while word != 0 {
        let j = word.trailing_zeros() as usize;
        acc ^= eq_j[j];
        word &= word - 1;
    }
    acc
}

pub fn xor_transform_f<F: SlabExt>(a: &mut [F]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let chunk = step << 1;
        let mut base = 0usize;
        while base < n {
            for i in 0..step {
                let hi = a[base + step + i];
                a[base + step + i] = hi ^ a[base + i];
            }
            base += chunk;
        }
        step = chunk;
    }
}

/// Characteristic-2 quadratic sumcheck update: `g(r)` given `g(0) = c0`, leading coeff `c2`,
/// and `g(0) + g(1) = claim`.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn quad_next_claim(claim: Ext3, c0: Ext3, c2: Ext3, r: Ext3) -> Ext3 {
    c0 ^ (r * ((claim ^ c2) ^ (r * c2)))
}

/// Characteristic-2 degree-3 sumcheck update on canonical Wiedemann-tower nodes `{0, 1, X_0, X_0 + 1}`
/// given `[g(0), g(X_0), g(X_0 + 1)]` and `g(1) = claim ^ g(0)`.
/// Because `X_0 * (X_0 + 1) == 1` in `T_1 ⊂ T_6`, all four Lagrange denominators equal `1`.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn deg3_next_claim(claim: Ext3, g0: Ext3, g2: Ext3, g3: Ext3, r: Ext3) -> Ext3 {
    let g1 = claim ^ g0;
    let r1 = r ^ Ext3::ONE;
    let r2 = r ^ Ext3::X0;
    let r3 = r ^ Ext3::X0_PLUS_ONE;
    let p01 = r * r1;
    let p23 = r2 * r3;
    let a = (g0 * r1) ^ (g1 * r);
    let b = (g2 * r3) ^ (g3 * r2);
    (a * p23) ^ (b * p01)
}

/// Evaluate `eq(a, b) = prod_i (1 + a_i + b_i)` in characteristic 2.
#[inline]
pub fn eq_eval(a: &[Ext3], b: &[Ext3]) -> Ext3 {
    eq_eval_f(a, b)
}

/// Evaluate `eq(r, idx)` at a Boolean index `idx` without allocating a table.
#[inline]
pub fn eq_at_index(r: &[Ext3], idx: usize) -> Ext3 {
    eq_at_index_f(r, idx)
}

/// Fill `out[..1 << r.len()]` with `eq(r, x)` in-place (LSB-first: bit `k` of `x` binds `r[k]`),
/// pre-logging `r[var]` for layers with `half >= 4` via [`PreMulExt3`].
pub fn fill_eq_table(r: &[Ext3], out: &mut [Ext3]) {
    fill_eq_table_f(r, out)
}

/// Evaluate `sum_{i = 0}^{count - 1} eq(tau, i) * eq(r, i)` in `O(vars)` multiplications.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline)]
pub fn prefix_eq_dot(tau: &[Ext3], r: &[Ext3], count: usize) -> Ext3 {
    prefix_eq_dot_f(tau, r, count)
}

/// Evaluate `mle_u64(word, eq_j)` where `eq_j` has length 64 (zero multiplications: pure XORs!).
#[inline]
pub fn mle_u64_with_eq(mut word: u64, eq_j: &[Ext3]) -> Ext3 {
    let mut acc = Ext3::ZERO;
    while word != 0 {
        let j = word.trailing_zeros() as usize;
        acc ^= eq_j[j];
        word &= word - 1;
    }
    acc
}

/// Maximum supported codeword domain dimension `d0 = code_word_vars + log_inv_rate` (`<= 22`: `m = 18` at `rho = 1/16`).
pub const MAX_COSET_D: usize = 22;

/// Zero-alloc Disjoint Affine Coset domain `beta + span(e_0, ..., e_{d - 1})` over `T_6 = GF(2^64)`.
#[cfg(any(test, feature = "std"))]
#[derive(Clone, Copy, Debug)]
pub struct CosetDomain {
    pub d: usize,
    pub steps: usize,
    pub tw: [[u64; MAX_COSET_D]; MAX_COSET_D],
    pub sh: [u64; MAX_COSET_D],
    /// `lead[s] = b^(s)_0`, step `s`'s first basis element before normalisation: the constant
    /// `a_(s-1)` of `What_(s-1)^2 = a_(s-1) What_s + What_(s-1)` that multiplication by the
    /// coordinate `Y` needs ([`Self::times_y_scales`]).
    pub lead: [u64; MAX_COSET_D],
}

#[cfg(any(test, feature = "std"))]
impl CosetDomain {
    /// Construct the canonical disjoint affine coset `e_d + span(e_0, ..., e_{d-1})` (`shift = 1 << d`).
    pub fn disjoint(d: usize, steps: usize) -> Self {
        assert!(d <= MAX_COSET_D && steps <= d);
        let mut basis = [GF2_64::ZERO; MAX_COSET_D];
        for i in 0..d {
            basis[i] = GF2_64::new(1u64 << i);
        }
        let mut cur_shift = GF2_64::new(1u64 << d);
        let mut tw = [[0u64; MAX_COSET_D]; MAX_COSET_D];
        let mut sh = [0u64; MAX_COSET_D];
        let mut lead = [0u64; MAX_COSET_D];
        let mut cur_len = d;
        for step in 0..steps {
            lead[step] = basis[0].0;
            let g0_inv = basis[0].inverse();
            let s = cur_shift * g0_inv;
            sh[step] = s.0;
            let mut next_basis = [GF2_64::ZERO; MAX_COSET_D];
            for i in 0..(cur_len - 1) {
                let w = basis[i + 1] * g0_inv;
                tw[step][i] = w.0;
                next_basis[i] = w.square() ^ w;
            }
            cur_shift = s.square() ^ s;
            basis = next_basis;
            cur_len -= 1;
        }
        Self { d, steps, tw, sh, lead }
    }

    /// The step-`step` coordinate `Y` of the point at index `idx`: `twiddle(step, idx >> 1) + (idx & 1)`.
    #[inline(always)]
    pub fn point(&self, step: usize, idx: usize) -> GF2_64 {
        GF2_64((idx & 1) as u64 ^ self.twiddle(step, idx >> 1).0)
    }

    /// `A_r = a_step a_(step+1) ... a_(step+r-1)` for `r = 0..=m` (`A_0 = 1`), `a_t = lead[t + 1]`:
    /// the scales of multiplication by step `step`'s coordinate `Y` on `2^m` novel-basis
    /// coefficients ([`crate::pcs::times_y_odd`]).
    pub fn times_y_scales(&self, step: usize, m: usize) -> [GF2_64; MAX_COSET_D + 1] {
        let mut out = [GF2_64::ZERO; MAX_COSET_D + 1];
        let mut acc = GF2_64::ONE;
        out[0] = acc;
        for r in 0..m {
            acc = acc * GF2_64(self.lead[step + r + 1]);
            out[r + 1] = acc;
        }
        out
    }

    /// Normalized coset twiddle `W_hat_step(point(2 * j))` computed purely by XORs (zero multiplies).
    #[inline(always)]
    pub fn twiddle(&self, step: usize, mut j: usize) -> GF2_64 {
        let mut acc = self.sh[step];
        let row = &self.tw[step];
        while j != 0 {
            let bit = j.trailing_zeros() as usize;
            acc ^= row[bit];
            j &= j - 1;
        }
        GF2_64(acc)
    }
}

/// Bit-reverse the low `bits` bits of `x`.
#[inline(always)]
pub const fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// In-place XOR (Möbius) transform on `a` of power-of-two length over `Ext3`.
pub fn xor_transform_ext3(a: &mut [Ext3]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let chunk = step << 1;
        let mut base = 0usize;
        while base < n {
            for i in 0..step {
                let hi = a[base + step + i];
                a[base + step + i] = hi ^ a[base + i];
            }
            base += chunk;
        }
        step = chunk;
    }
}

/// Zero-alloc additive FFT of `final_coeffs` (length `1 << final_vars <= 16`) onto `out`
/// (length `1 << d_final <= 128`) starting at `start_step` on `dom`.
#[cfg(any(test, feature = "std"))]
pub fn coset_additive_fft_small(
    coeffs: &[Ext3],
    d_final: usize,
    dom: &CosetDomain,
    start_step: usize,
    out: &mut [Ext3],
    tmp: &mut [Ext3],
) {
    let m = coeffs.len().trailing_zeros() as usize;
    let n = 1usize << d_final;
    debug_assert_eq!(coeffs.len(), 1 << m);
    debug_assert!(d_final >= m && out.len() >= n && tmp.len() >= n);
    for k in 0..n {
        out[k] = coeffs[bit_reverse(k >> (d_final - m), m)];
    }
    if m == 0 {
        return;
    }
    let mut in_out = true;
    for s in (0..m).rev() {
        let half_bits = d_final - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        let (src, dst): (&[Ext3], &mut [Ext3]) =
            if in_out { (&out[..n], &mut tmp[..n]) } else { (&tmp[..n], &mut out[..n]) };
        for p in 0..(n / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom.twiddle(start_step + s, p);
            let o = src[base + half + j];
            let lo = src[base + j] ^ o.mul_gf64(tw);
            dst[2 * p] = lo;
            dst[2 * p + 1] = lo ^ o;
        }
        in_out = !in_out;
    }
    if !in_out {
        out[..n].copy_from_slice(&tmp[..n]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ref_mul_t1(a: u16, b: u16) -> u16 {
        let (a0, a1, b0, b1) = (a & 1, (a >> 1) & 1, b & 1, (b >> 1) & 1);
        let (p0, p1, pm) = (a0 & b0, a1 & b1, (a0 ^ a1) & (b0 ^ b1));
        (p0 ^ p1) | ((pm ^ p0) << 1)
    }
    fn ref_mul_t2(a: u16, b: u16) -> u16 {
        let (a0, a1, b0, b1) = (a & 3, (a >> 2) & 3, b & 3, (b >> 2) & 3);
        let (p0, p1, pm) = (ref_mul_t1(a0, b0), ref_mul_t1(a1, b1), ref_mul_t1(a0 ^ a1, b0 ^ b1));
        (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ ref_mul_t1(p1, 2)) << 2)
    }
    fn ref_mul_t3(a: u16, b: u16) -> u16 {
        let (a0, a1, b0, b1) = (a & 15, (a >> 4) & 15, b & 15, (b >> 4) & 15);
        let (p0, p1, pm) = (ref_mul_t2(a0, b0), ref_mul_t2(a1, b1), ref_mul_t2(a0 ^ a1, b0 ^ b1));
        (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ ref_mul_t2(p1, 4)) << 4)
    }
    fn ref_mul_t4(a: u16, b: u16) -> u16 {
        let (a0, a1, b0, b1) = (a & 255, (a >> 8) & 255, b & 255, (b >> 8) & 255);
        let (p0, p1, pm) = (ref_mul_t3(a0, b0), ref_mul_t3(a1, b1), ref_mul_t3(a0 ^ a1, b0 ^ b1));
        (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ ref_mul_t3(p1, 16)) << 8)
    }

    #[test]
    fn gf16_log_exp_exact_edge_cases_and_tower_axioms() {
        let word = |t: &[u8], i: usize| u16::from_le_bytes([t[2 * i], t[2 * i + 1]]);
        // Those that a module fills when it starts are these.
        let (mut log, mut exp) = ([0u16; 65536], [0u16; EXP16_LEN]);
        fill_tables(&mut log, &mut exp);
        assert!((0..EXP16_LEN).all(|i| exp[i] == word(&EXP16.0, i)) && (1..65536).all(|a| log[a] == word(&LOG16.0, a)));
        // The tables are the powers of one generator and their logarithms, which with `ref_mul_t4` below is all a product uses.
        let g = word(&EXP16.0, 1);
        let mut power = 1u16;
        for i in 0..EXP16_LEN {
            assert_eq!(word(&EXP16.0, i), power, "g^{i}");
            if i < ORDER {
                assert_eq!(word(&LOG16.0, power as usize) as usize, i, "log g^{i}");
                assert!(i == 0 || power != 1, "g has a smaller order");
                assert_eq!(gf16_mul_x3(power), ref_mul_t4(power, 0x0100));
                assert_eq!(gf16_square(power), ref_mul_t4(power, power));
                assert_eq!(gf16_mul(power, gf16_inv(power)), 1);
                assert_eq!((gf16_mul(0, power), gf16_mul(power, 0)), (0, 0));
            }
            power = ref_mul_t4(power, g);
        }
        // Sums of logarithms on both sides of the order.
        let edge_logs: [usize; 8] = [0, 1, 2, 32767, 32768, 65532, 65533, 65534];
        for (la, lb) in edge_logs.iter().flat_map(|a| edge_logs.map(|b| (*a, b))) {
            let (a, b) = (word(&EXP16.0, la), word(&EXP16.0, lb));
            assert_eq!(gf16_mul(a, b), ref_mul_t4(a, b), "logarithms {la} and {lb}");
        }
        // Factors with zero limbs, and with halves that are equal, whose third Karatsuba factor is zero.
        let sparse = [0, 1, 0x1_0001, 0xffff_0000, 0x1234_1234_0000_0000, 0x1234_5678_1234_5678, 0x9abc_0000_0000_9abc, u64::MAX];
        for (a, b) in sparse.iter().flat_map(|a| sparse.map(|b| (*a, b))) {
            let bits = (0..64).filter(|i| b >> i & 1 == 1).fold(0, |s, i| s ^ gf64_mul(a, 1 << i));
            assert_eq!(gf64_mul(a, b), bits, "{a:x} {b:x}");
            assert_eq!(PreMulGf64::new(GF2_64(a)).mul_u64(b), bits, "{a:x} {b:x}");
            assert_eq!(gf64_square(a), gf64_mul(a, a));
        }
        assert_eq!(gf16_mul(0, 0), 0);
        assert_eq!(gf16_mul_x3(0), 0);
        assert_eq!(gf16_square(0), 0);
        assert_eq!(gf16_inv(0), 0);
        assert_eq!(gf64_mul(0, 0), 0);
        assert_eq!(gf64_mul(0, u64::MAX), 0);
        assert_eq!(gf64_mul(u64::MAX, 0), 0);
        assert_eq!(gf64_square(0), 0);

        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        for _ in 0..2_000 {
            let (a, b) = (next() as u16, next() as u16);
            assert_eq!(gf16_mul(a, b), ref_mul_t4(a, b));
        }

        for _ in 0..100 {
            let a = GF2_64(next());
            let b = GF2_64(next());
            let c = GF2_64(next());
            assert_eq!(a * b, b * a);
            assert_eq!(a * (b ^ c), (a * b) ^ (a * c));
            assert_eq!(a * a, a.square());
            let mut e16 = a;
            for _ in 0..16 {
                e16 = e16.square();
            }
            assert_eq!(a.frob16(), e16);
            let mut e32 = e16;
            for _ in 0..16 {
                e32 = e32.square();
            }
            assert_eq!(a.frob32(), e32);
            assert_eq!((a ^ b).square(), a.square() ^ b.square());
            assert_eq!(PreMulGf64::new(a).mul(b), a * b);
            assert_eq!(PreMulGf64::new(GF2_64::ZERO).mul(b), GF2_64::ZERO);
            assert_eq!(PreMulGf64::new(a).mul(GF2_64::ZERO), GF2_64::ZERO);
            if a.0 != 0 {
                assert_eq!(a * a.inverse(), GF2_64::ONE);
            }
            assert_eq!(mul_x0_u64(a.0), gf64_mul(a.0, 1u64 << 1));
            assert_eq!(mul_x1_u64(a.0), gf64_mul(a.0, 1u64 << 2));
            assert_eq!(mul_x2_u64(a.0), gf64_mul(a.0, 1u64 << 4));
            assert_eq!(mul_x3_u64(a.0), gf64_mul(a.0, 1u64 << 8));
            assert_eq!(mul_x4_u64(a.0), gf64_mul(a.0, 1u64 << 16));
            assert_eq!(mul_x5_u64(a.0), gf64_mul(a.0, 1u64 << 32));
            let mut sq16 = a;
            for _ in 0..16 {
                sq16 = sq16.square();
            }
            assert_eq!(gf64_frob16(a.0), sq16.0);
            let mut sq32 = sq16;
            for _ in 0..16 {
                sq32 = sq32.square();
            }
            assert_eq!(gf64_frob32(a.0), sq32.0);
        }

        let sample = GF2_64(0xDEAD_BEEF_CAFE_BABE);
        let mut p = sample;
        for _ in 0..64 {
            p = p.square();
        }
        assert_eq!(p, sample, "Frobenius a^(2^64) == a in T_6");

        let mut y_pow = Ext3::Y;
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y.frob1());
        assert_ne!(y_pow, Ext3::Y);
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y.frob2());
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y);

        for _ in 0..50 {
            let a = Ext3([next(), next(), next()]);
            let b = Ext3([next(), next(), next()]);
            let c = Ext3([next(), next(), next()]);
            let s64 = GF2_64(next());
            assert_eq!(a * a, a.square());
            let mut e16 = a;
            for _ in 0..16 {
                e16 = e16.square();
            }
            assert_eq!(a.frob16(), e16);
            let mut e32 = e16;
            for _ in 0..16 {
                e32 = e32.square();
            }
            assert_eq!(a.frob32(), e32);
            assert_eq!(a.inverse_frob32().frob32(), a);
            assert_eq!((a ^ b).square(), a.square() ^ b.square());
            assert_eq!(a * (b ^ c), (a * b) ^ (a * c));
            assert_eq!(PreMulExt3::new(a).mul(b), a * b);
            assert_eq!(PreMulExt3::new(a).mul_gf64(s64), a.mul_gf64(s64));
            let pf = PreFoldExt3::new(a);
            let coeff = Ext3([a.0[0] ^ s64.0, a.0[1], a.0[2]]);
            assert_eq!(pf.fold_pair(b, c, s64), b ^ (coeff * (b ^ c)));
            let m0 = GF2_64(b.0[0]);
            let m1 = GF2_64(c.0[0]);
            assert_eq!(pf.fold_pair_gf64(m0, m1, s64), Ext3::from_gf64(m0) ^ coeff.mul_gf64(m0 ^ m1));
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Ext3::ONE);
            }
            let eval_g = |x: Ext3| a ^ (x * (b ^ (x * (c ^ (x * Ext3([0x1234, 0x5678, 0x9abc]))))));
            let g0 = eval_g(Ext3::ZERO);
            let g1 = eval_g(Ext3::ONE);
            let g2 = eval_g(Ext3::X0);
            let g3 = eval_g(Ext3::X0_PLUS_ONE);
            let r = Ext3([next(), next(), next()]);
            assert_eq!(deg3_next_claim(g0 ^ g1, g0, g2, g3, r), eval_g(r));
        }

        let tau: [Ext3; 9] = core::array::from_fn(|_| Ext3([next(), next(), next()]));
        let r: [Ext3; 9] = core::array::from_fn(|_| Ext3([next(), next(), next()]));
        let mut et = [Ext3::ZERO; 512];
        let mut er = [Ext3::ZERO; 512];
        fill_eq_table(&tau, &mut et);
        fill_eq_table(&r, &mut er);
        let mut dense = Ext3::ZERO;
        for cnt in 0..=512 {
            if cnt > 0 {
                dense ^= et[cnt - 1] * er[cnt - 1];
            }
            assert_eq!(prefix_eq_dot(&tau, &r, cnt), dense, "cnt={cnt}");
        }

        let d = 9usize;
        let dom = CosetDomain::disjoint(d, 7);
        for step in 0..7 {
            for j in 0..(1usize << (d - 1 - step)) {
                let tw = dom.twiddle(step, j);
                assert_ne!(tw, GF2_64::ZERO);
                assert_ne!(tw, GF2_64::ONE);
            }
        }

        // Full rank 64 of the 64-conjugate Galois–Vandermonde matrix G_{i,u} = (1 << u)^{2^i}.
        let mut mat = [[GF2_64::ZERO; 64]; 64];
        for u in 0..64 {
            let mut cur = GF2_64(1u64 << u);
            for i in 0..64 {
                mat[i][u] = cur;
                cur = cur.square();
            }
        }
        for col in 0..64 {
            let piv = (col..64).find(|&row| mat[row][col] != GF2_64::ZERO).expect("full rank 64");
            mat.swap(col, piv);
            let inv = mat[col][col].inverse();
            for c in col..64 {
                mat[col][c] *= inv;
            }
            for row in (col + 1)..64 {
                let f = mat[row][col];
                if f != GF2_64::ZERO {
                    for c in col..64 {
                        mat[row][c] ^= f * mat[col][c];
                    }
                }
            }
        }
    }

    #[test]
    fn ext5_field_axioms_frobenius_premul_and_prefold() {
        fn ref_ext5_mul(a: Ext5, b: Ext5) -> Ext5 {
            let mut prod = [0u64; 9];
            for i in 0..5 {
                for j in 0..5 {
                    prod[i + j] ^= gf64_mul(a.0[i], b.0[j]);
                }
            }
            for k in (5..9).rev() {
                let v = prod[k];
                prod[k - 5] ^= v;
                prod[k - 3] ^= v;
            }
            Ext5([prod[0], prod[1], prod[2], prod[3], prod[4]])
        }

        let mut s = 0x517C_C1B7_2722_0A95u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };

        // Check relative Frobenius 5-cycle on Y: Y^(2^64)^5 == Y.
        let mut y_pow = Ext5::Y;
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext5::Y.frob1());
        assert_ne!(y_pow, Ext5::Y);
        let mut cyc = Ext5::Y;
        for _ in 0..5 {
            cyc = cyc.frob1();
        }
        assert_eq!(cyc, Ext5::Y);

        for _ in 0..40 {
            let a = Ext5([next(), next(), next(), next(), next()]);
            let b = Ext5([next(), next(), next(), next(), next()]);
            let c = Ext5([next(), next(), next(), next(), next()]);
            let s64 = GF2_64(next());

            assert_eq!(a * b, ref_ext5_mul(a, b));
            assert_eq!(a * b, b * a);
            assert_eq!(a * (b ^ c), (a * b) ^ (a * c));
            assert_eq!(a * a, a.square());
            assert_eq!((a ^ b).square(), a.square() ^ b.square());

            let mut e16 = a;
            for _ in 0..16 {
                e16 = e16.square();
            }
            assert_eq!(a.frob16(), e16);
            let mut e32 = e16;
            for _ in 0..16 {
                e32 = e32.square();
            }
            assert_eq!(a.frob32(), e32);
            assert_eq!(a.inverse_frob32().frob32(), a);
            let mut e64 = e32;
            for _ in 0..32 {
                e64 = e64.square();
            }
            assert_eq!(a.frob1(), e64);

            assert_eq!(PreMulExt5::new(a).mul(b), a * b);
            let pf = PreFoldExt5::new(a);
            assert_eq!(pf.fold_pair(b, c, s64), Ext5::fold_pair_direct(b, c, s64, a));
            let m0 = GF2_64(b.0[0]);
            let m1 = GF2_64(c.0[0]);
            assert_eq!(
                pf.fold_pair_gf64(m0, m1, s64),
                Ext5::fold_pair_direct(Ext5::from_gf64(m0), Ext5::from_gf64(m1), s64, a)
            );
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Ext5::ONE);
            }
            let raw = a.to_bytes();
            assert_eq!(Ext5::from_bytes(&raw), a);
            let eval_g = |x: Ext5| a ^ (x * (b ^ (x * (c ^ (x * Ext5([1, 2, 3, 4, 5]))))));
            let g0 = eval_g(Ext5::ZERO);
            let g1 = eval_g(Ext5::ONE);
            let g2 = eval_g(Ext5::X0);
            let g3 = eval_g(Ext5::X0_PLUS_ONE);
            let r = Ext5([next(), next(), next(), next(), next()]);
            assert_eq!(deg3_next_claim_f(g0 ^ g1, g0, g2, g3, r), eval_g(r));
        }
    }
}
