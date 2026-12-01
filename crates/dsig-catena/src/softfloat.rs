//! Exact IEEE-754 `f32`, `bf16`, `bf16x2`, and dynamic 32-bit shift lowering over `Backend`.
//!
//! Every helper here is generic over [`Backend`] and emits only 64-bit integer word operations,
//! constant shifts, and `Gamma` conditionals (no underflowing subtractions or zero divisors on
//! any taken path). [`crate::lower::EvalBackend`] evaluates the same `Prim` variants directly
//! using Rust's native IEEE-754 `f32` arithmetic, so differential tests check these word-level
//! circuits against hardware IEEE-754 bit-for-bit.

use crate::CatenaError;
use crate::lower::{Backend, Prim};

/// Canonical quiet NaN bit pattern for `f32` (matches `catena-models/src/catena/numeric.hex`).
pub(crate) const F32_QNAN: u64 = 0x7FC0_0000;
/// Canonical quiet NaN bit pattern for `bf16`.
pub(crate) const BF16_QNAN: u64 = 0x7FC0;

fn k<B: Backend>(be: &mut B, c: u64) -> Result<B::V, CatenaError> {
    be.konst(c)
}

fn bin<B: Backend>(be: &mut B, p: Prim, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    be.prim(p, x, y)
}

fn add<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Add, x, y)
}

fn sub<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Sub, x, y)
}

fn mul<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Mul, x, y)
}

fn div<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Div, x, y)
}

fn rem<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Rem, x, y)
}

fn band<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::BitAnd, x, y)
}

fn bor<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::BitOr, x, y)
}

fn bxor<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::BitXor, x, y)
}

fn lsl<B: Backend>(be: &mut B, x: B::V, s: u32) -> Result<B::V, CatenaError> {
    if s == 0 {
        return Ok(x);
    }
    let z = k(be, 0)?;
    bin(be, Prim::Lsl(s), x, z)
}

fn lsr<B: Backend>(be: &mut B, x: B::V, s: u32) -> Result<B::V, CatenaError> {
    if s == 0 {
        return Ok(x);
    }
    let z = k(be, 0)?;
    bin(be, Prim::Lsr(s), x, z)
}

fn lt<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Less, x, y)
}

fn le<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::LessEqual, x, y)
}

fn gt<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Greater, x, y)
}

fn ge<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::GreaterEqual, x, y)
}

fn eq<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::Equal, x, y)
}

fn ne<B: Backend>(be: &mut B, x: B::V, y: B::V) -> Result<B::V, CatenaError> {
    bin(be, Prim::NotEqual, x, y)
}

fn band_k<B: Backend>(be: &mut B, x: B::V, mask: u64) -> Result<B::V, CatenaError> {
    let m = k(be, mask)?;
    band(be, x, m)
}

fn bor_k<B: Backend>(be: &mut B, x: B::V, mask: u64) -> Result<B::V, CatenaError> {
    let m = k(be, mask)?;
    bor(be, x, m)
}

fn bxor_k<B: Backend>(be: &mut B, x: B::V, mask: u64) -> Result<B::V, CatenaError> {
    let m = k(be, mask)?;
    bxor(be, x, m)
}

fn eq_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    eq(be, x, cv)
}

fn ne_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    ne(be, x, cv)
}

fn lt_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    lt(be, x, cv)
}

fn le_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    le(be, x, cv)
}

fn gt_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    gt(be, x, cv)
}

fn ge_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    ge(be, x, cv)
}

fn add_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    add(be, x, cv)
}

fn sub_k<B: Backend>(be: &mut B, x: B::V, c: u64) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    sub(be, x, cv)
}

fn k_sub<B: Backend>(be: &mut B, c: u64, x: B::V) -> Result<B::V, CatenaError> {
    let cv = k(be, c)?;
    sub(be, cv, x)
}

fn bnot<B: Backend>(be: &mut B, cond: B::V) -> Result<B::V, CatenaError> {
    eq_k(be, cond, 0)
}

/// Conditional selection of a single word: `cond != 0 ? yes : no`.
pub(crate) fn select<B: Backend>(
    be: &mut B,
    cond: B::V,
    yes: B::V,
    no: B::V,
) -> Result<B::V, CatenaError> {
    let mut arm = |_be: &mut B, branch: usize, args: Vec<B::V>| Ok(vec![args[branch].clone()]);
    let out = be.cond(cond, vec![yes, no], &mut arm)?;
    Ok(out.into_iter().next().expect("select returns 1 value"))
}

/// Conditional selection of two words: `cond != 0 ? (y0, y1) : (n0, n1)`.
fn select2<B: Backend>(
    be: &mut B,
    cond: B::V,
    yes: (B::V, B::V),
    no: (B::V, B::V),
) -> Result<(B::V, B::V), CatenaError> {
    let mut arm = |_be: &mut B, branch: usize, args: Vec<B::V>| {
        if branch == 0 {
            Ok(vec![args[0].clone(), args[1].clone()])
        } else {
            Ok(vec![args[2].clone(), args[3].clone()])
        }
    };
    let out = be.cond(cond, vec![yes.0, yes.1, no.0, no.1], &mut arm)?;
    let mut it = out.into_iter();
    Ok((it.next().unwrap(), it.next().unwrap()))
}

/// Predicated two-arm computation returning one word; untaken arms are gated by `Gamma`.
fn ite1<B: Backend>(
    be: &mut B,
    cond: B::V,
    args: Vec<B::V>,
    mut yes: impl FnMut(&mut B, &[B::V]) -> Result<B::V, CatenaError>,
    mut no: impl FnMut(&mut B, &[B::V]) -> Result<B::V, CatenaError>,
) -> Result<B::V, CatenaError> {
    let mut arm = |b: &mut B, branch: usize, a: Vec<B::V>| {
        let v = if branch == 0 {
            yes(b, &a)?
        } else {
            no(b, &a)?
        };
        Ok(vec![v])
    };
    let out = be.cond(cond, args, &mut arm)?;
    Ok(out.into_iter().next().expect("ite1 returns 1 value"))
}

/// Predicated two-arm computation returning two words; untaken arms are gated by `Gamma`.
fn ite2<B: Backend>(
    be: &mut B,
    cond: B::V,
    args: Vec<B::V>,
    mut yes: impl FnMut(&mut B, &[B::V]) -> Result<(B::V, B::V), CatenaError>,
    mut no: impl FnMut(&mut B, &[B::V]) -> Result<(B::V, B::V), CatenaError>,
) -> Result<(B::V, B::V), CatenaError> {
    let mut arm = |b: &mut B, branch: usize, a: Vec<B::V>| {
        let (v0, v1) = if branch == 0 {
            yes(b, &a)?
        } else {
            no(b, &a)?
        };
        Ok(vec![v0, v1])
    };
    let out = be.cond(cond, args, &mut arm)?;
    let mut it = out.into_iter();
    Ok((it.next().unwrap(), it.next().unwrap()))
}

/// Dynamic 32-bit logical right shift (`0 <= s < 32`) via a 5-stage barrel shifter.
pub(crate) fn shr32_var<B: Backend>(
    be: &mut B,
    mut x: B::V,
    s: B::V,
) -> Result<B::V, CatenaError> {
    for shift in [1u32, 2, 4, 8, 16] {
        let bit = band_k(be, s.clone(), 1u64 << shift.trailing_zeros())?;
        let shifted = lsr(be, x.clone(), shift)?;
        x = select(be, bit, shifted, x)?;
    }
    Ok(x)
}

/// Dynamic left shift by `0 <= s < 32` via a 5-stage barrel shifter (not masked to 32 bits).
fn shl_var_5<B: Backend>(be: &mut B, mut x: B::V, s: B::V) -> Result<B::V, CatenaError> {
    for shift in [1u32, 2, 4, 8, 16] {
        let bit = band_k(be, s.clone(), 1u64 << shift.trailing_zeros())?;
        let shifted = lsl(be, x.clone(), shift)?;
        x = select(be, bit, shifted, x)?;
    }
    Ok(x)
}

/// Dynamic right shift by `0 <= s < 32`, OR-ing any shifted-out 1-bits into bit 0 (sticky bit).
fn shr64_sticky<B: Backend>(be: &mut B, mut x: B::V, s: B::V) -> Result<B::V, CatenaError> {
    for shift in [1u32, 2, 4, 8, 16] {
        let bit = band_k(be, s.clone(), 1u64 << shift.trailing_zeros())?;
        let mask = (1u64 << shift) - 1;
        let lo = band_k(be, x.clone(), mask)?;
        let dropped = ne_k(be, lo, 0)?;
        let hi = lsr(be, x.clone(), shift)?;
        let shifted = bor(be, hi, dropped)?;
        x = select(be, bit, shifted, x)?;
    }
    Ok(x)
}

/// Count leading zeros of a non-zero 32-bit value: returns `(lz, x << lz)` with bit 31 set.
fn clz32<B: Backend>(be: &mut B, mut x: B::V) -> Result<(B::V, B::V), CatenaError> {
    let mut lz = k(be, 0)?;
    for (shift, mask) in [
        (16u32, 0xFFFF_0000u64),
        (8, 0xFF00_0000),
        (4, 0xF000_0000),
        (2, 0xC000_0000),
        (1, 0x8000_0000),
    ] {
        let hi = band_k(be, x.clone(), mask)?;
        let is_zero = eq_k(be, hi, 0)?;
        let x_sh = lsl(be, x.clone(), shift)?;
        let lz_add = add_k(be, lz.clone(), u64::from(shift))?;
        (x, lz) = select2(be, is_zero, (x_sh, lz_add), (x, lz))?;
    }
    Ok((lz, x))
}

/// `f32` negation: flips bit 31.
pub(crate) fn f32_neg<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    bxor_k(be, x, 0x8000_0000)
}

/// `bf16` negation: flips bit 15.
pub(crate) fn bf16_neg<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    bxor_k(be, x, 0x8000)
}

/// `bf16` -> `f32`: shifts the 16-bit value into the upper 16 bits.
pub(crate) fn bf16_to_f32<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    let lo = band_k(be, x, 0xFFFF)?;
    lsl(be, lo, 16)
}

/// `f32` -> `bf16`: IEEE-754 round-to-nearest-even, canonicalizing NaN to `0x7FC0`.
pub(crate) fn f32_to_bf16<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    let mag = band_k(be, x.clone(), 0x7FFF_FFFF)?;
    let is_nan = gt_k(be, mag, 0x7F80_0000)?;
    let hi16 = lsr(be, x.clone(), 16)?;
    let lsb = band_k(be, hi16, 1)?;
    let bias = add_k(be, lsb, 0x7FFF)?;
    let sum = add(be, x, bias)?;
    let sum_hi = lsr(be, sum, 16)?;
    let rounded = band_k(be, sum_hi, 0xFFFF)?;
    let qnan = k(be, BF16_QNAN)?;
    select(be, is_nan, qnan, rounded)
}

/// Pack two `bf16` values into `bf16x2`: `low | (high << 16)`.
pub(crate) fn bf16x2_pack<B: Backend>(
    be: &mut B,
    lo: B::V,
    hi: B::V,
) -> Result<B::V, CatenaError> {
    let lo = band_k(be, lo, 0xFFFF)?;
    let hi_lo = band_k(be, hi, 0xFFFF)?;
    let hi_sh = lsl(be, hi_lo, 16)?;
    bor(be, lo, hi_sh)
}

/// Extract the low `bf16` from `bf16x2`.
pub(crate) fn bf16x2_low<B: Backend>(be: &mut B, p: B::V) -> Result<B::V, CatenaError> {
    band_k(be, p, 0xFFFF)
}

/// Extract the high `bf16` from `bf16x2`.
pub(crate) fn bf16x2_high<B: Backend>(be: &mut B, p: B::V) -> Result<B::V, CatenaError> {
    let hi = lsr(be, p, 16)?;
    band_k(be, hi, 0xFFFF)
}

/// Order-preserving unsigned 32-bit key for non-NaN `f32` values (with `-0.0` mapped to `+0.0`).
fn f32_order_key<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    let mag = band_k(be, x.clone(), 0x7FFF_FFFF)?;
    let is_zero = eq_k(be, mag, 0)?;
    let z = k(be, 0)?;
    let norm = select(be, is_zero, z, x)?;
    let neg = lsr(be, norm.clone(), 31)?;
    let neg_key = bxor_k(be, norm.clone(), 0xFFFF_FFFF)?;
    let pos_key = bxor_k(be, norm, 0x8000_0000)?;
    select(be, neg, neg_key, pos_key)
}

/// IEEE-754 `f32` comparison (`Less`, `LessEqual`, `Greater`, `GreaterEqual`, `Equal`, `NotEqual`,
/// `Min`, `Max`). Matches C `float` operators in `ops/numeric.rs`.
pub(crate) fn f32_cmp<B: Backend>(
    be: &mut B,
    op: Prim,
    a: B::V,
    b: B::V,
) -> Result<B::V, CatenaError> {
    let mag_a = band_k(be, a.clone(), 0x7FFF_FFFF)?;
    let mag_b = band_k(be, b.clone(), 0x7FFF_FFFF)?;
    let nan_a = gt_k(be, mag_a.clone(), 0x7F80_0000)?;
    let nan_b = gt_k(be, mag_b.clone(), 0x7F80_0000)?;
    let any_nan = bor(be, nan_a, nan_b)?;
    let no_nan = bnot(be, any_nan)?;
    match op {
        Prim::F32Equal => {
            let mag_or = bor(be, mag_a, mag_b)?;
            let both_zero = eq_k(be, mag_or, 0)?;
            let same_bits = eq(be, a, b)?;
            let eq_val = bor(be, both_zero, same_bits)?;
            band(be, no_nan, eq_val)
        }
        Prim::F32NotEqual => {
            let eq_res = f32_cmp(be, Prim::F32Equal, a, b)?;
            bnot(be, eq_res)
        }
        Prim::F32Less | Prim::F32LessEqual | Prim::F32Greater | Prim::F32GreaterEqual => {
            let ka = f32_order_key(be, a)?;
            let kb = f32_order_key(be, b)?;
            let ord = match op {
                Prim::F32Less => lt(be, ka, kb)?,
                Prim::F32LessEqual => le(be, ka, kb)?,
                Prim::F32Greater => gt(be, ka, kb)?,
                Prim::F32GreaterEqual => ge(be, ka, kb)?,
                _ => unreachable!(),
            };
            band(be, no_nan, ord)
        }
        Prim::F32Min => {
            let pred = f32_cmp(be, Prim::F32Less, a.clone(), b.clone())?;
            select(be, pred, a, b)
        }
        Prim::F32Max => {
            let pred = f32_cmp(be, Prim::F32Greater, a.clone(), b.clone())?;
            select(be, pred, a, b)
        }
        _ => unreachable!("non-comparison f32 op"),
    }
}

/// Exact `u32` -> `f32` conversion (round-to-nearest-even).
pub(crate) fn u32_to_f32<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    let x = band_k(be, x, 0xFFFF_FFFF)?;
    let is_zero = eq_k(be, x.clone(), 0)?;
    ite1(
        be,
        is_zero,
        vec![x],
        |b, _| k(b, 0),
        |b, a| {
            let (lz, norm) = clz32(b, a[0].clone())?;
            let exp = k_sub(b, 158, lz)?;
            let norm_hi = lsr(b, norm.clone(), 8)?;
            let sig = band_k(b, norm_hi, 0x7F_FFFF)?;
            let rem = band_k(b, norm, 0xFF)?;
            let gt_half = gt_k(b, rem.clone(), 0x80)?;
            let eq_half = eq_k(b, rem, 0x80)?;
            let lsb = band_k(b, sig.clone(), 1)?;
            let tie = band(b, eq_half, lsb)?;
            let round_up = bor(b, gt_half, tie)?;
            let exp_sh = lsl(b, exp, 23)?;
            let base = bor(b, exp_sh, sig)?;
            add(b, base, round_up)
        },
    )
}

/// Exact `catena_round_to_u32(float)` (`prelude.rs:39-49`): asserts `0.0 <= x <= UINT32_MAX`,
/// rounds to nearest even integer.
pub(crate) fn round_to_u32<B: Backend>(be: &mut B, x: B::V) -> Result<B::V, CatenaError> {
    let x = band_k(be, x, 0xFFFF_FFFF)?;
    let sign = lsr(be, x.clone(), 31)?;
    let mag = band_k(be, x.clone(), 0x7FFF_FFFF)?;
    let x_sh23 = lsr(be, x.clone(), 23)?;
    let exp = band_k(be, x_sh23, 0xFF)?;
    let frac = band_k(be, x, 0x7F_FFFF)?;
    let is_zero = eq_k(be, mag, 0)?;
    let nonneg = eq_k(be, sign, 0)?;
    let exp_ok = lt_k(be, exp.clone(), 159)?;
    let in_range = band(be, nonneg, exp_ok)?;
    let ok = bor(be, is_zero, in_range)?;
    let z = k(be, 0)?;
    let _ = bin(be, Prim::Assert, ok, z)?;

    let lt_126 = lt_k(be, exp.clone(), 126)?;
    ite1(
        be,
        lt_126,
        vec![exp, frac],
        |b, _| k(b, 0),
        |b, a| {
            let (exp, frac) = (a[0].clone(), a[1].clone());
            let is_126 = eq_k(b, exp.clone(), 126)?;
            ite1(
                b,
                is_126,
                vec![exp, frac],
                |b, a| ne_k(b, a[1].clone(), 0),
                |b, a| {
                    let (exp, frac) = (a[0].clone(), a[1].clone());
                    let sig = bor_k(b, frac, 0x80_0000)?;
                    let le_150 = le_k(b, exp.clone(), 150)?;
                    ite1(
                        b,
                        le_150,
                        vec![exp, sig],
                        |b, a| {
                            let shift = k_sub(b, 150, a[0].clone())?;
                            let sig = a[1].clone();
                            let is_s0 = eq_k(b, shift.clone(), 0)?;
                            ite1(
                                b,
                                is_s0,
                                vec![shift, sig],
                                |_, a| Ok(a[1].clone()),
                                |b, a| {
                                    let (shift, sig) = (a[0].clone(), a[1].clone());
                                    let int_part = shr32_var(b, sig.clone(), shift.clone())?;
                                    let sm1 = sub_k(b, shift.clone(), 1)?;
                                    let one = k(b, 1)?;
                                    let half = shl_var_5(b, one.clone(), sm1)?;
                                    let full = shl_var_5(b, one, shift)?;
                                    let mask = sub_k(b, full, 1)?;
                                    let rem = band(b, sig, mask)?;
                                    let gt_h = gt(b, rem.clone(), half.clone())?;
                                    let eq_h = eq(b, rem, half)?;
                                    let odd = band_k(b, int_part.clone(), 1)?;
                                    let tie = band(b, eq_h, odd)?;
                                    let inc = bor(b, gt_h, tie)?;
                                    add(b, int_part, inc)
                                },
                            )
                        },
                        |b, a| {
                            let lshift = sub_k(b, a[0].clone(), 150)?;
                            let res = shl_var_5(b, a[1].clone(), lshift)?;
                            band_k(b, res, 0xFFFF_FFFF)
                        },
                    )
                },
            )
        },
    )
}

/// Shared normal/subnormal rounding and packing for `f32`:
/// - `out_sign`: `0` or `0x8000_0000`
/// - `e_off256`: biased exponent `+ 256` (so real biased exp `1` is `257`, `254` is `510`)
/// - `sig27`: 27-bit value with bit 26 set (`[2^26, 2^27 - 1]`), bits `2..0` = guard/round/sticky.
fn pack_f32<B: Backend>(
    be: &mut B,
    out_sign: B::V,
    e_off256: B::V,
    sig27: B::V,
) -> Result<B::V, CatenaError> {
    let is_normal = ge_k(be, e_off256.clone(), 257)?;
    ite1(
        be,
        is_normal,
        vec![out_sign, e_off256, sig27],
        |b, a| {
            let (out_sign, e_off256, sig27) = (a[0].clone(), a[1].clone(), a[2].clone());
            let ovf = ge_k(b, e_off256.clone(), 511)?;
            ite1(
                b,
                ovf,
                vec![out_sign, e_off256, sig27],
                |b, a| bor_k(b, a[0].clone(), 0x7F80_0000),
                |b, a| {
                    let (out_sign, e_off256, sig27) = (a[0].clone(), a[1].clone(), a[2].clone());
                    let rem3 = band_k(b, sig27.clone(), 7)?;
                    let sig24 = lsr(b, sig27, 3)?;
                    let gt4 = gt_k(b, rem3.clone(), 4)?;
                    let eq4 = eq_k(b, rem3, 4)?;
                    let odd = band_k(b, sig24.clone(), 1)?;
                    let tie = band(b, eq4, odd)?;
                    let round_up = bor(b, gt4, tie)?;
                    let rounded = add(b, sig24, round_up)?;
                    let e_m1 = sub_k(b, e_off256, 257)?;
                    let e_sh = lsl(b, e_m1, 23)?;
                    let mag = add(b, e_sh, rounded)?;
                    bor(b, out_sign, mag)
                },
            )
        },
        |b, a| {
            let (out_sign, e_off256, sig27) = (a[0].clone(), a[1].clone(), a[2].clone());
            let shift = k_sub(b, 257, e_off256)?;
            let too_small = ge_k(b, shift.clone(), 28)?;
            ite1(
                b,
                too_small,
                vec![out_sign, shift, sig27],
                |_, a| Ok(a[0].clone()),
                |b, a| {
                    let (out_sign, shift, sig27) = (a[0].clone(), a[1].clone(), a[2].clone());
                    let shifted = shr64_sticky(b, sig27, shift)?;
                    let rem3 = band_k(b, shifted.clone(), 7)?;
                    let sig24 = lsr(b, shifted, 3)?;
                    let gt4 = gt_k(b, rem3.clone(), 4)?;
                    let eq4 = eq_k(b, rem3, 4)?;
                    let odd = band_k(b, sig24.clone(), 1)?;
                    let tie = band(b, eq4, odd)?;
                    let round_up = bor(b, gt4, tie)?;
                    let mag = add(b, sig24, round_up)?;
                    bor(b, out_sign, mag)
                },
            )
        },
    )
}

/// Normalize a finite non-zero `f32`'s `(exp, frac)` into `(e_off256, mant24)` with bit 23 set.
fn normalize_f32<B: Backend>(
    be: &mut B,
    exp: B::V,
    frac: B::V,
) -> Result<(B::V, B::V), CatenaError> {
    let is_sub = eq_k(be, exp.clone(), 0)?;
    ite2(
        be,
        is_sub,
        vec![exp, frac],
        |b, a| {
            let (lz, norm) = clz32(b, a[1].clone())?;
            let e_off = k_sub(b, 265, lz)?;
            let mant = lsr(b, norm, 8)?;
            Ok((e_off, mant))
        },
        |b, a| {
            let e_off = add_k(b, a[0].clone(), 256)?;
            let mant = bor_k(b, a[1].clone(), 0x80_0000)?;
            Ok((e_off, mant))
        },
    )
}

/// Exact IEEE-754 `f32` multiplication (round-to-nearest-even, canonical NaN).
pub(crate) fn f32_mul<B: Backend>(be: &mut B, a: B::V, b: B::V) -> Result<B::V, CatenaError> {
    let sa = lsr(be, a.clone(), 31)?;
    let a_sh23 = lsr(be, a.clone(), 23)?;
    let ea = band_k(be, a_sh23, 0xFF)?;
    let fa = band_k(be, a.clone(), 0x7F_FFFF)?;
    let sb = lsr(be, b.clone(), 31)?;
    let b_sh23 = lsr(be, b.clone(), 23)?;
    let eb = band_k(be, b_sh23, 0xFF)?;
    let fb = band_k(be, b.clone(), 0x7F_FFFF)?;
    let sxor = bxor(be, sa, sb)?;
    let out_sign = lsl(be, sxor, 31)?;

    let mag_a = band_k(be, a, 0x7FFF_FFFF)?;
    let mag_b = band_k(be, b, 0x7FFF_FFFF)?;
    let a_zero = eq_k(be, mag_a, 0)?;
    let b_zero = eq_k(be, mag_b, 0)?;
    let ea_255 = eq_k(be, ea.clone(), 255)?;
    let eb_255 = eq_k(be, eb.clone(), 255)?;
    let fa_z = eq_k(be, fa.clone(), 0)?;
    let fb_z = eq_k(be, fb.clone(), 0)?;
    let fa_nz = ne_k(be, fa.clone(), 0)?;
    let fb_nz = ne_k(be, fb.clone(), 0)?;
    let a_inf = band(be, ea_255.clone(), fa_z)?;
    let b_inf = band(be, eb_255.clone(), fb_z)?;
    let a_nan = band(be, ea_255, fa_nz)?;
    let b_nan = band(be, eb_255, fb_nz)?;
    let iz1 = band(be, a_inf.clone(), b_zero.clone())?;
    let iz2 = band(be, b_inf.clone(), a_zero.clone())?;
    let inf_zero = bor(be, iz1, iz2)?;
    let any_nan = bor(be, a_nan, b_nan)?;
    let res_nan = bor(be, any_nan, inf_zero)?;
    let res_inf = bor(be, a_inf, b_inf)?;
    let res_zero = bor(be, a_zero, b_zero)?;

    let sp1 = bor(be, res_nan.clone(), res_inf.clone())?;
    let special = bor(be, sp1, res_zero)?;
    ite1(
        be,
        special,
        vec![res_nan, res_inf, out_sign, ea, fa, eb, fb],
        |be, v| {
            let (res_nan, res_inf, out_sign) = (v[0].clone(), v[1].clone(), v[2].clone());
            let qnan = k(be, F32_QNAN)?;
            let inf = bor_k(be, out_sign.clone(), 0x7F80_0000)?;
            let non_nan = select(be, res_inf, inf, out_sign)?;
            select(be, res_nan, qnan, non_nan)
        },
        |be, v| {
            let (out_sign, ea, fa, eb, fb) = (
                v[2].clone(),
                v[3].clone(),
                v[4].clone(),
                v[5].clone(),
                v[6].clone(),
            );
            let (e_a, m_a) = normalize_f32(be, ea, fa)?;
            let (e_b, m_b) = normalize_f32(be, eb, fb)?;
            let prod = mul(be, m_a, m_b)?;
            let carry = lsr(be, prod.clone(), 47)?;
            let lo20 = band_k(be, prod.clone(), (1u64 << 20) - 1)?;
            let st20 = ne_k(be, lo20, 0)?;
            let p20 = lsr(be, prod.clone(), 20)?;
            let sig_c0 = bor(be, p20, st20)?;
            let lo21 = band_k(be, prod.clone(), (1u64 << 21) - 1)?;
            let st21 = ne_k(be, lo21, 0)?;
            let p21 = lsr(be, prod, 21)?;
            let sig_c1 = bor(be, p21, st21)?;
            let sig27 = select(be, carry.clone(), sig_c1, sig_c0)?;
            let e_ab = add(be, e_a, e_b)?;
            let e_sum = add(be, e_ab, carry)?;
            let e_prod = sub_k(be, e_sum, 383)?;
            pack_f32(be, out_sign, e_prod, sig27)
        },
    )
}

/// Exact IEEE-754 `f32` division (round-to-nearest-even, canonical NaN).
pub(crate) fn f32_div<B: Backend>(be: &mut B, a: B::V, b: B::V) -> Result<B::V, CatenaError> {
    let sa = lsr(be, a.clone(), 31)?;
    let a_sh23 = lsr(be, a.clone(), 23)?;
    let ea = band_k(be, a_sh23, 0xFF)?;
    let fa = band_k(be, a.clone(), 0x7F_FFFF)?;
    let sb = lsr(be, b.clone(), 31)?;
    let b_sh23 = lsr(be, b.clone(), 23)?;
    let eb = band_k(be, b_sh23, 0xFF)?;
    let fb = band_k(be, b.clone(), 0x7F_FFFF)?;
    let sxor = bxor(be, sa, sb)?;
    let out_sign = lsl(be, sxor, 31)?;

    let mag_a = band_k(be, a, 0x7FFF_FFFF)?;
    let mag_b = band_k(be, b, 0x7FFF_FFFF)?;
    let a_zero = eq_k(be, mag_a, 0)?;
    let b_zero = eq_k(be, mag_b, 0)?;
    let ea_255 = eq_k(be, ea.clone(), 255)?;
    let eb_255 = eq_k(be, eb.clone(), 255)?;
    let fa_z = eq_k(be, fa.clone(), 0)?;
    let fb_z = eq_k(be, fb.clone(), 0)?;
    let fa_nz = ne_k(be, fa.clone(), 0)?;
    let fb_nz = ne_k(be, fb.clone(), 0)?;
    let a_inf = band(be, ea_255.clone(), fa_z)?;
    let b_inf = band(be, eb_255.clone(), fb_z)?;
    let a_nan = band(be, ea_255, fa_nz)?;
    let b_nan = band(be, eb_255, fb_nz)?;
    let ii = band(be, a_inf.clone(), b_inf.clone())?;
    let zz = band(be, a_zero.clone(), b_zero.clone())?;
    let indet = bor(be, ii, zz)?;
    let any_nan = bor(be, a_nan, b_nan)?;
    let res_nan = bor(be, any_nan, indet)?;
    let res_inf = bor(be, a_inf, b_zero)?;
    let res_zero = bor(be, a_zero, b_inf)?;

    let sp1 = bor(be, res_nan.clone(), res_inf.clone())?;
    let special = bor(be, sp1, res_zero)?;
    ite1(
        be,
        special,
        vec![res_nan, res_inf, out_sign, ea, fa, eb, fb],
        |be, v| {
            let (res_nan, res_inf, out_sign) = (v[0].clone(), v[1].clone(), v[2].clone());
            let qnan = k(be, F32_QNAN)?;
            let inf = bor_k(be, out_sign.clone(), 0x7F80_0000)?;
            let non_nan = select(be, res_inf, inf, out_sign)?;
            select(be, res_nan, qnan, non_nan)
        },
        |be, v| {
            let (out_sign, ea, fa, eb, fb) = (
                v[2].clone(),
                v[3].clone(),
                v[4].clone(),
                v[5].clone(),
                v[6].clone(),
            );
            let (e_a, m_a) = normalize_f32(be, ea, fa)?;
            let (e_b, m_b) = normalize_f32(be, eb, fb)?;
            let is_lt = lt(be, m_a.clone(), m_b.clone())?;
            let n26 = lsl(be, m_a.clone(), 26)?;
            let n25 = lsl(be, m_a, 25)?;
            let num = select(be, is_lt.clone(), n26, n25)?;
            let q = div(be, num.clone(), m_b.clone())?;
            let r = rem(be, num, m_b)?;
            let q1 = lsl(be, q, 1)?;
            let st = ne_k(be, r, 0)?;
            let sig27 = bor(be, q1, st)?;
            let e_num = add_k(be, e_a, 383)?;
            let e_den = add(be, e_b, is_lt)?;
            let e_div = sub(be, e_num, e_den)?;
            pack_f32(be, out_sign, e_div, sig27)
        },
    )
}

/// Exact IEEE-754 `f32` addition (round-to-nearest-even, canonical NaN).
pub(crate) fn f32_add<B: Backend>(be: &mut B, a: B::V, b: B::V) -> Result<B::V, CatenaError> {
    let sa = lsr(be, a.clone(), 31)?;
    let mag_a = band_k(be, a.clone(), 0x7FFF_FFFF)?;
    let a_sh23 = lsr(be, a.clone(), 23)?;
    let ea = band_k(be, a_sh23, 0xFF)?;
    let fa = band_k(be, a.clone(), 0x7F_FFFF)?;
    let sb = lsr(be, b.clone(), 31)?;
    let mag_b = band_k(be, b.clone(), 0x7FFF_FFFF)?;
    let b_sh23 = lsr(be, b.clone(), 23)?;
    let eb = band_k(be, b_sh23, 0xFF)?;
    let fb = band_k(be, b.clone(), 0x7F_FFFF)?;

    let a_zero = eq_k(be, mag_a.clone(), 0)?;
    let b_zero = eq_k(be, mag_b.clone(), 0)?;
    let ea_255 = eq_k(be, ea, 255)?;
    let eb_255 = eq_k(be, eb, 255)?;
    let fa_z = eq_k(be, fa.clone(), 0)?;
    let fb_z = eq_k(be, fb.clone(), 0)?;
    let fa_nz = ne_k(be, fa, 0)?;
    let fb_nz = ne_k(be, fb, 0)?;
    let a_inf = band(be, ea_255.clone(), fa_z)?;
    let b_inf = band(be, eb_255.clone(), fb_z)?;
    let a_nan = band(be, ea_255, fa_nz)?;
    let b_nan = band(be, eb_255, fb_nz)?;
    let both_inf = band(be, a_inf.clone(), b_inf.clone())?;
    let diff_sign = ne(be, sa.clone(), sb.clone())?;
    let opp_inf = band(be, both_inf, diff_sign)?;
    let any_nan = bor(be, a_nan, b_nan)?;
    let res_nan = bor(be, any_nan, opp_inf)?;
    let both_zero = band(be, a_zero, b_zero)?;
    let any_inf = bor(be, a_inf.clone(), b_inf.clone())?;
    let sp1 = bor(be, res_nan.clone(), any_inf)?;
    let special = bor(be, sp1, both_zero)?;

    ite1(
        be,
        special,
        vec![res_nan, a_inf, b_inf, a, b, sa, sb, mag_a, mag_b],
        |be, v| {
            let (res_nan, a_inf, b_inf, a, b, sa, sb) = (
                v[0].clone(),
                v[1].clone(),
                v[2].clone(),
                v[3].clone(),
                v[4].clone(),
                v[5].clone(),
                v[6].clone(),
            );
            let qnan = k(be, F32_QNAN)?;
            let s_and = band(be, sa, sb)?;
            let zero_sign = lsl(be, s_and, 31)?;
            let r1 = select(be, b_inf, b, zero_sign)?;
            let r2 = select(be, a_inf, a, r1)?;
            select(be, res_nan, qnan, r2)
        },
        |be, v| {
            let (a, b, mag_a, mag_b) = (v[3].clone(), v[4].clone(), v[7].clone(), v[8].clone());
            let swap = lt(be, mag_a, mag_b)?;
            let (x, y) = select2(be, swap, (b.clone(), a.clone()), (a, b))?;
            let sx = lsr(be, x.clone(), 31)?;
            let x_sh23 = lsr(be, x.clone(), 23)?;
            let ex = band_k(be, x_sh23, 0xFF)?;
            let fx = band_k(be, x, 0x7F_FFFF)?;
            let sy = lsr(be, y.clone(), 31)?;
            let y_sh23 = lsr(be, y.clone(), 23)?;
            let ey = band_k(be, y_sh23, 0xFF)?;
            let fy = band_k(be, y, 0x7F_FFFF)?;
            let out_sign = lsl(be, sx.clone(), 31)?;

            let ex_zero = eq_k(be, ex.clone(), 0)?;
            let ey_zero = eq_k(be, ey.clone(), 0)?;
            let one = k(be, 1)?;
            let eff_ex = select(be, ex_zero.clone(), one.clone(), ex)?;
            let eff_ey = select(be, ey_zero.clone(), one, ey)?;
            let fx_norm = bor_k(be, fx.clone(), 0x80_0000)?;
            let mx = select(be, ex_zero.clone(), fx, fx_norm)?;
            let fy_norm = bor_k(be, fy.clone(), 0x80_0000)?;
            let my = select(be, ey_zero, fy, fy_norm)?;
            let ax = lsl(be, mx, 3)?;
            let ay = lsl(be, my, 3)?;

            let d = sub(be, eff_ex.clone(), eff_ey)?;
            let big_d = ge_k(be, d.clone(), 27)?;
            let ay_aligned = ite1(
                be,
                big_d,
                vec![ay, d],
                |be, v| ne_k(be, v[0].clone(), 0),
                |be, v| {
                    let sh = band_k(be, v[1].clone(), 31)?;
                    shr64_sticky(be, v[0].clone(), sh)
                },
            )?;

            let same_sign = eq(be, sx, sy)?;
            ite1(
                be,
                same_sign,
                vec![out_sign, ex_zero, eff_ex, ax, ay_aligned],
                |be, v| {
                    let (out_sign, ex_zero, eff_ex, ax, ay_al) = (
                        v[0].clone(),
                        v[1].clone(),
                        v[2].clone(),
                        v[3].clone(),
                        v[4].clone(),
                    );
                    let sum = add(be, ax, ay_al)?;
                    ite1(
                        be,
                        ex_zero,
                        vec![out_sign, eff_ex, sum],
                        |be, v| {
                            let (out_sign, sum) = (v[0].clone(), v[2].clone());
                            let mag = lsr(be, sum, 3)?;
                            bor(be, out_sign, mag)
                        },
                        |be, v| {
                            let (out_sign, eff_ex, sum) =
                                (v[0].clone(), v[1].clone(), v[2].clone());
                            let bit27 = band_k(be, sum.clone(), 1u64 << 27)?;
                            let carry = ne_k(be, bit27, 0)?;
                            let sum_s1 = lsr(be, sum.clone(), 1)?;
                            let sum_b0 = band_k(be, sum.clone(), 1)?;
                            let shifted = bor(be, sum_s1, sum_b0)?;
                            let sig27 = select(be, carry.clone(), shifted, sum)?;
                            let eff_off = add_k(be, eff_ex, 256)?;
                            let e_off = add(be, eff_off, carry)?;
                            pack_f32(be, out_sign, e_off, sig27)
                        },
                    )
                },
                |be, v| {
                    let (out_sign, eff_ex, ax, ay_al) =
                        (v[0].clone(), v[2].clone(), v[3].clone(), v[4].clone());
                    let diff = sub(be, ax, ay_al)?;
                    let is_zero = eq_k(be, diff.clone(), 0)?;
                    ite1(
                        be,
                        is_zero,
                        vec![out_sign, eff_ex, diff],
                        |be, _| k(be, 0),
                        |be, v| {
                            let (out_sign, eff_ex, diff) =
                                (v[0].clone(), v[1].clone(), v[2].clone());
                            let (lz, _) = clz32(be, diff.clone())?;
                            let need = sub_k(be, lz, 5)?;
                            let max_shift = sub_k(be, eff_ex.clone(), 1)?;
                            let can_norm = le(be, need.clone(), max_shift.clone())?;
                            ite1(
                                be,
                                can_norm,
                                vec![out_sign, eff_ex, diff, need, max_shift],
                                |be, v| {
                                    let (out_sign, eff_ex, diff, need) = (
                                        v[0].clone(),
                                        v[1].clone(),
                                        v[2].clone(),
                                        v[3].clone(),
                                    );
                                    let sig27 = shl_var_5(be, diff, need.clone())?;
                                    let eff_off = add_k(be, eff_ex, 256)?;
                                    let e_off = sub(be, eff_off, need)?;
                                    pack_f32(be, out_sign, e_off, sig27)
                                },
                                |be, v| {
                                    let (out_sign, diff, max_shift) =
                                        (v[0].clone(), v[2].clone(), v[4].clone());
                                    let sub27 = shl_var_5(be, diff, max_shift)?;
                                    let rem3 = band_k(be, sub27.clone(), 7)?;
                                    let sig24 = lsr(be, sub27, 3)?;
                                    let gt4 = gt_k(be, rem3.clone(), 4)?;
                                    let eq4 = eq_k(be, rem3, 4)?;
                                    let odd = band_k(be, sig24.clone(), 1)?;
                                    let tie = band(be, eq4, odd)?;
                                    let round_up = bor(be, gt4, tie)?;
                                    let mag = add(be, sig24, round_up)?;
                                    bor(be, out_sign, mag)
                                },
                            )
                        },
                    )
                },
            )
        },
    )
}

/// Exact IEEE-754 `f32` subtraction: `a + (-b)`.
pub(crate) fn f32_sub<B: Backend>(be: &mut B, a: B::V, b: B::V) -> Result<B::V, CatenaError> {
    let neg_b = f32_neg(be, b)?;
    f32_add(be, a, neg_b)
}

/// Exact `bf16` binary arithmetic via `f32` (zero double-rounding since `24 >= 2*8 + 2`).
pub(crate) fn bf16_bin<B: Backend>(
    be: &mut B,
    op: Prim,
    a: B::V,
    b: B::V,
) -> Result<B::V, CatenaError> {
    let fa = bf16_to_f32(be, a)?;
    let fb = bf16_to_f32(be, b)?;
    let res = match op {
        Prim::Bf16Add => f32_add(be, fa, fb)?,
        Prim::Bf16Sub => f32_sub(be, fa, fb)?,
        Prim::Bf16Mul => f32_mul(be, fa, fb)?,
        Prim::Bf16Div => f32_div(be, fa, fb)?,
        _ => unreachable!("non-arithmetic bf16 op"),
    };
    f32_to_bf16(be, res)
}

/// Exact `bf16` comparison (`Less`, `LessEqual`, `Greater`, `GreaterEqual`, `Equal`, `NotEqual`,
/// `Min`, `Max`).
pub(crate) fn bf16_cmp<B: Backend>(
    be: &mut B,
    op: Prim,
    a: B::V,
    b: B::V,
) -> Result<B::V, CatenaError> {
    let fa = bf16_to_f32(be, a.clone())?;
    let fb = bf16_to_f32(be, b.clone())?;
    match op {
        Prim::Bf16Min => {
            let pred = f32_cmp(be, Prim::F32Less, fa, fb)?;
            select(be, pred, a, b)
        }
        Prim::Bf16Max => {
            let pred = f32_cmp(be, Prim::F32Greater, fa, fb)?;
            select(be, pred, a, b)
        }
        Prim::Bf16Less => f32_cmp(be, Prim::F32Less, fa, fb),
        Prim::Bf16LessEqual => f32_cmp(be, Prim::F32LessEqual, fa, fb),
        Prim::Bf16Greater => f32_cmp(be, Prim::F32Greater, fa, fb),
        Prim::Bf16GreaterEqual => f32_cmp(be, Prim::F32GreaterEqual, fa, fb),
        Prim::Bf16Equal => f32_cmp(be, Prim::F32Equal, fa, fb),
        Prim::Bf16NotEqual => f32_cmp(be, Prim::F32NotEqual, fa, fb),
        _ => unreachable!("non-comparison bf16 op"),
    }
}
