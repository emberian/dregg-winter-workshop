//! Generalized Walsh-Hadamard transforms (`H_512`, `H_1024`, or any power-of-2 block) and ternary weight helpers.
//!
//! Standalone within `bonsai-model` (zero dependency on `dark-pouw`) so `dark-pouw`, `dreggference`, and
//! `dragons-breath` share one canonical implementation.

use core::ops::{Add, Mul, Neg, Sub};

use dark_3pc_core::mpc::ring::{linear, AuthRing, Aw, Fm61, Fp61};
use dark_nonlin::field61::{fp61_add, fp61_sub};

/// Ternary quantization scale group size (weights sharing one `f16` scale).
pub const GROUP: usize = 128;
/// Default Hadamard block size for Ternary-Bonsai-2.5-2B.
pub const HADAMARD_BLOCK_2B: usize = 512;
/// Default Hadamard block size for Ternary-Bonsai-2.5-27B.
pub const HADAMARD_BLOCK_27B: usize = 1024;
/// Default Hadamard block alias for 27B compatibility.
pub const HADAMARD_BLOCK: usize = HADAMARD_BLOCK_27B;

/// IEEE 754 binary16 -> binary32.
#[inline]
pub fn f16_to_f32(bits: u16) -> f32 {
    let sign = ((bits >> 15) as u32) << 31;
    let exp = ((bits >> 10) & 0x1f) as u32;
    let frac = (bits & 0x3ff) as u32;
    if exp == 0 {
        if frac == 0 {
            return f32::from_bits(sign);
        }
        let mut f = frac;
        let mut e = 127 - 14;
        while (f & 0x400) == 0 {
            f <<= 1;
            e -= 1;
        }
        f &= 0x3ff;
        f32::from_bits(sign | (e << 23) | (f << 13))
    } else if exp == 31 {
        f32::from_bits(sign | (0xff << 23) | (frac << 13))
    } else {
        f32::from_bits(sign | ((exp + 127 - 15) << 23) | (frac << 13))
    }
}

/// Two fused radix-2 stages (`h` and `2h`) over every `4h`-element group: each element sees exactly the
/// additions of the two separate stages in the same order, so the result is bit-identical to running them
/// one after the other, with half the passes over the block.
#[inline]
fn fwht_radix4_stage<T: Copy + Add<Output = T> + Sub<Output = T>>(chunk: &mut [T], h: usize) {
    for quad in chunk.chunks_exact_mut(4 * h) {
        let (q01, q23) = quad.split_at_mut(2 * h);
        let (q0, q1) = q01.split_at_mut(h);
        let (q2, q3) = q23.split_at_mut(h);
        for (((a, b), c), d) in q0.iter_mut().zip(q1.iter_mut()).zip(q2.iter_mut()).zip(q3.iter_mut()) {
            let (s0, d0) = (*a + *b, *a - *b);
            let (s1, d1) = (*c + *d, *c - *d);
            *a = s0 + s1;
            *b = d0 + d1;
            *c = s0 - s1;
            *d = d0 - d1;
        }
    }
}

#[inline]
fn fwht_radix2_stage<T: Copy + Add<Output = T> + Sub<Output = T>>(chunk: &mut [T], h: usize) {
    for pair in chunk.chunks_exact_mut(2 * h) {
        let (lo, hi) = pair.split_at_mut(h);
        for (a, b) in lo.iter_mut().zip(hi.iter_mut()) {
            let (x, y) = (*a, *b);
            *a = x + y;
            *b = x - y;
        }
    }
}

/// Signed, scaled block FWHT shared by the `f32` and `f64` entry points: sign flip, radix-4 stage pairs
/// (plus one radix-2 stage when `log2(block)` is odd), then the `1 / sqrt(block)` scale.
fn signed_fwht_float<T>(v: &mut [T], signs: &[i8], block: usize, scale: T)
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Neg<Output = T>,
{
    assert!(block.is_power_of_two() && block >= 2, "FWHT block {block} must be a power of 2 >= 2");
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0, "length {} not a multiple of block {block}", v.len());
    for (x, &s) in v.iter_mut().zip(signs) {
        *x = if s < 0 { -*x } else { *x };
    }
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1;
        while 4 * h <= block {
            fwht_radix4_stage(chunk, h);
            h <<= 2;
        }
        if h < block {
            fwht_radix2_stage(chunk, h);
        }
        for x in chunk.iter_mut() {
            *x = *x * scale;
        }
    }
}

/// In-place orthonormal signed block Walsh-Hadamard transform in `f32`:
/// multiplies elementwise by `signs` (`+1/-1`), applies `H_block / sqrt(block)` on each `block`-sized chunk.
pub fn signed_fwht_f32(v: &mut [f32], signs: &[i8], block: usize) {
    signed_fwht_float(v, signs, block, 1.0f32 / (block as f32).sqrt());
}

/// In-place orthonormal signed block Walsh-Hadamard transform in `f64`.
pub fn signed_fwht_f64(v: &mut [f64], signs: &[i8], block: usize) {
    signed_fwht_float(v, signs, block, 1.0f64 / (block as f64).sqrt());
}

/// Unnormalized integer/field signed block Walsh-Hadamard transform in `Fp61` (scales amplitudes by `sqrt(block)`).
/// Uses fused radix-4 butterflies to halve cache traffic (bit-identical to stagewise radix-2).
pub fn signed_fwht_fp61(v: &mut [u64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && block >= 2);
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0);
    for (x, &s) in v.iter_mut().zip(signs) {
        if s < 0 {
            *x = fp61_sub(0, *x);
        }
    }
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1usize;
        while h * 4 <= block {
            let h2 = 2 * h;
            let h3 = 3 * h;
            let step = 4 * h;
            let mut base = 0;
            while base < block {
                for i in 0..h {
                    let x0 = chunk[base + i];
                    let x1 = chunk[base + i + h];
                    let x2 = chunk[base + i + h2];
                    let x3 = chunk[base + i + h3];
                    let a0 = fp61_add(x0, x1);
                    let a1 = fp61_sub(x0, x1);
                    let a2 = fp61_add(x2, x3);
                    let a3 = fp61_sub(x2, x3);
                    chunk[base + i] = fp61_add(a0, a2);
                    chunk[base + i + h] = fp61_add(a1, a3);
                    chunk[base + i + h2] = fp61_sub(a0, a2);
                    chunk[base + i + h3] = fp61_sub(a1, a3);
                }
                base += step;
            }
            h = step;
        }
        if h < block {
            let mut base = 0;
            while base < block {
                for i in 0..h {
                    let a = chunk[base + i];
                    let b = chunk[base + i + h];
                    chunk[base + i] = fp61_add(a, b);
                    chunk[base + i + h] = fp61_sub(a, b);
                }
                base += 2 * h;
            }
        }
    }
}

/// Authenticated ring-generic unnormalized signed block Walsh-Hadamard transform over `t` rows (`t x K`).
pub fn signed_fwht_ring<R: AuthRing>(x: &Aw<R>, t: usize, signs: &[i8], block: usize) -> Aw<R> {
    x.lin(|v| linear::rotate::<Fp61>(v, t, signs, block), |v| linear::rotate::<Fm61>(v, t, signs, block))
}

/// Borrowed view of a 2-bit packed MLX/safetensors ternary weight tensor (`0 -> -1`, `1 -> 0`, `2 -> +1`,
/// affine `bias == -scale` per [`GROUP`]-element group).
pub struct BonsaiPacked<'a> {
    pub rows: usize,
    pub cols: usize,
    pub words: &'a [u32],
    pub scales: &'a [u16],
    pub biases: &'a [u16],
}

impl<'a> BonsaiPacked<'a> {
    /// Validate and unpack ternary codes `{-1, 0, +1}` and `f32` group scales.
    pub fn ternary(&self) -> Result<(Vec<i8>, Vec<f32>), String> {
        if self.cols % GROUP != 0 {
            return Err(format!("cols {} not a multiple of GROUP={GROUP}", self.cols));
        }
        if self.words.len() != self.rows * self.cols / 16
            || self.scales.len() != self.rows * self.cols / GROUP
            || self.biases.len() != self.scales.len()
        {
            return Err(format!("packed tensor shapes do not match {} x {}", self.rows, self.cols));
        }
        for (&s, &b) in self.scales.iter().zip(self.biases) {
            if s ^ 0x8000 != b && !(s & 0x7fff == 0 && b & 0x7fff == 0) {
                return Err("bias != -scale: not a ternary affine block".into());
            }
        }
        if self.words.iter().any(|&w| w & (w >> 1) & 0x5555_5555 != 0) {
            return Err("code 3 present: not ternary".into());
        }
        let mut codes = Vec::with_capacity(self.rows * self.cols);
        for &w in self.words {
            for lane in 0..16 {
                codes.push(((w >> (2 * lane)) & 3) as i8 - 1);
            }
        }
        let scales = self.scales.iter().map(|&h| f16_to_f32(h)).collect();
        Ok((codes, scales))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The stage-at-a-time butterfly the radix-4 transform must reproduce bit for bit.
    fn reference_signed_fwht_f32(v: &mut [f32], signs: &[i8], block: usize) {
        for (x, &s) in v.iter_mut().zip(signs) {
            if s < 0 {
                *x = -*x;
            }
        }
        let scale = 1.0f32 / (block as f32).sqrt();
        for chunk in v.chunks_exact_mut(block) {
            let mut h = 1;
            while h < block {
                for base in (0..block).step_by(2 * h) {
                    for i in 0..h {
                        let a = chunk[base + i];
                        let b = chunk[base + i + h];
                        chunk[base + i] = a + b;
                        chunk[base + i + h] = a - b;
                    }
                }
                h <<= 1;
            }
            for x in chunk.iter_mut() {
                *x *= scale;
            }
        }
    }

    #[test]
    fn radix4_fwht_is_bit_identical_to_stagewise_reference() {
        let mut seed = 0x0F17_5EEDu64;
        let mut next = move || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed >> 33
        };
        for block in [2usize, 4, 8, 16, 128, 512, 1024] {
            let len = 3 * block.max(1024);
            let x: Vec<f32> = (0..len).map(|_| (next() % 2_000_001) as f32 * 1e-3 - 1000.0).collect();
            let signs: Vec<i8> = (0..len).map(|_| if next() % 2 == 0 { 1 } else { -1 }).collect();
            let mut fast = x.clone();
            let mut slow = x.clone();
            signed_fwht_f32(&mut fast, &signs, block);
            reference_signed_fwht_f32(&mut slow, &signs, block);
            let fast_bits: Vec<u32> = fast.iter().map(|v| v.to_bits()).collect();
            let slow_bits: Vec<u32> = slow.iter().map(|v| v.to_bits()).collect();
            assert_eq!(fast_bits, slow_bits, "block {block}");

            let x64: Vec<f64> = x.iter().map(|&v| f64::from(v)).collect();
            let mut f64_fast = x64.clone();
            signed_fwht_f64(&mut f64_fast, &signs, block);
            let mut f64_slow = x64;
            for (v, &s) in f64_slow.iter_mut().zip(&signs) {
                if s < 0 {
                    *v = -*v;
                }
            }
            for chunk in f64_slow.chunks_exact_mut(block) {
                let mut h = 1;
                while h < block {
                    for base in (0..block).step_by(2 * h) {
                        for i in 0..h {
                            let (a, b) = (chunk[base + i], chunk[base + i + h]);
                            chunk[base + i] = a + b;
                            chunk[base + i + h] = a - b;
                        }
                    }
                    h <<= 1;
                }
                let scale = 1.0f64 / (block as f64).sqrt();
                for v in chunk.iter_mut() {
                    *v *= scale;
                }
            }
            assert!(f64_fast.iter().zip(&f64_slow).all(|(a, b)| a.to_bits() == b.to_bits()), "f64 block {block}");
        }
    }
}
