//! Generalized Walsh-Hadamard transforms (`H_512`, `H_1024`, or any power-of-2 block) and ternary weight helpers.
//!
//! Standalone within `bonsai-model` (zero dependency on `dark-pouw`) so `dark-pouw`, `dreggference`, and
//! `dragons-breath` share one canonical implementation.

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

/// In-place orthonormal signed block Walsh-Hadamard transform in `f32`:
/// multiplies elementwise by `signs` (`+1/-1`), applies `H_block / sqrt(block)` on each `block`-sized chunk.
pub fn signed_fwht_f32(v: &mut [f32], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && block >= 2, "FWHT block {block} must be a power of 2 >= 2");
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0, "length {} not a multiple of block {block}", v.len());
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

/// In-place orthonormal signed block Walsh-Hadamard transform in `f64`.
pub fn signed_fwht_f64(v: &mut [f64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && block >= 2, "FWHT block {block} must be a power of 2 >= 2");
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0, "length {} not a multiple of block {block}", v.len());
    for (x, &s) in v.iter_mut().zip(signs) {
        if s < 0 {
            *x = -*x;
        }
    }
    let scale = 1.0f64 / (block as f64).sqrt();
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

/// Unnormalized integer/field signed block Walsh-Hadamard transform in `Fp61` (scales amplitudes by `sqrt(block)`).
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
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in 0..h {
                    let a = chunk[base + i];
                    let b = chunk[base + i + h];
                    chunk[base + i] = fp61_add(a, b);
                    chunk[base + i + h] = fp61_sub(a, b);
                }
            }
            h <<= 1;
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
