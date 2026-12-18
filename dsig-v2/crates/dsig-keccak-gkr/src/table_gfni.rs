//! The table the remaining pack rounds fold, by GFNI byte maps (x86-64 with AVX-512BW, VBMI and
//! GFNI): row `g`, position `j` is `sum over the group's packs k of eq(rho, k) e(u_k[j])(s)`.
//!
//! A position's value is GF(2)-linear in the group's 256 bits at that position, 32 bytes, so each
//! of its 40 bytes is a sum of one 8x8 bit matrix applied to each input byte. A register holds one
//! byte of 64 consecutive positions: the group's four words at those positions are byte-transposed
//! into 32 registers, each output byte is 32 affine byte maps (GF2P8AFFINEQB), and the 40 output
//! registers are transposed back into the positions' five words.
//!
//! The scheme is leanVM's `table_maps` (github.com/leanEthereum/leanVM, `crates/prover/keccak_gkr`,
//! MIT/Apache-2.0, after hashmancer-keccak), there at 24-byte values in the power basis; here the
//! values are 40-byte elements in the standard basis, written a word plane at a time as the
//! tail's passes read them ([`crate::tail`]).

use core::arch::x86_64::*;

use dsig_binfield::BinExt;
use dsig_field::keccak::bitsliced::Block;

use crate::gf2p8::byte_map;

/// Bytes of a group at one position (sixteen packs of sixteen bits) and of a value.
const IN_BYTES: usize = 32;
const OUT_BYTES: usize = 40;
const BITS: usize = 1600;
/// Positions a register holds.
const POSITIONS: usize = 64;

/// Whether this process runs the byte-map table.
pub(crate) fn available() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        std::arch::is_x86_feature_detected!("gfni")
            && std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vbmi")
    })
}

/// The byte maps of one layer: `matrices[o][t]` sends input byte `t` (byte `t % 8` of the group's
/// word `t / 8`: bits `8 (t % 2) ..` of pack `t / 2`) to output byte `o` of the value.
pub(crate) struct TableMaps {
    matrices: Vec<[u64; IN_BYTES]>,
}

impl TableMaps {
    /// From the image of each of the group's 256 bits: bit `i` of pack `k` is worth
    /// `eq_k[k] mu[i]`.
    pub(crate) fn new(eq_k: &[BinExt], mu: &[BinExt]) -> Self {
        assert!(eq_k.len() == 16 && mu.len() == 16);
        let byte = |v: BinExt, o: usize| (v.0[o / 8].0 >> (8 * (o % 8))) as u8;
        let mut matrices = vec![[0u64; IN_BYTES]; OUT_BYTES];
        for t in 0..IN_BYTES {
            let (k, h) = (t / 2, t % 2);
            let images: [BinExt; 8] = core::array::from_fn(|i| eq_k[k] * mu[8 * h + i]);
            for (o, m) in matrices.iter_mut().enumerate() {
                m[t] = byte_map(core::array::from_fn(|i| byte(images[i], o)));
            }
        }
        Self { matrices }
    }

    /// The group's row (1600 values, five planes of words: [`crate::tail::ROW`]) from its four
    /// blocks of `u = L(A)`.
    pub(crate) fn row(&self, bs: &[&Block], out: &mut [u64]) {
        assert!(bs.len() == 4 && out.len() == 5 * BITS && available());
        // SAFETY: `available` found the features.
        unsafe { self.row_512::<5>(bs, out) }
    }

    /// Prototype, unproved, for timing only: the row's first three words, the work of 24-byte
    /// (192-bit) values.
    #[cfg(test)]
    pub(crate) fn row_narrow(&self, bs: &[&Block], out: &mut [u64]) {
        assert!(bs.len() == 4 && out.len() == 5 * BITS && available());
        // SAFETY: `available` found the features.
        unsafe { self.row_512::<3>(bs, out) }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    unsafe fn row_512<const LIMBS: usize>(&self, bs: &[&Block], out: &mut [u64]) {
        unsafe {
            let perm = _mm512_loadu_si512(TRANSPOSE_8X8.as_ptr().cast());
            let mut inputs = [_mm512_setzero_si512(); IN_BYTES];
            // Positions 1600 = 25 runs of 64.
            for run in 0..BITS / POSITIONS {
                let j0 = POSITIONS * run;
                // Input register `8 w + c`: byte `c` of word `w` at the 64 positions.
                for w in 0..4 {
                    let mut regs = [_mm512_setzero_si512(); 8];
                    for (r, reg) in regs.iter_mut().enumerate() {
                        *reg = _mm512_loadu_si512(bs[w][j0 + 8 * r..].as_ptr().cast());
                    }
                    let t = to_planes(&regs, perm);
                    for c in 0..8 {
                        inputs[8 * w + c] = t[c];
                    }
                }
                // Output bytes eight at a time, then back to a word of each position.
                for limb in 0..LIMBS {
                    let mut planes = [_mm512_setzero_si512(); 8];
                    for c in 0..8 {
                        let m = &self.matrices[8 * limb + c];
                        let mut acc = _mm512_setzero_si512();
                        for t in 0..IN_BYTES {
                            acc = _mm512_xor_si512(acc, _mm512_gf2p8affine_epi64_epi8::<0>(inputs[t], _mm512_set1_epi64(m[t] as i64)));
                        }
                        planes[c] = acc;
                    }
                    let words = from_planes(&planes, perm);
                    for (r, v) in words.iter().enumerate() {
                        _mm512_storeu_si512(out[limb * BITS + j0 + 8 * r..].as_mut_ptr().cast(), *v);
                    }
                }
            }
        }
    }
}

/// VPERMB indices of an 8x8 byte transpose within each 64-byte register: byte `8 c + z` of the
/// result is byte `8 z + c`.
const TRANSPOSE_8X8: [u8; 64] = {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = ((i % 8) * 8 + i / 8) as u8;
        i += 1;
    }
    t
};

/// The 8x8 transpose of eight registers of eight quadwords: quadword `i` of result `a` is quadword
/// `a` of register `i`, by three butterfly stages of two-source permutes.
#[inline(always)]
unsafe fn transpose_quadwords(r: &[__m512i; 8]) -> [__m512i; 8] {
    unsafe {
        let mut x = *r;
        for d in [1usize, 2, 4] {
            let lo = _mm512_loadu_si512(BUTTERFLY[d.trailing_zeros() as usize][0].as_ptr().cast());
            let hi = _mm512_loadu_si512(BUTTERFLY[d.trailing_zeros() as usize][1].as_ptr().cast());
            let mut y = x;
            for a in 0..8 {
                if a & d == 0 {
                    y[a] = _mm512_permutex2var_epi64(x[a], lo, x[a + d]);
                    y[a + d] = _mm512_permutex2var_epi64(x[a], hi, x[a + d]);
                }
            }
            x = y;
        }
        x
    }
}

/// Per stage `d = 1, 2, 4` the permute indices of the pair `(a, a + d)`: the low result takes
/// lane `i` of `a` where bit `d` of `i` is clear, else lane `i - d` of `a + d`; the high result
/// lane `i + d` of `a`, else lane `i` of `a + d`.
const BUTTERFLY: [[[u64; 8]; 2]; 3] = {
    let mut t = [[[0u64; 8]; 2]; 3];
    let mut s = 0;
    while s < 3 {
        let d = 1 << s;
        let mut i = 0;
        while i < 8 {
            if i & d == 0 {
                t[s][0][i] = i as u64;
                t[s][1][i] = (i + d) as u64;
            } else {
                t[s][0][i] = (8 + i - d) as u64;
                t[s][1][i] = (8 + i) as u64;
            }
            i += 1;
        }
        s += 1;
    }
    t
};

/// Eight registers of 64 words (register `r` quadword `i` = word at position `8 r + i`) to eight
/// planes (plane `c` byte `p` = byte `c` of the word at position `p`).
#[inline(always)]
unsafe fn to_planes(regs: &[__m512i; 8], perm: __m512i) -> [__m512i; 8] {
    unsafe {
        // Within each register: quadword `c` holds byte `c` of its eight words.
        let mut b = [_mm512_setzero_si512(); 8];
        for r in 0..8 {
            b[r] = _mm512_permutexvar_epi8(perm, regs[r]);
        }
        transpose_quadwords(&b)
    }
}

/// [`to_planes`] inverted.
#[inline(always)]
unsafe fn from_planes(planes: &[__m512i; 8], perm: __m512i) -> [__m512i; 8] {
    unsafe {
        let b = transpose_quadwords(planes);
        let mut out = [_mm512_setzero_si512(); 8];
        for r in 0..8 {
            out[r] = _mm512_permutexvar_epi8(perm, b[r]);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn planes_round_trip_and_hold_the_bytes() {
        if !available() {
            return;
        }
        let mut rng = SplitMix64::new(4);
        let words: Vec<u64> = (0..64).map(|_| rng.next_u64()).collect();
        // SAFETY: `available` found the features.
        unsafe {
            #[target_feature(enable = "avx512f,avx512bw,avx512vbmi")]
            unsafe fn run(words: &[u64]) -> ([u8; 512], Vec<u64>) {
                unsafe {
                    let perm = _mm512_loadu_si512(TRANSPOSE_8X8.as_ptr().cast());
                    let regs: [__m512i; 8] = core::array::from_fn(|r| _mm512_loadu_si512(words[8 * r..].as_ptr().cast()));
                    let planes = to_planes(&regs, perm);
                    let mut bytes = [0u8; 512];
                    for (c, p) in planes.iter().enumerate() {
                        _mm512_storeu_si512(bytes[64 * c..].as_mut_ptr().cast(), *p);
                    }
                    let back = from_planes(&planes, perm);
                    let mut out = vec![0u64; 64];
                    for (r, v) in back.iter().enumerate() {
                        _mm512_storeu_si512(out[8 * r..].as_mut_ptr().cast(), *v);
                    }
                    (bytes, out)
                }
            }
            let (bytes, back) = run(&words);
            for c in 0..8 {
                for p in 0..64 {
                    assert_eq!(bytes[64 * c + p], (words[p] >> (8 * c)) as u8, "plane {c} position {p}");
                }
            }
            assert_eq!(back, words);
        }
    }
}
