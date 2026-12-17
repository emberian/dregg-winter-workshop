//! The packed rows of the skip zerocheck's word passes, read through their bit weights: position
//! `p` is rows `p 2^L .. (p + 1) 2^L` (`slots = 2^(L + 1)` words), and its value is `sum_s sum_j
//! w_s[j] bit j of word s`, `w_s = eq[s / 2] L_(64 (s % 2) + j)(lambda)`.
//!
//! On `x86_64` with AVX-512 (F, BW, VBMI) and GFNI, 64 positions at a time, byte-sliced (as
//! Flock's `zerocheck/fold/gfni.rs`): each slot's 64 words are transposed into eight byte planes
//! (plane `p`, byte `k`: byte `p` of position `k`'s word), every output byte of a limb takes one
//! `vgf2p8affineqb` per plane and slot with the 8x8 bit matrix of that input and output byte, and
//! the eight output planes of a limb are transposed back to one `u64` per position. `C = A & B`
//! is formed on the planes. Otherwise, and for a short block, a byte table per word
//! ([`ByteLut`]).

use dsig_binfield::BinExt;

use super::{BITS, WORDS};
use crate::bit_stream::ByteLut;

/// Positions of a full block.
pub(super) const BLOCK: usize = 64;

/// The weights of a position's words, prepared for folding.
pub(super) struct WordFold {
    luts: Vec<ByteLut>,
    #[cfg(target_arch = "x86_64")]
    sliced: Option<x86::Sliced>,
}

impl WordFold {
    /// Positions of `eq.len()` rows: slot `s` weighed by `eq[s / WORDS]` times the bit weights of
    /// word `s % WORDS` of a row.
    pub(super) fn new(bitw: &[BinExt; BITS], eq: &[BinExt]) -> Self {
        let weights: Vec<[BinExt; 64]> = eq
            .iter()
            .flat_map(|&e| (0..WORDS).map(move |h| (e, h)))
            .map(|(e, h)| core::array::from_fn(|j| e * bitw[64 * h + j]))
            .collect();
        Self {
            luts: weights.iter().map(ByteLut::new).collect(),
            #[cfg(target_arch = "x86_64")]
            sliced: x86::available().then(|| x86::Sliced::new(&weights)),
        }
    }

    /// `A`, `B` and `C = A & B` of positions `pos0 .. pos0 + n` (`n <= BLOCK`) into
    /// `out[side][..n]`.
    pub(super) fn fold(
        &self,
        a: &[u64],
        b: &[u64],
        pos0: usize,
        n: usize,
        out: &mut [[BinExt; BLOCK]; 3],
    ) {
        debug_assert!(n <= BLOCK);
        #[cfg(target_arch = "x86_64")]
        if let Some(sliced) = &self.sliced
            && n == BLOCK
        {
            let slots = self.luts.len();
            let r = pos0 * slots..(pos0 + BLOCK) * slots;
            // SAFETY: the features `x86::Sliced` runs on were detected when it was made.
            unsafe { sliced.fold(&a[r.clone()], &b[r], out) };
            return;
        }
        self.fold_tables(a, b, pos0, n, out);
    }

    /// [`WordFold::fold`] through the byte tables.
    fn fold_tables(
        &self,
        a: &[u64],
        b: &[u64],
        pos0: usize,
        n: usize,
        out: &mut [[BinExt; BLOCK]; 3],
    ) {
        let slots = self.luts.len();
        for (side, vals) in out.iter_mut().enumerate() {
            let word = |i: usize| match side {
                0 => a[i],
                1 => b[i],
                _ => a[i] & b[i],
            };
            let vals = &mut vals[..n];
            vals.fill(BinExt::ZERO);
            let mut p = 0;
            while p + 8 <= n {
                for (s, lut) in self.luts.iter().enumerate() {
                    let w8: [u64; 8] = core::array::from_fn(|k| word((pos0 + p + k) * slots + s));
                    if w8.iter().any(|&w| w != 0) {
                        for (o, v) in vals[p..p + 8].iter_mut().zip(lut.eval8(&w8)) {
                            *o ^= v;
                        }
                    }
                }
                p += 8;
            }
            for (k, o) in vals.iter_mut().enumerate().skip(p) {
                for (s, lut) in self.luts.iter().enumerate() {
                    let w = word((pos0 + k) * slots + s);
                    if w != 0 {
                        *o ^= lut.eval(w);
                    }
                }
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    use dsig_binfield::poly::pack_gfni_8x8;
    use dsig_binfield::{BinExt, GF2_64};

    use super::BLOCK;

    /// Output bytes of a value: five limbs of eight.
    const OUT: usize = 40;
    /// Most slots of a position.
    const MAX_SLOTS: usize = 8;

    pub(super) fn available() -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| {
            std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512bw")
                && std::arch::is_x86_feature_detected!("avx512vbmi")
                && std::arch::is_x86_feature_detected!("gfni")
        })
    }

    /// `[8 c + r] = 8 r + c`: `vpermb` by it puts byte `c` of qword `r` at byte `r` of qword `c`.
    #[repr(align(64))]
    struct Index([u8; 64]);
    const BYTES_8X8: Index = {
        let mut a = [0u8; 64];
        let mut r = 0;
        while r < 8 {
            let mut c = 0;
            while c < 8 {
                a[8 * c + r] = (8 * r + c) as u8;
                c += 1;
            }
            r += 1;
        }
        Index(a)
    };

    /// The bit matrices: `mats[(s * 8 + p) * OUT + q]` maps input byte `p` of slot `s` to output
    /// byte `q` (byte `q % 8` of limb `q / 8`).
    pub(super) struct Sliced {
        slots: usize,
        mats: Vec<u64>,
    }

    impl Sliced {
        pub(super) fn new(weights: &[[BinExt; 64]]) -> Self {
            assert!(weights.len() <= MAX_SLOTS && weights.len().is_power_of_two());
            let mut mats = vec![0u64; weights.len() * 8 * OUT];
            for (s, w) in weights.iter().enumerate() {
                for p in 0..8 {
                    for q in 0..OUT {
                        let cols: [u8; 8] = core::array::from_fn(|bit| {
                            (w[8 * p + bit].0[q / 8].0 >> (8 * (q % 8))) as u8
                        });
                        mats[(s * 8 + p) * OUT + q] = pack_gfni_8x8(cols);
                    }
                }
            }
            Self {
                slots: weights.len(),
                mats,
            }
        }

        /// [`super::WordFold::fold`] of a full block: `a`, `b` are its `BLOCK * slots` words.
        ///
        /// # Safety
        /// AVX-512 F, BW, VBMI and GFNI are available.
        #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
        pub(super) unsafe fn fold(&self, a: &[u64], b: &[u64], out: &mut [[BinExt; BLOCK]; 3]) {
            let slots = self.slots;
            assert!(a.len() == BLOCK * slots && b.len() == a.len());
            // SAFETY: every load and store below is of a whole local array or inside `a`, `b`
            // (gathers of indices `t slots + s < 8 slots` from `8 r slots`, `r < 8`).
            unsafe {
                let tidx = _mm512_load_si512(BYTES_8X8.0.as_ptr().cast());
                let mut planes = [[[_mm512_setzero_si512(); 8]; MAX_SLOTS]; 3];
                // Bit `p` of `live[side][s]`: plane `p` of slot `s` has a set bit (padding and sparse
                // words leave many planes zero; a zero plane adds nothing).
                let mut live = [[0u8; MAX_SLOTS]; 3];
                for s in 0..slots {
                    let vindex = _mm512_setr_epi64(
                        s as i64,
                        (slots + s) as i64,
                        (2 * slots + s) as i64,
                        (3 * slots + s) as i64,
                        (4 * slots + s) as i64,
                        (5 * slots + s) as i64,
                        (6 * slots + s) as i64,
                        (7 * slots + s) as i64,
                    );
                    for (side, src) in [a, b].into_iter().enumerate() {
                        let mut w: [__m512i; 8] = core::array::from_fn(|r| {
                            let at = src.as_ptr().add(8 * r * slots).cast::<i64>();
                            _mm512_permutexvar_epi8(tidx, _mm512_i64gather_epi64::<8>(vindex, at))
                        });
                        transpose_qwords(&mut w);
                        planes[side][s] = w;
                    }
                    for p in 0..8 {
                        planes[2][s][p] = _mm512_and_si512(planes[0][s][p], planes[1][s][p]);
                        for side in 0..3 {
                            live[side][s] |=
                                ((_mm512_test_epi64_mask(planes[side][s][p], planes[side][s][p])
                                    != 0) as u8)
                                    << p;
                        }
                    }
                }
                let mut limbs = [[0u64; BLOCK]; 5];
                for (side, vals) in out.iter_mut().enumerate() {
                    if live[side][..slots].iter().all(|&l| l == 0) {
                        vals.fill(BinExt::ZERO);
                        continue;
                    }
                    for (limb, dst) in limbs.iter_mut().enumerate() {
                        let mut acc = [_mm512_setzero_si512(); 8];
                        for s in 0..slots {
                            for p in 0..8 {
                                if live[side][s] >> p & 1 == 0 {
                                    continue;
                                }
                                let x = planes[side][s][p];
                                let m = &self.mats[(s * 8 + p) * OUT + 8 * limb..];
                                for (o, acc) in acc.iter_mut().enumerate() {
                                    let y = _mm512_gf2p8affine_epi64_epi8::<0>(
                                        x,
                                        _mm512_set1_epi64(m[o] as i64),
                                    );
                                    *acc = _mm512_xor_si512(*acc, y);
                                }
                            }
                        }
                        transpose_qwords(&mut acc);
                        for (r, z) in acc.iter().enumerate() {
                            _mm512_storeu_si512(
                                dst.as_mut_ptr().add(8 * r).cast(),
                                _mm512_permutexvar_epi8(tidx, *z),
                            );
                        }
                    }
                    for (k, v) in vals.iter_mut().enumerate() {
                        *v = BinExt(core::array::from_fn(|l| GF2_64(limbs[l][k])));
                    }
                }
            }
        }
    }

    /// `x[c]`, qword `r` becomes `x[r]`, qword `c`: three butterfly stages of two-source permutes.
    ///
    /// # Safety
    /// AVX-512 F is available (the callers are compiled for it; this inlines into them).
    #[inline(always)]
    unsafe fn transpose_qwords(x: &mut [__m512i; 8]) {
        // SAFETY: the caller's guarantee.
        unsafe {
            for m in [1usize, 2, 4] {
                let lo = _mm512_setr_epi64(
                    idx(0, m, false),
                    idx(1, m, false),
                    idx(2, m, false),
                    idx(3, m, false),
                    idx(4, m, false),
                    idx(5, m, false),
                    idx(6, m, false),
                    idx(7, m, false),
                );
                let hi = _mm512_setr_epi64(
                    idx(0, m, true),
                    idx(1, m, true),
                    idx(2, m, true),
                    idx(3, m, true),
                    idx(4, m, true),
                    idx(5, m, true),
                    idx(6, m, true),
                    idx(7, m, true),
                );
                for i in 0..8 {
                    if i & m == 0 {
                        let (u, v) = (x[i], x[i + m]);
                        x[i] = _mm512_permutex2var_epi64(u, lo, v);
                        x[i + m] = _mm512_permutex2var_epi64(u, hi, v);
                    }
                }
            }
        }
    }

    /// Index `q` of the butterfly at distance `m`: the low register takes `u[q]` where bit `m` of
    /// `q` is clear and `v[q - m]` where it is set; the high one `u[q + m]` and `v[q]`.
    const fn idx(q: usize, m: usize, high: bool) -> i64 {
        let set = q & m != 0;
        (match (high, set) {
            (false, false) => q,
            (false, true) => 8 + q - m,
            (true, false) => q + m,
            (true, true) => 8 + q,
        }) as i64
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::GF2_64;
    use dsig_field::rng::SplitMix64;

    fn ext(rng: &mut SplitMix64) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64::new(rng.next_u64())))
    }

    fn words(rng: &mut SplitMix64, n: usize) -> Vec<u64> {
        (0..n)
            .map(|_| match rng.next_u64() % 6 {
                0 => 0,
                1 => u64::MAX,
                2 => 1u64 << (rng.next_u64() % 64),
                _ => rng.next_u64(),
            })
            .collect()
    }

    /// Every block, full or short and at every level the passes use, is the byte tables' fold,
    /// and that fold is the definition.
    #[test]
    fn the_fold_is_the_weighed_sum_of_the_bits() {
        let mut rng = SplitMix64::new(77);
        for level in [0usize, 1, 2] {
            let bitw: [BinExt; BITS] = core::array::from_fn(|_| ext(&mut rng));
            let eq: Vec<BinExt> = (0..1usize << level).map(|_| ext(&mut rng)).collect();
            let fold = WordFold::new(&bitw, &eq);
            let slots = WORDS << level;
            let positions = 3 * BLOCK;
            let (a, b) = (
                words(&mut rng, positions * slots),
                words(&mut rng, positions * slots),
            );
            for (pos0, n) in [
                (0, BLOCK),
                (BLOCK, BLOCK),
                (2 * BLOCK, 5),
                (2 * BLOCK + 8, 9),
            ] {
                let (mut x, mut y) = ([[BinExt::ZERO; BLOCK]; 3], [[BinExt::ZERO; BLOCK]; 3]);
                fold.fold(&a, &b, pos0, n, &mut x);
                fold.fold_tables(&a, &b, pos0, n, &mut y);
                assert_eq!(x, y, "level {level} block {pos0}+{n}");
                for k in 0..n {
                    let def = |side: usize| {
                        let mut acc = BinExt::ZERO;
                        for s in 0..slots {
                            let i = (pos0 + k) * slots + s;
                            let w = match side {
                                0 => a[i],
                                1 => b[i],
                                _ => a[i] & b[i],
                            };
                            for j in 0..64 {
                                if w >> j & 1 == 1 {
                                    acc ^= eq[s / WORDS] * bitw[64 * (s % WORDS) + j];
                                }
                            }
                        }
                        acc
                    };
                    for side in 0..3 {
                        assert_eq!(
                            x[side][k],
                            def(side),
                            "level {level} position {} side {side}",
                            pos0 + k
                        );
                    }
                }
            }
        }
    }
}
