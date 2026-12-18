//! The product polynomial's sums by GFNI outer products (x86-64 with GFNI and AVX2; the outer
//! products on AVX-512 registers where there are): per pack and coefficient of its product,
//! `sum over positions j of weights[j] * coefficient of product(pack, j)`, a block of two groups
//! (512 instances, 32 packs) at a time.
//!
//! A product `e(1) e(a + c) + e(b) e(c)` of embeddings has degree below 48, so it is fixed by its
//! values at [`POINTS`] points of GF(2^8) with distinct minimal polynomials: bytes, which affine byte
//! maps make from the trace's bytes ([`EVAL`]) and byte products multiply. The weighted sums are
//! taken over the values' bits, and turned back into coefficients once a layer ([`CRT`]).
//!
//! Eight consecutive `z` of one lane are a *lane byte*. For a lane byte's positions `j_0 .. j_7`
//! and one byte `b` of their weights, GF2P8AFFINEQB with the matrix `M_b` maps a *column byte*
//! (bit `k` = one bit of a value of `product(q, j_k)`) to byte `b` of the sum of the weights of the
//! positions whose bit is set. Per block: (1) per lane byte with a nonzero weight, the products'
//! values, byte- and bit-transposed into column bytes, staged in a buffer; (2) per staged register,
//! every lane byte's 40 matrices applied into accumulators held in registers.
//!
//! The scheme, its layout tables ([`SLOT`], [`SPLIT`]) and the transposes are leanVM's
//! `products_gfni` (github.com/leanEthereum/leanVM, `crates/prover/keccak_gkr`, MIT/Apache-2.0,
//! after hashmancer-keccak's GFNI kernels), there at 24-byte weights; here a weight is 40 bytes.

use core::arch::x86_64::*;

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::keccak::bitsliced::Block;

use crate::gf2p8::{byte_map, powers, value_at};
use crate::rmfe::{EMBED, PACK, PRODUCT_BITS};

/// Points a product is held at, a byte each.
const POINTS: usize = 6;
/// Packs of a block (two groups of sixteen) and the value bits of their products.
pub(crate) const PACKS: usize = 2 * PACK;
const PAYLOAD_BITS: usize = 8 * POINTS * PACKS;
/// Staged registers per active lane byte: 32 column bytes each.
const STAGED: usize = PAYLOAD_BITS / 32;
/// Bytes of a weight.
const WEIGHT_BYTES: usize = 40;
const BITS: usize = 1600;
const _: () = assert!(PRODUCT_BITS <= 8 * POINTS && STAGED == 8 * POINTS);

type V = __m256i;

/// The GF2P8AFFINEQB source that turns the instruction into an 8x8 bit transpose of its matrix.
const BIT_TRANSPOSE: i64 = 0x8040_2010_0804_0201_u64 as i64;
/// The position that bit `i` of a column byte stands for, after the byte and bit transposes.
const COLUMN_BIT_POSITION: [usize; 8] = [7, 6, 5, 4, 3, 2, 1, 0];

const POWERS: [[u8; 8 * POINTS]; POINTS] = powers::<POINTS, { 8 * POINTS }>();

/// The embedding of a pack of ones.
const ONES_EMBED: u32 = {
    let (mut e, mut i) = (0, 0);
    while i < PACK {
        e ^= EMBED[i];
        i += 1;
    }
    e
};

/// `EVAL[h][i]`: byte `h` of a pack to its share of the value of the pack's embedding at point `i`.
const EVAL: [[u64; POINTS]; 2] = {
    let mut maps = [[0u64; POINTS]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = value_at(EMBED[8 * h + b], &POWERS[i]);
                b += 1;
            }
            maps[h][i] = byte_map(images);
            i += 1;
        }
        h += 1;
    }
    maps
};

/// The value of `e(1)` at each point.
const ONES: [u8; POINTS] = {
    let mut ones = [0u8; POINTS];
    let mut i = 0;
    while i < POINTS {
        ones[i] = value_at(ONES_EMBED, &POWERS[i]);
        i += 1;
    }
    ones
};

/// `CRT[n]`: the mask of the value bits (bit `t` of the value at point `i` at bit `8 i + t`) whose
/// sum is coefficient `n`, row `n` of the inverse of the evaluation map on polynomials of fewer
/// than `8 POINTS` coefficients, by Gauss-Jordan elimination.
const CRT: [u64; 8 * POINTS] = {
    const N: usize = 8 * POINTS;
    let mut rows = [[0u64; 2]; N];
    let mut r = 0;
    while r < N {
        let mut n = 0;
        while n < N {
            rows[r][0] |= ((POWERS[r / 8][n] >> (r % 8) & 1) as u64) << n;
            n += 1;
        }
        rows[r][1] = 1 << r;
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][0] >> c & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows[p] = rows[c];
        rows[c] = pivot;
        let mut r = 0;
        while r < N {
            if r != c && rows[r][0] >> c & 1 == 1 {
                rows[r][0] ^= pivot[0];
                rows[r][1] ^= pivot[1];
            }
            r += 1;
        }
        c += 1;
    }
    let mut crt = [0u64; N];
    let mut n = 0;
    while n < N {
        crt[n] = rows[n][1];
        n += 1;
    }
    crt
};

/// `SLOT[q][8 i + t]`: the payload bit holding bit `t` of pack `q`'s value at point `i`. Value
/// registers ([`evaluate`]) hold pack `16 s + 8 l + u` at byte `16 l + 8 s + u`, and the staging
/// puts byte `16 l + 2 j + d` at qword `2 l + d` of register `8 i + j`, whose byte `n` is payload
/// bit `32 r + n`.
const SLOT: [[u16; 8 * POINTS]; PACKS] = {
    let mut slot = [[0u16; 8 * POINTS]; PACKS];
    let mut i = 0;
    while i < POINTS {
        let mut j = 0;
        while j < 8 {
            let mut l = 0;
            while l < 2 {
                let mut d = 0;
                while d < 2 {
                    let byte = 2 * j + d;
                    let q = 16 * (byte / 8) + 8 * l + byte % 8;
                    let mut t = 0;
                    while t < 8 {
                        slot[q][8 * i + t] = (32 * (8 * i + j) + 8 * (2 * l + d) + t) as u16;
                        t += 1;
                    }
                    d += 1;
                }
                l += 1;
            }
            j += 1;
        }
        i += 1;
    }
    slot
};

/// Per-lane byte shuffle of a pack's two bytes apart: the lane's low bytes, then its high ones.
const SPLIT: [u8; 32] = {
    let mut t = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        let j = i % 16;
        t[i] = if j < 8 { 2 * j as u8 } else { 2 * (j - 8) as u8 + 1 };
        i += 1;
    }
    t
};

/// Which register widths this CPU runs, found once.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    Avx512,
    Avx2,
}

fn tier() -> Option<Tier> {
    static TIER: std::sync::OnceLock<Option<Tier>> = std::sync::OnceLock::new();
    *TIER.get_or_init(|| {
        if !std::arch::is_x86_feature_detected!("gfni") || !std::arch::is_x86_feature_detected!("avx2") {
            None
        } else if std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx512bw") {
            Some(Tier::Avx512)
        } else {
            Some(Tier::Avx2)
        }
    })
}

/// Whether this process runs the outer-product kernel.
pub(crate) fn available() -> bool {
    tier().is_some()
}

/// Where staged register `r` of active lane byte `a` lies (`n_active` active lane bytes): the pairs
/// `2 R`, `2 R + 1` adjacent, lane byte after lane byte, so the AVX-512 phase reads a pair at once.
#[inline(always)]
const fn staged_index(r: usize, a: usize, n_active: usize) -> usize {
    2 * ((r / 2) * n_active + a) + r % 2
}

/// The 40 matrices of a lane byte's weights: `M_b` maps a column byte (bit `i` = position
/// `COLUMN_BIT_POSITION[i]`) to byte `b` of the sum of the weights it selects; output bit `i` is
/// matrix byte `7 - i`, whose bit `k` is bit `8 b + i` of `w[COLUMN_BIT_POSITION[k]]`.
fn lane_byte_matrices(w: &[BinExt]) -> [u64; WEIGHT_BYTES] {
    let bit = |w: BinExt, n: usize| (w.0[n / 64].0 >> (n % 64)) as u8 & 1;
    core::array::from_fn(|b| {
        (0..8).fold(0u64, |m, i| {
            let row = (0..8).fold(0u8, |row, k| row | bit(w[COLUMN_BIT_POSITION[k]], 8 * b + i) << k);
            m | (row as u64) << (8 * (7 - i))
        })
    })
}

/// One layer's product sums by outer products: the weights' matrices, in the order the blocks
/// visit the lane bytes.
pub(crate) struct ProductSums {
    /// Row bytes `(y, z / 8)` with a nonzero weight, and the mask of their active lanes `x`.
    row_bytes: Vec<(u8, u8, u8)>,
    /// The active lane bytes' matrices, in the order the row bytes visit them.
    matrices: Vec<[u64; WEIGHT_BYTES]>,
}

/// A thread's buffers.
pub(crate) struct Scratch {
    staged: Vec<V>,
    acc: Vec<V>,
    /// Per payload bit, the bytes of its weighted sum.
    out: Vec<[u8; WEIGHT_BYTES]>,
}

impl ProductSums {
    pub(crate) fn new(weights: &[BinExt]) -> Self {
        assert!(weights.len() >= BITS);
        let lane_bytes: Vec<Option<[u64; WEIGHT_BYTES]>> = (0..BITS / 8)
            .map(|o| {
                let w = &weights[8 * o..8 * o + 8];
                w.iter().any(|&x| x != BinExt::ZERO).then(|| lane_byte_matrices(w))
            })
            .collect();
        let mut row_bytes = Vec::new();
        let mut matrices = Vec::new();
        for y in 0..5usize {
            for zb in 0..8usize {
                let at = |x: usize| &lane_bytes[8 * (x + 5 * y) + zb];
                let mask = (0..5).fold(0u8, |m, x| m | u8::from(at(x).is_some()) << x);
                if mask != 0 {
                    row_bytes.push((y as u8, zb as u8, mask));
                    matrices.extend((0..5).filter_map(|x| *at(x)));
                }
            }
        }
        Self { row_bytes, matrices }
    }

    pub(crate) fn scratch(&self) -> Scratch {
        // SAFETY: an all-zero `__m256i` is a valid value.
        let zero: V = unsafe { core::mem::zeroed() };
        Scratch {
            staged: vec![zero; STAGED * self.matrices.len().max(1)],
            acc: vec![zero; STAGED * WEIGHT_BYTES],
            out: vec![[0u8; WEIGHT_BYTES]; PAYLOAD_BITS],
        }
    }

    /// The weighted value-bit sums of a block (`bs`: its eight blocks of 64 instances of `u = L(A)`):
    /// `sum over j of weights[j] * bit t of the value of product(q, j) at point i`, for pack `q` of
    /// the block, as `(q, 8 i + t, sum)` in [`Scratch::sum`].
    pub(crate) fn block_sums(&self, s: &mut Scratch, bs: &[&Block]) {
        assert_eq!(bs.len(), PACKS * PACK / 64, "a block is eight words a position");
        // SAFETY: `available` found the tier's features on this CPU.
        unsafe {
            match tier().expect("the outer-product kernel runs on this CPU") {
                Tier::Avx512 => self.block_sums_512(s, bs),
                Tier::Avx2 => self.block_sums_256(s, bs),
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,gfni,avx2")]
    unsafe fn block_sums_512(&self, s: &mut Scratch, bs: &[&Block]) {
        unsafe {
            let n_active = self.matrices.len();
            self.stage_512(bs, &mut s.staged, n_active);
            self.accumulate_512::<5>(&s.staged, n_active, &mut s.acc);
            to_bytes(&s.acc, &mut s.out);
        }
    }

    /// Prototype, unproved, for timing only: [`Self::block_sums`] with three weight chunks of eight
    /// bytes instead of five, the work of 24-byte (192-bit) weights. Its sums are not a layer's.
    #[cfg(test)]
    #[target_feature(enable = "avx512f,avx512bw,gfni,avx2")]
    pub(crate) unsafe fn block_sums_narrow_512(&self, s: &mut Scratch, bs: &[&Block]) {
        unsafe {
            let n_active = self.matrices.len();
            self.stage_512(bs, &mut s.staged, n_active);
            self.accumulate_512::<3>(&s.staged, n_active, &mut s.acc);
            to_bytes(&s.acc, &mut s.out);
        }
    }

    #[target_feature(enable = "avx2,gfni")]
    unsafe fn block_sums_256(&self, s: &mut Scratch, bs: &[&Block]) {
        unsafe {
            let n_active = self.matrices.len();
            self.stage(bs, &mut s.staged, n_active);
            self.accumulate_256(&s.staged, n_active, &mut s.acc);
            to_bytes(&s.acc, &mut s.out);
        }
    }

    /// Phase 1: every active lane byte's column bytes into `staged[staged_index(r, a, n_active)]`.
    #[inline(always)]
    unsafe fn stage(&self, bs: &[&Block], staged: &mut [V], n_active: usize) {
        unsafe {
            assert!(staged.len() >= STAGED * n_active);
            let zero = _mm256_setzero_si256();
            let mut values = [[[zero; POINTS]; 8]; 5];
            let mut a = 0;
            for &(y, zb, mask) in &self.row_bytes {
                let (y, zb) = (y as usize, zb as usize);
                for x in 0..5 {
                    for k in 0..8 {
                        let j = 64 * (x + 5 * y) + 8 * zb + k;
                        let mut words = [0u64; 8];
                        for b in 0..8 {
                            words[b] = bs[b][j];
                        }
                        values[x][k] = evaluate(&words);
                    }
                }
                for x in 0..5 {
                    if mask >> x & 1 == 1 {
                        assert!(a < n_active, "one staged column per active lane byte");
                        stage_lane_byte(&values[x], &values[(x + 1) % 5], &values[(x + 2) % 5], staged.as_mut_ptr(), a, n_active);
                        a += 1;
                    }
                }
            }
            assert_eq!(a, n_active, "every active lane byte staged");
        }
    }

    /// [`Self::stage`] on 512-bit registers: a lane's eight positions of the eight blocks are eight
    /// loads, and an 8x8 transpose of their quadwords in registers gives each position's eight
    /// words, where the 256-bit tier gathers them a word at a time through memory.
    #[inline(always)]
    unsafe fn stage_512(&self, bs: &[&Block], staged: &mut [V], n_active: usize) {
        unsafe {
            assert!(staged.len() >= STAGED * n_active && bs.len() == 8);
            let zero = _mm256_setzero_si256();
            let mut values = [[[zero; POINTS]; 8]; 5];
            let mut a = 0;
            for &(y, zb, mask) in &self.row_bytes {
                let (y, zb) = (y as usize, zb as usize);
                for x in 0..5 {
                    let j0 = 64 * (x + 5 * y) + 8 * zb;
                    let rows = [
                        _mm512_loadu_si512(bs[0].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[1].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[2].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[3].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[4].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[5].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[6].as_ptr().add(j0).cast()),
                        _mm512_loadu_si512(bs[7].as_ptr().add(j0).cast()),
                    ];
                    let t = transpose_8x8_qwords(&rows);
                    for k in 0..8 {
                        values[x][k] = evaluate_halves(_mm512_castsi512_si256(t[k]), _mm512_extracti64x4_epi64::<1>(t[k]));
                    }
                }
                for x in 0..5 {
                    if mask >> x & 1 == 1 {
                        assert!(a < n_active, "one staged column per active lane byte");
                        stage_lane_byte(&values[x], &values[(x + 1) % 5], &values[(x + 2) % 5], staged.as_mut_ptr(), a, n_active);
                        a += 1;
                    }
                }
            }
            assert_eq!(a, n_active, "every active lane byte staged");
        }
    }

    /// Phase 2 on 256-bit registers: per staged register, every active lane byte through its 40
    /// matrices, eight accumulators at a time.
    #[inline(always)]
    unsafe fn accumulate_256(&self, staged: &[V], n_active: usize, acc: &mut [V]) {
        unsafe {
            assert!(staged.len() >= STAGED * n_active && acc.len() >= STAGED * WEIGHT_BYTES);
            for r in 0..STAGED {
                for b0 in (0..WEIGHT_BYTES).step_by(8) {
                    let mut a8 = [_mm256_setzero_si256(); 8];
                    for a in 0..n_active {
                        let column = *staged.get_unchecked(staged_index(r, a, n_active));
                        let m = self.matrices.get_unchecked(a);
                        for o in 0..8 {
                            let g = _mm256_gf2p8affine_epi64_epi8::<0>(column, _mm256_set1_epi64x(m[b0 + o] as i64));
                            a8[o] = _mm256_xor_si256(a8[o], g);
                        }
                    }
                    for o in 0..8 {
                        acc[r * WEIGHT_BYTES + b0 + o] = a8[o];
                    }
                }
            }
        }
    }

    /// Phase 2 on 512-bit registers: per pair of staged registers (one load), every active lane
    /// byte through eight of its matrices at a time ([`accumulate_chunk`]), the accumulators in
    /// registers, two lane bytes per three-way XOR.
    #[inline(always)]
    unsafe fn accumulate_512<const CHUNKS: usize>(&self, staged: &[V], n_active: usize, acc: &mut [V]) {
        unsafe {
            assert!(staged.len() >= STAGED * n_active && acc.len() >= STAGED * WEIGHT_BYTES);
            for pair in 0..STAGED / 2 {
                let columns = staged.as_ptr().add(staged_index(2 * pair, 0, n_active));
                accumulate_chunk::<0>(columns, &self.matrices, pair, acc);
                accumulate_chunk::<8>(columns, &self.matrices, pair, acc);
                accumulate_chunk::<16>(columns, &self.matrices, pair, acc);
                if CHUNKS > 3 {
                    accumulate_chunk::<24>(columns, &self.matrices, pair, acc);
                    accumulate_chunk::<32>(columns, &self.matrices, pair, acc);
                }
            }
        }
    }
}

/// Weight bytes `B0 .. B0 + 8` of [`ProductSums::accumulate_512`]'s pair `pair`: `columns` the pair's
/// registers of lane byte 0 (lane byte `a`'s at `2 a` registers further).
#[inline(always)]
unsafe fn accumulate_chunk<const B0: usize>(columns: *const V, matrices: &[[u64; WEIGHT_BYTES]], pair: usize, acc: &mut [V]) {
    unsafe {
        let n_active = matrices.len();
        let mut sums = [_mm512_setzero_si512(); 8];
        let mut a = 0;
        while a + 1 < n_active {
            let c0 = _mm512_loadu_si512(columns.add(2 * a).cast());
            let c1 = _mm512_loadu_si512(columns.add(2 * a + 2).cast());
            let (m0, m1) = (matrices.get_unchecked(a), matrices.get_unchecked(a + 1));
            for b in 0..8 {
                let g0 = _mm512_gf2p8affine_epi64_epi8::<0>(c0, _mm512_set1_epi64(m0[B0 + b] as i64));
                let g1 = _mm512_gf2p8affine_epi64_epi8::<0>(c1, _mm512_set1_epi64(m1[B0 + b] as i64));
                sums[b] = _mm512_ternarylogic_epi64::<0x96>(sums[b], g0, g1);
            }
            a += 2;
        }
        if a < n_active {
            let c0 = _mm512_loadu_si512(columns.add(2 * a).cast());
            let m0 = matrices.get_unchecked(a);
            for b in 0..8 {
                sums[b] = _mm512_xor_si512(sums[b], _mm512_gf2p8affine_epi64_epi8::<0>(c0, _mm512_set1_epi64(m0[B0 + b] as i64)));
            }
        }
        // The low half is staged register `2 pair`, the high one `2 pair + 1`.
        for b in 0..8 {
            acc[2 * pair * WEIGHT_BYTES + B0 + b] = _mm512_castsi512_si256(sums[b]);
            acc[(2 * pair + 1) * WEIGHT_BYTES + B0 + b] = _mm512_extracti64x4_epi64::<1>(sums[b]);
        }
    }
}

impl Scratch {
    /// The block's weighted sum of bit `t` of pack `q`'s value at point `i` (`bit = 8 i + t`), as
    /// limbs.
    #[inline]
    pub(crate) fn sum(&self, q: usize, bit: usize) -> BinExt {
        let b = &self.out[SLOT[q][bit] as usize];
        BinExt(core::array::from_fn(|k| GF2_64(u64::from_le_bytes(b[8 * k..8 * k + 8].try_into().unwrap()))))
    }
}

/// The accumulators as bytes: register `r`'s accumulator `b`, byte `n`, is byte `b` of payload bit
/// `32 r + n`'s sum.
#[inline(always)]
unsafe fn to_bytes(acc: &[V], out: &mut [[u8; WEIGHT_BYTES]]) {
    unsafe {
        let mut bytes = [0u8; 32];
        for r in 0..STAGED {
            for b in 0..WEIGHT_BYTES {
                _mm256_storeu_si256(bytes.as_mut_ptr().cast(), acc[r * WEIGHT_BYTES + b]);
                for n in 0..32 {
                    out[32 * r + n][b] = bytes[n];
                }
            }
        }
    }
}

/// The values of a block position's 32 packs' embeddings at each point: register `i` holds point
/// `i`, pack `16 s + 8 l + u` at byte `16 l + 8 s + u`.
#[inline(always)]
unsafe fn evaluate(words: &[u64; 8]) -> [V; POINTS] {
    unsafe { evaluate_halves(_mm256_loadu_si256(words.as_ptr().cast()), _mm256_loadu_si256(words.as_ptr().add(4).cast())) }
}

/// [`evaluate`] of the words of blocks `0..4` in `lo` and `4..8` in `hi`.
#[inline(always)]
unsafe fn evaluate_halves(lo: V, hi: V) -> [V; POINTS] {
    unsafe {
        let split = _mm256_loadu_si256(SPLIT.as_ptr().cast());
        let w0 = _mm256_shuffle_epi8(lo, split);
        let w1 = _mm256_shuffle_epi8(hi, split);
        let (low, high) = (_mm256_unpacklo_epi64(w0, w1), _mm256_unpackhi_epi64(w0, w1));
        let mut out = [_mm256_setzero_si256(); POINTS];
        for i in 0..POINTS {
            out[i] = _mm256_xor_si256(
                _mm256_gf2p8affine_epi64_epi8::<0>(low, _mm256_set1_epi64x(EVAL[0][i] as i64)),
                _mm256_gf2p8affine_epi64_epi8::<0>(high, _mm256_set1_epi64x(EVAL[1][i] as i64)),
            );
        }
        out
    }
}

/// The 8x8 transpose of quadwords: quadword `b` of output `k` is quadword `k` of input `b`.
#[inline(always)]
unsafe fn transpose_8x8_qwords(r: &[__m512i; 8]) -> [__m512i; 8] {
    unsafe {
        // Pairs within 128-bit lanes, then lanes of four, then halves.
        let a: [__m512i; 8] = [
            _mm512_unpacklo_epi64(r[0], r[1]),
            _mm512_unpackhi_epi64(r[0], r[1]),
            _mm512_unpacklo_epi64(r[2], r[3]),
            _mm512_unpackhi_epi64(r[2], r[3]),
            _mm512_unpacklo_epi64(r[4], r[5]),
            _mm512_unpackhi_epi64(r[4], r[5]),
            _mm512_unpacklo_epi64(r[6], r[7]),
            _mm512_unpackhi_epi64(r[6], r[7]),
        ];
        // `b[0]`: qwords 0 and 4 of inputs 0..4; `b[1]`: 2 and 6; `b[2]`: 1 and 5; `b[3]`: 3 and 7;
        // `b[4..8]` the same of inputs 4..8.
        let b: [__m512i; 8] = [
            _mm512_shuffle_i64x2::<0x88>(a[0], a[2]),
            _mm512_shuffle_i64x2::<0xdd>(a[0], a[2]),
            _mm512_shuffle_i64x2::<0x88>(a[1], a[3]),
            _mm512_shuffle_i64x2::<0xdd>(a[1], a[3]),
            _mm512_shuffle_i64x2::<0x88>(a[4], a[6]),
            _mm512_shuffle_i64x2::<0xdd>(a[4], a[6]),
            _mm512_shuffle_i64x2::<0x88>(a[5], a[7]),
            _mm512_shuffle_i64x2::<0xdd>(a[5], a[7]),
        ];
        [
            _mm512_shuffle_i64x2::<0x88>(b[0], b[4]),
            _mm512_shuffle_i64x2::<0x88>(b[2], b[6]),
            _mm512_shuffle_i64x2::<0x88>(b[1], b[5]),
            _mm512_shuffle_i64x2::<0x88>(b[3], b[7]),
            _mm512_shuffle_i64x2::<0xdd>(b[0], b[4]),
            _mm512_shuffle_i64x2::<0xdd>(b[2], b[6]),
            _mm512_shuffle_i64x2::<0xdd>(b[1], b[5]),
            _mm512_shuffle_i64x2::<0xdd>(b[3], b[7]),
        ]
    }
}

/// The 8x32 byte transpose of eight registers, by lane: qword `d` of lane `l` of `w[j]` holds byte
/// `16 l + 2 j + d` of each of the eight.
#[inline(always)]
unsafe fn interleave(a: &[V; 8]) -> [V; 8] {
    unsafe {
        let zero = _mm256_setzero_si256();
        let mut u = [zero; 8];
        for i in 0..8 {
            let (x, y) = (a[2 * (i / 2)], a[2 * (i / 2) + 1]);
            u[i] = if i % 2 == 0 { _mm256_unpacklo_epi8(x, y) } else { _mm256_unpackhi_epi8(x, y) };
        }
        let mut v = [zero; 8];
        for i in 0..8 {
            let (s, half) = (i / 4, i % 4 / 2);
            let (x, y) = if i % 2 == 0 { (u[s], u[2 + s]) } else { (u[4 + s], u[6 + s]) };
            v[i] = if half == 0 { _mm256_unpacklo_epi16(x, y) } else { _mm256_unpackhi_epi16(x, y) };
        }
        let mut w = [zero; 8];
        for i in 0..8 {
            let (j, hi) = (i / 2, i % 2);
            let (s, h) = (j / 2, j % 2);
            let (x, y) = (v[4 * s + 2 * h], v[4 * s + 2 * h + 1]);
            w[i] = if hi == 0 { _mm256_unpacklo_epi32(x, y) } else { _mm256_unpackhi_epi32(x, y) };
        }
        w
    }
}

/// The column bytes of one lane byte's products from its three factors' values (`e*[k][i]`:
/// position `k`, point `i`): register `8 i + j` holds, in qword `2 l + d`, the column byte of each
/// bit of the products' values at point `i` for the pack at byte `16 l + 2 j + d` ([`SLOT`]).
#[inline(always)]
unsafe fn stage_lane_byte(e0: &[[V; POINTS]; 8], e1: &[[V; POINTS]; 8], e2: &[[V; POINTS]; 8], staged: *mut V, a: usize, n_active: usize) {
    unsafe {
        let bit_transpose = _mm256_set1_epi64x(BIT_TRANSPOSE);
        for i in 0..POINTS {
            let ones = _mm256_set1_epi8(ONES[i] as i8);
            let mut p = [_mm256_setzero_si256(); 8];
            for k in 0..8 {
                let (x, y, z) = (e0[k][i], e1[k][i], e2[k][i]);
                p[k] = _mm256_xor_si256(_mm256_gf2p8mul_epi8(_mm256_xor_si256(x, z), ones), _mm256_gf2p8mul_epi8(y, z));
            }
            let w = interleave(&p);
            for j in 0..8 {
                *staged.add(staged_index(8 * i + j, a, n_active)) = _mm256_gf2p8affine_epi64_epi8::<0>(bit_transpose, w[j]);
            }
        }
    }
}

/// Per pack of a group, the product polynomial's coefficients from its value-bit sums
/// (`sums[k][8 i + t]`).
pub(crate) fn coefficients(sums: &[[BinExt; 8 * POINTS]]) -> Vec<[BinExt; PRODUCT_BITS]> {
    sums.iter()
        .map(|bits| {
            core::array::from_fn(|n| {
                let mut mask = CRT[n];
                let mut c = BinExt::ZERO;
                while mask != 0 {
                    c ^= bits[mask.trailing_zeros() as usize];
                    mask &= mask - 1;
                }
                c
            })
        })
        .collect()
}

/// Value bits of a pack's product.
pub(crate) const VALUE_BITS: usize = 8 * POINTS;
