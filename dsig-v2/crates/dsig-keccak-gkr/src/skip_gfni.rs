//! The skip rounds' mixed points on residues (x86-64 with GFNI, on AVX-512BW or AVX2 registers).
//!
//! Per group of sixteen packs and per mixed point `t` of `{0, 1, inf}^4`, the layer needs
//! `sum over rows (y, z) and x < 5 of w[j_x] e_t[x + 1] e_t[x + 2]` ([`crate::mixed`]): a weight
//! in the power basis of `s` times two embeddings (24 coefficients each). At `GF(2^320)` the weight is
//! split at coefficient 160: each half's sum has degree below `160 + 2 * 23 = 206`, so it is fixed by
//! its residues modulo 26 distinct irreducibles of degree 8, whose product has degree 208. At
//! `GF(2^192)` it is one piece, on 30 ([`Residues`]). A residue is
//! the value at a root of the irreducible, a byte of GF(2^8), the field of GF2P8MULB: a sum is an
//! XOR, a product a byte product, and affine byte maps (GF2P8AFFINEQB) send the trace's bytes and
//! the weights' bytes to residues ([`EVAL`], [`weight_maps`]) and residues back to
//! coefficients ([`crt_maps`]). No carry-less product is taken.
//!
//! A register holds one value at `LANES` points, a quadword each, for eight consecutive positions
//! `z` of a lane, a byte each. The extension over the grid is then XORs of registers and a mixed
//! point's three products ([`crate::mixed`]'s cofactors) are byte products of registers; the eight
//! positions are summed once a group, when the residues go back to coefficients.
//!
//! The scheme, the cofactors and the construction of the maps are leanVM's `skip_gfni`
//! (github.com/leanEthereum/leanVM, `crates/prover/keccak_gkr`, MIT/Apache-2.0), there at 192-bit
//! weights in one piece on 30 points.

use core::arch::x86_64::*;

use dsig_binfield::{BinExt, BinExt192, ChallengeField};
use dsig_field::keccak::bitsliced::Block;

use crate::gf2p8::{byte_map, powers, value_at};
use crate::power::{Poly5, Poly6, PowerBasis};
use crate::rmfe::{EMBED, EMBED_BITS, PACK};

/// Points rounded up to whole registers of either width.
const PADDED: usize = 32;
/// Packs of a group, and the mixed points of its skip.
const GROUP: usize = 16;
pub(crate) const MIXED: usize = 65;
/// Slots of a group's sums, whole octets.
const SLOTS: usize = 72;
const _: () = assert!(PACK == GROUP);

// ------------------------------------------------------------------------------------------------
// The maps, at compile time
// ------------------------------------------------------------------------------------------------

/// A GF(2)-linear map from a byte to a byte per point (or per byte of a polynomial): entry `p` is
/// the matrix to point (or byte) `p`, so register `m` of either width is entries `LANES m ..`.
type Maps = [u64; PADDED];

/// How a field's weights are held on residues: in [`Self::PIECES`] pieces of [`Self::PIECE_BYTES`]
/// bytes, a piece's sums (degree below `8 PIECE_BYTES + 2 * 23`) at [`Self::POINTS`] points.
pub(crate) trait Residues: ChallengeField {
    const PIECES: usize;
    const PIECE_BYTES: usize;
    const POINTS: usize;
    /// [`weight_maps`].
    const WEIGHT: &'static [Maps];
    /// [`crt_maps`].
    const CRT: &'static [Maps];
    /// The pieces are the element, and the points and bytes hold their sums.
    const FITS: () = assert!(
        Self::PIECES * Self::PIECE_BYTES == Self::BYTES
            && Self::PIECES <= MAX_PIECES
            && 8 * Self::PIECE_BYTES - 1 + 2 * (EMBED_BITS - 1) < 8 * Self::POINTS
            && Self::POINTS <= PADDED
            && Self::WEIGHT.len() == Self::PIECE_BYTES
            && Self::CRT.len() == Self::POINTS
            && (Self::PIECES - 1) * Self::PIECE_BYTES + Self::POINTS <= 48
    );
}

/// Two pieces of 160 coefficients, at 26 points each.
impl Residues for BinExt {
    const PIECES: usize = 2;
    const PIECE_BYTES: usize = 20;
    const POINTS: usize = 26;
    const WEIGHT: &'static [Maps] = &const { weight_maps::<26, 208, 20>() };
    const CRT: &'static [Maps] = &const { crt_maps::<26, 208>() };
}

/// The weight whole, 192 coefficients, at 30 points, all that GF(2^8) has: a sum's degree is below
/// `192 + 2 * 23 = 238`, and the 30 irreducibles' product has degree 240.
impl Residues for BinExt192 {
    const PIECES: usize = 1;
    const PIECE_BYTES: usize = 24;
    const POINTS: usize = 30;
    const WEIGHT: &'static [Maps] = &const { weight_maps::<30, 240, 24>() };
    const CRT: &'static [Maps] = &const { crt_maps::<30, 240>() };
}

/// Pieces of the widest weight.
const MAX_PIECES: usize = 2;

/// `EVAL[h]`: byte `h` of a pack to the residues of its share of the pack's embedding, at every
/// point of GF(2^8) there is ([`powers`] lists the same points first however many are asked for).
const EVAL: [Maps; 2] = {
    const ALL: usize = 30;
    const POWERS: [[u8; EMBED_BITS]; ALL] = powers::<ALL, EMBED_BITS>();
    let mut maps = [[0u64; PADDED]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < ALL {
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

/// Entry `a`: byte `a` of a piece of a weight (coefficients `8 a .. 8 a + 8`, `BYTES` bytes) to its
/// residues at `POINTS` points; `N = 8 POINTS`.
const fn weight_maps<const POINTS: usize, const N: usize, const BYTES: usize>() -> [Maps; BYTES] {
    let powers = powers::<POINTS, N>();
    let mut maps = [[0u64; PADDED]; BYTES];
    let mut a = 0;
    while a < BYTES {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = powers[i][8 * a + b];
                b += 1;
            }
            maps[a][i] = byte_map(images);
            i += 1;
        }
        a += 1;
    }
    maps
}

/// Entry `i`: the residue at point `i` to the bytes of the polynomial of fewer than `N = 8 POINTS`
/// coefficients with that residue and zero at the other points (column `i` of the inverse of the
/// residue map, by Gauss-Jordan elimination).
const fn crt_maps<const POINTS: usize, const N: usize>() -> [Maps; POINTS] {
    assert!(N == 8 * POINTS && N <= 8 * PADDED);
    const W: usize = PADDED / 8;
    let powers = powers::<POINTS, N>();
    // Row `8 i + t` sends a polynomial to bit `t` of its residue at point `i`, beside the row of
    // the identity the row operations turn into the inverse's.
    let mut rows = [[0u64; 2 * W]; N];
    let mut r = 0;
    while r < N {
        let mut n = 0;
        while n < N {
            rows[r][n / 64] |= ((powers[r / 8][n] >> (r % 8) & 1) as u64) << (n % 64);
            n += 1;
        }
        rows[r][W + r / 64] |= 1 << (r % 64);
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][c / 64] >> (c % 64) & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows[p] = rows[c];
        rows[c] = pivot;
        let mut r = 0;
        while r < N {
            if r != c && rows[r][c / 64] >> (c % 64) & 1 == 1 {
                let mut k = 0;
                while k < 2 * W {
                    rows[r][k] ^= pivot[k];
                    k += 1;
                }
            }
            r += 1;
        }
        c += 1;
    }
    // Row `n` sends the residues to coefficient `n`: bit `n % 8` of byte `n / 8`, which a map reads
    // off matrix byte `7 - n % 8`.
    let mut maps = [[0u64; PADDED]; POINTS];
    let mut n = 0;
    while n < N {
        let mut r = 0;
        while r < N {
            let bit = rows[n][W + r / 64] >> (r % 64) & 1;
            maps[r / 8][n / 8] |= bit << (8 * (7 - n % 8) + r % 8);
            r += 1;
        }
        n += 1;
    }
    maps
}

/// `map(splat(COLUMNS), x)` holds bit `t` of each byte of `x` in byte `7 - t`.
const COLUMNS: u64 = 0x0102_0408_1020_4080;

// ------------------------------------------------------------------------------------------------
// The two register widths
// ------------------------------------------------------------------------------------------------

/// The register operations the kernel uses, inlined into an entry point compiled for the width's
/// features.
trait Width {
    type V: Copy;
    /// Quadwords of a register.
    const LANES: usize;
    /// Registers of a value at the padded points.
    const R: usize;
    unsafe fn splat(x: u64) -> Self::V;
    unsafe fn load(p: *const u64) -> Self::V;
    unsafe fn store(p: *mut u64, v: Self::V);
    unsafe fn xor(a: Self::V, b: Self::V) -> Self::V;
    /// Each byte of `bytes` through the affine byte map of its quadword of `matrices`.
    unsafe fn map(bytes: Self::V, matrices: Self::V) -> Self::V;
    /// The byte products.
    unsafe fn mul(a: Self::V, b: Self::V) -> Self::V;
    /// Four runs of eight words (`src[w]`, the group's blocks at eight consecutive positions)
    /// transposed: byte `z` of quadword `8 w + c` is byte `c` of word `z` of run `w`.
    unsafe fn transpose(src: &[*const u64; 4], out: &mut [u64; 32]);
}

struct Avx512;
struct Avx2;

impl Width for Avx512 {
    type V = __m512i;
    const LANES: usize = 8;
    const R: usize = PADDED / 8;
    #[inline(always)]
    unsafe fn splat(x: u64) -> __m512i {
        unsafe { _mm512_set1_epi64(x as i64) }
    }
    #[inline(always)]
    unsafe fn load(p: *const u64) -> __m512i {
        unsafe { _mm512_loadu_si512(p.cast()) }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u64, v: __m512i) {
        unsafe { _mm512_storeu_si512(p.cast(), v) }
    }
    #[inline(always)]
    unsafe fn xor(a: __m512i, b: __m512i) -> __m512i {
        unsafe { _mm512_xor_si512(a, b) }
    }
    #[inline(always)]
    unsafe fn map(bytes: __m512i, matrices: __m512i) -> __m512i {
        unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(bytes, matrices) }
    }
    #[inline(always)]
    unsafe fn mul(a: __m512i, b: __m512i) -> __m512i {
        unsafe { _mm512_gf2p8mul_epi8(a, b) }
    }
    #[inline(always)]
    unsafe fn transpose(src: &[*const u64; 4], out: &mut [u64; 32]) {
        unsafe {
            // Byte `8 c + z` of the result is byte `8 z + c` of the run: one VPERMB an 8x8 transpose.
            let idx = _mm512_loadu_si512(TRANSPOSE_8X8.as_ptr().cast());
            for w in 0..4 {
                let t = _mm512_permutexvar_epi8(idx, _mm512_loadu_si512(src[w].cast()));
                _mm512_storeu_si512(out.as_mut_ptr().add(8 * w).cast(), t);
            }
        }
    }
}

impl Width for Avx2 {
    type V = __m256i;
    const LANES: usize = 4;
    const R: usize = PADDED / 4;
    #[inline(always)]
    unsafe fn splat(x: u64) -> __m256i {
        unsafe { _mm256_set1_epi64x(x as i64) }
    }
    #[inline(always)]
    unsafe fn load(p: *const u64) -> __m256i {
        unsafe { _mm256_loadu_si256(p.cast()) }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u64, v: __m256i) {
        unsafe { _mm256_storeu_si256(p.cast(), v) }
    }
    #[inline(always)]
    unsafe fn xor(a: __m256i, b: __m256i) -> __m256i {
        unsafe { _mm256_xor_si256(a, b) }
    }
    #[inline(always)]
    unsafe fn map(bytes: __m256i, matrices: __m256i) -> __m256i {
        unsafe { _mm256_gf2p8affine_epi64_epi8::<0>(bytes, matrices) }
    }
    #[inline(always)]
    unsafe fn mul(a: __m256i, b: __m256i) -> __m256i {
        unsafe { _mm256_gf2p8mul_epi8(a, b) }
    }
    #[inline(always)]
    unsafe fn transpose(src: &[*const u64; 4], out: &mut [u64; 32]) {
        unsafe {
            for w in 0..4 {
                for c in 0..8 {
                    let mut q = 0u64;
                    for z in 0..8 {
                        q |= (*src[w].add(z) >> (8 * c) & 0xff) << (8 * z);
                    }
                    out[8 * w + c] = q;
                }
            }
        }
    }
}

/// The VPERMB indices of an 8x8 byte transpose: result byte `8 c + z` is source byte `8 z + c`.
const TRANSPOSE_8X8: [u8; 64] = {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = ((i % 8) * 8 + i / 8) as u8;
        i += 1;
    }
    t
};

/// Which width this CPU runs, found once: AVX-512BW and VBMI with GFNI, else AVX2 with GFNI, else none.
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
        } else if std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vbmi")
        {
            Some(Tier::Avx512)
        } else {
            Some(Tier::Avx2)
        }
    })
}

/// Whether this process runs the residue kernel.
pub(crate) fn available() -> bool {
    crate::field::vector() && tier().is_some()
}

// ------------------------------------------------------------------------------------------------
// The kernel
// ------------------------------------------------------------------------------------------------

/// The ternary index (`sum d_v 3^v`, `d_v = 2` at infinity) of each output of [`extend`], whose
/// first two variables run within a vector of four packs and last two across the vectors.
pub(crate) fn mixed_points() -> [usize; MIXED] {
    const HIGH: [(usize, usize); 9] = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (2, 2)];
    const LOW_MIXED: [(usize, usize); 4] = [(2, 0), (2, 1), (0, 2), (1, 2)];
    let index = |(c0, c1): (usize, usize), (c2, c3): (usize, usize)| c0 + 3 * c1 + 9 * c2 + 27 * c3;
    core::array::from_fn(|i| match i {
        0..20 => index(((i % 4) & 1, (i % 4) >> 1), HIGH[4 + i / 4]),
        20..56 => index(LOW_MIXED[(i - 20) % 4], HIGH[(i - 20) / 4]),
        _ => index((2, 2), HIGH[i - 56]),
    })
}

/// Pack-vector `l` of combination `k` (of nine) of a value's four vectors of four packs: the
/// vectors themselves, then their sums along the high two variables.
#[inline(always)]
unsafe fn combination<W: Width>(v: *const u64, k: usize, l: usize) -> W::V {
    unsafe {
        let p = |k: usize| v.add((4 * k + l) * W::LANES);
        match k {
            0..4 => W::load(p(k)),
            4 => W::xor(W::load(p(0)), W::load(p(1))),
            5 => W::xor(W::load(p(2)), W::load(p(3))),
            6 => W::xor(W::load(p(0)), W::load(p(2))),
            7 => W::xor(W::load(p(1)), W::load(p(3))),
            _ => W::xor(W::xor(W::load(p(0)), W::load(p(1))), W::xor(W::load(p(2)), W::load(p(3)))),
        }
    }
}

/// `dst[slot] += sum over t < F / 2 of p[t] p[t + F / 2]` (byte products).
#[inline(always)]
unsafe fn add_products<W: Width, const F: usize>(dst: *mut u64, p: &[W::V; F]) {
    unsafe {
        let mut sum = W::mul(p[0], p[F / 2]);
        for t in 1..F / 2 {
            sum = W::xor(sum, W::mul(p[t], p[t + F / 2]));
        }
        W::store(dst, W::xor(W::load(dst), sum));
    }
}

/// `F` values of a group's sixteen packs (`values[f]`, sixteen registers each) extended to the
/// mixed points of `{0, 1, inf}^4`, along each variable the value at infinity the sum of the two
/// others, and their products added to the slots at `dst` ([`add_products`]): output `i`
/// ([`mixed_points`]) to register `dst + i LANES`. The packs are four vectors of four, the high two
/// variables across the vectors and the low two within. Plain loops and inlined functions only, so
/// everything is compiled with the entry point's features; one call per combination `K`, so the
/// small arrays live in registers.
#[inline(always)]
unsafe fn extend<W: Width, const F: usize>(values: &[*const u64; F], dst: *mut u64) {
    unsafe {
        extend_k::<W, F, 0>(values, dst);
        extend_k::<W, F, 1>(values, dst);
        extend_k::<W, F, 2>(values, dst);
        extend_k::<W, F, 3>(values, dst);
        extend_k::<W, F, 4>(values, dst);
        extend_k::<W, F, 5>(values, dst);
        extend_k::<W, F, 6>(values, dst);
        extend_k::<W, F, 7>(values, dst);
        extend_k::<W, F, 8>(values, dst);
    }
}

/// [`extend`]'s outputs of combination `K` of the four vectors.
#[inline(always)]
unsafe fn extend_k<W: Width, const F: usize, const K: usize>(values: &[*const u64; F], dst: *mut u64) {
    unsafe {
        let zero = W::splat(0);
        let mut w = [[zero; F]; 4];
        for l in 0..4 {
            for f in 0..F {
                w[l][f] = combination::<W>(values[f], K, l);
            }
        }
        if K >= 4 {
            for l in 0..4 {
                add_products::<W, F>(dst.add((4 * K.saturating_sub(4) + l) * W::LANES), &w[l]);
            }
        }
        let mut low = [[zero; F]; 4];
        let mut all = [zero; F];
        for f in 0..F {
            low[0][f] = W::xor(w[0][f], w[1][f]);
            low[1][f] = W::xor(w[2][f], w[3][f]);
            low[2][f] = W::xor(w[0][f], w[2][f]);
            low[3][f] = W::xor(w[1][f], w[3][f]);
            all[f] = W::xor(low[0][f], low[1][f]);
        }
        for l in 0..4 {
            add_products::<W, F>(dst.add((20 + 4 * K + l) * W::LANES), &low[l]);
        }
        add_products::<W, F>(dst.add((56 + K) * W::LANES), &all);
    }
}

/// The weights' residues for one layer: per octet of positions (200) and piece, piece `h` of octet
/// `o` at `PIECES o + h`, the padded points' quadwords, byte `z` the residue of position
/// `8 octet + z`.
pub(crate) struct Weights<E>(Vec<Maps>, core::marker::PhantomData<E>);

impl<E: Residues> Weights<E> {
    /// From the claim's weights in the power basis (1600 of them).
    pub(crate) fn new(wpoly: &[Poly5]) -> Self {
        const { E::FITS };
        let tier = tier().expect("the residue kernel runs on this CPU");
        Self(
            wpoly[..1600]
                .chunks_exact(8)
                .flat_map(|octet| {
                    // Byte `a` of each of the eight weights, a quadword per `a`.
                    let mut bytes = [0u64; core::mem::size_of::<Poly5>()];
                    for (z, w) in octet.iter().enumerate() {
                        for (a, b) in bytes.iter_mut().enumerate() {
                            *b |= (w[a / 8] >> (8 * (a % 8)) & 0xff) << (8 * z);
                        }
                    }
                    (0..E::PIECES).map(move |h| {
                        let piece = &bytes[E::PIECE_BYTES * h..E::PIECE_BYTES * (h + 1)];
                        let mut out = [0u64; PADDED];
                        // SAFETY: `tier` found the width's features on this CPU.
                        unsafe {
                            match tier {
                                Tier::Avx512 => residues_512::<E>(piece, &mut out),
                                Tier::Avx2 => residues_256::<E>(piece, &mut out),
                            }
                        }
                        out
                    })
                })
                .collect(),
            core::marker::PhantomData,
        )
    }
}

#[inline(always)]
unsafe fn residues<W: Width, E: Residues>(piece: &[u64], out: &mut Maps) {
    unsafe {
        for m in 0..W::R {
            let mut acc = W::splat(0);
            for (a, &bytes) in piece.iter().enumerate() {
                acc = W::xor(acc, W::map(W::splat(bytes), W::load(E::WEIGHT[a].as_ptr().add(W::LANES * m))));
            }
            W::store(out.as_mut_ptr().add(W::LANES * m), acc);
        }
    }
}

#[target_feature(enable = "avx512f,avx512bw,gfni,avx2")]
unsafe fn residues_512<E: Residues>(piece: &[u64], out: &mut Maps) {
    unsafe { residues::<Avx512, E>(piece, out) }
}

#[target_feature(enable = "avx2,gfni")]
unsafe fn residues_256<E: Residues>(piece: &[u64], out: &mut Maps) {
    unsafe { residues::<Avx2, E>(piece, out) }
}

/// Per-task scratch: the residue sums of each piece (`PIECES R SLOTS` registers), the cofactors, and the
/// group's bytes transposed once for every register of points (`BYTES` quadwords).
pub(crate) struct Scratch {
    acc: Vec<u64>,
    values: Vec<u64>,
    bytes: Vec<u64>,
}

/// Quadwords of a group's transposed bytes: 32 for each of the 25 lanes' eight octets of positions.
const BYTES: usize = 25 * 8 * 32;

impl Scratch {
    pub(crate) fn new() -> Self {
        // Registers of the widest tier, as quadwords.
        Self { acc: vec![0; MAX_PIECES * SLOTS * PADDED], values: vec![0; (3 + 3 * MAX_PIECES) * GROUP * PADDED], bytes: vec![0; BYTES] }
    }
}

/// The group's sums at the mixed points (in [`mixed_points`] order), each as a polynomial in the
/// power basis of `s` of degree below 366 (238 at `GF(2^192)`): `bs` are the group's four blocks of `u = L(A)`.
pub(crate) fn group_sums<E: Residues>(bs: &[&Block], weights: &Weights<E>, scratch: &mut Scratch) -> [Poly6; MIXED] {
    assert_eq!(bs.len(), GROUP * PACK / 64, "a group is four blocks");
    // SAFETY: `Weights::new` found a tier, so `tier` is that tier's.
    unsafe {
        match tier().expect("the residue kernel runs on this CPU") {
            Tier::Avx512 => group_sums_512(bs, weights, scratch),
            Tier::Avx2 => group_sums_256(bs, weights, scratch),
        }
    }
}

#[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,avx2")]
unsafe fn group_sums_512<E: Residues>(bs: &[&Block], weights: &Weights<E>, scratch: &mut Scratch) -> [Poly6; MIXED] {
    unsafe { group_sums_with::<Avx512, E, 6>(bs, weights, scratch) }
}

#[target_feature(enable = "avx2,gfni")]
unsafe fn group_sums_256<E: Residues>(bs: &[&Block], weights: &Weights<E>, scratch: &mut Scratch) -> [Poly6; MIXED] {
    unsafe { group_sums_with::<Avx2, E, 2>(bs, weights, scratch) }
}

/// The kernel at width `W`, extending `F` values at a time (6: a piece's three products at once; 2:
/// one product at a time, for sixteen registers).
#[inline(always)]
unsafe fn group_sums_with<W: Width, E: Residues, const F: usize>(bs: &[&Block], weights: &Weights<E>, scratch: &mut Scratch) -> [Poly6; MIXED] {
    unsafe {
        let r = W::R;
        // `acc` register `(h, m, slot)` at quadword `((h r + m) SLOTS + slot) LANES`; the value
        // register of value `v < 3 + 3 PIECES` and pack `q` (of the current `m`) at `(v GROUP + q) LANES`.
        scratch.acc[..E::PIECES * r * SLOTS * W::LANES].fill(0);
        let acc = scratch.acc.as_mut_ptr();
        let values = scratch.values.as_mut_ptr();
        let lanes = W::LANES;
        // Per octet `o = 8 lane + zo` of positions `64 lane + 8 zo + z`, at quadwords `32 o ..`:
        // byte `z` of quadword `2 q + h` is byte `h` of pack `q` at position `z`. Transposed once,
        // read by every register of points.
        assert!(scratch.bytes.len() >= BYTES);
        let tb = scratch.bytes.as_mut_ptr();
        for o in 0..BYTES / 32 {
            let j0 = 8 * o;
            let out = &mut *tb.add(32 * o).cast::<[u64; 32]>();
            W::transpose(&[bs[0][j0..].as_ptr(), bs[1][j0..].as_ptr(), bs[2][j0..].as_ptr(), bs[3][j0..].as_ptr()], out);
        }
        let tb = tb as *const u64;
        let mut octets = [0usize; 5];
        // Register `m` of the points outermost: a pass over the group's rows touches only that
        // register's sums (2 SLOTS registers) and weights, which stay in the first-level cache.
        for m in 0..r {
            for y in 0..5 {
                for zo in 0..8 {
                    for x in 0..5 {
                        octets[x] = 8 * (x + 5 * y) + zo;
                    }
                    let ev0 = W::load(EVAL[0].as_ptr().add(lanes * m));
                    let ev1 = W::load(EVAL[1].as_ptr().add(lanes * m));
                    let mut w = [[W::splat(0); 5]; MAX_PIECES];
                    for h in 0..E::PIECES {
                        for x in 0..5 {
                            w[h][x] = W::load(weights.0[E::PIECES * octets[x] + h].as_ptr().add(lanes * m));
                        }
                    }
                    for q in 0..GROUP {
                        let mut e = [W::splat(0); 5];
                        for x in 0..5 {
                            let b = tb.add(32 * octets[x] + 2 * q);
                            e[x] = W::xor(W::map(W::splat(*b), ev0), W::map(W::splat(*b.add(1)), ev1));
                        }
                        // `e2 (w0 e1 + w1 e3) + e4 (w2 e3 + w3 e0) + e0 (w4 e1)`, per piece: value `v`
                        // of pack `q` at register `(v GROUP + q)`.
                        let val = |v: usize| values.add((v * GROUP + q) * lanes);
                        W::store(val(0), e[2]);
                        W::store(val(1), e[4]);
                        W::store(val(2), e[0]);
                        for h in 0..E::PIECES {
                            W::store(val(3 + 3 * h), W::xor(W::mul(e[1], w[h][0]), W::mul(e[3], w[h][1])));
                            W::store(val(4 + 3 * h), W::xor(W::mul(e[3], w[h][2]), W::mul(e[0], w[h][3])));
                            W::store(val(5 + 3 * h), W::mul(e[1], w[h][4]));
                        }
                    }
                    let value = |v: usize| values.add(v * GROUP * lanes) as *const u64;
                    for h in 0..E::PIECES {
                        let dst = acc.add((h * r + m) * SLOTS * lanes);
                        if F == 6 {
                            let v = [value(0), value(1), value(2), value(3 + 3 * h), value(4 + 3 * h), value(5 + 3 * h)];
                            extend::<W, 6>(&v, dst);
                        } else {
                            for k in 0..3 {
                                extend::<W, 2>(&[value(k), value(3 + 3 * h + k)], dst);
                            }
                        }
                    }
                }
            }
        }
        let reg = |h: usize, m: usize, slot: usize| acc.add(((h * r + m) * SLOTS + slot) * W::LANES);
        // Back to coefficients, eight slots at a time: a slot's residues summed over its eight
        // positions into a byte per point, the octet's slots sharing a quadword, then
        // [`crt_maps`].
        let mut pieces = [[[0u8; PADDED]; SLOTS]; MAX_PIECES];
        for (h, piece) in pieces.iter_mut().enumerate().take(E::PIECES) {
            for g in 0..SLOTS / 8 {
                let mut points = [0u64; PADDED];
                for m in 0..r {
                    let mut residues = W::splat(0);
                    for i in 0..8 {
                        let at = W::splat(0xff << (8 * i));
                        residues = W::xor(residues, W::map(at, W::map(W::splat(COLUMNS), W::load(reg(h, m, 8 * g + i)))));
                    }
                    W::store(points.as_mut_ptr().add(W::LANES * m), residues);
                }
                let mut bytes = [0u64; PADDED];
                for m in 0..r {
                    let mut out = W::splat(0);
                    for (p, &point) in points[..E::POINTS].iter().enumerate() {
                        out = W::xor(out, W::map(W::splat(point), W::load(E::CRT[p].as_ptr().add(W::LANES * m))));
                    }
                    W::store(bytes.as_mut_ptr().add(W::LANES * m), out);
                }
                // Quadword `n` holds byte `n` of the octet's eight slots, slot `i` at byte `i`.
                for (n, &q) in bytes[..E::POINTS].iter().enumerate() {
                    for i in 0..8 {
                        piece[8 * g + i][n] = (q >> (8 * i)) as u8;
                    }
                }
            }
        }
        // Piece `h` starts at coefficient `8 PIECE_BYTES h`.
        core::array::from_fn(|i| {
            let mut bytes = [0u8; 48];
            for (h, piece) in pieces.iter().enumerate().take(E::PIECES) {
                for (b, &v) in piece[i][..E::POINTS].iter().enumerate() {
                    bytes[E::PIECE_BYTES * h + b] ^= v;
                }
            }
            core::array::from_fn(|k| u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap()))
        })
    }
}

/// The mixed points' sums of one layer: for each group, the kernel's polynomials at `s`, weighted
/// by the group's `eq_hi`, in the order of `order` (a permutation of [`mixed_points`]' outputs).
pub(crate) fn eval_group<E: ChallengeField>(sums: &[Poly6; MIXED], basis: &PowerBasis<E>, eq: E, order: &[usize; MIXED], out: &mut [E]) {
    for (i, p) in sums.iter().enumerate() {
        out[order[i]] ^= eq * basis.eval(p);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// The residue map and `crt` are inverse on polynomials of fewer than `N = 8 POINTS`
    /// coefficients.
    fn inverts<const POINTS: usize, const N: usize>(crt: &[Maps]) {
        let powers = powers::<POINTS, N>();
        let mut rng = SplitMix64::new(3);
        for _ in 0..50 {
            let poly: [u8; POINTS] = core::array::from_fn(|_| rng.next_u64() as u8);
            let residue = |i: usize| {
                (0..N).filter(|&n| poly[n / 8] >> (n % 8) & 1 == 1).fold(0u8, |a, n| a ^ powers[i][n])
            };
            let mut back = [0u8; POINTS];
            for i in 0..POINTS {
                let r = residue(i);
                for (n, b) in back.iter_mut().enumerate() {
                    // Apply the affine map crt[i][n] to byte `r`: output bit t from matrix byte 7 - t.
                    let m = crt[i][n];
                    let mut out = 0u8;
                    for t in 0..8 {
                        let row = (m >> (8 * (7 - t))) as u8;
                        out |= (((row & r).count_ones() & 1) as u8) << t;
                    }
                    *b ^= out;
                }
            }
            assert_eq!(back, poly);
        }
    }

    #[test]
    fn crt_inverts_the_residues() {
        inverts::<26, 208>(<BinExt as Residues>::CRT);
        inverts::<30, 240>(<BinExt192 as Residues>::CRT);
    }

    #[test]
    fn mixed_points_are_each_mixed_point_once() {
        let pts = mixed_points();
        let mut seen = [false; 81];
        for &p in &pts {
            let digits: [usize; 4] = core::array::from_fn(|k| p / 3usize.pow(k as u32) % 3);
            assert!(digits.contains(&2) && !seen[p]);
            seen[p] = true;
        }
    }
}
