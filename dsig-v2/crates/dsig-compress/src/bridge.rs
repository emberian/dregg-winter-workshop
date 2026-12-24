//! Blinded parity bridge: a `GF(2^320)` multilinear claim on a bit table, as one linear form over `Fp61`.
//!
//! The table `b : {0,1}^n -> {0,1}` is committed in a `Ring71` lattice commitment over `Fp61`,
//! together with `320 * 2^l2` random signed integer masks `m[v][t] in [-BRIDGE_MASK_MAX, BRIDGE_MASK_MAX]`
//! bound inside the same root commitment. The claim to discharge is `b~(r) = value` over `GF(2^320)`.
//! Split the index as `x = u + 2^l1 v` (`u` the low `l1` bits) and write `alpha_u = eq(r[..l1], u)`,
//! `beta_v = eq(r[l1..], v)`, so `b~(r) = sum_v beta_v S_v` with `S_v = sum_u b(u, v) alpha_u`.
//!
//! Bit `t` of `S_v` is the parity of the integer
//! `c[v][t] = #{u : b(u, v) = 1 and bit t of alpha_u is 1} <= 2^l1`.
//! The lattice opening publishes the table's exact Hamming weight in `OuterLab71Proof.weight`.
//! The finite masks preserve count parities and can leak information about individual counts
//! near their range boundaries. The prover sends
//! `c'[v][t] = c[v][t] + 2 * m[v][t]`
//! (an even mask `2 * m[v][t]` preserves `c'[v][t] mod 2 == c[v][t] mod 2`).
//!
//! The verifier:
//! 1. checks `|c'[v][t]| <= 2^l1 + 2 * BRIDGE_MASK_MAX`, reads `S_v` off the parities `c'[v][t] & 1`,
//!    and checks `sum_v beta_v S_v = value` in `GF(2^320)`;
//! 2. draws `eta` in `Ext5`, receives `mask_eval = sum_{v,t} eta^(320 v + t) m[v][t]`, and is left
//!    with the single linear form on the committed bits `b`:
//!    `sum_x b(x) W(x) = (sum_{v,t} eta^(320 v + t) c'[v][t]) - 2 * mask_eval`,
//!    paired with the committed mask check `sum_{v,t} eta^(320 v + t) m[v][t] = mask_eval` inside
//!    the same `Ring71` opening (which also proves `|m[v][t]| <= M_ext << p61 / 4` via round-0 JL).
//!
//! Soundness (`Dsig.Crypto.OuterWrap.blinded_bridge_sound`): since `b` and `m` are bound by the
//! root commitment before `eta`, and `|c[v][t] + 2 m[v][t] - c'[v][t]| < p61` (no wraparound mod
//! `p61`), any forged blinded count makes the degree-`(< 320 * 2^l2)` polynomial in `eta` nonzero
//! and passes with probability `< (320 * 2^l2 - 1) / |Ext5| < 2^-290`.

use dsig_binfield::poly::eq_table as bin_eq_table;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::ext5::EXT_BYTES;
use dsig_field::fp::{P, reduce122};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, WordChannel, par, poly};
use dsig_lattice_pcs::params::BRIDGE_MASK_MAX;
use dsig_lattice_pcs::ring71::fp_from_signed;
use dsig_lattice_pcs::sumcheck::{WeightBlocks, fill_weights};
use dsig_ring_switch::tables::powers_ext;

/// Bits of a `GF(2^320)` element.
pub const BIN_BITS: usize = 320;

/// Largest `l2` any bridge accepts: `320 * 2^16` counts.
pub const MAX_BRIDGE_L2: usize = 16;

/// Signed two's-complement bit-width for each blinded count `c' = c + 2 * m`:
/// `|c'| <= 2^31 + 2 * 2^31 = 3 * 2^31 < 2^33`, which fits in `34` signed bits (`[-2^33, 2^33)`).
pub const BLINDED_COUNT_BITS: usize = 34;
const _: () = assert!(((1i64 << 31) + 2 * BRIDGE_MASK_MAX) < (1i64 << (BLINDED_COUNT_BITS - 1)));

/// Blinded counts `c'[v][t] = c[v][t] + 2 * m[v][t]` (index `BIN_BITS * v + t`) and the batched
/// mask evaluation `mask_eval = sum_{v,t} eta^(320 v + t) m[v][t]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeProof {
    pub counts: Vec<i64>,
    pub mask_eval: Ext5,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BridgeError {
    /// A split outside `6 <= l1 <= min(n, 31)` and `n - l1 <= MAX_BRIDGE_L2`, a point of the wrong
    /// length, or the wrong number of counts.
    Shape,
    /// A blinded count outside `[-2 * BRIDGE_MASK_MAX, 2^l1 + 2 * BRIDGE_MASK_MAX]`.
    CountRange,
    /// The parities do not give `sum_v beta_v S_v = value`.
    Parity,
}

/// The split `(l1, l2 = n - l1)` of an `n`-variable table, if the bridge supports it.
pub fn check_split(n: usize, l1: usize) -> Result<usize, BridgeError> {
    if (6..=31).contains(&l1) && l1 <= n && n - l1 <= MAX_BRIDGE_L2 {
        Ok(n - l1)
    } else {
        Err(BridgeError::Shape)
    }
}

/// Sample `320 * 2^l2` uniform signed bridge masks in `[-BRIDGE_MASK_MAX, BRIDGE_MASK_MAX]`.
pub fn sample_bridge_masks(l2: usize, rng: &mut XofRng) -> Vec<i64> {
    let count = BIN_BITS << l2;
    let span = (2 * BRIDGE_MASK_MAX as u64) + 1;
    let threshold = span.wrapping_neg() % span;
    (0..count)
        .map(|_| loop {
            let x = rng.next_u64();
            if x >= threshold {
                break (x % span) as i64 - BRIDGE_MASK_MAX;
            }
        })
        .collect()
}

fn pack_blinded_counts(counts: &[i64]) -> Vec<u8> {
    let bits = BLINDED_COUNT_BITS;
    let mask = (1u64 << bits) - 1;
    let mut out = Vec::with_capacity((counts.len() * bits).div_ceil(8));
    let (mut acc, mut have) = (0u128, 0usize);
    for &c in counts {
        debug_assert!((-(1i64 << (bits - 1))..(1i64 << (bits - 1))).contains(&c));
        acc |= ((c as u64 & mask) as u128) << have;
        have += bits;
        while have >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(acc as u8);
    }
    out
}

fn unpack_blinded_counts(count: usize, bytes: &[u8]) -> Option<Vec<i64>> {
    let bits = BLINDED_COUNT_BITS;
    if bytes.len() != (count * bits).div_ceil(8) {
        return None;
    }
    let mask = (1u128 << bits) - 1;
    let shift = 64 - bits;
    let mut counts = Vec::with_capacity(count);
    let (mut acc, mut have) = (0u128, 0usize);
    let mut src = bytes.iter();
    for _ in 0..count {
        while have < bits {
            acc |= (*src.next()? as u128) << have;
            have += 8;
        }
        let raw = (acc & mask) as u64;
        counts.push(((raw << shift) as i64) >> shift);
        acc >>= bits;
        have -= bits;
    }
    (acc == 0 && src.next().is_none()).then_some(counts)
}

impl BridgeProof {
    /// Bytes of the encoding for a split `(l1, l2)`: blinded counts packed at `BLINDED_COUNT_BITS`
    /// signed bits each, plus `mask_eval` (`EXT_BYTES`).
    pub fn byte_len_for(_l1: usize, l2: usize) -> usize {
        ((BIN_BITS << l2) * BLINDED_COUNT_BITS).div_ceil(8) + EXT_BYTES
    }

    pub fn to_bytes(&self, _l1: usize) -> Vec<u8> {
        let mut out = pack_blinded_counts(&self.counts);
        out.extend_from_slice(&self.mask_eval.to_bytes());
        out
    }

    /// Decode the blinded counts and `mask_eval` of a split `(l1, l2)`. `None` on wrong length,
    /// nonzero padding bits, or non-canonical `Ext5`.
    pub fn from_bytes(l1: usize, l2: usize, bytes: &[u8]) -> Option<Self> {
        if !(6..=31).contains(&l1) || l2 > MAX_BRIDGE_L2 || bytes.len() != Self::byte_len_for(l1, l2) {
            return None;
        }
        let count_bytes_len = bytes.len() - EXT_BYTES;
        let counts = unpack_blinded_counts(BIN_BITS << l2, &bytes[..count_bytes_len])?;
        let mask_eval = Ext5::from_bytes(bytes[count_bytes_len..].try_into().ok()?)?;
        Some(Self { counts, mask_eval })
    }
}

/// The linear form the blinded bridge leaves on the committed bit table and mask.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeClaim {
    /// `r[..l1]`, which fixes `alpha_u`.
    pub r_u: Vec<BinExt>,
    /// `eta^0 .. eta^319`.
    pub eta: Vec<Ext5>,
    /// `rho^(2^i)` for `i < l2`, with `rho = eta^320`: slice `v` is weighted by `rho^v`.
    pub rho_squares: Vec<Ext5>,
    /// All `320 * 2^l2` powers `eta^(320 v + t)`, for checking `mask_eval` against the committed mask.
    pub eta_powers: Vec<Ext5>,
    /// Claimed `sum_{v,t} eta^(320 v + t) m[v][t]` (discharged inside the lattice opening).
    pub mask_eval: Ext5,
    /// `sum_{v,t} eta^(320 v + t) c'[v][t] - 2 * mask_eval == sum_x b(x) W(x)`.
    pub value: Ext5,
}

/// One 64-byte cache-line-aligned `Ext5` LUT entry (5 `Fp61` limbs + 3 zero pad lanes).
/// Fits in a single cache line (zero split loads) and lets AVX2 add limbs `0..4` with one `vpaddq`.
#[repr(align(64))]
#[derive(Clone, Copy)]
struct LutEntry([u64; 8]);

/// 40 byte-lookup tables (`256` entries x `64` bytes = `16 KiB` per byte table).
type ByteLut = Vec<[LutEntry; 256]>;

fn build_byte_lut(eta: &[Ext5]) -> ByteLut {
    debug_assert_eq!(eta.len(), BIN_BITS);
    let mut lut = vec![[LutEntry([0u64; 8]); 256]; 40];
    for b in 0..40 {
        let tbl = &mut lut[b];
        for m in 1usize..256 {
            let lsb = m.trailing_zeros() as usize;
            let prev = tbl[m & (m - 1)].0;
            let w = eta[8 * b + lsb];
            for l in 0..5 {
                let s = Fp::from_canonical(prev[l]).unwrap() + w.0[l];
                tbl[m].0[l] = s.value();
            }
        }
    }
    lut
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn accum_limb_avx2<const TILE: usize>(
    words: &[u64; TILE],
    tables: &[[LutEntry; 256]],
    lacc: &mut [LutEntry; TILE],
) {
    use core::arch::x86_64::*;
    let acc_ptr = lacc.as_mut_ptr() as *mut u64;
    for bi in 0..8 {
        let shift = bi * 8;
        let tbl_ptr = tables[bi].as_ptr() as *const u64;
        for i in 0..TILE {
            let idx = ((words[i] >> shift) & 0xff) as usize;
            unsafe {
                let src = tbl_ptr.add(idx * 8);
                let dst = acc_ptr.add(i * 8);
                let a0 = _mm256_load_si256(dst as *const __m256i);
                let b0 = _mm256_load_si256(src as *const __m256i);
                _mm256_store_si256(dst as *mut __m256i, _mm256_add_epi64(a0, b0));
                *dst.add(4) += *src.add(4);
            }
        }
    }
}

/// Fast canonical reduction for `x <= 40 * (P - 1) < 2^67`:
/// `2^61 = 2^54 - 1 (mod P)` gives `lo + (hi << 54) - hi < 167 * 2^54 < 2 * P`.
#[inline(always)]
fn reduce_40p(x: u128) -> u64 {
    const MASK61: u64 = (1u64 << 61) - 1;
    let lo = (x as u64) & MASK61;
    let hi = (x >> 61) as u64;
    let z = lo + (hi << 54) - hi;
    if z >= P { z - P } else { z }
}

fn has_avx2() -> bool {
    #[cfg(target_arch = "x86_64")]
    return std::arch::is_x86_feature_detected!("avx2");
    #[cfg(not(target_arch = "x86_64"))]
    false
}

/// `sum_t eta^t bit_t(alphas[i])` for every `i`, before reduction (each limb `<= 40 (P - 1)`), the 40 bytes in
/// byte-major passes over the tile.
#[inline(always)]
fn lut_totals<const TILE: usize>(byte_lut: &ByteLut, alphas: &[BinExt; TILE], use_avx2: bool) -> [[u128; 5]; TILE] {
    #[cfg(not(target_arch = "x86_64"))]
    let _ = use_avx2;
    let mut totals = [[0u128; 5]; TILE];

    // Process one 64-bit limb (8 bytes) at a time; `8 * p61 < 2^64` fits in `u64`
    // without overflow, and each 64B-aligned `LutEntry` stays in one cache line.
    for limb in 0..5 {
        let mut lacc = [LutEntry([0u64; 8]); TILE];
        let words: [u64; TILE] = core::array::from_fn(|i| alphas[i].0[limb].0);
        let tables = &byte_lut[8 * limb..8 * limb + 8];
        #[cfg(target_arch = "x86_64")]
        if use_avx2 {
            // SAFETY: AVX2 was detected above.
            unsafe { accum_limb_avx2(&words, tables, &mut lacc) };
        } else {
            for bi in 0..8 {
                let shift = bi * 8;
                let tbl = &tables[bi];
                for i in 0..TILE {
                    let e = &tbl[((words[i] >> shift) & 0xff) as usize].0;
                    let dst = &mut lacc[i].0;
                    dst[0] += e[0];
                    dst[1] += e[1];
                    dst[2] += e[2];
                    dst[3] += e[3];
                    dst[4] += e[4];
                }
            }
        }
        #[cfg(not(target_arch = "x86_64"))]
        for bi in 0..8 {
            let shift = bi * 8;
            let tbl = &tables[bi];
            for i in 0..TILE {
                let e = &tbl[((words[i] >> shift) & 0xff) as usize].0;
                let dst = &mut lacc[i].0;
                dst[0] += e[0];
                dst[1] += e[1];
                dst[2] += e[2];
                dst[3] += e[3];
                dst[4] += e[4];
            }
        }
        for i in 0..TILE {
            let dst = &mut totals[i];
            let src = &lacc[i].0;
            dst[0] += src[0] as u128;
            dst[1] += src[1] as u128;
            dst[2] += src[2] as u128;
            dst[3] += src[3] as u128;
            dst[4] += src[4] as u128;
        }
    }
    totals
}

/// `alpha_u = eq(r, u)` for all `u`, 64 at a time, from two tables of about the square root of their number.
struct Alphas {
    lo: [BinExt; 6],
    mid: Vec<BinExt>,
    hi: Vec<BinExt>,
}

impl Alphas {
    fn new(r: &[BinExt]) -> Self {
        let (lo, rest) = r.split_at(6);
        let (mid, hi) = rest.split_at(rest.len() / 2);
        Self { lo: lo.try_into().unwrap(), mid: bin_eq_table(mid), hi: bin_eq_table(hi) }
    }

    /// `alpha_u` for `u` in `64 word .. 64 word + 64`.
    #[inline]
    fn of_word(&self, word: usize) -> [BinExt; 64] {
        let mut out = [BinExt::ZERO; 64];
        let scale = self.mid[word % self.mid.len()] * self.hi[word / self.mid.len()];
        fill_bin_eq_scaled(&self.lo, scale, &mut out);
        out
    }
}

/// Batched Karatsuba dot product of `8` pairs `(eq[i], val[i])` in `Ext5`, accumulating the 15
/// Karatsuba products in `u128` (`<= 8 * 4 * p^2 < 2^127`) and folding `X^5 = X + 5` + reducing
/// modulo `P` ONCE per 8 elements (8x fewer `reduce128` calls and folds).
#[inline(always)]
fn ext5_dot8(eq: &[Ext5; 8], vals: &[[u64; 5]; 8]) -> Ext5 {
    let mut d = [0u128; 5];
    let mut s = [0u128; 10];
    for i in 0..8 {
        let a = [
            eq[i].0[0].value() as u128,
            eq[i].0[1].value() as u128,
            eq[i].0[2].value() as u128,
            eq[i].0[3].value() as u128,
            eq[i].0[4].value() as u128,
        ];
        let b = [
            vals[i][0] as u128,
            vals[i][1] as u128,
            vals[i][2] as u128,
            vals[i][3] as u128,
            vals[i][4] as u128,
        ];
        d[0] += a[0] * b[0];
        d[1] += a[1] * b[1];
        d[2] += a[2] * b[2];
        d[3] += a[3] * b[3];
        d[4] += a[4] * b[4];
        s[0] += (a[0] + a[1]) * (b[0] + b[1]);
        s[1] += (a[0] + a[2]) * (b[0] + b[2]);
        s[2] += (a[0] + a[3]) * (b[0] + b[3]);
        s[3] += (a[0] + a[4]) * (b[0] + b[4]);
        s[4] += (a[1] + a[2]) * (b[1] + b[2]);
        s[5] += (a[1] + a[3]) * (b[1] + b[3]);
        s[6] += (a[1] + a[4]) * (b[1] + b[4]);
        s[7] += (a[2] + a[3]) * (b[2] + b[3]);
        s[8] += (a[2] + a[4]) * (b[2] + b[4]);
        s[9] += (a[3] + a[4]) * (b[3] + b[4]);
    }
    let k01 = s[0] - d[0] - d[1];
    let k02 = s[1] - d[0] - d[2];
    let k03 = s[2] - d[0] - d[3];
    let k04 = s[3] - d[0] - d[4];
    let k12 = s[4] - d[1] - d[2];
    let k13 = s[5] - d[1] - d[3];
    let k14 = s[6] - d[1] - d[4];
    let k23 = s[7] - d[2] - d[3];
    let k24 = s[8] - d[2] - d[4];
    let k34 = s[9] - d[3] - d[4];

    // Reduce c[0..9] to Fp before folding `X^5 = X + 5` (avoids any u128 overflow on `5 * c[5..9]`).
    let c0 = Fp::from_u128(d[0]);
    let c1 = Fp::from_u128(k01);
    let c2 = Fp::from_u128(k02 + d[1]);
    let c3 = Fp::from_u128(k03 + k12);
    let c4 = Fp::from_u128(k04 + k13 + d[2]);
    let c5 = Fp::from_u128(k14 + k23);
    let c6 = Fp::from_u128(k24 + d[3]);
    let c7 = Fp::from_u128(k34);
    let c8 = Fp::from_u128(d[4]);
    let five = Fp::new(5);
    Ext5([
        c0 + c5 * five,
        c1 + c5 + c6 * five,
        c2 + c6 + c7 * five,
        c3 + c7 + c8 * five,
        c4 + c8,
    ])
}

/// Expand `eq(r_lo, u_lo) * scale` into a stack buffer of length `1 << r_lo.len()` with zero heap allocs.
#[inline]
fn fill_bin_eq_scaled(r_lo: &[BinExt], scale: BinExt, out: &mut [BinExt]) {
    out[0] = scale;
    let mut len = 1usize;
    for &ri in r_lo {
        for j in 0..len {
            let cur = out[j];
            let hi = cur * ri;
            out[j + len] = hi;
            out[j] = cur ^ hi;
        }
        len <<= 1;
    }
}

impl dsig_lattice_pcs::prover::LinearForm for BridgeClaim {
    fn num_weights(&self) -> usize {
        1usize.checked_shl((self.r_u.len() + self.rho_squares.len()) as u32).unwrap_or(0)
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_field(b"dsig-compress/weight-point", &self.r_u);
        tr.absorb_field(b"dsig-compress/weight-eta", &self.eta);
        tr.absorb_field(b"dsig-compress/weight-rho", &self.rho_squares);
    }

    fn weights(&self) -> Vec<Ext5> { self.weights() }
    fn weight_at(&self, z: &[Ext5]) -> Ext5 { self.weight_at(z) }
    fn factored_weights(&self) -> Option<Vec<(Vec<Ext5>, Vec<Ext5>)>> {
        Some(vec![(self.slice_table(), self.slice_weights())])
    }
    /// With one slice the factor `lo` is all of `W`.
    fn weight_blocks(&self) -> Option<WeightBlocks<'_>> {
        self.rho_squares.is_empty().then(|| Box::new(self.fill_slice()) as WeightBlocks<'_>)
    }
}

impl BridgeClaim {
    /// Writes `A(u) = sum_t eta^t bit_t(alpha_u)`, the weights of slice `0`, for a range of `u` in whole words.
    fn fill_slice(&self) -> impl Fn(usize, &mut [Ext5]) + Sync + use<> {
        let (alphas, byte_lut, use_avx2) = (Alphas::new(&self.r_u), build_byte_lut(&self.eta), has_avx2());
        move |at, out| {
            assert!(at.is_multiple_of(64) && out.len().is_multiple_of(64));
            for (i, part) in out.chunks_exact_mut(64).enumerate() {
                let totals = lut_totals(&byte_lut, &alphas.of_word(at / 64 + i), use_avx2);
                for (o, t) in part.iter_mut().zip(&totals) {
                    *o = Ext5(t.map(|x| Fp::from_canonical(reduce_40p(x)).unwrap()));
                }
            }
        }
    }

    fn slice_table(&self) -> Vec<Ext5> {
        fill_weights(1 << self.r_u.len(), &self.fill_slice())
    }

    /// `rho^v` for every slice `v`.
    fn slice_weights(&self) -> Vec<Ext5> {
        let mut out = vec![Ext5::ONE];
        for &sq in &self.rho_squares {
            for k in 0..out.len() {
                out.push(out[k] * sq);
            }
        }
        out
    }

    /// Fast zero-alloc, L1-tiled parallel evaluation of `W~(z)` for
    /// `W(u, v) = rho^v sum_t eta^t bit_t(alpha_u)`:
    /// - Splits `u = (u_lo [7 bits], u_hi [l1 - 7 bits])` so `eq_u` and `alpha_u` are never
    ///   materialized at full `2^l1` size (eliminating 10–40 MiB of DRAM allocation/bandwidth);
    /// - Evaluates the 40 bytes of `alpha_u` in byte-major passes over 128-element stack tiles,
    ///   reduces `<= 40 p` in 3 instructions, and batches `eq_lo[i] * val[i]` 8 at a time via
    ///   unreduced Karatsuba (8x fewer `reduce128` calls and folds).
    pub fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let l1 = self.r_u.len();
        assert_eq!(z.len(), l1 + self.rho_squares.len());
        let byte_lut = build_byte_lut(&self.eta);

        const L_LO: usize = 7;
        const TILE: usize = 1 << L_LO; // 128 elements

        let use_avx2 = has_avx2();

        let a_at = if l1 <= L_LO {
            let eq_u = poly::eq_table(&z[..l1]);
            let alphas = bin_eq_table(&self.r_u);
            let mut sum = Ext5::ZERO;
            for (u, &au) in alphas.iter().enumerate() {
                let mut total = [0u128; 5];
                for limb in 0..5 {
                    let mut w = au.0[limb].0;
                    let mut lacc = [0u64; 5];
                    for bi in 0..8 {
                        let e = &byte_lut[8 * limb + bi][(w & 0xff) as usize].0;
                        for l in 0..5 {
                            lacc[l] += e[l];
                        }
                        w >>= 8;
                    }
                    for l in 0..5 {
                        total[l] += lacc[l] as u128;
                    }
                }
                let val = Ext5(total.map(|x| Fp::from_canonical(reduce122(x)).unwrap()));
                sum += eq_u[u] * val;
            }
            sum
        } else {
            let r_lo = &self.r_u[..L_LO];
            let eq_lo = poly::eq_table(&z[..L_LO]);
            let eq_hi = poly::eq_table(&z[L_LO..l1]);
            let alpha_hi = bin_eq_table(&self.r_u[L_LO..l1]);
            let n_tiles = alpha_hi.len();
            let grain = (n_tiles / (par::threads() * 8)).max(1);

            par::fold_range(
                n_tiles,
                grain,
                || Ext5::ZERO,
                |outer_acc, u_hi| {
                    let mut alphas = [BinExt::ZERO; TILE];
                    fill_bin_eq_scaled(r_lo, alpha_hi[u_hi], &mut alphas);
                    let totals = lut_totals(&byte_lut, &alphas, use_avx2);
                    let mut tile_sum = Ext5::ZERO;
                    for blk in (0..TILE).step_by(8) {
                        let vals: [[u64; 5]; 8] = core::array::from_fn(|k| {
                            let t = &totals[blk + k];
                            [
                                reduce_40p(t[0]),
                                reduce_40p(t[1]),
                                reduce_40p(t[2]),
                                reduce_40p(t[3]),
                                reduce_40p(t[4]),
                            ]
                        });
                        let eq8: &[Ext5; 8] = eq_lo[blk..blk + 8].try_into().unwrap();
                        tile_sum += ext5_dot8(eq8, &vals);
                    }
                    outer_acc + eq_hi[u_hi] * tile_sum
                },
                |a, b| a + b,
            )
        };

        z[l1..]
            .iter()
            .zip(&self.rho_squares)
            .fold(a_at, |acc, (&zi, &sq)| acc * (Ext5::ONE - zi + zi * sq))
    }

    /// The weight table `W` on the hypercube (index `u + 2^l1 v`), for the prover's opening.
    pub fn weights(&self) -> Vec<Ext5> {
        let l1 = self.r_u.len();
        let a = self.slice_table();
        let rho_v = self.slice_weights();
        let mask = (1usize << l1) - 1;
        par::map_range(a.len() * rho_v.len(), 1 << 12, |x| a[x & mask] * rho_v[x >> l1])
    }
}

/// `#{u : b(u, v) = 1 and bit t of alpha_u is 1}` at `BIN_BITS * v + t`, for all `2^l2` slices `v`: bit-sliced counters, one
/// carry-save add of the 320-bit `alpha_u` per set bit. The words of all slices at one `u` are read together, so that
/// each `alpha_u` is made once.
fn slice_counts(words: &[u64], r_u: &[BinExt], l2: usize) -> Vec<u32> {
    const CHUNK: usize = 1 << 12;
    let alphas = Alphas::new(r_u);
    let slice_words = words.len() >> l2;
    let chunk = slice_words.min(CHUNK);
    let depth = (64 * chunk).trailing_zeros() as usize + 1;
    par::fold_range(
        slice_words / chunk,
        1,
        || vec![0u32; BIN_BITS << l2],
        |mut counts, c| {
            let mut planes = vec![[0u64; 5]; depth << l2];
            for w in c * chunk..(c + 1) * chunk {
                let alpha = alphas.of_word(w);
                for (v, planes) in planes.chunks_exact_mut(depth).enumerate() {
                    let mut rest = words[v * slice_words + w];
                    while rest != 0 {
                        let k = rest.trailing_zeros() as usize;
                        rest &= rest - 1;
                        let mut carry = alpha[k].0.map(|g| g.0);
                        for plane in planes.iter_mut() {
                            let mut any = 0u64;
                            for (p, c) in plane.iter_mut().zip(carry.iter_mut()) {
                                let next = *p & *c;
                                *p ^= *c;
                                *c = next;
                                any |= next;
                            }
                            if any == 0 {
                                break;
                            }
                        }
                    }
                }
            }
            for (counts, planes) in counts.chunks_exact_mut(BIN_BITS).zip(planes.chunks_exact(depth)) {
                for (p, plane) in planes.iter().enumerate() {
                    for (k, &word) in plane.iter().enumerate() {
                        let mut rest = word;
                        while rest != 0 {
                            counts[64 * k + rest.trailing_zeros() as usize] += 1 << p;
                            rest &= rest - 1;
                        }
                    }
                }
            }
            counts
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(a, b)| *a += b);
            a
        },
    )
}

/// Absorb the blinded counts, draw `eta`, absorb `mask_eval`, and form the linear-form claim.
fn derive_claim(
    r: &[BinExt],
    l1: usize,
    counts: &[i64],
    mask_eval_fn: impl FnOnce(&[Ext5]) -> Ext5,
    t: &mut BinTranscript,
) -> (Ext5, BridgeClaim) {
    let l2 = r.len() - l1;
    t.absorb_words(b"dsig-compress/bridge-blinded", &[l1 as u64, l2 as u64]);
    // The blinded counts are packed at `BLINDED_COUNT_BITS` bits each, not whole words.
    t.absorb_header(b"dsig-compress/bridge-counts", &pack_blinded_counts(counts));
    let eta = powers_ext(t.challenge::<Ext5>(), BIN_BITS);
    let rho = eta[BIN_BITS - 1] * eta[1];
    let rho_squares: Vec<Ext5> = core::iter::successors(Some(rho), |s| Some(*s * *s)).take(l2).collect();

    let mut slice_w = vec![Ext5::ONE];
    for &sq in &rho_squares {
        for k in 0..slice_w.len() {
            slice_w.push(slice_w[k] * sq);
        }
    }
    let mut eta_powers = Vec::with_capacity(BIN_BITS << l2);
    for &sw in &slice_w {
        for &ep in &eta {
            eta_powers.push(sw * ep);
        }
    }

    let mask_eval = mask_eval_fn(&eta_powers);
    t.absorb_field(b"dsig-compress/bridge-mask-eval", &[mask_eval]);

    let blinded_eval: Ext5 = counts
        .iter()
        .zip(&eta_powers)
        .map(|(&c, &p)| p.mul_base(fp_from_signed(c)))
        .sum();
    let value = blinded_eval - mask_eval.mul_base(Fp::TWO);

    let claim = BridgeClaim {
        r_u: r[..l1].to_vec(),
        eta,
        rho_squares,
        eta_powers,
        mask_eval,
        value,
    };
    (mask_eval, claim)
}

/// Prove the blinded bridge with caller-provided masks (`masks.len() == 320 << (n - l1)`, already
/// committed inside `root` by [`crate::wrap::prove_wrapped`]).
pub fn prove_bridge_with_masks(
    words: &[u64],
    r: &[BinExt],
    l1: usize,
    masks: &[i64],
    t: &mut BinTranscript,
) -> Result<(BridgeProof, BridgeClaim), BridgeError> {
    let n = r.len();
    let l2 = check_split(n, l1)?;
    if words.len() != 1usize << (n - 6) || masks.len() != BIN_BITS << l2 {
        return Err(BridgeError::Shape);
    }
    if masks.iter().any(|&m| !(-BRIDGE_MASK_MAX..=BRIDGE_MASK_MAX).contains(&m)) {
        return Err(BridgeError::CountRange);
    }
    let raw_counts = slice_counts(words, &r[..l1], l2);
    let counts: Vec<i64> = raw_counts
        .iter()
        .zip(masks)
        .map(|(&c, &m)| c as i64 + 2 * m)
        .collect();
    let (mask_eval, claim) = derive_claim(
        r,
        l1,
        &counts,
        |eta_pows| {
            masks
                .iter()
                .zip(eta_pows)
                .map(|(&m, &ep)| ep.mul_base(fp_from_signed(m)))
                .sum()
        },
        t,
    );
    Ok((BridgeProof { counts, mask_eval }, claim))
}

/// Prove the blinded bridge using fresh OS CSPRNG masks (`XofRng::from_os()`).
pub fn prove_bridge(
    words: &[u64],
    r: &[BinExt],
    l1: usize,
    t: &mut BinTranscript,
) -> Result<(BridgeProof, BridgeClaim), BridgeError> {
    let l2 = check_split(r.len(), l1)?;
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    let masks = sample_bridge_masks(l2, &mut rng);
    prove_bridge_with_masks(words, r, l1, &masks, t)
}

/// Verify the blinded bridge for the claim `b~(r) = value`. On success the caller must still prove,
/// on the commitment of `(b, masks)`, that `b` is a bit vector, `sum_x b(x) W(x) = claim.value`,
/// and `sum_idx claim.eta_powers[idx] * masks[idx] = claim.mask_eval` with bounded integer masks.
pub fn verify_bridge(
    r: &[BinExt],
    value: BinExt,
    l1: usize,
    proof: &BridgeProof,
    t: &mut BinTranscript,
) -> Result<BridgeClaim, BridgeError> {
    let l2 = check_split(r.len(), l1)?;
    if proof.counts.len() != BIN_BITS << l2 {
        return Err(BridgeError::Shape);
    }
    let lo = -2 * BRIDGE_MASK_MAX;
    let hi = (1i64 << l1) + 2 * BRIDGE_MASK_MAX;
    if proof.counts.iter().any(|&c| !(lo..=hi).contains(&c)) {
        return Err(BridgeError::CountRange);
    }
    let betas = bin_eq_table(&r[l1..]);
    let mut acc = BinExt::ZERO;
    for (row, &beta) in proof.counts.chunks_exact(BIN_BITS).zip(&betas) {
        let mut s = [0u64; 5];
        for (tbit, &c) in row.iter().enumerate() {
            s[tbit >> 6] |= ((c & 1) as u64) << (tbit & 63);
        }
        acc ^= beta * BinExt(s.map(GF2_64));
    }
    if acc != value {
        return Err(BridgeError::Parity);
    }
    let (_, claim) = derive_claim(r, l1, &proof.counts, |_| proof.mask_eval, t);
    Ok(claim)
}

#[cfg(test)]
mod tests {
    use dsig_binfield::poly::mle_eval_bits;

    use super::*;

    fn table(n: usize, seed: u64) -> Vec<u64> {
        let mut x = seed | 1;
        (0..1usize << (n - 6))
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            })
            .collect()
    }

    fn bit(words: &[u64], i: usize) -> bool {
        (words[i >> 6] >> (i & 63)) & 1 == 1
    }

    fn form(words: &[u64], weights: &[Ext5]) -> Ext5 {
        (0..weights.len()).filter(|&x| bit(words, x)).map(|x| weights[x]).sum()
    }

    #[test]
    fn blinded_counts_preserve_parities_and_match_fast_weight_at() {
        for (n, l1) in [(10usize, 6usize), (12, 8), (13, 13), (14, 9)] {
            let words = table(n, 5 + n as u64);
            let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
            let value = mle_eval_bits(&words, &r);
            let (proof1, claim1) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();
            let (proof2, _) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();

            // Fresh OS randomness blinds raw counts while preserving every parity bit!
            assert_ne!(proof1.counts, proof2.counts, "blinded counts must be freshly randomized");
            let alphas = bin_eq_table(&r[..l1]);
            for v in [0, (1usize << (n - l1)) - 1] {
                for tbit in [0, 63, 64, 200, 319] {
                    let direct = (0..1usize << l1)
                        .filter(|&u| bit(&words, u + (v << l1)) && alphas[u].bit(tbit) == 1)
                        .count();
                    assert_eq!((proof1.counts[BIN_BITS * v + tbit] & 1) as usize, direct & 1);
                    assert_eq!((proof2.counts[BIN_BITS * v + tbit] & 1) as usize, direct & 1);
                }
            }
            let got = verify_bridge(&r, value, l1, &proof1, &mut BinTranscript::new(b"bridge-test")).unwrap();
            assert_eq!(got, claim1);

            let weights = claim1.weights();
            assert_eq!(form(&words, &weights), claim1.value);
            let direct = dsig_ring_switch::tables::alpha_combined_table(&claim1.r_u, &claim1.eta);
            assert_eq!(weights[..1 << l1], direct);
            let mut tz = BinTranscript::new(b"bridge-test/z");
            let z: Vec<Ext5> = (0..n).map(|_| tz.challenge::<Ext5>()).collect();
            assert_eq!(claim1.weight_at(&z), poly::mle_eval(&weights, &z));

            let bytes = proof1.to_bytes(l1);
            assert_eq!(bytes.len(), BridgeProof::byte_len_for(l1, n - l1));
            assert_eq!(BridgeProof::from_bytes(l1, n - l1, &bytes).unwrap(), proof1);
            assert!(BridgeProof::from_bytes(l1, n - l1, &bytes[..bytes.len() - 1]).is_none());
        }
    }

    #[test]
    fn regression_a_false_binary_claim_fails_the_parity_check() {
        let (n, l1) = (12, 8);
        let words = table(n, 21);
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
        let value = mle_eval_bits(&words, &r);
        let (proof, _) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();
        let verify = |value: BinExt, proof: &BridgeProof| {
            verify_bridge(&r, value, l1, proof, &mut BinTranscript::new(b"bridge-test"))
        };
        assert_eq!(verify(value ^ BinExt::ONE, &proof), Err(BridgeError::Parity));
        let mut high = proof.clone();
        high.counts[7] = (1i64 << l1) + 2 * BRIDGE_MASK_MAX + 1;
        assert_eq!(verify(value, &high), Err(BridgeError::CountRange));
        let mut low = proof.clone();
        low.counts[7] = -2 * BRIDGE_MASK_MAX - 1;
        assert_eq!(verify(value, &low), Err(BridgeError::CountRange));
        let mut short = proof.clone();
        short.counts.pop();
        assert_eq!(verify(value, &short), Err(BridgeError::Shape));
        assert_eq!(
            verify_bridge(&r, value, 5, &proof, &mut BinTranscript::new(b"bridge-test")),
            Err(BridgeError::Shape)
        );
    }

    #[test]
    fn regression_an_oversized_split_is_refused_before_any_allocation() {
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(67);
        let empty = BridgeProof { counts: Vec::new(), mask_eval: Ext5::ZERO };
        assert_eq!((BIN_BITS as u64) << 61, 0);
        assert_eq!(
            verify_bridge(&r, BinExt::ZERO, 6, &empty, &mut BinTranscript::new(b"bridge-test")),
            Err(BridgeError::Shape)
        );
        assert_eq!(check_split(6 + MAX_BRIDGE_L2, 6), Ok(MAX_BRIDGE_L2));
        assert_eq!(check_split(7 + MAX_BRIDGE_L2, 6), Err(BridgeError::Shape));
        assert!(BridgeProof::from_bytes(6, MAX_BRIDGE_L2 + 1, &[]).is_none());
    }

    #[test]
    fn regression_counts_with_honest_parities_but_wrong_values_break_the_linear_form() {
        let (n, l1) = (12, 8);
        let words = table(n, 22);
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
        let value = mle_eval_bits(&words, &r);
        let (proof, _) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();
        let mut forged = proof.clone();
        let max_c = (1i64 << l1) + 2 * BRIDGE_MASK_MAX;
        let slot = forged.counts.iter().position(|&c| c + 2 <= max_c).unwrap();
        forged.counts[slot] += 2;
        let claim = verify_bridge(&r, value, l1, &forged, &mut BinTranscript::new(b"bridge-test")).unwrap();
        assert_ne!(form(&words, &claim.weights()), claim.value);

        let flip_bit = 3;
        let mut wrong = value;
        wrong.0[0].0 ^= 1 << flip_bit;
        let mut forged = proof.clone();
        let betas = bin_eq_table(&r[l1..]);
        let mut e = BinExt::ZERO;
        e.0[0].0 = 1 << flip_bit;
        let delta = e * dsig_field::Field::inverse(betas[0]);
        for tbit in 0..BIN_BITS {
            if delta.bit(tbit) == 1 {
                let c = &mut forged.counts[tbit];
                *c = if *c < max_c { *c + 1 } else { *c - 1 };
            }
        }
        let claim = verify_bridge(&r, wrong, l1, &forged, &mut BinTranscript::new(b"bridge-test")).unwrap();
        assert_ne!(form(&words, &claim.weights()), claim.value);
    }
}
