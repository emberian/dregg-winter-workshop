//! `FastBool` (`ePrint 2026/3264`) 5-layer ternary matrix-chain projection over `Fp61` & `Ext5`.
//!
//! For any committed vector `w in Fp61^N` (`N = 2^m`, `12 <= m <= 30`), `FastBool` samples
//! `g = 4` independent 5-layer ternary chains `T_j(·, a) = A_{j,5}(a_5) ··· A_{j,1}(a_1)` with
//! widths `(c_1, c_2, c_3, c_4, c_5) = (43, 43, 43, 43, 40)` (`160` outputs total), where every
//! matrix entry is i.i.d. `{-1, 0, +1}` with probabilities `(1/4, 1/2, 1/4)`.
//!
//! * **Norm certification (`ePrint 2026/3264`, Theorem 3.2)**: if `||ctr_p(w)||_2^2 >= Q_0`, all
//!   4 chains satisfy `||y_j||_2^2 <= C` with probability at most `2^-136` per attempt (`<= 2^-134`
//!   across `FASTBOOL_MAX_RETRIES = 4` attempts; honest bit/ternary vectors with `||w||_2^2 <= N`
//!   fail with probability `<= 2^-40` per attempt, `<= 2^-160` across 4 attempts).
//! * **Booleanity integer lift (`ePrint 2026/3264`, Theorem 2.1)**: since `Q_0 + sqrt(N Q_0) < P`
//!   (`P = 2^61 - 2^54 + 1`) for every certified `12 <= m <= 30`, `||w||_2^2 < Q_0` together with
//!   the unweighted identity `sum_x w(x)(w(x) - 1) = 0 (mod P)` forces `w in {0, 1}^N`, dropping
//!   `eq(tau, x)` completely and reducing the opening sumcheck from degree 3 to degree 2.
//! * **Exact modular zero-check (`Lemma 3.3`)**: for ANY nonzero vector `g in Fp61^N` (such as
//!   `g(x) = w(x)(w(x)^2 - 1)` for `ColumnKind::Ternary`), each chain collapses `g` to `0 mod P`
//!   with probability at most `sum_i 2^{-c_i} = 4 * 2^{-43} + 2^{-40} = 3 * 2^{-41}`, so all 4
//!   independent chains vanish with probability at most `(3 * 2^{-41})^4 = 81 / 2^{164} < 2^{-157.6} < 2^{-136}`.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, reduce122};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{SeedExpansion, WordChannel, keccak256_block};

use crate::ring71::centered_fp;

/// Number of layers in each ternary projection chain.
pub const FASTBOOL_LAYERS: usize = 5;
/// Number of independent chains stacked in `T`.
pub const FASTBOOL_CHAINS: usize = 4;
/// Output widths `(c_1, c_2, c_3, c_4, c_5)` of every chain (`ePrint 2026/3264` §3.4 Table 1).
pub const FASTBOOL_WIDTHS: [usize; FASTBOOL_LAYERS] = [43, 43, 43, 43, 40];
/// Total projected output entries (`g * c_5 = 4 * 40 = 160`).
pub const FASTBOOL_OUT_LEN: usize = FASTBOOL_CHAINS * FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];
/// Maximum retry counter (`0..4`): completeness failure `<= 2^-160`, soundness `<= 4 * 2^-136 = 2^-134`.
pub const FASTBOOL_MAX_RETRIES: u8 = 4;
/// Wire size in bytes of [`FastBoolProjectionProof`]: `1` retry byte + `160 * 4` signed `i32` outputs.
pub const FASTBOOL_PROJ_WIRE_BYTES: usize = 1 + FASTBOOL_OUT_LEN * 4;

/// Exact certified tail threshold `theta = 114569963854888960 / 2^45 ≈ 3256.278` (`ePrint 2026/3264` §3.3).
pub const FASTBOOL_THETA_NUM: u128 = 114_569_963_854_888_960;
pub const FASTBOOL_THETA_SHIFT: u32 = 45;

/// Certified 5-layer ternary projection schedule for `N = 2^num_vars` (`ePrint 2026/3264` Table 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastBoolParams {
    pub num_vars: usize,
    /// Radix exponents `(e_1, ..., e_5)` summing to `num_vars`, with `e_1 >= 6` (word-aligned).
    pub exps: [usize; FASTBOOL_LAYERS],
    /// Exact per-chain squared Euclidean norm cap `C` (`||y_j||_2^2 <= C`, `C < 2^62`).
    pub cap_sq: u128,
    /// Certified preimage squared-norm threshold `Q_0 = ceil((C + 1) / theta)`.
    pub q0: u128,
}

/// Certified Table 1 schedules (`20 <= m <= 30`) and exact width-matched extensions (`12 <= m <= 19`).
const CERTIFIED_SCHEDULES: &[(usize, [usize; FASTBOOL_LAYERS], u128, u128)] = &[
    (12, [6, 2, 2, 1, 1], 436_676_850_549, 134_103_218),
    (13, [6, 2, 2, 2, 1], 873_353_701_097, 268_206_436),
    (14, [6, 2, 2, 2, 2], 1_746_707_402_194, 536_412_871),
    (15, [6, 3, 2, 2, 2], 3_493_414_804_387, 1_072_825_741),
    (16, [7, 3, 2, 2, 2], 6_986_829_608_774, 2_145_651_482),
    (17, [8, 3, 2, 2, 2], 13_973_659_217_547, 4_291_302_963),
    (18, [9, 3, 2, 2, 2], 27_947_318_435_094, 8_582_605_926),
    (19, [9, 3, 3, 2, 2], 55_894_636_870_188, 17_165_211_852),
    (20, [10, 3, 3, 2, 2], 111_789_273_740_375, 34_330_423_704),
    (21, [11, 3, 3, 2, 2], 223_578_547_480_749, 68_660_847_407),
    (22, [11, 3, 3, 2, 3], 447_157_094_961_498, 137_321_694_814),
    (23, [12, 3, 3, 2, 3], 894_314_189_922_996, 274_643_389_628),
    (24, [12, 4, 3, 2, 3], 1_788_628_379_845_992, 549_286_779_255),
    (25, [13, 4, 3, 2, 3], 3_577_256_759_691_983, 1_098_573_558_509),
    (26, [13, 4, 3, 3, 3], 7_154_513_519_383_966, 2_197_147_117_018),
    (27, [14, 4, 3, 3, 3], 14_309_027_038_767_932, 4_394_294_234_036),
    (28, [14, 5, 3, 3, 3], 28_618_054_077_535_863, 8_788_588_468_071),
    (29, [15, 5, 3, 3, 3], 57_236_108_155_071_725, 17_577_176_936_142),
    (30, [15, 5, 4, 3, 3], 114_472_216_310_143_449, 35_154_353_872_283),
];

impl FastBoolParams {
    /// Look up the certified 5-layer schedule for `12 <= num_vars <= 30`.
    pub const fn for_num_vars(num_vars: usize) -> Option<Self> {
        let mut i = 0;
        while i < CERTIFIED_SCHEDULES.len() {
            let (m, exps, cap_sq, q0) = CERTIFIED_SCHEDULES[i];
            if m == num_vars {
                return Some(Self { num_vars, exps, cap_sq, q0 });
            }
            i += 1;
        }
        None
    }

    #[inline]
    pub const fn radices(&self) -> [usize; FASTBOOL_LAYERS] {
        [
            1usize << self.exps[0],
            1usize << self.exps[1],
            1usize << self.exps[2],
            1usize << self.exps[3],
            1usize << self.exps[4],
        ]
    }

    #[inline]
    pub const fn num_scalars(&self) -> usize {
        1usize << self.num_vars
    }

    /// Number of top address bits outside the first core `a_1` (`e_2 + e_3 + e_4 + e_5`).
    #[inline]
    pub const fn upper_vars(&self) -> usize {
        self.num_vars - self.exps[0]
    }

    /// Exact verification of Theorem 3.2 `theta`-linkage (`q0 * FASTBOOL_THETA_NUM >= (cap_sq + 1) * 2^45`),
    /// Definition 3.1 conditions `(7)` (no wraparound mod `P`), Theorem 2.1 (`Q_0 + sqrt(N Q_0) < P`),
    /// and `C < 2^62` (all valid outputs fit in `i32`).
    pub const fn check_prime_bounds(&self, prime: u64) -> bool {
        let q = prime as u128;
        let half_q = (q - 1) / 2;
        if self.cap_sq >= (1u128 << 62) {
            return false;
        }
        // Theorem 3.2 linkage: Q_0 >= (C + 1) / theta  <=>  Q_0 * theta_num >= (C + 1) * 2^45.
        let Some(lhs_theta) = self.q0.checked_mul(FASTBOOL_THETA_NUM) else {
            return false;
        };
        let Some(rhs_theta) = (self.cap_sq + 1).checked_shl(FASTBOOL_THETA_SHIFT) else {
            return false;
        };
        if lhs_theta < rhs_theta {
            return false;
        }
        // Lift condition: Q_0 + sqrt(N * Q_0) < q  <=>  Q_0 < q && (q - Q_0)^2 > N * Q_0.
        if self.q0 >= q {
            return false;
        }
        let gap = q - self.q0;
        let Some(gap_sq) = gap.checked_mul(gap) else {
            return false;
        };
        let Some(nq0) = (1u128 << self.num_vars).checked_mul(self.q0) else {
            return false;
        };
        if gap_sq <= nq0 {
            return false;
        }
        // Fan-in no-wraparound condition (7): f_i * (tau_{i-1} - 1) <= (q - 1) / 2.
        let sqrt_c = self.cap_sq.isqrt();
        let ds = self.radices();
        let mut i = 0;
        while i < FASTBOOL_LAYERS {
            let tau_prev_minus_1 = (1u128 << (FASTBOOL_LAYERS - i)) * sqrt_c;
            let fan_in = if i == 0 { ds[0] as u128 } else { (FASTBOOL_WIDTHS[i - 1] * ds[i]) as u128 };
            let Some(prod) = fan_in.checked_mul(tau_prev_minus_1) else {
                return false;
            };
            if prod > half_q {
                return false;
            }
            i += 1;
        }
        true
    }
}

/// Wire message of the `FastBool` 5-layer ternary projection (`641` bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FastBoolProjectionProof {
    /// Deterministic retry counter in `0..FASTBOOL_MAX_RETRIES` absorbed before sampling `T`.
    pub retry: u8,
    /// Revealed projected vector `y = T w` (`4` chains × `40` signed `i32` entries).
    pub y: [i32; FASTBOOL_OUT_LEN],
}

impl FastBoolProjectionProof {
    pub const WIRE_BYTES: usize = FASTBOOL_PROJ_WIRE_BYTES;

    /// Check `retry < FASTBOOL_MAX_RETRIES` and `||y_j||_2^2 <= params.cap_sq` for all 4 chains.
    pub fn check_norm_bounds(&self, params: &FastBoolParams) -> bool {
        if self.retry >= FASTBOOL_MAX_RETRIES {
            return false;
        }
        let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];
        for j in 0..FASTBOOL_CHAINS {
            let mut sq = 0u128;
            for u in 0..c_last {
                let v = self.y[j * c_last + u] as i64;
                sq += (v * v) as u128;
            }
            if sq > params.cap_sq {
                return false;
            }
        }
        true
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.push(self.retry);
        for &v in &self.y {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::WIRE_BYTES {
            return None;
        }
        let retry = bytes[0];
        if retry >= FASTBOOL_MAX_RETRIES {
            return None;
        }
        let mut y = [0i32; FASTBOOL_OUT_LEN];
        for (i, chunk) in bytes[1..].chunks_exact(4).enumerate() {
            y[i] = i32::from_le_bytes(chunk.try_into().ok()?);
        }
        Some(Self { retry, y })
    }

    pub fn absorb_outputs<T: WordChannel>(&self, tr: &mut T) {
        let mut words = [0u64; FASTBOOL_OUT_LEN / 2];
        for i in 0..words.len() {
            let lo = self.y[2 * i] as u32 as u64;
            let hi = self.y[2 * i + 1] as u32 as u64;
            words[i] = lo | (hi << 32);
        }
        tr.absorb_words(b"fastbool/y", &words);
    }

    /// Inner product `<lambda, y>` in `Ext5`.
    pub fn dot_lambda(&self, lambda: &[Ext5; FASTBOOL_OUT_LEN]) -> Ext5 {
        let mut acc = Ext5::ZERO;
        for i in 0..FASTBOOL_OUT_LEN {
            let v = self.y[i];
            if v > 0 {
                acc += lambda[i].mul_base(Fp::new(v as u64));
            } else if v < 0 {
                acc -= lambda[i].mul_base(Fp::new(v.unsigned_abs() as u64));
            }
        }
        acc
    }
}

/// Derive a chain/layer-specific 32-byte XOF seed from `proj_seed`.
#[inline]
fn core_seed(proj_seed: &[u8; 32], chain: usize, layer: usize) -> [u8; 32] {
    let mut s = *proj_seed;
    s[0] ^= ((chain as u8) << 4) | (layer as u8);
    s[1] = s[1].wrapping_add(0x9e).wrapping_add((chain * 7 + layer) as u8);
    s[31] ^= 0xA5 ^ ((layer as u8) << 3) ^ (chain as u8);
    s
}

/// Draw 64 i.i.d. ternary entries `(-1, 0, +1)` with exact probabilities `(1/4, 1/2, 1/4)`
/// as bitmasks `(nz, neg)` with `neg & !nz == 0`.
#[inline(always)]
fn sample_ternary_word(rng: &mut XofRng) -> (u64, u64) {
    let r0 = rng.next_u64();
    let r1 = rng.next_u64();
    (r0, r0 & r1)
}

/// Column `k` of the core `(chain, layer)` under [`SeedExpansion::Keccak256`]: one half of
/// `keccak256(proj_seed || (chain << 40 | layer << 32 | k >> 1))` read big-endian, the high half for
/// even `k`. Row `u` takes bits `2u` (nonzero) and `2u + 1` (negative when nonzero), so every entry
/// is `-1, 0, +1` with probabilities `(1/4, 1/2, 1/4)` as under [`sample_ternary_word`], and an EVM
/// verifier reads the `<= 43` rows of a column as the bytes of one word.
#[inline]
pub fn keccak_column(proj_seed: &[u8; 32], chain: usize, layer: usize, k: usize) -> u128 {
    let index = ((chain as u64) << 40) | ((layer as u64) << 32) | ((k as u64) >> 1);
    let block = keccak256_block(proj_seed, index);
    let half: [u8; 16] = if k % 2 == 0 { block[..16].try_into().unwrap() } else { block[16..].try_into().unwrap() };
    u128::from_be_bytes(half)
}

/// The entry of row `u` in a [`keccak_column`].
#[inline(always)]
fn column_entry(col: u128, u: usize) -> i8 {
    match (col >> (2 * u)) & 3 {
        1 => 1,
        3 => -1,
        _ => 0,
    }
}

/// Layer-1 ternary core for one chain: `c_1 = 43` rows of `d_1 / 64` packed `u64` `(nz, neg)` words.
#[derive(Clone, Debug)]
pub struct Layer1Core {
    pub d1_words: usize,
    /// `nz[u * d1_words + w]` marks nonzero positions of row `u`.
    pub nz: Vec<u64>,
    /// `neg[u * d1_words + w]` marks `-1` positions of row `u` (`neg ⊆ nz`).
    pub neg: Vec<u64>,
    /// Precomputed `popcount(neg[u])` for each row `u < 43`.
    pub neg_pop: [i32; 43],
    /// Whether every row's positive and negative counts both fit in `i16` (`<= i16::MAX`).
    pub fits_i16: bool,
}

impl Layer1Core {
    pub fn sample(proj_seed: &[u8; 32], chain: usize, d1: usize, expansion: SeedExpansion) -> Self {
        debug_assert!(d1 >= 64 && d1.is_multiple_of(64));
        let d1_words = d1 / 64;
        let c1 = FASTBOOL_WIDTHS[0];
        let mut nz = vec![0u64; c1 * d1_words];
        let mut neg = vec![0u64; c1 * d1_words];
        match expansion {
            SeedExpansion::TurboShake => {
                let mut rng = XofRng::from_seed(core_seed(proj_seed, chain, 0));
                for u in 0..c1 {
                    for w in 0..d1_words {
                        let (m_nz, m_neg) = sample_ternary_word(&mut rng);
                        nz[u * d1_words + w] = m_nz;
                        neg[u * d1_words + w] = m_neg;
                    }
                }
            }
            SeedExpansion::Keccak256 => {
                for a1 in 0..d1 {
                    let col = keccak_column(proj_seed, chain, 0, a1);
                    let (w, bit) = (a1 / 64, 1u64 << (a1 % 64));
                    for u in 0..c1 {
                        match column_entry(col, u) {
                            1 => nz[u * d1_words + w] |= bit,
                            -1 => {
                                nz[u * d1_words + w] |= bit;
                                neg[u * d1_words + w] |= bit;
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        let mut neg_pop = [0i32; 43];
        let mut fits_i16 = true;
        for u in 0..c1 {
            let row = u * d1_words..(u + 1) * d1_words;
            let np: u32 = neg[row.clone()].iter().map(|m| m.count_ones()).sum();
            let pp: u32 = nz[row.clone()].iter().zip(&neg[row]).map(|(a, b)| (a & !b).count_ones()).sum();
            neg_pop[u] = np as i32;
            if np > i16::MAX as u32 || pp > i16::MAX as u32 {
                fits_i16 = false;
            }
        }
        Self { d1_words, nz, neg, neg_pop, fits_i16 }
    }

    /// Extract ternary entry `A_1(u, 0, a_1) in {-1, 0, +1}`.
    #[inline(always)]
    pub fn entry(&self, u: usize, a1: usize) -> i8 {
        let idx = u * self.d1_words + (a1 >> 6);
        let b = a1 & 63;
        let is_nz = ((self.nz[idx] >> b) & 1) as i8;
        let is_neg = ((self.neg[idx] >> b) & 1) as i8;
        is_nz - (is_neg << 1)
    }

    /// Contract `sum_{u < 43} omega[u] * A_1(u, 0, a_1)` into `out[0..d1]` using 4-row 256-entry
    /// precomputed `Ext5` LUTs (`0` multiplications!).
    pub fn contract_rows_add(&self, omega: &[Ext5], out: &mut [[u128; 5]]) {
        let c1 = FASTBOOL_WIDTHS[0];
        debug_assert_eq!(omega.len(), c1);
        let d1_words = self.d1_words;
        debug_assert_eq!(out.len(), d1_words * 64);

        // Process 4 rows at a time via 4-trit (`8`-bit) LUT of size 256 (0 muls, 4x fewer adds).
        // Each 2-bit pair `(nz_bit, neg_bit)` maps: `00 -> 0, 01 -> 0, 10 -> +w, 11 -> -w`.
        let mut u = 0usize;
        while u + 4 <= c1 {
            let lut = build_4row_lut([omega[u], omega[u + 1], omega[u + 2], omega[u + 3]]);
            let r0 = u * d1_words;
            let r1 = (u + 1) * d1_words;
            let r2 = (u + 2) * d1_words;
            let r3 = (u + 3) * d1_words;
            for w in 0..d1_words {
                let (nz0, ng0) = (self.nz[r0 + w], self.neg[r0 + w]);
                let (nz1, ng1) = (self.nz[r1 + w], self.neg[r1 + w]);
                let (nz2, ng2) = (self.nz[r2 + w], self.neg[r2 + w]);
                let (nz3, ng3) = (self.nz[r3 + w], self.neg[r3 + w]);
                let base = w * 64;
                for b in 0..64 {
                    let k = (((nz0 >> b) & 1)
                        | (((ng0 >> b) & 1) << 1)
                        | (((nz1 >> b) & 1) << 2)
                        | (((ng1 >> b) & 1) << 3)
                        | (((nz2 >> b) & 1) << 4)
                        | (((ng2 >> b) & 1) << 5)
                        | (((nz3 >> b) & 1) << 6)
                        | (((ng3 >> b) & 1) << 7)) as usize;
                    let e = &lut[k];
                    let dst = &mut out[base + b];
                    dst[0] += e[0] as u128;
                    dst[1] += e[1] as u128;
                    dst[2] += e[2] as u128;
                    dst[3] += e[3] as u128;
                    dst[4] += e[4] as u128;
                }
            }
            u += 4;
        }
        // Tail rows (`43 % 4 == 3` -> one 3-row LUT of size 64).
        if u < c1 {
            let mut ws = [Ext5::ZERO; 4];
            let rem = c1 - u;
            ws[..rem].copy_from_slice(&omega[u..c1]);
            let lut = build_4row_lut(ws);
            let r0 = u * d1_words;
            let r1 = if rem > 1 { (u + 1) * d1_words } else { r0 };
            let r2 = if rem > 2 { (u + 2) * d1_words } else { r0 };
            for w in 0..d1_words {
                let (nz0, ng0) = (self.nz[r0 + w], self.neg[r0 + w]);
                let (nz1, ng1) = if rem > 1 { (self.nz[r1 + w], self.neg[r1 + w]) } else { (0, 0) };
                let (nz2, ng2) = if rem > 2 { (self.nz[r2 + w], self.neg[r2 + w]) } else { (0, 0) };
                let base = w * 64;
                for b in 0..64 {
                    let k = (((nz0 >> b) & 1)
                        | (((ng0 >> b) & 1) << 1)
                        | (((nz1 >> b) & 1) << 2)
                        | (((ng1 >> b) & 1) << 3)
                        | (((nz2 >> b) & 1) << 4)
                        | (((ng2 >> b) & 1) << 5)) as usize;
                    let e = &lut[k];
                    let dst = &mut out[base + b];
                    dst[0] += e[0] as u128;
                    dst[1] += e[1] as u128;
                    dst[2] += e[2] as u128;
                    dst[3] += e[3] as u128;
                    dst[4] += e[4] as u128;
                }
            }
        }
    }
}

/// Build a 256-entry `Ext5` LUT for 4 rows `(w0, w1, w2, w3)` where each 2-bit slice
/// `(nz, neg)` represents `00 -> 0, 01 -> 0, 10 -> +w, 11 -> -w`.
fn build_4row_lut(ws: [Ext5; 4]) -> [[u64; 5]; 256] {
    let mut lut = [[0u64; 5]; 256];
    let single = |w: Ext5, bits: usize| -> Ext5 {
        match bits & 3 {
            0b01 => w,      // nz=1, neg=0 -> +1
            0b11 => -w,     // nz=1, neg=1 -> -1
            _ => Ext5::ZERO,
        }
    };
    for code in 0..256usize {
        let sum = single(ws[0], code)
            + single(ws[1], code >> 2)
            + single(ws[2], code >> 4)
            + single(ws[3], code >> 6);
        lut[code] = sum.to_raw_u64s();
    }
    lut
}

/// Upper ternary core (`i in 1..5`): `c_i` rows × `f_i = d_i * c_{i-1}` columns in `{-1, 0, +1}`
/// stored row-major as `entries[u * fan_in + a_i * c_prev + v]`.
#[derive(Clone, Debug)]
pub struct UpperCore {
    pub c_out: usize,
    pub c_in: usize,
    pub radix: usize,
    pub fan_in: usize,
    pub entries: Vec<i8>,
}

impl UpperCore {
    pub fn sample(
        proj_seed: &[u8; 32],
        chain: usize,
        layer: usize,
        c_out: usize,
        c_in: usize,
        radix: usize,
        expansion: SeedExpansion,
    ) -> Self {
        let fan_in = radix * c_in;
        let mut entries = vec![0i8; c_out * fan_in];
        if expansion == SeedExpansion::Keccak256 {
            for k in 0..fan_in {
                let col = keccak_column(proj_seed, chain, layer, k);
                for u in 0..c_out {
                    entries[u * fan_in + k] = column_entry(col, u);
                }
            }
            return Self { c_out, c_in, radix, fan_in, entries };
        }
        let mut rng = XofRng::from_seed(core_seed(proj_seed, chain, layer));
        let mut rem = 0usize;
        let mut cur_nz = 0u64;
        let mut cur_neg = 0u64;
        for dst in &mut entries {
            if rem == 0 {
                let (nz, neg) = sample_ternary_word(&mut rng);
                cur_nz = nz;
                cur_neg = neg;
                rem = 64;
            }
            let is_nz = (cur_nz & 1) as i8;
            let is_neg = (cur_neg & 1) as i8;
            *dst = is_nz - (is_neg << 1);
            cur_nz >>= 1;
            cur_neg >>= 1;
            rem -= 1;
        }
        Self { c_out, c_in, radix, fan_in, entries }
    }

    /// Compute `A_bar[a_i * c_in + v] = sum_{u < c_out} omega[u] * A_i(u, v, a_i)` in `Ext5`.
    pub fn contract_omega(&self, omega: &[Ext5]) -> Vec<Ext5> {
        debug_assert_eq!(omega.len(), self.c_out);
        let fan_in = self.fan_in;
        let mut acc = vec![[0u128; 5]; fan_in];
        for u in 0..self.c_out {
            let w_pos = omega[u].to_raw_u64s();
            let w_neg = (-omega[u]).to_raw_u64s();
            let row = &self.entries[u * fan_in..(u + 1) * fan_in];
            for k in 0..fan_in {
                match row[k] {
                    1 => {
                        let d = &mut acc[k];
                        d[0] += w_pos[0] as u128;
                        d[1] += w_pos[1] as u128;
                        d[2] += w_pos[2] as u128;
                        d[3] += w_pos[3] as u128;
                        d[4] += w_pos[4] as u128;
                    }
                    -1 => {
                        let d = &mut acc[k];
                        d[0] += w_neg[0] as u128;
                        d[1] += w_neg[1] as u128;
                        d[2] += w_neg[2] as u128;
                        d[3] += w_neg[3] as u128;
                        d[4] += w_neg[4] as u128;
                    }
                    _ => {}
                }
            }
        }
        acc.into_iter()
            .map(|a| Ext5(a.map(|x| Fp::from_canonical(reduce122(x)).unwrap())))
            .collect()
    }
}

/// All 4 independent 5-layer ternary chains expanded from a 32-byte `proj_seed`.
#[derive(Clone, Debug)]
pub struct FastBoolCores {
    pub params: FastBoolParams,
    pub layer1: [Layer1Core; FASTBOOL_CHAINS],
    /// `upper[chain][layer - 1]` for `layer in 1..5` (layers 2..5 in 1-based paper indexing).
    pub upper: [[UpperCore; FASTBOOL_LAYERS - 1]; FASTBOOL_CHAINS],
}

impl FastBoolCores {
    /// The cores of `proj_seed`, expanded as the channel that drew it says ([`SeedExpansion`]).
    pub fn sample(params: FastBoolParams, proj_seed: &[u8; 32], expansion: SeedExpansion) -> Self {
        let ds = params.radices();
        let layer1 = core::array::from_fn(|j| Layer1Core::sample(proj_seed, j, ds[0], expansion));
        let upper = core::array::from_fn(|j| {
            core::array::from_fn(|idx| {
                let layer = idx + 1;
                UpperCore::sample(
                    proj_seed,
                    j,
                    layer,
                    FASTBOOL_WIDTHS[layer],
                    FASTBOOL_WIDTHS[layer - 1],
                    ds[layer],
                    expansion,
                )
            })
        });
        Self { params, layer1, upper }
    }

    /// Verifier contraction (`ePrint 2026/3264` §3.2 Eq. (6)): evaluate
    /// `w_lambda~(z_star) = sum_{j=0}^3 lambda_j^T A_{j,5}~(rho_5) ··· A_{j,1}~(rho_1)`
    /// for little-endian `z_star[0..num_vars]` (`a_1` = low `e_1` bits, `a_5` = high `e_5` bits).
    pub fn eval_weight_at(&self, lambda: &[Ext5; FASTBOOL_OUT_LEN], z_star: &[Ext5]) -> Ext5 {
        let exps = self.params.exps;
        debug_assert_eq!(z_star.len(), self.params.num_vars);
        let mut offsets = [0usize; FASTBOOL_LAYERS];
        let mut off = 0usize;
        for i in 0..FASTBOOL_LAYERS {
            offsets[i] = off;
            off += exps[i];
        }
        let eqs: [Vec<Ext5>; FASTBOOL_LAYERS] =
            core::array::from_fn(|i| eq_table(&z_star[offsets[i]..offsets[i] + exps[i]]));
        let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];
        let d1 = 1usize << exps[0];

        // Parallelize across the 4 independent chains for layers 5 -> 2, then combine at layer 1.
        let omegas_1: Vec<Vec<Ext5>> = par::map_range(FASTBOOL_CHAINS, 1, |j| {
            let mut omega: Vec<Ext5> = lambda[j * c_last..(j + 1) * c_last].to_vec();
            for idx in (0..FASTBOOL_LAYERS - 1).rev() {
                let core = &self.upper[j][idx];
                let a_bar = core.contract_omega(&omega);
                let eq_i = &eqs[idx + 1];
                let mut next = vec![Ext5::ZERO; core.c_in];
                for a in 0..core.radix {
                    let e = eq_i[a];
                    let slice = &a_bar[a * core.c_in..(a + 1) * core.c_in];
                    for v in 0..core.c_in {
                        next[v] += e * slice[v];
                    }
                }
                omega = next;
            }
            omega
        });

        // Layer 1 (`c_0 = 1`): accumulate all 4 chains' row contractions into one `d1` buffer,
        // then take a single inner product against `eq_1`.
        let mut total = vec![[0u128; 5]; d1];
        for j in 0..FASTBOOL_CHAINS {
            self.layer1[j].contract_rows_add(&omegas_1[j], &mut total);
        }
        let eq1 = &eqs[0];
        let mut res = Ext5::ZERO;
        for a1 in 0..d1 {
            let v = Ext5(total[a1].map(|x| Fp::from_canonical(reduce122(x)).unwrap()));
            res += eq1[a1] * v;
        }
        res
    }

    /// Exact modular projection `T · g mod P` for any `g in Fp61^N` (used both as the exact
    /// modular zero-check `T · g(w) = 0` with error `< 2^-157.6` and as the fallback for
    /// non-bit adversarial witnesses).
    pub fn apply_fp(&self, g: &[Fp]) -> [Fp; FASTBOOL_OUT_LEN] {
        let ds = self.params.radices();
        debug_assert_eq!(g.len(), self.params.num_scalars());
        let d1 = ds[0];
        let cols_1 = g.len() / d1;
        let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];
        let mut out = [Fp::ZERO; FASTBOOL_OUT_LEN];

        let chain_outs: Vec<Vec<Fp>> = par::map_range(FASTBOOL_CHAINS, 1, |j| {
            // Layer 1 over Fp
            let l1 = &self.layer1[j];
            let c1 = FASTBOOL_WIDTHS[0];
            let mut cur = vec![Fp::ZERO; cols_1 * c1];
            for col in 0..cols_1 {
                let g_blk = &g[col * d1..(col + 1) * d1];
                let dst = &mut cur[col * c1..(col + 1) * c1];
                for u in 0..c1 {
                    let mut pos_acc = 0u128;
                    let mut neg_acc = 0u128;
                    for a1 in 0..d1 {
                        match l1.entry(u, a1) {
                            1 => pos_acc += g_blk[a1].value() as u128,
                            -1 => neg_acc += g_blk[a1].value() as u128,
                            _ => {}
                        }
                    }
                    dst[u] = Fp::from_u128(pos_acc) - Fp::from_u128(neg_acc);
                }
            }
            // Layers 2..5 over Fp
            let mut cols = cols_1;
            for idx in 0..FASTBOOL_LAYERS - 1 {
                let core = &self.upper[j][idx];
                cols /= core.radix;
                let mut next = vec![Fp::ZERO; cols * core.c_out];
                for col in 0..cols {
                    let src = &cur[col * core.fan_in..(col + 1) * core.fan_in];
                    let dst = &mut next[col * core.c_out..(col + 1) * core.c_out];
                    for u in 0..core.c_out {
                        let row = &core.entries[u * core.fan_in..(u + 1) * core.fan_in];
                        let mut pos_acc = 0u128;
                        let mut neg_acc = 0u128;
                        for k in 0..core.fan_in {
                            match row[k] {
                                1 => pos_acc += src[k].value() as u128,
                                -1 => neg_acc += src[k].value() as u128,
                                _ => {}
                            }
                        }
                        dst[u] = Fp::from_u128(pos_acc) - Fp::from_u128(neg_acc);
                    }
                }
                cur = next;
            }
            debug_assert_eq!(cur.len(), c_last);
            cur
        });
        for j in 0..FASTBOOL_CHAINS {
            out[j * c_last..(j + 1) * c_last].copy_from_slice(&chain_outs[j]);
        }
        out
    }
}

/// Stored intermediate projection tables `Y_1..Y_4` for one chain, enabling `O(S)` prover
/// sumcheck contraction across blocks `a_5, a_4, a_3, a_2` without touching `w`.
#[derive(Clone, Debug)]
pub enum LayerTables {
    /// Fast signed-integer storage for honest `{0, 1}` witnesses (`Y_1` in `i16` when `fits_i16`!).
    Int {
        y1_i16: Vec<i16>,
        y1_i64: Vec<i64>,
        y2: Vec<i32>,
        y3: Vec<i64>,
        y4: Vec<i64>,
    },
    /// Exact `Fp61` storage for arbitrary / adversarial non-bit witnesses.
    Field([Vec<Fp>; FASTBOOL_LAYERS - 1]),
}

/// Result of the `FastBool` forward pass (`y = T w` + intermediate tables for the sumcheck).
#[derive(Clone, Debug)]
pub struct FastBoolForward {
    pub cores: FastBoolCores,
    pub proof: FastBoolProjectionProof,
    pub tables: [LayerTables; FASTBOOL_CHAINS],
}

/// Sample `T` (with up to `FASTBOOL_MAX_RETRIES = 4` deterministic retries) and compute `y = T w`
/// directly on packed 64-bit bit-words (`0` multiplications on Layer 1 via `AND`/`XOR`/`POPCNT`!).
pub fn forward_packed_bits<T: WordChannel + Clone>(
    params: FastBoolParams,
    words: &[u64],
    tr: &mut T,
) -> FastBoolForward {
    let ds = params.radices();
    let d1 = ds[0];
    let d1_words = d1 / 64;
    let cols_1 = words.len() / d1_words;
    debug_assert_eq!(words.len(), params.num_scalars() / 64);

    let mut best: Option<(u128, T, FastBoolForward)> = None;
    for retry in 0..FASTBOOL_MAX_RETRIES {
        let mut cand_tr = tr.clone();
        cand_tr.absorb_bytes(b"fastbool/retry", &[retry]);
        let proj_seed = cand_tr.challenge_bytes32();
        let cores = FastBoolCores::sample(params, &proj_seed, cand_tr.seed_expansion());

        let mut y_out = [0i32; FASTBOOL_OUT_LEN];
        let mut max_chain_sq = 0u128;
        let c1 = FASTBOOL_WIDTHS[0];
        let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];

        // Parallelize Layer 1 across blocks of `words` for each chain (all 12+ cores stay hot!).
        let mut tables_vec: Vec<(LayerTables, Vec<i32>, u128)> = Vec::with_capacity(FASTBOOL_CHAINS);
        for j in 0..FASTBOOL_CHAINS {
            let l1 = &cores.layer1[j];
            let (y1_i16, y1_i64) = if l1.fits_i16 {
                let mut y1 = vec![0i16; cols_1 * c1];
                let grain = (cols_1 / (par::threads() * 4)).max(1);
                par::for_each_aligned_chunk_mut(&mut y1, c1, grain, |off, chunk| {
                    let start_col = off / c1;
                    let n_cols = chunk.len() / c1;
                    for dc in 0..n_cols {
                        let col = start_col + dc;
                        let s_blk = &words[col * d1_words..(col + 1) * d1_words];
                        let dst = &mut chunk[dc * c1..(dc + 1) * c1];
                        for u in 0..c1 {
                            let base = u * d1_words;
                            let nz_row = &l1.nz[base..base + d1_words];
                            let neg_row = &l1.neg[base..base + d1_words];
                            let mut pop = 0u32;
                            for w in 0..d1_words {
                                pop += ((s_blk[w] & nz_row[w]) ^ neg_row[w]).count_ones();
                            }
                            dst[u] = (pop as i32 - l1.neg_pop[u]) as i16;
                        }
                    }
                });
                (y1, Vec::new())
            } else {
                let mut y1 = vec![0i64; cols_1 * c1];
                let grain = (cols_1 / (par::threads() * 4)).max(1);
                par::for_each_aligned_chunk_mut(&mut y1, c1, grain, |off, chunk| {
                    let start_col = off / c1;
                    let n_cols = chunk.len() / c1;
                    for dc in 0..n_cols {
                        let col = start_col + dc;
                        let s_blk = &words[col * d1_words..(col + 1) * d1_words];
                        let dst = &mut chunk[dc * c1..(dc + 1) * c1];
                        for u in 0..c1 {
                            let base = u * d1_words;
                            let nz_row = &l1.nz[base..base + d1_words];
                            let neg_row = &l1.neg[base..base + d1_words];
                            let mut pop = 0u32;
                            for w in 0..d1_words {
                                pop += ((s_blk[w] & nz_row[w]) ^ neg_row[w]).count_ones();
                            }
                            dst[u] = pop as i64 - l1.neg_pop[u] as i64;
                        }
                    }
                });
                (Vec::new(), y1)
            };

            // Layer 2: `y1` -> `y2` (`i32`)
            let core2 = &cores.upper[j][0];
            let cols_2 = cols_1 / core2.radix;
            let mut y2 = vec![0i32; cols_2 * core2.c_out];
            if !y1_i16.is_empty() {
                let grain = (cols_2 / (par::threads() * 4)).max(1);
                par::for_each_aligned_chunk_mut(&mut y2, core2.c_out, grain, |off, chunk| {
                    let start_col = off / core2.c_out;
                    let n_cols = chunk.len() / core2.c_out;
                    for dc in 0..n_cols {
                        let col = start_col + dc;
                        let src = &y1_i16[col * core2.fan_in..(col + 1) * core2.fan_in];
                        let dst = &mut chunk[dc * core2.c_out..(dc + 1) * core2.c_out];
                        for u in 0..core2.c_out {
                            let row = &core2.entries[u * core2.fan_in..(u + 1) * core2.fan_in];
                            let mut acc = 0i32;
                            for k in 0..core2.fan_in {
                                acc += (row[k] as i32) * (src[k] as i32);
                            }
                            dst[u] = acc;
                        }
                    }
                });
            } else {
                for col in 0..cols_2 {
                    let src = &y1_i64[col * core2.fan_in..(col + 1) * core2.fan_in];
                    let dst = &mut y2[col * core2.c_out..(col + 1) * core2.c_out];
                    for u in 0..core2.c_out {
                        let row = &core2.entries[u * core2.fan_in..(u + 1) * core2.fan_in];
                        let mut acc = 0i64;
                        for k in 0..core2.fan_in {
                            acc += (row[k] as i64) * src[k];
                        }
                        dst[u] = acc as i32;
                    }
                }
            }

            // Layer 3: `y2` (`i32`) -> `y3` (`i64`)
            let core3 = &cores.upper[j][1];
            let cols_3 = cols_2 / core3.radix;
            let mut y3 = vec![0i64; cols_3 * core3.c_out];
            for col in 0..cols_3 {
                let src = &y2[col * core3.fan_in..(col + 1) * core3.fan_in];
                let dst = &mut y3[col * core3.c_out..(col + 1) * core3.c_out];
                for u in 0..core3.c_out {
                    let row = &core3.entries[u * core3.fan_in..(u + 1) * core3.fan_in];
                    let mut acc = 0i64;
                    for k in 0..core3.fan_in {
                        acc += (row[k] as i64) * (src[k] as i64);
                    }
                    dst[u] = acc;
                }
            }

            // Layer 4: `y3` (`i64`) -> `y4` (`i64`)
            let core4 = &cores.upper[j][2];
            let cols_4 = cols_3 / core4.radix;
            let mut y4 = vec![0i64; cols_4 * core4.c_out];
            for col in 0..cols_4 {
                let src = &y3[col * core4.fan_in..(col + 1) * core4.fan_in];
                let dst = &mut y4[col * core4.c_out..(col + 1) * core4.c_out];
                for u in 0..core4.c_out {
                    let row = &core4.entries[u * core4.fan_in..(u + 1) * core4.fan_in];
                    let mut acc = 0i64;
                    for k in 0..core4.fan_in {
                        acc += (row[k] as i64) * src[k];
                    }
                    dst[u] = acc;
                }
            }

            // Layer 5: `y4` (`i64`) -> `y5` (`i32`, length `c_5 = 40`)
            let core5 = &cores.upper[j][3];
            debug_assert_eq!(cols_4, core5.radix);
            let mut y5 = vec![0i32; c_last];
            let mut chain_sq = 0u128;
            let mut overflowed = false;
            for u in 0..c_last {
                let row = &core5.entries[u * core5.fan_in..(u + 1) * core5.fan_in];
                let mut acc = 0i128;
                for k in 0..core5.fan_in {
                    acc += (row[k] as i128) * (y4[k] as i128);
                }
                if acc < i32::MIN as i128 || acc > i32::MAX as i128 {
                    overflowed = true;
                    chain_sq = u128::MAX;
                    y5[u] = acc.clamp(i32::MIN as i128, i32::MAX as i128) as i32;
                } else {
                    let v = acc as i32;
                    y5[u] = v;
                    let v64 = v as i64;
                    chain_sq = chain_sq.saturating_add((v64 * v64) as u128);
                }
            }
            if overflowed {
                chain_sq = u128::MAX;
            }
            tables_vec.push((LayerTables::Int { y1_i16, y1_i64, y2, y3, y4 }, y5, chain_sq));
        }

        let mut tables_arr: [Option<LayerTables>; FASTBOOL_CHAINS] = Default::default();
        for (j, (tbl, y5, sq)) in tables_vec.into_iter().enumerate() {
            y_out[j * c_last..(j + 1) * c_last].copy_from_slice(&y5);
            max_chain_sq = max_chain_sq.max(sq);
            tables_arr[j] = Some(tbl);
        }
        let tables = tables_arr.map(Option::unwrap);
        let proof = FastBoolProjectionProof { retry, y: y_out };
        let ok = proof.check_norm_bounds(&params);
        let fwd = FastBoolForward { cores, proof, tables };
        if ok {
            cand_tr.absorb_words(b"fastbool/y", &pack_y_words(&fwd.proof.y));
            *tr = cand_tr;
            return fwd;
        }
        if best.as_ref().is_none_or(|(b, _, _)| max_chain_sq < *b) {
            best = Some((max_chain_sq, cand_tr, fwd));
        }
    }
    let (_, mut chosen_tr, fwd) = best.expect("FASTBOOL_MAX_RETRIES > 0");
    chosen_tr.absorb_words(b"fastbool/y", &pack_y_words(&fwd.proof.y));
    *tr = chosen_tr;
    fwd
}

/// Exact `Fp61` forward pass for arbitrary (possibly non-bit / adversarial) `Fp` witnesses.
pub fn forward_fp_exact<T: WordChannel + Clone>(
    params: FastBoolParams,
    w_base: &[Fp],
    tr: &mut T,
) -> FastBoolForward {
    let ds = params.radices();
    let d1 = ds[0];
    let cols_1 = w_base.len() / d1;
    let c1 = FASTBOOL_WIDTHS[0];
    let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];

    let mut best: Option<(u128, T, FastBoolForward)> = None;
    for retry in 0..FASTBOOL_MAX_RETRIES {
        let mut cand_tr = tr.clone();
        cand_tr.absorb_bytes(b"fastbool/retry", &[retry]);
        let proj_seed = cand_tr.challenge_bytes32();
        let cores = FastBoolCores::sample(params, &proj_seed, cand_tr.seed_expansion());

        let mut y_out = [0i32; FASTBOOL_OUT_LEN];
        let mut max_chain_sq = 0u128;
        let mut tables_arr: [Option<LayerTables>; FASTBOOL_CHAINS] = Default::default();

        for j in 0..FASTBOOL_CHAINS {
            let l1 = &cores.layer1[j];
            let mut y1 = vec![Fp::ZERO; cols_1 * c1];
            for col in 0..cols_1 {
                let blk = &w_base[col * d1..(col + 1) * d1];
                let dst = &mut y1[col * c1..(col + 1) * c1];
                for u in 0..c1 {
                    let mut p_acc = 0u128;
                    let mut n_acc = 0u128;
                    for a1 in 0..d1 {
                        match l1.entry(u, a1) {
                            1 => p_acc += blk[a1].value() as u128,
                            -1 => n_acc += blk[a1].value() as u128,
                            _ => {}
                        }
                    }
                    dst[u] = Fp::from_u128(p_acc) - Fp::from_u128(n_acc);
                }
            }
            let mut layers: [Vec<Fp>; FASTBOOL_LAYERS - 1] = Default::default();
            layers[0] = y1;
            let mut cols = cols_1;
            let mut y5_fp = Vec::new();
            for idx in 0..FASTBOOL_LAYERS - 1 {
                let core = &cores.upper[j][idx];
                cols /= core.radix;
                let prev = &layers[idx];
                let mut next = vec![Fp::ZERO; cols * core.c_out];
                for col in 0..cols {
                    let src = &prev[col * core.fan_in..(col + 1) * core.fan_in];
                    let dst = &mut next[col * core.c_out..(col + 1) * core.c_out];
                    for u in 0..core.c_out {
                        let row = &core.entries[u * core.fan_in..(u + 1) * core.fan_in];
                        let mut p_acc = 0u128;
                        let mut n_acc = 0u128;
                        for k in 0..core.fan_in {
                            match row[k] {
                                1 => p_acc += src[k].value() as u128,
                                -1 => n_acc += src[k].value() as u128,
                                _ => {}
                            }
                        }
                        dst[u] = Fp::from_u128(p_acc) - Fp::from_u128(n_acc);
                    }
                }
                if idx + 1 < FASTBOOL_LAYERS - 1 {
                    layers[idx + 1] = next;
                } else {
                    y5_fp = next;
                }
            }
            let mut chain_sq = 0u128;
            for u in 0..c_last {
                let c = centered_fp(y5_fp[u]);
                if c < i32::MIN as i64 || c > i32::MAX as i64 {
                    chain_sq = u128::MAX;
                    y_out[j * c_last + u] = c.clamp(i32::MIN as i64, i32::MAX as i64) as i32;
                } else {
                    y_out[j * c_last + u] = c as i32;
                    chain_sq = chain_sq.saturating_add((c as i128 * c as i128) as u128);
                }
            }
            max_chain_sq = max_chain_sq.max(chain_sq);
            tables_arr[j] = Some(LayerTables::Field(layers));
        }

        let proof = FastBoolProjectionProof { retry, y: y_out };
        let ok = proof.check_norm_bounds(&params);
        let fwd = FastBoolForward { cores, proof, tables: tables_arr.map(Option::unwrap) };
        if ok {
            cand_tr.absorb_words(b"fastbool/y", &pack_y_words(&fwd.proof.y));
            *tr = cand_tr;
            return fwd;
        }
        if best.as_ref().is_none_or(|(b, _, _)| max_chain_sq < *b) {
            best = Some((max_chain_sq, cand_tr, fwd));
        }
    }
    let (_, mut chosen_tr, fwd) = best.expect("FASTBOOL_MAX_RETRIES > 0");
    chosen_tr.absorb_words(b"fastbool/y", &pack_y_words(&fwd.proof.y));
    *tr = chosen_tr;
    fwd
}

#[inline]
fn pack_y_words(y: &[i32; FASTBOOL_OUT_LEN]) -> [u64; FASTBOOL_OUT_LEN / 2] {
    core::array::from_fn(|i| {
        let lo = y[2 * i] as u32 as u64;
        let hi = y[2 * i + 1] as u32 as u64;
        lo | (hi << 32)
    })
}

/// Prover-side tracker for the `FastBool` projection summand `w_lambda(x) * w(x)` during
/// MSB-first sumcheck rounds (`ePrint 2026/3264` §3.2).
///
/// Steps across the `e_5 + e_4 + e_3 + e_2` upper rounds reading ONLY the tiny intermediate
/// tables `Y_4, Y_3, Y_2, Y_1` (`O(S)` total work, zero passes over `w`), and produces the
/// length-`d_1` Layer-1 weight vector `w_proj_1[0..d_1]` upon entering the bottom block `a_1`.
pub struct FastBoolSumcheckTrack<'a> {
    fwd: &'a FastBoolForward,
    /// Current upper block index in `0..4` (`3` = layer 5 / `a_5`, ..., `0` = layer 2 / `a_2`).
    cur_block: Option<usize>,
    /// Remaining rounds inside `cur_block`.
    rem_in_block: usize,
    /// Challenges already bound in blocks strictly above `cur_block`, stored in little-endian
    /// bit order (so `eq_table(&bound_hi_le)` matches `col` indexing of `Y_{i-1}`!).
    bound_hi_le: Vec<Ext5>,
    /// Challenges bound so far inside `cur_block` (MSB-first, reversed when finishing block).
    cur_block_chals: Vec<Ext5>,
    /// Per-chain `omega_j` (length `c_{cur_block + 1}`).
    omegas: [Vec<Ext5>; FASTBOOL_CHAINS],
    /// Per-chain active `P_j[a_rem * c_in + v]` (`Ext5`), folded MSB-first in `a_rem`.
    p_cur: [Vec<Ext5>; FASTBOOL_CHAINS],
    /// Per-chain active `A_bar_j[a_rem * c_in + v]` (`Ext5`), folded MSB-first in `a_rem`.
    a_cur: [Vec<Ext5>; FASTBOOL_CHAINS],
}

impl<'a> FastBoolSumcheckTrack<'a> {
    pub fn new(fwd: &'a FastBoolForward, lambda: &[Ext5; FASTBOOL_OUT_LEN]) -> Self {
        let c_last = FASTBOOL_WIDTHS[FASTBOOL_LAYERS - 1];
        let omegas = core::array::from_fn(|j| lambda[j * c_last..(j + 1) * c_last].to_vec());
        let mut trk = Self {
            fwd,
            cur_block: Some(FASTBOOL_LAYERS - 2), // index 3 -> layer 5 (`a_5`)
            rem_in_block: 0,
            bound_hi_le: Vec::new(),
            cur_block_chals: Vec::new(),
            omegas,
            p_cur: Default::default(),
            a_cur: Default::default(),
        };
        trk.enter_block(FASTBOOL_LAYERS - 2);
        trk
    }

    fn enter_block(&mut self, block_idx: usize) {
        let layer = block_idx + 1; // 4 -> a_5, 3 -> a_4, 2 -> a_3, 1 -> a_2
        let e_i = self.fwd.cores.params.exps[layer];
        self.cur_block = Some(block_idx);
        self.rem_in_block = e_i;
        self.cur_block_chals.clear();
        let eq_hi = eq_table(&self.bound_hi_le);
        let n_cols = eq_hi.len();

        for j in 0..FASTBOOL_CHAINS {
            let core = &self.fwd.cores.upper[j][block_idx];
            let fan_in = core.fan_in; // `radix * c_in`
            self.a_cur[j] = core.contract_omega(&self.omegas[j]);

            // Contract stored table `Y_{layer - 1}` (indexed `[col][a_i * c_in + v]`) against `eq_hi`.
            let mut p = vec![Ext5::ZERO; fan_in];
            match &self.fwd.tables[j] {
                LayerTables::Int { y1_i16, y1_i64, y2, y3, y4 } => {
                    match block_idx {
                        3 => {
                            // `Y_4`, `n_cols == 1`
                            debug_assert_eq!(n_cols, 1);
                            debug_assert_eq!(y4.len(), fan_in);
                            for k in 0..fan_in {
                                p[k] = ext5_from_i64(y4[k]);
                            }
                        }
                        2 => {
                            // `Y_3` (`i64`)
                            debug_assert_eq!(y3.len(), n_cols * fan_in);
                            for col in 0..n_cols {
                                let e = eq_hi[col];
                                let slice = &y3[col * fan_in..(col + 1) * fan_in];
                                for k in 0..fan_in {
                                    add_mul_i64(&mut p[k], e, slice[k]);
                                }
                            }
                        }
                        1 => {
                            // `Y_2` (`i32`)
                            debug_assert_eq!(y2.len(), n_cols * fan_in);
                            for col in 0..n_cols {
                                let e = eq_hi[col];
                                let slice = &y2[col * fan_in..(col + 1) * fan_in];
                                for k in 0..fan_in {
                                    add_mul_i64(&mut p[k], e, slice[k] as i64);
                                }
                            }
                        }
                        0 => {
                            // `Y_1` (`i16` or `i64`)
                            if !y1_i16.is_empty() {
                                debug_assert_eq!(y1_i16.len(), n_cols * fan_in);
                                for col in 0..n_cols {
                                    let e = eq_hi[col];
                                    let slice = &y1_i16[col * fan_in..(col + 1) * fan_in];
                                    for k in 0..fan_in {
                                        add_mul_i64(&mut p[k], e, slice[k] as i64);
                                    }
                                }
                            } else {
                                debug_assert_eq!(y1_i64.len(), n_cols * fan_in);
                                for col in 0..n_cols {
                                    let e = eq_hi[col];
                                    let slice = &y1_i64[col * fan_in..(col + 1) * fan_in];
                                    for k in 0..fan_in {
                                        add_mul_i64(&mut p[k], e, slice[k]);
                                    }
                                }
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                LayerTables::Field(layers) => {
                    let tab = &layers[block_idx];
                    debug_assert_eq!(tab.len(), n_cols * fan_in);
                    for col in 0..n_cols {
                        let e = eq_hi[col];
                        let slice = &tab[col * fan_in..(col + 1) * fan_in];
                        for k in 0..fan_in {
                            if slice[k] != Fp::ZERO {
                                p[k] += e.mul_base(slice[k]);
                            }
                        }
                    }
                }
            }
            self.p_cur[j] = p;
        }
    }

    /// Projection contribution `[proj(0), proj(2)]` to the current upper sumcheck round.
    pub fn round_evals(&self) -> [Ext5; 2] {
        debug_assert!(self.cur_block.is_some() && self.rem_in_block > 0);
        let mut e0 = Ext5::ZERO;
        let mut e2 = Ext5::ZERO;
        for j in 0..FASTBOOL_CHAINS {
            let p = &self.p_cur[j];
            let a = &self.a_cur[j];
            let half = p.len() / 2;
            for i in 0..half {
                let p0 = p[i];
                let p1 = p[half + i];
                let a0 = a[i];
                let a1 = a[half + i];
                e0 += p0 * a0;
                let p2 = p1 + p1 - p0;
                let a2 = a1 + a1 - a0;
                e2 += p2 * a2;
            }
        }
        [e0, e2]
    }

    /// Bind the current round variable to `r`. Returns `Some(w_proj_1)` of length `d_1` right
    /// after finishing the last round of block `a_2` (ready to add directly into `W_eff` for the
    /// bottom `e_1` rounds!).
    pub fn bind_round(&mut self, r: Ext5) -> Option<Vec<Ext5>> {
        let blk = self.cur_block.expect("already entered layer 1");
        for j in 0..FASTBOOL_CHAINS {
            let p = &mut self.p_cur[j];
            let a = &mut self.a_cur[j];
            let half = p.len() / 2;
            for i in 0..half {
                p[i] = p[i] + r * (p[half + i] - p[i]);
                a[i] = a[i] + r * (a[half + i] - a[i]);
            }
            p.truncate(half);
            a.truncate(half);
        }
        self.cur_block_chals.push(r);
        self.rem_in_block -= 1;

        if self.rem_in_block == 0 {
            // Prepend reversed block challenges so `bound_hi_le` stays in little-endian bit order
            // (lowest bit of the bound suffix at index 0!).
            let mut new_bound: Vec<Ext5> = self.cur_block_chals.iter().rev().copied().collect();
            new_bound.extend_from_slice(&self.bound_hi_le);
            self.bound_hi_le = new_bound;

            // `self.a_cur[j]` now has length `c_in` and equals `omega_{j, layer - 1}`!
            for j in 0..FASTBOOL_CHAINS {
                self.omegas[j] = core::mem::take(&mut self.a_cur[j]);
                self.p_cur[j].clear();
            }

            if blk > 0 {
                self.enter_block(blk - 1);
                None
            } else {
                self.cur_block = None;
                Some(self.materialize_layer1_weights())
            }
        } else {
            None
        }
    }

    /// Materialize the final `d_1`-length weight vector
    /// `w_proj_1[a_1] = sum_{j=0}^3 sum_{u < 43} omega_{j,1}[u] * A_{j,1}(u, 0, a_1)`.
    fn materialize_layer1_weights(&self) -> Vec<Ext5> {
        let d1 = 1usize << self.fwd.cores.params.exps[0];
        let mut total = vec![[0u128; 5]; d1];
        for j in 0..FASTBOOL_CHAINS {
            self.fwd.cores.layer1[j].contract_rows_add(&self.omegas[j], &mut total);
        }
        total
            .into_iter()
            .map(|a| Ext5(a.map(|x| Fp::from_canonical(reduce122(x)).unwrap())))
            .collect()
    }
}

#[inline(always)]
fn ext5_from_i64(v: i64) -> Ext5 {
    if v >= 0 {
        Ext5::from_u64(v as u64)
    } else {
        -Ext5::from_u64(v.unsigned_abs())
    }
}

#[inline(always)]
fn add_mul_i64(dst: &mut Ext5, e: Ext5, v: i64) {
    if v > 0 {
        *dst += e.mul_base(Fp::new(v as u64));
    } else if v < 0 {
        *dst -= e.mul_base(Fp::new(v.unsigned_abs()));
    }
}

/// Sample `lambda in Ext5^160` after absorbing `y` into the transcript.
pub fn sample_fastbool_lambda<T: WordChannel>(tr: &mut T) -> [Ext5; FASTBOOL_OUT_LEN] {
    core::array::from_fn(|_| tr.challenge::<Ext5>())
}

/// Reconstruct the verifier's `FastBoolCores` after absorbing `retry` and `y`.
pub fn verifier_absorb_and_sample<T: WordChannel>(
    params: FastBoolParams,
    proj: &FastBoolProjectionProof,
    tr: &mut T,
) -> Option<(FastBoolCores, [Ext5; FASTBOOL_OUT_LEN])> {
    if !proj.check_norm_bounds(&params) {
        return None;
    }
    tr.absorb_bytes(b"fastbool/retry", &[proj.retry]);
    let proj_seed = tr.challenge_bytes32();
    proj.absorb_outputs(tr);
    let cores = FastBoolCores::sample(params, &proj_seed, tr.seed_expansion());
    let lambda = sample_fastbool_lambda(tr);
    Some((cores, lambda))
}

#[cfg(test)]
mod tests {
    use dsig_field::fp::P;
    use dsig_field::poly::mle_eval;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;
    use crate::ring71::fp_from_signed;

    #[test]
    fn all_certified_schedules_satisfy_fp61_lift_and_no_wraparound_bounds() {
        let p_mersenne = (1u64 << 61) - 1;
        for m in 12..=30 {
            let p = FastBoolParams::for_num_vars(m).expect("certified schedule present");
            assert_eq!(p.exps.iter().sum::<usize>(), m);
            assert!(p.exps[0] >= 6, "layer-1 radix must be word-aligned");
            assert!(p.check_prime_bounds(P), "m={m} must satisfy Fp61 lift and fan-in bounds");
            assert!(p.check_prime_bounds(p_mersenne), "m={m} must satisfy 2^61-1 bounds");
        }
    }

    #[test]
    fn packed_forward_matches_fp_exact_and_verifier_weight_matches_brute_force() {
        let m = 12usize;
        let params = FastBoolParams::for_num_vars(m).unwrap();
        let n = params.num_scalars();
        let mut rng = SplitMix64::new(0xFA57_B001);
        let words: Vec<u64> = (0..n / 64).map(|_| rng.next_u64()).collect();
        let evals: Vec<Fp> = (0..n)
            .map(|i| Fp::from(((words[i >> 6] >> (i & 63)) & 1) == 1))
            .collect();

        let mut tr_p = Transcript::new(b"fb-test");
        let fwd_packed = forward_packed_bits(params, &words, &mut tr_p);
        assert!(fwd_packed.proof.check_norm_bounds(&params));

        let mut tr_e = Transcript::new(b"fb-test");
        let fwd_exact = forward_fp_exact(params, &evals, &mut tr_e);
        assert_eq!(fwd_packed.proof, fwd_exact.proof);

        // Verify `apply_fp` matches `proof.y` mod P.
        let y_mod_p = fwd_packed.cores.apply_fp(&evals);
        for i in 0..FASTBOOL_OUT_LEN {
            assert_eq!(y_mod_p[i], fp_from_signed(fwd_packed.proof.y[i] as i64));
        }

        // Brute-force `w_lambda = T^T lambda` via unit basis vectors e_x (`n = 4096`).
        let lambda = sample_fastbool_lambda(&mut tr_p);
        let mut w_lambda = vec![Ext5::ZERO; n];
        let ds = params.radices();
        for x in 0..n {
            let a1 = x & (ds[0] - 1);
            let a2 = (x >> params.exps[0]) & (ds[1] - 1);
            let a3 = (x >> (params.exps[0] + params.exps[1])) & (ds[2] - 1);
            let a4 = (x >> (params.exps[0] + params.exps[1] + params.exps[2])) & (ds[3] - 1);
            let a5 = x >> (params.exps[0] + params.exps[1] + params.exps[2] + params.exps[3]);
            let mut val = Ext5::ZERO;
            for j in 0..FASTBOOL_CHAINS {
                let mut cur = [0i64; 43];
                for u in 0..FASTBOOL_WIDTHS[0] {
                    cur[u] = fwd_packed.cores.layer1[j].entry(u, a1) as i64;
                }
                let digits = [a2, a3, a4, a5];
                for idx in 0..4 {
                    let core = &fwd_packed.cores.upper[j][idx];
                    let mut next = [0i64; 43];
                    for u in 0..core.c_out {
                        let base = u * core.fan_in + digits[idx] * core.c_in;
                        let mut acc = 0i64;
                        for v in 0..core.c_in {
                            acc += (core.entries[base + v] as i64) * cur[v];
                        }
                        next[u] = acc;
                    }
                    cur = next;
                }
                let c_last = FASTBOOL_WIDTHS[4];
                for u in 0..c_last {
                    add_mul_i64(&mut val, lambda[j * c_last + u], cur[u]);
                }
            }
            w_lambda[x] = val;
        }

        // Verify `<w_lambda, evals> == <lambda, y>`.
        let lhs: Ext5 = (0..n).map(|x| w_lambda[x].mul_base(evals[x])).sum();
        assert_eq!(lhs, fwd_packed.proof.dot_lambda(&lambda));

        // Verify verifier's contraction equals `mle_eval(&w_lambda, &z)`.
        let z: Vec<Ext5> = (0..m).map(|_| rng.ext5()).collect();
        assert_eq!(fwd_packed.cores.eval_weight_at(&lambda, &z), mle_eval(&w_lambda, &z));

        // Verify `FastBoolSumcheckTrack` matches dense MSB-first folding of `w_lambda * evals`!
        let mut w_tab: Vec<Ext5> = evals.iter().map(|&b| Ext5::from_base(b)).collect();
        let mut wl_tab = w_lambda.clone();
        let mut trk = FastBoolSumcheckTrack::new(&fwd_packed, &lambda);
        let upper_rounds = params.upper_vars();
        let mut chals_msb = Vec::with_capacity(m);
        for rnd in 0..upper_rounds {
            let [t0, t2] = trk.round_evals();
            let half = w_tab.len() / 2;
            let mut b0 = Ext5::ZERO;
            let mut b2 = Ext5::ZERO;
            for i in 0..half {
                b0 += w_tab[i] * wl_tab[i];
                let w2 = w_tab[half + i] + w_tab[half + i] - w_tab[i];
                let l2 = wl_tab[half + i] + wl_tab[half + i] - wl_tab[i];
                b2 += w2 * l2;
            }
            assert_eq!((t0, t2), (b0, b2), "projection track mismatch at upper round {rnd}");
            let r = rng.ext5();
            chals_msb.push(r);
            for i in 0..half {
                w_tab[i] = w_tab[i] + r * (w_tab[half + i] - w_tab[i]);
                wl_tab[i] = wl_tab[i] + r * (wl_tab[half + i] - wl_tab[i]);
            }
            w_tab.truncate(half);
            wl_tab.truncate(half);
            let maybe_l1 = trk.bind_round(r);
            if rnd + 1 == upper_rounds {
                let w_proj_1 = maybe_l1.expect("layer-1 weights emitted after last upper round");
                assert_eq!(w_proj_1, wl_tab, "materialized layer-1 projection weights must match exact fold");
            } else {
                assert!(maybe_l1.is_none());
            }
        }
    }

    /// A `Bit` opening on the EVM's `KeccakChannel` expands its cores with `KECCAK256`
    /// ([`keccak_column`]) and verifies; the same seed under the other expansion gives other cores.
    #[test]
    fn keccak256_expansion_opens_and_follows_the_column_rule() {
        use crate::commit::commit_bits_packed;
        use crate::params::{ColumnKind, OuterLab71Params};
        use crate::prover::prove_open;
        use crate::verifier::verify_open;
        use dsig_whir::evm::KeccakChannel;
        use crate::ring71::SecurityTier;
        let nv = 12;
        let p = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [7; 32]).unwrap();
        let mut rng = SplitMix64::new(77);
        let words: Vec<u64> = (0..p.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let st = commit_bits_packed(&p, &words, [8; 32]);
        let point: Vec<Ext5> = (0..nv).map(|_| rng.ext5()).collect();
        let ch = || KeccakChannel::new(b"fastbool-test");
        let (v, pf) = prove_open(&p, &st, &point, &mut ch()).unwrap();
        verify_open(&p, &st.root, &point, v, ColumnKind::Bit, None, &pf, &mut ch()).unwrap();
        let mut other = Transcript::new(b"fastbool-test");
        assert!(verify_open(&p, &st.root, &point, v, ColumnKind::Bit, None, &pf, &mut other).is_err());

        let params = FastBoolParams::for_num_vars(nv).unwrap();
        let seed = [0x5au8; 32];
        let k = FastBoolCores::sample(params, &seed, SeedExpansion::Keccak256);
        for (u, a1) in [(0, 0), (5, 33), (42, 63)] {
            assert_eq!(k.layer1[2].entry(u, a1), column_entry(keccak_column(&seed, 2, 0, a1), u));
        }
        let up = &k.upper[1][2];
        for (u, col) in [(0, 0), (7, 81), (42, up.fan_in - 1)] {
            assert_eq!(up.entries[u * up.fan_in + col], column_entry(keccak_column(&seed, 1, 3, col), u));
        }
        let t = FastBoolCores::sample(params, &seed, SeedExpansion::TurboShake);
        assert_ne!(k.layer1[0].nz, t.layer1[0].nz);
    }

    #[test]
    fn fastbool_rejects_high_norm_wraparound_and_exact_zero_check_catches_non_trit_two() {
        let m = 12usize;
        let params = FastBoolParams::for_num_vars(m).unwrap();
        let n = params.num_scalars();

        // Remark 3.8 wraparound vector: `[-(P-1)/2, -(P-1)/2, -(P-1)/2, (P-1)/2, 0, ...]`
        // satisfies `sum w_i(w_i - 1) == 0 (mod P)` yet has enormous norm `~ P^2 >> Q_0`!
        let half = ((P - 1) / 2) as i64;
        let mut wrap_w = vec![Fp::ZERO; n];
        wrap_w[0] = fp_from_signed(-half);
        wrap_w[1] = fp_from_signed(-half);
        wrap_w[2] = fp_from_signed(-half);
        wrap_w[3] = fp_from_signed(half);
        let defect_mod_p: Fp = wrap_w.iter().map(|&x| x * (x - Fp::ONE)).sum();
        assert_eq!(defect_mod_p, Fp::ZERO, "Remark 3.8 wraparound witness vanishes mod P");
        let fwd_wrap = forward_fp_exact(params, &wrap_w, &mut Transcript::new(b"wrap-tooth"));
        assert!(!fwd_wrap.proof.check_norm_bounds(&params), "FastBool 5-layer projection must reject Remark 3.8 wraparound");

        // Exact modular zero-check on `g(w) = w(w^2 - 1)` for out-of-ternary `w = [2, 0, ...]`:
        // `g(w)[0] = 6 != 0 (mod P)` -> `T · g(w) != 0` with probability `>= 1 - 2^-157.6`!
        let mut g_bad = vec![Fp::ZERO; n];
        g_bad[0] = Fp::new(2) * (Fp::new(4) - Fp::ONE); // 6
        let cores = FastBoolCores::sample(params, &[0x33u8; 32], SeedExpansion::TurboShake);
        let y_g = cores.apply_fp(&g_bad);
        assert!(y_g.iter().any(|&v| v != Fp::ZERO), "5-layer ternary projection must reject non-ternary g(w) = [6, 0, ...]");
    }
}
