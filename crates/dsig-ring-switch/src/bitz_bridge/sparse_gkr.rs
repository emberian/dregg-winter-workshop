//! Sparse, memory-bounded grand-product GKR provers for [`super::BitzParams`].
//!
//! At `log_n = 23` (`1 MiB` of committed bits), the dense leaf tables `hat_leaves` (`2^27`
//! `BinExt` = `5.0 GiB`) and `correction_leaves` (`2^22` = `160 MiB`) plus their product trees
//! (`layers_v`) previously consumed `> 10 GiB` of RAM, even though:
//!
//! * `k ∈ 5..8` (`37.5%`) in `hat_gkr` and `c ∈ 5..8` (`37.5%`) in `correction_gkr` are
//!   identically `BinExt::ONE`;
//! * `blind == 1, i >= kb.next_power_of_two()` (`99.2%` of the `blind = 1` half at `log_n = 23`)
//!   is identically `BinExt::ONE`;
//! * `k ∈ 5..8` in `correction_gkr` is `BinExt::ONE` everywhere except the `5` `eps_slot(c)`
//!   blocks;
//! * the bottom GKR layers do not need to be materialized at all: their early sumcheck rounds
//!   stream directly over the packed bit arrays (`words`, `mwords`) using small per-`k` lookup
//!   tables (`<= 5 MiB`) and transition into compact (`<= 12.5 MiB`) in-place folded buffers.
//!
//! Every round message and child evaluation is algebraically identical (bit-for-bit) to the dense
//! [`crate::bitz_gkr::prove`] and [`crate::bitz_gkr::prove_zk`]; verifiers are completely
//! unchanged.

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;

use super::{BitzParams, COORDS, K_VARS, Public, T_VARS, for_each_rows_mut, g_pow_u64, word_bit};
use crate::bitz_gkr::{
    self, DenseOracle, GrandProductProof, LayerProdOracle, ZkGkrMasks, ZkGrandProductProof, ZkLeafClaim, eq1,
    fold_in_place, pair_cubic,
};

/// Default upper bound (in `BinExt` elements, 40 B each) for one cached small-layer table.
/// `1 << 19` elements = `20 MiB` ceiling (actual `12.5 MiB` at `log_n = 23` for `V_9`, `25 MiB`
/// across all cached layers `V_0..V_9`, dropped before streaming layers `m > 9`).
pub(super) const DEFAULT_SMALL_ELEMS: usize = 1 << 19;

#[inline]
fn floor_log2(x: usize) -> usize {
    debug_assert!(x > 0);
    (usize::BITS - 1 - x.leading_zeros()) as usize
}

/// Extract `bits` (`1`, `2`, or `4`) starting at bit `bit_idx` from packed little-endian `words`.
#[inline(always)]
fn word_bits(words: &[u64], bit_idx: usize, bits: usize) -> usize {
    debug_assert!(bits <= 4 && (bit_idx % 64) + bits <= 64);
    ((words[bit_idx / 64] >> (bit_idx % 64)) as usize) & ((1usize << bits) - 1)
}

/// Product of `1 << t` consecutive data leaves starting at `i0` for `(j, k)` using a precomputed
/// 4-bit nibble product table `nib[q][0..16]` (`t >= 2`).
#[inline]
fn data_block_prod(words: &[u64], j_base: usize, i0: usize, t: usize, nib: &[[BinExt; 16]]) -> BinExt {
    debug_assert!(t >= 2);
    let q0 = i0 >> 2;
    let count = 1usize << (t - 2);
    let mut acc = BinExt::ONE;
    for dq in 0..count {
        let m = word_bits(words, j_base + ((q0 + dq) << 2), 4);
        if m != 0 {
            acc *= nib[q0 + dq][m];
        }
    }
    acc
}

/// Build the unscaled 4-bit nibble product table `nib[q][m]` (`q ∈ 0..l1/4`, `m ∈ 0..16`) for one
/// coordinate `k < COORDS`: `nib[q][m] = prod_{b: bit b of m = 1} g_u1[5 * (4*q + b) + k]`.
fn build_nibble_table(public: &Public, l1: usize, k: usize) -> Vec<[BinExt; 16]> {
    par::map_range(l1 / 4, 1 << 9, |q| {
        let base = 4 * q;
        let g = [
            public.g_u1[COORDS * base + k],
            public.g_u1[COORDS * (base + 1) + k],
            public.g_u1[COORDS * (base + 2) + k],
            public.g_u1[COORDS * (base + 3) + k],
        ];
        let mut tab = [BinExt::ONE; 16];
        for m in 1usize..16 {
            let b = m.trailing_zeros() as usize;
            tab[m] = tab[m & (m - 1)] * g[b];
        }
        tab
    })
}

/// Build `w[x] = eq_r[x & (stride - 1)] * (g_u1[5 * (2x + parity) + k] ^ ONE)` for `t == 0`.
fn build_t0_weights(public: &Public, l1: usize, k: usize, eq_r: &[BinExt]) -> (Vec<BinExt>, Vec<BinExt>) {
    let mask = eq_r.len() - 1;
    let half = l1 / 2;
    let wa = par::map_range(half, 1 << 10, |x| eq_r[x & mask] * (public.g_u1[COORDS * (2 * x) + k] ^ BinExt::ONE));
    let wb = par::map_range(half, 1 << 10, |x| eq_r[x & mask] * (public.g_u1[COORDS * (2 * x + 1) + k] ^ BinExt::ONE));
    (wa, wb)
}

/// Build 2-bit delta tables scaled by `eq_r` for `t == 1`: entry `m ∈ 1..4` holds
/// `eq_r[x & (stride - 1)] * (prod_2(m) ^ ONE)`.
fn build_t1_luts(public: &Public, l1: usize, k: usize, eq_r: &[BinExt]) -> (Vec<[BinExt; 4]>, Vec<[BinExt; 4]>) {
    let mask = eq_r.len() - 1;
    let pairs = l1 / 4;
    let mk = |parity: usize| {
        par::map_range(pairs, 1 << 10, |x| {
            let er = eq_r[x & mask];
            let i0 = 4 * x + 2 * parity;
            let g0 = public.g_u1[COORDS * i0 + k];
            let g1 = public.g_u1[COORDS * (i0 + 1) + k];
            [
                BinExt::ZERO,
                er * (g0 ^ BinExt::ONE),
                er * (g1 ^ BinExt::ONE),
                er * ((g0 * g1) ^ BinExt::ONE),
            ]
        })
    };
    (mk(0), mk(1))
}

/// Build 4-bit delta tables scaled by `eq_r` for `t == 2`: entry `m ∈ 1..16` holds
/// `eq_r[x & (stride - 1)] * (prod_4(m) ^ ONE)`.
fn build_t2_luts(public: &Public, l1: usize, k: usize, eq_r: &[BinExt]) -> (Vec<[BinExt; 16]>, Vec<[BinExt; 16]>) {
    let mask = eq_r.len() - 1;
    let pairs = l1 / 8;
    let mk = |parity: usize| {
        par::map_range(pairs, 1 << 9, |x| {
            let er = eq_r[x & mask];
            let i0 = 8 * x + 4 * parity;
            let g = [
                public.g_u1[COORDS * i0 + k],
                public.g_u1[COORDS * (i0 + 1) + k],
                public.g_u1[COORDS * (i0 + 2) + k],
                public.g_u1[COORDS * (i0 + 3) + k],
            ];
            let mut prod = [BinExt::ONE; 16];
            let mut out = [BinExt::ZERO; 16];
            for m in 1usize..16 {
                let b = m.trailing_zeros() as usize;
                let p = prod[m & (m - 1)] * g[b];
                prod[m] = p;
                out[m] = er * (p ^ BinExt::ONE);
            }
            out
        })
    };
    (mk(0), mk(1))
}

/// Evaluate the folded `(a_val, b_val)` at index `q` (`0 <= q < rem`) for fixed `(j, k)` using
/// precomputed LUTs for `t = 0, 1, 2` or nibble products for `t >= 3`.
enum StreamLut {
    T0 { wa: Vec<BinExt>, wb: Vec<BinExt> },
    T1 { la: Vec<[BinExt; 4]>, lb: Vec<[BinExt; 4]> },
    T2 { la: Vec<[BinExt; 16]>, lb: Vec<[BinExt; 16]> },
    TGe3 { t: usize, nib: Vec<[BinExt; 16]>, eq_r: Vec<BinExt> },
}

impl StreamLut {
    fn build(public: &Public, l1: usize, k: usize, t: usize, eq_r: &[BinExt]) -> Self {
        match t {
            0 => {
                let (wa, wb) = build_t0_weights(public, l1, k, eq_r);
                Self::T0 { wa, wb }
            }
            1 => {
                let (la, lb) = build_t1_luts(public, l1, k, eq_r);
                Self::T1 { la, lb }
            }
            2 => {
                let (la, lb) = build_t2_luts(public, l1, k, eq_r);
                Self::T2 { la, lb }
            }
            _ => Self::TGe3 { t, nib: build_nibble_table(public, l1, k), eq_r: eq_r.to_vec() },
        }
    }

    #[inline(always)]
    fn eval_pair(&self, words: &[u64], j_base: usize, q: usize, stride: usize) -> (BinExt, BinExt) {
        let mut a = BinExt::ONE;
        let mut b = BinExt::ONE;
        let x0 = q * stride;
        match self {
            StreamLut::T0 { wa, wb } => {
                for u in 0..stride {
                    let x = x0 + u;
                    let bits = word_bits(words, j_base + 2 * x, 2);
                    if bits & 1 != 0 {
                        a ^= wa[x];
                    }
                    if bits & 2 != 0 {
                        b ^= wb[x];
                    }
                }
            }
            StreamLut::T1 { la, lb } => {
                for u in 0..stride {
                    let x = x0 + u;
                    let bits = word_bits(words, j_base + 4 * x, 4);
                    let ba = bits & 3;
                    let bb = bits >> 2;
                    if ba != 0 {
                        a ^= la[x][ba];
                    }
                    if bb != 0 {
                        b ^= lb[x][bb];
                    }
                }
            }
            StreamLut::T2 { la, lb } => {
                for u in 0..stride {
                    let x = x0 + u;
                    let ba = word_bits(words, j_base + 8 * x, 4);
                    let bb = word_bits(words, j_base + 8 * x + 4, 4);
                    if ba != 0 {
                        a ^= la[x][ba];
                    }
                    if bb != 0 {
                        b ^= lb[x][bb];
                    }
                }
            }
            StreamLut::TGe3 { t, nib, eq_r } => {
                let t = *t;
                for (u, &er) in eq_r.iter().enumerate() {
                    let x = x0 + u;
                    let pa = data_block_prod(words, j_base, (2 * x) << t, t, nib);
                    let pb = data_block_prod(words, j_base, (2 * x + 1) << t, t, nib);
                    if pa != BinExt::ONE {
                        a ^= er * (pa ^ BinExt::ONE);
                    }
                    if pb != BinExt::ONE {
                        b ^= er * (pb ^ BinExt::ONE);
                    }
                }
            }
        }
        (a, b)
    }
}

// ------------------------------------------------------------------------------------------------
// Hat-product sparse GKR
// ------------------------------------------------------------------------------------------------

/// Compact cached layer `m` (`1 <= m <= m_small`) for `hat_gkr`: stores only `k < COORDS` and
/// the active prefix of `blind = 1`.
struct HatSmallLayer {
    /// `blind = 0`, `k < COORDS`, length `l2 * COORDS * (1 << (m - 1))`, layout `(j, k)` major.
    data: Vec<BinExt>,
    /// `blind = 1`, `k < COORDS`, length `l2 * COORDS * active_b1`, layout `(j, k)` major.
    mask: Vec<BinExt>,
    /// Active entries per `(j, k)` in `mask` (a power of two, `1 <= active_b1 <= 1 << (m - 1)`).
    active_b1: usize,
}

fn hat_active_b1_entries(kb: usize, prod_vars: usize, m: usize) -> usize {
    let b1_leaves = kb.next_power_of_two();
    let t = prod_vars - m;
    (b1_leaves >> t).max(1).min(1 << (m - 1))
}

fn hat_b1_pair_vars(kb: usize, prod_vars: usize, m: usize) -> usize {
    debug_assert!(m >= 2);
    let b1_leaves = kb.next_power_of_two();
    let t = prod_vars - m;
    let shifted = b1_leaves >> (t + 1);
    if shifted <= 1 { 0 } else { shifted.trailing_zeros() as usize }
}

/// Build the `blind = 1` active `(mask_a, mask_b)` pair slices for layer `m >= 2`.
fn build_hat_mask_pairs(
    params: &BitzParams,
    public: &Public,
    mwords: &[u64],
    prod_vars: usize,
    m: usize,
) -> (Vec<BinExt>, Vec<BinExt>, usize) {
    let (l2, kb) = (params.l2(), params.kb);
    let t = prod_vars - m;
    let b1_pair_vars = hat_b1_pair_vars(kb, prod_vars, m);
    let b1_pairs = 1usize << b1_pair_vars;
    let kj_count = l2 * COORDS;
    let mut ma = vec![BinExt::ONE; kj_count * b1_pairs];
    let mut mb = vec![BinExt::ONE; kj_count * b1_pairs];
    let prod_slice = |j: usize, k: usize, start: usize, end: usize| -> BinExt {
        let hi = end.min(kb);
        let mut acc = BinExt::ONE;
        let base = (k << T_VARS) + (j << (T_VARS + K_VARS));
        for i in start..hi {
            if word_bit(mwords, base + i) {
                acc *= public.sigma_g[i];
            }
        }
        acc
    };
    let rows: Vec<(Vec<BinExt>, Vec<BinExt>)> = par::map_range(kj_count, 8, |kj| {
        let (j, k) = (kj / COORDS, kj % COORDS);
        let mut ra = vec![BinExt::ONE; b1_pairs];
        let mut rb = vec![BinExt::ONE; b1_pairs];
        for y in 0..b1_pairs {
            ra[y] = prod_slice(j, k, (2 * y) << t, (2 * y + 1) << t);
            rb[y] = prod_slice(j, k, (2 * y + 1) << t, (2 * y + 2) << t);
        }
        (ra, rb)
    });
    for (kj, (ra, rb)) in rows.into_iter().enumerate() {
        ma[kj * b1_pairs..(kj + 1) * b1_pairs].copy_from_slice(&ra);
        mb[kj * b1_pairs..(kj + 1) * b1_pairs].copy_from_slice(&rb);
    }
    (ma, mb, b1_pair_vars)
}

/// Build cached compact layers `V_1 ..= V_{m_small}` for `hat_gkr`.
fn build_hat_small_layers(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    mwords: &[u64],
    m_small: usize,
) -> Vec<HatSmallLayer> {
    let prod_vars = params.l1_vars + 1;
    let (l1, l2, kb) = (params.l1(), params.l2(), params.kb);
    let t = prod_vars - m_small;
    let entries = 1usize << (m_small - 1);
    let kj_count = l2 * COORDS;

    // Build `data` (`blind = 0`) at `m_small` directly in-place without intermediate row copies.
    let mut data_top = vec![BinExt::ONE; kj_count * entries];
    if t >= 2 {
        for k in 0..COORDS {
            let nib = build_nibble_table(public, l1, k);
            for_each_rows_mut(&mut data_top, COORDS * entries, 2, |first_j, part| {
                for (dj, j_chunk) in part.chunks_exact_mut(COORDS * entries).enumerate() {
                    let j_base = l1 * (first_j + dj);
                    let dst = &mut j_chunk[k * entries..(k + 1) * entries];
                    for (q, slot) in dst.iter_mut().enumerate() {
                        *slot = data_block_prod(words, j_base, q << t, t, &nib);
                    }
                }
            });
        }
    } else {
        for_each_rows_mut(&mut data_top, entries, 4, |first_kj, part| {
            for (dkj, dst) in part.chunks_exact_mut(entries).enumerate() {
                let kj = first_kj + dkj;
                let (j, k) = (kj / COORDS, kj % COORDS);
                let j_base = l1 * j;
                for (q, slot) in dst.iter_mut().enumerate() {
                    let mut acc = BinExt::ONE;
                    for di in 0..(1usize << t) {
                        let i = (q << t) + di;
                        if word_bit(words, j_base + i) {
                            acc *= public.g_u1[COORDS * i + k];
                        }
                    }
                    *slot = acc;
                }
            }
        });
    }

    // Build `mask` (`blind = 1`) at `m_small`.
    let active_b1 = hat_active_b1_entries(kb, prod_vars, m_small);
    let mut mask_top = vec![BinExt::ONE; kj_count * active_b1];
    let mcols: Vec<Vec<BinExt>> = par::map_range(kj_count, 8, |kj| {
        let (j, k) = (kj / COORDS, kj % COORDS);
        let base = (k << T_VARS) + (j << (T_VARS + K_VARS));
        (0..active_b1)
            .map(|q| {
                let start = q << t;
                let end = ((q + 1) << t).min(kb);
                let mut acc = BinExt::ONE;
                for i in start..end {
                    if word_bit(mwords, base + i) {
                        acc *= public.sigma_g[i];
                    }
                }
                acc
            })
            .collect()
    });
    for (kj, col) in mcols.into_iter().enumerate() {
        mask_top[kj * active_b1..(kj + 1) * active_b1].copy_from_slice(&col);
    }

    // Halve upward from `m_small` down to `1`.
    let mut rev_layers = Vec::with_capacity(m_small);
    rev_layers.push(HatSmallLayer { data: data_top, mask: mask_top, active_b1 });
    for m_prev in (1..m_small).rev() {
        let cur = rev_layers.last().expect("layer");
        let cur_entries = 1usize << m_prev; // entries in `cur.data` per `(j, k)`
        let next_entries = cur_entries / 2;
        let next_data = par::map_range(kj_count * next_entries, 1 << 11, |idx| {
            let (kj, q) = (idx / next_entries, idx % next_entries);
            let base = kj * cur_entries + 2 * q;
            cur.data[base] * cur.data[base + 1]
        });
        let next_b1 = (cur.active_b1 / 2).max(1);
        let next_mask = if cur.active_b1 == 1 {
            // Multiplying `[x, 1]` gives `x`.
            cur.mask.clone()
        } else {
            par::map_range(kj_count * next_b1, 1 << 11, |idx| {
                let (kj, q) = (idx / next_b1, idx % next_b1);
                let base = kj * cur.active_b1 + 2 * q;
                cur.mask[base] * cur.mask[base + 1]
            })
        };
        rev_layers.push(HatSmallLayer { data: next_data, mask: next_mask, active_b1: next_b1 });
    }
    // `rev_layers` holds `[V_{m_small}, V_{m_small-1}, ..., V_1]`; popping yields `V_1, V_2, ...`.
    rev_layers
}

enum HatDataMode {
    Materialized { a: Vec<BinExt>, b: Vec<BinExt>, pairs: usize },
    Streaming { r_bound: Vec<BinExt>, split_s: usize },
}

enum HatOracleState<'a> {
    Sparse {
        params: &'a BitzParams,
        public: &'a Public,
        words: &'a [u64],
        t: usize,
        n_lo: usize,
        s: usize,
        point: Vec<BinExt>,
        eq_prefix: BinExt,
        /// `eq_prefix * eq_table(&point[s..n_lo])`, length `1 << (n_lo - s)`.
        eq_lo: Vec<BinExt>,
        eq_blind: [BinExt; 2],
        eq_k: Vec<BinExt>,
        eq_j: Vec<BinExt>,
        eq_k_pad: BinExt,
        eq_k_act: BinExt,
        data: HatDataMode,
        mask_a: Vec<BinExt>,
        mask_b: Vec<BinExt>,
        b1_pair_vars: usize,
    },
    Dense(DenseOracle),
}

struct HatLayerOracle<'a> {
    vars: usize,
    state: HatOracleState<'a>,
}

impl<'a> HatLayerOracle<'a> {
    /// Layer `m == 1`: `vars = K_VARS + l2_vars`, `A = data`, `B = mask` (both 1 entry per `(j, k)`).
    fn layer1(params: &BitzParams, layer: HatSmallLayer, point: &[BinExt]) -> Self {
        let l2 = params.l2();
        let len = (1 << K_VARS) * l2;
        let mut a = vec![BinExt::ONE; len];
        let mut b = vec![BinExt::ONE; len];
        for j in 0..l2 {
            for k in 0..COORDS {
                let dst = k + (j << K_VARS);
                let src = j * COORDS + k;
                a[dst] = layer.data[src];
                b[dst] = layer.mask[src];
            }
        }
        Self { vars: point.len(), state: HatOracleState::Dense(DenseOracle::new(eq_table(point), a, b)) }
    }

    /// Build dense `(blind, k, j)` oracle once all `n_lo` low product variables are bound.
    fn finish_to_dense(
        l2: usize,
        eq_prefix: BinExt,
        eq_blind: [BinExt; 2],
        eq_k: &[BinExt],
        eq_j: &[BinExt],
        data_a: &[BinExt],
        data_b: &[BinExt],
        mask_a: &[BinExt],
        mask_b: &[BinExt],
    ) -> DenseOracle {
        let len = 2 * (1 << K_VARS) * l2;
        let mut e = vec![BinExt::ZERO; len];
        let mut a = vec![BinExt::ONE; len];
        let mut b = vec![BinExt::ONE; len];
        for j in 0..l2 {
            let ej = eq_prefix * eq_j[j];
            for k in 0..(1 << K_VARS) {
                let ekj = ej * eq_k[k];
                let idx0 = (k << 1) + (j << (1 + K_VARS));
                let idx1 = idx0 + 1;
                e[idx0] = ekj * eq_blind[0];
                e[idx1] = ekj * eq_blind[1];
                if k < COORDS {
                    let kj = j * COORDS + k;
                    a[idx0] = data_a[kj];
                    b[idx0] = data_b[kj];
                    a[idx1] = mask_a[kj];
                    b[idx1] = mask_b[kj];
                }
            }
        }
        DenseOracle::new(e, a, b)
    }

    /// Layer `2 <= m <= m_small` from a cached [`HatSmallLayer`].
    fn from_small(params: &'a BitzParams, public: &'a Public, words: &'a [u64], m: usize, layer: HatSmallLayer, point: &[BinExt]) -> Self {
        let prod_vars = params.l1_vars + 1;
        let l2 = params.l2();
        let kj_count = l2 * COORDS;
        let n_lo = m - 2;
        let pairs = 1usize << n_lo;
        // Split `layer.data` (`2 * pairs` per `(j, k)`) into `(data_a, data_b)` (`pairs` per `(j, k)`).
        let mut data_a = vec![BinExt::ZERO; kj_count * pairs];
        let mut data_b = vec![BinExt::ZERO; kj_count * pairs];
        for kj in 0..kj_count {
            let src = &layer.data[kj * (2 * pairs)..(kj + 1) * (2 * pairs)];
            let da = &mut data_a[kj * pairs..(kj + 1) * pairs];
            let db = &mut data_b[kj * pairs..(kj + 1) * pairs];
            for y in 0..pairs {
                da[y] = src[2 * y];
                db[y] = src[2 * y + 1];
            }
        }
        // Split `layer.mask` into `(mask_a, mask_b)`.
        let b1_pair_vars = hat_b1_pair_vars(params.kb, prod_vars, m);
        let b1_pairs = 1usize << b1_pair_vars;
        let mut mask_a = vec![BinExt::ONE; kj_count * b1_pairs];
        let mut mask_b = vec![BinExt::ONE; kj_count * b1_pairs];
        if layer.active_b1 == 1 {
            debug_assert_eq!(b1_pairs, 1);
            mask_a.copy_from_slice(&layer.mask);
        } else {
            debug_assert_eq!(layer.active_b1, 2 * b1_pairs);
            for kj in 0..kj_count {
                let src = &layer.mask[kj * layer.active_b1..(kj + 1) * layer.active_b1];
                let ma = &mut mask_a[kj * b1_pairs..(kj + 1) * b1_pairs];
                let mb = &mut mask_b[kj * b1_pairs..(kj + 1) * b1_pairs];
                for y in 0..b1_pairs {
                    ma[y] = src[2 * y];
                    mb[y] = src[2 * y + 1];
                }
            }
        }

        let z_blind = point[n_lo];
        let eq_blind = [BinExt::ONE ^ z_blind, z_blind];
        let eq_k = eq_table(&point[n_lo + 1..n_lo + 1 + K_VARS]);
        let eq_j = eq_table(&point[n_lo + 1 + K_VARS..]);
        if n_lo == 0 {
            let dense = Self::finish_to_dense(l2, BinExt::ONE, eq_blind, &eq_k, &eq_j, &data_a, &data_b, &mask_a, &mask_b);
            return Self { vars: point.len(), state: HatOracleState::Dense(dense) };
        }
        let eq_k_pad = eq_k[5] ^ eq_k[6] ^ eq_k[7];
        let eq_k_act = BinExt::ONE ^ eq_k_pad;
        Self {
            vars: point.len(),
            state: HatOracleState::Sparse {
                params,
                public,
                words,
                t: prod_vars - m,
                n_lo,
                s: 0,
                point: point.to_vec(),
                eq_prefix: BinExt::ONE,
                eq_lo: eq_table(&point[..n_lo]),
                eq_blind,
                eq_k,
                eq_j,
                eq_k_pad,
                eq_k_act,
                data: HatDataMode::Materialized { a: data_a, b: data_b, pairs },
                mask_a,
                mask_b,
                b1_pair_vars,
            },
        }
    }

    /// Large layer `m > m_small`: streams the first `split_s = m - m_small` rounds directly from
    /// `words` and transitions to a compact `<= 12.5 MiB` materialized buffer.
    fn streaming(
        params: &'a BitzParams,
        public: &'a Public,
        words: &'a [u64],
        mwords: &[u64],
        m: usize,
        m_small: usize,
        point: &[BinExt],
    ) -> Self {
        let prod_vars = params.l1_vars + 1;
        let n_lo = m - 2;
        let split_s = m - m_small;
        debug_assert!(split_s >= 1 && split_s <= n_lo);
        let (mask_a, mask_b, b1_pair_vars) = build_hat_mask_pairs(params, public, mwords, prod_vars, m);
        let z_blind = point[n_lo];
        let eq_blind = [BinExt::ONE ^ z_blind, z_blind];
        let eq_k = eq_table(&point[n_lo + 1..n_lo + 1 + K_VARS]);
        let eq_j = eq_table(&point[n_lo + 1 + K_VARS..]);
        let eq_k_pad = eq_k[5] ^ eq_k[6] ^ eq_k[7];
        let eq_k_act = BinExt::ONE ^ eq_k_pad;
        Self {
            vars: point.len(),
            state: HatOracleState::Sparse {
                params,
                public,
                words,
                t: prod_vars - m,
                n_lo,
                s: 0,
                point: point.to_vec(),
                eq_prefix: BinExt::ONE,
                eq_lo: eq_table(&point[..n_lo]),
                eq_blind,
                eq_k,
                eq_j,
                eq_k_pad,
                eq_k_act,
                data: HatDataMode::Streaming { r_bound: Vec::with_capacity(split_s), split_s },
                mask_a,
                mask_b,
                b1_pair_vars,
            },
        }
    }
}

/// Fold a slice of `kj_count` contiguous rows of length `rem` in-place to length `rem / 2`.
fn fold_rows_in_place(buf: &mut Vec<BinExt>, kj_count: usize, rem: usize, r: BinExt) {
    let next_rem = rem / 2;
    if kj_count * next_rem <= (1 << 13) {
        let mut dst = 0usize;
        for kj in 0..kj_count {
            let base = kj * rem;
            for y in 0..next_rem {
                let lo = buf[base + 2 * y];
                let hi = buf[base + 2 * y + 1];
                buf[dst] = lo ^ (r * (lo ^ hi));
                dst += 1;
            }
        }
        buf.truncate(kj_count * next_rem);
    } else {
        let next = par::map_range(kj_count * next_rem, 1 << 12, |idx| {
            let (kj, y) = (idx / next_rem, idx % next_rem);
            let base = kj * rem + 2 * y;
            let lo = buf[base];
            lo ^ (r * (lo ^ buf[base + 1]))
        });
        *buf = next;
    }
}

impl LayerProdOracle for HatLayerOracle<'_> {
    fn vars(&self) -> usize {
        self.vars
    }

    fn round_cubic(&mut self) -> [BinExt; 4] {
        match &mut self.state {
            HatOracleState::Dense(d) => d.round_cubic(),
            HatOracleState::Sparse {
                params,
                public,
                words,
                t,
                n_lo,
                s,
                point,
                eq_prefix,
                eq_lo,
                eq_blind,
                eq_k,
                eq_j,
                eq_k_pad,
                eq_k_act,
                data,
                mask_a,
                mask_b,
                b1_pair_vars,
            } => {
                let (l1, l2) = (params.l1(), params.l2());
                let kj_count = l2 * COORDS;
                let z_s = point[*s];
                let e0_s = *eq_prefix * (BinExt::ONE ^ z_s);
                let e1_s = *eq_prefix * z_s;

                // 1. Constant-ONE padding for `k >= 5` (both `blind = 0` and `blind = 1`).
                let mut acc = [e0_s * *eq_k_pad, e1_s * *eq_k_pad, BinExt::ZERO, BinExt::ZERO];

                // 2. `blind = 1` (`k < 5`): compact active prefix + analytical ONE tail.
                if *s < *b1_pair_vars {
                    let rem_b1 = 1usize << (*b1_pair_vars - *s);
                    let half_b1 = rem_b1 / 2;
                    let b1_act = par::fold_range(
                        kj_count,
                        16,
                        || [BinExt::ZERO; 4],
                        |mut local, kj| {
                            let (j, k) = (kj / COORDS, kj % COORDS);
                            let w = eq_blind[1] * eq_k[k] * eq_j[j];
                            let ma = &mask_a[kj * rem_b1..(kj + 1) * rem_b1];
                            let mb = &mask_b[kj * rem_b1..(kj + 1) * rem_b1];
                            let mut sub = [BinExt::ZERO; 4];
                            for y in 0..half_b1 {
                                let p = pair_cubic(eq_lo[2 * y], eq_lo[2 * y + 1], ma[2 * y], ma[2 * y + 1], mb[2 * y], mb[2 * y + 1]);
                                for i in 0..4 {
                                    sub[i] ^= p[i];
                                }
                            }
                            for i in 0..4 {
                                local[i] ^= w * sub[i];
                            }
                            local
                        },
                        |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                    );
                    for i in 0..4 {
                        acc[i] ^= b1_act[i];
                    }
                    let p_top = point[*b1_pair_vars..*n_lo].iter().fold(BinExt::ONE, |a, &z| a * (BinExt::ONE ^ z));
                    let tail_w = (BinExt::ONE ^ p_top) * eq_blind[1] * *eq_k_act;
                    acc[0] ^= e0_s * tail_w;
                    acc[1] ^= e1_s * tail_w;
                } else {
                    // Only index `0` is non-ONE; index `1` and all `y >= 1` are `ONE`.
                    let (e0_0, e1_0) = (eq_lo[0], eq_lo[1]);
                    let b1_zero = par::fold_range(
                        kj_count,
                        64,
                        || [BinExt::ZERO; 4],
                        |mut local, kj| {
                            let (j, k) = (kj / COORDS, kj % COORDS);
                            let w = eq_blind[1] * eq_k[k] * eq_j[j];
                            let p = pair_cubic(e0_0, e1_0, mask_a[kj], BinExt::ONE, mask_b[kj], BinExt::ONE);
                            for i in 0..4 {
                                local[i] ^= w * p[i];
                            }
                            local
                        },
                        |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                    );
                    for i in 0..4 {
                        acc[i] ^= b1_zero[i];
                    }
                    let p_rem = point[*s + 1..*n_lo].iter().fold(BinExt::ONE, |a, &z| a * (BinExt::ONE ^ z));
                    let tail_w = (BinExt::ONE ^ p_rem) * eq_blind[1] * *eq_k_act;
                    acc[0] ^= e0_s * tail_w;
                    acc[1] ^= e1_s * tail_w;
                }

                // 3. `blind = 0` (`k < 5`): either materialized or streamed directly from `words`.
                let b0_acc = match data {
                    HatDataMode::Materialized { a, b, pairs } => {
                        let rem = *pairs;
                        let half = rem / 2;
                        par::fold_range(
                            kj_count,
                            8,
                            || [BinExt::ZERO; 4],
                            |mut local, kj| {
                                let (j, k) = (kj / COORDS, kj % COORDS);
                                let w = eq_blind[0] * eq_k[k] * eq_j[j];
                                let da = &a[kj * rem..(kj + 1) * rem];
                                let db = &b[kj * rem..(kj + 1) * rem];
                                let mut sub = [BinExt::ZERO; 4];
                                for y in 0..half {
                                    let p = pair_cubic(
                                        eq_lo[2 * y],
                                        eq_lo[2 * y + 1],
                                        da[2 * y],
                                        da[2 * y + 1],
                                        db[2 * y],
                                        db[2 * y + 1],
                                    );
                                    for i in 0..4 {
                                        sub[i] ^= p[i];
                                    }
                                }
                                for i in 0..4 {
                                    local[i] ^= w * sub[i];
                                }
                                local
                            },
                            |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                        )
                    }
                    HatDataMode::Streaming { r_bound, .. } => {
                        let eq_r = eq_table(r_bound);
                        let stride = eq_r.len();
                        let half = 1usize << (*n_lo - *s - 1);
                        let mut total = [BinExt::ZERO; 4];
                        for k in 0..COORDS {
                            let lut = StreamLut::build(public, l1, k, *t, &eq_r);
                            let w_k = eq_blind[0] * eq_k[k];
                            let k_acc = par::fold_range(
                                l2,
                                2,
                                || [BinExt::ZERO; 4],
                                |mut local, j| {
                                    let j_base = l1 * j;
                                    let mut sub = [BinExt::ZERO; 4];
                                    for y in 0..half {
                                        let (a0, b0) = lut.eval_pair(words, j_base, 2 * y, stride);
                                        let (a1, b1) = lut.eval_pair(words, j_base, 2 * y + 1, stride);
                                        let p = pair_cubic(eq_lo[2 * y], eq_lo[2 * y + 1], a0, a1, b0, b1);
                                        for i in 0..4 {
                                            sub[i] ^= p[i];
                                        }
                                    }
                                    let wj = eq_j[j];
                                    for i in 0..4 {
                                        local[i] ^= wj * sub[i];
                                    }
                                    local
                                },
                                |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
                            );
                            for i in 0..4 {
                                total[i] ^= w_k * k_acc[i];
                            }
                        }
                        total
                    }
                };
                for i in 0..4 {
                    acc[i] ^= b0_acc[i];
                }
                acc
            }
        }
    }

    fn bind(&mut self, r: BinExt) {
        let transition_dense = match &mut self.state {
            HatOracleState::Dense(d) => {
                d.bind(r);
                return;
            }
            HatOracleState::Sparse {
                params,
                public,
                words,
                t,
                n_lo,
                s,
                point,
                eq_prefix,
                eq_lo,
                eq_blind,
                eq_k,
                eq_j,
                data,
                mask_a,
                mask_b,
                b1_pair_vars,
                ..
            } => {
                let (l1, l2) = (params.l1(), params.l2());
                let kj_count = l2 * COORDS;
                *eq_prefix *= eq1(point[*s], r);
                fold_in_place(eq_lo, r);

                // Fold `blind = 1`.
                if *s < *b1_pair_vars {
                    let rem_b1 = 1usize << (*b1_pair_vars - *s);
                    fold_rows_in_place(mask_a, kj_count, rem_b1, r);
                    fold_rows_in_place(mask_b, kj_count, rem_b1, r);
                } else {
                    for slot in mask_a.iter_mut() {
                        *slot ^= r * (*slot ^ BinExt::ONE);
                    }
                    for slot in mask_b.iter_mut() {
                        *slot ^= r * (*slot ^ BinExt::ONE);
                    }
                }

                // Fold or materialize `blind = 0`.
                let mut materialize_from: Option<Vec<BinExt>> = None;
                match data {
                    HatDataMode::Materialized { a, b, pairs } => {
                        fold_rows_in_place(a, kj_count, *pairs, r);
                        fold_rows_in_place(b, kj_count, *pairs, r);
                        *pairs /= 2;
                    }
                    HatDataMode::Streaming { r_bound, split_s } => {
                        r_bound.push(r);
                        if r_bound.len() == *split_s {
                            materialize_from = Some(core::mem::take(r_bound));
                        }
                    }
                }
                *s += 1;
                if let Some(r_bound) = materialize_from {
                    let eq_r = eq_table(&r_bound);
                    let stride = eq_r.len();
                    let next_pairs = 1usize << (*n_lo - *s);
                    let mut a = vec![BinExt::ZERO; kj_count * next_pairs];
                    let mut b = vec![BinExt::ZERO; kj_count * next_pairs];
                    for k in 0..COORDS {
                        let lut = StreamLut::build(public, l1, k, *t, &eq_r);
                        let per_j: Vec<(Vec<BinExt>, Vec<BinExt>)> = par::map_range(l2, 2, |j| {
                            let j_base = l1 * j;
                            let mut ra = Vec::with_capacity(next_pairs);
                            let mut rb = Vec::with_capacity(next_pairs);
                            for q in 0..next_pairs {
                                let (va, vb) = lut.eval_pair(words, j_base, q, stride);
                                ra.push(va);
                                rb.push(vb);
                            }
                            (ra, rb)
                        });
                        for (j, (ra, rb)) in per_j.into_iter().enumerate() {
                            let kj = j * COORDS + k;
                            a[kj * next_pairs..(kj + 1) * next_pairs].copy_from_slice(&ra);
                            b[kj * next_pairs..(kj + 1) * next_pairs].copy_from_slice(&rb);
                        }
                    }
                    *data = HatDataMode::Materialized { a, b, pairs: next_pairs };
                }

                if *s == *n_lo {
                    let HatDataMode::Materialized { a, b, pairs } = data else {
                        unreachable!("data materialized before n_lo");
                    };
                    debug_assert_eq!(*pairs, 1);
                    Some(Self::finish_to_dense(l2, *eq_prefix, *eq_blind, eq_k, eq_j, a, b, mask_a, mask_b))
                } else {
                    None
                }
            }
        };
        if let Some(dense) = transition_dense {
            self.state = HatOracleState::Dense(dense);
        }
    }

    fn last_round_pairs(&self) -> ([BinExt; 2], [BinExt; 2], [BinExt; 2]) {
        match &self.state {
            HatOracleState::Dense(d) => d.last_round_pairs(),
            HatOracleState::Sparse { .. } => unreachable!("final rounds always run in DenseOracle"),
        }
    }

    fn final_children(&self) -> [BinExt; 2] {
        match &self.state {
            HatOracleState::Dense(d) => d.final_children(),
            HatOracleState::Sparse { .. } => unreachable!("final rounds always run in DenseOracle"),
        }
    }
}

fn hat_m_small(params: &BitzParams, max_small_elems: usize) -> usize {
    let prod_vars = params.l1_vars + 1;
    let kj_count = params.l2() * COORDS;
    let per_kj = (max_small_elems / kj_count).max(2);
    (floor_log2(per_kj) + 1).min(prod_vars).max(2.min(prod_vars))
}

pub(super) fn prove_hat_gkr_plain_with_cap(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    max_small_elems: usize,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    let hat_prod_vars = params.l1_vars + 1;
    let hat_batch_vars = K_VARS + params.l2_vars;
    let m_small = hat_m_small(params, max_small_elems);
    let mut small_layers = build_hat_small_layers(params, public, words, mwords, m_small);
    bitz_gkr::prove_plain_from_layers(claimed, hat_batch_vars, hat_prod_vars, b"bitz/hat-gkr", t, |m, point| {
        if m == 1 {
            HatLayerOracle::layer1(params, small_layers.pop().expect("layer 1"), point)
        } else if m <= m_small {
            HatLayerOracle::from_small(params, public, words, m, small_layers.pop().expect("small layer"), point)
        } else {
            HatLayerOracle::streaming(params, public, words, mwords, m, m_small, point)
        }
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prove_hat_gkr_zk_with_cap(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    masks: &ZkGkrMasks,
    max_small_elems: usize,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    let hat_prod_vars = params.l1_vars + 1;
    let hat_batch_vars = K_VARS + params.l2_vars;
    let m_small = hat_m_small(params, max_small_elems);
    let mut small_layers = build_hat_small_layers(params, public, words, mwords, m_small);
    bitz_gkr::prove_zk_from_layers(claimed, hat_batch_vars, hat_prod_vars, masks, b"bitz/hat-gkr", t, |m, point| {
        if m == 1 {
            HatLayerOracle::layer1(params, small_layers.pop().expect("layer 1"), point)
        } else if m <= m_small {
            HatLayerOracle::from_small(params, public, words, m, small_layers.pop().expect("small layer"), point)
        } else {
            HatLayerOracle::streaming(params, public, words, mwords, m, m_small, point)
        }
    })
}

pub(super) fn prove_hat_gkr_plain(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    prove_hat_gkr_plain_with_cap(params, public, words, mwords, claimed, DEFAULT_SMALL_ELEMS, t)
}

pub(super) fn prove_hat_gkr_zk(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    masks: &ZkGkrMasks,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    prove_hat_gkr_zk_with_cap(params, public, words, mwords, claimed, masks, DEFAULT_SMALL_ELEMS, t)
}

// ------------------------------------------------------------------------------------------------
// Correction-product sparse GKR (no `bases` or `correction_leaves` allocation)
// ------------------------------------------------------------------------------------------------

/// Precomputed `g^(M[c, j, k])` for `(c, j, k)` (`COORDS * l2 * COORDS` elements, `250 KiB` at
/// `log_n = 23`), replacing the `38 MiB` `correction_bases` table.
pub(super) fn corr_base_roots(public: &Public) -> Vec<BinExt> {
    par::map_range(public.m_int.len(), 64, |idx| g_pow_u64(public.m_int[idx]))
}

/// Fill one `256`-entry block `t ∈ 0..256` of `correction_leaves` for `(c, k, j)` into `out` and
/// return `false` if the entire block is identically `BinExt::ONE` (skipped without touching `out`).
#[inline]
fn fill_corr_block(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    c: usize,
    k: usize,
    j: usize,
    out: &mut [BinExt; 256],
) -> bool {
    let base = (k << T_VARS) + (j << (T_VARS + K_VARS));
    if k < COORDS {
        let mut y = g_m[(c * params.l2() + j) * COORDS + k];
        for (tt, slot) in out[..params.kb].iter_mut().enumerate() {
            *slot = if word_bit(mwords, base + tt) { y } else { BinExt::ONE };
            y = y.square();
        }
        out[params.kb..].fill(BinExt::ONE);
        true
    } else if params.eps_slot(c) == (k, j) {
        for (tt, slot) in out[..params.ke].iter_mut().enumerate() {
            *slot = if word_bit(mwords, base + tt) { sigma_gp[tt] } else { BinExt::ONE };
        }
        out[params.ke..].fill(BinExt::ONE);
        true
    } else {
        false
    }
}

/// Build cached compact layers `V_1 ..= V_{m_small}` for `correction_gkr` (`c < COORDS` only).
fn build_corr_small_layers(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    m_small: usize,
) -> Vec<Vec<BinExt>> {
    let mvars = params.mask_vars();
    let t_halve = mvars - m_small;
    let entries_per_c = 1usize << m_small;
    let mut top = vec![BinExt::ONE; COORDS * entries_per_c];

    if t_halve <= T_VARS {
        let per_block = 1usize << (T_VARS - t_halve);
        let group = 1usize << t_halve;
        for c in 0..COORDS {
            let dst_c = &mut top[c * entries_per_c..(c + 1) * entries_per_c];
            for_each_rows_mut(dst_c, per_block, 8, |first_blk, part| {
                let mut buf = [BinExt::ONE; 256];
                for (db, dst) in part.chunks_exact_mut(per_block).enumerate() {
                    let blk = first_blk + db;
                    let (k, j) = (blk & 7, blk >> K_VARS);
                    if fill_corr_block(params, g_m, sigma_gp, mwords, c, k, j, &mut buf) {
                        for (q, slot) in dst.iter_mut().enumerate() {
                            *slot = buf[q * group..(q + 1) * group].iter().copied().fold(BinExt::ONE, |a, x| a * x);
                        }
                    }
                }
            });
        }
    } else {
        // Each entry of `V_{m_small}` covers `blocks_per_entry = 1 << (t_halve - 8)` whole blocks.
        let blocks_per_entry = 1usize << (t_halve - T_VARS);
        for c in 0..COORDS {
            let vals: Vec<BinExt> = par::map_range(entries_per_c, 2, |q| {
                let mut acc = BinExt::ONE;
                let mut buf = [BinExt::ONE; 256];
                for db in 0..blocks_per_entry {
                    let blk = q * blocks_per_entry + db;
                    let (k, j) = (blk & 7, blk >> K_VARS);
                    if fill_corr_block(params, g_m, sigma_gp, mwords, c, k, j, &mut buf) {
                        for &x in &buf {
                            acc *= x;
                        }
                    }
                }
                acc
            });
            top[c * entries_per_c..(c + 1) * entries_per_c].copy_from_slice(&vals);
        }
    }

    let mut rev_layers = Vec::with_capacity(m_small);
    rev_layers.push(top);
    for m_prev in (1..m_small).rev() {
        let cur = rev_layers.last().expect("layer");
        let cur_e = 1usize << (m_prev + 1);
        let next_e = 1usize << m_prev;
        let next = par::map_range(COORDS * next_e, 1 << 11, |idx| {
            let (c, q) = (idx / next_e, idx % next_e);
            let base = c * cur_e + 2 * q;
            cur[base] * cur[base + 1]
        });
        rev_layers.push(next);
    }
    rev_layers
}

enum CorrDataMode {
    Materialized { a: Vec<BinExt>, b: Vec<BinExt>, pairs: usize },
    Streaming { r_bound: Vec<BinExt>, split_s: usize },
}

enum CorrOracleState<'a> {
    Sparse {
        params: &'a BitzParams,
        g_m: &'a [BinExt],
        sigma_gp: &'a [BinExt],
        mwords: &'a [u64],
        t_halve: usize,
        n_lo: usize,
        s: usize,
        point: Vec<BinExt>,
        eq_prefix: BinExt,
        /// Factored low `eq`: when streaming, `eq_t` has length `1 << (T_VARS - 1 - t_halve - s)`
        /// (`<= 128`) and `eq_kj` has length `blocks` (`<= 2048`), avoiding a `2^18` dense `eq`
        /// table. When materialized, `eq_lo` has length `1 << (n_lo - s)`.
        eq_lo: Vec<BinExt>,
        eq_c: Vec<BinExt>,
        eq_c_pad: BinExt,
        data: CorrDataMode,
    },
    Dense(DenseOracle),
}

struct CorrLayerOracle<'a> {
    vars: usize,
    state: CorrOracleState<'a>,
}

impl<'a> CorrLayerOracle<'a> {
    fn finish_to_dense(eq_prefix: BinExt, eq_c: &[BinExt], a_c: &[BinExt], b_c: &[BinExt]) -> DenseOracle {
        let mut e = vec![BinExt::ZERO; 1 << K_VARS];
        let mut a = vec![BinExt::ONE; 1 << K_VARS];
        let mut b = vec![BinExt::ONE; 1 << K_VARS];
        for c in 0..(1 << K_VARS) {
            e[c] = eq_prefix * eq_c[c];
            if c < COORDS {
                a[c] = a_c[c];
                b[c] = b_c[c];
            }
        }
        DenseOracle::new(e, a, b)
    }

    fn from_small(
        params: &'a BitzParams,
        g_m: &'a [BinExt],
        sigma_gp: &'a [BinExt],
        mwords: &'a [u64],
        m: usize,
        layer: Vec<BinExt>,
        point: &[BinExt],
    ) -> Self {
        let mvars = params.mask_vars();
        let n_lo = m - 1;
        let pairs = 1usize << n_lo;
        let mut a = vec![BinExt::ZERO; COORDS * pairs];
        let mut b = vec![BinExt::ZERO; COORDS * pairs];
        for c in 0..COORDS {
            let src = &layer[c * (2 * pairs)..(c + 1) * (2 * pairs)];
            let da = &mut a[c * pairs..(c + 1) * pairs];
            let db = &mut b[c * pairs..(c + 1) * pairs];
            for y in 0..pairs {
                da[y] = src[2 * y];
                db[y] = src[2 * y + 1];
            }
        }
        let eq_c = eq_table(&point[n_lo..]);
        if n_lo == 0 {
            return Self { vars: point.len(), state: CorrOracleState::Dense(Self::finish_to_dense(BinExt::ONE, &eq_c, &a, &b)) };
        }
        let eq_c_pad = eq_c[5] ^ eq_c[6] ^ eq_c[7];
        Self {
            vars: point.len(),
            state: CorrOracleState::Sparse {
                params,
                g_m,
                sigma_gp,
                mwords,
                t_halve: mvars - m,
                n_lo,
                s: 0,
                point: point.to_vec(),
                eq_prefix: BinExt::ONE,
                eq_lo: eq_table(&point[..n_lo]),
                eq_c,
                eq_c_pad,
                data: CorrDataMode::Materialized { a, b, pairs },
            },
        }
    }

    fn streaming(
        params: &'a BitzParams,
        g_m: &'a [BinExt],
        sigma_gp: &'a [BinExt],
        mwords: &'a [u64],
        m: usize,
        m_small: usize,
        point: &[BinExt],
    ) -> Self {
        let mvars = params.mask_vars();
        let n_lo = m - 1;
        let split_s = m - m_small;
        let t_halve = mvars - m;
        // Guarantee each `(k, j)` block contains at least `2` pairs during every streaming round.
        debug_assert!(t_halve < T_VARS && split_s <= T_VARS - 1 - t_halve);
        let eq_c = eq_table(&point[n_lo..]);
        let eq_c_pad = eq_c[5] ^ eq_c[6] ^ eq_c[7];
        Self {
            vars: point.len(),
            state: CorrOracleState::Sparse {
                params,
                g_m,
                sigma_gp,
                mwords,
                t_halve,
                n_lo,
                s: 0,
                point: point.to_vec(),
                eq_prefix: BinExt::ONE,
                eq_lo: Vec::new(), // factored on the fly while streaming; built at transition
                eq_c,
                eq_c_pad,
                data: CorrDataMode::Streaming { r_bound: Vec::with_capacity(split_s), split_s },
            },
        }
    }
}

/// Halve a `256`-entry block `t_halve` times in-place (`len = 256 >> t_halve`) and fold the
/// `(a, b)` pairs across `eq_r` (`stride = eq_r.len()`) into `out_a`, `out_b` (`len / (2*stride)`).
#[inline]
fn halve_and_fold_corr_block(buf: &mut [BinExt; 256], t_halve: usize, eq_r: &[BinExt], out_a: &mut [BinExt], out_b: &mut [BinExt]) {
    let mut len = 256usize;
    for _ in 0..t_halve {
        let half = len / 2;
        for i in 0..half {
            buf[i] = buf[2 * i] * buf[2 * i + 1];
        }
        len = half;
    }
    let stride = eq_r.len();
    let out_len = len / (2 * stride);
    for q in 0..out_len {
        let mut va = BinExt::ZERO;
        let mut vb = BinExt::ZERO;
        let base = 2 * q * stride;
        for (u, &er) in eq_r.iter().enumerate() {
            va ^= er * buf[base + 2 * u];
            vb ^= er * buf[base + 2 * u + 1];
        }
        out_a[q] = va;
        out_b[q] = vb;
    }
}

impl LayerProdOracle for CorrLayerOracle<'_> {
    fn vars(&self) -> usize {
        self.vars
    }

    fn round_cubic(&mut self) -> [BinExt; 4] {
        match &mut self.state {
            CorrOracleState::Dense(d) => d.round_cubic(),
            CorrOracleState::Sparse {
                params,
                g_m,
                sigma_gp,
                mwords,
                t_halve,
                n_lo,
                s,
                point,
                eq_prefix,
                eq_lo,
                eq_c,
                eq_c_pad,
                data,
            } => {
                let z_s = point[*s];
                let e0_s = *eq_prefix * (BinExt::ONE ^ z_s);
                let e1_s = *eq_prefix * z_s;
                let mut acc = [e0_s * *eq_c_pad, e1_s * *eq_c_pad, BinExt::ZERO, BinExt::ZERO];

                let active = match data {
                    CorrDataMode::Materialized { a, b, pairs } => {
                        let rem = *pairs;
                        let half = rem / 2;
                        let mut total = [BinExt::ZERO; 4];
                        for c in 0..COORDS {
                            let da = &a[c * rem..(c + 1) * rem];
                            let db = &b[c * rem..(c + 1) * rem];
                            let sub = par::fold_range(
                                half,
                                1 << 11,
                                || [BinExt::ZERO; 4],
                                |mut local, y| {
                                    let p = pair_cubic(
                                        eq_lo[2 * y],
                                        eq_lo[2 * y + 1],
                                        da[2 * y],
                                        da[2 * y + 1],
                                        db[2 * y],
                                        db[2 * y + 1],
                                    );
                                    for i in 0..4 {
                                        local[i] ^= p[i];
                                    }
                                    local
                                },
                                |p, q| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2], p[3] ^ q[3]],
                            );
                            let wc = eq_c[c];
                            for i in 0..4 {
                                total[i] ^= wc * sub[i];
                            }
                        }
                        total
                    }
                    CorrDataMode::Streaming { r_bound, .. } => {
                        let eq_r = eq_table(r_bound);
                        let t_rem_vars = (T_VARS - 1 - *t_halve) - *s;
                        let eq_t = eq_table(&point[*s..*s + t_rem_vars]);
                        let eq_kj = eq_table(&point[*s + t_rem_vars..*n_lo]);
                        let blocks = eq_kj.len();
                        let per_block = 1usize << t_rem_vars;
                        let half_block = per_block / 2;
                        let mut total = [BinExt::ZERO; 4];
                        for c in 0..COORDS {
                            let c_acc = par::fold_range(
                                blocks,
                                8,
                                || [BinExt::ZERO; 4],
                                |mut local, blk| {
                                    let (k, j) = (blk & 7, blk >> K_VARS);
                                    let w_blk = eq_kj[blk];
                                    let mut buf = [BinExt::ONE; 256];
                                    if !fill_corr_block(params, g_m, sigma_gp, mwords, c, k, j, &mut buf) {
                                        // Entire block is `ONE`: `c0 += w_blk * (1 + z_s)`, `eval1 += w_blk * z_s`.
                                        local[0] ^= w_blk * (BinExt::ONE ^ z_s);
                                        local[1] ^= w_blk * z_s;
                                        return local;
                                    }
                                    let mut fa = [BinExt::ZERO; 128];
                                    let mut fb = [BinExt::ZERO; 128];
                                    halve_and_fold_corr_block(&mut buf, *t_halve, &eq_r, &mut fa[..per_block], &mut fb[..per_block]);
                                    let mut sub = [BinExt::ZERO; 4];
                                    for y in 0..half_block {
                                        let p = pair_cubic(
                                            eq_t[2 * y],
                                            eq_t[2 * y + 1],
                                            fa[2 * y],
                                            fa[2 * y + 1],
                                            fb[2 * y],
                                            fb[2 * y + 1],
                                        );
                                        for i in 0..4 {
                                            sub[i] ^= p[i];
                                        }
                                    }
                                    for i in 0..4 {
                                        local[i] ^= w_blk * sub[i];
                                    }
                                    local
                                },
                                |p, q| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2], p[3] ^ q[3]],
                            );
                            let wc = *eq_prefix * eq_c[c];
                            for i in 0..4 {
                                total[i] ^= wc * c_acc[i];
                            }
                        }
                        total
                    }
                };
                for i in 0..4 {
                    acc[i] ^= active[i];
                }
                acc
            }
        }
    }

    fn bind(&mut self, r: BinExt) {
        let transition_dense = match &mut self.state {
            CorrOracleState::Dense(d) => {
                d.bind(r);
                return;
            }
            CorrOracleState::Sparse {
                params,
                g_m,
                sigma_gp,
                mwords,
                t_halve,
                n_lo,
                s,
                point,
                eq_prefix,
                eq_lo,
                eq_c,
                data,
                ..
            } => {
                *eq_prefix *= eq1(point[*s], r);
                let mut materialize_from: Option<Vec<BinExt>> = None;
                match data {
                    CorrDataMode::Materialized { a, b, pairs } => {
                        fold_in_place(eq_lo, r);
                        fold_rows_in_place(a, COORDS, *pairs, r);
                        fold_rows_in_place(b, COORDS, *pairs, r);
                        *pairs /= 2;
                    }
                    CorrDataMode::Streaming { r_bound, split_s } => {
                        r_bound.push(r);
                        if r_bound.len() == *split_s {
                            materialize_from = Some(core::mem::take(r_bound));
                        }
                    }
                }
                *s += 1;
                if let Some(r_bound) = materialize_from {
                    let eq_r = eq_table(&r_bound);
                    let next_pairs = 1usize << (*n_lo - *s);
                    let t_rem_vars = (T_VARS - 1 - *t_halve) - *s;
                    let per_block = 1usize << t_rem_vars;
                    let blocks = 1usize << (K_VARS + params.l2_vars);
                    debug_assert_eq!(blocks * per_block, next_pairs);
                    let mut a = vec![BinExt::ONE; COORDS * next_pairs];
                    let mut b = vec![BinExt::ONE; COORDS * next_pairs];
                    for c in 0..COORDS {
                        let block_vals: Vec<Option<(Vec<BinExt>, Vec<BinExt>)>> = par::map_range(blocks, 8, |blk| {
                            let (k, j) = (blk & 7, blk >> K_VARS);
                            let mut buf = [BinExt::ONE; 256];
                            if !fill_corr_block(params, g_m, sigma_gp, mwords, c, k, j, &mut buf) {
                                return None;
                            }
                            let mut fa = vec![BinExt::ZERO; per_block];
                            let mut fb = vec![BinExt::ZERO; per_block];
                            halve_and_fold_corr_block(&mut buf, *t_halve, &eq_r, &mut fa, &mut fb);
                            Some((fa, fb))
                        });
                        let da = &mut a[c * next_pairs..(c + 1) * next_pairs];
                        let db = &mut b[c * next_pairs..(c + 1) * next_pairs];
                        for (blk, opt) in block_vals.into_iter().enumerate() {
                            if let Some((fa, fb)) = opt {
                                da[blk * per_block..(blk + 1) * per_block].copy_from_slice(&fa);
                                db[blk * per_block..(blk + 1) * per_block].copy_from_slice(&fb);
                            }
                        }
                    }
                    // Build `eq_lo = eq_prefix * eq_table(&point[s..n_lo])`.
                    let mut el = eq_table(&point[*s..*n_lo]);
                    let ep = *eq_prefix;
                    for slot in &mut el {
                        *slot *= ep;
                    }
                    *eq_lo = el;
                    *data = CorrDataMode::Materialized { a, b, pairs: next_pairs };
                }

                if *s == *n_lo {
                    let CorrDataMode::Materialized { a, b, pairs } = data else {
                        unreachable!("corr data materialized before n_lo");
                    };
                    debug_assert_eq!(*pairs, 1);
                    Some(Self::finish_to_dense(*eq_prefix, eq_c, a, b))
                } else {
                    None
                }
            }
        };
        if let Some(dense) = transition_dense {
            self.state = CorrOracleState::Dense(dense);
        }
    }

    fn last_round_pairs(&self) -> ([BinExt; 2], [BinExt; 2], [BinExt; 2]) {
        match &self.state {
            CorrOracleState::Dense(d) => d.last_round_pairs(),
            CorrOracleState::Sparse { .. } => unreachable!("final rounds always run in DenseOracle"),
        }
    }

    fn final_children(&self) -> [BinExt; 2] {
        match &self.state {
            CorrOracleState::Dense(d) => d.final_children(),
            CorrOracleState::Sparse { .. } => unreachable!("final rounds always run in DenseOracle"),
        }
    }
}

fn corr_m_small(params: &BitzParams, max_small_elems: usize) -> usize {
    let mvars = params.mask_vars();
    let per_c = (max_small_elems / COORDS).max(2);
    // Streaming requires `m_small >= mvars - (T_VARS - 1)` so every 256-leaf block contains `>= 2`
    // pairs at `m_small + 1` (guaranteed whenever `per_c >= 2^(mvars - 7)`, i.e. `l2 <= 2^12`).
    let min_stream_m = mvars.saturating_sub(T_VARS - 1).max(1);
    floor_log2(per_c).max(min_stream_m).min(mvars).max(1)
}

pub(super) fn prove_corr_gkr_plain_with_cap(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    max_small_elems: usize,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    let mvars = params.mask_vars();
    let m_small = corr_m_small(params, max_small_elems);
    let mut small_layers = build_corr_small_layers(params, g_m, sigma_gp, mwords, m_small);
    bitz_gkr::prove_plain_from_layers(claimed, K_VARS, mvars, b"bitz/correction-gkr", t, |m, point| {
        if m <= m_small {
            CorrLayerOracle::from_small(params, g_m, sigma_gp, mwords, m, small_layers.pop().expect("small layer"), point)
        } else {
            CorrLayerOracle::streaming(params, g_m, sigma_gp, mwords, m, m_small, point)
        }
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prove_corr_gkr_zk_with_cap(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    masks: &ZkGkrMasks,
    max_small_elems: usize,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    let mvars = params.mask_vars();
    let m_small = corr_m_small(params, max_small_elems);
    let mut small_layers = build_corr_small_layers(params, g_m, sigma_gp, mwords, m_small);
    bitz_gkr::prove_zk_from_layers(claimed, K_VARS, mvars, masks, b"bitz/correction-gkr", t, |m, point| {
        if m <= m_small {
            CorrLayerOracle::from_small(params, g_m, sigma_gp, mwords, m, small_layers.pop().expect("small layer"), point)
        } else {
            CorrLayerOracle::streaming(params, g_m, sigma_gp, mwords, m, m_small, point)
        }
    })
}

pub(super) fn prove_corr_gkr_plain(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    prove_corr_gkr_plain_with_cap(params, g_m, sigma_gp, mwords, claimed, DEFAULT_SMALL_ELEMS, t)
}

pub(super) fn prove_corr_gkr_zk(
    params: &BitzParams,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    mwords: &[u64],
    claimed: Vec<BinExt>,
    masks: &ZkGkrMasks,
    t: &mut BinTranscript,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    prove_corr_gkr_zk_with_cap(params, g_m, sigma_gp, mwords, claimed, masks, DEFAULT_SMALL_ELEMS, t)
}
