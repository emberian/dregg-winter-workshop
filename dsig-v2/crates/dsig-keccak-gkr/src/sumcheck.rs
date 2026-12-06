//! Bitsliced characteristic-2 sumchecks for the main `chi` layer and the 11-bit linear wiring.
//!
//! Variable binding order in `prove_main`:
//! * First the `m = log2 B'` instance variables `b_0, ..., b_{m-1}`:
//!   - Rounds `0 .. min(m, 6)` run **directly on `[u64; 1600]` bitsliced blocks** using L1 byte
//!     lookup tables (`val_lut`), with lazy `u128` XOR accumulation across all 1,600 state bits.
//!   - Only after `min(m, 6)` rounds (`64x` size reduction!) are the three folded `BinExt` tables
//!     `(W_0, W_1, W_2)` materialized at size `2^(m - min(m, 6)) * 2048` (skipping `1600..2048`).
//! * Then the `11` row variables `j_0, ..., j_{10}`.
//!
//! Because Gruen's `eq(r_k, X)` factor is pulled out and `chi` has degree 2 (`(w0 ^ w2) ^ (w1 * w2)`),
//! every main round sends **2** `BinExt` elements `[c1, c2]` (`c0 = claim ^ r_k * (c1 ^ c2)`).
//! Every wiring round (`sum_{u in {0,1}^11} K(u) * V(u) = wclaim`) sends **2** `BinExt` elements
//! `[c0, c2]` (`c1 = wclaim ^ c2` in characteristic 2, with zero divisions).

use dsig_binfield::ext::{dot, pair_products_c02, weighted_pair_products};
use dsig_binfield::poly::{eq_table, fold};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;

use dsig_field::keccak::bitsliced::{Block, chi_inputs};
use crate::layout::{ROW_VARS, ROWS, STATE_BITS, Trace};

/// Extract even-indexed bits (`0, 2, ..., 62`) of `x` into `u32`.
#[inline(always)]
fn even_bits(mut x: u64) -> u32 {
    x &= 0x5555_5555_5555_5555;
    x = (x | (x >> 1)) & 0x3333_3333_3333_3333;
    x = (x | (x >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
    x = (x | (x >> 4)) & 0x00ff_00ff_00ff_00ff;
    x = (x | (x >> 8)) & 0x0000_ffff_0000_ffff;
    (x | (x >> 16)) as u32
}

/// The `k = 0` round of the main sumcheck on one 64-instance block: the round's lane pairs are
/// the even/odd bits of every trace word, split by SWAR, and the `eq` weights over the remaining
/// lane variables are read from byte lookup tables. Shared by the prover and by the GPU kernel's
/// CPU reference.
pub struct FirstLaneRound {
    eq_x: Vec<BinExt>,
    eq_sub: Vec<BinExt>,
    valid_mask: u32,
}

impl FirstLaneRound {
    /// `rx` binds the 11 row variables; `rb_lanes` the lane variables after the first (at most
    /// five: `2^|rb_lanes|` pairs per word).
    pub fn new(rx: &[BinExt], rb_lanes: &[BinExt]) -> Self {
        assert!(rx.len() == ROW_VARS && rb_lanes.len() <= 5);
        let pairs = 1usize << rb_lanes.len();
        let eq_sub = eq_table(rb_lanes);
        let valid_mask = if pairs == 32 { u32::MAX } else { (1u32 << pairs) - 1 };
        Self { eq_x: eq_table(rx), eq_sub, valid_mask }
    }

    /// `(c0, c1, c2)` of the block with chi operands `(w0, w1, w2)`, before the block's `eq`
    /// weight; `c1` (the direct sum at 1) only when `need_c1`, else zero.
    ///
    /// Swaps the `j in 0..1600` and `q in 0..pairs` sums: accumulates `eq_x[j]` into at most 32
    /// per-pair XOR buckets (zero field multiplications in the 1600-row loop), then contracts once
    /// against `eq_sub` via a single SIMD `dot` (at most 64 muls instead of 3,200).
    pub fn block_sums(&self, w0: &Block, w1: &Block, w2: &Block, need_c1: bool) -> (BinExt, BinExt, BinExt) {
        let pairs = self.eq_sub.len();
        let mut acc0 = [BinExt::ZERO; 32];
        let mut acc2 = [BinExt::ZERO; 32];
        if !need_c1 {
            for j in 0..STATE_BITS {
                let ex = self.eq_x[j];
                let (w0e, w1e, w2e) = (even_bits(w0[j]), even_bits(w1[j]), even_bits(w2[j]));
                let (w1o, w2o) = (even_bits(w1[j] >> 1), even_bits(w2[j] >> 1));
                let mut m0 = ((w0e ^ w2e) ^ (w1e & w2e)) & self.valid_mask;
                let mut m2 = ((w1e ^ w1o) & (w2e ^ w2o)) & self.valid_mask;
                while m0 != 0 {
                    let q = m0.trailing_zeros() as usize;
                    acc0[q] ^= ex;
                    m0 &= m0 - 1;
                }
                while m2 != 0 {
                    let q = m2.trailing_zeros() as usize;
                    acc2[q] ^= ex;
                    m2 &= m2 - 1;
                }
            }
            (dot(&acc0[..pairs], &self.eq_sub), BinExt::ZERO, dot(&acc2[..pairs], &self.eq_sub))
        } else {
            let mut acc1 = [BinExt::ZERO; 32];
            for j in 0..STATE_BITS {
                let ex = self.eq_x[j];
                let (w0e, w0o) = (even_bits(w0[j]), even_bits(w0[j] >> 1));
                let (w1e, w1o) = (even_bits(w1[j]), even_bits(w1[j] >> 1));
                let (w2e, w2o) = (even_bits(w2[j]), even_bits(w2[j] >> 1));
                let m0 = ((w0e ^ w2e) ^ (w1e & w2e)) & self.valid_mask;
                let m2 = ((w1e ^ w1o) & (w2e ^ w2o)) & self.valid_mask;
                let m1 = ((w0o ^ w2o) ^ (w1o & w2o)) & self.valid_mask;
                let mut m0w = m0;
                while m0w != 0 {
                    let q = m0w.trailing_zeros() as usize;
                    acc0[q] ^= ex;
                    m0w &= m0w - 1;
                }
                let mut m2w = m2;
                while m2w != 0 {
                    let q = m2w.trailing_zeros() as usize;
                    acc2[q] ^= ex;
                    m2w &= m2w - 1;
                }
                let mut m1w = m0 ^ m1 ^ m2;
                while m1w != 0 {
                    let q = m1w.trailing_zeros() as usize;
                    acc1[q] ^= ex;
                    m1w &= m1w - 1;
                }
            }
            (
                dot(&acc0[..pairs], &self.eq_sub),
                dot(&acc1[..pairs], &self.eq_sub),
                dot(&acc2[..pairs], &self.eq_sub),
            )
        }
    }
}

#[inline(always)]
fn send_main_round(
    c0: BinExt,
    c1_direct: Option<BinExt>,
    c2: BinExt,
    r_target: BinExt,
    cur_claim: BinExt,
    t: &mut BinTranscript,
    out: &mut Vec<BinExt>,
) -> (BinExt, BinExt) {
    let c1 = if r_target != BinExt::ZERO {
        ((cur_claim ^ c0) * r_target.inverse()) ^ c2
    } else {
        c1_direct.expect("c1 supplied when r_target == 0")
    };
    out.extend_from_slice(&[c1, c2]);
    t.absorb_ext(b"keccak-gkr/main", &[c1, c2]);
    let rho = t.challenge_ext();
    let next = c0 ^ (rho * (c1 ^ (rho * c2)));
    (rho, next)
}

/// Byte lookup tables mapping an `h`-bit chunk (`h = 1 << k`, `k in 1..=5`) to
/// `sum_{u=0..h-1} bit(chunk, u) * eq_bound[u]`.
struct LaneLut {
    bytes: usize,
    tab: [[BinExt; 256]; 4],
}

impl LaneLut {
    fn new(rho_bound: &[BinExt]) -> Self {
        let k = rho_bound.len();
        let h = 1usize << k;
        let eq = eq_table(rho_bound);
        let bytes = h.div_ceil(8);
        let mut tab = [[BinExt::ZERO; 256]; 4];
        for b in 0..bytes {
            let valid = (h - 8 * b).min(8);
            for m in 1usize..(1 << valid) {
                let bit = m.trailing_zeros() as usize;
                tab[b][m] = tab[b][m & (m - 1)] ^ eq[8 * b + bit];
            }
        }
        Self { bytes, tab }
    }

    #[inline(always)]
    fn eval(&self, chunk: u64) -> BinExt {
        match self.bytes {
            1 => self.tab[0][(chunk & 0xff) as usize],
            2 => self.tab[0][(chunk & 0xff) as usize] ^ self.tab[1][((chunk >> 8) & 0xff) as usize],
            _ => {
                let b = (chunk as u32).to_le_bytes();
                self.tab[0][b[0] as usize]
                    ^ self.tab[1][b[1] as usize]
                    ^ self.tab[2][b[2] as usize]
                    ^ self.tab[3][b[3] as usize]
            }
        }
    }
}

/// Run the main degree-2 sumcheck of layer `layer_idx` (`1..=trace.rounds`).
/// `point` has layout `(r_x[0..11], r_b[0..m])`; binds `b_0..b_{m-1}` first, then `j_0..j_{10}`,
/// and returns `(rho_x, rho_b)` together with `[W_0(rho), W_1(rho), W_2(rho)]`.
pub(crate) fn prove_main(
    trace: &Trace,
    layer_idx: usize,
    rx_target: &[BinExt],
    rb_target: &[BinExt],
    mut cur_claim: BinExt,
    t: &mut BinTranscript,
    out: &mut Vec<BinExt>,
) -> (Vec<BinExt>, Vec<BinExt>, [BinExt; 3]) {
    let m = rb_target.len();
    let lane_vars = m.min(6);
    let blk_vars = m - lane_vars;
    let num_blocks = 1usize << blk_vars;
    debug_assert_eq!(trace.blocks.len(), num_blocks);

    let eq_x = eq_table(rx_target);
    let eq_blk_full = eq_table(&rb_target[lane_vars..]);

    // Precompute `(w0, w1, w2)` per 64-instance block in parallel (`38.4 KiB` per block).
    let block_chi: Vec<(Block, Block, Block)> =
        par::map_range(num_blocks, 4, |g| chi_inputs(&trace.blocks[g][layer_idx - 1]));

    let mut rho_b: Vec<BinExt> = Vec::with_capacity(m);

    // Phase 1: `k = 0 .. lane_vars` directly on bitsliced `u64` lanes.
    for k in 0..lane_vars {
        let eq_sub = eq_table(&rb_target[k + 1..lane_vars]);
        let need_c1 = rb_target[k] == BinExt::ZERO;

        let (c0, c1_opt, c2) = if k == 0 {
            // 32 pairs (or `2^(lane_vars - 1)` when `m < 6`) extracted via SWAR `even_bits`.
            let first = FirstLaneRound::new(rx_target, &rb_target[1..lane_vars]);
            par::fold_range(
                num_blocks,
                4,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let (b0, b1, b2) = first.block_sums(w0, w1, w2, need_c1);
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1 ^ (b1 * wg), a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else if !need_c1 && k == 1 {
            // `h = 2`: `lut(u) = u0*E0 + u1*E1`, so `lut(u)*lut(v)` lies in the 3-element symmetric
            // product basis `[E0^2, E1^2, E0*E1]`. Bucket `eq_x[j]` per chunk `q` (zero muls inside
            // the 1600-row loop) and contract once per chunk (128 muls/block vs 105,600).
            let eq_lanes = eq_table(&rho_b);
            let prod_basis = [eq_lanes[0].square(), eq_lanes[1].square(), eq_lanes[0] * eq_lanes[1]];
            let chunks = 1usize << (lane_vars - 2);
            const PAIR2: [u8; 16] = {
                let mut t = [0u8; 16];
                let mut i = 0usize;
                while i < 16 {
                    let u = i & 3;
                    let v = i >> 2;
                    let d = (u & v) as u8;
                    let x = (((u & 1) & (v >> 1)) ^ ((u >> 1) & (v & 1))) as u8;
                    t[i] = d | (x << 2);
                    i += 1;
                }
                t
            };
            par::fold_range(
                num_blocks,
                2,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let mut q0 = [BinExt::ZERO; 16];
                    let mut q2 = [BinExt::ZERO; 16];
                    for q in 0..chunks {
                        let sh = q * 4;
                        let mut lin0 = [BinExt::ZERO; 2];
                        let mut pr0 = [BinExt::ZERO; 3];
                        let mut pr2 = [BinExt::ZERO; 3];
                        for j in 0..STATE_BITS {
                            let ex = eq_x[j];
                            let w02_lo = ((w0[j] ^ w2[j]) >> sh) & 3;
                            let w1_n = (w1[j] >> sh) & 15;
                            let w2_n = (w2[j] >> sh) & 15;
                            let w1_lo = (w1_n & 3) as usize;
                            let w2_lo = (w2_n & 3) as usize;
                            let w1_d = ((w1_n ^ (w1_n >> 2)) & 3) as usize;
                            let w2_d = ((w2_n ^ (w2_n >> 2)) & 3) as usize;
                            if (w02_lo & 1) != 0 {
                                lin0[0] ^= ex;
                            }
                            if (w02_lo & 2) != 0 {
                                lin0[1] ^= ex;
                            }
                            let mut m0 = PAIR2[w1_lo | (w2_lo << 2)];
                            while m0 != 0 {
                                let idx = m0.trailing_zeros() as usize;
                                pr0[idx] ^= ex;
                                m0 &= m0 - 1;
                            }
                            let mut m2 = PAIR2[w1_d | (w2_d << 2)];
                            while m2 != 0 {
                                let idx = m2.trailing_zeros() as usize;
                                pr2[idx] ^= ex;
                                m2 &= m2 - 1;
                            }
                        }
                        q0[q] = dot(&lin0, &eq_lanes) ^ dot(&pr0, &prod_basis);
                        q2[q] = dot(&pr2, &prod_basis);
                    }
                    let b0 = dot(&q0[..chunks], &eq_sub);
                    let b2 = dot(&q2[..chunks], &eq_sub);
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1, a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else if !need_c1 && k == 2 {
            // `h = 4`: 4 linear + 10 symmetric products `E_a * E_b` (`0 <= a <= b < 4`).
            // 192 muls/block vs 54,400!
            let eq_lanes = eq_table(&rho_b);
            let mut prod_basis = [BinExt::ZERO; 10];
            for a in 0..4 {
                prod_basis[a] = eq_lanes[a].square();
            }
            let mut p_idx = 4usize;
            for a in 0..4 {
                for b in a + 1..4 {
                    prod_basis[p_idx] = eq_lanes[a] * eq_lanes[b];
                    p_idx += 1;
                }
            }
            let chunks = 1usize << (lane_vars - 3);
            const PAIR4: [u16; 256] = {
                let mut t = [0u16; 256];
                let mut i = 0usize;
                while i < 256 {
                    let u = i & 15;
                    let v = i >> 4;
                    let mut mask = (u & v) as u16;
                    let mut bit = 4usize;
                    let mut a = 0usize;
                    while a < 4 {
                        let mut b = a + 1;
                        while b < 4 {
                            let c = (((u >> a) & (v >> b)) ^ ((u >> b) & (v >> a))) & 1;
                            mask |= (c as u16) << bit;
                            bit += 1;
                            b += 1;
                        }
                        a += 1;
                    }
                    t[i] = mask;
                    i += 1;
                }
                t
            };
            par::fold_range(
                num_blocks,
                2,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let mut q0 = [BinExt::ZERO; 8];
                    let mut q2 = [BinExt::ZERO; 8];
                    for q in 0..chunks {
                        let sh = q * 8;
                        let mut lin0 = [BinExt::ZERO; 4];
                        let mut pr0 = [BinExt::ZERO; 10];
                        let mut pr2 = [BinExt::ZERO; 10];
                        for j in 0..STATE_BITS {
                            let ex = eq_x[j];
                            let mut w02_lo = (((w0[j] ^ w2[j]) >> sh) & 15) as u32;
                            let w1_b = ((w1[j] >> sh) & 255) as usize;
                            let w2_b = ((w2[j] >> sh) & 255) as usize;
                            let w1_lo = w1_b & 15;
                            let w2_lo = w2_b & 15;
                            let w1_d = (w1_b ^ (w1_b >> 4)) & 15;
                            let w2_d = (w2_b ^ (w2_b >> 4)) & 15;
                            while w02_lo != 0 {
                                let idx = w02_lo.trailing_zeros() as usize;
                                lin0[idx] ^= ex;
                                w02_lo &= w02_lo - 1;
                            }
                            let mut m0 = PAIR4[w1_lo | (w2_lo << 4)];
                            while m0 != 0 {
                                let idx = m0.trailing_zeros() as usize;
                                pr0[idx] ^= ex;
                                m0 &= m0 - 1;
                            }
                            let mut m2 = PAIR4[w1_d | (w2_d << 4)];
                            while m2 != 0 {
                                let idx = m2.trailing_zeros() as usize;
                                pr2[idx] ^= ex;
                                m2 &= m2 - 1;
                            }
                        }
                        q0[q] = dot(&lin0, &eq_lanes) ^ dot(&pr0, &prod_basis);
                        q2[q] = dot(&pr2, &prod_basis);
                    }
                    let b0 = dot(&q0[..chunks], &eq_sub);
                    let b2 = dot(&q2[..chunks], &eq_sub);
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1, a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else if !need_c1 && k == 3 {
            // `h = 8`: 8 linear + 36 symmetric products `E_a * E_b` (`0 <= a <= b < 8`).
            // 320 muls/block vs 28,800!
            let eq_lanes = eq_table(&rho_b);
            let mut prod_basis = [BinExt::ZERO; 36];
            for a in 0..8 {
                prod_basis[a] = eq_lanes[a].square();
            }
            let mut p_idx = 8usize;
            for a in 0..8 {
                for b in a + 1..8 {
                    prod_basis[p_idx] = eq_lanes[a] * eq_lanes[b];
                    p_idx += 1;
                }
            }
            let chunks = 1usize << (lane_vars - 4);
            const ROW_OFF: [usize; 7] = [8, 15, 21, 26, 30, 33, 35];
            par::fold_range(
                num_blocks,
                2,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let mut q0 = [BinExt::ZERO; 4];
                    let mut q2 = [BinExt::ZERO; 4];
                    for q in 0..chunks {
                        let sh = q * 16;
                        let mut lin0 = [BinExt::ZERO; 8];
                        let mut pr0 = [BinExt::ZERO; 36];
                        let mut pr2 = [BinExt::ZERO; 36];
                        for j in 0..STATE_BITS {
                            let ex = eq_x[j];
                            let mut w02_lo = (((w0[j] ^ w2[j]) >> sh) & 0xff) as u32;
                            let w1_w = ((w1[j] >> sh) & 0xffff) as u32;
                            let w2_w = ((w2[j] >> sh) & 0xffff) as u32;
                            let w1_lo = w1_w & 0xff;
                            let w2_lo = w2_w & 0xff;
                            let w1_d = (w1_w ^ (w1_w >> 8)) & 0xff;
                            let w2_d = (w2_w ^ (w2_w >> 8)) & 0xff;
                            while w02_lo != 0 {
                                let idx = w02_lo.trailing_zeros() as usize;
                                lin0[idx] ^= ex;
                                w02_lo &= w02_lo - 1;
                            }
                            let mut d0 = w1_lo & w2_lo;
                            while d0 != 0 {
                                let idx = d0.trailing_zeros() as usize;
                                pr0[idx] ^= ex;
                                d0 &= d0 - 1;
                            }
                            for a in 0..7usize {
                                let mut m = ((if (w1_lo >> a) & 1 != 0 { w2_lo } else { 0 })
                                    ^ (if (w2_lo >> a) & 1 != 0 { w1_lo } else { 0 }))
                                    >> (a + 1);
                                let base = ROW_OFF[a];
                                while m != 0 {
                                    let off = m.trailing_zeros() as usize;
                                    pr0[base + off] ^= ex;
                                    m &= m - 1;
                                }
                            }
                            let mut d2 = w1_d & w2_d;
                            while d2 != 0 {
                                let idx = d2.trailing_zeros() as usize;
                                pr2[idx] ^= ex;
                                d2 &= d2 - 1;
                            }
                            for a in 0..7usize {
                                let mut m = ((if (w1_d >> a) & 1 != 0 { w2_d } else { 0 })
                                    ^ (if (w2_d >> a) & 1 != 0 { w1_d } else { 0 }))
                                    >> (a + 1);
                                let base = ROW_OFF[a];
                                while m != 0 {
                                    let off = m.trailing_zeros() as usize;
                                    pr2[base + off] ^= ex;
                                    m &= m - 1;
                                }
                            }
                        }
                        q0[q] = dot(&lin0, &eq_lanes) ^ dot(&pr0, &prod_basis);
                        q2[q] = dot(&pr2, &prod_basis);
                    }
                    let b0 = dot(&q0[..chunks], &eq_sub);
                    let b2 = dot(&q2[..chunks], &eq_sub);
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1, a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else if !need_c1 {
            // `k = 4` (`chunks = 2`) or `k = 5` (`chunks = 1`, `eq_sub = [1]`):
            // Swap `q` outer, `j` inner, eliminate `eq_sub` from the 1600-row loop, and contract
            // against `eq_x[..STATE_BITS]` via SIMD `dot`.
            let h = 1usize << k;
            let chunk_bits = 2 * h;
            let chunks = 1usize << (lane_vars - 1 - k);
            let h_mask = if h == 64 { u64::MAX } else { (1u64 << h) - 1 };
            let lut = LaneLut::new(&rho_b);
            par::fold_range(
                num_blocks,
                2,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let mut v0_buf = [BinExt::ZERO; STATE_BITS];
                    let mut v2_buf = [BinExt::ZERO; STATE_BITS];
                    let (mut b0, mut b2) = (BinExt::ZERO, BinExt::ZERO);
                    for q in 0..chunks {
                        let sh = q * chunk_bits;
                        for j in 0..STATE_BITS {
                            let w02_lo = ((w0[j] ^ w2[j]) >> sh) & h_mask;
                            let w1_lo = (w1[j] >> sh) & h_mask;
                            let w1_hi = (w1[j] >> (sh + h)) & h_mask;
                            let w2_lo = (w2[j] >> sh) & h_mask;
                            let w2_hi = (w2[j] >> (sh + h)) & h_mask;
                            v0_buf[j] = lut.eval(w02_lo) ^ (lut.eval(w1_lo) * lut.eval(w2_lo));
                            v2_buf[j] = lut.eval(w1_lo ^ w1_hi) * lut.eval(w2_lo ^ w2_hi);
                        }
                        let q0 = dot(&eq_x[..STATE_BITS], &v0_buf);
                        let q2 = dot(&eq_x[..STATE_BITS], &v2_buf);
                        if chunks == 1 {
                            b0 = q0;
                            b2 = q2;
                        } else {
                            let eq_q = eq_sub[q];
                            b0 ^= eq_q * q0;
                            b2 ^= eq_q * q2;
                        }
                    }
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1, a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else {
            let h = 1usize << k;
            let chunk_bits = 2 * h;
            let chunks = 1usize << (lane_vars - 1 - k);
            let h_mask = if h == 64 { u64::MAX } else { (1u64 << h) - 1 };
            let lut = LaneLut::new(&rho_b);
            par::fold_range(
                num_blocks,
                2,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), g| {
                    let (w0, w1, w2) = &block_chi[g];
                    let (mut b0, mut b1, mut b2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                    for j in 0..STATE_BITS {
                        let ex = eq_x[j];
                        let w02_word = w0[j] ^ w2[j];
                        let w1_word = w1[j];
                        let w2_word = w2[j];
                        let (mut r0, mut r1, mut r2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                        for q in 0..chunks {
                            let sh = q * chunk_bits;
                            let eq_q = eq_sub[q];
                            let w02_lo = (w02_word >> sh) & h_mask;
                            let w02_hi = (w02_word >> (sh + h)) & h_mask;
                            let w1_lo = (w1_word >> sh) & h_mask;
                            let w1_hi = (w1_word >> (sh + h)) & h_mask;
                            let w2_lo = (w2_word >> sh) & h_mask;
                            let w2_hi = (w2_word >> (sh + h)) & h_mask;

                            let v0 = lut.eval(w02_lo) ^ (lut.eval(w1_lo) * lut.eval(w2_lo));
                            let v2 = lut.eval(w1_lo ^ w1_hi) * lut.eval(w2_lo ^ w2_hi);
                            let v_at_1 = lut.eval(w02_hi) ^ (lut.eval(w1_hi) * lut.eval(w2_hi));
                            r0 ^= eq_q * v0;
                            r2 ^= eq_q * v2;
                            r1 ^= eq_q * (v0 ^ v_at_1 ^ v2);
                        }
                        b0 ^= ex * r0;
                        b2 ^= ex * r2;
                        b1 ^= ex * r1;
                    }
                    let wg = eq_blk_full[g];
                    (a0 ^ (b0 * wg), a1 ^ (b1 * wg), a2 ^ (b2 * wg))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        };
        let (rho, next) = send_main_round(c0, need_c1.then_some(c1_opt), c2, rb_target[k], cur_claim, t, out);
        rho_b.push(rho);
        cur_claim = next;
    }

    // Materialize `(T_w0, T_w1, T_w2)` at `1 / 2^lane_vars` size: layout `g + (j << blk_vars)`
    // (`g in 0..2^blk_vars` low, `j in 0..2048` high; `j >= 1600` stays zero).
    let (mut t_w0, mut t_w1, mut t_w2) = {
        let eq_lanes = eq_table(&rho_b);
        let lanes = 1usize << lane_vars;
        let n_bytes = lanes.div_ceil(8);
        let mut lut = [[BinExt::ZERO; 256]; 8];
        for b in 0..n_bytes {
            let valid = (lanes - 8 * b).min(8);
            for mask in 1usize..(1 << valid) {
                let bit = mask.trailing_zeros() as usize;
                lut[b][mask] = lut[b][mask & (mask - 1)] ^ eq_lanes[8 * b + bit];
            }
        }
        let eval_lanes = |w: u64| -> BinExt {
            if w == 0 {
                return BinExt::ZERO;
            }
            let bytes = w.to_le_bytes();
            let mut s = BinExt::ZERO;
            for b in 0..n_bytes {
                s ^= lut[b][bytes[b] as usize];
            }
            s
        };
        let total_len = ROWS << blk_vars;
        let mut t0 = vec![BinExt::ZERO; total_len];
        let mut t1 = vec![BinExt::ZERO; total_len];
        let mut t2 = vec![BinExt::ZERO; total_len];
        let active_len = STATE_BITS << blk_vars;
        par::for_each_chunk_mut(&mut t0[..active_len], 1 << 13, |off, c0_chunk| {
            for (k, slot) in c0_chunk.iter_mut().enumerate() {
                let idx = off + k;
                let g = idx & (num_blocks - 1);
                let j = idx >> blk_vars;
                *slot = eval_lanes(block_chi[g].0[j]);
            }
        });
        par::for_each_chunk_mut(&mut t1[..active_len], 1 << 13, |off, c1_chunk| {
            for (k, slot) in c1_chunk.iter_mut().enumerate() {
                let idx = off + k;
                let g = idx & (num_blocks - 1);
                let j = idx >> blk_vars;
                *slot = eval_lanes(block_chi[g].1[j]);
            }
        });
        par::for_each_chunk_mut(&mut t2[..active_len], 1 << 13, |off, c2_chunk| {
            for (k, slot) in c2_chunk.iter_mut().enumerate() {
                let idx = off + k;
                let g = idx & (num_blocks - 1);
                let j = idx >> blk_vars;
                *slot = eval_lanes(block_chi[g].2[j]);
            }
        });
        (t0, t1, t2)
    };
    drop(block_chi);

    // Phase 2: remaining `blk_vars` instance variables `b_{lane_vars .. m}`.
    for step in 0..blk_vars {
        let rem_blk = blk_vars - 1 - step;
        let r_target = rb_target[lane_vars + step];
        let need_c1 = r_target == BinExt::ZERO;
        let eq_rem_blk = eq_table(&rb_target[lane_vars + step + 1..]);
        let row_pairs = 1usize << rem_blk;
        let (c0, c1_opt, c2) = if !need_c1 {
            par::fold_range(
                STATE_BITS,
                16,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), j| {
                    let base = j << (rem_blk + 1);
                    let end = base + 2 * row_pairs;
                    let (row_c0, row_c2) = if row_pairs == 1 {
                        let (w0_0, w1_0, w1_1, w2_0, w2_1) =
                            (t_w0[base], t_w1[base], t_w1[base + 1], t_w2[base], t_w2[base + 1]);
                        ((w0_0 ^ w2_0) ^ (w1_0 * w2_0), (w1_0 ^ w1_1) * (w2_0 ^ w2_1))
                    } else {
                        let [q0, q2] =
                            weighted_pair_products(&eq_rem_blk, &t_w1[base..end], &t_w2[base..end]);
                        let mut lin_acc = BinExt::ZERO;
                        const CHUNK: usize = 64;
                        let mut g0 = 0usize;
                        while g0 < row_pairs {
                            let take = CHUNK.min(row_pairs - g0);
                            let mut buf = [BinExt::ZERO; CHUNK];
                            for k in 0..take {
                                let i0 = base + 2 * (g0 + k);
                                buf[k] = t_w0[i0] ^ t_w2[i0];
                            }
                            lin_acc ^= dot(&eq_rem_blk[g0..g0 + take], &buf[..take]);
                            g0 += take;
                        }
                        (lin_acc ^ q0, q2)
                    };
                    let ex = eq_x[j];
                    (a0 ^ (ex * row_c0), a1, a2 ^ (ex * row_c2))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        } else {
            let active_pairs = STATE_BITS << rem_blk;
            let mask_rem = row_pairs - 1;
            par::fold_range(
                active_pairs,
                1 << 12,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), p| {
                    let j = p >> rem_blk;
                    let g_rem = p & mask_rem;
                    let w = eq_x[j] * eq_rem_blk[g_rem];
                    let (i0, i1) = (2 * p, 2 * p + 1);
                    let (w0_0, w0_1) = (t_w0[i0], t_w0[i1]);
                    let (w1_0, w1_1) = (t_w1[i0], t_w1[i1]);
                    let (w2_0, w2_1) = (t_w2[i0], t_w2[i1]);
                    let v0 = (w0_0 ^ w2_0) ^ (w1_0 * w2_0);
                    let v2 = (w1_0 ^ w1_1) * (w2_0 ^ w2_1);
                    let v1 = (w0_1 ^ w2_1) ^ (w1_1 * w2_1);
                    (a0 ^ (w * v0), a1 ^ (w * (v0 ^ v1 ^ v2)), a2 ^ (w * v2))
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            )
        };
        let (rho, next) = send_main_round(c0, need_c1.then_some(c1_opt), c2, r_target, cur_claim, t, out);
        rho_b.push(rho);
        cur_claim = next;
        t_w0 = fold(&t_w0, rho);
        t_w1 = fold(&t_w1, rho);
        t_w2 = fold(&t_w2, rho);
    }

    // Phase 3: the `11` row variables `j_0 .. j_{10}` (`2048` entries -> `1`, instantaneous).
    let mut rho_x = Vec::with_capacity(ROW_VARS);
    for k in 0..ROW_VARS {
        let r_target = rx_target[k];
        let need_c1 = r_target == BinExt::ZERO;
        let eq_rem_x = eq_table(&rx_target[k + 1..]);
        let half = t_w0.len() / 2;
        let (mut c0, mut c1_opt, mut c2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for p in 0..half {
            let w = eq_rem_x[p];
            let (w0_0, w0_1) = (t_w0[2 * p], t_w0[2 * p + 1]);
            let (w1_0, w1_1) = (t_w1[2 * p], t_w1[2 * p + 1]);
            let (w2_0, w2_1) = (t_w2[2 * p], t_w2[2 * p + 1]);
            let v0 = (w0_0 ^ w2_0) ^ (w1_0 * w2_0);
            let v2 = (w1_0 ^ w1_1) * (w2_0 ^ w2_1);
            c0 ^= w * v0;
            c2 ^= w * v2;
            if need_c1 {
                let v1 = (w0_1 ^ w2_1) ^ (w1_1 * w2_1);
                c1_opt ^= w * (v0 ^ v1 ^ v2);
            }
        }
        let (rho, next) = send_main_round(c0, need_c1.then_some(c1_opt), c2, r_target, cur_claim, t, out);
        rho_x.push(rho);
        cur_claim = next;
        t_w0 = fold(&t_w0, rho);
        t_w1 = fold(&t_w1, rho);
        t_w2 = fold(&t_w2, rho);
    }

    (rho_x, rho_b, [t_w0[0], t_w1[0], t_w2[0]])
}

/// 11-round degree-2 wiring sumcheck `sum_{u in {0,1}^11} K(u) * V(u) = wclaim` in characteristic 2:
/// sends `[c0, c2]` per round (`c1 = wclaim ^ c2`), zero divisions.
pub(crate) fn prove_wiring(
    mut k_vec: Vec<BinExt>,
    mut v_vec: Vec<BinExt>,
    mut wclaim: BinExt,
    t: &mut BinTranscript,
    out: &mut Vec<BinExt>,
) -> (Vec<BinExt>, BinExt) {
    let mut ru = Vec::with_capacity(ROW_VARS);
    for _ in 0..ROW_VARS {
        let [c0, c2] = pair_products_c02(&k_vec, &v_vec);
        let c1 = wclaim ^ c2;
        out.extend_from_slice(&[c0, c2]);
        t.absorb_ext(b"keccak-gkr/wire", &[c0, c2]);
        let r = t.challenge_ext();
        wclaim = c0 ^ (r * (c1 ^ (r * c2)));
        ru.push(r);
        k_vec = fold(&k_vec, r);
        v_vec = fold(&v_vec, r);
    }
    (ru, v_vec[0])
}

/// Evaluate `V(u) = A^{(layer_idx)}(u, rb)` for all `u in 0..2048` over bitsliced `blocks[start_blk..end_blk]`.
pub(crate) fn fold_instances_bitsliced(
    trace: &Trace,
    layer_idx: usize,
    start_half: usize,
    count: usize,
    rb: &[BinExt],
) -> Vec<BinExt> {
    assert_eq!(count, 1 << rb.len());
    if count < 64 {
        let eqb = eq_table(rb);
        let blk = &trace.blocks[start_half / 64][layer_idx];
        let base_sh = start_half % 64;
        let mut out = vec![BinExt::ZERO; ROWS];
        for j in 0..STATE_BITS {
            let mut w = (blk[j] >> base_sh) & ((1u64 << count) - 1);
            let mut s = BinExt::ZERO;
            while w != 0 {
                let i = w.trailing_zeros() as usize;
                s ^= eqb[i];
                w &= w - 1;
            }
            out[j] = s;
        }
        return out;
    }

    let eq_lo = eq_table(&rb[..6]);
    let eq_hi = eq_table(&rb[6..]);
    let mut lut = [[BinExt::ZERO; 256]; 8];
    for b in 0..8 {
        for m in 1usize..256 {
            let bit = m.trailing_zeros() as usize;
            lut[b][m] = lut[b][m & (m - 1)] ^ eq_lo[8 * b + bit];
        }
    }
    let start_blk = start_half / 64;
    let n_blks = count / 64;
    par::fold_range(
        n_blks,
        4,
        || vec![BinExt::ZERO; ROWS],
        |mut acc, k| {
            let blk = &trace.blocks[start_blk + k][layer_idx];
            let wh = eq_hi[k];
            for j in 0..STATE_BITS {
                let w = blk[j];
                if w == 0 {
                    continue;
                }
                let bytes = w.to_le_bytes();
                let s = lut[0][bytes[0] as usize]
                    ^ lut[1][bytes[1] as usize]
                    ^ lut[2][bytes[2] as usize]
                    ^ lut[3][bytes[3] as usize]
                    ^ lut[4][bytes[4] as usize]
                    ^ lut[5][bytes[5] as usize]
                    ^ lut[6][bytes[6] as usize]
                    ^ lut[7][bytes[7] as usize];
                acc[j] ^= s * wh;
            }
            acc
        },
        |mut a, b| {
            for j in 0..STATE_BITS {
                a[j] ^= b[j];
            }
            a
        },
    )
}
