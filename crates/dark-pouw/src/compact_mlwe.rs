// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compact Matrix-LWE (`CompactMlwe`) with Offline Custodian Key-Weight Hints (`U_p = S_p * W`):
//!   - Encrypts short activation batches `X in Z^{T x K}` (`T` tokens) as `B = A * S + Delta * X + E mod Q_PT6`
//!     (`A in Z_{Q_PT6}^{T x d_LWE}` from public `seed_a`, `S = S_0 + S_1 + S_2 in {-1,0,1}^{d_LWE x K}`, `d_LWE = 768`).
//!   - Each custodian `p in {0,1,2}` precomputes `U_p = S_p * W in Z^{d_LWE x N}` (`exact i32`) ONCE offline when `W` loads!
//!   - Miner computes `Y = B * W` (`m_pad = ceil(T / r) * r` rows vs `T + 2304`!) and returns ONLY the `T` active rows
//!     (`6 * T * N` bytes -> `60.8x` smaller download at `T = 40`!), decrypted in `O(T * d_LWE * N)` (`~4 ms`) to 3PC shares!

use crate::field::Prime;
use crate::par::par_map;
use crate::subring_ct_pt::{SubringPt6Ctx, DELTA_PT6, PRIMES6_PT, Q_PT6};
use crate::xof::{ds, Digest, Ts};
use hfhss_benches::{add_p61, mul_p61, sub_p61, P61};

pub const D_LWE: usize = 768;

pub struct CompactMlweKeyShare {
    pub d_lwe: usize,
    pub k: usize,
    pub s_flat: Vec<i8>, // row-major d_lwe x k in {-1, 0, 1}
}

impl CompactMlweKeyShare {
    pub fn keygen_3custodian(k: usize, seed: &[u8]) -> [Self; 3] {
        std::array::from_fn(|party| {
            let rows = par_map(D_LWE, |d| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(seed).absorb(b"compact_mlwe_sk").absorb_u32(party as u32).absorb_u32(d as u32);
                let mut st = h.reader();
                (0..k)
                    .map(|_| match st.next_mod(6) {
                        0 => -1i8,
                        1 => 1i8,
                        _ => 0i8,
                    })
                    .collect::<Vec<i8>>()
            });
            Self { d_lwe: D_LWE, k, s_flat: rows.concat() }
        })
    }
}

/// Offline per-custodian weight hint `U_p = S_p * W in Z^{d_LWE x N}` (`|U_p| <= K * 127 < 2^19`, exact `i32`).
pub struct CompactWeightHint {
    pub d_lwe: usize,
    pub n: usize,
    pub u_i32: Vec<i32>, // row-major d_lwe x n
}

impl CompactWeightHint {
    pub fn precompute_3custodian(sk_shares: &[CompactMlweKeyShare; 3], w_int8: &[i8], k: usize, n: usize) -> [Self; 3] {
        assert_eq!(w_int8.len(), k * n);
        std::array::from_fn(|p| {
            assert_eq!(sk_shares[p].k, k);
            let s_p = &sk_shares[p].s_flat;
            let u_rows = par_map(D_LWE, |d| {
                let s_row = &s_p[d * k..(d + 1) * k];
                let mut out_row = vec![0i32; n];
                for (l, &sv) in s_row.iter().enumerate() {
                    if sv == 0 {
                        continue;
                    }
                    let w_row = &w_int8[l * n..(l + 1) * n];
                    if sv > 0 {
                        for (dst, &wv) in out_row.iter_mut().zip(w_row) { *dst += wv as i32; }
                    } else {
                        for (dst, &wv) in out_row.iter_mut().zip(w_row) { *dst -= wv as i32; }
                    }
                }
                out_row
            });
            Self { d_lwe: D_LWE, n, u_i32: u_rows.concat() }
        })
    }
}

fn expand_a_matrix(seed_a: &Digest, t_tok: usize, d_lwe: usize) -> Vec<u64> {
    par_map(t_tok, |t| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"compact_mlwe_a").absorb_u32(t as u32);
        let mut sta = ha.reader();
        (0..d_lwe).map(|_| sta.next_below(Q_PT6)).collect::<Vec<u64>>()
    })
    .concat()
}

fn powmod_p61(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 { acc = mul_p61(acc, base); }
        base = mul_p61(base, base);
        exp >>= 1;
    }
    acc
}

#[derive(Clone)]
pub struct CompactMlweActCt {
    pub t_tok: usize,
    pub k: usize,
    pub seed_a: Digest,
    pub b_body: Vec<u64>, // t_tok x k in [0, Q_PT6)
}

impl CompactMlweActCt {
    pub fn wan_upload_bytes(&self) -> usize { 32 + 6 * self.b_body.len() }
    pub fn wan_download_6p_bytes(&self, n: usize) -> usize { 6 * self.t_tok * n }

    pub fn encrypt_3custodian_shares(
        sk_shares: &[CompactMlweKeyShare; 3],
        m_shares: &[[i64; 3]],
        t_tok: usize,
        k: usize,
        seed_a: Digest,
        seed_e_shares: &[Digest; 3],
    ) -> Self {
        assert_eq!(m_shares.len(), t_tok * k);
        for se in seed_e_shares {
            assert_ne!(&seed_a, se, "secret seed_e_p must differ from public seed_a");
        }
        let a_mat = expand_a_matrix(&seed_a, t_tok, D_LWE);
        let rows = par_map(t_tok, |t| {
            let a_row = &a_mat[t * D_LWE..(t + 1) * D_LWE];
            let mut b_row = vec![0u64; k];
            for p in 0..3 {
                let s_p = &sk_shares[p].s_flat;
                let mut he = Ts::new(ds::NOISE);
                he.absorb(&seed_e_shares[p]).absorb(b"cmlwe_3pc_e").absorb_u32(p as u32).absorb(&seed_a).absorb_u32(t as u32);
                let mut ste = he.reader();
                for (col, dst) in b_row.iter_mut().enumerate() {
                    let mut acc_as = 0i128;
                    for (d, &av) in a_row.iter().enumerate() {
                        acc_as += (av as i128) * (s_p[d * k + col] as i128);
                    }
                    let e_p = if ste.next_mod(4) == 0 { (ste.next_mod(2) as i128) * 2 - 1 } else { 0 };
                    let msg_p = (m_shares[t * k + col][p] as i128) * (DELTA_PT6 as i128);
                    let part = (acc_as + msg_p + e_p).rem_euclid(Q_PT6 as i128) as u64;
                    *dst = (*dst + part) % Q_PT6;
                }
            }
            b_row
        });
        Self { t_tok, k, seed_a, b_body: rows.concat() }
    }

    /// Zero-pads `b_body` (`T x K`) to `m_pad = ceil(T / pad_multiple) * pad_multiple` rows for `Dark-PoUW` mining.
    pub fn expand_planes_for_miner(&self, pad_multiple: usize, primes: &[Prime]) -> (Vec<Vec<u8>>, Vec<u64>, usize) {
        debug_assert_eq!(&primes[..6].iter().map(|p| p.p).collect::<Vec<_>>()[..], &PRIMES6_PT);
        let m_pad = self.t_tok.div_ceil(pad_multiple) * pad_multiple;
        let len = m_pad * self.k;
        let mut planes: Vec<Vec<u8>> = (0..primes.len()).map(|_| vec![0u8; len]).collect();
        let mut b_p61 = vec![0u64; len];
        let half = Q_PT6 / 2;
        for (idx, &v) in self.b_body.iter().enumerate() {
            let vc = if v > half { (v as i64) - (Q_PT6 as i64) } else { v as i64 };
            b_p61[idx] = vc.rem_euclid(P61 as i64) as u64;
            for (pl, pr) in planes.iter_mut().zip(primes) {
                pl[idx] = pr.from_i64(vc) as u8;
            }
        }
        (planes, b_p61, m_pad)
    }

    /// `O(T * d_LWE * N)` 3-Custodian Distributed Decryption from ONLY the `T` active rows of `Y = B * W`.
    pub fn distributed_decrypt_active_rows_3pc(
        &self,
        ctx: &SubringPt6Ctx,
        hints: &[CompactWeightHint; 3],
        y_active_planes6: &[Vec<u32>],
        n: usize,
        mask_seed: &Digest,
    ) -> Vec<[u64; 3]> {
        assert_eq!(y_active_planes6.len(), 6);
        let active_len = self.t_tok * n;
        for pl in y_active_planes6 {
            assert_eq!(pl.len(), active_len);
        }
        const H_QPT6: u64 = (Q_PT6 - 1) / 2;
        const M_BIAS: u64 = 40_000_000;
        const OFFSET_QPT6: u64 = M_BIAS * DELTA_PT6 + (DELTA_PT6 / 4);
        let inv_delta = powmod_p61(DELTA_PT6, P61 - 2);

        let y_q = par_map(active_len, |idx| ctx.crt6_reconstruct(&std::array::from_fn(|t| y_active_planes6[t][idx])));
        let a_mat = expand_a_matrix(&self.seed_a, self.t_tok, D_LWE);

        // Compute `-A * U_p mod Q_PT6` across all `3 * t_tok` `(party, row)` pairs in one parallel pool!
        let pt_rows = par_map(3 * self.t_tok, |pt| {
            let (p, t) = (pt / self.t_tok, pt % self.t_tok);
            let u_p = &hints[p].u_i32;
            let a_row = &a_mat[t * D_LWE..(t + 1) * D_LWE];
            let mut acc_row = vec![0i128; n];
            for (d, &av) in a_row.iter().enumerate() {
                let av128 = av as i128;
                let u_row = &u_p[d * n..(d + 1) * n];
                for (dst, &uv) in acc_row.iter_mut().zip(u_row) {
                    *dst -= av128 * (uv as i128);
                }
            }
            acc_row.into_iter().map(|v| v.rem_euclid(Q_PT6 as i128) as u64).collect::<Vec<u64>>()
        });
        let neg_au: [Vec<u64>; 3] = std::array::from_fn(|p| pt_rows[p * self.t_tok..(p + 1) * self.t_tok].concat());

        // Stream 64 entries per `TurboSHAKE256` reader to amortize sponge initialization 64x!
        par_map(active_len.div_ceil(64), |blk| {
            let start = blk * 64;
            let end = (start + 64).min(active_len);
            let mut hq = Ts::new(ds::NOISE);
            hq.absorb(mask_seed).absorb(b"cmlwe_dist_qpt6_blk").absorb_u64(blk as u64);
            let mut stq = hq.reader();
            let mut hp = Ts::new(ds::NOISE);
            hp.absorb(mask_seed).absorb(b"cmlwe_dist_po2_blk").absorb_u64(blk as u64);
            let mut stp = hp.reader();

            let mut chunk_out = Vec::with_capacity(end - start);
            for idx in start..end {
                let u_arr = [
                    ((y_q[idx] as u128 + neg_au[0][idx] as u128 + OFFSET_QPT6 as u128) % (Q_PT6 as u128)) as u64,
                    neg_au[1][idx],
                    neg_au[2][idx],
                ];
                let (d, a, b) = (idx % 3, (idx + 1) % 3, (idx + 2) % 3);
                let (r_lo, bit) = (stq.next_below(H_QPT6), stq.next_u64() & 1);
                let pad_q = r_lo + bit * (H_QPT6 + 1);
                let (pad_d, pad_a) = (stq.next_below(Q_PT6), stq.next_below(Q_PT6));
                let pad_b = ((pad_q as i128 - pad_d as i128 - pad_a as i128).rem_euclid(Q_PT6 as i128)) as u64;
                let r_lo_a = ((stq.next_u64() >> 12) as i64) - (1i64 << 51);
                let bit_a = ((stq.next_u64() >> 12) as i64) - (1i64 << 51);
                let z_open = ((u_arr[d] + pad_d) % Q_PT6 + (u_arr[a] + pad_a) % Q_PT6 + (u_arr[b] + pad_b) % Q_PT6) % Q_PT6;
                let k_coeff: i64 = if z_open >= H_QPT6 { -((H_QPT6 + 1) as i64) } else { H_QPT6 as i64 };
                let x_pos_a: i128 = (z_open as i128) - (r_lo_a as i128) + (bit_a as i128) * (k_coeff as i128);
                let x_pos_b: i128 = -((r_lo as i64 - r_lo_a) as i128) + ((bit as i64 - bit_a) as i128) * (k_coeff as i128);

                let (r20, b20) = (stp.next_u64() & 0x7FFFF, stp.next_u64() & 1);
                let p20_a = stp.next_u64() & 0xFFFFF;
                let p20_b = ((r20 + (b20 << 19)) & 0xFFFFF).wrapping_sub(p20_a) & 0xFFFFF;
                let z20 = ((x_pos_a.rem_euclid(1 << 20) as u64 + p20_a) + (x_pos_b.rem_euclid(1 << 20) as u64 + p20_b)) & 0xFFFFF;
                let z20_top = (z20 >> 19) & 1;
                let (r20_a, b20_a) = (stp.next_below(P61), stp.next_below(P61));
                let (r20_b, b20_b) = (sub_p61(r20, r20_a), sub_p61(b20, b20_a));
                let c20_a = if z20_top == 0 { b20_a } else { sub_p61(1, b20_a) };
                let c20_b = if z20_top == 0 { b20_b } else { sub_p61(0, b20_b) };
                let e_pos_a = sub_p61(add_p61(z20 & 0x7FFFF, mul_p61(1 << 19, c20_a)), r20_a);
                let e_pos_b = sub_p61(mul_p61(1 << 19, c20_b), r20_b);
                let mb_a = mul_p61(sub_p61(x_pos_a.rem_euclid(P61 as i128) as u64, e_pos_a), inv_delta);
                let mb_b = mul_p61(sub_p61(x_pos_b.rem_euclid(P61 as i128) as u64, e_pos_b), inv_delta);
                let (zm0, zm1) = (stp.next_below(P61), stp.next_below(P61));
                let mut out = [0u64; 3];
                out[a] = add_p61(sub_p61(mb_a, M_BIAS), zm0);
                out[b] = add_p61(mb_b, zm1);
                out[d] = sub_p61(0, add_p61(zm0, zm1));
                chunk_out.push(out);
            }
            chunk_out
        })
        .concat()
    }
}
