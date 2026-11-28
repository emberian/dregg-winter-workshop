// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compact Matrix-LWE (`CompactMlwe`) with offline custodian key-weight hints (`U_p = S_p * W`):
//!   - Encrypts short activation batches `X in Z^{T x K}` (`T` tokens) as `B = A * S + Delta * X + E mod Q_PT6`
//!     (`A in Z_{Q_PT6}^{T x d_LWE}` from public `(seed_a, batch)`, `S = S_0 + S_1 + S_2`, `d_LWE = D_LWE`).
//!   - Every column of `S` is an LWE secret of dimension `D_LWE` that sees one sample per encrypted row, all
//!     sharing `A`. A key refuses to encrypt more than `SAMPLE_CAP` rows in total. At `D_LWE = 4096`,
//!     `log2 Q_PT6 = 47.3`, `sigma_s = 1`, `sigma_e = 0.866` and `m <= SAMPLE_CAP`, the core-SVP estimate
//!     (`spikes/compact_mlwe_lwe_estimate.py`) is `beta = 970`: 283 bits classical, 257 bits quantum
//!     (`D_LWE = 2048` gives 113 bits and fails 128-bit).
//!   - Each custodian `p` precomputes `U_p = S_p * W in Z^{d_LWE x N}` (exact `i32`) once, when `W` loads.
//!   - The miner computes `Y = B * W` and returns only the `T` active rows (`6 * T * N` bytes, independent of
//!     `d_LWE`); custodians decrypt them in `O(T * d_LWE * N)` to 3PC shares.

use crate::field::Prime;
use crate::par::par_map;
use crate::subring_ct_pt::{
    assert_dec_noise_budget, dec_mask_seed, inv_delta_p61, joint_round_entry, offset_share0, SubringPt6Ctx, DELTA_PT6,
    PRIMES6_PT, Q_PT6,
};
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};

pub const D_LWE: usize = 4096;
/// Total rows one key `S` may ever encrypt (the sample count `m` of the security estimate).
pub const SAMPLE_CAP: u64 = 1 << 16;

pub struct CompactMlweKeyShare {
    pub d_lwe: usize,
    pub k: usize,
    pub s_flat: Vec<i8>, // row-major d_lwe x k in {-1, 0, 1}
}

/// Three custodian shares of `S` together with the key's batch counter and sample budget.
pub struct CompactMlweKey {
    pub shares: [CompactMlweKeyShare; 3],
    pub k: usize,
    batches: BatchCounter,
    rows_used: std::sync::atomic::AtomicU64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SampleCapExceeded {
    pub requested_rows: u64,
    pub rows_used: u64,
    pub cap: u64,
}

impl CompactMlweKey {
    /// Dealer keygen: each share coordinate is `-1` / `+1` w.p. `1/6` each, else `0`.
    pub fn keygen_3custodian(k: usize, seeds: &SeedSource) -> Self {
        let seed = seeds.draw(b"cmlwe/keygen");
        let shares = std::array::from_fn(|party| {
            let rows = par_map(D_LWE, |d| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(&seed).absorb(b"compact_mlwe_sk").absorb_u32(party as u32).absorb_u32(d as u32);
                let mut st = h.reader();
                (0..k)
                    .map(|_| match st.next_mod(6) {
                        0 => -1i8,
                        1 => 1i8,
                        _ => 0i8,
                    })
                    .collect::<Vec<i8>>()
            });
            CompactMlweKeyShare { d_lwe: D_LWE, k, s_flat: rows.concat() }
        });
        Self { shares, k, batches: BatchCounter::default(), rows_used: std::sync::atomic::AtomicU64::new(0) }
    }

    pub fn rows_used(&self) -> u64 {
        self.rows_used.load(std::sync::atomic::Ordering::SeqCst)
    }

    /// 3-custodian encryption of additive message shares (`sum_p m_shares[idx][p] = X[idx]`). Draws a fresh
    /// `seed_a` and three noise seeds from `seeds`, takes the next batch index and charges `t_tok` rows against
    /// `SAMPLE_CAP` before doing any work.
    pub fn encrypt_3custodian_shares(
        &self,
        m_shares: &[[i64; 3]],
        t_tok: usize,
        seeds: &SeedSource,
    ) -> Result<CompactMlweActCt, SampleCapExceeded> {
        let k = self.k;
        assert_eq!(m_shares.len(), t_tok * k);
        let req = t_tok as u64;
        self.rows_used
            .fetch_update(std::sync::atomic::Ordering::SeqCst, std::sync::atomic::Ordering::SeqCst, |used| {
                used.checked_add(req).filter(|&n| n <= SAMPLE_CAP)
            })
            .map_err(|used| SampleCapExceeded { requested_rows: req, rows_used: used, cap: SAMPLE_CAP })?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"cmlwe/seed_a"), seeds.draw3(b"cmlwe/seed_e"), self.batches.next());

        let a_mat = expand_a_matrix(&seed_a, batch, t_tok, D_LWE);
        let rows = par_map(t_tok, |t| {
            let a_row = &a_mat[t * D_LWE..(t + 1) * D_LWE];
            let mut b_row = vec![0u64; k];
            for (p, share) in self.shares.iter().enumerate() {
                // `|sum_d a_d s_d| < D_LWE * Q_PT6 < 2^60`: exact in `i64`.
                let mut acc = vec![0i64; k];
                for (d, &av) in a_row.iter().enumerate() {
                    let av = av as i64;
                    for (dst, &sv) in acc.iter_mut().zip(&share.s_flat[d * k..(d + 1) * k]) {
                        *dst += av * (sv as i64);
                    }
                }
                let mut ste = noise_stream(&seed_e[p], p, &seed_a, batch, t);
                for (col, dst) in b_row.iter_mut().enumerate() {
                    let e_p = sample_noise(&mut ste);
                    let msg_p = (m_shares[t * k + col][p] as i128) * (DELTA_PT6 as i128);
                    let part = (acc[col] as i128 + msg_p + e_p as i128).rem_euclid(Q_PT6 as i128) as u64;
                    *dst = (*dst + part) % Q_PT6;
                }
            }
            b_row
        });
        Ok(CompactMlweActCt { t_tok, k, seed_a, batch, b_body: rows.concat() })
    }
}

/// Party `p`'s noise stream for row `t`: keyed by its secret `seed_e_p`, bound to `(seed_a, batch, t)`.
pub fn noise_stream(seed_e_p: &Digest, p: usize, seed_a: &Digest, batch: u64, t: usize) -> crate::xof::FieldStream {
    let mut he = Ts::new(ds::NOISE);
    he.absorb(seed_e_p).absorb(b"cmlwe_3pc_e").absorb_u32(p as u32).absorb(seed_a).absorb_u64(batch).absorb_u32(t as u32);
    he.reader()
}

/// One party's noise draw: `+-1` w.p. `1/8` each, else `0`.
pub fn sample_noise(st: &mut crate::xof::FieldStream) -> i64 {
    if st.next_mod(4) == 0 { (st.next_mod(2) as i64) * 2 - 1 } else { 0 }
}

/// Offline per-custodian weight hint `U_p = S_p * W in Z^{d_LWE x N}` (`|U_p| <= K * 127 < 2^19`, exact `i32`).
pub struct CompactWeightHint {
    pub d_lwe: usize,
    pub n: usize,
    pub u_i32: Vec<i32>, // row-major d_lwe x n
}

impl CompactWeightHint {
    pub fn precompute_3custodian(key: &CompactMlweKey, w_int8: &[i8], k: usize, n: usize) -> [Self; 3] {
        assert_eq!(w_int8.len(), k * n);
        assert_eq!(key.k, k);
        std::array::from_fn(|p| {
            let s_p = &key.shares[p].s_flat;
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

/// Public `A in Z_{Q_PT6}^{t_tok x d_lwe}` of batch `batch`.
pub fn expand_a_matrix(seed_a: &Digest, batch: u64, t_tok: usize, d_lwe: usize) -> Vec<u64> {
    par_map(t_tok, |t| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"compact_mlwe_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut sta = ha.reader();
        (0..d_lwe).map(|_| sta.next_below(Q_PT6)).collect::<Vec<u64>>()
    })
    .concat()
}

#[derive(Clone)]
pub struct CompactMlweActCt {
    pub t_tok: usize,
    pub k: usize,
    pub seed_a: Digest,
    pub batch: u64,
    pub b_body: Vec<u64>, // t_tok x k in [0, Q_PT6)
}

impl CompactMlweActCt {
    pub fn wan_upload_bytes(&self) -> usize { 32 + 8 + 6 * self.b_body.len() }
    pub fn wan_download_6p_bytes(&self, n: usize) -> usize { 6 * self.t_tok * n }

    /// Zero-pads `b_body` (`T x K`) to `m_pad = ceil(T / pad_multiple) * pad_multiple` rows for `Dark-PoUW` mining.
    /// Returns the residue planes, the centered integer matrix (`|b| <= (Q_PT6 - 1) / 2`) and `m_pad`.
    pub fn expand_planes_for_miner(&self, pad_multiple: usize, primes: &[Prime]) -> (Vec<Vec<u8>>, Vec<i64>, usize) {
        debug_assert_eq!(&primes[..6].iter().map(|p| p.p).collect::<Vec<_>>()[..], &PRIMES6_PT);
        let m_pad = self.t_tok.div_ceil(pad_multiple) * pad_multiple;
        let len = m_pad * self.k;
        let mut planes: Vec<Vec<u8>> = (0..primes.len()).map(|_| vec![0u8; len]).collect();
        let mut b_centered = vec![0i64; len];
        let half = Q_PT6 / 2;
        for (idx, &v) in self.b_body.iter().enumerate() {
            let vc = if v > half { (v as i64) - (Q_PT6 as i64) } else { v as i64 };
            b_centered[idx] = vc;
            for (pl, pr) in planes.iter_mut().zip(primes) {
                pl[idx] = pr.from_i64(vc) as u8;
            }
        }
        (planes, b_centered, m_pad)
    }

    /// `O(T * d_LWE * N)` 3-custodian distributed decryption from only the `T` active rows of `Y = B * W`.
    pub fn distributed_decrypt_active_rows_3pc(
        &self,
        ctx: &SubringPt6Ctx,
        hints: &[CompactWeightHint; 3],
        y_active_planes6: &[Vec<u32>],
        n: usize,
        seeds: &SeedSource,
    ) -> Vec<[u64; 3]> {
        assert_eq!(y_active_planes6.len(), 6);
        let active_len = self.t_tok * n;
        for pl in y_active_planes6 {
            assert_eq!(pl.len(), active_len);
        }
        assert_dec_noise_budget(self.k, active_len);
        let inv_delta = inv_delta_p61();
        let mask_seed = dec_mask_seed(seeds, b"cmlwe/dec-mask", &self.seed_a, self.batch);

        let y_q = par_map(active_len, |idx| ctx.crt6_reconstruct(&std::array::from_fn(|t| y_active_planes6[t][idx])));
        let a_mat = expand_a_matrix(&self.seed_a, self.batch, self.t_tok, D_LWE);

        // `-A * U_p mod Q_PT6` across all `3 * t_tok` `(party, row)` pairs (`|a * u| < 2^67`: `i128` accumulators).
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

        // One `TurboSHAKE256` reader pair per 64 entries.
        par_map(active_len.div_ceil(64), |blk| {
            let start = blk * 64;
            let end = (start + 64).min(active_len);
            let mut hq = Ts::new(ds::NOISE);
            hq.absorb(&mask_seed).absorb(b"cmlwe_dist_qpt6_blk").absorb_u64(blk as u64);
            let mut stq = hq.reader();
            let mut hp = Ts::new(ds::NOISE);
            hp.absorb(&mask_seed).absorb(b"cmlwe_dist_po2_blk").absorb_u64(blk as u64);
            let mut stp = hp.reader();
            (start..end)
                .map(|idx| {
                    let u_arr = [offset_share0((y_q[idx] + neg_au[0][idx]) % Q_PT6), neg_au[1][idx], neg_au[2][idx]];
                    joint_round_entry(idx, u_arr, &mut stq, &mut stp, inv_delta)
                })
                .collect::<Vec<_>>()
        })
        .concat()
    }
}
