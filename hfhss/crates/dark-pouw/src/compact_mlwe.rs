// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compact Matrix-LWE (`CompactMlwe`) with offline custodian key-weight hints (`U_p = S_p * W`):
//!   - Encrypts short activation batches `X in Z^{T x K}` (`T` tokens) as `B = A * S + Delta * X + E mod Q_PT6`
//!     (`A in Z_{Q_PT6}^{T x d_LWE}` from public `(seed_a, batch)`, `S = S_0 + S_1 + S_2`, `d_LWE = D_LWE`).
//!   - Every column of `S` is an LWE secret of dimension `D_LWE` that sees one sample per encrypted row, all
//!     sharing `A`. A key refuses to encrypt more than `SAMPLE_CAP` rows in total. The threat model is one
//!     corrupt custodian, which strips its own `S_p`, `E_p` and faces two honest shares (`sigma_s = sqrt(2/3)`,
//!     `sigma_e = sqrt(1/2)`, `P(s_i = 0) = 1/2`). At `D_LWE = 2560`, `log2 Q_PT6 = 47.3` and `m <= SAMPLE_CAP`
//!     the core-SVP estimate (`spikes/compact_mlwe_lwe_estimate.py`, min over primal uSVP, dual and the
//!     probability-ordered dual hybrid of ePrint 2026/2117) is 149.5 bits classical, 134.8 bits quantum
//!     (hybrid, 20 guessed coordinates). The joint key gives 152.3 bits; `D_LWE = 2304` gives 129.7 bits
//!     one-corrupt, under 2 bits of margin, and `D_LWE = 2048` fails 128-bit.
//!   - Each custodian `p` precomputes `U_p = S_p * W in Z^{d_LWE x N}` (exact `i32`) once, when `W` loads.
//!   - The miner computes `Y = B * W` and returns only the `T` active rows (`6 * T * N` bytes, independent of
//!     `d_LWE`); custodians decrypt them in `O(T * d_LWE * N)` to 3PC shares.

use crate::barrett::Barrett;
use crate::field::Prime;
use crate::limb_gemm::{gemm_at_w, split_limbs_transposed};
use crate::par::{par_chunks_mut, par_map};
use crate::proof_freivalds::{signed_operand_digest, weight_digest_i8, Settled, SettledRelation, SettlementMismatch};
use crate::subring_ct_pt::{
    assert_dec_noise_budget, dec_mask_seed, dec_worstcase_ok, JointRoundParams,
    PRIMES6_PT, Q_PT6,
};
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};

pub const D_LWE: usize = 2560;
/// Total rows one key `S` may ever encrypt (the sample count `m` of the security estimate).
pub const SAMPLE_CAP: u64 = 1 << 16;

/// Parameter error when a Matrix-LWE dimension `d_lwe` does not meet the `>= 128`-bit
/// one-corrupt core-SVP floor for the chosen RNS plane count (`log2 Q`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MlweSecurityError {
    pub d_lwe: usize,
    pub num_planes: usize,
    pub min_required_d_lwe: usize,
}

/// Minimum certified `d_lwe` achieving `>= 128`-bit one-corrupt security for `num_planes`
/// 8-bit Ozaki prime planes (`Q = prod_{t < num_planes} p_t`, `SAMPLE_CAP = 2^16`), coupled
/// directly to the machine-checked rows in `Hfhss.ConcreteSecurity.Shipped`:
/// - `1..=5` planes (`log2 Q <= 39.49`): `d_lwe >= 2048` (shipped `D_LWE5 = 2560`),
/// - `6` planes (`Q_PT6 ~ 2^47.32`): `d_lwe >= 2560` (`d_lwe = 2048` fails at `111.5` bits),
/// - `7` planes (`log2 Q ~ 55.12`): `d_lwe >= 3072` (`d_lwe = 2560` fails at `123.5` bits),
/// - `8` planes (`log2 Q ~ 62.84`): `d_lwe >= 3584` (`d_lwe = 2560` fails at `103.4` bits),
/// - `9` planes (`log2 Q ~ 70.48`): `d_lwe >= 4096` (`d_lwe = 3072` fails at `113.9` bits),
/// - `p >= 10` planes: `2560 + 512 * (p - 6)`.
pub const fn min_secure_d_lwe_for_planes(num_planes: usize) -> Option<usize> {
    match num_planes {
        0 => None,
        1..=5 => Some(2048),
        6 => Some(2560),
        7 => Some(3072),
        8 => Some(3584),
        9 => Some(4096),
        p => Some(2560usize.saturating_add(512usize.saturating_mul(p - 6))),
    }
}

/// Validates that `(d_lwe, num_planes)` meets the `>= 128`-bit one-corrupt security floor.
pub const fn validate_d_lwe_for_planes(d_lwe: usize, num_planes: usize) -> Result<(), MlweSecurityError> {
    match min_secure_d_lwe_for_planes(num_planes) {
        Some(min_req) if d_lwe >= min_req => Ok(()),
        Some(min_req) => Err(MlweSecurityError { d_lwe, num_planes, min_required_d_lwe: min_req }),
        None => Err(MlweSecurityError { d_lwe, num_planes, min_required_d_lwe: 2048 }),
    }
}
/// `A < Q_PT6 < 2^48` enters the `i32` kernels as `A = A_hi * 2^A_LIMB + A_lo`.
const A_LIMB: u32 = 24;
const BQ: Barrett = Barrett::new(Q_PT6);
const HINT_ROWS: usize = 16;
const HINT_COLS: usize = 1024;

/// `A^T` as `[A_lo | A_hi]` limbs, `D_LWE x 2T`.
fn a_limbs_t(a_mat: &[u64], t_tok: usize) -> Vec<i32> {
    split_limbs_transposed(a_mat, t_tok, D_LWE, A_LIMB)
}

/// Recombines the `2T x n` limb product into `A * R` (`|.| < 2^(A_LIMB + 1) * max|lo-limb sum|`) as `i128`.
#[inline(always)]
fn limb_combine(c: &[i64], t_tok: usize, n: usize, t: usize, j: usize) -> i128 {
    c[t * n + j] as i128 + ((c[(t_tok + t) * n + j] as i128) << A_LIMB)
}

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
    rows_used: std::sync::Arc<crate::xof::RowLedger>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SampleCapExceeded {
    pub requested_rows: u64,
    pub rows_used: u64,
    pub cap: u64,
}

impl CompactMlweKeyShare {
    /// Custodian `party`'s share from its own seed alone: each coordinate is `-1` / `+1` w.p. `1/6` each, else `0`.
    pub fn keygen(k: usize, party: usize, own_seed: &Digest) -> Self {
        let mut s_flat = vec![0i8; D_LWE * k];
        par_chunks_mut(&mut s_flat, k, |d, row| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(own_seed).absorb(b"compact_mlwe_sk").absorb_u32(party as u32).absorb_u32(d as u32);
            let mut st = h.reader();
            for v in row {
                *v = match st.next_mod(6) {
                    0 => -1,
                    1 => 1,
                    _ => 0,
                };
            }
        });
        Self { d_lwe: D_LWE, k, s_flat }
    }
}

impl CompactMlweKey {
    /// The three custodians' independent [`CompactMlweKeyShare::keygen`] calls, one seed each.
    pub fn keygen_3custodian(k: usize, seeds: &SeedSource) -> Self {
        let own = seeds.draw3(b"cmlwe/keygen");
        let shares = std::array::from_fn(|party| CompactMlweKeyShare::keygen(k, party, &own[party]));
        Self { shares, k, batches: BatchCounter::default(), rows_used: crate::xof::key_row_budget("compact-mlwe", &own, seeds.is_fixed_for_benchmark()) }
    }

    pub fn rows_used(&self) -> u64 {
        self.rows_used.used()
    }

    pub fn is_durable(&self) -> bool {
        self.rows_used.is_durable()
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
        self.encrypt_3custodian_shares_with(m_shares, t_tok, seeds, &JointRoundParams::pt6())
    }

    /// [`Self::encrypt_3custodian_shares`] with message scale `jr.delta()`; decrypt with the same `jr`.
    pub fn encrypt_3custodian_shares_with(
        &self,
        m_shares: &[[i64; 3]],
        t_tok: usize,
        seeds: &SeedSource,
        jr: &JointRoundParams,
    ) -> Result<CompactMlweActCt, SampleCapExceeded> {
        assert_eq!(jr.q, Q_PT6);
        let delta = jr.delta() as i128;
        let k = self.k;
        assert_eq!(m_shares.len(), t_tok * k);
        let req = t_tok as u64;
        self.rows_used.charge(req, SAMPLE_CAP).map_err(|rows_used| SampleCapExceeded { requested_rows: req, rows_used, cap: SAMPLE_CAP })?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"cmlwe/seed_a"), seeds.draw3(b"cmlwe/seed_e"), self.batches.next());
        assert!(
            seed_e.iter().all(|se| *se != seed_a),
            "MLWE encryption noise seed must never equal public seed_a"
        );

        let at = a_limbs_t(&expand_a_matrix(&seed_a, batch, t_tok, D_LWE), t_tok);
        // Per-limb sums are `< D_LWE * 2^A_LIMB < 2^36` (ternary `S_p`); `|A S_p| < D_LWE * Q_PT6 < 2^60`.
        let as_p: [Vec<i64>; 3] = std::array::from_fn(|p| gemm_at_w(&at, 2 * t_tok, D_LWE, &self.shares[p].s_flat, k));
        // Each custodian's noise row `e_p[t]` is its own keyed stream, drawn in column order: sample the
        // `3 * T` streams as independent tasks (the rejection sampler reads ~96 bytes per entry, so this is
        // most of the encryption time), then combine over `(row, column chunk)`. Same streams, same draw
        // order, and modular addition is associative, so the ciphertext is bit-identical to the per-row
        // serial fold -- only the task shape changed (akapug dpw-encrypt-noise-parallel).
        let mut e3 = vec![0i8; 3 * t_tok * k];
        par_chunks_mut(&mut e3, k, |task, er| {
            let (p, t) = (task % 3, task / 3);
            let mut ste = noise_stream(&seed_e[p], p, &seed_a, batch, t);
            for v in er.iter_mut() {
                *v = sample_noise(&mut ste) as i8;
            }
        });
        const COMBINE_COLS: usize = 1024;
        let mut b_body = vec![0u64; t_tok * k];
        par_chunks_mut(&mut b_body, COMBINE_COLS, |chunk, b_blk| {
            // Flat `COMBINE_COLS` chunks can span a row boundary (`K` need not be a multiple of the
            // chunk), so walk `(t, col)` from the flat index instead of dividing the chunk number.
            let mut t = chunk * COMBINE_COLS / k;
            let mut col = chunk * COMBINE_COLS % k;
            for dst in b_blk.iter_mut() {
                // sum_p (A S_p + Delta m_p + e_p) == (sum_p A S_p) + Delta * x + sum_p e_p (mod Q)
                // identically; each `part` is already reduced to `[0, Q)`, so the plain `u64` triple sum
                // needs at most two conditional subtracts.
                let mut sum = 0u64;
                for p in 0..3 {
                    let e_p = e3[(t * 3 + p) * k + col] as i64;
                    let msg_p = (m_shares[t * k + col][p] as i128) * delta;
                    sum += BQ.reduce_i128(limb_combine(&as_p[p], t_tok, k, t, col) + msg_p + e_p as i128);
                }
                sum = if sum >= Q_PT6 { sum - Q_PT6 } else { sum };
                *dst = if sum >= Q_PT6 { sum - Q_PT6 } else { sum };
                col += 1;
                if col == k {
                    col = 0;
                    t += 1;
                }
            }
        });
        Ok(CompactMlweActCt { t_tok, k, seed_a, batch, b_body })
    }
}

#[inline(always)]
fn centered_qpt6(v: u64) -> i64 {
    v as i64 - (Q_PT6 as i64) * ((v > Q_PT6 / 2) as i64)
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

/// Offline per-custodian weight hint `U_p = S_p * W in Z^{d_LWE x N}` (`|U_p| <= K * 128`, exact `i32`).
pub struct CompactWeightHint {
    pub d_lwe: usize,
    pub n: usize,
    pub u_i32: Vec<i32>, // row-major d_lwe x n
    /// [`weight_digest_i8`] of the `W` this hint was computed from; decryption requires the settled weight to match.
    pub w_digest: Digest,
}

impl CompactWeightHint {
    pub fn precompute_3custodian(key: &CompactMlweKey, w_int8: &[i8], k: usize, n: usize) -> [Self; 3] {
        assert_eq!(w_int8.len(), k * n);
        assert_eq!(key.k, k);
        assert!(k <= MAX_K, "U_p limb products overflow i64 beyond K = {MAX_K}");
        let w_digest = weight_digest_i8(w_int8, k, n);
        // `S_p` is ternary with `P(0) = 2/3`: each hint row is a signed sum of `~K/3` rows of `W`, taken from
        // per-row `+1` / `-1` index lists so the column loop stays dense and the zero rows cost nothing.
        std::array::from_fn(|p| {
            let s_p = &key.shares[p].s_flat;
            let mut u_i32 = vec![0i32; D_LWE * n];
            par_chunks_mut(&mut u_i32, HINT_ROWS * n, |blk, out| {
                let d0 = blk * HINT_ROWS;
                let rows = out.len() / n;
                let (mut pos, mut neg) = (Vec::with_capacity(k), Vec::with_capacity(k));
                for r in 0..rows {
                    pos.clear();
                    neg.clear();
                    for (l, &sv) in s_p[(d0 + r) * k..(d0 + r + 1) * k].iter().enumerate() {
                        match sv {
                            1 => pos.push(l),
                            -1 => neg.push(l),
                            _ => {}
                        }
                    }
                    let out_row = &mut out[r * n..(r + 1) * n];
                    for c0 in (0..n).step_by(HINT_COLS) {
                        let c1 = (c0 + HINT_COLS).min(n);
                        let dst = &mut out_row[c0..c1];
                        for &l in &pos {
                            for (o, &wv) in dst.iter_mut().zip(&w_int8[l * n + c0..l * n + c1]) {
                                *o += wv as i32;
                            }
                        }
                        for &l in &neg {
                            for (o, &wv) in dst.iter_mut().zip(&w_int8[l * n + c0..l * n + c1]) {
                                *o -= wv as i32;
                            }
                        }
                    }
                }
            });
            Self { d_lwe: D_LWE, n, u_i32, w_digest }
        })
    }
}

/// Largest `K` for which the decrypt limb sums `D_LWE * 2^A_LIMB * K * 128` stay below `2^63`.
pub const MAX_K: usize = ((1u64 << (63 - A_LIMB - 7)) / D_LWE as u64) as usize;

/// Public `A in Z_{Q_PT6}^{t_tok x d_lwe}` of batch `batch`, rejecting any `(d_lwe, num_planes)`
/// pair below the `>= 128`-bit one-corrupt lattice security floor.
pub fn expand_a_matrix_for_planes(
    seed_a: &Digest, batch: u64, t_tok: usize, d_lwe: usize, num_planes: usize,
) -> Result<Vec<u64>, MlweSecurityError> {
    validate_d_lwe_for_planes(d_lwe, num_planes)?;
    Ok(expand_a_matrix(seed_a, batch, t_tok, d_lwe))
}

/// Public `A in Z_{Q_PT6}^{t_tok x d_lwe}` of batch `batch`.
pub fn expand_a_matrix(seed_a: &Digest, batch: u64, t_tok: usize, d_lwe: usize) -> Vec<u64> {
    let mut a = vec![0u64; t_tok * d_lwe];
    if d_lwe == 0 {
        return a;
    }
    par_chunks_mut(&mut a, d_lwe, |t, row| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"compact_mlwe_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut sta = ha.reader();
        for v in row {
            *v = sta.next_below(Q_PT6);
        }
    });
    a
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

    /// Checked version of [`Self::expand_planes_for_miner`] enforcing `(D_LWE, primes.len()) >= 128`-bit security.
    pub fn try_expand_planes_for_miner(
        &self, pad_multiple: usize, primes: &[Prime],
    ) -> Result<(Vec<Vec<u8>>, Vec<i64>, usize), MlweSecurityError> {
        validate_d_lwe_for_planes(D_LWE, primes.len())?;
        Ok(self.expand_planes_for_miner(pad_multiple, primes))
    }

    /// Zero-pads `b_body` (`T x K`) to `m_pad = ceil(T / pad_multiple) * pad_multiple` rows for `Dark-PoUW` mining.
    /// Returns the residue planes, the centered integer matrix (`|b| <= (Q_PT6 - 1) / 2`) and `m_pad`.
    pub fn expand_planes_for_miner(&self, pad_multiple: usize, primes: &[Prime]) -> (Vec<Vec<u8>>, Vec<i64>, usize) {
        validate_d_lwe_for_planes(D_LWE, primes.len()).expect("D_LWE fails 128-bit security for plane count");
        debug_assert_eq!(&primes[..6].iter().map(|p| p.p).collect::<Vec<_>>()[..], &PRIMES6_PT);
        let m_pad = self.t_tok.div_ceil(pad_multiple) * pad_multiple;
        let len = m_pad * self.k;
        let mut planes: Vec<Vec<u8>> = (0..primes.len()).map(|_| vec![0u8; len]).collect();
        let mut b_centered = vec![0i64; len];
        for (idx, &v) in self.b_body.iter().enumerate() {
            let vc = centered_qpt6(v);
            b_centered[idx] = vc;
            for (pl, pr) in planes.iter_mut().zip(primes) {
                pl[idx] = pr.from_i64(vc) as u8;
            }
        }
        (planes, b_centered, m_pad)
    }

    /// The centered body (`|b| <= (Q_PT6 - 1) / 2`) zero-padded to `rows >= t_tok` rows, as the miner settles it.
    pub fn centered_padded(&self, rows: usize) -> Vec<i64> {
        assert!(rows >= self.t_tok);
        let mut out = vec![0i64; rows * self.k];
        for (dst, &v) in out.iter_mut().zip(&self.b_body) {
            *dst = centered_qpt6(v);
        }
        out
    }

    /// Checks that `settled` is the integer settlement of exactly this ciphertext (any zero padding) times the
    /// weight behind `hints`.
    fn check_settled(&self, settled: &Settled<Vec<i128>>, hints: &[CompactWeightHint; 3], n: usize) -> Result<(), SettlementMismatch> {
        let st = settled.statement();
        if st.relation != SettledRelation::IntegerGemm || st.k != self.k || st.n != n || st.m < self.t_tok || st.a_abs_max != Q_PT6 / 2 {
            return Err(SettlementMismatch::Shape);
        }
        if hints.iter().any(|h| h.w_digest != st.w_digest) {
            return Err(SettlementMismatch::Weight);
        }
        if signed_operand_digest(&self.centered_padded(st.m), st.m, self.k, st.a_abs_max) != st.a_digest {
            return Err(SettlementMismatch::Ciphertext);
        }
        Ok(())
    }

    /// `O(T * d_LWE * N)` 3-custodian distributed decryption of the `T` active rows of a settled `Y = B * W`.
    /// Refuses a token whose statement is not this ciphertext (zero-padded to the settled row count) times the
    /// weight the hints were computed from. `Y mod Q_PT6` is taken from the settled integers themselves.
    pub fn distributed_decrypt_active_rows_3pc(
        &self,
        hints: &[CompactWeightHint; 3],
        settled: &Settled<Vec<i128>>,
        n: usize,
        seeds: &SeedSource,
    ) -> Result<Vec<[u64; 3]>, SettlementMismatch> {
        self.distributed_decrypt_active_rows_3pc_with(hints, settled, n, seeds, &JointRoundParams::pt6())
    }

    /// [`Self::distributed_decrypt_active_rows_3pc`] for a ciphertext encrypted with scale `jr.delta()`; exact for
    /// every noise draw and dealer pad when `dec_worstcase_ok(K, jr.delta_bits)`, otherwise statistically guarded.
    pub fn distributed_decrypt_active_rows_3pc_with(
        &self,
        hints: &[CompactWeightHint; 3],
        settled: &Settled<Vec<i128>>,
        n: usize,
        seeds: &SeedSource,
        jr: &JointRoundParams,
    ) -> Result<Vec<[u64; 3]>, SettlementMismatch> {
        self.check_settled(settled, hints, n)?;
        let active_len = self.t_tok * n;
        assert_eq!(jr.q, Q_PT6);
        if !dec_worstcase_ok(self.k, jr.delta_bits) {
            assert_eq!(jr.delta_bits, 20, "statistical guard is calibrated for Delta = 2^20");
            assert_dec_noise_budget(self.k, active_len);
        }
        let mask_seed = dec_mask_seed(seeds, b"cmlwe/dec-mask", &self.seed_a, self.batch);

        // `|Y| <= K * (Q_PT6 - 1) / 2 * 127 < 2^96`, inside the Barrett input range.
        let y = settled.value();
        let y_q = par_map(active_len, |idx| BQ.reduce_i128(y[idx]));
        assert!(self.k <= MAX_K && hints.iter().all(|h| h.n == n && h.d_lwe == D_LWE));
        let at = a_limbs_t(&expand_a_matrix(&self.seed_a, self.batch, self.t_tok, D_LWE), self.t_tok);

        // `-A * U_p mod Q_PT6` for each custodian: one pass over `U_p` for all `2T` limb rows.
        let neg_au: [Vec<u64>; 3] = std::array::from_fn(|p| {
            let c: Vec<i64> = gemm_at_w(&at, 2 * self.t_tok, D_LWE, &hints[p].u_i32, n);
            let mut out = vec![0u64; active_len];
            par_chunks_mut(&mut out, n, |t, row| {
                for (j, dst) in row.iter_mut().enumerate() {
                    *dst = BQ.reduce_i128(-limb_combine(&c, self.t_tok, n, t, j));
                }
            });
            out
        });

        let u0: Vec<u64> = (0..active_len)
            .map(|idx| jr.offset_share0((y_q[idx] + neg_au[0][idx]) % Q_PT6))
            .collect();
        let td_params = jr.to_threshold_params().expect("valid Q_PT6 threshold decrypt params");
        let out = crate::threshold_decrypt::networked_round_phase_shares_3pc(
            &td_params,
            [&u0, &neg_au[1], &neg_au[2]],
            true,
            &mask_seed,
        )
        .expect("networked 3PC Ext2 threshold rounding failed");
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// End to end at `K = 3584` under `JointRoundParams::worstcase_3c` (`Delta = 2^23`): 3-custodian encryption,
    /// the exact product settled, hints, and the distributed decryption return every message, including both
    /// window edges. Control: the same ciphertext decrypted with the `Delta = 2^20` parameters does not.
    #[test]
    fn worstcase_delta_round_trip_at_k3584() {
        use crate::proof_freivalds::settle_integer_gemm;
        use hfhss_benches::{add_p61, P61};
        let (t_tok, k, n) = (4usize, 3584usize, 2usize);
        let seeds = SeedSource::FixedForBenchmark(b"cmlwe-wc-round-trip");
        let key = CompactMlweKey::keygen_3custodian(k, &seeds);
        let jr = JointRoundParams::worstcase_3c(k);
        assert_eq!(jr.delta_bits, 23);
        let edges = [jr.msg_min(), jr.msg_max(), -1, 0];
        let x: Vec<i64> = (0..t_tok * k).map(|idx| if idx % k == 0 { edges[idx / k] } else { ((idx * 7919) % 401) as i64 - 200 }).collect();
        let w: Vec<i8> = (0..k * n).map(|idx| if idx % n == 0 { (idx / n == 0) as i8 } else if idx / n == 0 { 0 } else { ((idx * 13) % 7) as i8 - 3 }).collect();
        let want: Vec<i64> = (0..t_tok * n).map(|o| (0..k).map(|c| x[(o / n) * k + c] * w[c * n + o % n] as i64).sum()).collect();
        assert!(want.iter().all(|&m| m >= jr.msg_min() && m <= jr.msg_max()));
        let shares: Vec<[i64; 3]> = x.iter().enumerate().map(|(i, &v)| {
            let (a, b) = (((i as i64) * 0x1234_5679) % (1 << 40), ((i as i64) * 0x0fed_cba9) % (1 << 40));
            [a, b, v - a - b]
        }).collect();
        let ct = key.encrypt_3custodian_shares_with(&shares, t_tok, &seeds, &jr).expect("within sample cap");
        let a = ct.centered_padded(t_tok);
        let prod: Vec<i128> = (0..t_tok * n).map(|o| (0..k).map(|c| a[(o / n) * k + c] as i128 * w[c * n + o % n] as i128).sum()).collect();
        let settled = settle_integer_gemm(&a, &w, &prod, t_tok, k, n, Q_PT6 / 2, &[9u8; 32]).expect("honest product settles");
        let hints = CompactWeightHint::precompute_3custodian(&key, &w, k, n);
        let fp = |m: i64| if m < 0 { P61 - (-m) as u64 } else { m as u64 };
        let rec = |o: Vec<[u64; 3]>| -> Vec<u64> { o.iter().map(|s| add_p61(add_p61(s[0], s[1]), s[2])).collect() };
        let got = rec(ct.distributed_decrypt_active_rows_3pc_with(&hints, &settled, n, &seeds, &jr).expect("own token"));
        assert_eq!(got, want.iter().map(|&m| fp(m)).collect::<Vec<_>>());
        let got20 = rec(ct.distributed_decrypt_active_rows_3pc_with(&hints, &settled, n, &seeds, &JointRoundParams::pt6()).expect("own token"));
        assert_ne!(got20, got);
    }


    /// The `3 x T` noise-stream flattening must not move a single ciphertext bit: pin `b_body`
    /// (and the derived public seeds) of a fixed-seed encryption at both a decode-sized and a
    /// mid-sized `T`, including a `K` that is not a multiple of the combine chunk.
    #[test]
    fn noise_stream_flattening_is_bit_identical() {
        let mut golden = Ts::new(ds::KEYGEN);
        for &(t_tok, k) in &[(1usize, 1300usize), (5, 5120), (16, 2048), (4, 3584)] {
            let seeds = SeedSource::FixedForBenchmark(b"cmlwe-noise-flatten-golden");
            let key = CompactMlweKey::keygen_3custodian(k, &seeds);
            let jr = JointRoundParams::pt6();
            let shares: Vec<[i64; 3]> = (0..t_tok * k)
                .map(|i| { let (a, b) = (((i as i64) * 7919) % 4096, ((i as i64) * 104729) % 4096); [a, b, -a - b] })
                .collect();
            let ct = key.encrypt_3custodian_shares_with(&shares, t_tok, &seeds, &jr).expect("within sample cap");
            assert_eq!(ct.t_tok, t_tok);
            golden.absorb(&ct.seed_a).absorb_u64(ct.batch);
            for v in &ct.b_body {
                golden.absorb_u64(*v);
            }
        }
        assert_eq!(golden.reader().next_below(Q_PT6), 149270855240900, "ciphertext bytes changed");
    }

    #[test]
    fn d_lwe_keeps_kernel_bounds() {
        assert_eq!(D_LWE % HINT_ROWS, 0);
        // encrypt: per-limb sums `< D_LWE * 2^A_LIMB < 2^36`, `|A S_p| < D_LWE * Q_PT6 < 2^60`
        assert!((D_LWE as u128) << A_LIMB < 1u128 << 36);
        assert!((D_LWE as u128) * (Q_PT6 as u128) < 1u128 << 60);
        // decrypt: `D_LWE * 2^A_LIMB * MAX_K * 128 < 2^63`, and `MAX_K` still covers every deployed `K`
        assert!((D_LWE as u128) * (1u128 << A_LIMB) * (MAX_K as u128) * 128 < 1u128 << 63);
        assert_eq!(MAX_K, 1_677_721);
    }

    /// Key seeds must not be public. With `SeedSource::FixedForBenchmark(label)` anyone who knows `label` rebuilds
    /// all three key shares, forms the phase `b - A S = Delta m + e` and reads every message, however fresh the
    /// per-encryption `seed_a` and `seed_e_p` are. Under an `OsEntropy` key the same attacker reads noise.
    #[test]
    fn rejects_public_key_seed_decrypts_os_entropy_key_does_not() {
        let (t_tok, k) = (3usize, 16usize);
        let label: &[u8] = b"qwen35-cmlwe-k1024";
        let x: Vec<i64> = (0..t_tok * k).map(|i| ((i * 37) % 201) as i64 - 100).collect();
        let shares: Vec<[i64; 3]> = x.iter().enumerate().map(|(i, &v)| {
            let (a, b) = (((i as i64) * 0x2345_6789) % (1 << 40), ((i as i64) * 0x0abc_def1) % (1 << 40));
            [a, b, v - a - b]
        }).collect();
        let delta = JointRoundParams::pt6().delta() as i128;
        let attack = |ct: &CompactMlweActCt| -> Vec<i64> {
            let guess = CompactMlweKey::keygen_3custodian(k, &SeedSource::FixedForBenchmark(label));
            let a = expand_a_matrix(&ct.seed_a, ct.batch, t_tok, D_LWE);
            (0..t_tok * k).map(|idx| {
                let (t, c) = (idx / k, idx % k);
                let as_: i128 = (0..D_LWE).map(|d| a[t * D_LWE + d] as i128 * guess.shares.iter().map(|sh| sh.s_flat[d * k + c] as i128).sum::<i128>()).sum();
                let ph = (ct.b_body[idx] as i128 - as_).rem_euclid(Q_PT6 as i128);
                let ph = if ph > (Q_PT6 / 2) as i128 { ph - Q_PT6 as i128 } else { ph };
                ((ph + delta / 2).div_euclid(delta)) as i64
            }).collect()
        };
        let public = CompactMlweKey::keygen_3custodian(k, &SeedSource::FixedForBenchmark(label));
        let ct = public.encrypt_3custodian_shares(&shares, t_tok, &SeedSource::OsEntropy).unwrap();
        assert_eq!(attack(&ct), x, "a public key seed gives the plaintext to anyone");
        let private = CompactMlweKey::keygen_3custodian(k, &SeedSource::OsEntropy);
        let ct = private.encrypt_3custodian_shares(&shares, t_tok, &SeedSource::OsEntropy).unwrap();
        let hits = attack(&ct).iter().zip(&x).filter(|(g, w)| g == w).count();
        assert!(hits <= 2, "an OS-entropy key leaked {hits} of {} entries to the label attacker", x.len());
    }

    /// `D_LWE` must be coupled to plane count for `>= 128`-bit one-corrupt security:
    /// explicitly rejects `(2048, >= 6 planes)` as well as `(2560, >= 7 planes)` and `(3072, >= 9 planes)`.
    #[test]
    fn rejects_insecure_d_lwe_for_plane_count() {
        // Explicit (2048, >= 6 planes) rejections (6 planes at d=2048 is 111.5 bits < 128).
        for planes in 6..=10 {
            let err = validate_d_lwe_for_planes(2048, planes).unwrap_err();
            assert_eq!(err.d_lwe, 2048);
            assert_eq!(err.num_planes, planes);
            assert!(err.min_required_d_lwe >= 2560);
            assert!(expand_a_matrix_for_planes(&[7u8; 32], 0, 1, 2048, planes).is_err());
        }
        // Higher-plane boundary rejections matching the certified Lean control rows.
        assert_eq!(
            validate_d_lwe_for_planes(2560, 7),
            Err(MlweSecurityError { d_lwe: 2560, num_planes: 7, min_required_d_lwe: 3072 })
        );
        assert_eq!(
            validate_d_lwe_for_planes(2560, 8),
            Err(MlweSecurityError { d_lwe: 2560, num_planes: 8, min_required_d_lwe: 3584 })
        );
        assert_eq!(
            validate_d_lwe_for_planes(3072, 9),
            Err(MlweSecurityError { d_lwe: 3072, num_planes: 9, min_required_d_lwe: 4096 })
        );
        assert!(validate_d_lwe_for_planes(1536, 5).is_err());
        assert!(validate_d_lwe_for_planes(2560, 0).is_err());

        // Certified >= 128-bit configurations pass.
        for &(d_lwe, planes) in &[(2048, 5), (2560, 5), (2560, 6), (3072, 7), (3584, 8), (4096, 9)] {
            assert_eq!(validate_d_lwe_for_planes(d_lwe, planes), Ok(()), "({d_lwe}, {planes})");
        }
        // Expanding a CompactMlweActCt (D_LWE = 2560) into 7 planes is rejected while 6 planes succeeds.
        let ct = CompactMlweActCt { t_tok: 1, k: 16, seed_a: [1u8; 32], batch: 0, b_body: vec![0u64; 16] };
        let primes7 = crate::primes18()[..7].to_vec();
        let primes6 = crate::primes18()[..6].to_vec();
        assert!(ct.try_expand_planes_for_miner(16, &primes7).is_err());
        assert!(ct.try_expand_planes_for_miner(16, &primes6).is_ok());
    }
}
