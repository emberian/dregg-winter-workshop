// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Audited End-to-End 3-Custodian + `Dark-PoUW` Real-Life `Qwen/Qwen3.5-0.8B-Base` Workload:
//!   - Real cached `Qwen/Qwen3.5-0.8B-Base` `BF16` weights & `248,320`-vocab BPE tokenizer,
//!   - 3-Custodian Verifiable `RMSNorm` & `SiLU` `DPF`-shifted Taylor splines (`dark-nonlin`, `B61Ext5` SPDZ MACs,
//!     domain-separated `TurboSHAKE256` CSPRNG, `0` `f64` ops on secret shares),
//!   - 3-Custodian Threshold RLWE Key Shares `s = s_0 + s_1 + s_2` (dealer keygen from a fixed benchmark seed),
//!     Share Encryption (`b_p = m_p*Delta - s_p*a + e_p`; `seed_a`, every `seed_e_p` and every decryption mask
//!     seed drawn from OS entropy per encryption), and Distributed Decryption Back to Shares,
//!   - Pre-committed difficulty target mining (`r = 128`) vs `solve_plane_stacked_cheater` cache-reuse attack,
//!   - Winning sub-tile strip openings (`cbor.rs` dCBOR vs `flat_wire.rs`) + exact-integer settlement of every
//!     projection (range check + Freivalds modulo `p61` and `M61`, `0` SK calls),
//!   - Full 24-layer `Qwen3.5-0.8B-Base` next-token completion + machine-verified JSON output (`validation/results/`).

#[path = "../flat_wire.rs"]
mod flat_wire;

use dark_nonlin::field61::{fp61_add, fp61_mul};
use dark_nonlin::rmsnorm::{eval_rmsnorm_3pc, mul_fp61_3pc_ts256, share_f64_vec_q20};
use dark_nonlin::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext};
use dark_nonlin::vec_spline3pc::{eval_vec_spline_layer_3pc, VecSplineTable};
use dark_nonlin::tables::{SplineTable4096, QUAD_RING_BITS};
use dark_nonlin::convert::{fp61_to_z128_3pc, rescale_fp61_3pc, rescale_fp61_to_i128_3pc};
use dark_nonlin::prg::DealerPrg;
use dark_pouw::cheater::{solve_plane_honest, solve_plane_stacked_cheater};
use dark_pouw::compact_mlwe::{CompactMlweActCt, CompactMlweKey, CompactWeightHint, D_LWE, SAMPLE_CAP};
use dark_pouw::field::{Prime, PRIMES18};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::pouw::{bare_plane, DigestMode, Dims, Header, Job, TranscriptMode};
use dark_pouw::proof_freivalds::{
    integer_gemm_bound, prove_winning_tile, settle_integer_gemm, verify_winning_tile, Settled, WinningTileProof,
};
use dark_pouw::subring_ct_pt::{
    keygen_pt6_3custodian, Pt6CustodianKeys, SeededPt6ActCt, SubringPt6Ctx, PRIMES6_PT, Q_PT6,
};
use dark_pouw::xof::{ds, Digest, SeedSource, Ts};
use hfhss_benches::qwen35_bridge::{
    discover_hf_cache_snapshot, snapshot_dir_from_env, QwenBpeTokenizer, SafetensorsShard,
    QWEN35_CONV_W, QWEN35_D_FF, QWEN35_D_MODEL, QWEN35_QKV_DIM, QWEN35_RMS_EPS,
    QWEN35_SAFETENSORS, QWEN35_TOKENIZER, QWEN35_VOCAB,
};
use hfhss_benches::{GDN_DIM, GDN_HEADS, P61};
use std::path::{Path, PathBuf};
use std::time::Instant;

const TILE_R: usize = 128;
const PRIMES9: [u32; 9] = [251, 241, 239, 233, 229, 227, 223, 211, 199];
const ACT_SCALE_BITS: u32 = 10; // Q10 (`1024.0`) oblivious integer activation scale (`0` data-dependent scale leakage!)
const ACT_SCALE_F64: f64 = (1u64 << ACT_SCALE_BITS) as f64;
const EMBED_TENSOR: &str = "model.language_model.embed_tokens.weight";
const FINAL_NORM_TENSOR: &str = "model.language_model.norm.weight";

const PROMPTS: [(&str, &str); 3] = [
    ("france_capital", "The capital of France is"),
    ("pqc_lwe", "In post-quantum cryptography, Learning With Errors relies on"),
    (
        "clinical_audit",
        "Clinical audit note: Patient troponin is elevated and ECG shows ST-segment elevation consistent with acute myocardial",
    ),
];

/// Exact 9-plane `u128` Garner CRT (`Q_PT9 ~ 2^70.47`) lifting `A_centered * W_int8` to the centered integer.
pub struct Exact9PlaneCrt {
    pub primes: [Prime; 9],
    inv: [[u32; 9]; 9],
    q_pt9: u128,
}

impl Default for Exact9PlaneCrt {
    fn default() -> Self {
        Self::new()
    }
}

impl Exact9PlaneCrt {
    pub fn new() -> Self {
        let primes = PRIMES9.map(Prime::new);
        let mut inv = [[0u32; 9]; 9];
        let mut q_pt9 = 1u128;
        for k in 0..9 {
            q_pt9 *= PRIMES9[k] as u128;
            for (j, &pj) in PRIMES9[..k].iter().enumerate() {
                inv[j][k] = primes[k].inv(pj % PRIMES9[k]);
            }
        }
        debug_assert_eq!(&PRIMES9[..6], &PRIMES6_PT);
        debug_assert_eq!(&PRIMES9, &PRIMES18[..9]);
        Self { primes, inv, q_pt9 }
    }

    /// The unique integer in `(-Q_PT9/2, Q_PT9/2]` with the given 9 residues.
    #[inline]
    pub fn reconstruct_centered_i128(&self, res: &[u32; 9]) -> i128 {
        let mut v = *res;
        for j in 0..9 {
            let vj = v[j];
            for (k, vk) in v.iter_mut().enumerate().skip(j + 1) {
                let f = &self.primes[k];
                *vk = f.mul(f.sub(*vk, f.red(vj)), self.inv[j][k]);
            }
        }
        let mut acc = v[8] as u128;
        for k in (0..8).rev() {
            acc = acc * (PRIMES9[k] as u128) + (v[k] as u128);
        }
        if acc > self.q_pt9 / 2 { -((self.q_pt9 - acc) as i128) } else { acc as i128 }
    }
}

/// Settle the miner's 9-plane output over `Z`: lift every entry to `(-Q_PT9/2, Q_PT9/2]`, then require
/// `|X_ij| <= K * (Q_PT6 - 1)/2 * 127` and `X = A_centered * W` modulo both `p61` and `M61`. Since that bound is
/// below `Q_PT9/2`, an accepted output fixes every plane residue, including the six the custodians decrypt.
/// Returns the settled `X` and `(crt9_ms, settle_ms)`.
fn settle_9plane_output(
    crt9: &Exact9PlaneCrt, outs9: &[Vec<u32>], a_centered: &[i64], w: &QuantWeight, d: &Dims, root: &Digest, plant_tooth: bool,
) -> (Settled<Vec<i128>>, f64, f64) {
    let a_abs_max = Q_PT6 / 2;
    let bound = integer_gemm_bound(d.k, a_abs_max).expect("range bound fits u128");
    assert!(bound < crt9.q_pt9 / 2, "range bound {bound} not below Q_PT9/2: 9 planes cannot pin X");
    let tcrt = Instant::now();
    let x = par_map(d.m * d.n, |idx| crt9.reconstruct_centered_i128(&std::array::from_fn(|t| outs9[t][idx])));
    let crt9_ms = tcrt.elapsed().as_secs_f64() * 1e3;
    let tfr = Instant::now();
    let settled = settle_integer_gemm(a_centered, &w.b_int8, &x, d.m, d.k, d.n, a_abs_max, root)
        .expect("integer settlement rejected honest miner output");
    let settle_ms = tfr.elapsed().as_secs_f64() * 1e3;
    if plant_tooth {
        // `X + p61` at non-stride index 1: invisible modulo `p61`, a different phase modulo `Q_PT6`.
        let mut bad = x.clone();
        bad[1] += if bad[1] > 0 { -(P61 as i128) } else { P61 as i128 };
        assert!(settle_integer_gemm(a_centered, &w.b_int8, &bad, d.m, d.k, d.n, a_abs_max, root).is_none());
    }
    (settled, crt9_ms, settle_ms)
}

pub struct QuantWeight {
    pub name: String,
    pub k_pad: usize,
    pub n_pad: usize,
    pub b_int8: Vec<i8>,
    pub col_scales: Vec<f64>,
    pub w_planes9: Vec<Vec<u8>>,
}

impl QuantWeight {
    pub fn from_rowmajor_f32(name: impl Into<String>, w_rm: &[f32], n_orig: usize, k_orig: usize, crt9: &Exact9PlaneCrt) -> Self {
        let (k_pad, n_pad) = (k_orig.div_ceil(TILE_R) * TILE_R, n_orig.div_ceil(TILE_R) * TILE_R);
        let mut b_int8 = vec![0i8; k_pad * n_pad];
        let mut col_scales = vec![1.0f64; n_pad];
        for j in 0..n_orig {
            let row = &w_rm[j * k_orig..(j + 1) * k_orig];
            let amax = row.iter().fold(0.0f32, |m, &v| m.max(v.abs())) as f64;
            let sc = if amax > 0.0 { amax / 127.0 } else { 1.0 };
            col_scales[j] = sc;
            for (k, &v) in row.iter().enumerate() {
                b_int8[k * n_pad + j] = ((v as f64 / sc).round().clamp(-127.0, 127.0)) as i8;
            }
        }
        let w_planes9 = crt9.primes.iter().map(|f| b_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
        Self { name: name.into(), k_pad, n_pad, b_int8, col_scales, w_planes9 }
    }
}

#[derive(Clone, Debug)]
pub struct CtUniformityStats {
    pub samples: usize,
    pub quantile_chi2_df255: f64,
    pub quantile_z_score: f64,
    pub quantile_entropy_bits: f64,
    pub plane0_chi2_df250: f64,
    pub plane0_entropy_bits: f64,
}

pub fn check_ct_uniformity(ct: &SeededPt6ActCt) -> CtUniformityStats {
    let n = ct.b_body.len();
    let (mut qbins, mut p0bins) = ([0usize; 256], [0usize; 251]);
    for &v in &ct.b_body {
        qbins[(((v as u128) * 256) / (Q_PT6 as u128)).min(255) as usize] += 1;
        p0bins[(v % 251) as usize] += 1;
    }
    let exp_q = (n as f64) / 256.0;
    let chi2_q: f64 = qbins.iter().map(|&c| { let d = (c as f64) - exp_q; d * d / exp_q }).sum();
    let ent_q: f64 = qbins.iter().filter(|&&c| c > 0).map(|&c| { let p = (c as f64) / (n as f64); -p * p.log2() }).sum();
    let exp_p0 = (n as f64) / 251.0;
    let chi2_p0: f64 = p0bins.iter().map(|&c| { let d = (c as f64) - exp_p0; d * d / exp_p0 }).sum();
    let ent_p0: f64 = p0bins.iter().filter(|&&c| c > 0).map(|&c| { let p = (c as f64) / (n as f64); -p * p.log2() }).sum();
    CtUniformityStats {
        samples: n,
        quantile_chi2_df255: chi2_q,
        quantile_z_score: (chi2_q - 255.0) / (510.0_f64).sqrt(),
        quantile_entropy_bits: ent_q,
        plane0_chi2_df250: chi2_p0,
        plane0_entropy_bits: ent_p0,
    }
}

/// `i64` output shares carry `z2k_to_int_3pc` masks of `out_bits + 41` bits plus a zero-sharing of the same width.
const I64_RESHARE_OUT_BITS: u32 = 20;
/// RMSNorm output `Q40`: the input owner checks `|y_j| < 2^9` per row (`rms_row_peak`).
const X1_Q40_VAL_BITS: u32 = 49;
/// Distributed-decrypted `gate` integers: any `|gate| < 2^58` unwraps exactly (`Z_2^128` path, no `i64` reshare).
const GATE_VAL_BITS: u32 = 58;
/// `|SiLU| < 16` on the 4096-bucket table domain (`Q40`), `< 8` on the 256-bucket table domain (`Q46`).
const SILU_Q40_VAL_BITS: u32 = 45;
const QSILU_Q46_VAL_BITS: u32 = 50;
/// Hadamard `Q48`: `|SiLU(gate) * up| < 2^9`.
const ACT_Q48_VAL_BITS: u32 = 57;

/// Clear-side check by the input owner: peak `|gamma_j x_j / rms(x)|` of one RMSNorm row.
fn rms_row_peak(row: &[f64], gamma: &[f64], eps: f64) -> f64 {
    let ms = row.iter().map(|v| v * v).sum::<f64>() / (row.len() as f64) + eps;
    row.iter().zip(gamma).map(|(x, g)| (x * g).abs()).fold(0.0, f64::max) / ms.sqrt()
}

/// Rotating-dealer exact unwrap of signed `Fp61` shares (`|val| < 2^val_bits`) into 3-of-3 `i64` shares of
/// `round(val / 2^shift)` (error `<= 1`), statistically masked with 40 bits of slack (`dark_nonlin::convert`).
pub fn rescale_fp61_to_int_shares_3pc(sh_fp: &[[u64; 3]], val_bits: u32, shift: u32, prg: &DealerPrg) -> Vec<[i64; 3]> {
    assert!(val_bits - shift + 1 <= I64_RESHARE_OUT_BITS, "rescaled bound 2^{} does not leave 40-bit slack inside i64", val_bits - shift + 1);
    rescale_fp61_to_i128_3pc(sh_fp, val_bits, shift, prg)
        .into_iter()
        .map(|s| s.map(|v| i64::try_from(v).expect("i64 share headroom")))
        .collect()
}

/// Exact 3PC conversion of `[gate_int]` `Fp61` shares into uniform `Z_{2^32}` shares of the `SiLU` spline input:
/// `Fp61 -> Z_2^128`, public per-column `Q59` scale, local truncation by 32 bits (within 1 ulp).
pub fn gate_fp61_to_silu_u32_3pc(gate_sh: &[[u64; 3]], m_tok: usize, n_ff: usize, col_scales: &[f64], prg: &DealerPrg) -> Vec<[u32; 3]> {
    assert_eq!(gate_sh.len(), m_tok * n_ff);
    let mult_q59: Vec<i128> = (0..n_ff)
        .map(|j| ((col_scales[j] / ACT_SCALE_F64) * ((1u128 << 59) as f64)).round() as i128)
        .collect();
    let z = fp61_to_z128_3pc(gate_sh, GATE_VAL_BITS, prg);
    let zm = prg.reserve(z.len() as u64);
    z.iter()
        .enumerate()
        .map(|(idx, p)| {
            let mask = zm.words::<1>(b"swiglu/gate-u32-zmask", idx as u64)[0];
            p.scale(mult_q59[idx % n_ff] as u128).add_public(1u128 << 31).trunc(32).add_public(0x8000_0000).to_ring_3pc(32, mask)
        })
        .collect()
}

/// Exact 3PC conversion of `[gate_int]` `Fp61` shares into uniform `Z_{2^22}` shares for 256-bucket quadratic `SiLU`.
pub fn gate_fp61_to_quad_u22_3pc(gate_sh: &[[u64; 3]], m_tok: usize, n_ff: usize, col_scales: &[f64], prg: &DealerPrg) -> Vec<[u32; 3]> {
    assert_eq!(gate_sh.len(), m_tok * n_ff);
    let mult_q50: Vec<i128> = (0..n_ff)
        .map(|j| ((col_scales[j] / ACT_SCALE_F64) * ((1u128 << 50) as f64)).round() as i128)
        .collect();
    let z = fp61_to_z128_3pc(gate_sh, GATE_VAL_BITS, prg);
    let zm = prg.reserve(z.len() as u64);
    z.iter()
        .enumerate()
        .map(|(idx, p)| {
            let mask = zm.words::<1>(b"swiglu/qgate-u22-zmask", idx as u64)[0];
            p.scale(mult_q50[idx % n_ff] as u128).add_public(1u128 << 31).trunc(32).add_public(1u128 << 21).to_ring_3pc(QUAD_RING_BITS as u32, mask)
        })
        .collect()
}

pub struct CustodianEncryptedBatch {
    pub rows_pad: usize,
    pub ct: SeededPt6ActCt,
    pub a_planes9: Vec<Vec<u8>>,
    pub a_centered: Vec<i64>,
    pub enc_ms: f64,
    pub expand_ms: f64,
}

impl CustodianEncryptedBatch {
    #[allow(clippy::too_many_arguments)]
    pub fn encrypt_3pc(
        ctx: &SubringPt6Ctx,
        keys: &Pt6CustodianKeys,
        crt9: &Exact9PlaneCrt,
        m_shares: &[[i64; 3]],
        m_tok: usize,
        k_pad: usize,
        seeds: &SeedSource,
    ) -> Self {
        let t0 = Instant::now();
        let ct = SeededPt6ActCt::encrypt_3custodian_shares(ctx, keys, m_shares, m_tok, k_pad, seeds);
        let enc_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        let (mut a_planes9, rows_pad) = ct.expand_6planes(TILE_R);
        let len = rows_pad * k_pad;
        for _ in 6..9 {
            a_planes9.push(vec![0u8; len]);
        }
        let a_cols = ct.a_cols();
        let mut a_centered = vec![0i64; len];
        let half = Q_PT6 / 2;
        let mut set_entry = |dst: usize, v: u64| {
            let vc = if v > half { (v as i64) - (Q_PT6 as i64) } else { v as i64 };
            a_centered[dst] = vc;
            for (pl, pr) in a_planes9[6..9].iter_mut().zip(&crt9.primes[6..9]) {
                pl[dst] = pr.from_i64(vc) as u8;
            }
        };
        for idx in 0..m_tok * k_pad {
            set_entry(idx, ct.b_body[idx]);
        }
        for (col, acol) in a_cols.iter().enumerate() {
            for (l, &v) in acol.iter().enumerate() {
                set_entry((m_tok + l) * k_pad + col, v);
            }
        }
        let expand_ms = t1.elapsed().as_secs_f64() * 1e3;
        Self { rows_pad, ct, a_planes9, a_centered, enc_ms, expand_ms }
    }
}

#[derive(Clone, Debug, Default)]
pub struct ProjStats {
    pub label: String,
    pub dims: (usize, usize, usize),
    pub precommitted_target: u64,
    pub nonces_tried: u64,
    pub honest_winners: u64,
    pub cheater_winners: u64,
    pub subtiles_per_nonce: u64,
    pub upload_bytes: usize,
    pub download_6p_bytes: usize,
    pub proof_cbor_bytes: usize,
    pub proof_flat_bytes: usize,
    pub enc_3pc_ms: f64,
    pub expand_ms: f64,
    pub commit_ms: f64,
    pub bare6_ms: f64,
    pub noise9_ms: f64,
    pub mine9_ms: f64,
    pub denoise9_ms: f64,
    pub solve9_wall_ms: f64,
    pub cheater9_wall_ms: f64,
    pub c_eff_ratio: f64,
    pub prove_tile_ms: f64,
    pub verify_tile_ms: f64,
    pub crt9_ms: f64,
    pub settle_ms: f64,
    pub dist_decrypt_3pc_ms: f64,
    pub cbor_enc_us: f64,
    pub cbor_dec_us: f64,
    pub flat_enc_us: f64,
    pub flat_dec_us: f64,
}

#[allow(clippy::too_many_arguments)]
pub fn mine_and_dist_decrypt_3pc(
    ctx: &SubringPt6Ctx,
    keys: &Pt6CustodianKeys,
    crt9: &Exact9PlaneCrt,
    enc: &CustodianEncryptedBatch,
    w: &QuantWeight,
    charge_upload: bool,
    epoch_id: u64,
    seeds: &SeedSource,
) -> (Vec<[u64; 3]>, ProjStats) {
    let d = Dims { m: enc.rows_pad, k: w.k_pad, n: w.n_pad, r: TILE_R };
    let t0 = Instant::now();
    let job = Job::commit(d, crt9.primes.to_vec(), enc.a_planes9.clone(), w.w_planes9.clone());
    let commit_ms = t0.elapsed().as_secs_f64() * 1e3;

    let tb = Instant::now();
    let _ = par_map(6, |t| bare_plane(&job, t));
    let bare6_ms = tb.elapsed().as_secs_f64() * 1e3;

    // Pre-commit difficulty target BEFORE sampling `eta` (`E[winners] = 6` per 9-plane sweep)
    let subtiles_per_nonce = (9 * d.transcript_subtiles()) as u64;
    let target_pre = u64::MAX / (subtiles_per_nonce / 6).max(1);
    let mut h_sig = Ts::new(ds::LEAF);
    h_sig.absorb(b"qwen35-l0-swiglu-precommit").absorb(w.name.as_bytes()).absorb_u64(epoch_id).absorb_u64(target_pre);
    let sigma = h_sig.digest();

    let (mut nonces_tried, mut hdr, mut outs9) = (0u64, Header { sigma, eta: 0, root: job.root() }, Vec::new());
    let (mut solve9_wall_ms, mut sum_n, mut sum_m, mut sum_d) = (0.0, 0.0, 0.0, 0.0);
    let (mut best_t, mut best_at, mut honest_winners) = (0usize, (0, 0, 0, 0, 0), 0u64);
    for eta in 1u64.. {
        nonces_tried += 1;
        hdr = Header { sigma, eta, root: job.root() };
        let ts = Instant::now();
        let res = par_map(9, |t| solve_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target_pre, true));
        solve9_wall_ms += ts.elapsed().as_secs_f64() * 1e3;
        outs9.clear();
        honest_winners = 0;
        let mut best_val = u64::MAX;
        for (t, (c_out, st, tm)) in res.into_iter().enumerate() {
            outs9.push(c_out);
            sum_n += tm.noise_ms;
            sum_m += tm.mine_ms;
            sum_d += tm.denoise_ms;
            honest_winners += st.winners;
            if st.best < best_val {
                best_val = st.best;
                best_t = t;
                best_at = st.best_at;
            }
        }
        if honest_winners > 0 {
            break;
        }
    }
    let scale_wall = solve9_wall_ms / (sum_n + sum_m + sum_d).max(1e-9);

    // Measure `solve_plane_stacked_cheater` on the exact same pre-committed `(Dims, Header, target_pre)`!
    let tch = Instant::now();
    let ch_stats = par_map(9, |t| solve_plane_stacked_cheater(&d, &job.primes[t], &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target_pre, true));
    let cheater9_wall_ms = tch.elapsed().as_secs_f64() * 1e3;
    let cheater_winners: u64 = ch_stats.iter().map(|s| s.winners).sum();

    let tp = Instant::now();
    let pf = prove_winning_tile(&job, &hdr, best_t, best_at.0 as usize, best_at.1 as usize, best_at.2 as usize, best_at.3 as usize, best_at.4 as usize);
    let prove_tile_ms = tp.elapsed().as_secs_f64() * 1e3;
    let tv = Instant::now();
    assert!(verify_winning_tile(&hdr, &d, &job.primes, &pf, DigestMode::TurboShake256, target_pre));
    let verify_tile_ms = tv.elapsed().as_secs_f64() * 1e3;

    let tc1 = Instant::now();
    let cbor_bytes = pf.to_deterministic_cbor();
    let cbor_enc_us = tc1.elapsed().as_secs_f64() * 1e6;
    let tc2 = Instant::now();
    assert_eq!(pf, WinningTileProof::from_deterministic_cbor(&cbor_bytes).expect("cbor"));
    let cbor_dec_us = tc2.elapsed().as_secs_f64() * 1e6;

    let tf1 = Instant::now();
    let flat_bytes = flat_wire::proof_to_flat_bytes(&pf);
    let flat_enc_us = tf1.elapsed().as_secs_f64() * 1e6;
    let tf2 = Instant::now();
    assert_eq!(pf, flat_wire::proof_from_flat_bytes(&flat_bytes).expect("flat"));
    let flat_dec_us = tf2.elapsed().as_secs_f64() * 1e6;

    let (settled, crt9_ms, settle_ms) = settle_9plane_output(crt9, &outs9, &enc.a_centered, w, &d, &job.root(), epoch_id == 1);

    let tdec = Instant::now();
    let shares_fp61 = enc.ct.distributed_decrypt_6planes_3pc(ctx, keys, &settled, &w.b_int8, seeds)
        .expect("settled token matches the ciphertext");
    let dist_decrypt_3pc_ms = tdec.elapsed().as_secs_f64() * 1e3;

    let st = ProjStats {
        label: w.name.clone(),
        dims: (d.m, d.k, d.n),
        precommitted_target: target_pre,
        nonces_tried,
        honest_winners,
        cheater_winners,
        subtiles_per_nonce,
        upload_bytes: if charge_upload { enc.ct.wan_bytes() } else { 0 },
        download_6p_bytes: 6 * d.m * d.n,
        proof_cbor_bytes: cbor_bytes.len(),
        proof_flat_bytes: flat_bytes.len(),
        enc_3pc_ms: if charge_upload { enc.enc_ms } else { 0.0 },
        expand_ms: if charge_upload { enc.expand_ms } else { 0.0 },
        commit_ms,
        bare6_ms,
        noise9_ms: sum_n * scale_wall,
        mine9_ms: sum_m * scale_wall,
        denoise9_ms: sum_d * scale_wall,
        solve9_wall_ms,
        cheater9_wall_ms: cheater9_wall_ms * (nonces_tried as f64),
        c_eff_ratio: solve9_wall_ms / (cheater9_wall_ms * (nonces_tried as f64)).max(1e-9),
        prove_tile_ms,
        verify_tile_ms,
        crt9_ms,
        settle_ms,
        dist_decrypt_3pc_ms,
        cbor_enc_us,
        cbor_dec_us,
        flat_enc_us,
        flat_dec_us,
    };
    (shares_fp61, st)
}

#[inline]
fn silu(x: f32) -> f32 { x / (1.0 + (-x).exp()) }
#[inline]
fn sigmoid(x: f32) -> f32 { 1.0 / (1.0 + (-x).exp()) }
#[inline]
fn softplus(x: f32) -> f32 { if x > 20.0 { x } else { x.exp().ln_1p() } }

fn rmsnorm_zero_centred(x: &[f32], w: &[f32], dim: usize) -> Vec<f32> {
    let mut out = vec![0.0f32; x.len()];
    for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
        let inv = 1.0 / (xr.iter().map(|v| v * v).sum::<f32>() / (dim as f32) + QWEN35_RMS_EPS).sqrt();
        for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
            *o = v * inv * (1.0 + g);
        }
    }
    out
}

fn proj_f32_rm(x: &[f32], m_tok: usize, w_rm: &[f32], n_out: usize, k_in: usize) -> Vec<f32> {
    let cols = par_map(n_out, |j| {
        let wr = &w_rm[j * k_in..(j + 1) * k_in];
        (0..m_tok).map(|i| x[i * k_in..(i + 1) * k_in].iter().zip(wr).map(|(a, b)| a * b).sum::<f32>()).collect::<Vec<f32>>()
    });
    let mut y = vec![0.0f32; m_tok * n_out];
    for (j, col) in cols.iter().enumerate() {
        for (i, &v) in col.iter().enumerate() {
            y[i * n_out + j] = v;
        }
    }
    y
}

pub enum ClearLayer {
    Gdn {
        ln_w: Vec<f32>, qkv: Vec<f32>, z: Vec<f32>, a_w: Vec<f32>, b_w: Vec<f32>,
        conv_w: Vec<f32>, a_log: Vec<f32>, dt_bias: Vec<f32>, norm_w: Vec<f32>, out_w: Vec<f32>,
        post_ln_w: Vec<f32>, gate_w: Vec<f32>, up_w: Vec<f32>, down_w: Vec<f32>,
    },
    FullAttn {
        ln_w: Vec<f32>, q_w: Vec<f32>, k_w: Vec<f32>, v_w: Vec<f32>, q_norm: Vec<f32>, k_norm: Vec<f32>, o_w: Vec<f32>,
        post_ln_w: Vec<f32>, gate_w: Vec<f32>, up_w: Vec<f32>, down_w: Vec<f32>,
    },
}

impl ClearLayer {
    pub fn load(shard: &SafetensorsShard, layer: usize) -> Result<Self, String> {
        let pfx = format!("model.language_model.layers.{layer}");
        let rd = |s: &str| shard.read_f32(&format!("{pfx}.{s}")).map(|(_, d)| d);
        if layer % 4 != 3 {
            Ok(Self::Gdn {
                ln_w: rd("input_layernorm.weight")?, qkv: rd("linear_attn.in_proj_qkv.weight")?,
                z: rd("linear_attn.in_proj_z.weight")?, a_w: rd("linear_attn.in_proj_a.weight")?,
                b_w: rd("linear_attn.in_proj_b.weight")?, conv_w: rd("linear_attn.conv1d.weight")?,
                a_log: rd("linear_attn.A_log")?, dt_bias: rd("linear_attn.dt_bias")?,
                norm_w: rd("linear_attn.norm.weight")?, out_w: rd("linear_attn.out_proj.weight")?,
                post_ln_w: rd("post_attention_layernorm.weight")?, gate_w: rd("mlp.gate_proj.weight")?,
                up_w: rd("mlp.up_proj.weight")?, down_w: rd("mlp.down_proj.weight")?,
            })
        } else {
            Ok(Self::FullAttn {
                ln_w: rd("input_layernorm.weight")?, q_w: rd("self_attn.q_proj.weight")?,
                k_w: rd("self_attn.k_proj.weight")?, v_w: rd("self_attn.v_proj.weight")?,
                q_norm: rd("self_attn.q_norm.weight")?, k_norm: rd("self_attn.k_norm.weight")?,
                o_w: rd("self_attn.o_proj.weight")?, post_ln_w: rd("post_attention_layernorm.weight")?,
                gate_w: rd("mlp.gate_proj.weight")?, up_w: rd("mlp.up_proj.weight")?, down_w: rd("mlp.down_proj.weight")?,
            })
        }
    }

    /// Computes ONLY the attention/GDN sub-block `h1 = hidden + Mixer(hidden)` (the residual stream entering SwiGLU).
    pub fn forward_mixer(&self, hidden: &[f32], segments: &[(usize, usize)]) -> Vec<f32> {
        let m_tok = hidden.len() / QWEN35_D_MODEL;
        match self {
            Self::Gdn { ln_w, qkv, z, a_w, b_w, conv_w, a_log, dt_bias, norm_w, out_w, .. } => {
                let x = rmsnorm_zero_centred(hidden, ln_w, QWEN35_D_MODEL);
                let hd = GDN_HEADS * GDN_DIM;
                let (qkv_v, z_v) = (proj_f32_rm(&x, m_tok, qkv, QWEN35_QKV_DIM, QWEN35_D_MODEL), proj_f32_rm(&x, m_tok, z, hd, QWEN35_D_MODEL));
                let (a_v, b_v) = (proj_f32_rm(&x, m_tok, a_w, GDN_HEADS, QWEN35_D_MODEL), proj_f32_rm(&x, m_tok, b_w, GDN_HEADS, QWEN35_D_MODEL));
                let mut core = vec![0.0f32; m_tok * hd];
                let q_scale = 1.0 / (GDN_DIM as f32).sqrt();
                for &(s0, slen) in segments {
                    let mut conv = vec![0.0f32; slen * QWEN35_QKV_DIM];
                    for t in 0..slen {
                        for ch in 0..QWEN35_QKV_DIM {
                            let mut acc = 0.0f32;
                            for kw in 0..QWEN35_CONV_W {
                                if let Some(src) = (t + kw).checked_sub(QWEN35_CONV_W - 1) {
                                    acc += qkv_v[(s0 + src) * QWEN35_QKV_DIM + ch] * conv_w[ch * QWEN35_CONV_W + kw];
                                }
                            }
                            conv[t * QWEN35_QKV_DIM + ch] = silu(acc);
                        }
                    }
                    for h in 0..GDN_HEADS {
                        let mut st = vec![0.0f32; GDN_DIM * GDN_DIM];
                        for t in 0..slen {
                            let row = &conv[t * QWEN35_QKV_DIM..(t + 1) * QWEN35_QKV_DIM];
                            let mut qt = row[h * GDN_DIM..(h + 1) * GDN_DIM].to_vec();
                            let mut kt = row[hd + h * GDN_DIM..hd + (h + 1) * GDN_DIM].to_vec();
                            let vt = &row[2 * hd + h * GDN_DIM..2 * hd + (h + 1) * GDN_DIM];
                            let inv_q = q_scale / (qt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                            for v in &mut qt { *v *= inv_q; }
                            let inv_k = 1.0 / (kt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                            for v in &mut kt { *v *= inv_k; }
                            let idx = (s0 + t) * GDN_HEADS + h;
                            let (bt, dec) = (sigmoid(b_v[idx]), (-a_log[h].exp() * softplus(a_v[idx] + dt_bias[h])).exp());
                            for sv in &mut st { *sv *= dec; }
                            let mut kv = [0.0f32; GDN_DIM];
                            for (i, &ki) in kt.iter().enumerate() {
                                for (acc, &sv) in kv.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) { *acc += sv * ki; }
                            }
                            let delta: [f32; GDN_DIM] = std::array::from_fn(|j| (vt[j] - kv[j]) * bt);
                            for (i, &ki) in kt.iter().enumerate() {
                                for (sv, &dj) in st[i * GDN_DIM..(i + 1) * GDN_DIM].iter_mut().zip(&delta) { *sv += ki * dj; }
                            }
                            let out_h = &mut core[(s0 + t) * hd + h * GDN_DIM..(s0 + t) * hd + (h + 1) * GDN_DIM];
                            for (i, &qi) in qt.iter().enumerate() {
                                for (yv, &sv) in out_h.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) { *yv += sv * qi; }
                            }
                        }
                    }
                }
                for (cr, zr) in core.as_chunks_mut::<GDN_DIM>().0.iter_mut().zip(z_v.as_chunks::<GDN_DIM>().0) {
                    let inv = 1.0 / (cr.iter().map(|v| v * v).sum::<f32>() / (GDN_DIM as f32) + QWEN35_RMS_EPS).sqrt();
                    for ((c, &w), &zg) in cr.iter_mut().zip(norm_w).zip(zr) { *c = w * (*c * inv) * silu(zg); }
                }
                let attn = proj_f32_rm(&core, m_tok, out_w, QWEN35_D_MODEL, hd);
                hidden.iter().zip(&attn).map(|(a, b)| a + b).collect()
            }
            Self::FullAttn { ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w, .. } => {
                forward_full_attn_mixer(hidden, segments, m_tok, ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w)
            }
        }
    }

    pub fn forward_swiglu_clear(&self, h1: &[f32]) -> Vec<f32> {
        let m_tok = h1.len() / QWEN35_D_MODEL;
        let (post_ln_w, gate_w, up_w, down_w) = match self {
            Self::Gdn { post_ln_w, gate_w, up_w, down_w, .. } | Self::FullAttn { post_ln_w, gate_w, up_w, down_w, .. } => (post_ln_w, gate_w, up_w, down_w),
        };
        let x2 = rmsnorm_zero_centred(h1, post_ln_w, QWEN35_D_MODEL);
        let g = proj_f32_rm(&x2, m_tok, gate_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let u = proj_f32_rm(&x2, m_tok, up_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let act: Vec<f32> = g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect();
        proj_f32_rm(&act, m_tok, down_w, QWEN35_D_MODEL, QWEN35_D_FF)
    }

    pub fn forward_full(&self, hidden: &[f32], segments: &[(usize, usize)]) -> Vec<f32> {
        let h1 = self.forward_mixer(hidden, segments);
        let y = self.forward_swiglu_clear(&h1);
        h1.iter().zip(&y).map(|(a, b)| a + b).collect()
    }
}

#[allow(clippy::too_many_arguments)]
fn forward_full_attn_mixer(
    hidden: &[f32], segments: &[(usize, usize)], m_tok: usize,
    ln_w: &[f32], q_w: &[f32], k_w: &[f32], v_w: &[f32], q_norm: &[f32], k_norm: &[f32], o_w: &[f32],
) -> Vec<f32> {
    let x1 = rmsnorm_zero_centred(hidden, ln_w, QWEN35_D_MODEL);
    let qg = proj_f32_rm(&x1, m_tok, q_w, 4096, QWEN35_D_MODEL);
    let kr = proj_f32_rm(&x1, m_tok, k_w, 512, QWEN35_D_MODEL);
    let vr = proj_f32_rm(&x1, m_tok, v_w, 512, QWEN35_D_MODEL);
    let mut attn_gated = vec![0.0f32; m_tok * 2048];
    let rope64 = |v: &mut [f32], pos: usize| {
        for i in 0..32 {
            let ang = (pos as f32) / (10_000_000.0_f64.powf((2 * i) as f64 / 64.0) as f32);
            let (c, s, x0, x1) = (ang.cos(), ang.sin(), v[i], v[i + 32]);
            v[i] = x0 * c - x1 * s;
            v[i + 32] = x1 * c + x0 * s;
        }
    };
    for &(s0, slen) in segments {
        let (mut q_rot, mut gates, mut k_rot) = (vec![0.0f32; slen * 2048], vec![0.0f32; slen * 2048], vec![0.0f32; slen * 512]);
        for t in 0..slen {
            let qgr = &qg[(s0 + t) * 4096..(s0 + t + 1) * 4096];
            for h in 0..8 {
                let mut qn = rmsnorm_zero_centred(&qgr[h * 512..h * 512 + 256], q_norm, 256);
                rope64(&mut qn, t);
                q_rot[(t * 8 + h) * 256..(t * 8 + h + 1) * 256].copy_from_slice(&qn);
                gates[(t * 8 + h) * 256..(t * 8 + h + 1) * 256].copy_from_slice(&qgr[h * 512 + 256..(h + 1) * 512]);
            }
            let krow = &kr[(s0 + t) * 512..(s0 + t + 1) * 512];
            for kh in 0..2 {
                let mut kn = rmsnorm_zero_centred(&krow[kh * 256..(kh + 1) * 256], k_norm, 256);
                rope64(&mut kn, t);
                k_rot[(t * 2 + kh) * 256..(t * 2 + kh + 1) * 256].copy_from_slice(&kn);
            }
        }
        for t in 0..slen {
            for h in 0..8 {
                let kh = h / 4;
                let qv = &q_rot[(t * 8 + h) * 256..(t * 8 + h + 1) * 256];
                let mut sc: Vec<f32> = (0..=t).map(|tp| qv.iter().zip(&k_rot[(tp * 2 + kh) * 256..(tp * 2 + kh + 1) * 256]).map(|(a, b)| a * b).sum::<f32>() * 0.0625).collect();
                let mx = sc.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let mut dn = 0.0f32;
                for v in &mut sc { *v = (*v - mx).exp(); dn += *v; }
                let out_h = &mut attn_gated[(s0 + t) * 2048 + h * 256..(s0 + t) * 2048 + (h + 1) * 256];
                for (tp, &wt) in sc.iter().enumerate() {
                    let w = wt / dn;
                    for (o, &vd) in out_h.iter_mut().zip(&vr[(s0 + tp) * 512 + kh * 256..(s0 + tp) * 512 + (kh + 1) * 256]) { *o += w * vd; }
                }
                for (o, &gd) in out_h.iter_mut().zip(&gates[(t * 8 + h) * 256..(t * 8 + h + 1) * 256]) { *o *= sigmoid(gd); }
            }
        }
    }
    let ao = proj_f32_rm(&attn_gated, m_tok, o_w, QWEN35_D_MODEL, 2048);
    hidden.iter().zip(&ao).map(|(a, b)| a + b).collect()
}

pub struct Swiglu3PcReport {
    pub y_dark: Vec<f32>,
    pub rmsnorm_3pc_ms: f64,
    pub rmsnorm_dpf_bytes: usize,
    pub silu_3pc_ms: f64,
    pub silu_dpf_bytes: usize,
    pub hadamard_3pc_ms: f64,
    pub rescale_3pc_ms: f64,
    pub projs: [ProjStats; 3],
    pub ct_unif: CtUniformityStats,
    pub sample_ct: SeededPt6ActCt,
}

#[allow(clippy::too_many_arguments)]
pub fn run_layer0_swiglu_3custodian(
    h_in: &[f32],
    m_tok: usize,
    pub_rms_prescale: f64,
    post_ln_w: &[f32],
    w_gate: &QuantWeight,
    w_up: &QuantWeight,
    w_down: &QuantWeight,
    ctx: &SubringPt6Ctx,
    keys: &Pt6CustodianKeys,
    crt9: &Exact9PlaneCrt,
) -> Swiglu3PcReport {
    // 1. 3-Custodian Verifiable `RMSNorm(h)` (`dark-nonlin` DPF `rsqrt` spline + `B61Ext5` SPDZ MACs)
    // Scale-invariance `RMSNorm(h; eps) == RMSNorm(c * h; c^2 * eps)` centers Layer-0 variance in `[0.04, 16.04)`.
    let rsqrt_tab = SplineTable4096::rsqrt_range(0.04, 16.0);
    let silu_tab = SplineTable4096::silu();
    let gamma: Vec<f64> = post_ln_w.iter().map(|&w| 1.0 + (w as f64)).collect();
    let eps_scaled = pub_rms_prescale * pub_rms_prescale * (QWEN35_RMS_EPS as f64);
    let tr0 = Instant::now();
    let mut rms_spdz = SpdzLayerContext::new([0x21u8; 16]);
    let mut x_q40_all = Vec::with_capacity(m_tok * QWEN35_D_MODEL);
    let mut rms_kb = 0usize;
    for i in 0..m_tok {
        let row_f64: Vec<f64> = h_in[i * QWEN35_D_MODEL..(i + 1) * QWEN35_D_MODEL]
            .iter()
            .map(|&v| (v as f64) * pub_rms_prescale)
            .collect();
        assert!(rms_row_peak(&row_f64, &gamma, eps_scaled) < (1u64 << (X1_Q40_VAL_BITS - 40)) as f64, "row {i}: RMSNorm output exceeds the rescale bound");
        let x_q20 = share_f64_vec_q20(&row_f64, &[0x30 + (i as u8); 16]).expect("RMSNorm row within the exact-unwrap range");
        let rms = eval_rmsnorm_3pc(&x_q20, &gamma, eps_scaled, &rsqrt_tab, &mut rms_spdz).expect("rmsnorm 3pc");
        rms_kb += 2 * rms.dpf_key_bytes;
        x_q40_all.extend_from_slice(&rms.y_q40);
    }
    rms_spdz.verify_layer_batch(b"qwen35-l0-rmsnorm").expect("rmsnorm SPDZ MAC valid");
    let rmsnorm_3pc_ms = tr0.elapsed().as_secs_f64() * 1e3;

    // 2. Rescale `[x]_{Q40} -> [m_x]_{Q7}` + 3-Custodian Threshold RLWE Share Encryption (`s = s_0 + s_1 + s_2`)
    let trs0 = Instant::now();
    let conv_prg = DealerPrg::new([0x41u8; 16]);
    let m_x_sh = rescale_fp61_to_int_shares_3pc(&x_q40_all, X1_Q40_VAL_BITS, 40 - ACT_SCALE_BITS, &conv_prg);
    let mut rescale_3pc_ms = trs0.elapsed().as_secs_f64() * 1e3;
    let enc_x1 = CustodianEncryptedBatch::encrypt_3pc(
        ctx, keys, crt9, &m_x_sh, m_tok, QWEN35_D_MODEL, &SeedSource::OsEntropy,
    );
    let ct_unif = check_ct_uniformity(&enc_x1.ct);
    let sample_ct = enc_x1.ct.clone();

    // 3. `Dark-PoUW` Mining + `B61Ext5` Settlement + Distributed 3PC Decryption on `W_gate` and `W_up`
    let (gate_sh, st_gate) = mine_and_dist_decrypt_3pc(ctx, keys, crt9, &enc_x1, w_gate, true, 1, &SeedSource::OsEntropy);
    let (up_sh, st_up) = mine_and_dist_decrypt_3pc(ctx, keys, crt9, &enc_x1, w_up, false, 2, &SeedSource::OsEntropy);

    // 4. 3-Custodian Verifiable `SiLU(gate)` (`143,360` DPF Taylor splines + `B61Ext5` SPDZ MACs)
    let trs1 = Instant::now();
    let gate_u32 = gate_fp61_to_silu_u32_3pc(&gate_sh, m_tok, QWEN35_D_FF, &w_gate.col_scales, &conv_prg);
    rescale_3pc_ms += trs1.elapsed().as_secs_f64() * 1e3;

    let tsi = Instant::now();
    let mut silu_spdz = SpdzLayerContext::new([0x82u8; 16]);
    let (silu_q40, _views, silu_one_kb) = eval_spline_layer_3pc(&silu_tab, &gate_u32, &mut silu_spdz, &FaultInjection::default()).expect("silu 3pc");
    silu_spdz.verify_layer_batch(b"qwen35-l0-silu").expect("silu SPDZ MAC valid");
    let silu_3pc_ms = tsi.elapsed().as_secs_f64() * 1e3;
    let silu_dpf_bytes = 2 * gate_u32.len() * silu_one_kb;

    // 5. 3-Custodian Beaver Hadamard `SiLU(gate) ⊙ up` (`Q20 * Q28 -> Q48` in `Fp61`, zero `up` wrap!) + Rescale `Q48 -> Q10`
    let thad = Instant::now();
    let silu_q20_fp = rescale_fp61_3pc(&silu_q40, SILU_Q40_VAL_BITS, 20, &conv_prg);
    let up_scale_q28: Vec<u64> = (0..QWEN35_D_FF)
        .map(|j| ((w_up.col_scales[j] / ACT_SCALE_F64) * ((1u64 << 28) as f64)).round() as u64)
        .collect();
    let act_q48: Vec<[u64; 3]> = (0..m_tok * QWEN35_D_FF)
        .map(|idx| {
            let sc28 = up_scale_q28[idx % QWEN35_D_FF];
            let s_fp = silu_q20_fp[idx];
            let u_fp = up_sh[idx].map(|v| fp61_mul(v, sc28));
            mul_fp61_3pc_ts256(s_fp, u_fp, &[0x85u8; 16], b"swiglu/hadamard-beaver", idx as u64)
        })
        .collect();
    let hadamard_3pc_ms = thad.elapsed().as_secs_f64() * 1e3;

    let trs2 = Instant::now();
    let m_act_sh = rescale_fp61_to_int_shares_3pc(&act_q48, ACT_Q48_VAL_BITS, 48 - ACT_SCALE_BITS, &conv_prg);
    rescale_3pc_ms += trs2.elapsed().as_secs_f64() * 1e3;

    // 6. Second Threshold RLWE Share Encryption + `Dark-PoUW` Mining on `W_down` (`3584 -> 1024`) + Distributed Decrypt
    let enc_act = CustodianEncryptedBatch::encrypt_3pc(
        ctx, keys, crt9, &m_act_sh, m_tok, QWEN35_D_FF, &SeedSource::OsEntropy,
    );
    let (down_sh, st_down) = mine_and_dist_decrypt_3pc(ctx, keys, crt9, &enc_act, w_down, true, 3, &SeedSource::OsEntropy);

    // Client reconstructs final Layer-0 SwiGLU output `y_dark` from the 3 custodian shares
    let mut y_dark = vec![0.0f32; m_tok * QWEN35_D_MODEL];
    for i in 0..m_tok {
        for j in 0..QWEN35_D_MODEL {
            let sh = down_sh[i * QWEN35_D_MODEL + j];
            let sum = fp61_add(fp61_add(sh[0], sh[1]), sh[2]);
            let signed = if sum <= P61 / 2 { sum as i64 } else { -((P61 - sum) as i64) };
            y_dark[i * QWEN35_D_MODEL + j] = ((signed as f64) * (w_down.col_scales[j] / ACT_SCALE_F64)) as f32;
        }
    }

    Swiglu3PcReport {
        y_dark, rmsnorm_3pc_ms, rmsnorm_dpf_bytes: rms_kb, silu_3pc_ms, silu_dpf_bytes,
        hadamard_3pc_ms, rescale_3pc_ms, projs: [st_gate, st_up, st_down], ct_unif, sample_ct,
    }
}

#[allow(clippy::too_many_arguments)]
fn mine_and_dist_decrypt_compact_mlwe_3pc(
    hints: &[CompactWeightHint; 3],
    crt9: &Exact9PlaneCrt,
    ct: &CompactMlweActCt,
    enc_ms: f64,
    w: &QuantWeight,
    charge_upload: bool,
    epoch_id: u64,
    seeds: &SeedSource,
) -> (Vec<[u64; 3]>, ProjStats) {
    let te = Instant::now();
    let (b_planes9, b_centered, m_pad) = ct.expand_planes_for_miner(TILE_R, &crt9.primes);
    let expand_ms = te.elapsed().as_secs_f64() * 1e3;

    let d = Dims { m: m_pad, k: w.k_pad, n: w.n_pad, r: TILE_R };
    let t0 = Instant::now();
    let job = Job::commit(d, crt9.primes.to_vec(), b_planes9, w.w_planes9.clone());
    let commit_ms = t0.elapsed().as_secs_f64() * 1e3;

    let tb = Instant::now();
    let _ = par_map(6, |t| bare_plane(&job, t));
    let bare6_ms = tb.elapsed().as_secs_f64() * 1e3;

    let subtiles_per_nonce = (9 * d.transcript_subtiles()) as u64;
    let target_pre = u64::MAX / (subtiles_per_nonce / 6).max(1);
    let mut h_sig = Ts::new(ds::LEAF);
    h_sig.absorb(b"qwen35-cmlwe-precommit").absorb(w.name.as_bytes()).absorb_u64(epoch_id).absorb_u64(target_pre);
    let sigma = h_sig.digest();

    let (mut nonces_tried, mut hdr, mut outs9) = (0u64, Header { sigma, eta: 0, root: job.root() }, Vec::new());
    let (mut solve9_wall_ms, mut sum_n, mut sum_m, mut sum_d) = (0.0, 0.0, 0.0, 0.0);
    let (mut best_t, mut best_at, mut honest_winners) = (0usize, (0, 0, 0, 0, 0), 0u64);
    for eta in 1u64.. {
        nonces_tried += 1;
        hdr = Header { sigma, eta, root: job.root() };
        let ts = Instant::now();
        let res = par_map(9, |t| solve_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target_pre, true));
        solve9_wall_ms += ts.elapsed().as_secs_f64() * 1e3;
        outs9.clear();
        honest_winners = 0;
        let mut best_val = u64::MAX;
        for (t, (c_out, st, tm)) in res.into_iter().enumerate() {
            outs9.push(c_out);
            sum_n += tm.noise_ms;
            sum_m += tm.mine_ms;
            sum_d += tm.denoise_ms;
            honest_winners += st.winners;
            if st.best < best_val {
                best_val = st.best;
                best_t = t;
                best_at = st.best_at;
            }
        }
        if honest_winners > 0 { break; }
    }
    let scale_wall = solve9_wall_ms / (sum_n + sum_m + sum_d).max(1e-9);

    let tch = Instant::now();
    let ch_stats = par_map(9, |t| solve_plane_stacked_cheater(&d, &job.primes[t], &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target_pre, true));
    let cheater9_wall_ms = tch.elapsed().as_secs_f64() * 1e3;
    let cheater_winners: u64 = ch_stats.iter().map(|s| s.winners).sum();

    let tp = Instant::now();
    let pf = prove_winning_tile(&job, &hdr, best_t, best_at.0 as usize, best_at.1 as usize, best_at.2 as usize, best_at.3 as usize, best_at.4 as usize);
    let prove_tile_ms = tp.elapsed().as_secs_f64() * 1e3;
    let tv = Instant::now();
    assert!(verify_winning_tile(&hdr, &d, &job.primes, &pf, DigestMode::TurboShake256, target_pre));
    let verify_tile_ms = tv.elapsed().as_secs_f64() * 1e3;

    let cbor_bytes = pf.to_deterministic_cbor();
    let flat_bytes = flat_wire::proof_to_flat_bytes(&pf);

    let (settled, crt9_ms, settle_ms) = settle_9plane_output(crt9, &outs9, &b_centered, w, &d, &job.root(), epoch_id == 101);

    // Custodians decrypt ONLY the `ct.t_tok * d.n` active entries of the settled product.
    let tdec = Instant::now();
    let shares_fp61 = ct.distributed_decrypt_active_rows_3pc(hints, &settled, d.n, seeds).expect("settled token matches the ciphertext");
    let dist_decrypt_3pc_ms = tdec.elapsed().as_secs_f64() * 1e3;

    let st = ProjStats {
        label: w.name.clone(), dims: (d.m, d.k, d.n), precommitted_target: target_pre,
        nonces_tried, honest_winners, cheater_winners, subtiles_per_nonce,
        upload_bytes: if charge_upload { ct.wan_upload_bytes() } else { 0 },
        download_6p_bytes: ct.wan_download_6p_bytes(d.n),
        proof_cbor_bytes: cbor_bytes.len(), proof_flat_bytes: flat_bytes.len(),
        enc_3pc_ms: if charge_upload { enc_ms } else { 0.0 },
        expand_ms: if charge_upload { expand_ms } else { 0.0 },
        commit_ms, bare6_ms,
        noise9_ms: sum_n * scale_wall, mine9_ms: sum_m * scale_wall, denoise9_ms: sum_d * scale_wall,
        solve9_wall_ms, cheater9_wall_ms: cheater9_wall_ms * (nonces_tried as f64),
        c_eff_ratio: solve9_wall_ms / (cheater9_wall_ms * (nonces_tried as f64)).max(1e-9),
        prove_tile_ms, verify_tile_ms, crt9_ms, settle_ms, dist_decrypt_3pc_ms,
        cbor_enc_us: 0.0, cbor_dec_us: 0.0, flat_enc_us: 0.0, flat_dec_us: 0.0,
    };
    (shares_fp61, st)
}

#[allow(clippy::too_many_arguments)]
pub fn run_layer0_swiglu_v2_compact_quad(
    h_in: &[f32],
    m_tok: usize,
    pub_rms_prescale: f64,
    post_ln_w: &[f32],
    w_gate: &QuantWeight,
    w_up: &QuantWeight,
    w_down: &QuantWeight,
    sk_1024: &CompactMlweKey,
    sk_3584: &CompactMlweKey,
    hints_gate: &[CompactWeightHint; 3],
    hints_up: &[CompactWeightHint; 3],
    hints_down: &[CompactWeightHint; 3],
    crt9: &Exact9PlaneCrt,
) -> Swiglu3PcReport {
    let rsqrt_tab = SplineTable4096::rsqrt_range(0.04, 16.0);
    // Same 22-bit ring layout as the scalar `SplineTable256Quad::silu` (x_min -8, tick 2^-18, Q46 output), with the
    // vector payload and the batched one-hot check instead of the unit-sum test.
    let qsilu_tab = VecSplineTable::quad256(-8.0, 16.0, |x| x / (1.0 + (-x).exp()));
    let gamma: Vec<f64> = post_ln_w.iter().map(|&w| 1.0 + (w as f64)).collect();
    let eps_scaled = pub_rms_prescale * pub_rms_prescale * (QWEN35_RMS_EPS as f64);

    let tr0 = Instant::now();
    let mut rms_spdz = SpdzLayerContext::new([0x22u8; 16]);
    let mut x_q40_all = Vec::with_capacity(m_tok * QWEN35_D_MODEL);
    let mut rms_kb = 0usize;
    for i in 0..m_tok {
        let row_f64: Vec<f64> = h_in[i * QWEN35_D_MODEL..(i + 1) * QWEN35_D_MODEL].iter().map(|&v| (v as f64) * pub_rms_prescale).collect();
        assert!(rms_row_peak(&row_f64, &gamma, eps_scaled) < (1u64 << (X1_Q40_VAL_BITS - 40)) as f64, "row {i}: RMSNorm output exceeds the rescale bound");
        let x_q20 = share_f64_vec_q20(&row_f64, &[0x30 + (i as u8); 16]).expect("RMSNorm row within the exact-unwrap range");
        let rms = eval_rmsnorm_3pc(&x_q20, &gamma, eps_scaled, &rsqrt_tab, &mut rms_spdz).expect("rmsnorm 3pc");
        rms_kb += 2 * rms.dpf_key_bytes;
        x_q40_all.extend_from_slice(&rms.y_q40);
    }
    rms_spdz.verify_layer_batch(b"qwen35-v2-rmsnorm").expect("rmsnorm SPDZ valid");
    let rmsnorm_3pc_ms = tr0.elapsed().as_secs_f64() * 1e3;

    let trs0 = Instant::now();
    let conv_prg = DealerPrg::new([0x42u8; 16]);
    let m_x_sh = rescale_fp61_to_int_shares_3pc(&x_q40_all, X1_Q40_VAL_BITS, 40 - ACT_SCALE_BITS, &conv_prg);
    let mut rescale_3pc_ms = trs0.elapsed().as_secs_f64() * 1e3;

    let te1 = Instant::now();
    let ct_x1 = sk_1024.encrypt_3custodian_shares(&m_x_sh, m_tok, &SeedSource::OsEntropy).expect("within sample cap");
    let enc_x1_ms = te1.elapsed().as_secs_f64() * 1e3;
    let dummy_pt6 = SeededPt6ActCt { b_tok: ct_x1.t_tok, k: ct_x1.k, seed_a: ct_x1.seed_a, batch: ct_x1.batch, b_body: ct_x1.b_body.clone() };
    let ct_unif = check_ct_uniformity(&dummy_pt6);

    let (gate_sh, st_gate) = mine_and_dist_decrypt_compact_mlwe_3pc(hints_gate, crt9, &ct_x1, enc_x1_ms, w_gate, true, 101, &SeedSource::OsEntropy);
    let (up_sh, st_up) = mine_and_dist_decrypt_compact_mlwe_3pc(hints_up, crt9, &ct_x1, 0.0, w_up, false, 102, &SeedSource::OsEntropy);

    let trs1 = Instant::now();
    let gate_u22 = gate_fp61_to_quad_u22_3pc(&gate_sh, m_tok, QWEN35_D_FF, &w_gate.col_scales, &conv_prg);
    rescale_3pc_ms += trs1.elapsed().as_secs_f64() * 1e3;

    let tsi = Instant::now();
    let mut silu_spdz = SpdzLayerContext::new([0x87u8; 16]);
    let ((silu_q46, _views, silu_one_kb), _vstats) = eval_vec_spline_layer_3pc(&qsilu_tab, &gate_u22, &mut silu_spdz, &FaultInjection::default()).expect("quad silu 3pc (one-hot checked)");
    silu_spdz.verify_layer_batch(b"qwen35-v2-quad-silu").expect("quad silu SPDZ valid");
    let silu_3pc_ms = tsi.elapsed().as_secs_f64() * 1e3;
    let silu_dpf_bytes = 2 * gate_u22.len() * silu_one_kb;

    let thad = Instant::now();
    let silu_q20_fp = rescale_fp61_3pc(&silu_q46, QSILU_Q46_VAL_BITS, 26, &conv_prg);
    let up_scale_q28: Vec<u64> = (0..QWEN35_D_FF).map(|j| ((w_up.col_scales[j] / ACT_SCALE_F64) * ((1u64 << 28) as f64)).round() as u64).collect();
    let act_q48: Vec<[u64; 3]> = (0..m_tok * QWEN35_D_FF)
        .map(|idx| {
            let sc28 = up_scale_q28[idx % QWEN35_D_FF];
            mul_fp61_3pc_ts256(silu_q20_fp[idx], up_sh[idx].map(|v| fp61_mul(v, sc28)), &[0x89u8; 16], b"swiglu-v2/hadamard", idx as u64)
        })
        .collect();
    let hadamard_3pc_ms = thad.elapsed().as_secs_f64() * 1e3;

    let trs2 = Instant::now();
    let m_act_sh = rescale_fp61_to_int_shares_3pc(&act_q48, ACT_Q48_VAL_BITS, 48 - ACT_SCALE_BITS, &conv_prg);
    rescale_3pc_ms += trs2.elapsed().as_secs_f64() * 1e3;

    let te2 = Instant::now();
    let ct_act = sk_3584.encrypt_3custodian_shares(&m_act_sh, m_tok, &SeedSource::OsEntropy).expect("within sample cap");
    let enc_act_ms = te2.elapsed().as_secs_f64() * 1e3;
    let (down_sh, st_down) = mine_and_dist_decrypt_compact_mlwe_3pc(hints_down, crt9, &ct_act, enc_act_ms, w_down, true, 103, &SeedSource::OsEntropy);

    let mut y_dark = vec![0.0f32; m_tok * QWEN35_D_MODEL];
    for i in 0..m_tok {
        for j in 0..QWEN35_D_MODEL {
            let sh = down_sh[i * QWEN35_D_MODEL + j];
            let sum = fp61_add(fp61_add(sh[0], sh[1]), sh[2]);
            let signed = if sum <= P61 / 2 { sum as i64 } else { -((P61 - sum) as i64) };
            y_dark[i * QWEN35_D_MODEL + j] = ((signed as f64) * (w_down.col_scales[j] / ACT_SCALE_F64)) as f32;
        }
    }

    Swiglu3PcReport {
        y_dark, rmsnorm_3pc_ms, rmsnorm_dpf_bytes: rms_kb, silu_3pc_ms, silu_dpf_bytes,
        hadamard_3pc_ms, rescale_3pc_ms, projs: [st_gate, st_up, st_down], ct_unif, sample_ct: dummy_pt6,
    }
}

fn cosine_sim(a: &[f32], b: &[f32]) -> f64 {
    let (mut ab, mut aa, mut bb) = (0.0f64, 0.0f64, 0.0f64);
    for (&x, &y) in a.iter().zip(b) {
        let (xf, yf) = (x as f64, y as f64);
        ab += xf * yf;
        aa += xf * xf;
        bb += yf * yf;
    }
    ab / (aa.sqrt() * bb.sqrt()).max(1e-30)
}

fn top_k_indices(logits: &[f32], k: usize) -> Vec<(usize, f32)> {
    let mut idx: Vec<(usize, f32)> = logits.iter().copied().enumerate().collect();
    idx.sort_by(|a, b| b.1.total_cmp(&a.1));
    idx.truncate(k);
    idx
}

fn locate_snapshot() -> Result<PathBuf, String> {
    snapshot_dir_from_env()
        .or_else(discover_hf_cache_snapshot)
        .ok_or_else(|| "Qwen/Qwen3.5-0.8B-Base snapshot not found in HF cache".into())
}

fn main() -> Result<(), String> {
    set_num_threads(0);
    let snap_dir = locate_snapshot()?;
    println!("=== Audited 3-Custodian + Dark-PoUW Qwen/Qwen3.5-0.8B-Base Layer-0 SwiGLU E2E ===");
    println!("Snapshot: {} | threads={} | r={TILE_R}", snap_dir.display(), num_threads());

    let t_load = Instant::now();
    let tok = QwenBpeTokenizer::from_file(&Path::new(&snap_dir).join(QWEN35_TOKENIZER))?;
    let shard = SafetensorsShard::open(&Path::new(&snap_dir).join(QWEN35_SAFETENSORS))?;
    let crt9 = Exact9PlaneCrt::new();
    let layers: Vec<ClearLayer> = (0..24).map(|l| ClearLayer::load(&shard, l)).collect::<Result<_, _>>()?;
    let (_, final_norm_w) = shard.read_f32(FINAL_NORM_TENSOR)?;
    let (_, embed_f32) = shard.read_f32(EMBED_TENSOR)?;
    let ClearLayer::Gdn { post_ln_w, gate_w, up_w, down_w, .. } = &layers[0] else { unreachable!() };
    let qw_gate = QuantWeight::from_rowmajor_f32("layers.0.mlp.gate_proj", gate_w, QWEN35_D_FF, QWEN35_D_MODEL, &crt9);
    let qw_up = QuantWeight::from_rowmajor_f32("layers.0.mlp.up_proj", up_w, QWEN35_D_FF, QWEN35_D_MODEL, &crt9);
    let qw_down = QuantWeight::from_rowmajor_f32("layers.0.mlp.down_proj", down_w, QWEN35_D_MODEL, QWEN35_D_FF, &crt9);
    let load_s = t_load.elapsed().as_secs_f64();

    let (mut all_ids, mut segments) = (Vec::new(), Vec::new());
    for &(name, prompt) in &PROMPTS {
        let ids = tok.encode(prompt)?;
        let pieces: Vec<String> = ids.iter().map(|&id| format!("{:?}", tok.token_text(id))).collect();
        segments.push((all_ids.len(), ids.len()));
        println!("Prompt [{name}] ({} tok): {:?} -> {}", ids.len(), prompt, pieces.join(" "));
        all_ids.extend_from_slice(&ids);
    }
    let m_tok = all_ids.len();
    let mut emb = Vec::with_capacity(m_tok * QWEN35_D_MODEL);
    for &id in &all_ids {
        emb.extend_from_slice(&embed_f32[(id as usize) * QWEN35_D_MODEL..(id as usize + 1) * QWEN35_D_MODEL]);
    }

    // Public offline Layer-0 variance calibration (computed on fixed public text, zero private prompt access!)
    let calib_ids = tok.encode("Public offline calibration sentence for Layer-0 RMSNorm scale.")?;
    let calib_emb: Vec<f32> = calib_ids.iter().flat_map(|&id| embed_f32[(id as usize) * QWEN35_D_MODEL..(id as usize + 1) * QWEN35_D_MODEL].iter().copied()).collect();
    let calib_h0 = layers[0].forward_mixer(&calib_emb, &[(0, calib_ids.len())]);
    let calib_msq = calib_h0.iter().map(|&v| (v as f64) * (v as f64)).sum::<f64>() / (calib_h0.len() as f64);
    let pub_rms_prescale = 1.0 / calib_msq.sqrt();

    // Real Layer-0 residual stream `h` entering SwiGLU MLP + Cleartext `BF16/f32` SwiGLU reference `y_ref`
    let h_l0 = layers[0].forward_mixer(&emb, &segments);
    let y_ref = layers[0].forward_swiglu_clear(&h_l0);

    // 1. Baseline: Subring-RLWE (`rows_pad = 2432`) + 4096-Bucket Linear DPF `SiLU`
    let ctx = SubringPt6Ctx::new();
    // Key seeds are fixed for a reproducible benchmark; every seed_a, seed_e_p and decryption mask is OS-random.
    let sk_sh = keygen_pt6_3custodian(&ctx, &SeedSource::FixedForBenchmark(b"qwen35-3custodian-key"));
    println!(
        "\n--- [V1 Baseline] Subring-RLWE (rows_pad=2432) + 4096-Bucket Linear DPF (sk_l1=[{},{},{}]) ---",
        sk_sh.shares[0].l1_norm, sk_sh.shares[1].l1_norm, sk_sh.shares[2].l1_norm
    );
    let rep = run_layer0_swiglu_3custodian(&h_l0, m_tok, pub_rms_prescale, post_ln_w, &qw_gate, &qw_up, &qw_down, &ctx, &sk_sh, &crt9);
    let y_cos = cosine_sim(&y_ref, &rep.y_dark);
    let y_max_abs = y_ref.iter().zip(&rep.y_dark).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
    println!("  V1 Layer-0 SwiGLU Fidelity: cosine={y_cos:.8}, max_abs_diff={y_max_abs:.5}");
    assert!(y_cos > 0.999 && rep.ct_unif.quantile_z_score.abs() < 4.0);

    // 2. Optimized V2: Offline `U_p = S_p * W` Key-Weight Hints + `CompactMlwe` (`T` rows!) + 256-Bucket Quadratic DPF `SiLU`
    println!("\n--- [V2 Optimized] Compact-MLWE (`U_p = S_p * W`, m_pad=128, T=40 rows, d_LWE={D_LWE}) + 256-Bucket Quadratic DPF ---");
    let th_pre = Instant::now();
    let sk_cmlwe_1024 = CompactMlweKey::keygen_3custodian(QWEN35_D_MODEL, &SeedSource::FixedForBenchmark(b"qwen35-cmlwe-k1024"));
    let sk_cmlwe_3584 = CompactMlweKey::keygen_3custodian(QWEN35_D_FF, &SeedSource::FixedForBenchmark(b"qwen35-cmlwe-k3584"));
    let hints_gate = CompactWeightHint::precompute_3custodian(&sk_cmlwe_1024, &qw_gate.b_int8, QWEN35_D_MODEL, QWEN35_D_FF);
    let hints_up = CompactWeightHint::precompute_3custodian(&sk_cmlwe_1024, &qw_up.b_int8, QWEN35_D_MODEL, QWEN35_D_FF);
    let hints_down = CompactWeightHint::precompute_3custodian(&sk_cmlwe_3584, &qw_down.b_int8, QWEN35_D_FF, QWEN35_D_MODEL);
    let offline_hint_ms = th_pre.elapsed().as_secs_f64() * 1e3;

    let rep_v2 = run_layer0_swiglu_v2_compact_quad(
        &h_l0, m_tok, pub_rms_prescale, post_ln_w, &qw_gate, &qw_up, &qw_down,
        &sk_cmlwe_1024, &sk_cmlwe_3584, &hints_gate, &hints_up, &hints_down, &crt9,
    );
    let y_v2_cos = cosine_sim(&y_ref, &rep_v2.y_dark);
    let y_v2_max_abs = y_ref.iter().zip(&rep_v2.y_dark).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
    println!("  V2 Layer-0 SwiGLU Fidelity: cosine={y_v2_cos:.8}, max_abs_diff={y_v2_max_abs:.5} (offline hints={offline_hint_ms:.1}ms)");
    assert!(y_v2_cos > 0.999 && rep_v2.ct_unif.quantile_z_score.abs() < 4.0);

    // Propagate `h_l0 + y_ref` vs `h_l0 + y_v2` through real Layers 1..24 + final_norm + 248,320 LM-Head
    let mut h_clear: Vec<f32> = h_l0.iter().zip(&y_ref).map(|(a, b)| a + b).collect();
    let mut h_hybrid: Vec<f32> = h_l0.iter().zip(&rep_v2.y_dark).map(|(a, b)| a + b).collect();
    for l in &layers[1..] {
        h_clear = l.forward_full(&h_clear, &segments);
        h_hybrid = l.forward_full(&h_hybrid, &segments);
    }
    let last_rows: Vec<usize> = segments.iter().map(|&(s0, l)| s0 + l - 1).collect();
    let pick_last = |h: &[f32]| -> Vec<f32> {
        last_rows.iter().flat_map(|&r| h[r * QWEN35_D_MODEL..(r + 1) * QWEN35_D_MODEL].iter().copied()).collect()
    };
    let logits_clear = proj_f32_rm(&rmsnorm_zero_centred(&pick_last(&h_clear), &final_norm_w, QWEN35_D_MODEL), PROMPTS.len(), &embed_f32, QWEN35_VOCAB, QWEN35_D_MODEL);
    let logits_dark = proj_f32_rm(&rmsnorm_zero_centred(&pick_last(&h_hybrid), &final_norm_w, QWEN35_D_MODEL), PROMPTS.len(), &embed_f32, QWEN35_VOCAB, QWEN35_D_MODEL);

    let mut prompt_json = Vec::new();
    for (p, &(name, prompt)) in PROMPTS.iter().enumerate() {
        let lc = &logits_clear[p * QWEN35_VOCAB..(p + 1) * QWEN35_VOCAB];
        let ld = &logits_dark[p * QWEN35_VOCAB..(p + 1) * QWEN35_VOCAB];
        let l_cos = cosine_sim(lc, ld);
        let (tc, td) = (top_k_indices(lc, 5), top_k_indices(ld, 5));
        assert_eq!(tc[0].0, td[0].0, "Top-1 next-token mismatch on {name}");
        assert!(l_cos > 0.999, "Logit cosine {l_cos} <= 0.999");
        let tok_s = tok.token_text(td[0].0 as u32);
        println!("Prompt [{name}] V2 top-1: {:?} (id={}, clear_logit={:.3}, dark_v2_logit={:.3}, 248k_logit_cos={l_cos:.7})", tok_s, td[0].0, tc[0].1, td[0].1);
        prompt_json.push(format!(
            "    {{\"name\": {name:?}, \"prompt\": {prompt:?}, \"tokens\": {}, \"top1_id\": {}, \"top1_token\": {tok_s:?}, \"clear_logit\": {:.4}, \"dark_logit\": {:.4}, \"logit_cosine_248k\": {l_cos:.8}}}",
            segments[p].1, td[0].0, tc[0].1, td[0].1
        ));
    }

    let t0 = Instant::now();
    let ct_cbor = flat_wire::ct_to_cbor_uint_array(&rep.sample_ct);
    let ct_cbor_enc_us = t0.elapsed().as_secs_f64() * 1e6;
    let t1 = Instant::now();
    assert_eq!(rep.sample_ct.b_body, flat_wire::ct_from_cbor_uint_array(&ct_cbor).unwrap().b_body);
    let ct_cbor_dec_us = t1.elapsed().as_secs_f64() * 1e6;
    let t2 = Instant::now();
    let ct_flat = flat_wire::ct_to_flat_bytes(&rep.sample_ct);
    let ct_flat_enc_us = t2.elapsed().as_secs_f64() * 1e6;
    let t3 = Instant::now();
    assert_eq!(rep.sample_ct.b_body, flat_wire::ct_from_flat_bytes(&ct_flat).unwrap().b_body);
    let ct_flat_dec_us = t3.elapsed().as_secs_f64() * 1e6;

    write_results_json(load_s, m_tok, y_cos, y_max_abs, &sk_sh, &rep, &prompt_json, (ct_cbor.len(), ct_cbor_enc_us, ct_cbor_dec_us), (ct_flat.len(), ct_flat_enc_us, ct_flat_dec_us))?;
    write_v2_comparison_json(m_tok, offline_hint_ms, (y_cos, y_max_abs), (y_v2_cos, y_v2_max_abs), &rep, &rep_v2, &prompt_json)?;
    Ok(())
}

/// CPU model string of the machine running the benchmark (never a hostname).
fn cpu_model() -> String {
    if let Ok(info) = std::fs::read_to_string("/proc/cpuinfo") {
        if let Some(line) = info.lines().find(|l| l.starts_with("model name")) {
            return line.split_once(':').map(|(_, v)| v.trim().to_string()).unwrap_or_default();
        }
    }
    std::process::Command::new("sysctl")
        .args(["-n", "machdep.cpu.brand_string"])
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

/// Scope and provenance fields shared by both result JSONs.
fn provenance_json() -> String {
    let a_abs_max = Q_PT6 / 2;
    let (b1024, b3584) = (integer_gemm_bound(QWEN35_D_MODEL, a_abs_max).unwrap(), integer_gemm_bound(QWEN35_D_FF, a_abs_max).unwrap());
    format!(
        "  \"simulation\": \"single-process, 3 semi-honest custodians, trusted dealer\",\n  \"cleartext_layers\": \"embed, L0 mixer, L1..23, final norm, LM head\",\n  \"seeds\": {{\"os_random_per_encryption\": [\"seed_a\", \"seed_e_p (3 custodians)\", \"distributed-decrypt dealer mask seed\"], \"fixed_for_benchmark\": [\"custodian key shares (RLWE and Compact-MLWE)\", \"3PC nonlinear-layer seeds\"], \"per_key_batch_counter\": true}},\n  \"d_lwe\": {D_LWE},\n  \"compact_mlwe_sample_cap_rows\": {SAMPLE_CAP},\n  \"settlement\": \"dual-prime p61+M61 exact-integer Freivalds + range check\",\n  \"settlement_range_bound\": {{\"formula\": \"K * (Q_PT6 - 1)/2 * 127\", \"k1024\": {b1024}, \"k3584\": {b3584}}},\n  \"tile_proof\": \"O(r)-byte strip opening (two 16 x r strips + Merkle paths), O(r^2) verify, no sumcheck\",\n  \"cpu\": {:?},\n",
        cpu_model()
    )
}

#[allow(clippy::too_many_arguments)]
fn write_results_json(
    load_s: f64,
    m_tok: usize,
    y_cos: f64,
    y_max_abs: f32,
    sk_sh: &Pt6CustodianKeys,
    rep: &Swiglu3PcReport,
    prompt_json: &[String],
    ct_cbor: (usize, f64, f64),
    ct_flat: (usize, f64, f64),
) -> Result<(), String> {
    let sum_f = |f: fn(&ProjStats) -> f64| -> f64 { rep.projs.iter().map(f).sum() };
    let sum_u = |f: fn(&ProjStats) -> usize| -> usize { rep.projs.iter().map(f).sum() };

    let enc_ms = sum_f(|p| p.enc_3pc_ms);
    let exp_ms = sum_f(|p| p.expand_ms);
    let com_ms = sum_f(|p| p.commit_ms);
    let bare6_ms = sum_f(|p| p.bare6_ms);
    let noise_ms = sum_f(|p| p.noise9_ms);
    let mine_ms = sum_f(|p| p.mine9_ms);
    let den_ms = sum_f(|p| p.denoise9_ms);
    let solve_ms = sum_f(|p| p.solve9_wall_ms);
    let cheat_ms = sum_f(|p| p.cheater9_wall_ms);
    let prv_ms = sum_f(|p| p.prove_tile_ms);
    let ver_ms = sum_f(|p| p.verify_tile_ms);
    let crt_ms = sum_f(|p| p.crt9_ms);
    let frv_ms = sum_f(|p| p.settle_ms);
    let ddec_ms = sum_f(|p| p.dist_decrypt_3pc_ms);
    let nonlin_tot_ms = rep.rmsnorm_3pc_ms + rep.silu_3pc_ms + rep.hadamard_3pc_ms + rep.rescale_3pc_ms;
    let e2e_total_ms = enc_ms + exp_ms + com_ms + solve_ms + prv_ms + ver_ms + crt_ms + frv_ms + ddec_ms + nonlin_tot_ms;

    println!("\n=== Pre-Committed Target Mining vs Stacked-H_{{i,l}} Cheater & Stage Ledger ===");
    for p in &rep.projs {
        println!(
            "  {:<24} {:>4}x{:>4}x{:>4} | nonces={} winners(hon={}, stk={}) | hon={:.1}ms vs stk_cheat={:.1}ms (c_eff={:.3}x) | settle={:.2}ms | 3PC_dec={:.1}ms",
            p.label, p.dims.0, p.dims.1, p.dims.2, p.nonces_tried, p.honest_winners, p.cheater_winners,
            p.solve9_wall_ms, p.cheater9_wall_ms, p.c_eff_ratio, p.settle_ms, p.dist_decrypt_3pc_ms
        );
    }
    println!(
        "  3PC Nonlin: RMSNorm={:.2}ms (DPF={} B) | SiLU(143,360 gates)={:.2}ms (DPF={:.2} MiB) | Hadamard={:.2}ms | Rescale={:.2}ms",
        rep.rmsnorm_3pc_ms, rep.rmsnorm_dpf_bytes, rep.silu_3pc_ms, rep.silu_dpf_bytes as f64 / 1048576.0, rep.hadamard_3pc_ms, rep.rescale_3pc_ms
    );
    let p0 = &rep.projs[0];
    println!(
        "  Wire Codecs: Proof dCBOR={}B ({:.1}/{:.1}us) vs Flat={}B ({:.1}/{:.1}us) | ActCt dCBOR={}B ({:.1}/{:.1}us) vs Flat={}B ({:.1}/{:.1}us)",
        p0.proof_cbor_bytes, p0.cbor_enc_us, p0.cbor_dec_us, p0.proof_flat_bytes, p0.flat_enc_us, p0.flat_dec_us,
        ct_cbor.0, ct_cbor.1, ct_cbor.2, ct_flat.0, ct_flat.1, ct_flat.2
    );

    let proj_entries: Vec<String> = rep.projs.iter().map(|p| format!(
        "    {{\"label\": {:?}, \"dims\": [{}, {}, {}], \"precommitted_target\": {}, \"nonces_tried\": {}, \"honest_winners\": {}, \"cheater_winners\": {}, \"subtiles_per_nonce\": {}, \"upload_bytes\": {}, \"download_6p_bytes\": {}, \"proof_cbor_bytes\": {}, \"proof_flat_bytes\": {}, \"enc_3pc_ms\": {:.4}, \"expand_ms\": {:.4}, \"commit_ms\": {:.4}, \"bare6_ms\": {:.4}, \"noise9_ms\": {:.4}, \"mine9_ms\": {:.4}, \"denoise9_ms\": {:.4}, \"solve9_wall_ms\": {:.4}, \"cheater9_wall_ms\": {:.4}, \"c_eff_ratio\": {:.6}, \"prove_tile_ms\": {:.4}, \"verify_tile_ms\": {:.4}, \"crt9_ms\": {:.4}, \"settle_dual_prime_ms\": {:.4}, \"dist_decrypt_3pc_ms\": {:.4}, \"cbor_enc_us\": {:.3}, \"cbor_dec_us\": {:.3}, \"flat_enc_us\": {:.3}, \"flat_dec_us\": {:.3}}}",
        p.label, p.dims.0, p.dims.1, p.dims.2, p.precommitted_target, p.nonces_tried, p.honest_winners, p.cheater_winners,
        p.subtiles_per_nonce, p.upload_bytes, p.download_6p_bytes, p.proof_cbor_bytes, p.proof_flat_bytes,
        p.enc_3pc_ms, p.expand_ms, p.commit_ms, p.bare6_ms, p.noise9_ms, p.mine9_ms, p.denoise9_ms,
        p.solve9_wall_ms, p.cheater9_wall_ms, p.c_eff_ratio, p.prove_tile_ms, p.verify_tile_ms,
        p.crt9_ms, p.settle_ms, p.dist_decrypt_3pc_ms, p.cbor_enc_us, p.cbor_dec_us, p.flat_enc_us, p.flat_dec_us
    )).collect();

    let json = format!(
"{{\n  \"workload\": \"Qwen/Qwen3.5-0.8B-Base Layer-0 SwiGLU MLP (3-Custodian Threshold RLWE + Verifiable DPF Splines + Dark-PoUW)\",\n{prov}  \"tile_r\": {TILE_R},\n  \"threads\": {},\n  \"prompt_tokens_total\": {m_tok},\n  \"rows_pad\": {},\n  \"custodian_key_l1_norms\": [{}, {}, {}],\n  \"checkpoint_load_s\": {load_s:.4},\n  \"swiglu_cosine_vs_bf16_f32\": {y_cos:.8},\n  \"swiglu_max_abs_diff\": {y_max_abs:.6},\n  \"ciphertext_uniformity\": {{\n    \"samples\": {},\n    \"quantile_chi2_df255\": {:.4},\n    \"quantile_z_score\": {:.4},\n    \"quantile_entropy_bits\": {:.6},\n    \"plane0_chi2_df250\": {:.4},\n    \"plane0_entropy_bits\": {:.6}\n  }},\n  \"totals_ms\": {{\n    \"e2e_total_ms\": {e2e_total_ms:.3},\n    \"rmsnorm_3pc_ms\": {:.3},\n    \"silu_3pc_ms\": {:.3},\n    \"hadamard_3pc_ms\": {:.3},\n    \"rescale_3pc_ms\": {:.3},\n    \"encrypt_3pc_ms\": {enc_ms:.3},\n    \"miner_expand_ms\": {exp_ms:.3},\n    \"miner_commit_ms\": {com_ms:.3},\n    \"bare6_gemm_ms\": {bare6_ms:.3},\n    \"miner_noise9_ms\": {noise_ms:.3},\n    \"miner_fused_gemm_ts256_9_ms\": {mine_ms:.3},\n    \"miner_skinny_denoise9_ms\": {den_ms:.3},\n    \"miner_solve9_wall_ms\": {solve_ms:.3},\n    \"stacked_cheater9_wall_ms\": {cheat_ms:.3},\n    \"aggregate_c_eff_ratio\": {:.6},\n    \"prove_winning_tile_ms\": {prv_ms:.3},\n    \"verify_winning_tile_ms\": {ver_ms:.3},\n    \"crt9_reconstruct_ms\": {crt_ms:.3},\n    \"settle_dual_prime_ms\": {frv_ms:.3},\n    \"distributed_decrypt_3pc_ms\": {ddec_ms:.3}\n  }},\n  \"wan_bytes\": {{\n    \"weight_upload_bytes\": 0,\n    \"rlwe_act_upload_bytes\": {},\n    \"miner_6plane_download_bytes\": {},\n    \"proofs_cbor_bytes\": {},\n    \"proofs_flat_bytes\": {},\n    \"rmsnorm_dpf_key_bytes\": {},\n    \"silu_dpf_key_bytes\": {}\n  }},\n  \"wire_framing_comparison\": {{\n    \"proof_dcbor_bytes\": {}, \"proof_dcbor_enc_us\": {:.3}, \"proof_dcbor_dec_us\": {:.3},\n    \"proof_flat_bytes\": {}, \"proof_flat_enc_us\": {:.3}, \"proof_flat_dec_us\": {:.3},\n    \"act_ct_dcbor_uint_bytes\": {}, \"act_ct_dcbor_enc_us\": {:.3}, \"act_ct_dcbor_dec_us\": {:.3},\n    \"act_ct_flat_u48_bytes\": {}, \"act_ct_flat_enc_us\": {:.3}, \"act_ct_flat_dec_us\": {:.3}\n  }},\n  \"prompts\": [\n{}\n  ],\n  \"projections\": [\n{}\n  ]\n}}\n",
        num_threads(), p0.dims.0, sk_sh.shares[0].l1_norm, sk_sh.shares[1].l1_norm, sk_sh.shares[2].l1_norm,
        rep.ct_unif.samples, rep.ct_unif.quantile_chi2_df255, rep.ct_unif.quantile_z_score,
        rep.ct_unif.quantile_entropy_bits, rep.ct_unif.plane0_chi2_df250, rep.ct_unif.plane0_entropy_bits,
        rep.rmsnorm_3pc_ms, rep.silu_3pc_ms, rep.hadamard_3pc_ms, rep.rescale_3pc_ms,
        solve_ms / cheat_ms.max(1e-9),
        sum_u(|p| p.upload_bytes), sum_u(|p| p.download_6p_bytes), sum_u(|p| p.proof_cbor_bytes), sum_u(|p| p.proof_flat_bytes),
        rep.rmsnorm_dpf_bytes, rep.silu_dpf_bytes,
        p0.proof_cbor_bytes, p0.cbor_enc_us, p0.cbor_dec_us, p0.proof_flat_bytes, p0.flat_enc_us, p0.flat_dec_us,
        ct_cbor.0, ct_cbor.1, ct_cbor.2, ct_flat.0, ct_flat.1, ct_flat.2,
        prompt_json.join(",\n"), proj_entries.join(",\n"),
        prov = provenance_json(),
    );

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/qwen35_dark_pouw_e2e.json");
    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    std::fs::write(&out_path, json).map_err(|e| format!("write {}: {e}", out_path.display()))?;
    println!("\nWrote machine-verified JSON results to {}", out_path.display());
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn write_v2_comparison_json(
    m_tok: usize,
    offline_hint_ms: f64,
    v1_acc: (f64, f32),
    v2_acc: (f64, f32),
    v1: &Swiglu3PcReport,
    v2: &Swiglu3PcReport,
    prompt_json: &[String],
) -> Result<(), String> {
    let tot_ms = |r: &Swiglu3PcReport| -> f64 {
        let p_ms: f64 = r.projs.iter().map(|p| {
            p.enc_3pc_ms + p.expand_ms + p.commit_ms + p.solve9_wall_ms + p.prove_tile_ms
                + p.verify_tile_ms + p.crt9_ms + p.settle_ms + p.dist_decrypt_3pc_ms
        }).sum();
        p_ms + r.rmsnorm_3pc_ms + r.silu_3pc_ms + r.hadamard_3pc_ms + r.rescale_3pc_ms
    };
    let sum_p = |r: &Swiglu3PcReport, f: fn(&ProjStats) -> f64| -> f64 { r.projs.iter().map(f).sum() };
    let sum_u = |r: &Swiglu3PcReport, f: fn(&ProjStats) -> usize| -> usize { r.projs.iter().map(f).sum() };

    let (e2e_v1, e2e_v2) = (tot_ms(v1), tot_ms(v2));
    let (solve_v1, solve_v2) = (sum_p(v1, |p| p.solve9_wall_ms), sum_p(v2, |p| p.solve9_wall_ms));
    let (ddec_v1, ddec_v2) = (sum_p(v1, |p| p.dist_decrypt_3pc_ms), sum_p(v2, |p| p.dist_decrypt_3pc_ms));
    let (ver_v1, ver_v2) = (sum_p(v1, |p| p.verify_tile_ms), sum_p(v2, |p| p.verify_tile_ms));
    let (frv_v1, frv_v2) = (sum_p(v1, |p| p.settle_ms), sum_p(v2, |p| p.settle_ms));
    let (crt_v1, crt_v2) = (sum_p(v1, |p| p.crt9_ms), sum_p(v2, |p| p.crt9_ms));
    let (dl_v1, dl_v2) = (sum_u(v1, |p| p.download_6p_bytes), sum_u(v2, |p| p.download_6p_bytes));
    let (up_v1, up_v2) = (sum_u(v1, |p| p.upload_bytes), sum_u(v2, |p| p.upload_bytes));

    println!("\n=== V1 Baseline vs V2 (Compact-MLWE `U_p=S_p*W` + 256-Bucket Quadratic DPF) ===");
    println!("  Total E2E Wall-Clock      : {:>9.2} ms -> {:>8.2} ms ({:.2}x speedup!)", e2e_v1, e2e_v2, e2e_v1 / e2e_v2);
    println!("  3PC SiLU Spline (143,360) : {:>9.2} ms -> {:>8.2} ms ({:.2}x speedup!)", v1.silu_3pc_ms, v2.silu_3pc_ms, v1.silu_3pc_ms / v2.silu_3pc_ms);
    println!("  SiLU DPF Key Material     : {:>9.2} MiB -> {:>8.2} MiB ({:.2}x smaller vs 62.34 MiB v0!)", v1.silu_dpf_bytes as f64 / 1048576.0, v2.silu_dpf_bytes as f64 / 1048576.0, (v1.silu_dpf_bytes as f64) / (v2.silu_dpf_bytes as f64));
    println!("  Miner 9p PoUW Solve       : {:>9.2} ms -> {:>8.2} ms ({:.2}x speedup!)", solve_v1, solve_v2, solve_v1 / solve_v2);
    println!("  3PC Distributed Decrypt   : {:>9.2} ms -> {:>8.2} ms ({:.2}x speedup!)", ddec_v1, ddec_v2, ddec_v1 / ddec_v2);
    println!("  Miner 6-Plane WAN Download: {:>9.3} MiB -> {:>8.3} MiB ({:.2}x drop!)", dl_v1 as f64 / 1048576.0, dl_v2 as f64 / 1048576.0, (dl_v1 as f64) / (dl_v2 as f64));
    println!("  WinningTile Verify (3x)   : {:>9.3} ms -> {:>8.3} ms (O(r)-byte strip opening, O(r^2) verify)", ver_v1, ver_v2);

    let fmt_projs = |r: &Swiglu3PcReport| -> String {
        r.projs.iter().map(|p| format!(
            "      {{\"label\": {:?}, \"dims\": [{}, {}, {}], \"upload_bytes\": {}, \"download_6p_bytes\": {}, \"proof_flat_bytes\": {}, \"enc_3pc_ms\": {:.3}, \"solve9_wall_ms\": {:.3}, \"cheater9_wall_ms\": {:.3}, \"c_eff_ratio\": {:.5}, \"verify_tile_ms\": {:.4}, \"crt9_ms\": {:.3}, \"settle_dual_prime_ms\": {:.3}, \"dist_decrypt_3pc_ms\": {:.3}}}",
            p.label, p.dims.0, p.dims.1, p.dims.2, p.upload_bytes, p.download_6p_bytes, p.proof_flat_bytes,
            p.enc_3pc_ms, p.solve9_wall_ms, p.cheater9_wall_ms, p.c_eff_ratio, p.verify_tile_ms,
            p.crt9_ms, p.settle_ms, p.dist_decrypt_3pc_ms
        )).collect::<Vec<_>>().join(",\n")
    };

    let json = format!(
"{{\n  \"workload\": \"Qwen/Qwen3.5-0.8B-Base Layer-0 SwiGLU MLP: V1 (Subring-RLWE + 4096-Linear-DPF) vs V2 (Compact-MLWE U_p=S_p*W + 256-Quadratic-DPF), both with O(r)-byte strip-opening tile proofs verified in O(r^2)\",\n{prov}  \"prompt_tokens_total\": {m_tok},\n  \"tile_r\": {TILE_R},\n  \"offline_key_weight_hint_precompute_ms\": {offline_hint_ms:.3},\n  \"speedups_and_reductions\": {{\n    \"same_run_v1_to_v2_e2e_speedup\": {:.4},\n    \"same_run_linear4096_to_quad256_silu_speedup\": {:.4},\n    \"miner_download_reduction_factor\": {:.4},\n    \"distributed_decrypt_speedup\": {:.4},\n    \"miner_solve_speedup\": {:.4},\n    \"crt9_speedup\": {:.4},\n    \"settle_dual_prime_speedup\": {:.4}\n  }},\n  \"v1_baseline\": {{\n    \"rows_pad\": {},\n    \"swiglu_cosine_vs_bf16_f32\": {:.8},\n    \"swiglu_max_abs_diff\": {:.6},\n    \"e2e_total_ms\": {e2e_v1:.3},\n    \"rmsnorm_3pc_ms\": {:.3},\n    \"silu_linear4096_3pc_ms\": {:.3},\n    \"hadamard_3pc_ms\": {:.3},\n    \"rescale_3pc_ms\": {:.3},\n    \"miner_solve9_wall_ms\": {solve_v1:.3},\n    \"crt9_ms\": {crt_v1:.3},\n    \"settle_dual_prime_ms\": {frv_v1:.3},\n    \"verify_winning_tile_3x_ms\": {ver_v1:.4},\n    \"distributed_decrypt_3pc_ms\": {ddec_v1:.3},\n    \"upload_bytes\": {up_v1},\n    \"miner_6plane_download_bytes\": {dl_v1},\n    \"silu_dpf_key_bytes\": {},\n    \"projections\": [\n{}\n    ]\n  }},\n  \"v2_compact_mlwe_quad256\": {{\n    \"m_pad\": {},\n    \"active_download_rows\": {m_tok},\n    \"swiglu_cosine_vs_bf16_f32\": {:.8},\n    \"swiglu_max_abs_diff\": {:.6},\n    \"e2e_total_ms\": {e2e_v2:.3},\n    \"rmsnorm_3pc_ms\": {:.3},\n    \"silu_quad256_3pc_ms\": {:.3},\n    \"hadamard_3pc_ms\": {:.3},\n    \"rescale_3pc_ms\": {:.3},\n    \"encrypt_3pc_ms\": {:.3},\n    \"miner_solve9_wall_ms\": {solve_v2:.3},\n    \"crt9_ms\": {crt_v2:.3},\n    \"settle_dual_prime_ms\": {frv_v2:.3},\n    \"verify_winning_tile_3x_ms\": {ver_v2:.4},\n    \"distributed_decrypt_3pc_ms\": {ddec_v2:.3},\n    \"upload_bytes\": {up_v2},\n    \"miner_6plane_download_bytes\": {dl_v2},\n    \"silu_dpf_key_bytes\": {},\n    \"projections\": [\n{}\n    ]\n  }},\n  \"prompts\": [\n{}\n  ]\n}}\n",
        e2e_v1 / e2e_v2,
        v1.silu_3pc_ms / v2.silu_3pc_ms,
        (dl_v1 as f64) / (dl_v2 as f64), ddec_v1 / ddec_v2, solve_v1 / solve_v2, crt_v1 / crt_v2, frv_v1 / frv_v2,
        v1.projs[0].dims.0, v1_acc.0, v1_acc.1, v1.rmsnorm_3pc_ms, v1.silu_3pc_ms, v1.hadamard_3pc_ms, v1.rescale_3pc_ms,
        v1.silu_dpf_bytes, fmt_projs(v1),
        v2.projs[0].dims.0, v2_acc.0, v2_acc.1, v2.rmsnorm_3pc_ms, v2.silu_3pc_ms, v2.hadamard_3pc_ms, v2.rescale_3pc_ms,
        sum_p(v2, |p| p.enc_3pc_ms), v2.silu_dpf_bytes, fmt_projs(v2),
        prompt_json.join(",\n"),
        prov = provenance_json(),
    );

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/qwen35_dark_pouw_e2e_v2.json");
    std::fs::write(&out_path, json).map_err(|e| format!("write {}: {e}", out_path.display()))?;
    println!("Wrote V2 comparison JSON results to {}", out_path.display());
    Ok(())
}
