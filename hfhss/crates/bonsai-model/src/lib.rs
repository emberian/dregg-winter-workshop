// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reusable Ternary Bonsai 2.5 (`2B` / `27B` + `blk.64` MTP) model library.
//!
//! Extracted from `dark-pouw`'s standalone layer-0 binary into a shared workspace crate so `dark-pouw`,
//! `dreggference`, and `dragons-breath` run the same canonical hybrid Gated-DeltaNet + full-GQA architecture:
//! - [`config`]: [`config::BonsaiConfig`] (`27B`: 48 GDN + 16 GQA + `H_1024` + `blk.64` MTP; `2B`: 18 GDN + 6 GQA +
//!   `H_512` + tied embeddings; HF `config.json` parser) and [`config::ProjDescriptor`] / [`config::ProjKind`].
//! - [`hadamard`]: generalized block Walsh-Hadamard transforms (`H_512`, `H_1024`, arbitrary powers of 2) in `f32`,
//!   `f64`, `Fp61`, and `ZmExt2`, plus 2-bit packed ternary weight unpacking.
//! - [`backend`]: [`backend::ProjectionBackend`] seam covering every trunk, MTP, and LM-head projection, with
//!   [`backend::LocalShareMatmul`], [`backend::OverrideProjection`], [`backend::StreamReinsPIReBackend`], and
//!   [`backend::DropletFleetBackend`].
//! - [`layer_rns`]: ring-generic GDN + SwiGLU layer with **`ChunkBuf(W = 32)` reciprocal-free lazy-flush GDN**
//!   ([`layer_rns::GdnChunkBufState`], [`layer_rns::ChunkBufClear`]).
//! - [`attn_rns`]: full-GQA softmax attention with partial RoPE (`theta = 1e7`) and incremental masked KV cache.
//! - [`mtp`]: `blk.64` Multi-Token Prediction speculative draft head (`enorm`, `hnorm`, `eh_proj`, full-attn block,
//!   `shared_head_norm`, `lm_head`).
//! - [`model_rns`]: full-trunk multi-layer 3PC runner (`step_with_backend`, `step`).
//! - [`argmax`]: exact 3PC integer comparison and knockout argmax tree.
//! - [`rms_certificate`]: integer-only check of the portable RMSNorm factor and outputs of [`trunk::rmsnorm_eps`].
//! - [`distributed`]: one custodian of a 3-host deployment over the authenticated TCP mesh.

pub mod algebraic;
#[cfg(unix)]
pub mod algebraic_mpc;
pub mod argmax;
pub mod attn_rns;
pub mod backend;
#[cfg(unix)]
pub mod co_stapled_mpc;
pub mod config;
pub mod distributed;
pub mod fast_lm_head;
pub mod four_russians_sumcheck;
pub mod hadamard;
pub mod layer;
pub mod layer_rns;
pub mod model;
pub mod model_full;
pub mod model_rns;
pub mod mtp;
pub mod provision;
pub mod rms_certificate;
pub mod trunk;

pub use algebraic::{
    apply_norm_mode, decode_ptq1_0_matrix, decode_q4_0_matrix, encode_ptq1_0_matrix, f32_to_f16,
    pack_ptq1_0_block, spow2_f64, unpack_ptq1_0_block, verify_golden_parity_json,
    AlgebraicAttnWeights, AlgebraicBonsaiModel, AlgebraicForwardOut, AlgebraicGdnWeights,
    AlgebraicHadamardMeta, AlgebraicLayer, AlgebraicLayerMixer, AlgebraicLayerState,
    AlgebraicModelState, AlgebraicMtpWeights, AlgebraicOperatorAudit, AlgebraicPtq1Proj,
    AttnKvState, CrossLangParityReport, EmbeddingStorage, GoldenParityBundle,
    PowerRetentionChunkState, StockGdnState,
};
#[cfg(unix)]
pub use algebraic_mpc::{
    build_synthetic_bonsai_2b_algebraic3_24l, run_algebraic3_2seat_mpc,
    run_algebraic3_2seat_mpc_with_fixed_seed_for_testing, run_algebraic3_3pc_rss,
    run_algebraic3_3pc_rss_with_fixed_seed_for_testing, run_algebraic3_mtp_3pc_rss,
    run_algebraic3_mtp_3pc_rss_with_fixed_seed_for_testing, wan_round_projections, Algebraic2SeatError, AlgebraicMpcMetrics,
    AlgebraicMpcOutput, AlgebraicTamper, CompiledAlgebraicModel, WanProjectionRow, ALG_FRAC,
    BPMAX_U_FRAC,
};
pub use backend::{
    ClearProjectionBackend, DropletFleetBackend, DropletFleetExecutor, LocalClearMatmul, LocalShareMatmul,
    OverrideProjection, ProjectionBackend, ShareFountainBackend, ShareFountainExecutor, ShareFountainRegime,
    StreamReinsPIReBackend, StreamReinsPIReExecutor, M31, M61,
};
#[cfg(unix)]
pub use co_stapled_mpc::{
    compute_encrypted_output_commitment, compute_model_weights_digest,
    decrypt_verified_client_output, derive_stapled_crs_seed, run_algebraic3_2seat_co_stapled,
    run_algebraic3_2seat_co_stapled_audited, run_algebraic3_3pc_co_stapled,
    run_algebraic3_3pc_co_stapled_audited, verify_confidential_stapled_receipt,
    ClientEncryptedInferencePayload, ClientStapledSecret, ClientVerifiedInferenceOutput,
    CoStapledBundle, CoStapledError, CoStapledFault, CoStapledTelemetry, CoStapledVerifyError,
    CoStapledWitnessMode, ConfidentialStapledReceipt, CustodianClientPadView,
    CO_STAPLED_MAX_RECEIPT_BYTES, CO_STAPLED_NUM_CLAIMS,
};
pub use config::{
    AlgebraicProfile, BonsaiConfig, FfnMode, LayerKind, MixerMode, MtpConfig, NormMode, NormPolicy,
    ProjDescriptor, ProjKind,
};
pub use layer_rns::{
    gdn_mixer_chunkbuf_r, gdn_mixer_chunkbuf_with_backend, mlp_with_backend_eps, rmsnorm_r_eps,
    ChunkBufClear, ChunkBufConfig, ChunkBufRns, ClearTruncMode, GdnChunkBufState, GdnPast,
    GdnState, MlpR, NormSite, PlanR, ProjR, Sites, CHUNKBUF_DEFAULT_W, CHUNKBUF_F_A, CHUNKBUF_F_D,
    CHUNKBUF_F_K, CHUNKBUF_F_S,
};
pub use model_rns::{step, step_with_backend, step_with_hidden_and_backend, AttnMixer, AttnRns, HeadR, LayerR, ModelR, ModelState};
pub use mtp::{run_mtp_clear, run_mtp_r, run_mtp_with_backend, MtpLayer, MtpLayerR};
pub use provision::Correlations;
pub use trunk::{BonsaiTrunk, TrunkCache};

/// Pre-flush chunk snapshot captured lazily inside [`ChunkBufSpecTrace`] strictly when a
/// speculative step crosses an oblivious `W`-step chunk flush boundary.
#[derive(Clone, Debug)]
pub struct ChunkBufFlushBackup {
    /// 0-based speculative step index at which `flush_chunk()` executed.
    /// Accepting `k_acc <= flush_step_idx` restores this pre-flush chunk; accepting
    /// `k_acc > flush_step_idx` keeps the post-flush base state `M_0` and `R_prev`.
    pub flush_step_idx: usize,
    /// First speculative step index belonging to this chunk (`0` for the initial chunk,
    /// or `prev_flush_step_idx + 1` for any subsequent chunk within the same batch).
    pub chunk_start_step: usize,
    /// Chunk offset `tau` at `chunk_start_step` (`base_tau` for the initial chunk, `0` otherwise).
    pub chunk_base_tau: usize,
    /// Pre-flush frozen base state `M_0` (`nv` heads of `hd * hd`) at `2^F_S`.
    pub m0: Vec<Vec<i64>>,
    /// Pre-flush Decayed Error Feedback remainder `R_prev` (empty when `!cfg.decayed_ef`).
    pub r_ef: Vec<Vec<i64>>,
    /// Pre-flush completed flush counter.
    pub flushes: usize,
    /// Pre-flush buffered keys `k_buf` right before `flush_step_idx` (`W - 1` entries per key head).
    pub k_buf: Vec<Vec<Vec<i64>>>,
    /// Pre-flush buffered deltas `d_buf` right before `flush_step_idx` (`W - 1` entries per value head).
    pub d_buf: Vec<Vec<Vec<i64>>>,
    /// Running base decay `gamma_base` at `chunk_start_step` (anchor for division-free forward replay).
    pub anchor_gamma_base: Vec<i64>,
    /// Running intra-chunk suffix decays `gamma_buf` at `chunk_start_step`.
    pub anchor_gamma_buf: Vec<Vec<i64>>,
}

/// Exact division-free speculative execution trace for [`ChunkBufClear`].
///
/// Records lightweight pre-batch suffix-decay anchors (`gamma_base`, `gamma_buf`) and quantized
/// per-step decay factors `a_int` (`nv` `i64`s/step), plus lazy [`ChunkBufFlushBackup`] entries
/// ONLY when a speculative step crosses a `W`-step chunk flush boundary (`0` base-matrix copies
/// when `tau_0 + T < W`).
///
/// Rolling back to any `accepted_steps in 0..=T` truncates `k_buf`/`d_buf` in O(1), restores
/// pre-flush `(m0, r_ef)` if and only if an unaccepted flush occurred, and replays suffix decays
/// forward from the chunk anchor using exact integer multiply-and-shift (zero division, zero
/// floating-point drift, exact under `alpha_t = 0.0` resets and `ClearTruncMode::Exact`).
#[derive(Clone, Debug)]
pub struct ChunkBufSpecTrace {
    pub base_tokens: usize,
    pub base_flushes: usize,
    pub base_tau: usize,
    pub base_gamma_base: Vec<i64>,
    pub base_gamma_buf: Vec<Vec<i64>>,
    pub base_peak_bits: u32,
    pub base_wraps: usize,
    /// Quantized per-step decay scalars `a_int` at `2^CHUNKBUF_F_A` for each speculative step.
    pub step_alphas: Vec<Vec<i64>>,
    pub step_peak_bits: Vec<u32>,
    pub step_wraps: Vec<usize>,
    /// Lazy pre-flush backups; empty whenever no flush boundary was crossed during the batch.
    pub flush_backups: Vec<ChunkBufFlushBackup>,
}

impl ChunkBufSpecTrace {
    /// Number of speculative steps recorded in this trace.
    #[inline]
    pub fn steps_executed(&self) -> usize {
        self.step_alphas.len()
    }

    /// Number of materialized flush backups, excluding a pending final flush.
    #[inline]
    pub fn flushes_crossed(&self) -> usize {
        self.flush_backups.len()
    }
}

/// Exact division-free forward suffix-decay replay matching `ChunkBufClear::step_layer_f64`
/// (`ClearTruncMode::Exact`) bit-for-bit, including exact `a_int[h] == 0` resets.
#[inline]
fn replay_chunkbuf_suffix_decay_exact(
    nv: usize,
    tau_start: usize,
    gamma_base: &mut [i64],
    gamma_buf: &mut Vec<Vec<i64>>,
    alphas: &[Vec<i64>],
) {
    let half = 1i128 << (CHUNKBUF_F_A - 1);
    for (offset, a_int) in alphas.iter().enumerate() {
        let tau = tau_start + offset;
        if tau == 0 {
            gamma_base.copy_from_slice(a_int);
        } else {
            for h in 0..nv {
                let prod = gamma_base[h] as i128 * a_int[h] as i128;
                gamma_base[h] = ((prod + half) >> CHUNKBUF_F_A) as i64;
            }
            for s in 0..tau - 1 {
                for h in 0..nv {
                    let prod = gamma_buf[s][h] as i128 * a_int[h] as i128;
                    gamma_buf[s][h] = ((prod + half) >> CHUNKBUF_F_A) as i64;
                }
            }
            gamma_buf.push(a_int.clone());
        }
    }
}

impl ChunkBufClear {
    /// Start a speculative multi-token batch (`1 <= T`) without copying `m0` or `r_ef`.
    pub fn begin_speculative(&self) -> ChunkBufSpecTrace {
        ChunkBufSpecTrace {
            base_tokens: self.tokens,
            base_flushes: self.flushes,
            base_tau: self.k_buf[0].len(),
            base_gamma_base: self.gamma_base.clone(),
            base_gamma_buf: self.gamma_buf.clone(),
            base_peak_bits: self.peak_bits,
            base_wraps: self.wraps,
            step_alphas: Vec::new(),
            step_peak_bits: Vec::new(),
            step_wraps: Vec::new(),
            flush_backups: Vec::new(),
        }
    }

    /// Execute one speculative `f64` step while recording its exact division-free rollback entry
    /// into `trace`. Lazily snapshots `(m0, r_ef, k_buf, d_buf)` ONLY if this step hits `W`.
    pub fn step_speculative_f64(
        &mut self,
        trace: &mut ChunkBufSpecTrace,
        q_tilde: &[f64],
        k: &[f64],
        v: &[f64],
        alpha: &[f64],
        beta: &[f64],
    ) -> Vec<f64> {
        self.step_speculative_inner(trace, q_tilde, k, v, alpha, beta, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn step_speculative_inner(
        &mut self,
        trace: &mut ChunkBufSpecTrace,
        q_tilde: &[f64],
        k: &[f64],
        v: &[f64],
        alpha: &[f64],
        beta: &[f64],
        defer_flush: bool,
    ) -> Vec<f64> {
        assert_eq!(alpha.len(), self.nv, "alpha len must equal nv");
        assert_eq!(
            self.tokens,
            trace.base_tokens + trace.step_alphas.len(),
            "ChunkBufClear token cursor diverged from ChunkBufSpecTrace"
        );

        let step_idx = trace.step_alphas.len();
        let tau = self.k_buf[0].len();
        if tau + 1 == self.cfg.chunk_size && !defer_flush {
            let (chunk_start_step, chunk_base_tau, anchor_gamma_base, anchor_gamma_buf) =
                match trace.flush_backups.last() {
                    None => (
                        0,
                        trace.base_tau,
                        trace.base_gamma_base.clone(),
                        trace.base_gamma_buf.clone(),
                    ),
                    Some(prev) => (
                        prev.flush_step_idx + 1,
                        0,
                        vec![1i64 << CHUNKBUF_F_A; self.nv],
                        Vec::new(),
                    ),
                };
            trace.flush_backups.push(ChunkBufFlushBackup {
                flush_step_idx: step_idx,
                chunk_start_step,
                chunk_base_tau,
                m0: self.m0.clone(),
                r_ef: self.r_ef.clone(),
                flushes: self.flushes,
                k_buf: self.k_buf.clone(),
                d_buf: self.d_buf.clone(),
                anchor_gamma_base,
                anchor_gamma_buf,
            });
        }

        let scale_a = (1u64 << CHUNKBUF_F_A) as f64;
        let a_int: Vec<i64> = alpha.iter().map(|&x| (x * scale_a).round() as i64).collect();
        let out = self.step_layer_with_flush_policy(q_tilde, k, v, alpha, beta, defer_flush);
        trace.step_alphas.push(a_int);
        trace.step_peak_bits.push(self.peak_bits);
        trace.step_wraps.push(self.wraps);
        out
    }

    /// Execute one speculative `f32` step while recording its exact division-free rollback entry
    /// into `trace`.
    pub fn step_speculative_f32(
        &mut self,
        trace: &mut ChunkBufSpecTrace,
        q_tilde: &[f32],
        k: &[f32],
        v: &[f32],
        alpha: &[f32],
        beta: &[f32],
    ) -> Vec<f32> {
        self.step_speculative_for_decision(trace, q_tilde, k, v, alpha, beta, false)
    }

    /// Set `last` only for the final row of a batch that will be resolved
    /// by `try_rollback_speculative` before the next step, even on full
    /// acceptance. A flush on that row needs neither a snapshot nor a
    /// materialized update until the row is accepted.
    #[allow(clippy::too_many_arguments)]
    pub fn step_speculative_for_decision(
        &mut self,
        trace: &mut ChunkBufSpecTrace,
        q_tilde: &[f32],
        k: &[f32],
        v: &[f32],
        alpha: &[f32],
        beta: &[f32],
        last: bool,
    ) -> Vec<f32> {
        let q64: Vec<f64> = q_tilde.iter().map(|&x| x as f64).collect();
        let k64: Vec<f64> = k.iter().map(|&x| x as f64).collect();
        let v64: Vec<f64> = v.iter().map(|&x| x as f64).collect();
        let a64: Vec<f64> = alpha.iter().map(|&x| x as f64).collect();
        let b64: Vec<f64> = beta.iter().map(|&x| x as f64).collect();
        self.step_speculative_inner(trace, &q64, &k64, &v64, &a64, &b64, last)
            .into_iter()
            .map(|x| x as f32)
            .collect()
    }

    /// Commit the first `accepted_steps` (`0 <= accepted_steps <= T`) of `trace` and roll back the
    /// rejected suffix `accepted_steps..T` with zero division and zero drift.
    ///
    /// Under `ClearTruncMode::Exact` (production default), the resulting state is bit-identical to
    /// having executed only `0..accepted_steps` sequentially.
    pub fn try_rollback_speculative(
        &mut self,
        mut trace: ChunkBufSpecTrace,
        accepted_steps: usize,
    ) -> Result<(), &'static str> {
        let executed = trace.step_alphas.len();
        if accepted_steps > executed {
            return Err("accepted_steps exceeds executed speculative steps");
        }
        if trace.base_tokens.checked_add(executed) != Some(self.tokens) {
            return Err("ChunkBufClear token cursor diverged from trace");
        }
        // Eager and deferred traces can have the same token cursor. A deferred
        // final chunk still holds W rows and has no corresponding backup.
        let flushes = trace.flush_backups.len();
        let rows = trace
            .base_tau
            .checked_add(executed)
            .ok_or("ChunkBufSpecTrace row overflow")?;
        let accounted = flushes
            .checked_mul(self.cfg.chunk_size)
            .and_then(|n| n.checked_add(self.k_buf[0].len()));
        if trace.base_tau >= self.cfg.chunk_size
            || trace.base_flushes.checked_add(flushes) != Some(self.flushes)
            || accounted != Some(rows)
        {
            return Err("ChunkBufClear flush position diverged from trace");
        }
        if trace.base_gamma_base.len() != self.nv {
            return Err("ChunkBufSpecTrace head count mismatch");
        }
        if accepted_steps == executed {
            // A full pending chunk exists only on the deferred final step.
            // For partial acceptance the normal truncation below undoes it.
            if self.k_buf[0].len() == self.cfg.chunk_size {
                self.flush_chunk();
            }
            return Ok(());
        }

        if let Some(idx) = trace
            .flush_backups
            .iter()
            .position(|b| b.flush_step_idx >= accepted_steps)
        {
            let mut backup = trace.flush_backups.swap_remove(idx);
            let k_in_chunk = accepted_steps - backup.chunk_start_step;
            let tau_acc = backup.chunk_base_tau + k_in_chunk;
            for kh in 0..self.nk {
                backup.k_buf[kh].truncate(tau_acc);
            }
            for h in 0..self.nv {
                backup.d_buf[h].truncate(tau_acc);
            }
            self.m0 = backup.m0;
            self.r_ef = backup.r_ef;
            self.flushes = backup.flushes;
            self.k_buf = backup.k_buf;
            self.d_buf = backup.d_buf;
            self.gamma_base = backup.anchor_gamma_base;
            self.gamma_buf = backup.anchor_gamma_buf;
            replay_chunkbuf_suffix_decay_exact(
                self.nv,
                backup.chunk_base_tau,
                &mut self.gamma_base,
                &mut self.gamma_buf,
                &trace.step_alphas[backup.chunk_start_step..accepted_steps],
            );
        } else {
            let (chunk_start_step, chunk_base_tau, anchor_gamma_base, anchor_gamma_buf) =
                match trace.flush_backups.last() {
                    Some(last) => (
                        last.flush_step_idx + 1,
                        0,
                        vec![1i64 << CHUNKBUF_F_A; self.nv],
                        Vec::new(),
                    ),
                    None => (0, trace.base_tau, trace.base_gamma_base, trace.base_gamma_buf),
                };
            let k_in_chunk = accepted_steps - chunk_start_step;
            let tau_acc = chunk_base_tau + k_in_chunk;
            for kh in 0..self.nk {
                self.k_buf[kh].truncate(tau_acc);
            }
            for h in 0..self.nv {
                self.d_buf[h].truncate(tau_acc);
            }
            self.gamma_base = anchor_gamma_base;
            self.gamma_buf = anchor_gamma_buf;
            replay_chunkbuf_suffix_decay_exact(
                self.nv,
                chunk_base_tau,
                &mut self.gamma_base,
                &mut self.gamma_buf,
                &trace.step_alphas[chunk_start_step..accepted_steps],
            );
        }

        self.tokens = trace.base_tokens + accepted_steps;
        if accepted_steps == 0 {
            self.peak_bits = trace.base_peak_bits;
            self.wraps = trace.base_wraps;
        } else {
            self.peak_bits = trace.step_peak_bits[accepted_steps - 1];
            self.wraps = trace.step_wraps[accepted_steps - 1];
        }
        Ok(())
    }

    /// Panicking convenience wrapper around [`Self::try_rollback_speculative`].
    pub fn rollback_speculative(&mut self, trace: ChunkBufSpecTrace, accepted_steps: usize) {
        self.try_rollback_speculative(trace, accepted_steps)
            .expect("ChunkBufClear::rollback_speculative failed");
    }

    /// Bit-for-bit equality check across every observable recurrent state field of [`ChunkBufClear`].
    pub fn state_bit_eq(&self, other: &Self) -> bool {
        self.cfg == other.cfg
            && self.nk == other.nk
            && self.nv == other.nv
            && self.hd == other.hd
            && self.tokens == other.tokens
            && self.flushes == other.flushes
            && self.peak_bits == other.peak_bits
            && self.wraps == other.wraps
            && self.m0 == other.m0
            && self.r_ef == other.r_ef
            && self.k_buf == other.k_buf
            && self.d_buf == other.d_buf
            && self.gamma_base == other.gamma_base
            && self.gamma_buf == other.gamma_buf
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::argmax::CmpTables;
    use crate::attn_rns::{rope_f64_cfg, AttnCalib, AttnLayer, KvCache2};
    use crate::backend::ternary_matvec_mod_q;
    use crate::hadamard::{signed_fwht_f32, signed_fwht_f64, signed_fwht_ring, GROUP};
    use crate::layer::{IntProj, Plan, RsqrtSite, FCW, FDW, FGW, FN, FNW, FQ, FX};
    use crate::layer_rns::{gdn_mixer_chunkbuf_r, gdn_mixer_r};
    use crate::model::{PackedTernary, TernaryProj};
    use dark_3pc_core::mpc::ring::{Arith, Aw, ZmExt2};
    use dark_3pc_core::mpc::{fp_from_i128, Party};
    use dark_3pc_core::net::{Mesh, Stream};
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
    use dark_nonlin::vec_spline3pc::VecSplineTable;
    use std::collections::BTreeSet;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::sync::Arc;

    mod distributed_e2e;
    mod round_count;

    const Q5: u64 = 771_400_770_593;

    fn run_three<T: Send + 'static>(f: impl Fn(Party) -> T + Send + Sync + 'static) -> [T; 3] {
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let f = Arc::new(f);
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let f = f.clone();
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] =
                        std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 13 + id.max(j)) as u8 + 17; 32] });
                    let own = [id as u8 + 83; 32];
                    let p = Party::new(mesh, pair, own);
                    f(p)
                })
            })
            .collect();
        let mut out: Vec<T> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let r2 = out.pop().unwrap();
        let r1 = out.pop().unwrap();
        let r0 = out.pop().unwrap();
        [r0, r1, r2]
    }

    fn open_zm(p: &mut Party, w: &Aw<ZmExt2>) -> Option<Vec<i128>> {
        let (z, mz) = p.open_any_r::<ZmExt2>(2, w, "test_open");
        if p.id != 2 {
            p.record_r::<ZmExt2>(2, &z, &mz);
        }
        p.flush();
        if p.id != 2 {
            let pinv = p61_inv_mod_m61();
            Some(z.into_iter().map(|(a, b)| crt_centered(a, b, pinv)).collect())
        } else {
            None
        }
    }

    fn synth_packed(seed: u64, rows: usize, cols: usize, scale: f32) -> PackedTernary {
        assert_eq!(cols % GROUP, 0);
        let mut st = Stream::new(&[seed as u8; 32], "synth/proj", seed);
        let mut words = vec![0u32; rows * (cols / 16)];
        for w in &mut words {
            let mut v = 0u32;
            for lane in 0..16 {
                let code = st.below(3) as u32; // {0, 1, 2} -> {-1, 0, +1}
                v |= code << (2 * lane);
            }
            *w = v;
        }
        let scales = vec![scale; rows * (cols / GROUP)];
        let signs: Vec<i8> = (0..cols).map(|_| if st.below(2) == 0 { -1 } else { 1 }).collect();
        PackedTernary { words, scales, signs, rows, cols }
    }

    fn synth_proj_r(cfg: &BonsaiConfig, seed: u64, rows: usize, cols: usize, scale: f32) -> ProjR {
        ProjR::from_packed_cfg(synth_packed(seed, rows, cols, scale), cfg)
    }

    fn synth_gdn_plan_and_planr(cfg: &BonsaiConfig, layer: usize) -> (Plan, PlanR) {
        let (d, i_dim, nv, hd, qkv_dim, conv_k) = (
            cfg.hidden_size,
            cfg.intermediate_size,
            cfg.linear_num_value_heads,
            cfg.linear_head_dim,
            cfg.qkv_dim(),
            cfg.linear_conv_kernel_dim,
        );
        let frot = cfg.hadamard_frot();
        let fproj = FN + frot + FQ;
        let silu64 = VecSplineTable::quad256(-64.0, 128.0, crate::model::silu);
        let silu16 = crate::layer::silu16_table();
        let sigmoid = VecSplineTable::quad256(-32.0, 64.0, crate::model::sigmoid);
        let exp = VecSplineTable::from_fn(12, 10, 2, 46, -1023.5, 1024.0, |x: f64| x.exp());
        let gtabs: Vec<VecSplineTable> = (0..nv)
            .map(|h| {
                let a_val = 0.25 + 0.05 * h as f64;
                let dt = -0.5;
                VecSplineTable::quad256(-32.0, 64.0, move |x| {
                    let y = x + dt;
                    let sp = if y > 20.0 { y } else { (1.0 + y.exp()).ln() };
                    -a_val * sp
                })
            })
            .collect();
        let rs_in = RsqrtSite::new(256.0, 2 * FX, 56, 20, 3, 2, 30);
        let rs_qk = RsqrtSite::new(4096.0, 32, 45, 20, 4, 2, 30);
        let rs_g = RsqrtSite::new(128.0, 44, 52, 20, 7, 2, 36);
        let rs_post = crate::layer::rs_post_site();

        let dummy = |n: usize, k: usize| IntProj { codes: Vec::new(), q: Vec::new(), signs: vec![1; k], n, k };
        let ln_in_i128: Vec<i128> = vec![((d as f64).sqrt() * (1u64 << FNW) as f64).round() as i128; d];
        let ln_post_i128 = ln_in_i128.clone();
        let norm_w_i128: Vec<i128> = vec![((hd as f64).sqrt() * (1u64 << FGW) as f64).round() as i128; hd];
        let mut st = Stream::new(&[layer as u8 + 7; 32], "synth/gdn", layer as u64);
        let conv: Vec<i64> = (0..qkv_dim * conv_k).map(|j| if j % conv_k == conv_k - 1 { (1i64 << FCW) / 2 } else { ((st.below(5) as i64) - 2) * 128 }).collect();
        let wa: Vec<i64> = (0..nv * d).map(|_| ((st.below(5) as i64) - 2) * (1i64 << (FDW - 6))).collect();
        let wb: Vec<i64> = (0..nv * d).map(|_| ((st.below(5) as i64) - 2) * (1i64 << (FDW - 6))).collect();

        let plan = Plan {
            qkv: dummy(qkv_dim, d),
            z: dummy(cfg.val_dim(), d),
            out: dummy(d, cfg.val_dim()),
            gate: dummy(i_dim, d),
            up: dummy(i_dim, d),
            down: dummy(d, i_dim),
            ln_in: ln_in_i128.iter().map(|&v| fp_from_i128(v)).collect(),
            ln_post: ln_post_i128.iter().map(|&v| fp_from_i128(v)).collect(),
            norm_w: norm_w_i128.iter().map(|&v| fp_from_i128(v)).collect(),
            wa,
            wb,
            conv,
            rs_in,
            rs_qk,
            rs_g,
            rs_post,
            silu64,
            silu16,
            sigmoid,
            gtabs,
            exp,
            secret: None,
            fold_norm: false,
            norm_defer_in: None,
            gdn_v_grouped: cfg.gdn_v_grouped,
        };
        let sites = Sites {
            conv_vb: fproj + FCW + 6,
            conv_out: 7,
            ab_vb: FN + FDW + 5,
            beta_out: 1,
            g_out: 6,
            z_vb: fproj + 6,
            z_out: 7,
            norm_in: NormSite { pre: 0, vb_x: 0, vb_out: 58 },
            core_pre: 0,
            vb_attn: 20 + frot + FQ + 6,
        };
        let mlp = MlpR {
            layer,
            hadamard_block: cfg.hadamard_block,
            rms_norm_eps: cfg.rms_norm_eps,
            gate: synth_proj_r(cfg, 100 + layer as u64 * 10, i_dim, d, 0.02),
            up: synth_proj_r(cfg, 101 + layer as u64 * 10, i_dim, d, 0.02),
            down: synth_proj_r(cfg, 102 + layer as u64 * 10, d, i_dim, 0.02),
            ln_post: ln_post_i128,
            rs_post: plan.rs_post.clone(),
            silu16: plan.silu16.clone(),
            norm_post: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
            gate_vb: fproj + 4,
            gate_out: 5,
            vb_up: fproj + 5,
            vb_act: 49,
            vb_down: 20 + frot + FQ + 6,
        };
        let pr = PlanR {
            layer,
            cfg: cfg.clone(),
            qkv: synth_proj_r(cfg, 10 + layer as u64 * 10, qkv_dim, d, 0.02),
            z: synth_proj_r(cfg, 11 + layer as u64 * 10, cfg.val_dim(), d, 0.02),
            out: synth_proj_r(cfg, 12 + layer as u64 * 10, d, cfg.val_dim(), 0.02),
            mlp,
            ln_in: ln_in_i128,
            norm_w: norm_w_i128,
            sites,
        };
        (plan, pr)
    }

    fn synth_attn_layer(cfg: &BonsaiConfig, layer: usize) -> AttnLayer {
        let (d, ahd) = (cfg.hidden_size, cfg.head_dim);
        let ln_in = vec![1.0f32; d];
        let q_norm = vec![1.0f32; ahd];
        let k_norm = vec![1.0f32; ahd];
        let q = synth_packed(200 + layer as u64 * 10, cfg.attn_q_rows(), d, 0.04);
        let k = synth_packed(201 + layer as u64 * 10, cfg.attn_kv_dim(), d, 0.04);
        let v = synth_packed(202 + layer as u64 * 10, cfg.attn_kv_dim(), d, 0.04);
        let o = synth_packed(203 + layer as u64 * 10, d, cfg.attn_o_dim(), 0.04);
        let cal = AttnCalib { x_ss: (0.5, 512.0), qk_ss: (0.05, 512.0), gate: 8.0 };
        AttnLayer::from_packed(cfg.clone(), layer, ln_in, q_norm, k_norm, q, k, v, o, 32, cal)
    }

    #[test]
    fn configs_2b_27b_and_mtp_invariants() {
        let c27 = BonsaiConfig::bonsai_27b();
        c27.validate().unwrap();
        assert_eq!(c27.num_layers, 64);
        assert_eq!(c27.num_gdn_layers(), 48);
        assert_eq!(c27.num_full_attention_layers(), 16);
        assert_eq!(c27.hadamard_block, 1024);
        assert_eq!(c27.hadamard_frot(), 5);
        assert!((c27.hadamard_scale_adjust() - 1.0).abs() < 1e-12);
        assert_eq!(c27.gdn_state_elems(), 48 * 128 * 128);
        let mtp = c27.mtp.as_ref().expect("27B must define blk.64 MTP config");
        assert_eq!(mtp.layer_index, 64);
        assert_eq!(mtp.eh_in_dim, 10240);
        assert_eq!(mtp.eh_out_dim, 5120);
        assert!(mtp.gguf_tensor_names().iter().any(|n| n == "mtp.eh_proj.weight"));
        assert!(mtp.gguf_tensor_names().iter().any(|n| n == "blk.64.attn_q.weight"));

        let c2 = BonsaiConfig::bonsai_2b();
        c2.validate().unwrap();
        assert_eq!(c2.num_layers, 24);
        assert_eq!(c2.num_gdn_layers(), 18);
        assert_eq!(c2.num_full_attention_layers(), 6);
        assert_eq!(c2.hadamard_block, 512);
        assert_eq!(c2.hadamard_frot(), 4);
        assert!((c2.hadamard_scale_adjust() - std::f64::consts::FRAC_1_SQRT_2).abs() < 1e-12);
        assert!(c2.tie_word_embeddings);
        assert_eq!(c2.gdn_state_elems(), 16 * 128 * 128);

        // Parse JSON config (both 27B and 2B shapes)
        let json2b = r#"{"model_type":"qwen3_5","text_config":{"hidden_size":2048,"intermediate_size":6144,"num_hidden_layers":24,"full_attention_interval":4,"head_dim":256,"num_attention_heads":8,"num_key_value_heads":2,"linear_num_key_heads":16,"linear_num_value_heads":16,"linear_key_head_dim":128,"rope_parameters":{"partial_rotary_factor":0.25,"rope_theta":10000000.0}}}"#;
        let parsed = BonsaiConfig::from_hf_config_json(json2b).unwrap();
        parsed.validate().unwrap();
        assert_eq!(parsed.hadamard_block, 512);
        assert_eq!(parsed.num_gdn_layers(), 18);
        assert_eq!(parsed.num_full_attention_layers(), 6);
    }

    #[test]
    fn hadamard_h512_and_h1024_orthogonality_and_partial_rope() {
        for block in [512usize, 1024] {
            let mut st = Stream::new(&[block as u8; 32], "test/fwht", block as u64);
            let n = 2 * block;
            let signs: Vec<i8> = (0..n).map(|_| if st.below(2) == 0 { -1 } else { 1 }).collect();
            let orig: Vec<f32> = (0..n).map(|i| ((i % 19) as f32 - 9.0) * 0.25).collect();
            let mut v = orig.clone();
            signed_fwht_f32(&mut v, &signs, block);
            // Norm preservation: ||H(s * x)||_2 == ||x||_2
            let n0: f64 = orig.iter().map(|&x| (x as f64) * (x as f64)).sum();
            let n1: f64 = v.iter().map(|&x| (x as f64) * (x as f64)).sum();
            assert!((n0 - n1).abs() < 1e-3, "H_{block} broke L2 norm: {n0} vs {n1}");

            // Exact involution in f64: H(s * x) -> H -> s * back == x
            let orig64: Vec<f64> = orig.iter().map(|&x| x as f64).collect();
            let mut v64 = orig64.clone();
            signed_fwht_f64(&mut v64, &signs, block);
            let ones = vec![1i8; n];
            signed_fwht_f64(&mut v64, &ones, block);
            for i in 0..n {
                let back = v64[i] * signs[i] as f64;
                assert!((back - orig64[i]).abs() < 1e-11, "H_{block} involution failed at {i}");
            }

            // Ring-generic ZmExt2 FWHT matches integer H(s * x)
            let ints: Vec<i128> = (0..n).map(|i| (i as i128 % 17) - 8).collect();
            let aw = Aw::<ZmExt2> {
                v: ints.iter().map(|&x| ZmExt2::from_i128(x)).collect(),
                m: vec![Default::default(); n],
            };
            let rot = signed_fwht_ring(&aw, 1, &signs, block);
            let mut ref64: Vec<f64> = ints.iter().map(|&x| x as f64).collect();
            signed_fwht_f64(&mut ref64, &signs, block);
            let scale = (block as f64).sqrt();
            let pinv = p61_inv_mod_m61();
            for i in 0..n {
                let got = crt_centered(rot.v[i].0, rot.v[i].1, pinv);
                let exp = (ref64[i] * scale).round() as i128;
                assert_eq!(got, exp, "ZmExt2 H_{block} mismatch at {i}");
            }
        }

        // Partial RoPE (rot_dim = 64, theta = 1e7) preserves norm on dims 0..64 and leaves 64..256 untouched!
        let mut h = (0..256).map(|i| (i as f64 + 1.0) * 0.01).collect::<Vec<_>>();
        let before = h.clone();
        rope_f64_cfg(&mut h, 17, 64, 1e7);
        assert_eq!(&h[64..], &before[64..], "partial RoPE must leave tail dims 64..256 untouched");
        assert_ne!(&h[..64], &before[..64], "partial RoPE must rotate dims 0..64");
        let n_before: f64 = before[..64].iter().map(|x| x * x).sum();
        let n_after: f64 = h[..64].iter().map(|x| x * x).sum();
        assert!((n_before - n_after).abs() < 1e-12, "RoPE must be orthogonal");
    }

    /// Proves that `GdnChunkBufState` (`ChunkBuf` reciprocal-free lazy-flush GDN with `MaskedOperand` `M_0`)
    /// matches `GdnPast` across prefill + multi-step decode (including a live oblivious chunk flush!) in 3PC
    /// (`ZmExt2`) AND keeps strictly constant base state memory as sequence length grows!
    #[test]
    fn gdn_chunkbuf_state_constant_size_and_matches_past_in_3pc() {
        let cfg = BonsaiConfig::tiny_test();
        assert_eq!(cfg.linear_head_dim, 128, "must test real 128x128 GDN state geometry");
        let d = cfg.hidden_size;
        let t_total = 10; // crosses a full W=8 chunk flush + 2 post-flush MaskedOperand steps!
        let mut st = Stream::new(&[99u8; 32], "gdn/cb/x", 0);
        let x_i128: Vec<i128> = (0..t_total * d)
            .map(|_| ((st.below(2048) as i128) - 1024) << (FX - 11))
            .collect();

        let res = run_three(move |mut p| {
            let cfg = BonsaiConfig::tiny_test();
            let (plan, pr) = synth_gdn_plan_and_planr(&cfg, 0);
            let x_all = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_i128));

            // 1. ChunkBuf state (W = 8): prefill 5 tokens, decode 3 tokens (triggers flush #1 & MaskedOperand M_0!),
            // then decode 2 more tokens using frozen MaskedOperand M_0.
            let mut cb = GdnChunkBufState::<ZmExt2>::for_config_with(&cfg, ChunkBufConfig::with_chunk_size(8));
            assert_eq!(cb.state_matrix_elems(), cfg.gdn_state_elems());
            let mut y_cb = gdn_mixer_chunkbuf_r(&mut p, &plan, &pr, &x_all.range(0..5 * d), &mut cb, false);
            assert_eq!(cb.flushes, 0);
            assert_eq!(cb.buffered_steps(), 5);
            y_cb.extend(&gdn_mixer_chunkbuf_r(&mut p, &plan, &pr, &x_all.range(5 * d..8 * d), &mut cb, false));
            assert_eq!(cb.flushes, 1);
            assert!(cb.m0_nonzero);
            assert_eq!(cb.buffered_steps(), 0);
            y_cb.extend(&gdn_mixer_chunkbuf_r(&mut p, &plan, &pr, &x_all.range(8 * d..9 * d), &mut cb, false));
            y_cb.extend(&gdn_mixer_chunkbuf_r(&mut p, &plan, &pr, &x_all.range(9 * d..10 * d), &mut cb, false));
            assert_eq!(cb.state_matrix_elems(), cfg.gdn_state_elems());
            assert_eq!(cb.tokens, t_total);
            assert_eq!(cb.buffered_steps(), 2);
            assert_eq!(cb.qkv_tail.len(), (cfg.linear_conv_kernel_dim - 1) * cfg.qkv_dim());

            // 2. Compare against history-backed `GdnPast` on the exact same 10-token input!
            let mut past = GdnPast::<ZmExt2>::for_config(&cfg);
            let y_past = gdn_mixer_r(&mut p, &plan, &pr, &x_all, &mut past, false);

            let o_cb = open_zm(&mut p, &y_cb);
            let o_past = open_zm(&mut p, &y_past);
            (o_cb, o_past)
        });

        let a = res[0].0.as_ref().unwrap();
        let b = res[0].1.as_ref().unwrap();
        assert_eq!(a.len(), t_total * d);
        let scale = (1u64 << FX) as f64;
        let max_diff = a
            .iter()
            .zip(b)
            .map(|(&u, &v)| ((u - v) as f64).abs() / scale)
            .fold(0.0f64, f64::max);
        assert!(max_diff < 5e-3, "GdnChunkBufState diverged from GdnPast: max_diff={max_diff:.6}");
    }

    fn exact_gdn_head_f64(
        q_tilde: &[Vec<f64>],
        k: &[Vec<f64>],
        v: &[Vec<f64>],
        alpha: &[f64],
        beta: &[f64],
        hd: usize,
    ) -> (Vec<Vec<f64>>, Vec<f64>) {
        let mut s = vec![0.0f64; hd * hd];
        let mut outs = Vec::with_capacity(q_tilde.len());
        for t in 0..q_tilde.len() {
            let a = alpha[t];
            let b = beta[t];
            for e in &mut s {
                *e *= a;
            }
            let mut u = vec![0.0f64; hd];
            for i in 0..hd {
                let ki = k[t][i];
                for j in 0..hd {
                    u[j] += s[i * hd + j] * ki;
                }
            }
            let mut d = vec![0.0f64; hd];
            for j in 0..hd {
                d[j] = (v[t][j] - u[j]) * b;
            }
            for i in 0..hd {
                let ki = k[t][i];
                for j in 0..hd {
                    s[i * hd + j] += ki * d[j];
                }
            }
            let mut o = vec![0.0f64; hd];
            for i in 0..hd {
                let qi = q_tilde[t][i];
                for j in 0..hd {
                    o[j] += s[i * hd + j] * qi;
                }
            }
            outs.push(o);
        }
        (outs, s)
    }

    fn cos_f64(a: &[f64], b: &[f64]) -> f64 {
        let (mut ab, mut aa, mut bb) = (0.0, 0.0, 0.0);
        for (&x, &y) in a.iter().zip(b) {
            ab += x * y;
            aa += x * x;
            bb += y * y;
        }
        let denom = aa.sqrt() * bb.sqrt();
        if denom < 1e-30 { 1.0 } else { ab / denom }
    }

    fn rel_l2_f64(a: &[f64], b: &[f64]) -> f64 {
        let mut diff2 = 0.0;
        let mut ref2 = 0.0;
        for (&x, &y) in a.iter().zip(b) {
            diff2 += (x - y) * (x - y);
            ref2 += y * y;
        }
        diff2.sqrt() / ref2.sqrt().max(1e-30)
    }

    struct Lcg64(u64);
    impl Lcg64 {
        fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0
        }
        fn next_sym(&mut self) -> f64 {
            // Uniform in [-1, 1]
            let u = (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64);
            2.0 * u - 1.0
        }
        fn unit_vec(&mut self, d: usize) -> Vec<f64> {
            let mut v: Vec<f64> = (0..d).map(|_| self.next_sym()).collect();
            let norm = v.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
            for x in &mut v {
                *x /= norm;
            }
            v
        }
    }

    /// Verifies `ChunkBufClear` across 160 steps (5 full W=32 chunks) against step-by-step exact `f64` GDN
    /// under reset torture (`alpha_t -> 0`, including exact `0.0`!) and bimodal (`0.998 <-> 0.003`) heads,
    /// for all supported cadences `W in {8, 16, 32}` and both `decayed_ef = false` and `true`.
    #[test]
    fn chunkbuf_clear_128plus_steps_reset_torture_and_bimodal_parity() {
        let hd = 128;
        let steps = 160;
        let mut rng = Lcg64(0xC0FFEE_B05A);
        let q_tilde: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let k: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let v: Vec<Vec<f64>> = (0..steps).map(|_| (0..hd).map(|_| rng.next_sym() * 0.5).collect()).collect();
        let beta: Vec<f64> = (0..steps).map(|t| 0.05 + 0.90 * ((t * 17 % 100) as f64 / 100.0)).collect();

        // Torture 1: reset torture including exact alpha = 0.0 and extreme small resets 1e-6, 1e-3, 0.01.
        let alpha_reset: Vec<f64> = (0..steps)
            .map(|t| match t {
                15 => 0.0, // exact zero inside chunk 0!
                31 => 0.0, // exact zero right on flush boundary!
                47 => 1e-6,
                64 => 0.003,
                80..=89 => 0.5, // sustained decay streak
                100 => 0.0,
                120 => 1e-4,
                _ => 0.92 + 0.075 * ((t * 13 % 100) as f64 / 100.0),
            })
            .collect();

        // Torture 2: bimodal head oscillating sharply between 0.998 and 0.003.
        let alpha_bimodal: Vec<f64> = (0..steps)
            .map(|t| if t % 19 == 7 || t % 23 == 11 { 0.003 } else { 0.998 })
            .collect();

        for (label, alpha) in [("reset_torture", &alpha_reset), ("bimodal_0.998_0.003", &alpha_bimodal)] {
            let (ref_outs, ref_s) = exact_gdn_head_f64(&q_tilde, &k, &v, alpha, &beta, hd);
            for w in [8usize, 16, 32] {
                for decayed_ef in [false, true] {
                    let mut cb = ChunkBufClear::new(1, 1, hd, ChunkBufConfig::with_chunk_size(w).with_decayed_ef(decayed_ef));
                    let mut min_cos = 1.0f64;
                    let mut sum_cos = 0.0f64;
                    for t in 0..steps {
                        let o = cb.step_layer_f64(&q_tilde[t], &k[t], &v[t], &[alpha[t]], &[beta[t]]);
                        let c = cos_f64(&o, &ref_outs[t]);
                        min_cos = min_cos.min(c);
                        sum_cos += c;
                    }
                    let mean_cos = sum_cos / steps as f64;
                    let s_rel = rel_l2_f64(&cb.materialize_state(0), &ref_s);
                    assert_eq!(cb.wraps, 0, "{label} W={w} ef={decayed_ef}: non-zero wraps");
                    assert!(cb.peak_bits <= 48, "{label} W={w} ef={decayed_ef}: peak_bits={} > 48", cb.peak_bits);
                    assert_eq!(cb.flushes, steps / w);
                    assert!(
                        min_cos > 0.9999 && mean_cos > 0.99999 && s_rel < 5e-4,
                        "{label} W={w} ef={decayed_ef}: min_cos={min_cos:.6} mean_cos={mean_cos:.6} s_rel={s_rel:.3e}"
                    );
                }
            }
        }
    }

    /// Proves zero `M61` wrap-arounds and `peak_bits <= 48 < 58` over **4,096 sequential steps** (`128` full
    /// `W = 32` chunks) on `ChunkBufClear` under BOTH exact rounding AND `ZmExt2` `trunc_rns` `±1 ULP` noise!
    #[test]
    fn chunkbuf_clear_4096_steps_zero_wraps_exact_and_trunc_rns() {
        let hd = 128;
        let steps = 4096;
        let mut rng = Lcg64(0x4096_BEEF);
        let q_tilde: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let k: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let v: Vec<Vec<f64>> = (0..steps).map(|_| (0..hd).map(|_| rng.next_sym() * 0.4).collect()).collect();
        let beta: Vec<f64> = (0..steps).map(|t| 0.02 + 0.95 * ((t * 31 % 100) as f64 / 100.0)).collect();
        // Mix of slow integrator, bimodal drops (0.998 -> 0.003), and exact zero resets across 4,096 steps.
        let alpha: Vec<f64> = (0..steps)
            .map(|t| match t % 256 {
                63 => 0.0,
                127 => 0.003,
                191 => 1e-5,
                200..=209 => 0.5,
                _ => 0.998,
            })
            .collect();

        let (ref_outs, ref_s) = exact_gdn_head_f64(&q_tilde, &k, &v, &alpha, &beta, hd);

        for (mode_name, mode, decayed_ef) in [
            ("exact_no_ef", ClearTruncMode::Exact, false),
            ("exact_decayed_ef", ClearTruncMode::Exact, true),
            ("trunc_rns_no_ef", ClearTruncMode::TruncRns { seed: 42 }, false),
            ("trunc_rns_decayed_ef", ClearTruncMode::TruncRns { seed: 77 }, true),
        ] {
            let mut cb = ChunkBufClear::new(1, 1, hd, ChunkBufConfig::with_chunk_size(32).with_decayed_ef(decayed_ef))
                .with_trunc_mode(mode);
            let mut min_cos = 1.0f64;
            let mut sum_cos = 0.0f64;
            for t in 0..steps {
                let o = cb.step_layer_f64(&q_tilde[t], &k[t], &v[t], &[alpha[t]], &[beta[t]]);
                let c = cos_f64(&o, &ref_outs[t]);
                min_cos = min_cos.min(c);
                sum_cos += c;
            }
            let mean_cos = sum_cos / steps as f64;
            let s_rel = rel_l2_f64(&cb.materialize_state(0), &ref_s);
            assert_eq!(cb.flushes, 128);
            assert_eq!(cb.wraps, 0, "{mode_name}: non-zero M61 wraps over 4096 steps!");
            assert!(cb.peak_bits <= 48, "{mode_name}: peak_bits={} exceeded 48b (< 58b ceiling)", cb.peak_bits);
            assert!(
                min_cos > 0.998 && mean_cos > 0.9999 && s_rel < 5e-4,
                "{mode_name}: min_cos={min_cos:.6} mean_cos={mean_cos:.6} s_rel={s_rel:.3e} peak={}b",
                cb.peak_bits
            );
        }
    }

    /// Live 3-party `ZmExt2` `ChunkBufRns` at the 27B GDN geometry (`nk = 16`, `nv = 48`, `hd = 128`, GQA 3) over
    /// `W + 2` decode steps (one oblivious flush, then two `MaskedOperand` `M_0` steps): per-head parity against exact
    /// `f64` GDN, plus the online round, byte and wall-clock cost of the recurrence core.
    #[test]
    fn chunkbuf_rns_3pc_27b_geometry_parity_and_cost() {
        let (nk, nv, hd, w) = (16usize, 48usize, 128usize, 8usize);
        let steps = w + 2;
        let mut rng = Lcg64(0x27B_C0DE);
        let q: Vec<Vec<Vec<f64>>> = (0..nk).map(|_| (0..steps).map(|_| rng.unit_vec(hd)).collect()).collect();
        let k: Vec<Vec<Vec<f64>>> = (0..nk).map(|_| (0..steps).map(|_| rng.unit_vec(hd)).collect()).collect();
        let v: Vec<Vec<Vec<f64>>> = (0..nv).map(|_| (0..steps).map(|_| (0..hd).map(|_| rng.next_sym() * 0.4).collect()).collect()).collect();
        let alpha: Vec<Vec<f64>> = (0..nv).map(|h| (0..steps).map(|t| if (t + h) % 7 == 3 { 0.003 } else { 0.998 }).collect()).collect();
        let beta: Vec<Vec<f64>> = (0..nv).map(|h| (0..steps).map(|t| 0.1 + 0.85 * (((t + 3 * h) * 19 % 100) as f64 / 100.0)).collect()).collect();
        let refs: Vec<Vec<Vec<f64>>> =
            (0..nv).map(|h| exact_gdn_head_f64(&q[h % nk], &k[h % nk], &v[h], &alpha[h], &beta[h], hd).0).collect();

        let (sk, sd, sa) = ((1u64 << CHUNKBUF_F_K) as f64, (1u64 << CHUNKBUF_F_D) as f64, (1u64 << CHUNKBUF_F_A) as f64);
        let fx = |x: f64, s: f64| (x * s).round() as i128;
        let (mut q_i, mut k_i, mut v_i, mut a_i, mut b_i) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for t in 0..steps {
            for kh in 0..nk {
                q_i.extend(q[kh][t].iter().map(|&x| fx(x, sk)));
                k_i.extend(k[kh][t].iter().map(|&x| fx(x, sk)));
            }
            for h in 0..nv {
                v_i.extend(v[h][t].iter().map(|&x| fx(x, sd)));
                a_i.push(fx(alpha[h][t], sa));
                b_i.push(fx(beta[h][t], sa));
            }
        }

        let res = run_three(move |mut p| {
            let mut cfg = BonsaiConfig::tiny_test();
            cfg.linear_num_key_heads = nk;
            cfg.linear_num_value_heads = nv;
            let mut cb = ChunkBufRns::<ZmExt2>::for_config_with(&cfg, ChunkBufConfig::with_chunk_size(w));
            let q_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(1, 2, &q_i));
            let k_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(1, 2, &k_i));
            let v_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &v_i));
            let a_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &a_i));
            let b_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &b_i));
            let rounds = |p: &Party| p.net.stats.values().map(|s| s.rounds).sum::<u64>();
            let sent = |p: &Party| p.net.stats.values().map(|s| s.online_sent).sum::<u64>();
            let (kd, vd) = (nk * hd, nv * hd);
            let mut out = Aw::<ZmExt2>::default();
            let mut cost = Vec::with_capacity(steps);
            for t in 0..steps {
                let (r0, b0, t0) = (rounds(&p), sent(&p), std::time::Instant::now());
                out.extend(&cb.step_core(
                    &mut p,
                    &q_aw.range(t * kd..(t + 1) * kd),
                    &k_aw.range(t * kd..(t + 1) * kd),
                    &v_aw.range(t * vd..(t + 1) * vd),
                    &a_aw.range(t * nv..(t + 1) * nv),
                    &b_aw.range(t * nv..(t + 1) * nv),
                    1,
                ));
                cost.push((rounds(&p) - r0, sent(&p) - b0, t0.elapsed().as_secs_f64() * 1e3));
            }
            p.flush();
            assert_eq!(cb.flushes, 1);
            (open_zm(&mut p, &out), cost)
        });

        let (mut tr, mut tb, mut tms) = (0u64, 0u64, 0.0f64);
        for t in 0..steps {
            let rounds = res.iter().map(|r| r.1[t].0).max().unwrap();
            let bytes: u64 = res.iter().map(|r| r.1[t].1).sum();
            let ms = res.iter().map(|r| r.1[t].2).fold(0.0, f64::max);
            eprintln!("chunkbuf 27B step {t} (tau = {}): {rounds} online rounds, {:.1} KB online, {ms:.1} ms", t % w, bytes as f64 / 1e3);
            (tr, tb, tms) = (tr + rounds, tb + bytes, tms + ms);
        }
        eprintln!("chunkbuf 27B core ({steps} steps, W = {w}): {tr} online rounds, {:.2} MB online, {tms:.1} ms", tb as f64 / 1e6);
        let opened = res[0].0.as_ref().unwrap();
        assert_eq!(opened.len(), steps * nv * hd);
        let mut min_cos = 1.0f64;
        for t in 0..steps {
            for h in 0..nv {
                let off = (t * nv + h) * hd;
                let got: Vec<f64> = opened[off..off + hd].iter().map(|&x| x as f64 / sd).collect();
                min_cos = min_cos.min(cos_f64(&got, &refs[h][t]));
            }
        }
        assert!(min_cos > 0.999, "27B-geometry ChunkBufRns diverged: min_cos={min_cos:.6}");
    }

    /// Runs live 3-party `ZmExt2` `ChunkBufRns` (`GdnChunkBufState<ZmExt2>`, `W = 32`, `MaskedOperand` `M_0`)
    /// across **128 sequential steps** (`4` full flushes!) with bimodal (`0.998 <-> 0.003`) + exact `alpha_t = 0.0`
    /// reset torture, verifying tight parity against exact `f64` GDN and `ChunkBufClear`.
    #[test]
    fn chunkbuf_rns_3pc_128_steps_reset_torture_and_bimodal_parity() {
        let hd = 128;
        let steps = 128;
        let mut rng = Lcg64(0x3BC_128);
        let q_tilde: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let k: Vec<Vec<f64>> = (0..steps).map(|_| rng.unit_vec(hd)).collect();
        let v: Vec<Vec<f64>> = (0..steps).map(|_| (0..hd).map(|_| rng.next_sym() * 0.4).collect()).collect();
        let beta: Vec<f64> = (0..steps).map(|t| 0.1 + 0.85 * ((t * 19 % 100) as f64 / 100.0)).collect();
        let alpha: Vec<f64> = (0..steps)
            .map(|t| match t {
                20 | 63 | 96 => 0.0, // exact zero reset (mid-chunk, on flush, post-flush)!
                10 | 45 | 77 | 110 => 0.003,
                _ => 0.998,
            })
            .collect();

        let (ref_outs, _) = exact_gdn_head_f64(&q_tilde, &k, &v, &alpha, &beta, hd);

        let scale_k = (1u64 << CHUNKBUF_F_K) as f64;
        let scale_d = (1u64 << CHUNKBUF_F_D) as f64;
        let scale_a = (1u64 << CHUNKBUF_F_A) as f64;
        let q_i128: Vec<i128> = q_tilde.iter().flat_map(|r| r.iter().map(|&x| (x * scale_k).round() as i128)).collect();
        let k_i128: Vec<i128> = k.iter().flat_map(|r| r.iter().map(|&x| (x * scale_k).round() as i128)).collect();
        let v_i128: Vec<i128> = v.iter().flat_map(|r| r.iter().map(|&x| (x * scale_d).round() as i128)).collect();
        let a_i128: Vec<i128> = alpha.iter().map(|&x| (x * scale_a).round() as i128).collect();
        let b_i128: Vec<i128> = beta.iter().map(|&x| (x * scale_a).round() as i128).collect();

        let res = run_three(move |mut p| {
            let mut cfg = BonsaiConfig::tiny_test();
            cfg.linear_num_key_heads = 1;
            cfg.linear_num_value_heads = 1;
            let mut cb = ChunkBufRns::<ZmExt2>::for_config_with(&cfg, ChunkBufConfig::with_chunk_size(32));
            // Pair-held by D0's evaluators {1, 2}.
            let q_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(1, 2, &q_i128));
            let k_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(1, 2, &k_i128));
            let v_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &v_i128));
            let a_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &a_i128));
            let b_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &b_i128));

            let out = cb.step_core(&mut p, &q_aw, &k_aw, &v_aw, &a_aw, &b_aw, steps);
            assert_eq!(cb.flushes, 4);
            assert_eq!(cb.tokens, steps);
            assert_eq!(cb.buffered_steps(), 0);
            open_zm(&mut p, &out)
        });

        let opened = res[0].as_ref().unwrap();
        assert_eq!(opened.len(), steps * hd);
        let mut min_cos = 1.0f64;
        let mut sum_cos = 0.0f64;
        for t in 0..steps {
            let got: Vec<f64> = opened[t * hd..(t + 1) * hd].iter().map(|&x| x as f64 / scale_d).collect();
            let c = cos_f64(&got, &ref_outs[t]);
            min_cos = min_cos.min(c);
            sum_cos += c;
        }
        let mean_cos = sum_cos / steps as f64;
        assert!(
            min_cos > 0.999 && mean_cos > 0.9999,
            "3PC ChunkBufRns diverged over 128 torture steps: min_cos={min_cos:.6} mean_cos={mean_cos:.6}"
        );
    }

    /// Verifies that EVERY single projection kind across the trunk, LM head, and `blk.64` MTP head
    /// (`GdnQkv`, `GdnZ`, `GdnOut`, `AttnQ`, `AttnK`, `AttnV`, `AttnO`, `MlpGate`, `MlpUp`, `MlpDown`, `MtpEh`, `LmHead`)
    /// flows through the `ProjectionBackend` trait!
    #[test]
    fn projection_backend_seam_covers_all_trunk_and_mtp_projections() {
        struct RecordingBackend {
            inner: LocalShareMatmul,
            seen: BTreeSet<ProjKind>,
        }
        impl ProjectionBackend<ZmExt2> for RecordingBackend {
            fn project(&mut self, p: &mut Party, desc: ProjDescriptor, proj: &ProjR, x: &Aw<ZmExt2>, t: usize) -> Aw<ZmExt2> {
                self.seen.insert(desc.kind);
                self.inner.project(p, desc, proj, x, t)
            }
        }

        let res = run_three(move |mut p| {
            let mut cfg = BonsaiConfig::tiny_test();
            cfg.num_layers = 2;
            cfg.full_attention_interval = 2; // layer 0 = GDN, layer 1 = FullAttention
            let d = cfg.hidden_size;
            let frot = cfg.hadamard_frot();

            let (gdn_plan, gdn_pr) = synth_gdn_plan_and_planr(&cfg, 0);
            let attn_w = synth_attn_layer(&cfg, 1);
            let (_, attn_mlp_src) = synth_gdn_plan_and_planr(&cfg, 1);
            let attn_mlp = attn_mlp_src.mlp;

            let head = HeadR {
                rs: gdn_plan.rs_post.clone(),
                site: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
                norm_w: gdn_pr.ln_in.clone(),
                lm: synth_proj_r(&cfg, 500, cfg.vocab_size, d, 0.02),
                logit_shift: FN + frot + FQ - 10,
                logit_vb: FN + frot + FQ + 6,
            };

            let mtp_cfg = cfg.mtp.clone().unwrap();
            let mtp_attn = synth_attn_layer(&cfg, mtp_cfg.layer_index);
            let (_, mtp_mlp_src) = synth_gdn_plan_and_planr(&cfg, mtp_cfg.layer_index);
            let mtp = MtpLayerR {
                cfg: cfg.clone(),
                mtp_cfg: mtp_cfg.clone(),
                enorm: gdn_pr.ln_in.clone(),
                hnorm: gdn_pr.ln_in.clone(),
                rs_enorm: gdn_plan.rs_in.clone(),
                rs_hnorm: gdn_plan.rs_in.clone(),
                site_enorm: NormSite { pre: 0, vb_x: 0, vb_out: 58 },
                site_hnorm: NormSite { pre: 0, vb_x: 0, vb_out: 58 },
                eh_proj: synth_proj_r(&cfg, 600, d, 2 * d, 0.02),
                eh_vb: FN + frot + FQ + 6,
                attn: mtp_attn,
                mlp: mtp_mlp_src.mlp,
                shared_head_norm: gdn_pr.ln_in.clone(),
                rs_head: gdn_plan.rs_post.clone(),
                site_head: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
            };

            let model = ModelR {
                cfg: cfg.clone(),
                layers: vec![
                    LayerR::Gdn { plan: gdn_plan, pr: gdn_pr },
                    LayerR::Attn { mlp: attn_mlp, slot: 0 },
                ],
                head,
                mtp: Some(mtp),
            };
            let mut st = ModelState::new_recurrent(&cfg, 2, vec![Box::new(AttnRns::new(attn_w))]);
            let tabs = CmpTables::new();

            let x_vals: Vec<i128> = (0..d).map(|i| ((i as i128 % 9) - 4) << (FX - 4)).collect();
            let x0 = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_vals));
            let mut rec_backend = RecordingBackend { inner: LocalShareMatmul, seen: BTreeSet::new() };
            let (tok, hidden) = step_with_hidden_and_backend(&mut p, &model, &mut st, &tabs, &x0, &mut rec_backend);

            let mtp_ref = model.mtp.as_ref().unwrap();
            let mut mtp_cache = KvCache2::for_config(&cfg);
            let (draft_tok, _mtp_h) = run_mtp_with_backend(&mut p, mtp_ref, &model.head, &mut mtp_cache, &tabs, &x0, &hidden, &mut rec_backend);

            let o_tok = open_zm(&mut p, &tok);
            let o_draft = open_zm(&mut p, &draft_tok);
            (rec_backend.seen, o_tok, o_draft)
        });

        let expected: BTreeSet<ProjKind> = [
            ProjKind::GdnQkv,
            ProjKind::GdnZ,
            ProjKind::GdnOut,
            ProjKind::AttnQ,
            ProjKind::AttnK,
            ProjKind::AttnV,
            ProjKind::AttnO,
            ProjKind::MlpGate,
            ProjKind::MlpUp,
            ProjKind::MlpDown,
            ProjKind::MtpEh,
            ProjKind::LmHead,
        ]
        .into_iter()
        .collect();
        assert_eq!(res[0].0, expected, "every trunk + MTP + LM-head projection must flow through ProjectionBackend");
        assert_eq!(res[0].1, res[1].1, "evaluators must agree on trunk argmax token");
        assert_eq!(res[0].2, res[1].2, "evaluators must agree on MTP blk.64 draft token");
    }

    /// Verifies live 3PC execution through BOTH `StreamReinsPIReBackend` (checked `ZmExt2 <-> Q5`) and
    /// `DropletFleetBackend` (checked co-held `ZmExt2 <-> M31`), matching `LocalShareMatmul` AND catching a
    /// single-party `+1` share lie inside `DropletFleetBackend`!
    #[test]
    fn stream_reins_pire_and_droplet_fleet_backends_match_local_and_catch_lies() {
        struct RefStreamReinsExec {
            q: u64,
            act_shift: u32,
            scale_shift: u32,
        }
        impl StreamReinsPIReExecutor for RefStreamReinsExec {
            fn modulus(&self) -> u64 {
                self.q
            }
            fn quant_params(&self, _desc: ProjDescriptor) -> (u32, u32, u32) {
                (self.act_shift, self.scale_shift, 30)
            }
            fn matvec_mod_q(&mut self, _desc: ProjDescriptor, proj: &ProjR, x_q: &[u64], t: usize) -> Vec<u64> {
                ternary_matvec_mod_q(proj, x_q, t, self.q, self.scale_shift)
            }
        }

        struct RefDropletExec {
            lie_on_party: Option<usize>,
            party_id: usize,
        }
        impl DropletFleetExecutor for RefDropletExec {
            fn quant_params(&self, _desc: ProjDescriptor) -> (u32, u32, u32) {
                (10, 8, 20)
            }
            fn spray_and_eval(&mut self, _desc: ProjDescriptor, proj: &ProjR, x_mine: &[u64], x_held: &[u64], t: usize) -> (Vec<u64>, Vec<u64>) {
                let mut y_mine = ternary_matvec_mod_q(proj, x_mine, t, M31, 8);
                let y_held = ternary_matvec_mod_q(proj, x_held, t, M31, 8);
                if self.lie_on_party == Some(self.party_id) {
                    y_mine[0] = (y_mine[0] + 1) % M31;
                }
                (y_mine, y_held)
            }
        }

        let cfg = BonsaiConfig::tiny_test();
        let (k, n, t) = (cfg.hidden_size, 16usize, 2usize);
        let frot = cfg.hadamard_frot();
        let desc = ProjDescriptor {
            layer: 0,
            kind: ProjKind::GdnOut,
            in_dim: k,
            out_dim: n,
            hadamard_block: cfg.hadamard_block,
            in_frac: 16,
            out_frac: 24,
            out_vb: 16 + frot + FQ + 6,
            out_shift: (16 + frot + FQ) - 24,
        };
        let x_vals: Vec<i128> = (0..t * k).map(|i| ((i as i128 % 7) - 3) << 12).collect();

        // 1. Honest StreamReinsPIRe (Q5, exact 0-shift) and DropletFleet (M31, quantized) match LocalShareMatmul!
        let x_c = x_vals.clone();
        let res = run_three(move |mut p| {
            let cfg = BonsaiConfig::tiny_test();
            let proj = synth_proj_r(&cfg, 77, n, k, 0.05);
            let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_c));

            let y_local = LocalShareMatmul.project(&mut p, desc, &proj, &x, t);

            let mut spire = StreamReinsPIReBackend::new(RefStreamReinsExec { q: Q5, act_shift: 0, scale_shift: 0 });
            let y_spire = spire.project(&mut p, desc, &proj, &x, t);

            let mut droplet = DropletFleetBackend::new(RefDropletExec { lie_on_party: None, party_id: p.id });
            let y_drop = droplet.project(&mut p, desc, &proj, &x, t);

            (open_zm(&mut p, &y_local), open_zm(&mut p, &y_spire), open_zm(&mut p, &y_drop))
        });

        let loc = res[0].0.as_ref().unwrap();
        let spi = res[0].1.as_ref().unwrap();
        let drp = res[0].2.as_ref().unwrap();
        let scale = (1u64 << 24) as f64;
        let max_spi = loc.iter().zip(spi).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        let max_drp = loc.iter().zip(drp).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        assert!(max_spi < 1e-5, "StreamReinsPIReBackend (Q5) diverged from LocalShareMatmul: {max_spi}");
        assert!(max_drp < 1e-2, "DropletFleetBackend (M31 quantized) diverged from LocalShareMatmul: {max_drp}");

        // 2. Single-party `+1` share lie inside DropletFleetBackend MUST ABORT!
        let x_c2 = x_vals;
        let aborted = run_three(move |mut p| {
            let cfg = BonsaiConfig::tiny_test();
            let proj = synth_proj_r(&cfg, 77, n, k, 0.05);
            let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_c2));
            let mut droplet = DropletFleetBackend::new(RefDropletExec { lie_on_party: Some(1), party_id: p.id });
            catch_unwind(AssertUnwindSafe(|| {
                let _ = droplet.project(&mut p, desc, &proj, &x, t);
            }))
            .is_err()
        });
        assert!(aborted[0] || aborted[2], "honest custodian must abort on +1 lie inside DropletFleetBackend: {aborted:?}");
    }

    #[test]
    fn clear_projection_backend_works_with_ternary_proj() {
        let cfg = BonsaiConfig::tiny_test();
        let p = synth_packed(42, 8, cfg.hidden_size, 0.1);
        let x: Vec<f32> = (0..cfg.hidden_size).map(|i| (i as f32 % 5.0 - 2.0) * 0.25).collect();
        let desc = ProjDescriptor {
            layer: 0,
            kind: ProjKind::MlpGate,
            in_dim: cfg.hidden_size,
            out_dim: 8,
            hadamard_block: cfg.hadamard_block,
            in_frac: FN,
            out_frac: FX,
            out_vb: 40,
            out_shift: 0,
        };
        let mut backend = LocalClearMatmul;
        let y = backend.project_clear(desc, &p, &x, 1);
        assert_eq!(y, p.apply(&x, 1));
        let mut tproj = TernaryProj { codes: vec![0; 8 * cfg.hidden_size], scales: p.scales.clone(), signs: p.signs.clone(), rows: 8, cols: cfg.hidden_size };
        for r in 0..8 {
            p.row_codes(r, &mut tproj.codes[r * cfg.hidden_size..(r + 1) * cfg.hidden_size]);
        }
        assert_eq!(backend.project_clear(desc, &tproj, &x, 1), y);
    }

    #[test]
    fn chunkbuf_default_enables_decayed_ef_and_3pc_rmsnorm_uses_cfg_eps() {
        // 1. Default ChunkBufConfig enables Decayed Error Feedback (aligned across bonsai-model & node).
        assert!(ChunkBufConfig::default().decayed_ef);
        assert!(ChunkBufConfig::with_chunk_size(32).decayed_ef);
        assert!(!ChunkBufConfig::with_chunk_size(32).with_decayed_ef(false).decayed_ef);

        // 2. 3PC `rmsnorm_r_eps` uses the configured `cfg.rms_norm_eps` rather than hardcoded `1e-6`.
        let dim = 16usize;
        let rs = RsqrtSite::new(256.0, 2 * FX, 56, 20, 3, 2, 30);
        let site = NormSite { pre: 0, vb_x: FX + 4, vb_out: 56 };
        let g = vec![((dim as f64).sqrt() * (1u64 << FNW) as f64).round() as i128; dim];
        let x_real: Vec<f64> = (0..dim).map(|i| if i % 2 == 0 { 1.0 } else { -1.0 }).collect(); // sum(x^2) = 16.0
        let x_fp: Vec<i128> = x_real.iter().map(|&v| (v * (1u64 << FX) as f64).round() as i128).collect();

        let run_eps = |eps: f64| -> Vec<f64> {
            let x_c = x_fp.clone();
            let g_c = g.clone();
            let rs_c = rs.clone();
            let res = run_three(move |mut p| {
                let x_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_c));
                let y = rmsnorm_r_eps(&mut p, &rs_c, &site, &x_aw, &g_c, eps);
                let (v, m) = p.open_any_r::<ZmExt2>(2, &y, "rmsnorm_eps");
                if p.id != 2 {
                    p.record_r::<ZmExt2>(2, &v, &m);
                }
                p.flush();
                v
            });
            res[0]
                .iter()
                .map(|&(a, _)| dark_3pc_core::mpc::fp_signed(a) as f64 / (1u64 << FN) as f64)
                .collect()
        };

        let y_small = run_eps(1e-6);
        let y_large = run_eps(3.0);
        // sum(x^2) = 16: eps=1e-6 -> 1 / sqrt(1 + 1e-6) ~= 1.0; eps=3.0 -> 1 / sqrt(1 + 3) = 0.5
        assert!((y_small[0] - 1.0).abs() < 0.01, "eps=1e-6 expected ~1.0, got {}", y_small[0]);
        assert!((y_large[0] - 0.5).abs() < 0.01, "eps=3.0 expected ~0.5, got {}", y_large[0]);
    }

    /// Verifies exact division-free `ChunkBufClear` speculative rollback across ALL `k_acc in 0..=T`,
    /// all cadences `W in {8, 16, 32}`, `decayed_ef in {false, true}`, 0 / 1 / 2 chunk flush crossings,
    /// exact `alpha_t = 0.0` resets, and bimodal `0.998 <-> 0.003` transitions: bit-identical state
    /// (`m0`, `r_ef`, `k_buf`, `d_buf`, `gamma_base`, `gamma_buf`, `tokens`, `flushes`, `peak_bits`,
    /// `wraps`) and bit-identical post-rollback outputs vs sequential single-token execution.
    #[test]
    fn chunkbuf_clear_speculative_rollback_bit_exact_all_k_acc_and_flush_boundaries() {
        let (nk, nv, hd) = (2usize, 6usize, 16usize);
        let mut rng = Lcg64(0x5BEC_0008);
        let max_steps = 80;
        let q: Vec<Vec<f64>> = (0..max_steps)
            .map(|_| (0..nk).flat_map(|_| rng.unit_vec(hd)).collect())
            .collect();
        let k: Vec<Vec<f64>> = (0..max_steps)
            .map(|_| (0..nk).flat_map(|_| rng.unit_vec(hd)).collect())
            .collect();
        let v: Vec<Vec<f64>> = (0..max_steps)
            .map(|_| (0..nv * hd).map(|_| rng.next_sym() * 0.4).collect())
            .collect();
        let alpha: Vec<Vec<f64>> = (0..max_steps)
            .map(|t| {
                (0..nv)
                    .map(|h| match (t + h) % 11 {
                        0 => 0.0,   // exact zero reset (division would fail!)
                        3 => 0.003, // bimodal hard drop
                        7 => 0.5,
                        _ => 0.998,
                    })
                    .collect()
            })
            .collect();
        let beta: Vec<Vec<f64>> = (0..max_steps)
            .map(|t| (0..nv).map(|h| 0.08 + 0.85 * (((t * 17 + h * 13) % 100) as f64 / 100.0)).collect())
            .collect();

        for w in [8usize, 16, 32] {
            for decayed_ef in [false, true] {
                let scenarios: Vec<(usize, usize, usize)> = vec![
                    // (prefix_len, batch_T, expected_flushes_crossed)
                    (w + 2, 8.min(w - 3), 0), // strictly mid-chunk: 0 flushes -> 0 m0 backups!
                    (w + w - 4, 8, 1),        // crosses 1 flush at r = 3
                    (w + w - 1, 8, 1),        // flush on very first speculative token r = 0
                    (w + w - 8, 8, 1),        // flush on very last speculative token r = 7
                ];
                let mut all_scenarios = scenarios;
                if w == 8 {
                    all_scenarios.push((6, 12, 2)); // crosses 2 flushes inside one batch!
                }

                for (prefix, batch_t, exp_flushes) in all_scenarios {
                    let mut base = ChunkBufClear::new(
                        nk,
                        nv,
                        hd,
                        ChunkBufConfig::with_chunk_size(w).with_decayed_ef(decayed_ef),
                    );
                    for t in 0..prefix {
                        base.step_layer_f64(&q[t], &k[t], &v[t], &alpha[t], &beta[t]);
                    }

                    for k_acc in 0..=batch_t {
                        // Reference: sequential execution of prefix + k_acc steps.
                        let mut seq = base.clone();
                        for r in 0..k_acc {
                            let t = prefix + r;
                            seq.step_layer_f64(&q[t], &k[t], &v[t], &alpha[t], &beta[t]);
                        }

                        // Speculative: execute full batch_t then roll back to k_acc.
                        let mut spec = base.clone();
                        let mut trace = spec.begin_speculative();
                        for r in 0..batch_t {
                            let t = prefix + r;
                            spec.step_speculative_f64(&mut trace, &q[t], &k[t], &v[t], &alpha[t], &beta[t]);
                        }
                        assert_eq!(trace.steps_executed(), batch_t);
                        assert_eq!(
                            trace.flushes_crossed(),
                            exp_flushes,
                            "W={w} ef={decayed_ef} prefix={prefix} T={batch_t}: unexpected flush backup count"
                        );
                        spec.try_rollback_speculative(trace, k_acc).unwrap();
                        assert!(
                            spec.state_bit_eq(&seq),
                            "W={w} ef={decayed_ef} prefix={prefix} T={batch_t} k_acc={k_acc}: post-rollback state mismatch"
                        );

                        // Advance 5 more tokens on both states and assert bit-exact readouts & state!
                        for extra in 0..5 {
                            let t = prefix + k_acc + extra;
                            let o_seq = seq.step_layer_f64(&q[t], &k[t], &v[t], &alpha[t], &beta[t]);
                            let o_spec = spec.step_layer_f64(&q[t], &k[t], &v[t], &alpha[t], &beta[t]);
                            assert_eq!(
                                o_spec, o_seq,
                                "W={w} ef={decayed_ef} prefix={prefix} T={batch_t} k_acc={k_acc} extra={extra}: readout drift"
                            );
                        }
                        assert!(spec.state_bit_eq(&seq));
                        assert_eq!(spec.wraps, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn same_cursor_different_flush_policy_rejected_before_mutation() {
        let mut eager = ChunkBufClear::new(1, 1, 4, ChunkBufConfig::with_chunk_size(8));
        let mut deferred = eager.clone();
        let mut et = eager.begin_speculative();
        let mut dt = deferred.begin_speculative();
        let q = [0.5f32; 4];
        for i in 0..8 {
            eager.step_speculative_f32(&mut et, &q, &q, &q, &[0.9], &[0.1]);
            deferred.step_speculative_for_decision(&mut dt, &q, &q, &q, &[0.9], &[0.1], i == 7);
        }
        assert_eq!(eager.tokens, deferred.tokens);
        let empty = deferred.begin_speculative();
        assert!(deferred.try_rollback_speculative(empty, 0).is_err());
        for (state, wrong) in [(&mut eager, &dt), (&mut deferred, &et)] {
            let before = state.clone();
            for accepted in [0, 4, 8] {
                let result = state.try_rollback_speculative(wrong.clone(), accepted);
                assert_eq!(result, Err("ChunkBufClear flush position diverged from trace"));
                assert!(state.state_bit_eq(&before));
            }
        }
        eager.try_rollback_speculative(et, 8).unwrap();
        deferred.try_rollback_speculative(dt, 8).unwrap();
        assert!(eager.state_bit_eq(&deferred));
    }

    #[test]
    fn deferred_terminal_flush_matches_eager_at_every_accepted_prefix() {
        for w in [8, 16, 32] {
            for ef in [false, true] {
                let cfg = ChunkBufConfig::with_chunk_size(w).with_decayed_ef(ef);
                let mut base = ChunkBufClear::new(1, 2, 4, cfg);
                let q = [0.5f32; 4];
                let k = [-0.5, 0.5, -0.5, 0.5];
                let beta = [0.125, 0.75];
                let alpha = |i: usize| [if i % 5 == 0 { 0.0 } else { 0.91 }, 0.95];
                let v = |i: usize| [((i % 17) as f32 - 8.0) * 0.02; 8];
                for i in 0..2 * w - 4 {
                    base.step_layer_f32(&q, &k, &v(i), &alpha(i), &beta);
                }
                for rows in [3, 4, w + 4] {
                    let mut speculative = base.clone();
                    let mut trace = speculative.begin_speculative();
                    let mut eager = base.clone();
                    for i in 0..rows {
                        let got = speculative.step_speculative_for_decision(
                            &mut trace, &q, &k, &v(i), &alpha(i), &beta, i + 1 == rows,
                        );
                        assert_eq!(got, eager.step_layer_f32(&q, &k, &v(i), &alpha(i), &beta));
                    }
                    assert_eq!(trace.flushes_crossed(), usize::from(rows > w));
                    let mut reference = base.clone();
                    for accepted in 0..=rows {
                        let mut resolved = speculative.clone();
                        resolved.try_rollback_speculative(trace.clone(), accepted).unwrap();
                        assert!(resolved.state_bit_eq(&reference), "w={w} ef={ef} rows={rows} accepted={accepted}");
                        let next = reference.step_layer_f32(&q, &k, &v(accepted), &alpha(accepted), &beta);
                        assert_eq!(next, resolved.step_layer_f32(&q, &k, &v(accepted), &alpha(accepted), &beta));
                        assert!(resolved.state_bit_eq(&reference));
                    }
                }
            }
        }
    }

    /// Verifies zero drift over 128 accepted tokens produced via repeated `T = 8` speculative rounds
    /// with varying partial acceptance `k_acc in {1, 2, 3, 5, 7, 8}` across 4 `W = 32` chunk flushes
    /// and exact `alpha_t = 0.0` resets.
    #[test]
    fn chunkbuf_clear_multi_round_speculative_128_steps_zero_drift() {
        let (nk, nv, hd) = (2usize, 4usize, 32usize);
        let total_accepted = 128usize;
        let max_t = 8usize;
        let mut rng = Lcg64(0x128_5BEC);
        let q: Vec<Vec<f64>> = (0..total_accepted + max_t)
            .map(|_| (0..nk).flat_map(|_| rng.unit_vec(hd)).collect())
            .collect();
        let k: Vec<Vec<f64>> = (0..total_accepted + max_t)
            .map(|_| (0..nk).flat_map(|_| rng.unit_vec(hd)).collect())
            .collect();
        let v: Vec<Vec<f64>> = (0..total_accepted + max_t)
            .map(|_| (0..nv * hd).map(|_| rng.next_sym() * 0.4).collect())
            .collect();
        let alpha: Vec<Vec<f64>> = (0..total_accepted + max_t)
            .map(|t| {
                (0..nv)
                    .map(|h| if (t + h) % 29 == 5 { 0.0 } else if (t + h) % 13 == 2 { 0.003 } else { 0.996 })
                    .collect()
            })
            .collect();
        let beta: Vec<Vec<f64>> = (0..total_accepted + max_t)
            .map(|t| (0..nv).map(|h| 0.1 + 0.8 * (((t * 19 + h * 7) % 100) as f64 / 100.0)).collect())
            .collect();

        let cfg = ChunkBufConfig::with_chunk_size(32).with_decayed_ef(true);
        let mut seq = ChunkBufClear::new(nk, nv, hd, cfg);
        let mut seq_outs = Vec::with_capacity(total_accepted);
        for t in 0..total_accepted {
            seq_outs.push(seq.step_layer_f64(&q[t], &k[t], &v[t], &alpha[t], &beta[t]));
        }

        let pattern = [1usize, 5, 3, 8, 2, 7, 4, 6];
        let mut spec = ChunkBufClear::new(nk, nv, hd, cfg);
        let mut spec_outs = Vec::with_capacity(total_accepted);
        let mut pos = 0usize;
        let mut round = 0usize;
        while pos < total_accepted {
            let batch_t = max_t.min(total_accepted - pos);
            let k_acc = pattern[round % pattern.len()].min(batch_t);
            let mut trace = spec.begin_speculative();
            let mut round_outs = Vec::with_capacity(batch_t);
            for r in 0..batch_t {
                // Deliberately perturb rejected suffix inputs (r >= k_acc) to prove zero ghost leakage!
                let idx = if r < k_acc { pos + r } else { (pos + r + 3) % (total_accepted + max_t) };
                round_outs.push(spec.step_speculative_f64(
                    &mut trace,
                    &q[idx],
                    &k[idx],
                    &v[idx],
                    &alpha[idx],
                    &beta[idx],
                ));
            }
            spec.try_rollback_speculative(trace, k_acc).unwrap();
            spec_outs.extend(round_outs.into_iter().take(k_acc));
            pos += k_acc;
            round += 1;
        }

        assert_eq!(spec_outs, seq_outs, "multi-round speculative readouts drifted from sequential!");
        assert!(spec.state_bit_eq(&seq), "multi-round speculative final state drifted from sequential!");
        assert_eq!(spec.flushes, 4);
        assert_eq!(spec.wraps, 0);
    }

    /// Verifies tiled GDN value-head pairing (`kh = h % nk`, NOT grouped `h / gqa`) across
    /// `ChunkBufClear`, `model::gated_delta`, and 3PC `gdn_mixer_chunkbuf_r` vs `gdn_mixer_r`,
    /// AND verifies `gdn_v_grouped = true` `ssm_out` head reordering on `ratio = 3` (27B) vs
    /// exact no-op on `ratio = 1` (2B).
    #[test]
    fn gdn_tiled_head_pairing_and_v_grouped_ssm_out_reorder() {
        // 1. Direct tiled pairing check on real 27B head counts (nk = 16, nv = 48, hd = 128).
        let (nk, nv, hd, t) = (model::NK, model::NV, model::HD, 3usize);
        let gqa = nv / nk;
        assert_eq!(gqa, 3);
        let mut rng = Lcg64(0x711E_D27B);
        let q: Vec<Vec<Vec<f64>>> = (0..nk).map(|_| (0..t).map(|_| rng.unit_vec(hd)).collect()).collect();
        let k: Vec<Vec<Vec<f64>>> = (0..nk).map(|_| (0..t).map(|_| rng.unit_vec(hd)).collect()).collect();
        let v: Vec<Vec<Vec<f64>>> = (0..nv).map(|_| (0..t).map(|_| (0..hd).map(|_| rng.next_sym() * 0.4).collect()).collect()).collect();
        let alpha: Vec<Vec<f64>> = (0..nv).map(|h| (0..t).map(|r| 0.8 + 0.15 * (((h + r) % 5) as f64 / 4.0)).collect()).collect();
        let beta: Vec<Vec<f64>> = (0..nv).map(|h| (0..t).map(|r| 0.2 + 0.6 * (((h * 3 + r) % 7) as f64 / 6.0)).collect()).collect();

        let mut cb = ChunkBufClear::new(nk, nv, hd, ChunkBufConfig::with_chunk_size(8));
        let mut q_flat = vec![0f32; t * nk * hd];
        let mut k_flat = vec![0f32; t * nk * hd];
        let mut v_flat = vec![0f32; t * nv * hd];
        let mut b_flat = vec![0f32; t * nv];
        let mut g_flat = vec![0f32; t * nv];
        let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
        let mut cb_outs = Vec::with_capacity(t);
        for r in 0..t {
            let mut qr = Vec::with_capacity(nk * hd);
            let mut kr = Vec::with_capacity(nk * hd);
            let mut vr = Vec::with_capacity(nv * hd);
            let mut ar = Vec::with_capacity(nv);
            let mut br = Vec::with_capacity(nv);
            for kh in 0..nk {
                for i in 0..hd {
                    qr.push(q[kh][r][i]);
                    kr.push(k[kh][r][i]);
                    q_flat[r * nk * hd + kh * hd + i] = (q[kh][r][i] * inv_sqrt_hd) as f32;
                    k_flat[r * nk * hd + kh * hd + i] = k[kh][r][i] as f32;
                }
            }
            for h in 0..nv {
                for i in 0..hd {
                    vr.push(v[h][r][i]);
                    v_flat[r * nv * hd + h * hd + i] = v[h][r][i] as f32;
                }
                ar.push(alpha[h][r]);
                br.push(beta[h][r]);
                b_flat[r * nv + h] = beta[h][r] as f32;
                g_flat[r * nv + h] = alpha[h][r].ln() as f32;
            }
            cb_outs.push(cb.step_layer_f64(&qr, &kr, &vr, &ar, &br));
        }

        let gd = model::gated_delta(&q_flat, &k_flat, &v_flat, &b_flat, &g_flat, t);
        let mut wrong_cos_min = 1.0f64;
        let mut wrong_rel_l2_min = f64::INFINITY;
        for h in 0..nv {
            let (tiled_ref, _) = exact_gdn_head_f64(&q[h % nk], &k[h % nk], &v[h], &alpha[h], &beta[h], hd);
            let (grouped_wrong, _) = exact_gdn_head_f64(&q[h / gqa], &k[h / gqa], &v[h], &alpha[h], &beta[h], hd);
            let cb_last = &cb_outs[t - 1][h * hd..(h + 1) * hd];
            let gd_last: Vec<f64> = gd[(t - 1) * nv * hd + h * hd..(t - 1) * nv * hd + (h + 1) * hd]
                .iter()
                .map(|&x| x as f64 * (hd as f64).sqrt())
                .collect();
            assert!(cos_f64(cb_last, &tiled_ref[t - 1]) > 0.9999, "ChunkBufClear head {h} must match tiled h%nk");
            assert!(cos_f64(&gd_last, &tiled_ref[t - 1]) > 0.9999, "model::gated_delta head {h} must match tiled h%nk");
            if h % nk != h / gqa {
                wrong_cos_min = wrong_cos_min.min(cos_f64(cb_last, &grouped_wrong[t - 1]));
                wrong_rel_l2_min = wrong_rel_l2_min.min(rel_l2_f64(cb_last, &grouped_wrong[t - 1]));
            }
        }
        assert!(
            wrong_cos_min < 0.0 && wrong_rel_l2_min > 0.05,
            "tiled h%nk and grouped h/gqa must clearly diverge: wrong_cos_min={wrong_cos_min:.4} wrong_rel_l2_min={wrong_rel_l2_min:.4}"
        );

        // 2. Verify `reorder_gdn_v_for_ssm_out` and `BonsaiConfig::gdn_ssm_out_src_head` on 27B vs 2B.
        let c27 = BonsaiConfig::bonsai_27b();
        assert!(c27.gdn_v_grouped);
        assert_eq!(c27.gdn_key_head(17), 1);
        assert_eq!(c27.gdn_ssm_out_src_head(0), 0);
        assert_eq!(c27.gdn_ssm_out_src_head(1), 16);
        assert_eq!(c27.gdn_ssm_out_src_head(2), 32);
        assert_eq!(c27.gdn_ssm_out_src_head(3), 1);
        assert_eq!(c27.gdn_ssm_out_src_head(4), 17);
        assert_eq!(c27.gdn_ssm_out_src_head(5), 33);

        let c2b = BonsaiConfig::bonsai_2b();
        assert!(!c2b.gdn_v_grouped);
        for h in 0..c2b.linear_num_value_heads {
            assert_eq!(c2b.gdn_key_head(h), h);
            assert_eq!(c2b.gdn_ssm_out_src_head(h), h);
        }
        let sample_2b: Vec<f32> = (0..16 * 128).map(|i| i as f32).collect();
        assert_eq!(
            model::reorder_gdn_v_for_ssm_out(&sample_2b, 1, 16, 16, 128, true),
            sample_2b,
            "ratio == 1 (2B) must be an exact no-op even if gdn_v_grouped is true"
        );

        // 3. Full 3PC GDN mixer (`gdn_mixer_chunkbuf_r` vs `gdn_mixer_r`) with ratio = 3 & gdn_v_grouped = true vs false.
        let mut cfg_grouped = BonsaiConfig::tiny_test();
        cfg_grouped.linear_num_key_heads = 2;
        cfg_grouped.linear_num_value_heads = 6; // 3:1 GDN ratio like 27B
        cfg_grouped.linear_head_dim = 128;
        cfg_grouped.gdn_v_grouped = true;
        let mut cfg_tiled = cfg_grouped.clone();
        cfg_tiled.gdn_v_grouped = false;

        let d = cfg_grouped.hidden_size;
        let seq_t = 3usize;
        let mut st = Stream::new(&[0x55u8; 32], "gdn/vgrouped/x", 0);
        let x_i128: Vec<i128> = (0..seq_t * d)
            .map(|_| (st.below(1 << 22) as i128) - (1 << 21))
            .collect();

        let run_pair = |cfg: BonsaiConfig, x_vals: Vec<i128>| {
            run_three(move |mut p| {
                let (plan, pr) = synth_gdn_plan_and_planr(&cfg, 0);
                let x_aw = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_vals));
                let mut cb = ChunkBufRns::<ZmExt2>::for_config_with(&cfg, ChunkBufConfig::with_chunk_size(8));
                let mut past = GdnPast::<ZmExt2>::for_config(&cfg);
                let y_cb = gdn_mixer_chunkbuf_r(&mut p, &plan, &pr, &x_aw, &mut cb, false);
                let y_past = gdn_mixer_r(&mut p, &plan, &pr, &x_aw, &mut past, false);
                p.flush();
                (open_zm(&mut p, &y_cb), open_zm(&mut p, &y_past))
            })
        };
        let res_g = run_pair(cfg_grouped, x_i128.clone());
        let res_t = run_pair(cfg_tiled, x_i128.clone());
        let g_cb: Vec<f64> = res_g[0].0.as_ref().unwrap().iter().map(|&v| v as f64).collect();
        let g_past: Vec<f64> = res_g[0].1.as_ref().unwrap().iter().map(|&v| v as f64).collect();
        let t_cb: Vec<f64> = res_t[0].0.as_ref().unwrap().iter().map(|&v| v as f64).collect();
        let attn_g: Vec<f64> = g_cb.iter().zip(&x_i128).map(|(&y, &x)| y - x as f64).collect();
        let attn_t: Vec<f64> = t_cb.iter().zip(&x_i128).map(|(&y, &x)| y - x as f64).collect();
        assert!(
            cos_f64(&g_cb, &g_past) > 0.999,
            "3PC ChunkBuf and GdnPast must agree with gdn_v_grouped=true & ratio=3: cos={}",
            cos_f64(&g_cb, &g_past)
        );
        assert_ne!(
            res_g[0].0, res_t[0].0,
            "gdn_v_grouped=true must reorder ssm_out inputs when ratio=3"
        );
        assert!(
            cos_f64(&attn_g, &attn_t) < 0.99,
            "gdn_v_grouped=true vs false must produce distinct ssm_out outputs: cos={}",
            cos_f64(&attn_g, &attn_t)
        );
    }

    fn synth_gdn_clear_layer(cfg: &BonsaiConfig, seed: u64) -> model::Layer0<PackedTernary> {
        let (d, inter, nv, hd, val_dim, qkv_dim, conv_k) = (
            cfg.hidden_size,
            cfg.intermediate_size,
            cfg.linear_num_value_heads,
            cfg.linear_head_dim,
            cfg.val_dim(),
            cfg.qkv_dim(),
            cfg.linear_conv_kernel_dim,
        );
        let mut st = Stream::new(&[seed as u8 + 11; 32], "synth/clear_gdn", seed);
        let mut next_f = |scale: f32| -> f32 { ((st.below(1001) as f32) / 500.0 - 1.0) * scale };
        let gate = synth_packed(seed + 4, inter, d, 0.03);
        let mut up = synth_packed(seed + 5, inter, d, 0.03);
        up.signs = gate.signs.clone();
        model::Layer0 {
            ln_in: vec![1.0; d],
            ln_post: vec![1.0; d],
            qkv: synth_packed(seed + 1, qkv_dim, d, 0.03),
            z: synth_packed(seed + 2, val_dim, d, 0.03),
            a: model::Dense { w: (0..nv * d).map(|_| next_f(0.05)).collect(), rows: nv, cols: d },
            b: model::Dense { w: (0..nv * d).map(|_| next_f(0.05)).collect(), rows: nv, cols: d },
            conv: (0..qkv_dim * conv_k).map(|j| if j % conv_k == conv_k - 1 { 0.5 } else { next_f(0.1) }).collect(),
            a_log: (0..nv).map(|h| -1.0 + 0.1 * h as f32).collect(),
            dt_bias: vec![-0.25; nv],
            norm_w: vec![1.0; hd],
            out: synth_packed(seed + 3, d, val_dim, 0.03),
            gate,
            up,
            down: synth_packed(seed + 6, d, inter, 0.03),
            gdn_v_grouped: cfg.gdn_v_grouped,
        }
    }

    fn synth_attn_clear_block(cfg: &BonsaiConfig, seed: u64) -> (model::AttnRef<PackedTernary>, model::Mlp<PackedTernary>) {
        let (d, inter, ahd) = (cfg.hidden_size, cfg.intermediate_size, cfg.head_dim);
        let attn = model::AttnRef {
            ln_in: vec![1.0; d],
            q: synth_packed(seed + 1, cfg.attn_q_rows(), d, 0.03),
            k: synth_packed(seed + 2, cfg.attn_kv_dim(), d, 0.03),
            v: synth_packed(seed + 3, cfg.attn_kv_dim(), d, 0.03),
            o: synth_packed(seed + 4, d, cfg.attn_o_dim(), 0.03),
            q_norm: vec![1.0; ahd],
            k_norm: vec![1.0; ahd],
        };
        let gate = synth_packed(seed + 5, inter, d, 0.03);
        let mut up = synth_packed(seed + 6, inter, d, 0.03);
        up.signs = gate.signs.clone();
        let mlp = model::Mlp {
            ln_post: vec![1.0; d],
            gate,
            up,
            down: synth_packed(seed + 7, d, inter, 0.03),
        };
        (attn, mlp)
    }

    /// Proves unified [`BonsaiTrunk`] delivers:
    /// 1. Bit-exact layer-0 parity with [`model::reference_forward_cfg`];
    /// 2. Bit-exact chunked [`TrunkCache`] parity (`[3, 2, 1]`) vs one-pass [`BonsaiTrunk::forward_full`]
    ///    across all 4 hybrid layers (3 GDN + 1 full GQA) and final logits;
    /// 3. Full [`ClearProjectionBackend`] coverage across every trunk + MTP + LM-head [`ProjKind`];
    /// 4. Fused [`fast_lm_head`] quantized argmax/top-K parity with full FP32 `forward_full`;
    /// 5. Exact 24-layer `2B` (`H_512`) and 64-layer `27B` (`H_1024`) schedule geometry.
    #[test]
    fn unified_bonsai_trunk_chunked_bit_exact_backend_seam_mtp_and_fast_lm_head() {
        struct RecordingClearBackend {
            inner: LocalClearMatmul,
            seen: BTreeSet<ProjKind>,
        }
        impl ClearProjectionBackend for RecordingClearBackend {
            fn project_clear(&mut self, desc: ProjDescriptor, proj: &dyn model::DynProj, x: &[f32], t: usize) -> Vec<f32> {
                self.seen.insert(desc.kind);
                self.inner.project_clear(desc, proj, x, t)
            }
        }

        let cfg = BonsaiConfig::tiny_test();
        let d = cfg.hidden_size;
        let mut layers = Vec::with_capacity(cfg.num_layers);
        for i in 0..cfg.num_layers {
            if cfg.is_full_attention(i) {
                let (a, f) = synth_attn_clear_block(&cfg, 200 + i as u64 * 20);
                layers.push(trunk::Block::Attn(a, f));
            } else {
                layers.push(trunk::Block::Gdn(synth_gdn_clear_layer(&cfg, 100 + i as u64 * 20)));
            }
        }
        let mtp_cfg = cfg.mtp.clone().unwrap();
        let mtp = MtpLayer {
            cfg: cfg.clone(),
            mtp_cfg: mtp_cfg.clone(),
            enorm: vec![1.0; d],
            hnorm: vec![1.0; d],
            eh_proj: synth_packed(700, d, 2 * d, 0.03),
            attn: synth_attn_layer(&cfg, mtp_cfg.layer_index),
            mlp_ln_post: vec![1.0; d],
            mlp_gate: synth_packed(701, cfg.intermediate_size, d, 0.03),
            mlp_up: synth_packed(702, cfg.intermediate_size, d, 0.03),
            mlp_down: synth_packed(703, d, cfg.intermediate_size, 0.03),
            shared_head_norm: vec![1.0; d],
        };
        let lm_head = synth_packed(900, cfg.vocab_size, d, 0.05);
        let model = BonsaiTrunk::from_parts(cfg.clone(), layers, vec![1.0; d], lm_head, Some(mtp));
        assert!(model.packed_bytes() > 0);

        let t = 6usize;
        let x0: Vec<f32> = (0..t * d)
            .map(|i| (((i * 2654435761usize) % 997) as f32 / 498.5 - 1.0) * 0.5)
            .collect();

        // 1. One-pass full forward matches `reference_forward_cfg` bit-for-bit on layer 0!
        let full = model.forward_full(&x0, t);
        let trunk::Block::Gdn(ref l0) = model.layers[0] else { panic!("layer 0 must be GDN") };
        let r0 = model::reference_forward_cfg(&cfg, l0, &x0, t);
        assert_eq!(full.residuals[0], r0.y, "BonsaiTrunk layer 0 must match reference_forward_cfg bit-for-bit");

        // 2. Chunked execution `[3, 2, 1]` through `TrunkCache` + `RecordingClearBackend` matches one-pass bit-for-bit!
        let mut cache = TrunkCache::new(&model);
        let mut rec = RecordingClearBackend { inner: LocalClearMatmul, seen: BTreeSet::new() };
        let mut chunk_res: Vec<Vec<f32>> = vec![Vec::new(); cfg.num_layers];
        let mut last_hidden = Vec::new();
        let mut last_logits = Vec::new();
        for (s, e) in [(0, 3), (3, 5), (5, 6)] {
            let logits_from = if e == t { e - s - 1 } else { e - s };
            let out = model.forward_chunk_with_backend(
                &mut cache,
                &x0[s * d..e * d],
                e - s,
                logits_from,
                true,
                None,
                &mut rec,
            );
            for (acc, y) in chunk_res.iter_mut().zip(out.residuals) {
                acc.extend(y);
            }
            if e == t {
                last_hidden = out.hidden;
                last_logits = out.logits;
            }
        }
        assert_eq!(cache.pos, t);
        for i in 0..cfg.num_layers {
            assert_eq!(chunk_res[i], full.residuals[i], "layer {i}: chunked BonsaiTrunk diverged from one-pass");
        }
        assert_eq!(last_logits, full.logits_last, "chunked logits diverged from one-pass");

        // 3. MTP forward routes `MtpEh` + MLP + `LmHead` through the same `ClearProjectionBackend`!
        let (mtp_h, mtp_logits) = model
            .forward_mtp_with_backend(&x0[..d], &last_hidden, 1, &mut rec)
            .expect("MTP head present");
        assert_eq!(mtp_h.len(), d);
        assert_eq!(mtp_logits.len(), cfg.vocab_size);
        let expected_kinds: BTreeSet<ProjKind> = [
            ProjKind::GdnQkv,
            ProjKind::GdnZ,
            ProjKind::GdnOut,
            ProjKind::AttnQ,
            ProjKind::AttnK,
            ProjKind::AttnV,
            ProjKind::AttnO,
            ProjKind::MlpGate,
            ProjKind::MlpUp,
            ProjKind::MlpDown,
            ProjKind::MtpEh,
            ProjKind::LmHead,
        ]
        .into_iter()
        .collect();
        assert_eq!(rec.seen, expected_kinds, "every Bonsai projection kind must flow through ClearProjectionBackend");

        // 4. Fused zero-alloc `fast_lm_head` quantized argmax/top-K parity against exact FP32 logits.
        let (fp_best, fp_margin) = trunk::argmax_margin(&full.logits_last);
        let (q_best, q_val) = model.lm_head_argmax_quantized(&last_hidden, 10);
        let q_topk = model.lm_head_topk_quantized(&last_hidden, 10, 4);
        assert_eq!(q_topk.len(), 4);
        assert_eq!(q_topk[0].0, q_best);
        assert!((q_topk[0].1 - q_val).abs() < 1e-6);
        if fp_margin > 0.05 {
            assert_eq!(q_best, fp_best, "10-bit quantized fast_lm_head argmax must match FP32 winner");
        }

        // 5. Verify 24L 2B (H_512 + blk.24 MTP) and 64L 27B (H_1024 + blk.64 MTP) schedule invariants.
        for (cfg_full, exp_layers, exp_gdn, exp_attn, exp_mtp_idx) in [
            (BonsaiConfig::bonsai_2b_with_mtp(), 24usize, 18usize, 6usize, 24usize),
            (BonsaiConfig::bonsai_27b(), 64usize, 48usize, 16usize, 64usize),
        ] {
            assert_eq!(cfg_full.num_layers, exp_layers);
            assert_eq!(cfg_full.num_gdn_layers(), exp_gdn);
            assert_eq!(cfg_full.num_full_attention_layers(), exp_attn);
            assert_eq!(cfg_full.mtp.as_ref().unwrap().layer_index, exp_mtp_idx);
        }
    }
}
