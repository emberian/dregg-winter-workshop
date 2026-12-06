//! `blk.64` Multi-Token Prediction (MTP) speculative draft head for Ternary Bonsai 2.5 27B.
//!
//! Architecture (matching `Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf` / Qwen3.5 MTP):
//! 1. Given the trunk's final hidden state `h` (`t x D`) and the next-token embedding `e` (`t x D`):
//!    - `e_norm = RMSNorm(e, enorm)` (`t x D`)
//!    - `h_norm = RMSNorm(h, hnorm)` (`t x D`)
//! 2. Concatenate row-wise `[e_norm || h_norm]` (`t x 2*D`) and fuse via `eh_proj` (`2*D -> D`, routed through
//!    [`ProjectionBackend`] with [`ProjKind::MtpEh`]).
//! 3. Pass the fused state through one full-attention (`blk.64`) + SwiGLU decoder layer (routing `AttnQ`, `AttnK`,
//!    `AttnV`, `AttnO`, `MlpGate`, `MlpUp`, `MlpDown` through [`ProjectionBackend`]).
//! 4. Apply `shared_head_norm` and the shared `lm_head` ([`ProjKind::LmHead`]) to produce draft logits / argmax.

use crate::argmax::{argmax_index, CmpTables};
use crate::attn_rns::{run_attn_mixer_with_backend, AttnLayer, KvCache2};
use crate::backend::{ClearProjectionBackend, LocalClearMatmul, LocalShareMatmul, ProjectionBackend};
use crate::config::{BonsaiConfig, MtpConfig, ProjDescriptor, ProjKind};
use crate::layer::{RsqrtSite, FN, FQ, FX};
use crate::layer_rns::{mlp_with_backend_eps, rmsnorm_r_eps, tv, MlpR, NormSite, ProjR};
use crate::model::{rmsnorm, silu, PackedTernary, Proj};
use crate::model_rns::HeadR;
use dark_3pc_core::mpc::ring::{Aw, ZmExt2};
use dark_3pc_core::mpc::Party;

/// Cleartext `blk.64` MTP layer weights.
pub struct MtpLayer<P = PackedTernary> {
    pub cfg: BonsaiConfig,
    pub mtp_cfg: MtpConfig,
    pub enorm: Vec<f32>,
    pub hnorm: Vec<f32>,
    pub eh_proj: P,
    pub attn: AttnLayer,
    pub mlp_ln_post: Vec<f32>,
    pub mlp_gate: P,
    pub mlp_up: P,
    pub mlp_down: P,
    pub shared_head_norm: Vec<f32>,
}

/// Cleartext MTP forward step (routing `eh_proj`, `mlp_gate`, `mlp_up`, `mlp_down`, `lm_head` through `backend`):
/// returns `(mtp_hidden, logits_last)`.
pub fn run_mtp_clear<P: Proj, B: ClearProjectionBackend>(
    mtp: &MtpLayer<P>,
    lm_head: &P,
    embed_next: &[f32],
    hidden_prev: &[f32],
    t: usize,
    backend: &mut B,
) -> (Vec<f32>, Vec<f32>) {
    let d = mtp.cfg.hidden_size;
    let hb = mtp.mtp_cfg.hadamard_block;
    assert_eq!(embed_next.len(), t * d);
    assert_eq!(hidden_prev.len(), t * d);

    let en = rmsnorm(embed_next, &mtp.enorm, d);
    let hn = rmsnorm(hidden_prev, &mtp.hnorm, d);
    let mut eh_in = Vec::with_capacity(t * 2 * d);
    for r in 0..t {
        eh_in.extend_from_slice(&en[r * d..(r + 1) * d]);
        eh_in.extend_from_slice(&hn[r * d..(r + 1) * d]);
    }
    let eh_desc = ProjDescriptor {
        layer: mtp.mtp_cfg.layer_index,
        kind: ProjKind::MtpEh,
        in_dim: 2 * d,
        out_dim: d,
        hadamard_block: hb,
        in_frac: FN,
        out_frac: FX,
        out_vb: 47,
        out_shift: 0,
    };
    let fused = backend.project_clear(eh_desc, &mtp.eh_proj, &eh_in, t);

    // Full attention mixer on `blk.64`
    let attn_out = crate::attn_rns::attn_reference(&mtp.attn, &fused, t);
    let h1: Vec<f32> = attn_out.h1.iter().map(|&v| v as f32).collect();

    // SwiGLU MLP on `blk.64`
    let xn2 = rmsnorm(&h1, &mtp.mlp_ln_post, d);
    let f_desc = |kind: ProjKind, in_dim: usize, out_dim: usize| ProjDescriptor {
        layer: mtp.mtp_cfg.layer_index,
        kind,
        in_dim,
        out_dim,
        hadamard_block: hb,
        in_frac: FN,
        out_frac: FX,
        out_vb: 47,
        out_shift: 0,
    };
    let gt = backend.project_clear(f_desc(ProjKind::MlpGate, d, mtp.cfg.intermediate_size), &mtp.mlp_gate, &xn2, t);
    let up = backend.project_clear(f_desc(ProjKind::MlpUp, d, mtp.cfg.intermediate_size), &mtp.mlp_up, &xn2, t);
    let act: Vec<f32> = gt.iter().zip(&up).map(|(&g, &u)| (silu(g as f64) * u as f64) as f32).collect();
    let dn = backend.project_clear(f_desc(ProjKind::MlpDown, mtp.cfg.intermediate_size, d), &mtp.mlp_down, &act, t);
    let hidden: Vec<f32> = h1.iter().zip(&dn).map(|(&a, &b)| a + b).collect();

    // Final shared head norm + LM head on last token
    let last = &hidden[(t - 1) * d..t * d];
    let last_norm = rmsnorm(last, &mtp.shared_head_norm, d);
    let lm_desc = ProjDescriptor {
        layer: usize::MAX,
        kind: ProjKind::LmHead,
        in_dim: d,
        out_dim: mtp.cfg.vocab_size,
        hadamard_block: mtp.cfg.hadamard_block,
        in_frac: FN,
        out_frac: FX,
        out_vb: 47,
        out_shift: 0,
    };
    let logits = backend.project_clear(lm_desc, lm_head, &last_norm, 1);
    (hidden, logits)
}

/// Convenience cleartext MTP forward using [`LocalClearMatmul`].
pub fn run_mtp_clear_local<P: Proj>(
    mtp: &MtpLayer<P>,
    lm_head: &P,
    embed_next: &[f32],
    hidden_prev: &[f32],
    t: usize,
) -> (Vec<f32>, Vec<f32>) {
    run_mtp_clear(mtp, lm_head, embed_next, hidden_prev, t, &mut LocalClearMatmul)
}

/// 3PC (`ZmExt2`) `blk.64` MTP layer weights.
pub struct MtpLayerR {
    pub cfg: BonsaiConfig,
    pub mtp_cfg: MtpConfig,
    pub enorm: Vec<i128>,
    pub hnorm: Vec<i128>,
    pub rs_enorm: RsqrtSite,
    pub rs_hnorm: RsqrtSite,
    pub site_enorm: NormSite,
    pub site_hnorm: NormSite,
    /// Fusion projection `[enorm(embed) || hnorm(hidden)] -> D`.
    pub eh_proj: ProjR,
    /// Declared value bits of `eh_proj` output before shifting down to `2^FX`.
    pub eh_vb: u32,
    pub attn: AttnLayer,
    pub mlp: MlpR,
    pub shared_head_norm: Vec<i128>,
    pub rs_head: RsqrtSite,
    pub site_head: NormSite,
}

/// 3PC (`ZmExt2`) `blk.64` MTP step routing **every** projection (`MtpEh`, `AttnQ`, `AttnK`, `AttnV`, `AttnO`,
/// `MlpGate`, `MlpUp`, `MlpDown`, `LmHead`) through `backend`.
///
/// Returns `(draft_token_idx, mtp_hidden_state)` (both authenticated `Aw<ZmExt2>`, unopened).
#[allow(clippy::too_many_arguments)]
pub fn run_mtp_with_backend<B: ProjectionBackend<ZmExt2> + ?Sized>(
    p: &mut Party,
    mtp: &MtpLayerR,
    head: &HeadR,
    cache: &mut KvCache2,
    tabs: &CmpTables,
    embed_next: &Aw<ZmExt2>,
    hidden_prev: &Aw<ZmExt2>,
    backend: &mut B,
) -> (Aw<ZmExt2>, Aw<ZmExt2>) {
    let d = mtp.cfg.hidden_size;
    let t = embed_next.len() / d;
    assert!(t >= 1 && embed_next.len() == t * d && hidden_prev.len() == t * d);
    let frot = mtp.mtp_cfg.hadamard_block.trailing_zeros() / 2;
    let f_eh_raw = FN + frot + FQ;

    // 1. RMSNorm on embed_next and hidden_prev, then concatenate row-wise `[enorm || hnorm]` (`t x 2D`).
    p.stage("mtp_enorm_hnorm");
    let eps = mtp.cfg.rms_norm_eps;
    let en = rmsnorm_r_eps(p, &mtp.rs_enorm, &mtp.site_enorm, embed_next, &mtp.enorm, eps); // 2^FN
    let hn = rmsnorm_r_eps(p, &mtp.rs_hnorm, &mtp.site_hnorm, hidden_prev, &mtp.hnorm, eps); // 2^FN
    let mut eh_in = Aw::<ZmExt2>::default();
    for r in 0..t {
        eh_in.extend(&en.range(r * d..(r + 1) * d));
        eh_in.extend(&hn.range(r * d..(r + 1) * d));
    }

    // 2. Fusion projection `eh_proj` (`2D -> D`) through `ProjectionBackend` (`ProjKind::MtpEh`).
    p.stage("mtp_eh_proj");
    let eh_desc = ProjDescriptor {
        layer: mtp.mtp_cfg.layer_index,
        kind: ProjKind::MtpEh,
        in_dim: 2 * d,
        out_dim: d,
        hadamard_block: mtp.mtp_cfg.hadamard_block,
        in_frac: FN,
        out_frac: FX,
        out_vb: mtp.eh_vb,
        out_shift: f_eh_raw - FX,
    };
    let fused = backend.project(p, eh_desc, &mtp.eh_proj, &eh_in, t); // 2^FX

    // 3. Full attention (`blk.64`) + SwiGLU MLP through `ProjectionBackend`.
    let pos0 = cache.len();
    let h1 = run_attn_mixer_with_backend(p, &mtp.attn, &fused, cache, pos0, None, backend);
    let hidden = mlp_with_backend_eps(p, &mtp.mlp, &h1, t, eps, false, backend);

    // 4. Shared head norm + LM head (`ProjKind::LmHead`) + greedy argmax on the last position.
    p.stage("mtp_head");
    let last = hidden.range((t - 1) * d..t * d);
    let xn = rmsnorm_r_eps(p, &mtp.rs_head, &mtp.site_head, &last, &mtp.shared_head_norm, eps); // 2^FN
    let frot_head = mtp.cfg.hadamard_frot();
    let f_lm_raw = FN + frot_head + FQ;
    let lm_desc = ProjDescriptor {
        layer: usize::MAX,
        kind: ProjKind::LmHead,
        in_dim: d,
        out_dim: head.lm.n,
        hadamard_block: mtp.cfg.hadamard_block,
        in_frac: FN,
        out_frac: f_lm_raw,
        out_vb: head.logit_vb,
        out_shift: 0,
    };
    let logits = backend.project(p, lm_desc, &head.lm, &xn, 1);
    let lz = tv(p, &logits, head.logit_vb, head.logit_shift);
    p.stage("mtp_argmax");
    let idx = argmax_index(p, tabs, &lz);
    p.stage("mtp_done");
    (idx, hidden)
}

/// Default local-matmul wrapper around [`run_mtp_with_backend`].
pub fn run_mtp_r(
    p: &mut Party,
    mtp: &MtpLayerR,
    head: &HeadR,
    cache: &mut KvCache2,
    tabs: &CmpTables,
    embed_next: &Aw<ZmExt2>,
    hidden_prev: &Aw<ZmExt2>,
) -> (Aw<ZmExt2>, Aw<ZmExt2>) {
    run_mtp_with_backend(p, mtp, head, cache, tabs, embed_next, hidden_prev, &mut LocalShareMatmul)
}
