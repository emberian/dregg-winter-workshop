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

use crate::argmax::CmpTables;
use crate::attn_rns::{run_attn_mixer_with_backend, AttnLayer, KvCache2};
use crate::backend::{ClearProjectionBackend, LocalClearMatmul, LocalShareMatmul, ProjectionBackend};
use crate::config::{BonsaiConfig, MtpConfig, ProjDescriptor, ProjKind};
use crate::layer::{RsqrtSite, FN, FQ, FX};
use crate::layer_rns::{mlp_with_backend_eps, rmsnorm_r_eps, MlpR, NormSite, ProjR};
use crate::model::{PackedTernary, Proj};
use crate::model_rns::HeadR;
use crate::trunk::{
    clear_proj_desc, head_rmsnorm_lm_argmax_with_backend, rmsnorm_eps, swiglu_mlp_clear_cfg,
};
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
pub fn run_mtp_clear<P: Proj, B: ClearProjectionBackend + ?Sized>(
    mtp: &MtpLayer<P>,
    lm_head: &P,
    embed_next: &[f32],
    hidden_prev: &[f32],
    t: usize,
    backend: &mut B,
) -> (Vec<f32>, Vec<f32>) {
    let d = mtp.cfg.hidden_size;
    let hb = mtp.mtp_cfg.hadamard_block;
    let eps = mtp.cfg.rms_norm_eps;
    assert_eq!(embed_next.len(), t * d);
    assert_eq!(hidden_prev.len(), t * d);

    let en = rmsnorm_eps(embed_next, &mtp.enorm, d, eps);
    let hn = rmsnorm_eps(hidden_prev, &mtp.hnorm, d, eps);
    let mut eh_in = Vec::with_capacity(t * 2 * d);
    for r in 0..t {
        eh_in.extend_from_slice(&en[r * d..(r + 1) * d]);
        eh_in.extend_from_slice(&hn[r * d..(r + 1) * d]);
    }
    let eh_desc = clear_proj_desc(mtp.mtp_cfg.layer_index, ProjKind::MtpEh, 2 * d, d, hb);
    let fused = backend.project_clear_rotated(eh_desc, &mtp.eh_proj, &eh_in, t);

    // Full attention mixer on MTP block
    let attn_out = crate::attn_rns::attn_reference(&mtp.attn, &fused, t);
    let h1: Vec<f32> = attn_out.h1.iter().map(|&v| v as f32).collect();

    // SwiGLU MLP on MTP block (canonical trunk helper)
    let hidden = swiglu_mlp_clear_cfg(
        mtp.mtp_cfg.layer_index,
        &mtp.cfg,
        &mtp.mlp_ln_post,
        &mtp.mlp_gate,
        &mtp.mlp_up,
        &mtp.mlp_down,
        &h1,
        t,
        backend,
        &mut None,
    );

    // Final shared head norm + LM head on last token
    let last = &hidden[(t - 1) * d..t * d];
    let last_norm = rmsnorm_eps(last, &mtp.shared_head_norm, d, eps);
    let lm_desc = clear_proj_desc(
        usize::MAX,
        ProjKind::LmHead,
        d,
        lm_head.rows(),
        mtp.cfg.hadamard_block,
    );
    let logits = backend.project_clear_rotated(lm_desc, lm_head, &last_norm, 1);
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
    let last = hidden.range((t - 1) * d..t * d);
    let idx = head_rmsnorm_lm_argmax_with_backend(
        p,
        &mtp.cfg,
        &mtp.rs_head,
        &mtp.site_head,
        &mtp.shared_head_norm,
        &head.lm,
        head.logit_vb,
        head.logit_shift,
        &last,
        tabs,
        "mtp_head",
        "mtp_argmax",
        false,
        backend,
    );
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
