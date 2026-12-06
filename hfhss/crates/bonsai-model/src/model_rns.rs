//! Full Ternary Bonsai 2.5 trunk on the two-plane path (`ZmExt2`): hybrid Gated-DeltaNet + full-GQA attention
//! layers, SwiGLU MLP, final RMSNorm, LM head, optional `blk.64` MTP draft head, and greedy argmax — all routed
//! through [`ProjectionBackend`] and carrying **constant-size `NV x 128 x 128` GDN recurrent state** by default!

use crate::argmax::{argmax_index, CmpTables};
use crate::attn_rns::{run_attn_mixer_with_backend, AttnLayer, KvCache2};
use crate::backend::{LocalShareMatmul, ProjectionBackend};
use crate::config::{BonsaiConfig, ProjDescriptor, ProjKind};
use crate::layer::{Plan, RsqrtSite, FN, FQ, FX};
use crate::layer_rns::{
    gdn_mixer_chunkbuf_with_backend, gdn_mixer_with_backend, mlp_with_backend_eps, rmsnorm_r_eps,
    tv, ChunkBufConfig, GdnChunkBufState, GdnPast, GdnState, MlpR, NormSite, PlanR, ProjR,
};
use crate::mtp::MtpLayerR;
use dark_3pc_core::mpc::ring::{Aw, ZmExt2};
use dark_3pc_core::mpc::Party;

/// A full-attention layer's mixer with its own carried state (KV cache, position): input norm through the residual
/// add, `h1 = x0 + attn(x0)` at `2^24` (`t x D`), appending the new tokens to its cache.
pub trait AttnMixer {
    fn mix_with_backend(&mut self, p: &mut Party, x0: &Aw<ZmExt2>, backend: &mut dyn ProjectionBackend<ZmExt2>) -> Aw<ZmExt2>;

    fn mix(&mut self, p: &mut Party, x0: &Aw<ZmExt2>) -> Aw<ZmExt2> {
        let mut local = LocalShareMatmul;
        self.mix_with_backend(p, x0, &mut local)
    }
}

/// Default [`AttnMixer`] backed by [`AttnLayer`] and [`KvCache2`], routing all four attention projections through the
/// active [`ProjectionBackend`].
pub struct AttnRns {
    pub w: AttnLayer,
    pub cache: KvCache2,
}

impl AttnRns {
    pub fn new(w: AttnLayer) -> Self {
        let cache = KvCache2::for_config(&w.cfg);
        Self { w, cache }
    }
}

impl AttnMixer for AttnRns {
    fn mix_with_backend(&mut self, p: &mut Party, x0: &Aw<ZmExt2>, backend: &mut dyn ProjectionBackend<ZmExt2>) -> Aw<ZmExt2> {
        let pos0 = self.cache.len();
        run_attn_mixer_with_backend(p, &self.w, x0, &mut self.cache, pos0, None, backend)
    }
}

/// One decoder layer's public weights.
pub enum LayerR {
    Gdn { plan: Plan, pr: PlanR },
    /// The mixer is held with its state in [`ModelState::attn`]; the layer keeps its MLP.
    Attn { mlp: MlpR, slot: usize },
}

impl LayerR {
    pub fn mlp(&self) -> &MlpR {
        match self {
            LayerR::Gdn { pr, .. } => &pr.mlp,
            LayerR::Attn { mlp, .. } => mlp,
        }
    }
}

/// Final RMSNorm, LM head and the comparison scale of the logits.
pub struct HeadR {
    pub rs: RsqrtSite,
    pub site: NormSite,
    pub norm_w: Vec<i128>,
    pub lm: ProjR,
    /// Logits leave the head at `2^(FN + frot + FQ)` and are truncated by `logit_shift` to the comparison scale,
    /// `|logit| < 2^logit_vb` before the shift.
    pub logit_shift: u32,
    pub logit_vb: u32,
}

pub struct ModelR {
    pub cfg: BonsaiConfig,
    pub layers: Vec<LayerR>,
    pub head: HeadR,
    pub mtp: Option<MtpLayerR>,
}

/// The secret state of a generation: per GDN layer its carried [`GdnState`] (**`ChunkBuf(W = 32)` reciprocal-free
/// lazy-flush [`GdnChunkBufState`]** by default!), per attention layer its mixer with its KV cache, and optional MTP KV cache.
pub struct ModelState {
    pub gdn: Vec<GdnState<ZmExt2>>,
    pub attn: Vec<Box<dyn AttnMixer>>,
    pub mtp_cache: Option<KvCache2>,
    pub tokens: usize,
    /// `(layer, class)`: arm the deviation `class` inside `layer` only.
    pub tamper_layer: Option<(usize, String)>,
    /// Diagnostics only (`--debug-open`, never in a measurement): open every layer's last row, the normed row and the
    /// logits to the client.
    pub debug: bool,
}

impl ModelState {
    /// Construct generation state using **`ChunkBuf(W = 32)` reciprocal-free lazy-flush GDN states** (default!).
    pub fn new_chunkbuf(cfg: &BonsaiConfig, nlayers: usize, attn: Vec<Box<dyn AttnMixer>>, cb_cfg: ChunkBufConfig) -> Self {
        let gdn = (0..nlayers).map(|_| GdnState::ChunkBuf(GdnChunkBufState::for_config_with(cfg, cb_cfg))).collect();
        let mtp_cache = cfg.mtp.as_ref().map(|_| KvCache2::for_config(cfg));
        Self { gdn, attn, mtp_cache, tokens: 0, tamper_layer: None, debug: false }
    }

    /// Construct generation state using default **`ChunkBuf(W = 32)`** constant-size GDN states (recommended).
    pub fn new_recurrent(cfg: &BonsaiConfig, nlayers: usize, attn: Vec<Box<dyn AttnMixer>>) -> Self {
        Self::new_chunkbuf(cfg, nlayers, attn, ChunkBufConfig::default())
    }

    /// Construct generation state using history-backed [`GdnPast`] (for short-prefill comparison).
    pub fn new_past(cfg: &BonsaiConfig, nlayers: usize, attn: Vec<Box<dyn AttnMixer>>) -> Self {
        let gdn = (0..nlayers).map(|_| GdnState::Past(GdnPast::for_config(cfg))).collect();
        let mtp_cache = cfg.mtp.as_ref().map(|_| KvCache2::for_config(cfg));
        Self { gdn, attn, mtp_cache, tokens: 0, tamper_layer: None, debug: false }
    }
}

/// Peer bytes (sent, all stages) and rounds of this custodian so far.
pub fn traffic(p: &Party) -> (u64, u64, u64) {
    let (mut on, mut off, mut r) = (0, 0, 0);
    for s in p.net.stats.values() {
        on += s.online_sent;
        off += s.offline_sent;
        r += s.rounds;
    }
    (on, off, r)
}

/// One generation step routed through `backend`, returning `(greedy_token_idx, last_hidden_state)` (where
/// `last_hidden_state` at `2^FX` can be fed directly into [`crate::mtp::run_mtp_with_backend`]).
pub fn step_with_hidden_and_backend(
    p: &mut Party,
    m: &ModelR,
    st: &mut ModelState,
    tabs: &CmpTables,
    x0: &Aw<ZmExt2>,
    backend: &mut dyn ProjectionBackend<ZmExt2>,
) -> (Aw<ZmExt2>, Aw<ZmExt2>) {
    let d = m.cfg.hidden_size;
    let t = x0.len() / d;
    assert!(t >= 1 && x0.len() == t * d);
    if st.gdn.len() < m.layers.len() {
        st.gdn.resize_with(m.layers.len(), || GdnState::ChunkBuf(GdnChunkBufState::for_config(&m.cfg)));
    }
    let mut x = x0.clone();
    for (i, l) in m.layers.iter().enumerate() {
        if let Some((li, class)) = &st.tamper_layer {
            if *li == i {
                p.tamper = Some(class.clone());
            }
        }
        let h1 = match l {
            LayerR::Gdn { plan, pr } => match &mut st.gdn[i] {
                GdnState::ChunkBuf(cb) => gdn_mixer_chunkbuf_with_backend(p, plan, pr, &x, cb, false, backend),
                GdnState::Past(past) => gdn_mixer_with_backend(p, plan, pr, &x, past, false, backend),
            },
            LayerR::Attn { slot, .. } => st.attn[*slot].mix_with_backend(p, &x, backend),
        };
        x = mlp_with_backend_eps(p, l.mlp(), &h1, t, m.cfg.rms_norm_eps, false, backend);
        if st.debug {
            p.open_to_client_r::<ZmExt2>(&format!("res{i:02}"), FX, &x.range((t - 1) * d..t * d).v);
        }
        if st.tamper_layer.as_ref().is_some_and(|(li, _)| *li == i) {
            p.tamper = None;
        }
    }
    st.tokens += t;

    // ---- final norm, LM head (through ProjectionBackend), and greedy argmax on the last position ----
    p.stage("head");
    let h = &m.head;
    let last = x.range((t - 1) * d..t * d);
    let xn = rmsnorm_r_eps(p, &h.rs, &h.site, &last, &h.norm_w, m.cfg.rms_norm_eps); // 2^FN
    let frot = m.cfg.hadamard_frot();
    let f_lm_raw = FN + frot + FQ;
    let lm_desc = ProjDescriptor {
        layer: usize::MAX,
        kind: ProjKind::LmHead,
        in_dim: d,
        out_dim: h.lm.n,
        hadamard_block: m.cfg.hadamard_block,
        in_frac: FN,
        out_frac: f_lm_raw,
        out_vb: h.logit_vb,
        out_shift: 0,
    };
    let logits = backend.project(p, lm_desc, &h.lm, &xn, 1);
    let lz = tv(p, &logits, h.logit_vb, h.logit_shift);
    if st.debug {
        p.open_to_client_r::<ZmExt2>("normed", FN, &xn.v);
        p.open_to_client_r::<ZmExt2>("logits", f_lm_raw - h.logit_shift, &lz.v);
    }
    p.stage("argmax");
    let idx = argmax_index(p, tabs, &lz);
    p.stage("step_done");
    (idx, last)
}

/// One generation step routed through `backend`, returning the authenticated greedy token index.
pub fn step_with_backend(
    p: &mut Party,
    m: &ModelR,
    st: &mut ModelState,
    tabs: &CmpTables,
    x0: &Aw<ZmExt2>,
    backend: &mut dyn ProjectionBackend<ZmExt2>,
) -> Aw<ZmExt2> {
    step_with_hidden_and_backend(p, m, st, tabs, x0, backend).0
}

/// Default local-matmul generation step (returns authenticated greedy token index).
pub fn step(p: &mut Party, m: &ModelR, st: &mut ModelState, tabs: &CmpTables, x0: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let mut local = LocalShareMatmul;
    step_with_backend(p, m, st, tabs, x0, &mut local)
}
