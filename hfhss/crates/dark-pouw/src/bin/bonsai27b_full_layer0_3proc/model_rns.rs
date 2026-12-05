//! The whole Ternary Bonsai 2.5 27B on the two-plane path (`ZmExt2`): 64 layers (48 Gated-DeltaNet mixers through
//! [`layer_rns::gdn_mixer_r`], 16 full-attention mixers through an [`AttnMixer`], every layer's MLP through
//! [`layer_rns::mlp_r`]), the final RMSNorm, the LM head (public ternary weights, local in both planes) and the greedy
//! token ([`argmax::argmax_index`]), with the per-layer secret state carried from step to step: a prefill step runs
//! the prompt's tokens, each decode step one token.
//!
//! Only the token index leaves the custodians (opened to the client with its MACs in both planes). The client's input
//! is its own embedding rows, masked as in the layer-0 benchmark (`auth3` of a random `rho`, the public `x0 - rho`).

use super::argmax::{argmax_index, CmpTables};
use super::layer::{Plan, RsqrtSite, FN, FQ, FROT};
use super::layer_rns::{gemm_r, gdn_mixer_r, mlp_r, rmsnorm_r, rotate_r, tv, GdnPast, MlpR, NormSite, PlanR, ProjR};
use super::model::D;
use super::mpc::ring::{Aw, ZmExt2};
use super::mpc::Party;

/// A full-attention layer's mixer with its own carried state (KV cache, position): input norm through the residual
/// add, `h1 = x0 + attn(x0)` at `2^24` (`t x D`), appending the new tokens to its cache.
pub trait AttnMixer {
    fn mix(&mut self, p: &mut Party, x0: &Aw<ZmExt2>) -> Aw<ZmExt2>;
}

/// One decoder layer's public weights.
pub enum LayerR {
    Gdn { plan: Plan, pr: PlanR },
    /// The mixer is held with its state in [`ModelState::attn`]; the layer keeps its MLP.
    Attn { mlp: MlpR, slot: usize },
}

impl LayerR {
    fn mlp(&self) -> &MlpR {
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
    /// The logits leave the head at `2^(FN + FROT + FQ) = 2^37`; they are truncated by `logit_shift` to the comparison
    /// scale, `|logit| < 2^logit_vb` before the shift.
    pub logit_shift: u32,
    pub logit_vb: u32,
}

pub struct ModelR {
    pub layers: Vec<LayerR>,
    pub head: HeadR,
}

/// The secret state of a generation: per GDN layer its [`GdnPast`], per attention layer its mixer with its cache.
pub struct ModelState {
    pub gdn: Vec<GdnPast<ZmExt2>>,
    pub attn: Vec<Box<dyn AttnMixer>>,
    pub tokens: usize,
    /// `(layer, class)`: arm the deviation `class` (the custodian's `--tamper`) inside `layer` only.
    pub tamper_layer: Option<(usize, String)>,
    /// Diagnostics only (`--debug-open`, never in a measurement): open every layer's last row, the normed row and the
    /// logits to the client.
    pub debug: bool,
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

/// One generation step: `x0` holds the new tokens' embeddings (`t x D` at `2^24`, both planes); every layer runs on
/// them with its carried state; the last token's hidden state goes through the final norm and the LM head; the
/// result is the authenticated index of the greedy token (one element), not yet opened.
pub fn step(p: &mut Party, m: &ModelR, st: &mut ModelState, tabs: &CmpTables, x0: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let t = x0.len() / D;
    assert!(t >= 1 && x0.len() == t * D);
    if st.gdn.len() < m.layers.len() {
        st.gdn.resize_with(m.layers.len(), GdnPast::new);
    }
    let mut x = x0.clone();
    for (i, l) in m.layers.iter().enumerate() {
        // Deviation suite: the deviation class is armed inside its target layer only (mixer and MLP).
        if let Some((li, class)) = &st.tamper_layer {
            if *li == i {
                p.tamper = Some(class.clone());
            }
        }
        let h1 = match l {
            LayerR::Gdn { plan, pr } => gdn_mixer_r::<ZmExt2>(p, plan, pr, &x, &mut st.gdn[i], false),
            LayerR::Attn { slot, .. } => st.attn[*slot].mix(p, &x),
        };
        x = mlp_r::<ZmExt2>(p, l.mlp(), &h1, t, false);
        if st.debug {
            p.open_to_client_r::<ZmExt2>(&format!("res{i:02}"), super::layer::FX, &x.range((t - 1) * D..t * D).v);
        }
        if st.tamper_layer.as_ref().is_some_and(|(li, _)| *li == i) {
            p.tamper = None;
        }
    }
    st.tokens += t;
    // ---- final norm, LM head and the greedy token, on the last position only ----
    p.stage("head");
    let h = &m.head;
    let last = x.range((t - 1) * D..t * D);
    let xn = rmsnorm_r::<ZmExt2>(p, &h.rs, &h.site, &last, &h.norm_w); // 2^FN
    let xr = rotate_r::<ZmExt2>(&xn, 1, &h.lm.signs);
    let logits = gemm_r::<ZmExt2>(&h.lm, &xr, 1); // 2^(FN + FROT + FQ)
    let _ = (FN, FROT, FQ);
    let lz = tv::<ZmExt2>(p, &logits, h.logit_vb, h.logit_shift);
    if st.debug {
        p.open_to_client_r::<ZmExt2>("normed", FN, &xn.v);
        p.open_to_client_r::<ZmExt2>("logits", FN + FROT + FQ - h.logit_shift, &lz.v);
    }
    p.stage("argmax");
    let idx = argmax_index::<ZmExt2>(p, tabs, &lz);
    p.stage("step_done");
    idx
}
