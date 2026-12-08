//! Architecture configurations for Ternary Bonsai 2.5 (`2B` and `27B`), `blk.64` Multi-Token Prediction (MTP),
//! and projection descriptor metadata for the [`crate::backend::ProjectionBackend`] seam.

use serde::{Deserialize, Serialize};

/// Layer mixer family in a hybrid Gated-DeltaNet + full-GQA Bonsai trunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LayerKind {
    /// Gated-DeltaNet linear-attention mixer (`i % full_attention_interval != full_attention_interval - 1`).
    Gdn,
    /// Full causal GQA softmax attention mixer (`i % full_attention_interval == full_attention_interval - 1`).
    FullAttention,
}

/// Identifies every linear projection across the Bonsai trunk, MTP head, and LM head.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ProjKind {
    /// GDN fused `[q | k | v]` projection (`D -> 2 * NK * HD + NV * HD`).
    GdnQkv,
    /// GDN output gate projection `z` (`D -> NV * HD`).
    GdnZ,
    /// GDN output projection `o_proj` (`NV * HD -> D`).
    GdnOut,
    /// Full-attention fused `[q | gate]` projection (`D -> 2 * NH * AHD`).
    AttnQ,
    /// Full-attention key projection (`D -> NKV * AHD`).
    AttnK,
    /// Full-attention value projection (`D -> NKV * AHD`).
    AttnV,
    /// Full-attention output projection (`NH * AHD -> D`).
    AttnO,
    /// SwiGLU MLP gate projection (`D -> I`).
    MlpGate,
    /// SwiGLU MLP up projection (`D -> I`).
    MlpUp,
    /// SwiGLU MLP down projection (`I -> D`).
    MlpDown,
    /// `blk.64` MTP fusion projection `eh_proj` (`2 * D -> D`), combining `enorm(embed) || hnorm(hidden)`.
    MtpEh,
    /// Vocabulary LM head (`D -> vocab_size`).
    LmHead,
}

/// Complete fixed-point and geometric descriptor passed to [`crate::backend::ProjectionBackend::project`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ProjDescriptor {
    /// Zero-based trunk layer index (`cfg.num_layers` for MTP `blk.64`, `usize::MAX` for LM head).
    pub layer: usize,
    /// Which projection is being evaluated.
    pub kind: ProjKind,
    /// Input feature dimension `K`.
    pub in_dim: usize,
    /// Output feature dimension `N`.
    pub out_dim: usize,
    /// Walsh-Hadamard block size (`512` for 2B, `1024` for 27B).
    pub hadamard_block: usize,
    /// Fractional bits of input `x` before Hadamard rotation.
    pub in_frac: u32,
    /// Fractional bits of returned output (after `out_shift`, if any).
    pub out_frac: u32,
    /// Declared input magnitude bits before `out_shift` (privacy / range bound).
    pub out_vb: u32,
    /// Output truncation shift (`0` means return raw rotated-GEMM output at `in_frac + frot + FQ`).
    pub out_shift: u32,
}

/// Configuration for the `blk.64` Multi-Token Prediction (MTP) speculative draft head.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct MtpConfig {
    /// Number of MTP draft heads (`1` on Ternary-Bonsai-2.5-27B).
    pub num_mtp_layers: usize,
    /// Block index in GGUF / safetensors (`64` on 27B, i.e., `blk.64.*`).
    pub layer_index: usize,
    /// Input width of `eh_proj` (`2 * hidden_size`, concatenating `enorm(embed_next)` and `hnorm(hidden_prev)`).
    pub eh_in_dim: usize,
    /// Output width of `eh_proj` (`hidden_size`).
    pub eh_out_dim: usize,
    /// Whether the MTP transformer layer uses full GQA attention (true for `blk.64`).
    pub uses_full_attention: bool,
    /// Hadamard block size for `eh_proj` and the MTP layer's projections.
    pub hadamard_block: usize,
}

impl MtpConfig {
    /// Exact `blk.64` MTP head configuration of Ternary-Bonsai-2.5-27B.
    pub fn bonsai_27b() -> Self {
        Self {
            num_mtp_layers: 1,
            layer_index: 64,
            eh_in_dim: 2 * 5120,
            eh_out_dim: 5120,
            uses_full_attention: true,
            hadamard_block: 1024,
        }
    }

    /// Standard GGUF tensor names for this MTP block (`blk.{layer_index}.*` and `mtp.*`).
    pub fn gguf_tensor_names(&self) -> Vec<String> {
        let b = self.layer_index;
        vec![
            "mtp.enorm.weight".into(),
            "mtp.hnorm.weight".into(),
            "mtp.eh_proj.weight".into(),
            "mtp.shared_head_norm.weight".into(),
            format!("blk.{b}.attn_norm.weight"),
            format!("blk.{b}.attn_q.weight"),
            format!("blk.{b}.attn_k.weight"),
            format!("blk.{b}.attn_v.weight"),
            format!("blk.{b}.attn_output.weight"),
            format!("blk.{b}.attn_q_norm.weight"),
            format!("blk.{b}.attn_k_norm.weight"),
            format!("blk.{b}.post_attention_norm.weight"),
            format!("blk.{b}.ffn_gate.weight"),
            format!("blk.{b}.ffn_up.weight"),
            format!("blk.{b}.ffn_down.weight"),
        ]
    }
}

/// Complete architectural configuration for a Ternary Bonsai 2.5 model (`2B`, `27B`, or synthetic test model).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BonsaiConfig {
    pub name: String,
    pub num_layers: usize,
    pub full_attention_interval: usize,
    pub hidden_size: usize,
    pub intermediate_size: usize,
    pub vocab_size: usize,
    pub tie_word_embeddings: bool,
    pub rms_norm_eps: f64,
    /// Walsh-Hadamard block size (`512` for 2B, `1024` for 27B; must be a power of 2 dividing all projection `in_dim`s).
    pub hadamard_block: usize,
    /// Ternary weight scale group size (`128`).
    pub group_size: usize,

    // Gated-DeltaNet (linear attention) geometry
    pub linear_num_key_heads: usize,
    pub linear_num_value_heads: usize,
    pub linear_head_dim: usize,
    pub linear_conv_kernel_dim: usize,
    /// `blk.<l>.ssm_out.weight` keeps its value heads grouped by key head (`kh * ratio + r`)
    /// instead of in the tiled order (`r * nk + kh`) used by the rest of the GDN mixer
    /// (`prism.hadamard.gdn_v_grouped` in real 27B GGUFs; no-op when `ratio == 1`).
    #[serde(default)]
    pub gdn_v_grouped: bool,

    // Full GQA attention geometry
    pub num_attention_heads: usize,
    pub num_key_value_heads: usize,
    pub head_dim: usize,
    pub rotary_dim: usize,
    pub rope_theta: f64,

    /// Optional `blk.64` Multi-Token Prediction (MTP) head.
    pub mtp: Option<MtpConfig>,
}

impl BonsaiConfig {
    /// Ternary-Bonsai-2.5-27B (`64` layers: `48 GDN + 16 GQA`, `H_1024`, partial RoPE `64 @ 1e7`, `blk.64` MTP).
    pub fn bonsai_27b() -> Self {
        Self {
            name: "Ternary-Bonsai-2.5-27B".into(),
            num_layers: 64,
            full_attention_interval: 4,
            hidden_size: 5120,
            intermediate_size: 17_408,
            vocab_size: 248_320,
            tie_word_embeddings: false,
            rms_norm_eps: 1e-6,
            hadamard_block: 1024,
            group_size: 128,
            linear_num_key_heads: 16,
            linear_num_value_heads: 48,
            linear_head_dim: 128,
            linear_conv_kernel_dim: 4,
            gdn_v_grouped: true,
            num_attention_heads: 24,
            num_key_value_heads: 4,
            head_dim: 256,
            rotary_dim: 64,
            rope_theta: 1e7,
            mtp: Some(MtpConfig::bonsai_27b()),
        }
    }

    /// Ternary-Bonsai-2.5-2B (`24` layers: `18 GDN + 6 GQA`, `H_512`, partial RoPE `64 @ 1e7`, tied embeddings).
    pub fn bonsai_2b() -> Self {
        Self {
            name: "Ternary-Bonsai-2.5-2B".into(),
            num_layers: 24,
            full_attention_interval: 4,
            hidden_size: 2048,
            intermediate_size: 6144,
            vocab_size: 248_320,
            tie_word_embeddings: true,
            rms_norm_eps: 1e-6,
            hadamard_block: 512,
            group_size: 128,
            linear_num_key_heads: 16,
            linear_num_value_heads: 16,
            linear_head_dim: 128,
            linear_conv_kernel_dim: 4,
            gdn_v_grouped: false,
            num_attention_heads: 8,
            num_key_value_heads: 2,
            head_dim: 256,
            rotary_dim: 64,
            rope_theta: 1e7,
            mtp: None,
        }
    }

    /// Small synthetic config (preserving real `128`-dim GDN heads, partial RoPE, and MTP seam) for fast tests.
    pub fn tiny_test() -> Self {
        Self {
            name: "Bonsai-Tiny-Test".into(),
            num_layers: 4,
            full_attention_interval: 4,
            hidden_size: 256,
            intermediate_size: 512,
            vocab_size: 64,
            tie_word_embeddings: false,
            rms_norm_eps: 1e-6,
            hadamard_block: 128,
            group_size: 128,
            linear_num_key_heads: 2,
            linear_num_value_heads: 2,
            linear_head_dim: 128,
            linear_conv_kernel_dim: 4,
            gdn_v_grouped: false,
            num_attention_heads: 4,
            num_key_value_heads: 2,
            head_dim: 64,
            rotary_dim: 16,
            rope_theta: 1e7,
            mtp: Some(MtpConfig {
                num_mtp_layers: 1,
                layer_index: 4,
                eh_in_dim: 512,
                eh_out_dim: 256,
                uses_full_attention: true,
                hadamard_block: 128,
            }),
        }
    }

    /// Parse a HuggingFace / MLX `config.json` (handling nested `text_config` as in Qwen3.5 / Bonsai checkpoints).
    pub fn from_hf_config_json(json_str: &str) -> Result<Self, String> {
        let root: serde_json::Value = serde_json::from_str(json_str).map_err(|e| format!("invalid config.json: {e}"))?;
        let tc = root.get("text_config").unwrap_or(&root);
        let get_usize = |k: &str, def: usize| -> usize {
            tc.get(k).and_then(|v| v.as_u64()).map(|v| v as usize).unwrap_or(def)
        };
        let get_f64 = |k: &str, def: f64| -> f64 {
            tc.get(k).and_then(|v| v.as_f64()).unwrap_or(def)
        };
        let hidden_size = get_usize("hidden_size", 5120);
        let num_layers = get_usize("num_hidden_layers", if hidden_size <= 2048 { 24 } else { 64 });
        let full_attention_interval = get_usize("full_attention_interval", 4);
        let head_dim = get_usize("head_dim", 256);
        let rope_params = tc.get("rope_parameters").unwrap_or(tc);
        let partial = rope_params.get("partial_rotary_factor").and_then(|v| v.as_f64()).unwrap_or(0.25);
        let rotary_dim = ((head_dim as f64) * partial).round() as usize;
        let rope_theta = rope_params.get("rope_theta").and_then(|v| v.as_f64()).unwrap_or(1e7);
        let hadamard_block = root
            .get("quantization")
            .and_then(|q| q.get("hadamard_block"))
            .and_then(|v| v.as_u64())
            .map(|v| v as usize)
            .unwrap_or(if hidden_size <= 2048 { 512 } else { 1024 });
        let group_size = root
            .get("quantization")
            .and_then(|q| q.get("group_size"))
            .and_then(|v| v.as_u64())
            .map(|v| v as usize)
            .unwrap_or(128);
        let mtp_layers = get_usize("mtp_num_hidden_layers", if num_layers == 64 { 1 } else { 0 });
        let mtp = if mtp_layers > 0 {
            Some(MtpConfig {
                num_mtp_layers: mtp_layers,
                layer_index: num_layers,
                eh_in_dim: 2 * hidden_size,
                eh_out_dim: hidden_size,
                uses_full_attention: true,
                hadamard_block,
            })
        } else {
            None
        };
        Ok(Self {
            name: root
                .get("model_type")
                .and_then(|v| v.as_str())
                .unwrap_or("bonsai")
                .to_string(),
            num_layers,
            full_attention_interval,
            hidden_size,
            intermediate_size: get_usize("intermediate_size", if hidden_size <= 2048 { 6144 } else { 17_408 }),
            vocab_size: get_usize("vocab_size", 248_320),
            tie_word_embeddings: tc
                .get("tie_word_embeddings")
                .or_else(|| root.get("tie_word_embeddings"))
                .and_then(|v| v.as_bool())
                .unwrap_or(hidden_size <= 2048),
            rms_norm_eps: get_f64("rms_norm_eps", 1e-6),
            hadamard_block,
            group_size,
            linear_num_key_heads: get_usize("linear_num_key_heads", 16),
            linear_num_value_heads: get_usize("linear_num_value_heads", if hidden_size <= 2048 { 16 } else { 48 }),
            linear_head_dim: get_usize("linear_key_head_dim", 128),
            linear_conv_kernel_dim: get_usize("linear_conv_kernel_dim", 4),
            gdn_v_grouped: tc
                .get("gdn_v_grouped")
                .or_else(|| root.get("gdn_v_grouped"))
                .and_then(|v| v.as_bool())
                .unwrap_or(false),
            num_attention_heads: get_usize("num_attention_heads", if hidden_size <= 2048 { 8 } else { 24 }),
            num_key_value_heads: get_usize("num_key_value_heads", if hidden_size <= 2048 { 2 } else { 4 }),
            head_dim,
            rotary_dim,
            rope_theta,
            mtp,
        })
    }

    /// Whether layer `i` is a full-GQA attention layer (`i % interval == interval - 1`).
    #[inline]
    pub fn is_full_attention(&self, layer: usize) -> bool {
        self.full_attention_interval > 0 && layer % self.full_attention_interval == self.full_attention_interval - 1
    }

    #[inline]
    pub fn layer_kind(&self, layer: usize) -> LayerKind {
        if self.is_full_attention(layer) { LayerKind::FullAttention } else { LayerKind::Gdn }
    }

    pub fn num_full_attention_layers(&self) -> usize {
        (0..self.num_layers).filter(|&i| self.is_full_attention(i)).count()
    }

    pub fn num_gdn_layers(&self) -> usize {
        self.num_layers - self.num_full_attention_layers()
    }

    #[inline]
    pub fn key_dim(&self) -> usize {
        self.linear_num_key_heads * self.linear_head_dim
    }

    #[inline]
    pub fn val_dim(&self) -> usize {
        self.linear_num_value_heads * self.linear_head_dim
    }

    #[inline]
    pub fn qkv_dim(&self) -> usize {
        2 * self.key_dim() + self.val_dim()
    }

    #[inline]
    pub fn gdn_gqa_ratio(&self) -> usize {
        self.linear_num_value_heads / self.linear_num_key_heads
    }

    /// Key head index paired with GDN value head `value_head` (`0 <= value_head < linear_num_value_heads`).
    ///
    /// GGUF GDN tensors store value heads in tiled order (`r * nk + kh`), so value head `h` pairs
    /// with key head `h % nk` (coinciding with `h` when `ratio == 1`, as on 2B).
    #[inline]
    pub fn gdn_key_head(&self, value_head: usize) -> usize {
        value_head % self.linear_num_key_heads
    }

    /// Source tiled value-head index feeding grouped `ssm_out` input head `dst_head = kh * ratio + r`
    /// when `gdn_v_grouped == true` (`r * nk + kh`); identity when `!gdn_v_grouped` or `ratio == 1`.
    #[inline]
    pub fn gdn_ssm_out_src_head(&self, dst_head: usize) -> usize {
        let ratio = self.gdn_gqa_ratio();
        if !self.gdn_v_grouped || ratio <= 1 {
            dst_head
        } else {
            let kh = dst_head / ratio;
            let r = dst_head % ratio;
            r * self.linear_num_key_heads + kh
        }
    }

    #[inline]
    pub fn attn_gqa_ratio(&self) -> usize {
        self.num_attention_heads / self.num_key_value_heads
    }

    #[inline]
    pub fn attn_q_rows(&self) -> usize {
        2 * self.num_attention_heads * self.head_dim
    }

    #[inline]
    pub fn attn_kv_dim(&self) -> usize {
        self.num_key_value_heads * self.head_dim
    }

    #[inline]
    pub fn attn_o_dim(&self) -> usize {
        self.num_attention_heads * self.head_dim
    }

    /// Integer power-of-two rotation scale bits `floor(log2(sqrt(hadamard_block)))`.
    /// For `H_1024` (`27B`), `sqrt(1024) = 32 = 2^5` (`frot = 5`, exact).
    /// For `H_512` (`2B`), `sqrt(512) = 16 * sqrt(2)` (`frot = 4`, with residual `1 / sqrt(2)` folded into weight scales
    /// via [`BonsaiConfig::hadamard_scale_adjust`]).
    #[inline]
    pub fn hadamard_frot(&self) -> u32 {
        assert!(self.hadamard_block.is_power_of_two(), "hadamard_block must be a power of 2");
        self.hadamard_block.trailing_zeros() / 2
    }

    /// Residual scale multiplier `(2^hadamard_frot) / sqrt(hadamard_block)` folded into fixed-point projection group
    /// scales so integer unnormalized FWHT divided by `2^frot` matches orthonormal `H / sqrt(block)`:
    /// - `1.0` for even-power blocks (`H_256`, `H_1024`),
    /// - `1 / sqrt(2)` for odd-power blocks (`H_128`, `H_512`).
    #[inline]
    pub fn hadamard_scale_adjust(&self) -> f64 {
        (1u64 << self.hadamard_frot()) as f64 / (self.hadamard_block as f64).sqrt()
    }

    /// Number of scalar entries in one GDN layer's constant-size recurrent state (`NV * HD * HD`).
    #[inline]
    pub fn gdn_state_elems(&self) -> usize {
        self.linear_num_value_heads * self.linear_head_dim * self.linear_head_dim
    }

    /// Sanity-check all divisibility and head-ratio invariants.
    pub fn validate(&self) -> Result<(), String> {
        if !self.hadamard_block.is_power_of_two() || self.hadamard_block < 2 {
            return Err(format!("hadamard_block {} must be a power of 2 >= 2", self.hadamard_block));
        }
        if self.hidden_size % self.hadamard_block != 0 {
            return Err(format!("hidden_size {} not divisible by hadamard_block {}", self.hidden_size, self.hadamard_block));
        }
        if self.intermediate_size % self.hadamard_block != 0 {
            return Err(format!("intermediate_size {} not divisible by hadamard_block {}", self.intermediate_size, self.hadamard_block));
        }
        if self.val_dim() % self.hadamard_block != 0 {
            return Err(format!("val_dim {} not divisible by hadamard_block {}", self.val_dim(), self.hadamard_block));
        }
        if self.attn_o_dim() % self.hadamard_block != 0 {
            return Err(format!("attn_o_dim {} not divisible by hadamard_block {}", self.attn_o_dim(), self.hadamard_block));
        }
        if self.linear_num_value_heads % self.linear_num_key_heads != 0 {
            return Err("linear_num_value_heads not divisible by linear_num_key_heads".into());
        }
        if self.num_attention_heads % self.num_key_value_heads != 0 {
            return Err("num_attention_heads not divisible by num_key_value_heads".into());
        }
        if self.rotary_dim > self.head_dim || self.rotary_dim % 2 != 0 {
            return Err(format!("invalid rotary_dim {} for head_dim {}", self.rotary_dim, self.head_dim));
        }
        Ok(())
    }
}
