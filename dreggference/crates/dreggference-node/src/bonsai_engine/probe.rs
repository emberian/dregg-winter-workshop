//! Candidate reference numerics, for measuring how far each is from the float model.
//!
//! The served computation is the float trunk (`TokenMathMode::Platform`, or `Portable` for
//! replay). A proof needs a computation a circuit reproduces bit for bit, so the candidates are
//! the float trunk with its tensors held, between projections, in a stated format and its
//! nonlinearities read from tables over that format:
//!
//! * [`Policy::Half`]: every nonlinearity (SiLU, sigmoid, softplus, `exp`) is a table over a
//!   16-bit float input (`bf16` or `fp16`, 65,536 entries) whose entries are the function
//!   rounded to the same format (round to nearest even); every norm output and the residual
//!   stream are rounded to the format.
//! * [`Policy::Int8`]: the design of `Dsig.Infer.Model`: norm outputs saturated to 8 bits in
//!   units of `1 / 32`, the residual stream saturated to 16 bits in units of `1 / 32`, and each
//!   nonlinearity a 512-entry table over its input saturated to 9 bits in units of `1 / 64`
//!   (`exp` of a non-positive input: 512 entries in units of `1 / 32`), its output rounded to the
//!   table's unit.
//!
//! What stays float under both: the projections (the backend decides their activation
//! quantization), the delta-net recurrence and the attention dot products, RoPE, and the norms'
//! own arithmetic before their output is rounded. The probe moves only what the circuits of
//! `Dsig.Infer` read through tables or carry between projections.
//! `forward_tokens_probe` runs a candidate; nothing served reads this module.

/// A 16-bit float format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Half16 {
    Bf16,
    Fp16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    Half(Half16),
    Int8,
}

/// Round to `bf16`, nearest even.
fn bf16(x: f64) -> f64 {
    let f = x as f32;
    if !f.is_finite() {
        return f64::from(f);
    }
    let b = f.to_bits();
    let r = b.wrapping_add(0x7fff + ((b >> 16) & 1)) & 0xffff_0000;
    f64::from(f32::from_bits(r))
}

/// Round to IEEE `binary16`, nearest even, saturating to its largest finite value.
fn fp16(x: f64) -> f64 {
    const MAX: f64 = 65504.0;
    if x.is_nan() {
        return x;
    }
    let a = x.abs();
    if a >= MAX {
        return MAX.copysign(x);
    }
    // Spacing: 2^(e - 10) for normals with exponent e >= -14, 2^-24 below.
    let e = if a == 0.0 { -24 } else { (a.log2().floor() as i32).max(-14) };
    let ulp = (2f64).powi(e - 10);
    let q = a / ulp;
    let r = q.round();
    let r = if (q - q.floor() - 0.5).abs() < 1e-12 && r % 2.0 != 0.0 { r - 1.0 } else { r };
    (r * ulp).copysign(x)
}

/// `round(x / unit)` saturated to `[lo, hi]`, times `unit`.
fn grid(x: f64, unit: f64, lo: f64, hi: f64) -> f64 {
    ((x / unit).round().clamp(lo, hi)) * unit
}

impl Policy {
    fn half(self, x: f64) -> f64 {
        match self {
            Self::Half(Half16::Bf16) => bf16(x),
            Self::Half(Half16::Fp16) => fp16(x),
            Self::Int8 => x,
        }
    }

    /// A table nonlinearity: `f` read at the table's input, rounded to its output unit.
    fn table(self, x: f64, out_unit: f64, f: impl Fn(f64) -> f64) -> f64 {
        match self {
            Self::Half(_) => self.half(f(self.half(x))),
            Self::Int8 => grid(f(grid(x, 1.0 / 64.0, -256.0, 255.0)), out_unit, f64::MIN, f64::MAX),
        }
    }

    pub(super) fn silu(self, x: f64) -> f64 {
        self.table(x, 1.0 / 64.0, bonsai_model::model::silu)
    }

    pub(super) fn sigmoid(self, x: f64) -> f64 {
        self.table(x, 1.0 / 256.0, bonsai_model::model::sigmoid)
    }

    pub(super) fn softplus(self, x: f64) -> f64 {
        self.table(x, 1.0 / 64.0, bonsai_model::model::softplus)
    }

    pub(super) fn exp(self, x: f64) -> f64 {
        match self {
            Self::Half(_) => self.half(self.half(x).exp()),
            Self::Int8 => {
                if x > 0.0 {
                    return grid(x.min(4.0).exp(), 1.0 / 64.0, 0.0, f64::MAX);
                }
                let i = (-x * 32.0).round().clamp(0.0, 511.0);
                (255.0 * (-i / 32.0).exp()).round() / 255.0
            }
        }
    }

    /// A norm output, the input of a projection.
    pub(super) fn act(self, xs: &mut [f32]) {
        for x in xs {
            *x = match self {
                Self::Half(_) => self.half(f64::from(*x)) as f32,
                Self::Int8 => grid(f64::from(*x), 1.0 / 32.0, -128.0, 127.0) as f32,
            };
        }
    }

    /// The residual stream.
    pub(super) fn resid(self, xs: &mut [f32]) {
        for x in xs {
            *x = match self {
                Self::Half(_) => self.half(f64::from(*x)) as f32,
                Self::Int8 => grid(f64::from(*x), 1.0 / 32.0, -32768.0, 32767.0) as f32,
            };
        }
    }
}

/// Write the model file of the reference computation `Dsig.Infer.Reference` (the layout is in
/// `dsig-v2/lean/InferRef.lean`): the configuration, `ε` and the rotary base as `binary64`
/// bits, and every tensor as the GGUF holds it (`PTQ1_0` blocks, `binary32` vectors), with the
/// sign vector of each rotated projection. Only the stock architecture has a reference
/// computation: RMSNorm, the Gated DeltaNet and softmax attention mixers, SwiGLU, `PTQ1_0`.
pub fn write_reference_model(
    m: &super::BonsaiGgufModel,
    out: &mut impl std::io::Write,
) -> Result<(), super::InferenceError> {
    use super::{
        engine_err, BonsaiMixerWeights, BonsaiPtq1Weight, BonsaiWeightQuant, FfnMode, MixerMode, NormMode,
    };
    let c = &m.config;
    let io = |e: std::io::Error| engine_err(format!("reference model file: {e}"));
    if m.hadamard.gdn_v_grouped && c.linear_num_value_heads > c.linear_num_key_heads {
        return Err(engine_err("reference model file: grouped delta-net value heads are not supported"));
    }
    let signs = |k: usize| -> Vec<u8> {
        m.hadamard.signs_for_width(k).map_or_else(|| vec![1u8; k], |s| s.iter().map(|&v| v as u8).collect())
    };
    let mut buf: Vec<u8> = b"INFREF01".to_vec();
    for v in [
        c.num_layers,
        c.hidden_size,
        c.intermediate_size,
        c.vocab_size,
        c.linear_num_key_heads,
        c.linear_num_value_heads,
        c.linear_head_dim,
        c.linear_conv_kernel_dim,
        c.num_attention_heads,
        c.num_key_value_heads,
        c.head_dim,
        c.rotary_dim,
        m.hadamard.block_size as usize,
    ] {
        buf.extend_from_slice(&(v as u32).to_le_bytes());
    }
    buf.extend_from_slice(&c.rms_norm_eps.to_bits().to_le_bytes());
    buf.extend_from_slice(&c.rope_theta.to_bits().to_le_bytes());
    let f32s = |buf: &mut Vec<u8>, v: &[f32]| {
        buf.extend_from_slice(&(v.len() as u64).to_le_bytes());
        for x in v {
            buf.extend_from_slice(&x.to_le_bytes());
        }
    };
    let proj = |buf: &mut Vec<u8>, w: &BonsaiPtq1Weight, rotated: bool| -> Result<(), super::InferenceError> {
        if w.quant != BonsaiWeightQuant::Ptq1_0 {
            return Err(engine_err(format!("reference model file: {} is not PTQ1_0", w.name)));
        }
        buf.extend_from_slice(&(w.n as u32).to_le_bytes());
        buf.extend_from_slice(&(w.k as u32).to_le_bytes());
        buf.push(u8::from(rotated));
        if rotated {
            buf.extend_from_slice(&signs(w.k));
        }
        buf.extend_from_slice(&(w.raw_blocks.len() as u64).to_le_bytes());
        buf.extend_from_slice(&w.raw_blocks);
        Ok(())
    };
    for lw in &m.layers {
        if lw.attn_norm_mode != NormMode::RmsNorm
            || lw.post_norm_mode != NormMode::RmsNorm
            || lw.ffn_mode != FfnMode::SwiGlu
            || !matches!(lw.mixer_mode, MixerMode::Gdn | MixerMode::SoftmaxGqa)
        {
            return Err(engine_err(format!(
                "reference model file: layer {} is not the stock architecture",
                lw.layer_idx
            )));
        }
        match &lw.mixer {
            BonsaiMixerWeights::Gdn(g) => {
                buf.push(0);
                f32s(&mut buf, &lw.attn_norm);
                proj(&mut buf, &g.in_proj.weight, g.in_proj.weight.rotated)?;
                for v in [&g.ssm_conv1d, &g.ssm_a, &g.ssm_dt_bias, &g.ssm_alpha, &g.ssm_beta, &g.ssm_norm] {
                    f32s(&mut buf, v);
                }
                proj(&mut buf, &g.ssm_out, g.ssm_out.rotated)?;
            }
            BonsaiMixerWeights::FullAttn(a) => {
                buf.push(1);
                f32s(&mut buf, &lw.attn_norm);
                proj(&mut buf, &a.in_proj.weight, a.in_proj.weight.rotated)?;
                f32s(&mut buf, &a.attn_q_norm);
                f32s(&mut buf, &a.attn_k_norm);
                proj(&mut buf, &a.attn_output, a.attn_output.rotated)?;
            }
        }
        f32s(&mut buf, &lw.post_attention_norm);
        proj(&mut buf, &lw.ffn_gate_up.weight, lw.ffn_gate_up.weight.rotated)?;
        proj(&mut buf, &lw.ffn_down, lw.ffn_down.rotated)?;
    }
    f32s(&mut buf, &m.output_norm);
    proj(&mut buf, &m.lm_head, m.lm_head.rotated)?;
    let embed = BonsaiPtq1Weight {
        name: "token_embd.weight".into(),
        k: c.hidden_size,
        n: c.vocab_size,
        rotated: m.token_embd_inverse_rotated,
        quant: BonsaiWeightQuant::Ptq1_0,
        raw_blocks: m.token_embd_raw().to_vec(),
    };
    proj(&mut buf, &embed, embed.rotated)?;
    out.write_all(&buf).map_err(io)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn half_formats_round_to_nearest_even() {
        assert_eq!(bf16(1.0 + 1.0 / 256.0), 1.0);
        assert_eq!(bf16(1.0 + 3.0 / 256.0), 1.0 + 1.0 / 64.0);
        assert_eq!(fp16(1.0 + 1.0 / 2048.0), 1.0);
        assert_eq!(fp16(1.0 + 3.0 / 2048.0), 1.0 + 1.0 / 512.0);
        assert_eq!(fp16(1e6), 65504.0);
        assert_eq!(f64::from(f32::from_bits(0x3f80_0000)), bf16(1.0));
    }
}
