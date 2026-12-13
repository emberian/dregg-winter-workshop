# `bonsai-algebraic`: 3-Stage Co-Design QAT Distillation for `Bonsai-2B-Algebraic3`

> **Running the Homelab Experiment?** Read **[`HOMELAB_EXPERIMENT.md`](./HOMELAB_EXPERIMENT.md)** first for the complete scientific hypothesis, the 5-dataset ungated **agentic trajectory + `<think>` reasoning mixture (`--mix trajectory-agentic`)**, `prism-ml/Ternary-Bonsai-2-2B-gguf` download snippet, VRAM/time budgets, and falsification & ablation gates.

Turnkey PyTorch Quantization-Aware Training (QAT) self-distillation, `PTQ1_0` GGUF v3 / Safetensors I/O, and cross-language parity verification for converting **`prism-ml/Ternary-Bonsai-2-2B-gguf`** (`Ternary-Bonsai-2-2B-PTQ1_0.gguf`: `24` layers = `18` Gated-DeltaNet + `6` Full-GQA, `D = 2048`, `I = 6144`, `H_512` Walsh-Hadamard, group-128 ternary `{-1, 0, +1}` + FP16 scale, tied `248,320` vocabulary) into **`Bonsai-2B-Algebraic3`** with a **`blk.24` 1-layer Multi-Token Prediction (`MTP`)** speculative draft head.

Designed for confidential and verifiable execution across short-chain lattice HE, `dark-3pc` secret-sharing, sumcheck provers, and `C127` FHE engines.

---

## Architecture–Cryptography Co-Design Stages

### Stage 0 — Exact `PTQ1_0` Parity (`taper_g = 1.0`, `swish_beta = 1.0`)
Before any parameter update, `BonsaiAlgebraicModel` loads native `PTQ1_0` (`28`-byte / `128`-trit base-3 blocks + FP16 group scales), `Q4_0`, or `F16`/`F32` GGUF tensors, applies exact radix-4 signed Sylvester Walsh-Hadamard transforms (`H_512` on 2B, `H_1024` on 27B), partial NeoX RoPE (`64 @ 1e7`), and causal Gated-DeltaNet + GQA mixers with `< 1e-5` max absolute difference against Rust `bonsai-model`.

### Stage 1 — `TaperNorm` Folding + Degree-2 `BilinearGLU` (`--stage tapernorm-bilinear`)
1. **`TaperNorm` (`arXiv:2602.10408` Eq. 3–5)**:
   $$\mathrm{TaperNorm}(h; g) = g \frac{h}{r(h)} \odot \gamma + (1 - g)\, c^\star\, h \odot \tilde{\gamma}, \qquad c^\star = \frac{\mathbb{E}[\|h \odot \gamma\|_2^2 / r(h)]}{\mathbb{E}[\|h \odot \gamma\|_2^2]}$$
   - Smoothly decays cosine gate $g: 1 \to 0$ across **45 of 48 internal layer norms** on 24-layer `Bonsai-2B` while keeping **3 periodic 0-homogeneous `RMSNorm` scale-anchor barriers** after layers `7, 15, 23` (plus final `output_norm`) and radial anchor regularization $\mathcal{L}_{\text{rad}} = \lambda_{\text{rad}} \mathbb{E}[(r(h) - s_{\text{tgt}})^2]$.
   - At export ($g = 0$), folds $(1 - g) c^\star \tilde{\gamma}$ losslessly into dyadic `PTQ1_0` FP16 scale shifts + linear `IdentityScale` gains (zero `rsqrt`, zero division, `< 1e-5` folded vs unfolded parity).
2. **`Swish_β → BilinearGLU` (`arXiv:2406.03947`, `arXiv:2502.01032`)**:
   - Anneals $\beta: 1.0 \to 0.0$ in $\mathrm{Swish}_\beta(x) = x \cdot \sigma(\beta x) \to 0.5\,x$, absorbing $0.5 = 2^{-1}$ with **zero IEEE-754 FP16 rounding error** into `ffn_gate`'s group-128 scales and converting all 24 FFNs into pure degree-2 **`BilinearGLU`**:
     $$\mathrm{BilinearGLU}(h) = (W_{\text{gate}} h) \odot (W_{\text{up}} h)$$
   - Trained end-to-end with Straight-Through Estimator (STE) group-128 ternary `{-1, 0, +1}` + FP16 scale QAT.

### Stage 2 — Division-Free `ChunkedPowerRetentionP2` + `BPMax` (`--stage algebraic3`)
1. **18 GDN Mixers $\to$ Chunked Power-Retention ($p = 2, W = 32$, `arXiv:2507.04239` Theorem 2.1 + `Taylor-Calibrate` `arXiv:2606.16429`)**:
   $$Y_{nW + m}^{(h)} = \gamma_h^{m+1}\, S_{nW}^{(h)}\, \mathrm{SPOW}_2(q_{nW + m}) + \sum_{j = nW}^{nW + m} \gamma_h^{nW + m - j} \big(q_{nW + m}^\top k_j\big)^2 (\beta_h^\star v_j)$$
   - Eliminates `Conv1D + SiLU`, per-head `l2norm_qk`, per-token `exp(-e^A softplus(a))`, `sigmoid(b)`, and `ssm_norm` division.
   - `S_{nW}` (`HD × 8256` symmetric-power state) is **strictly read-only** within every 32-token chunk, preventing cross-token RNS level decay in leveled/short-chain HE without per-token bootstrapping.
2. **6 Full-GQA Layers $\to$ Division-Free `BPMax` ($p = 4$, `Powerformer` ACL 2025)**:
   $$w_{i, j}^{(h)} = \frac{(s_{i, j}^{(h)} + c)^4}{R_{d, \ell, h}}, \qquad o_{i, h} = \left(\sum_{j \le i} w_{i, j}^{(h)} v_{j, kvh}\right) \odot (0.5 + 0.25\, \mathrm{gate}_{i, h})$$
   - Calibrates batch-max denominator $R_{d, \ell, h} = \max_{b, i} \sum_{j \le i} (s_{b, i, j}^{(h)} + c)^4$ into a fixed public inference constant (`1 / R_d` scalar multiply, zero division).

### Stage 3 — `blk.24` Multi-Token Prediction Draft Head (`--stage mtp-head`)
- Attaches and trains a 1-layer `blk.24` MTP head (`mtp.enorm`, `mtp.hnorm`, `mtp.eh_proj: 4096 -> 2048`, 1 full-attention block `blk.24.*`, `mtp.shared_head_norm`, tied `lm_head`) matching `MtpConfig::bonsai_2b()` in `bonsai-model` for multi-token speculative decoding.

---

## Installation

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -e ".[data,dev]"
```

---

## Quickstart & Homelab Commands

### 1. Verify Step-0 Parity (`< 1e-5` max abs diff)
```bash
# Synthetic tiny_test (4L, D=256) smoke check
python3 -m bonsai_algebraic.verify_parity

# Real Ternary-Bonsai-2-2B GGUF (prism-ml/Ternary-Bonsai-2-2B-gguf)
python3 -m bonsai_algebraic.verify_parity --gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf
```

### 2. Single-GPU (`< 14 GB` VRAM) 3-Stage Trajectory Distillation on `Ternary-Bonsai-2-2B`
With BF16 mixed precision and per-layer activation checkpointing (`--preset bonsai-2b-homelab`), full 24-layer `Bonsai-2B` QAT distillation fits under **14 GB VRAM** on a single consumer GPU and defaults to **`--mix trajectory-agentic`** (90% verified SWE/terminal/tool-call/`<think>` trajectories across `nanoswe/nanoswe-trajs-261002`, `open-thoughts/OpenThoughts-Agent-SFT-100K`, `nvidia/Nemotron-Post-Training-Dataset-v1` `tool_calling`, and `open-thoughts/OpenThoughts3-1.2M`, plus 10% `FineWeb-Edu` fluency anchor):

```bash
python3 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --teacher-gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --out-dir ./checkpoints/bonsai-2b-algebraic3 \
  --stage all
```

Or stage-by-stage with a local JSONL corpus (`{"text": "..."}` or `{"input_ids": [...]}`):

```bash
# Stage 1: TaperNorm (45/48 internal norms -> IdentityScale, 3 barriers @ [7,15,23]) + BilinearGLU
python3 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --teacher-gguf /path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --out-dir ./checkpoints/stage1-bilinear \
  --stage tapernorm-bilinear \
  --jsonl-corpus ./data/train.jsonl \
  --tokenizer Qwen/Qwen3.5-4B

# Stage 2: Taylor-Calibrate Chunked Power-Retention (p=2, W=32) + BPMax (p=4)
python3 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --teacher-gguf /path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --student-gguf ./checkpoints/stage1-bilinear/bonsai-algebraic.ptq1_0.gguf \
  --out-dir ./checkpoints/stage2-algebraic3 \
  --stage algebraic3 \
  --jsonl-corpus ./data/train.jsonl \
  --tokenizer Qwen/Qwen3.5-4B

# Stage 3: blk.24 1-Layer Multi-Token Prediction (MTP) speculative draft head
python3 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --teacher-gguf /path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --student-gguf ./checkpoints/stage2-algebraic3/bonsai-algebraic.ptq1_0.gguf \
  --out-dir ./checkpoints/stage3-algebraic3-mtp \
  --stage mtp-head \
  --jsonl-corpus ./data/train.jsonl \
  --tokenizer Qwen/Qwen3.5-4B
```

### 3. Multi-GPU `torchrun` DDP Distillation
```bash
torchrun --standalone --nproc_per_node=4 -m bonsai_algebraic.distill \
  --teacher-gguf /path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --out-dir ./checkpoints/bonsai-2b-algebraic3-ddp \
  --stage all \
  --steps 2000 \
  --batch-size 4 \
  --seq-len 1024 \
  --hf-dataset HuggingFaceFW/fineweb-edu \
  --hf-subset sample-10BT \
  --tokenizer Qwen/Qwen3.5-4B \
  --anchor-cadence 4 \
  --bf16 \
  --gradient-checkpointing
```

### 4. Evaluate Exported `PTQ1_0` GGUF & Native Rust Execution
```bash
python3 -m bonsai_algebraic.eval_suite \
  --gguf ./checkpoints/stage3-algebraic3-mtp/bonsai-algebraic.ptq1_0.gguf \
  --teacher-gguf /path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf

# Run cross-language Python <-> Rust bonsai-model parity suite
python3 -m unittest discover -s tests -v
cargo test -p bonsai-model algebraic
```

---

## Exported `prism.algebraic.*` GGUF v3 Metadata Schema

Every exported `bonsai-algebraic.ptq1_0.gguf` remains a standard GGUF v3 `PTQ1_0` file (`28`-byte / `128`-trit blocks + `prism.hadamard.*` rotation headers) augmented with:

| Key | Type | Values / Description |
|---|---|---|
| `prism.algebraic.version` | `u32` | `1` |
| `prism.algebraic.stage` | `string` | `"stock"`, `"tapernorm-bilinear"`, `"algebraic3"`, `"algebraic3-mtp"` |
| `prism.algebraic.gdn_mixer_mode` | `string` | `"gdn"` or `"chunked_power_retention_p2"` |
| `prism.algebraic.attn_mixer_mode` | `string` | `"softmax_gqa"` or `"bpmax_p4"` |
| `prism.algebraic.ffn_mode` | `string` | `"swiglu"` or `"bilinear_glu"` |
| `prism.algebraic.norm_policy` | `string` | `"all_rmsnorm"` or `"periodic_anchors"` |
| `prism.algebraic.chunk_size` | `u32` | Power-Retention chunk rollover cadence (`32` default) |
| `prism.algebraic.anchor_cadence` | `u32` | Optional scale-anchor barrier cadence (`4` -> 6 anchors `[3,7,11,15,19,23]`, `8` -> 3 anchors `[7,15,23]` on 24L 2B) |
| `prism.algebraic.anchor_barriers` | `u32[]` | Periodic 0-homogeneous scale-anchor layer indices (`[7, 15, 23]` or `[3, 7, 11, 15, 19, 23]` on 24L 2B) |
| `prism.algebraic.attn_norm_modes` | `u32[]` | Per-layer `attn_norm` mode (`0 = RmsNorm`, `1 = IdentityScale`, `2 = Identity`) |
| `prism.algebraic.post_norm_modes` | `u32[]` | Per-layer `post_attention_norm` mode (`0 = RmsNorm`, `1 = IdentityScale`, `2 = Identity`) |
| `prism.algebraic.bpmax_shift_c` | `f32` | Positive score shift $c$ in $(s_{ij} + c)^4 / R_d$ (`4.0` default) |
| `prism.algebraic.bpmax_rd` | `f32[]` | Calibrated batch-max denominator $R_{d,\ell,h}$ per full-attention head |
| `prism.algebraic.mtp_attn_mode` | `string` | `blk.{L}` MTP mixer mode (`"softmax_gqa"` or `"bpmax_p4"`) |
| `prism.algebraic.mtp_ffn_mode` | `string` | `blk.{L}` MTP FFN mode (`"swiglu"` or `"bilinear_glu"`) |
| `prism.algebraic.mtp_bpmax_rd` | `f32[]` | Calibrated `R_d` vector for `blk.{L}` MTP when using `bpmax_p4` |
