# Homelab Distillation Brief & Falsification Protocol: `Bonsai-2B-Algebraic3`

This document is a self-contained experiment specification for running—and critically trying to *falsify*—the **`Bonsai-2B-Algebraic3`** architecture–cryptography co-design distillation on a GPU homelab (or autonomous research agent).

Everything needed to execute, evaluate, and export the model back into native Rust (`hfhss/crates/bonsai-model`) lives in this directory (`hfhss/distill-bonsai-algebraic/`).

---

## 1. Why This Experiment Matters (The 3-for-1 Cryptographic Collapse)

Standard post-trained LLMs alternate linear projections with `RMSNorm` ($1/\sqrt{\sum x^2}$), `SiLU` ($x/(1 + e^{-x})$), and `Softmax` / Gated-DeltaNet per-step divisions **48+ times in series**. Those transcendental gates cost 1 clock cycle on cleartext floating-point GPUs, so nobody questions them—yet in every cryptographic execution model, they represent **95%+ of total cost**:

1. **Verifiable Inference (Stapled Post-Quantum ZK Proofs):** Ternary `{-1, 0, +1}` matrix-vector products prove via Method-of-Four-Russians ($3^4 = 81$ LUT sumcheck) with **zero field multiplications** (`~1.3×–2.1×` cleartext speed), whereas `RMSNorm`/`SiLU`/`Softmax` force massive range-check and lookup-table witnesses.
2. **Operatorless Multi-Custodian Confidential Agents (`dark-3pc` / 2-Seat MPC):** Public-weight linear layers run locally on shares at `1.0×` native GPU speed with **0 wire bytes**, whereas 48+ sequential nonlinear barriers force hundreds of interactive network rounds per token.
3. **Single-Server Zero-Collusion FHE (`C127` / CKKS):** Every transcendental gate consumes 20–30 multiplicative levels and forces expensive `EvalMod` bootstrapping (`~220` bootstraps on unmodified 24-layer 2B; `592` on 64-layer 27B).

### The Co-Design Hypothesis Under Test
By self-distilling **`prism-ml/Ternary-Bonsai-2-2B-gguf`** (`Ternary-Bonsai-2-2B-PTQ1_0.gguf`, `24` layers = `18` Gated-DeltaNet + `6` Full-GQA, `634.5 MB` ternary `{-1, 0, +1}` + group-128 FP16 scales, `248,320` BPE vocab) through three staged algebraic substitutions:
- **Stage 1 (`tapernorm-bilinear`):** Cosine-taper **45 of 48 internal `RMSNorm`s** to folded `IdentityScale` (`TaperNorm`, `arXiv:2602.10408`), keeping **only 3 periodic scale-anchor barriers** after layers `[7, 15, 23]` (+ final `output_norm`), while annealing `Swish_β` ($\beta: 1 \to 0$) into pure degree-2 **`BilinearGLU`** $(W_{\text{gate}} h) \odot (W_{\text{up}} h)$ under Straight-Through Estimator (STE) ternary QAT.
- **Stage 2 (`algebraic3`):** Convert all **18 Gated-DeltaNet** layers into division-free **Chunked Power-Retention** ($p = 2, W = 32$, `arXiv:2507.04239` Theorem 2.1, where recurrent state $S_{nW}$ is strictly read-only within each 32-token chunk so RNS level depth never accumulates across tokens!) and all **6 Full-GQA** layers into division-free **`BPMax`** ($p = 4$, $(s_{ij} + c)^4 / R_{d,\ell,h}$ with calibrated constant denominator $R_d$).
- **Stage 3 (`mtp-head`):** Attach and train a 1-layer **`blk.24` Multi-Token Prediction (`MTP`)** speculative draft head (`50%` teacher + `50%` student-trunk KL blend) so 1 cryptographic pass drafts multiple tokens.

### What Could Break (What We Want Your Homelab Run to Discover!)
Nobody in the literature has stacked **all three** algebraic substitutions simultaneously onto a **1.58-bit ternary (`PTQ1_0`)** weight lattice! Continuous FP16 weights absorb inter-layer dynamic-range shifts effortlessly; ternary `{-1, 0, +1}` weights have much stiffer quantization geometry. Specifically:
- Does 8-layer polynomial propagation between the 3 anchor norms (`[7, 15, 23]`) preserve multi-step `<think>` chains, long-horizon bash/editor tool use, and 32-token chunk boundary rollovers—or do outlier activations saturate ternary STE gradients, requiring **6 anchor barriers** (`[3, 7, 11, 15, 19, 23]`, every 4th layer) or tighter radial regularization (`--lambda-rad`)?

---

## 2. Why Trajectory-First Distillation (Not Raw Web Prose!)

`Ternary-Bonsai-2-2B` is a post-trained reasoning, coding, and tool-use model—**not** a raw base pretraining checkpoint. Distilling purely on raw web prose (`FineWeb-Edu` alone) degrades `<think>` chains, structured JSON tool calls, and long-horizon recurrent state tracking across GDN chunks.

`bonsai_algebraic.distill --preset bonsai-2b-homelab` therefore defaults to **`--mix trajectory-agentic`**, a streaming **90% verified trajectory / 10% fluency-anchor** mixture across five ungated (`gated=False`, zero HF login token needed) datasets rendered into multi-turn Qwen ChatML (`<|im_start|>role\n...<|im_end|>`, `<think>...</think>`, `<tool_call>...</tool_call>`):

| Weight | HuggingFace Dataset (`gated=False`) | Split / Filter | Role in Testing the Algebraic Architecture |
|---:|---|---|---|
| **25%** | `nanoswe/nanoswe-trajs-261002` (MIT) | `train`, `verified=True` only | Multi-turn SWE-smith `bash` + `file_editor` coding/debugging rollouts (`702k` verified trajectories) — stress-tests `ChunkedPowerRetentionP2` state rollover across multi-step tool loops |
| **15%** | `open-thoughts/OpenThoughts-Agent-SFT-100K` (Apache-2.0) | `train` | `>= 5`-turn terminal, SuperUser, and SWE agent episodes (`100k` trajectories) |
| **25%** | `nvidia/Nemotron-Post-Training-Dataset-v1` (CC-BY-4.0) | `tool_calling` | `310k` Qwen3-235B `<think>` + multi-tool JSON function-calling conversations |
| **25%** | `open-thoughts/OpenThoughts3-1.2M` (Apache-2.0) | `train` | `1.2M` hard math, competitive coding, and science `<think>` derivations |
| **10%** | `HuggingFaceFW/fineweb-edu` (ODC-By) | `sample-10BT` | Pretraining fluency & perplexity calibration anchor |

---

## 3. Hardware Budgets & Wall-Clock Estimates

Both frozen teacher and QAT/STE student fit in **`< 14 GB` VRAM** at `batch_size=2, seq_len=1024` with `--bf16 --gradient-checkpointing` (`--preset bonsai-2b-homelab` sets `grad_accum_steps=16` $\implies$ `32,768` tokens/step on 1 GPU, scaling linearly under `torchrun` DDP):

| Homelab Setup | Recommended Flags | Tokens (`Stage 1 / 2 / 3`) | Approx. Wall-Clock |
|---|---|---|---|
| **Fast Falsification Smoke (`~35M` tok)** | `--preset bonsai-2b-homelab --steps 400` | `13M / 13M / 13M` | `~45 min` on `2×3090/4090` (`~1.5 hr` on `1×4090`) |
| **Standard Homelab Run (`~240M` tok)** | `--preset bonsai-2b-homelab` (`1800 / 3800 / 1800` steps) | `59M / 125M / 59M` | `~3.5–4.5 hrs` on `2×4090` (`~25 min` on `8×H100`) |
| **Deluxe Publication Run (`~500M` tok)** | `--preset bonsai-2b-homelab --seq-len 2048` (`4×24GB+` DDP) | `118M / 250M / 118M` | `~4 hrs` on `4×4090` (`~42 min` on `8×H100`) |

---

## 4. Turnkey Step-by-Step Execution

### Step 1 — Environment & Download Teacher Weights (`634 MB`, Ungated)
```bash
cd hfhss/distill-bonsai-algebraic
python3 -m venv .venv
source .venv/bin/activate
pip install -U pip
pip install -e ".[data,dev]" huggingface_hub

# Download official Ternary-Bonsai-2-2B PTQ1_0 GGUF (~634 MB, Apache-2.0, no HF token required):
python3 -c '
from huggingface_hub import hf_hub_download
p = hf_hub_download("prism-ml/Ternary-Bonsai-2-2B-gguf", "Ternary-Bonsai-2-2B-PTQ1_0.gguf", local_dir="./weights")
print("Downloaded:", p)
'
```

### Step 2 — Verify Step-0 Bit/Logit Parity Before Any Training (`< 30 sec`)
```bash
# 1. Synthetic + Rust bonsai-model cross-language parity check:
python3 -m bonsai_algebraic.verify_parity

# 2. Real 24-layer Ternary-Bonsai-2-2B GGUF load + forward sanity check:
python3 -m bonsai_algebraic.verify_parity --gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf
```

### Step 3 — Launch the 3-Stage Trajectory Distillation
**Single GPU (`1× 16GB–24GB+` RTX 3090 / 4090 / 5090 / A5000):**
```bash
python3 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --teacher-gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --out-dir ./checkpoints/bonsai-2b-algebraic3 \
  --stage all
```

**Multi-GPU Homelab (`2×` or `4×` GPUs via `torchrun` DDP):**
```bash
torchrun --standalone --nproc_per_node=2 -m bonsai_algebraic.distill \
  --preset bonsai-2b-homelab \
  --grad-accum-steps 8 \
  --teacher-gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
  --out-dir ./checkpoints/bonsai-2b-algebraic3 \
  --stage all
```

*(Note: `--stage all` automatically saves intermediate `stage1-tapernorm-bilinear.ptq1_0.gguf` and `stage2-algebraic3.ptq1_0.gguf` checkpoints alongside the final `bonsai-algebraic.ptq1_0.gguf`, `safetensors/`, and `distill_report.json`!)*

---

## 5. Falsification Gates & Suggested Autonomous Model Explorations

If homelab agents/models are exploring hyperparameter & architectural ablations on this codebase, here are the highest-value experiments to run and compare against `distill_report.json`:

1. **Gate 1 — Stage 1 `TaperNorm` + `BilinearGLU` Isolate (`stage1-tapernorm-bilinear.ptq1_0.gguf`):**
   - Check `fold_max_abs_diff < 1e-5` (verifying lossless absorption of $(1-g)c^\star \tilde{\gamma}$ and $0.5 = 2^{-1}$ into `PTQ1_0` FP16 scales + `IdentityScale`).
   - Check teacher-vs-student top-1 next-token agreement & KL on held-out multi-turn tool-call and `<think>` coding prompts (`eval_suite.py`).
   - **Ablation A (3 vs. 6 Scale-Anchor Barriers via `--anchor-cadence {4,8}`):** An 8-layer span (`--anchor-cadence 8`, `[7, 15, 23]`, 45/48 norms folded) composes 6 `PowerRetentionP2 + BilinearGLU` blocks ($\deg 12$) and 2 `BpMaxP4 + BilinearGLU` blocks ($\deg 20$) for total polynomial degree $12^6 \times 20^2 = 1.19 \times 10^9$ (34 multiplicative levels). Passing **`--anchor-cadence 4`** sets 6 barriers (`[3, 7, 11, 15, 19, 23]`, still cutting `RMSNorm` count by **87.5%**, `48 -> 6`) and bounds every inter-anchor span to `3` retention + `1` attention blocks (polynomial degree $\le 12^3 \times 20 = 34{,}560$, **15 multiplicative levels**), fitting comfortably within zero-bootstrap leveled FHE and fixed-point RNS modulus budgets!
2. **Gate 2 — Stage 2 `ChunkedPowerRetentionP2 (W=32)` + `BPMax (p=4)` (`stage2-algebraic3.ptq1_0.gguf`):**
   - Test generation quality **across 32-token chunk boundaries** (tokens `30..36`, `62..68`, `126..132`) on multi-turn `bash`/`file_editor` trajectories to confirm read-only symmetric-power state rollover $S_{nW} \to S_{(n+1)W}$ introduces zero boundary glitches.
   - **Ablation B (`bpmax_shift_c` & `chunk_size`):** Compare `--bpmax-shift-c 4.0` vs `6.0` and `--chunk-size 32` vs `16` on long-context associative recall (e.g. retrieving a commit hash or variable name from turn 1 at turn 6).
3. **Gate 3 — Stage 3 `blk.24` MTP Speculative Acceptance (`bonsai-algebraic.ptq1_0.gguf`):**
   - Measure mean accepted speculative draft tokens per pass (`draft_k = 3` and `draft_k = 4` in `speculative_generate_mtp`) on structured JSON tool calls and Python/Rust code generation (`target >= 2.2` accepted tokens/pass), plus verify `cargo test -p bonsai-model algebraic` loads and executes the exported `.ptq1_0.gguf` natively in Rust.

### Artifacts Useful to Share Back
- `distill_report.json` (contains full per-stage loss curves, calibration constants $c^\star, s_{\text{tgt}}, R_d$, `fold_max_abs_diff`, and teacher-student KL / top-1 / PPL metrics);
- Evaluation outputs from `python3 -m bonsai_algebraic.eval_suite --gguf ./checkpoints/bonsai-2b-algebraic3/bonsai-algebraic.ptq1_0.gguf --teacher-gguf ./weights/Ternary-Bonsai-2-2B-PTQ1_0.gguf`;
- The exported `stage1-tapernorm-bilinear.ptq1_0.gguf`, `stage2-algebraic3.ptq1_0.gguf`, and `bonsai-algebraic.ptq1_0.gguf` (~`635–660 MB` each).
