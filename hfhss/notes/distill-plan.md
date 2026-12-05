# Distilling a pretrained model into a polynomial student: plan and price

Status: a plan for the human to approve or reject. Nothing has been rented or bought. The feasibility run in
section 4 ran on an M2 Max laptop (MPS); everything else is arithmetic on stated inputs.

- Scripts:
  - `spikes/distill_feasibility.py`: the run;
  - `spikes/distill_eot_tail.py` and `spikes/distill_sink_tokens.py`: the sink checks;
  - `spikes/distill_cost_model.py`: sections 1 and 5.
- Results:
  - `validation/results/distill_feasibility_smollm2.json`;
  - `validation/results/distill_sink_checks_smollm2.json`;
  - `validation/results/distill_cost_model.json`.

## 0. Recommendation

- **Build one student:** a *polynomial conversion* of a Qwen3.5 checkpoint. It keeps the teacher's weights and
  makes these replacements:
  - SwiGLU becomes a bilinear GLU (no SiLU).
  - RMSNorm becomes a public per-position scale times a per-token scale fetched with the embedding. The
    per-token part is what makes the student survive the teacher's massive-activation tokens (section 4).
  - Softmax attention becomes fixed-decay polynomial attention with a public normaliser.
  - In the Gated-DeltaNet layers, the data-dependent decay, sigmoid gates, conv SiLU, L2 norms and gated RMSNorm
    become public constants or products.

  This is the RADLADS / MOHAWK recipe (hidden-state alignment, then logit distillation) with the nonlinear
  functions removed as well as attention.
- **Feasibility (done, section 4).** On 4 of SmolLM2-135M's 30 blocks, the students trained on 4.9M tokens of
  alignment and 0.6M of joint KL. Each replacement (bilinear GLU, public norm scale, polynomial attention) cost at most 0.033 nats of
  KL, against 0.58 for deleting the blocks. The test that mattered was not
  the mean. A public norm scale failed outright (KL 13, or 2.4 after training on the failure case) on windows
  holding a massive-activation token at a position the scale cannot know. A per-token scale fixed that (KL 0.019,
  matching its plain-window KL of 0.020).
- **Where it pays:** on the fully dark 3-custodian layer, an estimated **2.4x in time and 3.3x fewer rounds**
  per layer, costed on our own measured stages (section 1.1). It does not make single-server leveled FHE of a
  deep model bootstrap-free inside our parameters: depth still grows with the number of layers (section 1.2).
- **Approve now:** tier 1 (whole SmolLM2-135M, about $1-5 of cloud GPU) and tier 2 (Qwen3.5-0.8B-Base,
  3B tokens, about $40-165).
- **Decide later:** tiers 3 and 4 ($0.5k-2.2k and $4k-19k), after the kill criteria in section 6 have been read
  on tier 2.
- **Not chosen:** Koopman nets, tree tensor networks, product-key / engram memory and differentiable logic-gate
  networks. No checkable language-model result was found for any of them, and none removes the depth problem
  (section 2.3).

## 1. What a student would buy, on our own measurements

### 1.1 The fully dark 3-custodian layer (measured baseline)

The reference is `validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`: Bonsai 27B layer 0 (Gated-DeltaNet
plus SwiGLU), 48 tokens, custodian 0 on an EPYC-Milan box.

- The layer's stages sum to 44.7 s in 1,608 rounds.
- The stages built on spline gates (SiLU, exp, rsqrt, sigmoid) take **35.6 s and 1,204 rounds**. The ternary
  projections are local and cost 0 bytes.

A polynomial student removes the spline gates. Its products and verified field-to-ring truncations (tv)
stay. Element counts come from `model.rs`: `D = 5120`, `I = 17408`, `QKV = 10240`, `VAL_DIM = 6144`.

- **Truncation price.** `residual_out` is one tv over 48 x 5,120 elements plus a local add (`layer.rs`).
  - Stage clocks include waiting for peers: a custodian whose local GEMM in `linear_mlp_down` finished early
    waits inside `residual_out`.
  - The sum of the two stages is 1,496 ms on all three custodians, so the truncation is that sum minus the
    slowest GEMM: **517 ms, 2.11 µs per element**, for a 47-bit value shifted by 17.
  - `out_proj`'s 3.52 µs includes its GEMM and is not used.
- **SwiGLU cost.** One SwiGLU element (four tv, one spline, one product) costs 17.57 µs.
- **Bilinear GLU cost.** A bilinear GLU keeps three tv (gate, up, product), because the `2^37` gate and up
  outputs must be cut before their product fits the 61-bit field: 5.28 s of the MLP's 14.68 s.
- **The earlier figure was too high.** The ">10x on the largest stage" in `explore-dark-inference.md` section 3
  counted the spline and not the truncations.

| Stage | Measured s / rounds | Student keeps | Kept s / rounds |
|---|---:|---|---:|
| `silu_mlp` | 14.68 / 36 | 3 tv over 48 x 17,408, one product | 5.28 / 26 |
| `silu_conv` | 6.29 / 21 | 1 tv over 48 x 10,240 | 1.03 / 8 |
| `gated_norm` | 6.10 / 466 | 3 tv over 48 x 6,144 (`o` times a public scale, `z`, the product), one product | 1.86 / 26 |
| `decay_exp` | 5.20 / 21 | nothing: decay is a learned public constant | 0 / 0 |
| `l2norm_qk` | 1.14 / 437 | nothing | 0 / 0 |
| `rmsnorm_in`, `rmsnorm_post` | 2.01 / 182 | a product by the per-token scale and 1 tv over 48 x 5,120, each | 1.03 / 20 |
| `gates_beta_g` | 0.20 / 41 | nothing | 0 / 0 |
| **Layer** | **44.7 / 1,608** | | **18.3 / 484** |

That is **2.44x in time and 3.32x in rounds**. At a 50 ms round trip, round latency alone falls from 80 s to 24 s
per layer.

- **An estimate, not a bound.**
  - Every kept tv is priced at the one measured width (47 bits, shift 17). The RMSNorm truncation is 58 bits,
    and how a tv's cost depends on width is not measured.
  - Beaver products are counted as 2 rounds each and no time: no stage is product-only.
  - Stage times and rounds are custodian 0's. Custodians 1 and 2 differ on some stages (`gdn_forward_sub`: 344
    rounds on custodian 0, 393 on the others).
- **What would make it a measurement.** Run `bonsai27b_full_layer0_3proc` with a bilinear MLP and public norm
  scales (section 3, step 0b).
- **What stays.** The Gated-DeltaNet core (`gdn_forward_sub`, `gdn_gram`, `gdn_mix`: 3.6 s, 387 rounds) and the
  projections are kept as they are. Replacing the delta rule with plain decayed linear attention would remove
  most of `gdn_forward_sub` as well, at a quality cost nobody has measured.

The 3PC path has no depth limit: a truncation is a protocol step, not a level. This is the path where the
architecture change pays.

### 1.2 Single-server leveled FHE: the depth arithmetic

Our measured `ct x ct` scheme (`notes/c127-ctct-private-lora.md`, `notes/gpu-fhe-rx6750xt.md`) is exact BGV
over `C_127^(7)`:

- `N = 9,216`, `log2 QP = 162`, 167.6 bits classical.
- Plaintexts are two CRT primes of about 2^21.
- It carries **two** `ct x ct` products for INT8 at `K = 5120`. Stage-2 noise is 2^79.9 measured and 2^97.9 as a
  bound, against `Q / 2 = 2^107`.
- One `R2` relinearization takes **28.3 ms** on the RX 6750 XT. The whole two-product private-LoRA pass takes
  **84.5 ms**.

A polynomial student does not reduce depth to anything this parameter set can carry:

- **Depth per block.** A block has at least three products in sequence: `q k^T`, then `. v`, plus 1 for the
  bilinear MLP, plus 1 more if the score polynomial has an `s^2` term. The Gated-DeltaNet blocks are no
  shallower: `k v^T` into the state, then `q` against the state, then the MLP. The residual stream carries the
  deepest branch forward, so a 24-block student needs **at least 72 sequential products**.
- **No rescale.** With exact BGV plaintexts the integer magnitude also multiplies at every product, so the
  plaintext modulus would have to grow as well.
- **What a leveled scheme can do instead.** It can carry depth `D` only by growing `log Q` roughly in proportion
  to `D`, and the ring with it for security. Our measured set stops at 2. Nothing about a polynomial student
  changes this; it only removes the approximations of nonlinear functions, which would add depth of their own.
- **Koopman / bilinear claims.** The long-shot list's "one `ct x ct` gate per two layers" still gives at least
  12 levels for 24 layers, and the projections in between grow the plaintext. The "0.35-0.65 s/token, no
  bootstrapping" figures in the long-shot list have no source we could locate. The arithmetic here says they
  hold only for a handful of layers, with a much larger modulus than ours, or with a refresh they do not count.

Without bootstrapping and inside our measured parameters, the remaining option is a **client-aided refresh after
every second product**: the client decrypts, rescales and re-encrypts. A block needs at least three products in
sequence, so that means at least two refreshes per block. That this keeps the noise and the plaintext magnitude
of *these* products inside the parameters is not shown; our measurement covers one particular two-product INT8
computation (the private LoRA). It is a cost model, not a construction.

- **Per block, a range rather than a bound** (a cost model on measured numbers, not a measurement).
  - The floor is the depth chain itself: at least three sequential `ct x ct` products per block, each ending in
    one `R2` relinearization. That holds if all of a block's heads fit in one product, which is plausible
    because the measured product already contracts `K = 5120` and `notes/tier2-private-lora-protocol.md` fuses
    matmuls that share an input. It gives 3 x 28.3 ms = **85 ms per block**.
  - If heads cannot share a product, the cost is one relinearization per head per product:
    - a Qwen3.5-0.8B full-attention block (8 heads, 2 products each) takes 16 x 28.3 ms = 0.45 s;
    - a Gated-DeltaNet block (16 heads, `k v^T` and `q S` each) takes 32 x 28.3 ms = 0.91 s.
  - Which of the two holds is not measured.
  - Each refresh adds its traffic: a relinearized ciphertext downloads in 58 ms at the measured 2.6 GB/s, and a
    block needs at least two refreshes.
- **Missing operations.** The bilinear MLP's Hadamard product, and the decay mask, are slot-wise operations,
  which our matrix-product datapath does not implement. They are not costed.
- **Whole model** (6 attention blocks and 18 Gated-DeltaNet blocks):
  - from 24 x 85 ms = **2.0 s** (heads packed) to 6 x 0.45 + 18 x 0.91 = **19 s** (one product per head) per
    512-token prefill;
  - plus at least 24 x 2 x 58 ms = 2.8 s of refresh downloads, and the slot-wise products.
  - Decoding one token at a time does not amortise the `n = 512` ring, so a decoded token costs about as much as
    a prefill.

The student makes this path free of nonlinear approximations; it does not make it fast, and the refresh schedule
it needs is itself unbuilt.

### 1.3 Proofs of inference

A polynomial student's inference trace is an arithmetic circuit with no nonlinear function to look up: every
operation is a product, a sum or a public scale. That removes the lookup arguments a SiLU / exp / rsqrt trace
needs. Not quantified here.

## 2. Literature: what layer-wise distillation actually achieved

### 2.1 Checked

Each claim was read in the paper text or the abstract through Kagi on 2026-11-30, or in a local copy of the PDF where noted.

| Method | Teacher -> student | Tokens | Reported quality | Checked how |
|---|---|---|---|---|
| MOHAWK (Bick et al. 2024, arXiv 2408.10189) | Phi-1.5 (1.3B) -> Phi-Mamba 1.5B | 3B (80M matrix orientation, 160M hidden-state alignment, 2.76B KD) | "better than previous subquadratic models of similar size" | token split: paper text; quality numbers not read |
| Llamba (Bick et al. 2025, arXiv 2502.14458) | Llama-3.2-1B / 3.2-3B / 3.1-8B Instruct -> Mamba-2 | 8B / 10B / 12B (stage 1: 0.3-0.5B, stage 2: 2.7-5B, stage 3: 5-6.5B) | "comparable benchmark performance" | token table: paper text; quality numbers not read |
| RADLADS (Goldstein et al. 2025, arXiv 2505.03005) | Qwen2.5-7B/32B/72B -> RWKV6/7 variants | 350-700M (step 1: 100M at length 512; step 2: 250-700M) | QRWKV7-7B-Instruct-RoPE vs Qwen2.5-7B-Instruct: MMLU 68.2 vs 71.7, LAMBADA 68.4 vs 69.6, HellaSwag 79.3 vs 80.5, ARC-c 55.8 vs 55.0 | paper text (table 3, the pure-RNN students) |
| LoLCATs (Zhang et al. 2024, ICLR 2025, arXiv 2410.10254) | Llama 3 8B, Mistral 7B (also 70B, 405B) -> linear attention + LoRA | "0.4% of prior methods' training tokens" | "20+ points of improvement on 5-shot MMLU" over prior linearisations | abstract; the exact token count (40M, from memory) not re-read |
| LayerNorm removal (Heimersheim 2024, arXiv 2409.13710) | GPT-2 small -> GPT-2 small without any LN | 500M | OpenWebText CE 3.000 vs 2.966 (vanilla fine-tuned equally), Pile 2.900 vs 2.850, HellaSwag 29.5% vs 30.0% | paper table 2 |
| Relaxed Recursive Transformers (Bae et al. 2024, arXiv 2410.20672) | Gemma 2B -> looped Gemma 1B with per-loop LoRA | 15B, then 60B with KD | rank-512 relaxed model 58.4% vs 58.6% few-shot average for the original | paper text |
| MPCFormer (Li et al. 2022, arXiv 2211.01452) | BERT-base -> quadratic GeLU + "2Quad" attention | task fine-tuning | 97% of BERT-base on GLUE at a 2.2x MPC speedup; "similar" on IMDb at 5.3x | local PDF |
| Encryption-friendly LLM (Rho et al. 2024, ICLR 2025, arXiv 2410.02486) | BERT-class, LoRA, Gaussian-kernel attention | fine-tuning | 2.3x inference, 6.94x fine-tuning under HE | abstract and table 2 |
| GLU variants (Shazeer 2020, arXiv 2002.05202) | trained from scratch, T5-base | 524k steps | log-perplexity 1.648 bilinear vs 1.636 SwiGLU vs 1.677 ReLU | paper table 1 |

What this supports:

- **Attention replacement.** Swapping attention for a recurrent or linear mixer converges on hundreds of millions
  of tokens (RADLADS step 1: 100M) and recovers most benchmark quality by 0.35-12B tokens.
- **Norm removal.** Taking LayerNorm out of a whole small model costs about 0.03-0.05 nats on 500M tokens.
- **Bilinear MLP.** Bilinear GLUs train about as well as SwiGLU from scratch.

What none of them did:

- Remove *all* nonlinear functions from a model at once.
- Distil a Gated-DeltaNet hybrid like Qwen3.5.
- Measure quality on inputs that contain the teacher's massive-activation tokens. Section 4 shows those are
  where a norm-free student breaks.

### 2.2 MPC/HE-specific distillation

- **MPCFormer** is the closest precedent, at BERT scale, and only on classification.
- **Rho et al.** keep LayerNorm and fine-tune with LoRA.
- Neither covers a decoder LM.

### 2.3 The long-shot architectures

- **Koopman / bilinear nets "without RMSNorm, one `ct x ct` gate per two layers", tree tensor networks, engram
  memory:** no paper was located that distils a pretrained LM into any of them with reported quality.
  Unverified.
- **Product-key memory under 3PC.** A lookup is a PIR over the table, linear in table size per lookup. That is a
  separate cost problem.
- **Differentiable logic-gate networks** (Petersen et al. 2022, arXiv 2210.08277, and the recurrent variant
  2508.06097): a search found image and tabular results and no language-model result. Their XOR-AND trace would
  be cheap for panzk to prove. But a binary circuit's depth is the number of gate layers, so single-server BFV
  (`t = 2`) of a deep circuit needs bootstrapping per few layers too.
- **Looped equilibrium cores:** the recursive-Gemma result above is real. Looping saves *weights*, not depth:
  `k` iterations are `k` blocks of products. It pays for weight custody and commitment size (1/k of the weights
  to secret-share and commit), not for compute.

## 3. Choice

**Student A (primary): polynomial Qwen3.5.**

- **Teacher.** `Qwen/Qwen3.5-0.8B-Base` for tier 2; it is in the local HF cache, with 24 layers in a 3:1
  Gated-DeltaNet : gated-attention pattern, `d = 1024`. Then `Qwen3.5-4B-Base` (tier 3) and the Qwen3.5-27B base
  of Bonsai (tier 4). The family is chosen because our dark-layer benchmark already implements its layer
  semantics, so a converted layer can be measured in our own 3PC binary.
- **Replacements, per layer type:**
  - **All layers.** SwiGLU becomes a bilinear GLU, `W_d((W_g x) * (W_u x))`.
  - **RMSNorm** becomes a public per-position scale (position 0 separate) times the learned gain, reached by a
    curriculum that blends from the data-dependent RMS. Tokens the teacher turns into massive activations wherever
    they sit (`<|endoftext|>` in SmolLM2) get their own scale, selected by the token. That is a public table read
    at the secret token, which the embedding lookup already is.
  - **Gated attention layers.** Softmax becomes `g_h^(n-i) (c0 + c1 s + c2 s^2) / Z_n`, with
    `Z_n = sum g_h^(n-i)` public. The output gate's sigmoid becomes a bilinear gate.
  - **Gated-DeltaNet layers.** `exp(g)` becomes a learned per-head constant decay, and `sigmoid(beta)` a learned
    constant. The conv SiLU becomes the identity. The L2 norm on q, k is dropped; the delta rule is then run with
    a public step size, or replaced by plain decayed linear attention, which section 3 step 0c settles. The gated
    RMSNorm becomes a public scale times a bilinear `z` gate.
- **Procedure.** RADLADS / MOHAWK-style:
  1. Per-layer hidden-state alignment against the frozen teacher, about 100-300M tokens, with the curriculum
     for the norm and softmax replacements.
  2. Logit KL distillation of the whole student, 2-3B tokens at tier 2.
  3. A long-context fine-tune if the decay constants cost context use, which RADLADS reports for its own
     step 2.
- **What decides success.** It is measured against the same teacher and our own previous measurement, never
  against external systems:
  1. **Relative benchmark score** `(s - r) / (t - r)`, with student score `s`, teacher score `t` and chance
     accuracy `r` (RADLADS's measure), on LAMBADA, ARC-e, ARC-c, HellaSwag,
     PIQA, WinoGrande and MMLU. The datasets for most of these are already in the local HF cache.
  2. **Held-out perplexity and KL to the teacher** on wikitext-103 and a FineWeb-Edu shard, both on plain
     windows and on **sink windows**: windows that contain a massive-activation token after position 0, chosen by
     the teacher's own residual RMS (section 4).
  3. **The converted layer's measured time and rounds** in `bonsai27b_full_layer0_3proc`, against the 44.7 s and
     1,608 rounds of the teacher's layer.
  4. **The fixed-point width** the student's activations need. Its dynamic range is recorded by the feasibility
     script; it must fit the 61-bit 3PC field with the existing truncation points.

**Steps before any spend:**

- **0a. Feasibility (done).** Four of SmolLM2-135M's 30 blocks, all four replacements, on the M2 Max. Section 4.
- **0b. One converted layer measured in the 3PC binary.** Add a bilinear MLP and public norm scales to
  `bonsai27b_full_layer0_3proc` as a mode. The weights may be the teacher's, since this measures cost, not
  quality. Run it on the EPYC build box through the build queue. This replaces section 1.1's estimate with a measurement and
  needs no training.
- **0c. Gated-DeltaNet conversion on a few layers of Qwen3.5-0.8B-Base.** The same procedure as 0a, small enough
  for the M2 Max. It decides between the delta rule with a public step and plain decayed linear attention.

**Student B, weight-tied looped core: not chosen at this budget.** One polynomial block, looped `k` times with
input re-injection, would replace `k` teacher blocks; its payoff would be 1/k of the weights to secret-share and
commit, not compute. In section 4 it reached 3.2 times the KL of four untied polynomial blocks (0.122 vs 0.038, both after
alignment),
and 8% of its alignment steps were non-finite. It is not worth a tier of its own. It could be revisited inside
T1 as an ablation once the norm question is settled.

## 4. Feasibility run (done, on the M2 Max)

**Setup.** Script `spikes/distill_feasibility.py`; results `validation/results/distill_feasibility_smollm2.json`.

- **Teacher.** SmolLM2-135M (Llama architecture, 30 blocks, `d = 576`). Blocks 12-15 are replaced: 14.2M trainable
  parameters. The script's own Llama forward matches transformers to 1.4e-4 in the logits on a 512-token window
  (printed by the run B checks; run A's check was on a 9-token sentence, 3.8e-4). Runs from this commit on record
  the value in their results.
- **Stage 1, alignment.** Each student block is trained on the teacher's input to it, to match the teacher's
  output: 1,200 steps of 8 x 512 tokens (4.9M tokens), AdamW at 1e-3 with cosine decay. The norm and softmax
  replacements are blended in over the first 600 steps. The loss is `|student - teacher|^2 / |teacher block's own
  update|^2`, so 1.0 means "no better than deleting the block".
- **Stage 2, joint KL.** The four students are spliced in and trained on the teacher's logits: 300 steps of
  4 x 512 tokens (0.6M tokens).
- **Data.** Training uses the first 40M characters of wikitext-103 train. Evaluation uses wikitext-2 test:
  - 24 plain windows;
  - 8 *stress* windows, each verified to contain a massive-activation token at a position a public scale cannot
    know;
  - the *tail*: KL to the teacher on every one of the 589 non-overlapping windows.
- **Every evaluation runs the fully replaced block.** The curriculum weight is set to 1 before evaluating.
- **Position 0's own scale.** It is right for this teacher because SmolLM2 puts a sink on every position-0
  token; another teacher needs the same check.
- **References.** "skip" deletes blocks 12-15, leaving only the residual.
- **Hardware.** On the M2 Max (MPS), peak footprint 12.3 GB. Each variant took 10-25 minutes on a box running
  other lanes' jobs (load average 30-68).

**The massive activations.** At the input of block 12 the residual RMS is about 830 at position 0 and 5-8 elsewhere.
Measured on all 589 test windows:

- **Cut from running text:** 11 windows also have a sink after position 0, all at positions 1-3. The tokens are
  digits (`0`, `1`, `2`) and the ` =` of wikitext's heading marks.
- **With BOS in front,** as inference has: 0 of 589 windows have a sink after position 0.
- Both counts are in `distill_sink_checks_smollm2.json` (`test_window_scan`).
- **An `<|endoftext|>` placed anywhere** after position 0 becomes a sink every time: at the inserted position
  in all 589 windows, once and twice per window (`distill_sink_checks_smollm2.json`), with RMS about 700. In
  private multi-document or chat input, that position is secret.

An earlier version of the stress set re-centred its windows on the sink token, which removed the sink. A review
caught it. Its numbers, which looked clean, are discarded.

**Run A: windows cut from running text, stress = position-1 sinks** (commit `6c84eae`):

| Student | Plain ppl | Plain KL | Stress KL | Tail KL mean / p99 / max | Windows worse than skip | Non-finite steps |
|---|---:|---:|---:|---|---:|---:|
| teacher | 22.16 | 0 | 0 | | | |
| skip blocks 12-15 | 40.09 | 0.584 | 0.543 | 0.547 / 0.729 / 0.815 | | |
| bilinear GLU (`bilin`) | 22.37 | 0.0150 | 0.0124 | 0.0139 / 0.0224 / 0.0403 | 0 | 0 |
| + public norm scale (`static`) | 22.47 | 0.0205 | **13.1** | 0.265 / **12.9 / 14.3** | **11** | 0 |
| + polynomial attention (`poly`) | 22.70 | 0.0326 | **non-finite** | non-finite in 12 windows | 15 | 16 of 300 (KL stage) |
| looped, weight-tied `poly` core (`loop`), alignment only | 24.81 | 0.122 | non-finite | not reached | | 96 of 1,200 |

**Run B: BOS on every window, half the training windows given one `<|endoftext|>`, stress = an `<|endoftext|>`
at a window-dependent position** (`static`: commit `c2f73f8`; `_tok`: `4c1182c`):

| Student | Plain ppl | Plain KL | Stress KL | Tail KL mean / p99 / max | Non-finite steps |
|---|---:|---:|---:|---|---:|
| teacher | 22.77 | 0 | 0 | | |
| skip blocks 12-15 | 41.39 | 0.595 | 0.573 | 0.552 / 0.756 / 0.914 | |
| `static` | 23.19 | 0.0272 | **2.36** | 0.0256 / 0.0424 / 0.0714 | 0 |
| `static_tok`: the `<|endoftext|>` scale selected by the token | 23.05 | 0.0196 | **0.0191** | 0.0186 / 0.0310 / 0.0584 | 0 |
| `poly_tok` | 23.34 | 0.0324 | **0.0305** | 0.0309 / 0.0503 / 0.0712 | 1 of 300 (KL stage) |

**Stage-1 loss, relative to the block's own update** (mean over the four blocks; `loop` over the whole range). The
full curves are in the results file.

| Step | 0 | 100 | 200 | 400 | 600 | 800 | 1000 | 1199 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bilin` (A) | 0.882 | 0.059 | 0.047 | 0.043 | 0.043 | 0.040 | 0.036 | 0.042 |
| `static` (A) | 0.858 | 0.067 | 0.062 | 0.054 | **35.1** | 0.057 | **1.16** | 0.063 |
| `poly` (A) | 0.863 | 0.070 | 0.061 | 0.055 | 0.092 | 0.086 | 0.087 | 0.080 |
| `static` (B) | 0.883 | 0.152 | 0.122 | 0.120 | 0.186 | 0.136 | 0.144 | 0.132 |
| `static_tok` (B) | 0.883 | 0.061 | 0.053 | 0.050 | 0.053 | 0.054 | 0.057 | 0.051 |
| `poly_tok` (B) | 0.847 | 0.065 | 0.056 | 0.058 | 0.095 | 0.082 | 0.081 | 0.080 |
The spikes are batches that contain a sink. `poly` (A) also had relative losses of 1.9e12, 1.2e14, 1.2e15 and
2.7e12, at steps 350, 500, 675 and 700, which fall between the sampled steps.

**Dynamic range.**

- The teacher's residual has a maximum of 20,219 (2^14.3), at the position-0 sink.
- **`bilin`** stays there, and its bilinear product peaks at 2^5.2.
- **`static`** on run A's windows grows to 2^47.2 at block 15, with the product at 2^45.9. On run B's windows
  (with `<|endoftext|>`) it reaches 2^43.7, product 2^39.3. With 20-24 fractional bits neither fits the
  61-bit 3PC field.
- **`poly`** overflows: a bilinear product is infinite in float32 on a stress window.
- **`static_tok` and `poly_tok`** stay at the teacher's 2^14.3, with products at 2^5.1 and 2^8.2: about 35 bits
  with 20 fractional bits, inside the field.

**What this shows.**

1. **Hidden-state alignment of polynomial blocks works on ordinary text.** Each replacement costs a little:
   - KL 0.015 for the bilinear GLU;
   - 0.021 with public norm scales;
   - 0.033 with polynomial attention;
   - against 0.58 for deleting the blocks.

   The bilinear GLU alone is clean on every window, max KL 0.040.
2. **Removing the norm fails exactly where the teacher puts a massive activation at a position the public scale
   cannot know.** The failure is not small:
   - stress KL 13 against 0.02 plain;
   - 11 windows worse than deleting the blocks, as many as the windows that have such a sink.

   A mean over plain windows hides it entirely.
3. **Training does not fix it at this budget.** With BOS and half the training windows carrying an
   `<|endoftext|>`, the stress KL fell from 5.9 to 2.4 over the joint stage, still 87 times the plain KL.
4. **Selecting the `<|endoftext|>` scale by the token fixes it, for that token.**
   - `static_tok` matches its plain KL on the 8 stress windows (0.019 vs 0.020), and so does `poly_tok` (0.031 vs
     0.032).
   - On all 589 test windows with one `<|endoftext|>` each (the teacher sinks at every one;
     `spikes/distill_eot_tail.py`): `static_tok` has mean 0.019 and worst 0.065, and `poly_tok` has mean 0.031 and
     worst 0.071. The plain `static` student has mean 2.51 and is worse than deleting the blocks on all 589.
   - With two `<|endoftext|>` per window, again on all 589, `static_tok` has mean 0.020 and worst 0.058, and
     `poly_tok` has mean 0.032 and worst 0.067.
   - **Scope.** The stress windows inject exactly the token the table holds, so this shows the table works, not
     that it is complete.
   - **Completeness** is a separate measurement: `spikes/distill_sink_tokens.py` placed every one of the 49,152
     tokens at 3 positions in 2 BOS-prefixed contexts. Exactly one token is a sink at the input of block 12,
     `<|endoftext|>`, in all 6 placements (up to 133 times the window median). So the one-entry table is
     complete for single tokens in this teacher, at these placements.
   - **Not covered.** Context-dependent sinks are outside the scan; the position-1 kind is one, and BOS removed it
     in all 589 windows. A teacher with a chat template needs the same scan.
   - **Cost.** In our setting the client holds its tokens and already supplies the embedding as input
     (`input_auth` in the dark layer), so it supplies the per-token scale the same way. The custodians then pay
     one product per element, counted in section 1.1.
5. **Polynomial attention is numerically fragile on the same tokens.** It was non-finite on 12 of the 589 test
   windows, and 16 of 300 joint steps were non-finite. The weight-tied loop was worse still: 96 of 1,200
   non-finite steps, and 3.2 times the untied KL after alignment. That does not support Student B at this
   budget.

**What it does not show.** Whether a whole model trained without norms stops creating massive activations in
the first place, which is T1's question. Whether any of this holds for Qwen3.5's Gated-DeltaNet layers (step
0c). Quality on benchmarks.

**Throughput.** The joint stage ran at 1,300-2,500 tokens/s on the shared M2 Max: 614,400 tokens in 241-461 s,
slowest for the polynomial attention. That puts T1's 0.5B tokens at 54-104 hours there, too long for a shared
machine.


## 5. Compute and cost

**FLOP formula.** `FLOPs = tokens x (2 N_teacher + 6 N_student)`: the teacher runs forward only and every
student weight is trained. GPU-hours are at 30% (and 15%) of the H100 SXM's dense BF16 peak, 989 TFLOP/s; 30%
is a realistic figure for models this small with materialised polynomial attention at length 512.

**Prices.** USD per H100 SXM GPU-hour, read 2026-11-30:

| Provider | Price | Source |
|---|---:|---|
| Vast.ai marketplace, typical on-demand | 2.16 | third-party hourly reading of the marketplace (aliteq.com) |
| RunPod community cloud | 2.69 | runpod.io pricing page |
| RunPod secure cloud | 4.39 | runpod.io pricing page |
| Lambda on-demand, 8-GPU node | 4.59 | third-party listing (computeprices.com) |

| Tier | Tokens | FLOPs | GPU-h at 30% | USD at 30% (2.16 .. 4.59) | GPU-h at 15% | USD at 15% | What it decides |
|---|---:|---:|---:|---:|---:|---:|---|
| T1 SmolLM2-135M, whole model | 0.5B | 5.4e17 | 0.5 | 1 .. 2 | 1.0 | 2 .. 5 | whether norm removal survives the layers that create the sink tokens; end-to-end perplexity and relative scores |
| T2 Qwen3.5-0.8B-Base | 3B | 1.9e19 | 18 | 39 .. 83 | 36 | 78 .. 165 | the Gated-DeltaNet hybrid as a polynomial; relative scores; a converted layer measured in the 3PC binary |
| T3 Qwen3.5-4B-Base | 8B | 2.6e20 | 240 | 518 .. 1,100 | 479 | 1,035 .. 2,200 | whether the gap to the teacher closes or widens with scale |
| T4 Qwen3.5-27B (Bonsai base) | 10B | 2.2e21 | 2,022 | 4,368 .. 9,282 | 4,044 | 8,736 .. 18,564 | the model our dark benchmark runs, end to end |

- **Token budgets.** They follow the checked results: MOHAWK 3B at 1.3B, Llamba 8-12B at 1-8B, RADLADS 0.35-0.7B
  for attention only. Ours are larger than RADLADS's because we also remove the norms and every SiLU.
- **T4 memory.** T4 needs several GPUs for memory alone (a 27B student with Adam state is about 430 GB), so it
  is an 8-GPU node for about 250-500 hours.
- **Hardware we have.**
  - The M2 Max laptop is shared, which limits it to small measured runs. The feasibility run's throughput
    (section 4) puts T1 at 54-104 hours on it, which is too long for a shared machine.
  - The RX 6750 XT box has no PyTorch backend installed: it runs our Vulkan kernels, and ROCm does not officially
    support gfx1031.
  - The 32-vCPU EPYC build box has CPU PyTorch, which runs about two orders of magnitude below what T1 needs.
  - **T1 is the first thing to rent, if anything is.**

## 6. Risks and kill criteria

- **Massive-activation tokens.** In SmolLM2 the residual at position 0, and at position 1 on some tokens (a digit
  after a digit, for one), has an RMS of about 830 against a typical 5-8 (section 4). A public per-position scale
  cannot tell which position-1 tokens these are. Scaled as ordinary tokens, they are about 147 times too large,
  and the degree-2 MLP squares that.
  - Block-local alignment of middle layers cannot remove them, because the teacher's earlier layers create them.
  - With BOS in front, the position-1 kind disappears. The kind that remains (`<|endoftext|>` anywhere) broke the
    public scale even after training on it, and a per-token scale fixed it (section 4).
  - Open: other teachers may have other sink-making tokens, and must be measured for them, for instance
    Qwen3.5's chat-template markers. A sink that depends on context rather than on the token alone would escape
    a per-token table.
  - **Kill at T1** if, after 300M tokens, the whole-model norm-free student fails either test. Both are against a
    *control*: the same student with RMSNorm kept (`bilin`), trained on the same tokens. A self-ratio alone
    would pass a uniformly bad student.
    - its mean KL on stress windows must be within 2x of the control's mean KL on plain windows;
    - its worst window must be within 2x of the control's worst window. "Worst" is taken over every test
      window, once with no separator and once with each enumerated sink token inserted (as `distill_eot_tail.py`
      does).

    The control must itself be within 0.05 nats of KL of the teacher on plain windows, or T1 has not trained
    long enough to judge anything.
    - The scan for sink-making tokens is re-run at T1's own context length, over at least 8 contexts, with
      positions across the whole window.
    - A held-out scan of BOS-prefixed windows must find no sink after position 0 at a token missing from the
      table. Finding one is a kill: it is the context-dependent kind, which no per-token table can cover.
    - Every stress window must carry a teacher sink at each inserted token. A stress set with none is a failed
      check, not a pass.
    - Besides the window mean, the KL over the inserted token and the 16 positions after it must also be within
      2x of the control's plain KL, so that one broken position cannot hide in a 512-token mean.

    Section 4's numbers against the `bilin` control (plain KL 0.015, worst plain window 0.040). The control ran
    without BOS (run A); T1 runs both students in one setting:
    - `static_tok`: stress KL 0.019 = 1.3x, worst window with an `<|endoftext|>` 0.065 = 1.6x. It would pass.
    - `static`: 2.36 = 157x. It would fail.

    These are an analogy, not a T1 result: four blocks instead of a whole model, and a control from another
    run.

    Both are measured as in section 4. Beating the skip baseline is not the test: for a whole model, "skip" is
    the embedding and the head, which almost anything beats.
  - The fallback then keeps RMSNorm, the q/k L2 norm and the gated norm. By the same model that gives **1.81x in
    time but only 1.06x in rounds**: almost all of the round savings come from the norms, so norm removal is the
    experiment that matters.
- **Quality.**
  - **Kill at T2** if the mean relative score over the seven tasks is below 0.80.
    - A task where the teacher is within 5 points of chance is reported and left out of the mean, since
      `(s - r) / (t - r)` is meaningless there.
    - A task that did not run counts as 0.
  - **Stop before T4** if T3's relative score is below T2's. A gap that widens with scale does not get cheaper
    to close.
- **Payoff.** Measure the converted layer in the 3PC binary before T3.
  - **Stop** if it is under 1.5x in time *or* under 2x in rounds, against section 1.1's 2.44x and 3.32x. The
    norms-kept fallback (1.81x, 1.06x) stops here, as it should: rounds are the payoff that needs the norms gone.
  - Going on after a stop is the human's decision.
  - The truncations are the floor, so a fused truncation, which another lane is building, makes the student's
    payoff larger, not smaller.
- **Dynamic range.** Without norms the residual stream's range can grow with depth.
  - Measure the maximum at every block output on the stress and tail windows, as section 4 does.
  - At most one public rescale point per block is allowed, at one more truncation per element, which is
    counted in the payoff.
  - **Kill** if any block needs more than that to stay inside the 61-bit field with 20 fractional bits.
- **Context use.** Fixed decays forget. RADLADS needed a long-context step for its own decays.
  - Measure KL to the teacher at lengths 512, 2k and 8k on T2.
  - If the KL at 8k is more than twice the KL at 512, a long-context step joins T3's budget, about 10% more
    tokens, priced before T3 is approved.
- **Spend.** Every tier has a hard cap of twice the upper dollar figure of its 15% column: T1 $10, T2 $330,
  T3 $4,400, T4 $37,000.
  - A run is stopped at the cap, not extended.
  - A stopped run counts as a failed tier until the human says otherwise.

## 7. Not done
- The loop variant's joint KL stage: its run terminated abnormally during it, cause not identified. The
  alignment-stage numbers are from its log.
- `poly_tok` still had one non-finite joint step in 300. The polynomial attention's fragility is reduced, not
  gone.
- The 3PC measurement of a converted layer (step 0b). The 2.44x / 3.32x above is a cost model on measured stage
  costs.
- The Gated-DeltaNet conversion (step 0c). The feasibility run converted Llama-architecture blocks only.
- Slot-wise (Hadamard) products in our FHE datapath, which the client-aided FHE path would need.
- Every tier from T1 up.
