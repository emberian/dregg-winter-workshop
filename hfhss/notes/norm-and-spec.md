# Deferred-scalar RMSNorm options and tree-batched speculative verification on the three-custodian paths

Lane `norm-and-spec`. Source idea: an outside-model proposal ("Tree-Batched Speculative MPC + Deferred-Scalar
RMSNorm", items 1 and 2). Prior verdict on the norm half, at the Bonsai scope: `notes/probe-rmsnorm-deferred-scalar.md`.

## 1. Study design (written before any result)

| Experiment | What it tests | How it differs from the idea | Strongest variant | What refutes it |
|---|---|---|---|---|
| `dark_custodiand` `RMS_SCALE` vs `RMS_NORM` at Gemma 3 270M and 12B widths, b = 1, 8, 64 | Whether returning the per-row scalar (the client multiplies it in after its own projection) is cheaper than returning `x / rms` | None: in the delegated path the client holds `x` in the clear, so the scalar rides the client's projection for free | The client applies `s` after the projection to the narrower side | `RMS_SCALE` not faster per call, or its output off the `f64` reference by more than `RMS_NORM`'s budget |
| Same, `SOFT_MAX_TREE` with a `tree:8` mask vs a chain at the same b | Cost of tree-masked softmax per verified node | The idea batches GEMMs; here only the custodians' nonlinear share of a pass is measured (the linear maps are the client's or the miner's) | Static Sequoia-style tree; exp evaluated only on unmasked entries | Per-node cost not falling with b; a tree row matching anything but its root-path reference |
| GDN dark layer, `--tree tree:W --draft B` vs chain, per-path reference | That one pass over a forest gives every node the chain result over its root path | The layer starts from the zero state, so a "pass" here is prompt-chain + draft tree; a decode pass with a carried state adds the `q S_0` and state-update terms (not built) | Masking pairs (not recomputing per path), dense lower-triangular products kept | Any node off its per-path reference beyond the chain run's error; a leaked sibling pair passing the comparison |
| Pass cost at B = 1, 8, 64 (t = 1 + B) | How the dark layer's online time and rounds scale with the draft batch | One context token instead of a cached prefix (no state input) | Same binary, interleaved on one box | Online time per pass linear in B with no fixed part (then speculation cannot amortize) |
| Mode s `--fold-norm` vs plain | Whether folding secret norm weights into the dealt projection weights removes 16,384 products per token at no accuracy loss | Not deferral: an ordinary offline fold the prior probe named but did not build | Activations keep the precision the moved `sqrt(dim)` would cost (`FOLD_X`, `FOLD_G`) | `cos(y)` below the plain run's; online time not lower |
| Mode a `--norm-defer-in FI` vs plain | The deferred input norm in the fully dark field: products, rounds and the overflow/precision cost | As proposed: projections on `x g`, `s` multiplied after | `FI` at the headroom cap (12) | Not slower and not less accurate than the plain path (then the count argument is wrong) |
| Acceptance: `gemma-3-12b-it` target, `gemma-3-270m-it` drafter, greedy, 24 chat prompts x 96 tokens, f32 | Tokens per verification pass for a static tree of B nodes vs a chain of B | An independent small drafter, not a trained head (MTP/EAGLE): a floor for what a head must beat | Tree fitted on one half of the prompts, evaluated on the other | Tree no better than chain at equal B; tau(64) / tau(1) below the pass-cost ratio cost(65) / cost(2) on every path |

Gates (standing rules): the Amdahl gate for the norms uses the per-stage online times of a sequential protocol (online
time is their sum, so removing a stage removes exactly its time): `rmsnorm_in` + `rmsnorm_post` are 2.0 s of 44.2 s
in `validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`, under the 2x the gate asks for, so no norm placement
can matter much locally; the round count is where they matter (section 4).

## 2. Built

1. **`dark_custodiand` `RMS_SCALE` (op 5).** `ops::rms_norm` is now `ops::rms_scale` followed by the same `mul_rows`
   product, gate for gate. `RMS_SCALE` stops before the product: the client receives `rows` scalars instead of
   `rows x d` values and sends one encoding of `x'` instead of two.
2. **`GEGLU` (op 6)**, Gemma's MLP activation, on SiLU's table layout (GELU-tanh sup error `5.06e-4` over the table,
   `--tables`).
3. **`SOFT_MAX_TREE` (op 7).** The client sends the draft tree's parent list; the custodians build the mask
   (`ops::tree_mask`): a node sees every cached token and its own root path. A client cannot hand them a row that sees
   another branch, and a parent at or after its child is refused.
4. **`--bench gemma3-270m|gemma3-12b`**: one Gemma 3 decoder layer's nonlinear ops (six norms: input, q, k,
   post-attention, pre-MLP, post-MLP; the tree softmax; GEGLU) at draft batch b through the three custodian processes.
5. **The GDN dark layer over a token forest** (`layer::Ancestry`, `run_block_tree`). The chunked delta rule couples a
   token only to earlier tokens of its own sequence, so restricting every token-mixing step to the root path gives
   each node exactly its path's chain recurrence: conv taps read the first three ancestors, the cumulative gate sums
   along the path, the decay pairs are (token, strict ancestor), and `L`, `P` stay an authenticated zero off the path,
   so the forward substitution for a token reads only its ancestors' rows. A malicious custodian that put a nonzero
   share into a masked position would hold an inconsistent sharing, which the next MAC check of an opening that
   depends on it catches; the mask itself is derived by every custodian from the public parent list.
   The per-path reference (`model::reference_forward_tree`) reruns the existing chain conv and gated delta rule on
   each node's gathered root path; it shares nothing with the pair masking. On a chain it equals `reference_forward`
   exactly (checked by the client on every tree run).
6. **Mode s `--fold-norm`**: `W' = W diag(g)` dealt by the owner (`layer::fold_cols`); `NORM_WEIGHT_PRODUCTS` counts
   `scale_cols_sw`'s products and must read 0.
7. **Mode a `--norm-defer-in FI`**: the deferred input norm, `NormDefer` (section 3).
8. **Acceptance spike** (`spikes/spec_tree_acceptance.py`, adopted from probe-spec): rank tuples of the target's greedy
   tokens under the drafter, static tree of the B most frequent prefixes, held-out.

## 3. Where the deferred scalar can ride (products per token)

A product is bilinear, so `s` is free only where it reaches the client in the clear or joins a two-factor product
that happens anyway. Otherwise deferral trades the `d` products of `mul_rows` on the norm's input for one product per
output of every consumer before its next nonlinearity.

| Norm | Plain (`mul_rows`) | Deferred | Verdict at this shape |
|---|---:|---:|---|
| `dark_custodiand`, any norm (client in the clear) | `d` products + `d` truncations + `d`-wide opening | 0 products, 1 opening per row | deferred wins (measured in section 5) |
| Bonsai input norm -> qkv, z, a, b | 5,120 | 16,480 | plain |
| Bonsai post norm -> gate, up (up side through SwiGLU and `down`) | 5,120 | 17,408 + 5,120 | plain |
| Gemma 3 12B input norm -> q, k, v | 3,840 | 4,096 + 2,048 + 2,048 = 8,192 | plain |
| Gemma 3 12B pre-MLP norm -> gate, up | 3,840 | 15,360 (+ 3,840 after down) | plain |
| DeepSeek-V3-style MLA input norm -> `q_a` (1,536), `kv_a` (576) | 7,168 | 2,112 | **deferred, 3.4x fewer** |

So in the fully dark field, deferral wins for a norm whose every consumer is narrower than the norm's width. MLA's
low-rank `q_a`/`kv_a` projections are the case in current models. Gemma's and Bonsai's are not.

**Field headroom of the deferral (the overflow question).** `(x~ W) y` is the normalized projection (`|.| < 2^6`, the
conv and spline windows) at `2^(FI + 41)`, so `FI + 48 <= 60` caps the deferred input at 12 fraction bits on
`x~ = x g sqrt(D)`. The plain path keeps 16 on the normalized input. A token whose `sqrt(D) rms` is below 1 loses
`log2(1 / (sqrt(D) rms))` more bits; the client prints that resolution from the calibration text on every
`--norm-defer-in` run.

## 4. The rsqrt's rounds

`rs_qk` and `rs_g` run 16 Newton steps (437 and 466 rounds of 1,608 in the 32-core EPYC run) because the spline seed is accurate
only on the top `1/64` of the input range, and below it Newton climbs from below at 1.5x per step. A better seed over
the whole range needs the input's binary exponent, and uniform-bucket splines cannot supply it:
- a ReLU clamp (`min(w, c)`) evaluated by a spline truncates its input to the table's tick, which for a table over
  `[-W, W)` is `W / 128`, far coarser than the small thresholds;
- a step spline at threshold `c_k` has the same resolution problem, and rescaling `w` by `64^k` to make the threshold
  coarse-friendly wraps the table domain for large `w`.

The design that does work: a bit decomposition of `w` from one masked opening `w + r` and the dealt bits of `r` (the
bit-dealt truncation already deals them), a carry-lookahead adder (about `2 log2 45` product rounds), a prefix-OR for
the leading one, `w 2^-e` in `[1, 2)` by one product with the one-hot exponent, a fine spline of `rsqrt` on `[1, 2)`,
and one Newton step: about 80 to 100 rounds in place of about 440, per site. **Not built in this lane.** It belongs in
`mpc.rs` / `vgates.rs`, which another lane was editing (uncommitted dealer-free changes to `trunc_v`) during this one.

## 5. Results

(pending the box runs)

## 6. Accelerator costing (public spec-sheet figures, dense, no sparsity; approximate)

**The verification GEMMs.** One Gemma 3 12B pass reads every weight once and does `2 B` operations per weight byte
(int8 weights, `B` draft nodes). A pass is memory-bound, so `B` nodes cost what one does, up to the ridge point
`B* = (int8 ops/s) / (2 x HBM bytes/s)`:

| Accelerator | int8 (or FP8) dense ops/s | HBM | ridge `B*` | weight read per pass (11.8 GB int8) |
|---|---:|---:|---:|---:|
| NVIDIA B200 | ~4.5e15 (int8 and FP8) | 8 TB/s | ~280 | ~1.5 ms |
| NVIDIA GB300 (Blackwell Ultra) | FP8 ~5e15; int8 is cut back on this part, so cost the masked GEMM as FP8 | 8 TB/s | ~300 (FP8) | ~1.5 ms |
| AMD MI300X | ~2.6e15 | 5.3 TB/s | ~245 | ~2.2 ms |
| AMD MI355X | ~5e15 (FP8) | 8 TB/s | ~310 | ~1.5 ms |
| Google TPU v6e | ~1.8e15 (int8) | 1.6 TB/s | ~570 | ~7.4 ms |
| Google TPU v7 (Ironwood) | ~4.6e15 (FP8) | 7.4 TB/s | ~310 | ~1.6 ms |
| CPU with AMX (per core, int8) | ~2048 ops/cycle | shared DRAM | memory-bound far past 64 | - |

So the linear side of a `B = 64` tree pass costs the same as `B = 1` on all of these, in the clear and on the
LPN-masked delegated path (a masked GEMM is an ordinary integer GEMM on masked rows, with the same intensity). On the
Matrix-LWE residue path (`gemm_i8.comp`), each operand product is 49 byte products (7-byte limbs), so the ridge
falls by about 49x, to `B*` of about 5 to 12. There, batching still amortizes up to the shader's 32-row output tile
(`16 BR`, `BR = 2`), but a 64-node tree is past it. The RX 6750 XT `M = 1` vs `M = 64` sweep of `gemm_i8.comp` was
**not run** in this lane (section 7). The hook's measured ms per matmul call by row count `T`
(`validation/results/bonsai27b_mtp_dark_gpu.json`, used by `spikes/spec_tree_cost.py`) is the in-tree measurement of
that amortization.

**The nonlinear stages** (custodians' DPF splines, Beaver products, truncations) scale linearly with the number of
verified nodes. A tree pass amortizes only their rounds, which stay constant in `B`. The DPF expansion is AES/PRG work
plus a table inner product per element, with no matrix-unit mapping, and AES throughput on these accelerators was not
measured here. So their accelerator cost is not given; on CPUs it is the measured custodian time in section 5.

## 7. Open
