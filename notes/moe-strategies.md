# Selectable expert-access strategies for the three-custodian MoE layer (`sarvam_moe_3proc`)

Lane `moe-strategies`, 2026-11-30. Code: `crates/dark-pouw/src/bin/sarvam_moe_3proc.rs` and
`crates/dark-pouw/src/bin/sarvam_moe_3proc/` (`moe.rs` layer, router and strategies; `gates.rs` exact comparison and
top-k; `check.rs` Freivalds check against a linear image; `pir.rs` authenticated DPF-PIR; `oram.rs` square-root ORAM;
`weights.rs` FP8 loader; `reference.rs` cleartext reference and error bound; `tests.rs`). Inputs:
`spikes/sarvam_moe_inputs.py`. Prior analysis: `notes/probe-moe-routing.md` (cost model, routing leakage).

## What the binary is

One MoE block (Sarvam-30B `SarvamMoESparseMoeBlock`: 128 routed experts, top-6, sigmoid scores with a selection-only
bias, renormalized top-k weights times 2.5, one shared expert; `d = 4096`, `f = 1024`) on three custodian OS
processes, the security model of `bonsai27b_full_layer0_3proc/mpc.rs` (one actively corrupt custodian, abort). The
weights are public (an open model, folded from the stock FP8 checkpoint to integers at `2^20`); the activations, the
routing and the gate weights are secret. The router is common to every strategy; the strategy is the `ExpertAccess`
trait object chosen by `--strategy`:

| strategy | what custodians learn beyond the output | routed-expert cost per token (per custodian) |
|---|---|---|
| `stub` | nothing (Amdahl reference: routed output forced to 0) | 0 |
| `leaky` | every token's `k` experts | `k` experts' local reads; SwiGLU on `k f` |
| `dense` | nothing | all `E` experts' reads; SwiGLU on `E f` |
| `dlsn` | nothing | all `E` experts' gate/up reads on a replicated `x`; selection `O G` (`k (E + 2f)` resharded); SwiGLU on `k f`; scatter `O^T diag(g) H` (`E f` resharded); all-expert down reads |
| `union` | the batch's expert union | `dlsn` over the union |
| `pir` | nothing | a full scan of the expert table per selected expert (DPF-PIR), then `k (3 f d)` resharded |
| `oram:s` | a sequence of distinct uniform positions | candidates = this epoch's shelter; reshuffle of `E + s` blocks every `s / k` tokens |

## Constructions (each with its check)

- **Exact routing.** `gates.rs`: one-tick integer spline tables are exact in both window cases (`c0[b] = f(y_b)`,
  `c1[b] = f(y_b) - f(y_b - 1)`); a two-level comparison of odd `delta = 2 (a - b) +- 1` whose thresholds absorb the
  verified truncation's `+-1` and the dealer-steerable one-tick read; a `k`-round knockout tournament (left wins
  ties) gives the one-hot rows of `O` exactly, so the selection equals the cleartext top-k under "higher score, then
  lower index". Tested on ties, neighbours, both sides of the window and `2^18`-apart pairs.
- **dlsn.** Selection and scatter are products of replicated operands (`dark_attention_3proc/rep.rs`). The selection
  check takes `G_t r = M x_t` with `M[e] = sum_j r_j W_e[j, :]`, a public matrix once the coin is known, so the
  all-expert pre-activations never carry MACs (`check.rs`). Both checks are against the authenticated operands.
- **PIR.** `pir.rs`: the dealer's DPF keys carry payload `1` and `Delta_a + Delta_b`; one zero test binds the expanded
  vectors to the unit vector at the authenticated mask (`sum_j rho^j e_j = rho^r`); the scan runs on value and MAC
  shares, so a fetched row is already an authenticated sharing every gate accepts: no reshare, not even the `d`
  elements the cost model priced for a lookup added into the residual stream. Expert fetch still needs `k (3 f d)` resharded for the secret-times-secret products.
- **ORAM.** `oram.rs`: three-pass pair-permutation shuffle into replicated shares, digest check of every share's two
  copies, permutation check `prod (rho - H_j) = prod (rho - Hpub_e)`, accesses as square-root ORAM, candidate
  products under `RssBatch` Freivalds checks.

## Study design, written before the measurements

Per the lane rules each experiment states what it tests, how it differs from the idea, the idea's strongest variant,
and what would refute it.

1. **Correctness.** Tests: every strategy's output equals `leaky`'s within twice the propagated gate-error bound
   (`reference.rs`), and `leaky`'s within once the bound of the cleartext reference on the same integers. On real
   inputs (`spikes/sarvam_moe_inputs.py`, layer 1, six domains): additionally the reference selection against the
   stock PyTorch router (`--route-check`). Refuted by any ratio above 1, or by a selection mismatch at a gap above
   the score error.
2. **Amdahl gate.** `stub` vs `leaky` vs `dlsn` on the same input: if `leaky / stub < 2`, expert access is not what
   dominates the layer and the strategy ranking matters less than the router. Not a claim about other layers.
3. **Per-strategy time and bytes at T = 1 and a batch.** Tests our prototypes on one CPU box with three custodian
   processes on loopback, so link bandwidth is not exercised; the bytes are exact and the cost model converts them at
   10 and 400 Gbit/s. Differs from the idea: GPU custodians, overlapped communication, int8 limb GEMM (our public-weight
   GEMM is an `i128` field loop, far from the CPU roofline). Strongest variant of each strategy: `dlsn` with the
   GPU limb GEMM; `oram` with offline pipelined shuffles at the best `s`; `pir` restricted to linear lookups.
   Refutation: a strategy can be ranked last only if its protocol ideal (exact bytes and MACs on paper, which the
   report prints beside the measurement) loses, not because our prototype's loop is slow.
4. **Roofline per strategy.** Physical floor (weight bytes read over memory bandwidth, bytes sent over the link),
   protocol ideal (exact op and byte counts), measured. Measured far above ideal is reported as a prototype gap.
5. **Two-point sweep.** T = 1 and T = 8 (and the synthetic shape vs Sarvam's), crossover reported if the sign flips.
6. **Batch union.** Coverage `|U|` and leakage come from probe-moe's capture over the six-domain corpus
   (`spikes/moe_routing_analysis.py`), not re-measured here; this lane measures what `|U|` saves in `dlsn`'s
   measured stages.

## Results

(Filled in from `validation/results/moe_strategies_*.json` as they land.)

## Open

- `oram` at full Sarvam scale does not fit three custodians on one box (about 13 GB per replicated share per
  custodian); it is measured at Sarvam expert dimensions with fewer experts.
- The public-weight GEMM is an `i128` field loop; the int8 limb GEMM of `layer.rs` (`IntProj`) and the GPU GEMM are
  the strongest variants and are not wired in.
