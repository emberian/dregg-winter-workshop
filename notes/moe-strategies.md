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
  vectors to the unit vector at the authenticated mask (the dealer's hiding offset is shifted past its range
  check's slack so the opening never wraps, see the review findings below) (`sum_j rho^j e_j = rho^r`); the scan runs on value and MAC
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

All runs on ryzen_hx370 (24 cores, three custodian processes and the client on loopback, 4 threads per custodian,
load average 40-70 from other jobs: the times are not timing-quality; the bytes and rounds are exact). Results:
`validation/results/moe_strategies_*.json`.

**Correctness on the stock checkpoint.** Sarvam-30B layer 1, FP8 experts folded to `2^20`, inputs = the layer's real
post-attention RMSNorm output on six-domain text (`spikes/sarvam_moe_inputs.py`, 384 tokens). The cleartext reference
selects the same expert set as the stock PyTorch router on 383/384 tokens
(`moe_strategies_sarvam_l1_calib384_reference.json`, a reference-only run) (the other at a top-k gap below `1e-3`,
where the stock model's bf16 activations decide), and on 8/8 of the T = 8 batch. Every strategy that computes the experts (all but `stub`, whose routed output is zero by design) opens an output
within 0.006-0.026 of the propagated gate-error bound (`reference.rs`) and its client MAC checks, at T = 1
(stub, leaky, dlsn, dense, union, pir) and T = 8 (stub, leaky, dlsn, union). Maxima over the 384 calibration tokens (same file):
`|logit| 8.1`, `|gate| 6.9`, `|up| 2.1`, `|act| 3.8`, `|y| 1.7`, minimum routing sum 0.12; the runs use `--bounds
5,4,3,5,6,4` (recorded in the result files from 917f313 on; the earlier files predate that field) (about 2x margin; the SiLU table then covers `[-16, 16)`).

**Sarvam layer 1, per token, per custodian (mean over custodians).**

| strategy | T = 1 sent | T = 1 wall | T = 8 sent / token | T = 8 wall / token | dominant stages |
|---|---|---|---|---|---|
| stub | 18.9 MB | 9.2 s | 18.9 MB | 2.7 s | top-k (743 rounds), shared SwiGLU, output truncation |
| leaky | 76 MB | 19.3 s | 76 MB | 7.2 s | SwiGLU on `k f`: 57 MB, 9.1 s at T = 1 |
| dlsn | 77 MB | 28.4 s | 77 MB | 12.6 s | as leaky, plus the local all-expert GEMM (select 4.5 s, its check 3.0 s, down 2.3 s at T = 1) |
| union | 76 MB | 19.8 s | 77 MB | 8.2 s | as dlsn over `|U|` (6 at T = 1, 31 of 128 at T = 8) |
| pir | 681 MB | 45.3 s | | | the replicated fetched blocks, `k 3 f d` = 604 MB |
| dense | 1,240 MB | 169 s | | | SwiGLU on `E f`: 1,221 MB, 154 s |

- **Amdahl gate.** stub / leaky = 0.48 at T = 1 and 0.38 at T = 8: expert access is about half the layer. In it the
  verified SwiGLU gates dominate (57 MB and 9.1 s of leaky's 10.1 s expert part), and every sparse strategy pays
  them equally. The strategy-dependent part is dlsn's local GEMM.
- **dlsn vs leaky.** +1.2 MB per token (selection `k (E + 2f)` and scatter `E f` resharded: the cost model's 2.3 MB
  at 16 B per element, ours sends 8 B), +47% wall at T = 1 and +75% at T = 8, all of it the local all-expert GEMM.
  That GEMM is an `i128` field loop running at about 0.25 G products/s (0.5 counting the value and MAC passes) on 4 loaded threads; its roofline is the weight
  bytes, 1.61 GB of FP8 codes per pass, about 30 ms at ryzen_hx370's memory bandwidth, so the measured 4.5 s select is
  about 100x above the floor: a prototype gap, not a protocol cost.
- **union.** At T = 8 the batch's union is 31 of 128 experts (E / |U| = 4.1 on this batch; probe-moe's capture gives
  the distribution over batch sizes and the leakage of opening `U`), which cuts dlsn's select from 27 s to 5.1 s and
  puts union within 13.5% of leaky.
- **pir.** The block reshare is the cost, as priced: 604 of 681 MB.
- **SwiGLU element cost.** 9.3 KB per element per custodian (online; as much again offline), about 7x the cost
  model's 1,304 B constant: each element goes through about five verified truncations (61 dealt bits and a range
  check each) in the current gate construction. The model's constant predates it.

**After the split-`i64` GEMM (commits 906bec9, 6c3d596; same box, same inputs).** The public-weight products sum
each share's 32-bit halves in `i64` runs instead of one `i128` multiply per term (exact; tested at the extreme
values). Against the previous commit, custodian 0, T = 1 (`..._t1_ryzen_hx370.json` vs `..._t1_splitgemm_first_ryzen_hx370.json`):
dlsn's all-expert select 4,351 -> 450 ms and its down 943 -> 301 ms, leaky's gate/up 277 -> 31 ms (leaky wall
19.3 -> 5.3 s, dlsn 28.4 -> 7.6 s; the box's load differed between the runs). Rerun of the four sparse strategies
(`validation/results/moe_strategies_sarvam_l1_t{1,8}_splitgemm_ryzen_hx370.json`), T = 8 batch, worst custodian:

| strategy | wall | SwiGLU gates | top-k | strategy-only stages |
|---|---|---|---|---|
| stub | 17.7 s | (shared only) | 8.8 s | none |
| leaky | 50.4 s | 32.4 s | 8.9 s | open O 3 ms, selected-expert reads 0.6 s |
| dlsn | 53.6 s | 28.7 s | 8.5 s | select 4.5 s, check 1.0 s, down 2.3 s, scatter 0.1 s (15%) |
| union | 51.1 s | 30.4 s | 9.3 s | union open 0.1 s, then dlsn over 31 experts: 2.6 s |

So at T = 8 on these CPU custodians dlsn's privacy over leaky costs about 6% of the layer (it was 75% with the `i128`
loop), union about 1%, and the verified SwiGLU gates are more than half of every sparse strategy's time. The T = 1
wall times of that rerun are dominated by the box's load swings (leaky 11.5 s against 5.3 s in `..._t1_splitgemm_first_ryzen_hx370.json`) and
are not used for comparisons. The check's `M` precompute (1.0-1.3 s, once per batch) is now dlsn's largest
T-independent stage.

**Synthetic shape, T = 8** (`d = 1024, f = 256, E = 16, k = 2`, custodian 0, whole batch): leaky 68 MB / 7.7 s,
dlsn 64 MB / 7.0 s, union 81 MB / 7.3 s, pir 166 MB / 8.6 s, oram (s = 16) 482 MB / 17.6 s, oram (s = 4) 1,080 MB / 25.8 s,
dense 281 MB / 21.8 s; every output within 0.12 of the bound. ORAM's traffic is the reshuffle (one table from
custodian 0, one from 1, one replicate per epoch) and falls with the shelter size, as priced; at this scale its
shelter scan (all positions opened in the epoch) costs more local work than dlsn's all-expert read. The full
Sarvam layer was not run under ORAM (memory, below).

**DPF-PIR row lookup** (`--pir-bench`), Sarvam's embedding shape `2^18 x 4096`, 2 lookups: rows exact, client MAC
ok; select (keys, opening, two EvalFulls of `2^18` per lookup, binding check) 115-127 ms for the batch of two;
1.6-2.6 KB online per custodian per lookup, and offline 0.2-3.3 KB per custodian per lookup (of which the dealer's keys
are 1.3 KB per lookup; the rest is dealt material of the bits, products and range check); the scan 1.6-1.8 s per lookup per evaluator (2.1 GMAC in the `i128` loop). The fetched
row is already authenticated, so the lookup needs none of the `d`-element reshare the cost model priced (32 KB).

## Accelerator costing (public spec sheets; per custodian; field shares as 8 int8 byte limbs per 61-bit word)

Local reads are bandwidth-bound at small T: dlsn reads every expert once per batch (1.61 GB of FP8 codes per Sarvam
layer), leaky and union only the selected ones. Hy4-flash's per-layer expert bytes are not measured here; only its
149 GB total decides placement.

| device | HBM | bandwidth | dlsn read / Sarvam layer / batch | experts fit (29 GB Sarvam, 149 GB Hy4) |
|---|---|---|---|---|
| NVIDIA B200 | 192 GB | 8 TB/s | 0.20 ms | yes, yes (tight) |
| NVIDIA GB300 (B300) | 288 GB | 8 TB/s | 0.20 ms | yes, yes |
| AMD MI300X | 192 GB | 5.3 TB/s | 0.30 ms | yes, yes (tight) |
| AMD MI355X | 288 GB | 8 TB/s | 0.20 ms | yes, yes |
| Google TPU v6e | 32 GB | 1.6 TB/s | 1.0 ms | Sarvam barely (29 of 32 GB, so sharded in practice), Hy4 over at least 5 chips |
| Google TPU v7 | 192 GB | 7.4 TB/s | 0.22 ms | yes, yes (tight) |

The compute side is small on any of them: dlsn's 3.2 G field MACs per Sarvam token are 26 G int8 limb operations,
a few microseconds at 2-5 POPS of dense int8/FP8. On every listed device the per-layer cost of every sparse strategy
is set by the verified gates (SwiGLU, top-k rounds) and the link, not by which experts are read: dlsn's privacy over
leaky costs about one extra HBM pass over the experts per batch and 1.2 MB per token on the wire.

## Review findings (Grok, 2026-11-30) and their fixes

- **P0, PIR (fixed in code and tested).** The range check of the dealer's offset `h` proves it only up to its slack,
  which includes `h = -1`; with `r = V - 1` the opening `z = i + V (h + 1) - r` went negative, wrapped `p61`, and
  every row `i < V - 1` came back as row `i + 1` with no abort, while the module doc claimed a wrong row only with
  probability `(V + 2) / p61`. The opening now adds `V (2^(k-1) + 2)`, which covers the slack, so `0 < z < p61` for
  every accepted `h`; `a_dealer_choosing_h_inside_the_range_slack_cannot_shift_the_row` runs exactly that deviation
  (with the old opening it returns row `i + 1`).
- **P1, comparison (fixed).** At `y = -2048` the dealer-forced one-tick read wrapped to the table's other end, so
  `greater` was not exact on its whole stated domain `|delta| < 2^20`. The domain is now `|delta| <= 2^20 - 2^10`, and
  `route` proves it from public bounds (verified sigmoid outputs in `[0, 1]`, the public bias spread, `TOPK_BIG`)
  before the tournament runs. For Sarvam layer 1 (bias spread 5,032 at `2^16`, recorded in the calibration file) the
bound is `|delta| <= 403,285`, 38% of the domain.
- **Tests tightened.** The ORAM test asserts the opened positions are not the selected experts; the routing scale
  2.5 is read from the checkpoint's `config.json` (with the router's other hyperparameters checked) instead of
  assumed. Not addressed: the open-count test counts `open_all` only (PIR's masked `z` opening goes through
  `open_pair` by design), and PIR's negative tests require an abort without naming the check stage.
- Devin's review could not run (its weekly quota was exhausted).

## Open

- `oram` at full Sarvam scale does not fit three custodians on one box (about 13 GB per replicated share per
  custodian); it is measured at Sarvam expert dimensions with fewer experts.
- The public-weight GEMM is an `i128` field loop; the int8 limb GEMM of `layer.rs` (`IntProj`) and the GPU GEMM are
  the strongest variants and are not wired in, so dlsn's local cost is still above its floor (the split-`i64` loop is about 10x faster than the first `i128` one).
- No timing-quality run yet: every box was loaded (ryzen_hx370 40-70, epyc_milan 198, i9_12900 32). The dispatcher's `--timing`
  queue with `--boxes ryzen_hx370` is the next step for the times; bytes and rounds above are exact.
- The client's input is authenticated by `auth3` of each custodian's share (as `dark_attention_3proc`), not the
  masked-input protocol of the Bonsai layer, so a corrupt custodian can shift the layer's input undetected.
- The top-k is the k-round tournament (`k ceil(log2 E)` levels, 743 rounds of the stub's 1,112); a bitonic or
  all-pairs-rank variant trading gates for rounds is not built.
- Hy4-flash (512 experts, Engram tables of about `2^23.3` rows) is costed, not run.
