# Probe: dark inference on current MoE checkpoints (routing, ORAM, PIR, batch union)

Lane `probe-moe`. Scripts: `spikes/moe_routing_capture.py` (router decisions of a stock checkpoint),
`spikes/moe_routing_analysis.py` (load, leakage bounds, batch-union coverage), `spikes/moe_dark_cost_model.py` (one
cost model for every scheme). Source ideas: square-root ORAM over experts (idea a) and 3-server DPF-PIR plus
cross-request batch-union routing (idea b), from the outside model's raw proposals.

## Verdicts

| Idea | Verdict | Deciding number (per token, per MoE layer, Sarvam-30B, GPU custodian, 10 Gbit/s) |
|---|---|---|
| (a) epoch-shuffled square-root ORAM over experts | **kill** | the reshuffle moves at least `8 k |expert|` = 604 MB per token, against 2.3 MB for the scheme below; 707 ms against 147 ms |
| (b1) expert fetch by 3-server DPF-PIR | **kill** for expert weights | the PIR answer is an additive sharing of a weight block; multiplying it by a replicated-shared activation needs it resharded, 1.2 GB per token; 1,112 ms against 147 ms |
| (b2) cross-request batch-union routing with dummy padding | measurement running | see "Batch union" |
| dense linear, sparse nonlinear (`dlsn`, found here) | **promote** | leaks no routing and costs 147 ms against 142 ms for the routing-leaking evaluation, because the 3-custodian path pays for spline gates, not for local weight reads |

## Models

Current open MoE releases (configs read from the Hugging Face repos, 2026-11-30):

| Model | Total / active | Routed experts, top-k, shared | Router | Expert shape | MoE layers |
|---|---|---|---|---|---|
| Sarvam-30B (`sarvamai/sarvam-30b`, FP8 release used here) | 32.2B / 2.4B | 128, top-6, 1 shared | sigmoid scores, selection-only expert bias, top-k renormalised, x2.5 | 4096 -> 1024 -> 4096 | 18 of 19 |
| Tencent Hy4-flash (`tencent/Hy4-flash`) | 220B (incl. 64B Engram n-gram tables) / 12B | 512, top-16, 1 shared | sigmoid, expert bias, renormalised, x4.0 | latent 1536 -> 1536 -> 1536 | 41 of 42 |
| KRAFTON Raon-1-mini (`KRAFTON/Raon-1-mini`) | 28.8B / 4.3B | 128, top-6, 1 shared | sigmoid, renormalised | 2560 -> 1088 | 24 of 25 |

Every one uses the same router family: one sigmoid per expert (no softmax across experts), an additive bias that
only affects selection, top-k, renormalisation of the k selected scores, and one always-on shared expert. In MPC this
is `E` sigmoid gates plus a top-k network over `E` secret scores. Sarvam-30B is measured here: it is in
`transformers`, small enough to stream on a CPU box, and has the fine-grained 128-expert top-6 layout of this
generation. Hy4-flash is priced with the same model at its real sizes, to see whether conclusions hold at 512 experts.

## The cost model (`spikes/moe_dark_cost_model.py`)

Per token, per MoE layer, per custodian. Measured constants come from the Bonsai layer-0 three-custodian run
(`validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`, 48 tokens, 8 threads): one SwiGLU element (spline,
truncations, Beaver product) costs 17.6 us and 1,304 B sent by custodian 0; the local share-times-public-weight
projection runs at 5.1 GMAC/s on CPU. The GPU rate, 1.75e12 MAC/s, is modelled from the measured `gemm_i8.comp`
byte-product rate (1.4e13/s, `notes/gpu-fhe-rx6750xt.md`) at 8 byte products per Fp61-share x int8 MAC. Modelled,
not measured: 16 B per resharded element (value and MAC share), the routing network priced as one spline gate per
sigmoid and per comparison (`E + k (E - 1)` gates), weight reads at 432 GB/s (GPU) or 100 GB/s (CPU), the link.

Schemes:

- `leaky`: route in 3PC, open the k ids, evaluate those experts. Reference; it leaks routing.
- `dense`: evaluate every expert including its SwiGLU, weight the outputs by the secret gate vector.
- `dlsn`: every expert's gate and up pre-activations computed locally (public weights times shares, 0 B); a secret
  one-hot `O` (k x E) from the top-k network picks the k selected rows (`O G`, a secret-times-secret product,
  `2 k f` elements resharded); SwiGLU on those rows only; the weighted hidden rows are scattered back to expert
  slots (`O^T diag(w) H`, `E f` elements resharded); the down projection is again local over all experts.
- `oram`: idea (a), priced generously (below).
- `pir`: idea (b1).
- `union`: idea (b2): the union `U` of a batch's expert sets is opened; each token's choice inside `U` stays
  secret, so it is `dlsn` over `|U|` experts.

Results at 10 Gbit/s, `T = 1` (ms; wire MB is the scheme's own traffic, the SwiGLU and routing gates add 10.5 MB for
Sarvam and 45.4 MB for Hy4-flash to every sparse scheme):

| Scheme | Sarvam GPU | Sarvam CPU | Sarvam wire MB | Hy4-flash GPU | Hy4-flash CPU | Hy4-flash wire MB |
|---|---:|---:|---:|---:|---:|---:|
| leaky | 142 | 159 | 0 | 613 | 636 | 0 |
| dense | 2,351 | 2,666 | 8.4 | 14,040 | 14,743 | 12.6 |
| dlsn | 147 | 462 | 2.3 | 632 | 1,340 | 13.4 |
| oram (best shelter) | 707 | 978 | 628 | 1,528 | 2,124 | 972 |
| pir | 1,112 | 1,362 | 1,208 | 2,070 | 3,507 | 1,812 |

What the table says: in the three-custodian setting the expensive resource is the spline gate, not reading
weights. The routed SwiGLU of 7 x 1,024 elements plus 890 routing gates is 142 ms; reading every expert of a layer on
the GPU is 3.7 ms. Selecting before the nonlinearity (dlsn) keeps the gate count of the leaky scheme and pays only
for local reads and two reshares. Dense evaluation is 16x worse because it pays gates for every expert.

## (a) Square-root ORAM over experts: kill

The source proposes reshuffling the experts every `sqrt(E)` tokens with an `sqrt(E)`-slot shelter, reading `k`
fetched plus all shelter experts per token, and expects a 5.3x cut against touching every weight.

- **The epoch is `s/k` tokens, not `sqrt(E)`.** Every token makes `k` accesses, and the shelter of `s` slots is full
  after `s` accesses. With the source's own `k = 4`, `s = 8` that is 2 tokens per reshuffle.
- **The reshuffle moves the table.** The reshuffled table has to be secret-shared and re-randomised; any 3PC
  shuffle sends at least one full table (`c_shuf = 1`, a lower bound; a replicated-share shuffle composes three
  pairwise permutations, `c_shuf = 3`). Per token that is at least `c_shuf * 8 B * E * |expert| * k / s`; at the
  largest useful shelter `s = E` it is `8 k |expert|` = 604 MB (Sarvam) and 906 MB (Hy4-flash) per layer. The
  shuffle is input-independent and can run offline, but it uses the same links: offline bytes per token are counted
  in this repo like online ones.
- **What it saves is cheap here.** It avoids local reads of `E - k - s` expert blocks, 3.7 ms per token per layer on
  a GPU custodian.

The optimum over the shelter size (total time, not wire only) for every link speed and device:

| | 10 Gbit/s | 100 Gbit/s | 400 Gbit/s |
|---|---:|---:|---:|
| Sarvam GPU: dlsn / oram (`c_shuf = 1`) | 147 / 707 | 146 / 254 | 146 / 199 |
| Sarvam CPU: dlsn / oram (`c_shuf = 1`) | 462 / 978 | 461 / 407 | 460 / 283 |
| Sarvam CPU: dlsn / oram (`c_shuf = 3`, 16 B elements) | | 461 / 766 | 460 / 462 |
| Hy4 CPU: dlsn / oram (`c_shuf = 3`, 16 B elements) | | 1,330 / 1,752 | 1,330 / 1,192 |

ORAM wins only on CPU-only custodians with 400 Gbit/s links, where the local CPU GEMM (5.1 GMAC/s) makes dlsn's
dense reads expensive, and loses whenever a custodian has a GPU.

What would change the verdict: experts much smaller than a dense table read is expensive, the product-key / PEER
regime (`E` around 10^6 single-neuron experts) or lookup tables like Hy4-flash's 64B Engram n-gram tables, where
`E |expert|` per token is the dominant term and the shelter scan is short. That is a different object from the
routed FFN experts priced here.

## (b1) Expert fetch by DPF-PIR: kill for expert weights

A 3-server DPF-PIR over the expert table returns each custodian an additive share `W^(c) = sum_e b_e^(c) W_e` of the
selected block. The activation is in replicated shares: custodian `c` holds `x_c, x_{c+1}` and can form
`(x_c + x_{c+1}) W^(c)`, but the term `x_{c+2} W^(c)` needs either `x_{c+2}` (which would give `c` the whole
activation) or the block resharded, `k |expert|` elements per token (1.2 GB for Sarvam). The scan itself is cheap
(the source's "<0.9 ms per layer" is about right for a table in VRAM, though Sarvam's 29 GB of experts and Hy4's
149 GB do not fit a 12 GB card). Resharding the fetched weights is what kills it; a GPU scan measurement would not
change the verdict, so none was run.

Where PIR does fit: lookups whose result is added, not multiplied by a secret activation. An embedding row or an
Engram n-gram row enters the residual stream linearly, so its additive share needs one reshare of `d` elements per
lookup. Hy4-flash puts 64B parameters in such tables (layers 2, 12, 22, 32; 2 n-gram orders x 8 heads, about 10.3M
rows each). Pricing that (DPF evaluations over 10.3M-row domains, 64 lookups per token, table scan per batch step) is
the open question for PIR, not expert fetch.

## (b2) Batch-union routing

Measurement running (Sarvam-30B, six-domain corpus). Kill criterion, fixed before the data: killed if, at every
batch size `T` where the 16-step victim-domain excess (bound minus permuted-label null) is below 0.05 bits,
`E / mean |U|` is below 1.5. Independently of the leak, the cost model caps what it can save: the union only shrinks
dlsn's local reads, which are 2.5% of the GPU custodian's per-layer time and 69% of the CPU custodian's.

## Routing statistics and leakage (Sarvam-30B)

Measurement running.

## Which fits the three-custodian setting

dlsn. Build plan, small: the selection `O G` and the scatter `O^T diag(w) H` are secret-times-secret products of the
kind `Party::rss_matmul` already does (`notes/rss-weights.md`), with the one-hot in the weight operand's place, and
they fit the existing batched Freivalds check. The routing network is `E` sigmoid splines and a top-k over secret
scores (`k (E - 1)` comparisons as priced; a bitonic top-k would cut the rounds). The open question for dlsn is the
custodian device: on CPU its dense local reads cost 2.9x the leaky scheme (Sarvam), on a GPU 1.04x, but Sarvam's
experts (29 GB int8) do not fit one 12 GB card.
