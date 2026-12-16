# What should a 27B buyer purchase?

The [matched follow-up](whole-bonsai.md) pairs the isolated buyer with its clear scan and measures native GPU generation, receipt capture and batched verification.

The most useful boundary is **verified preparation followed by interchangeable scans**. A buyer can test the key-specific correction without sending an activation or reading the decryption key. The current service doesn't sell that artifact. A signed offer, a delivery check and a recovery policy must agree on what changed hands.

The [whole-model comparison](epoch27.md) measured the arithmetic. This follow-up checks how the buyer, worker, meter and network fit together. It uses the same pinned 27B GGUF. No live service, chain or balance changed.

## Two buyer options without a supplier

**Keep the expensive public tables near the worker.** In BSGS the buyer needs an authenticated private verifier. The public model and compiled operator can be shared. A key-specific correction can be provisioned before any prompt. A worker that learns the private verifier can defeat it.

I checked the 256 matrices for all nine live positions by setting the input term of the verification equation to zero. If the delivered mask is M, the existing check is now ρ·M = c₀·shift(K). The [inventory check](../../scripts/epoch27/check_inventory.rs) never encrypts zero. It evaluates a linear relation using only the public upload and buyer-private records. All 2,304 rows passed, covering 280,756,224 bytes of M. The honest checks took 0.996 s in memory. Loading and decoding the local records, checking and running the negative controls took 22.65 s. Each disposable record then rejected one altered case, split evenly between a changed cell, cancelling changes across rows, the other key and the wrong offset. All 256 retired. These checks used a completed local fixture and establish arithmetic consistency only. They do not authorize a payment.

**Alternatively, keep the masks entirely on the buyer.** The new [buyer helper](../../scripts/epoch27/buyer.rs) computes a fresh r and rW for each row of each delegated matrix. A separate sandboxed worker receives x+r and returns (x+r)W over M31. The buyer checks four private projections on each masked pair before subtracting rW. The seed and correction are removed from the queue before dispatch. This workload consumes all nine rows, including five prompt positions in one pass. The worker receives no mask inventory. The sparse-window BSGS and supplier arms use different protocols.

| Local test on cores 6–11 | All scans delegated | Mixer outputs on buyer |
|---|---:|---:|
| Model projection calls audited | 1,280 | 1,280 |
| Requests to isolated worker | 1,280 | 960 |
| Bytes sent to worker | 77,859,328 | 63,702,912 |
| Bytes returned | 140,378,112 | 128,581,632 |
| Preparation until ready | 29.14 s | 28.45 s |
| Median of four decode steps excluding the independent audit | 0.428 s | 0.462 s |
| Wall time including load, reference audits and process startup | 42.92 s | 42.73 s |

Both matched every projection and the complete transcript. A clean rerun of the all-delegated arm through the command wrapper took 43.01 s including audits. The matching local reference took 11.16 s including model load, 7.96 s in generation. The buyer still performs an equivalent local product per mask. This can shift work out of the interaction, but the cold buyer does less work by running locally. See the [same-scan control](epoch27-bootstrap.md) and [measured data](epoch27.json). No conclusion about battery use, WAN latency or total compute saving follows from the warm measurements.

## Round trips and drafting

The [link calculator](../../scripts/epoch27/latency.py) checks both measured M31 traces and the earlier 58-bit and 64-bit traces. With 20 ms of propagation per serial request and symmetric 100 Mbps service, transport alone costs 8.64 s per compact BSGS decode row, or 7.06 s on the four-byte buyer-mask path. Moving the 64 mixer output matrices to the buyer uses 420 MiB of raw PTQ1 tensors and removes 64 dependent calls per position. The modeled M31 transport falls to 5.55 s. The implementation retains the complete GGUF for auditing and the worker loads all matrices. This is a placement experiment, not a 420 MiB client. Neither link was physically emulated.

The [MTP comparison](../../scripts/epoch27/mtp.rs) loaded the released Q4_0 block 64 and compared platform greedy decoding against platform speculative decoding. It checks exact token IDs, final-logit bits and GDN rollback. T is the verification width. The projected request counts below assume one limb, R=8 packing and local vocabulary projections. Padded rows are charged even when drafts fail. The MTP runs themselves are local.

| Fixture | T | Accepted drafts | Decode rounds | Trunk calls | Padded trunk rows | Extra calls if draft remote |
|---|---:|---:|---:|---:|---:|---:|
| France, five outputs, greedy | 1 | — | 4 | 1,280 | 12 | 0 |
| France, five outputs | 4 | 2/4 | 2 | 768 | 16 | 25 |
| Initial token 760, seventeen outputs, greedy | 1 | — | 16 | 4,352 | 17 | 0 |
| Initial token 760, seventeen outputs | 2 | 7/8 | 9 | 2,560 | 20 | 45 |
| Initial token 760, seventeen outputs | 4 | 11/13 | 5 | 1,536 | 24 | 70 |
| Initial token 760, seventeen outputs | 8 | 13/19 | 3 | 1,024 | 32 | 100 |

All four comparisons passed with one rollback each. The speculative runs were slower in local computation. At the example link, four-wide compact trunk verification with local drafting needs more than 2.22 outputs per decode round to reduce transport alone. France emitted 2.0 and the longer fixture emitted 3.2. This is a reason to measure the drafter and link together. Neither fixture is representative of arbitrary chat. The current CLI rejects MTP with portable verifiable-token execution and can issue additional key uploads for remote drafts. A local drafter and a verified portable target still need integration.

The [fidelity experiment](../../scripts/epoch27/quality.rs) also compared the portable ten-bit path against the GGUF's original ternary weights and f16 scales, FP32 states and platform arithmetic. Both runs followed the same quantized greedy prefixes. Across the 248,320 logits per step, France matched 5/5 greedy choices with 49/50 top-ten hits. The longer fixture matched 17/17 with 169/170 hits. The lowest observed logit cosine was 0.9998629216. These checks change multiple numerical conventions together. They do not establish agreement on other prompts.

## Conditions for a paid service

1. **Admission before funding.** The existing 2B service has 96 calls per step, 24 per payment group and different traffic limits. The [privacy review](epoch27-privacy.md) explains why a single 27B row exceeds both traffic caps. A service profile must agree on the checkpoint, precision, public batch shape, mask windows, key budgets, prompt policy and prices. Do cold preparation outside the voucher deadline.
2. **Binding work to a request.** The [transport discriminator](../../scripts/epoch27/transport.md) found the existing BSGS geometry would exceed the HTTP session limit at the fifth projection. One gate/up table alone would require 57.375 GiB if materialized by the current commitment path. Test opcodes and signed-frame checks are offline. No fallback to a differently priced or unverified method should be implicit.
3. **Separate preparation from usage.** The [meter](../../scripts/epoch27/meter.py) models a separate correction order and four 16-layer scan groups per pass. Five-row prefill and four single-row decodes cost 36 row-group units in total. At a lost acknowledgement after the first 256 calls, the worker may have earned 15 or 20 units. The last voucher can be withheld. The model checks all 1,281 cuts. Units are work counts, not prices or guaranteed payouts.
4. **Crash recovery.** The [SQLite exercise](../../scripts/epoch27/recovery.md) reserves groups of 16 calls before dispatch. Three actual process kills resumed at calls 48, 48 and 64. Stale owners and credential reuse were rejected. These are smaller recovery groups than the proposed payment groups. The scheduler uses synthetic state digests, not live KV reconstruction or settlement.
5. **Public correctness.** A [whole-token proof](epoch27-proof.md) must also bind nonlinear transitions, state, prompt, readout and sampling. A valid private sketch or a self-consistent hash chain is insufficient. The proposed randomized reduction is not implemented end-to-end.

## Reproduce

Use the private host and [build instructions](epoch27.md#reproduce). Each run needs a fresh output directory. The model checks print only the two public test fixtures when run as below.

```sh
swarm-build scripts/epoch27/run "$bin" "$model" "$HOME/mdpool/buyer-new" buyer
swarm-build scripts/epoch27/run "$bin" "$model" "$HOME/mdpool/mixer-new" mixer
swarm-build "$bin/quality" "$model"
swarm-build "$bin/quality" "$model" 17 760
swarm-build "$bin/mtp" "$model" 5 4
for t in 2 4 8; do swarm-build "$bin/mtp" "$model" 17 "$t" 760; done
python3 -B scripts/epoch27/latency.py --check --framing buyer
python3 -B scripts/epoch27/meter.py --check --cut 256 --delivery unknown
python3 -B scripts/epoch27/recovery.py --check
python3 -B scripts/epoch27/transport.py -v
```

The transport tests need Python cryptography with ML-DSA-44. The standard epoch run also checks the inventory offline after the live test. Keep raw logs private. The worker now receives only sandbox paths, and its stderr cannot write into buyer logs. Only a separate trusted preflight probe gets the host directory for the access test.
