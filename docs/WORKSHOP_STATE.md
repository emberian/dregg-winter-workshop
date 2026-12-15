# Winter workshop · 15 December 2026

Price a complete useful operation. For Dreggnet count client, prover, validator and recovery work. For Ethereum and Solana count all bytes and transactions through acceptance. [Design map](foundations/proof-design-map.md) · [System atlas](map/MAP.md)

## One private transfer

Depth 16, two inputs and three outputs. The same native spend statement and 21,672 bytes of circuit messages in both runs. The experimental opening is gated by `row-lab`. The wallet and vault have no new acceptance path.

| Native measurement | Quarter | Shortened row experiment |
|---|---:|---:|
| Seed 23, full proof | 93,656 B | 88,160 B |
| Seed 23, opening | 71,984 B | 66,488 B |
| Sampled words | 27,376 B | 12,528 B |
| Authentication | 28,368 B | 30,960 B |
| Final polynomial or projection | 10,280 B | 18,240 B |
| Other opening messages | 5,960 B | 4,760 B |
| Seeds 23–25, median size | 94,376 B | 88,832 B |
| Same run, median prove / verify | 235 / 5.90 ms | 183 / 5.00 ms |
| Shape model, median / max | 93,896 / 96,200 B | 88,592 / 90,896 B |

These three paired native timings are a smoke test. Repeat with interleaved order and a larger sample before claiming a speedup. The [exact shape model](../dreggference/scripts/quarter_distribution.py) assumes 58 independent uniform draws before any selection or aborts.

**What bought the bytes?** Each sample now opens 32 words, five reconstructed, against a longer clear projection. Fixing 56 unused coordinates of every row to zero lets both sides omit 2,240 bytes from that projection. This consumes masking freedom. The [implementation](../dsig-v2/crates/dsig-binfield/src/row_lab.rs) retains 72 random pad positions per data row, leaving at least 14 after 58 samples. No digest shortening.

[SEAL comparison](../dreggference/evm/COMPARISON.md) reports 79,264–79,456 B and 4,456,311 gas for self-submission, under different assumptions. We still need EVM verification of the full private relation. The prime-field WHIR public-prefix receipt took 2,594,318 gas. Adding even the smallest private messages in the original model put the calldata floor at 4.75M before wiring. Revisit if the encoded relation changes.

## What would make the new opening credible?

1. [Separate the bank claim](foundations/row-argument.md). Sending the proposed mixed lanes reveals an extra bank measurement. [Lean counterexample](../dsig-v2/lean/Dsig/Crypto/MixedLaneDisclosure.lean) rules out generic hiding for those messages. The experiment instead draws η after the lane messages.
2. [Prove the masks work together](notes/veil-hiding.md). A fixed-coin test matches the algebraic views of two witnesses for a small word-and-wiring circuit with Quarter parameters. The [translation theorem](../dsig-v2/lean/Dsig/Crypto/JointMaskTranslation.lean) gives distribution equality given a checked linear map. Instantiate it for the spend including Keccak, mask-bank and earlier batch rounds. Bound rank failures and account for Merkle observations, adaptive challenges and aborts.
3. [Conditional error budget](../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean) gives 130.71 bits under the stated reductions. Establish list consistency through the earlier claims and justify the grinding credit before treating this as Standard128. Match the executable word bank to the byte verifier in Lean, whose current theorem assumes no word claim.

## Alternatives worth keeping distinct

* [Two-stage accounting](notes/quarter-stages.md) and [binary WHIR](notes/binary-rate-switch.md). Include the authenticated projection needed to reconstruct omitted words. At 456 transmitted elements, a second tree has to cost under 15,920 B including all messages. The tested cost model gives 38,747 B. Revisit on longer projections.
* [Limits](notes/proof-limits.md). The old codec sends 27,376 B for 58 distinct samples even with free paths. The new codec changes the equations. Neither is a universal lower bound.
* [EVM arithmetic](notes/evm-convolution.md). A tower-basis product measured 149 gas versus 341 with expanded inputs. Compare whole folds including basis conversions and memory. [Digest widths](foundations/digest-widths.md) explain why a 32-byte hash changes the budget.
* [Private cut-through and recovery](notes/cut-and-recovery.md). Check atomic closure, authorization and recipient recovery before erasing an internal edge.
* [Inference](notes/inference-boundary.md). The stream already seeds the public half of the switching key. Public settlement still needs evidence for the secret-dependent correction.
* [PayWord](notes/payword-collection.md). Workers can verify ticks locally and present a cumulative claim to collect escrow. Price the final claim and restart behavior separately from inference verification. [QSAG](foundations/qsag.md) is a separate aggregation tradeoff.

## dsig-v2 integrations to reconcile

* [Passkey verifier](../panzk/crates/panzk-passkey/src/zk_passkey.rs) links Circle-P256 and the slab. Match the 768-bit link and its challenges to the [Lean budget](../panzk/lean/PanZk/Passkey/ZkPasskeySound.lean) that still describes VOLE.
* [Keygate](../keygate/crates/keygate-broker/src/guardrail.rs) consumes XMSS aggregation. Compare the native trace, prover hints and emitted WOTS wiring on one input, then share the schedule.
* [IR loader](../dsig-v2/crates/dsig-piop/src/ir/loader.rs) and SAT checker have round-trip and differential evidence. Connect Rust decoding to the Lean checker statements.

## Reproduce from the repository root

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-wire -p dsig-slab -p dsig-binfield --lib --features dreggference-wire/row-lab -- row_lab --nocapture --test-threads=1
(cd dreggference/scripts && python3 -m unittest test_quarter_distribution && python3 quarter_distribution.py)
(cd dsig-v2/lean && for f in Dsig/ConcreteSecurity/QuarterRowBound.lean Dsig/Crypto/MixedLaneDisclosure.lean Dsig/Crypto/JointMaskTranslation.lean; do lake env lean -j2 -DwarningAsError=true "$f" || exit 1; done)
```
