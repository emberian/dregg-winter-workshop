# What does a model holder gain by buying a projection?

15 December 2026. I would offer **independently replayable evidence** as a distinct deliverable. At the two shapes tested, a buyer who already has the public weights can reproduce the exact integer projection considerably faster than checking its current proof. A client without the weights faces a different decision.

## A controlled comparison

The [probe](compute-reuse.rs) constructs deterministic synthetic PTQ1_0 blocks with nonuniform positive binary16 group scales. It supplies integer activations in [−127,127] as in the [earlier batching study](incremental-inference-sharing.md). The [node default](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L478) permits 10-bit activations. The separate wider control below uses that range. Measurements with actual registered weights remain open.

The [restart path](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/replay.rs#L89) and [paid prover](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5841) use the same grouped integer product. The probe checks exact conversion to and from the centered field, generates a real [replay projection](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs#L1957) with Standard128 OuterLab71, restores the independently supplied input and verifies against pinned weights and local scale tables. Prover and verifier transcript digests must agree. Mutating either input or output must fail. A separate check evaluates the weight polynomial locally at the verifier's actual points and requires the proof's claimed value.

| Output × input | Rows | Local product | Repack + local | Local weight evaluation | Verify | Prove | Weight opening bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 × 256 | 1 | 0.083 | 0.164 | 0.171 | 27.768 | 185.500 | 61,909 |
| 1,024 × 256 | 8 | 0.701 | 0.774 | 0.187 | 29.791 | 177.227 | 61,998 |
| 6,144 × 2,048 | 1 | 3.198 | 6.472 | 5.759 | 194.972 | 1,800.196 | 103,985 |
| 6,144 × 2,048 | 8 | 25.871 | 29.135 | 5.903 | 192.344 | 1,771.581 | 104,003 |

Times in milliseconds on the shared arm64 Mac. Seven-sample medians on warm operands, one proof per row count. The larger weight commitment took another 1,517.515 ms once. The opening column uses the library's weight opening byte count alone. Timing excludes transport, wire decoding, activation quantization, nonlinear layers, sampling, settlement and proof delivery. The verifier starts with decoded data. This experiment establishes no whole-token speedup.

A separate synthetic 248,320 × 2,048 readout took 126.712 ms for one row and 253.559 ms including repacking. This is the registered head's geometry only. No proof was generated for that shape. The [FP32 pass](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5890) that guards the prover took 0.643 ms for the larger single-row fixture. Removing it would save little here and would require preserving its checks.

**Ten-bit control.** With `--ten-bit`, the same probe draws integer inputs from [−511,511]. All four shapes passed the proof, exact output and tampering checks. For the 6,144 × 2,048 matrix, one row took 3.911 ms locally, 5.933 ms for the isolated weight evaluation and 198.582 ms to verify. Eight rows took 25.978 ms locally, 6.086 ms for the weight evaluation and 207.502 ms to verify. This run shared the machine with a Rust build. The two runs agree about which path is cheaper, but they cannot establish a timing difference attributable to activation width.

**Why row count matters.** At the larger shape the local weight evaluation alone costs more than recomputing one output row. Across eight rows it costs less than a quarter of exact recomputation. The next experiment should compare the [open-weight WHIR verifier](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L710) end to end against the fastest exact batched kernel, including all sumcheck and activation checks. A weight evaluation alone cannot replace the verifier. Keep the existing paid transcript and exact model semantics intact. A new method requires its own approved claim and evidence policy.

## Other routes found

* **Operator telemetry.** [Aikwua's epoch ledger](../../aikwua/crates/aikwua-telemetry/src/state_chain.rs#L574) enforces predecessor and nullifier checks. Its [two-tier test](../../aikwua/crates/aikwua-telemetry/tests/prove.rs#L14) exercises a cumulative cap. A provider could publish an independently checked budget alongside an offer. It would still need trusted sensor enrollment and workload attribution. That budget cannot determine how many tokens a buyer accepted.
* **Worker admission.** The [Dragon's Breath TCP triad](../../dragons-breath/crates/dragons-breath-condenser/tests/triad_e2e.rs#L63) uses [tee-verify](../../tee-verify/crates/tee-verify-core/src/lib.rs) with test roots and checks rejection under production roots. Keep platform provenance separate from result correctness. The [hypergraph bridge](../../dragons-breath/crates/dragons-breath-condenser/src/hypergraph_bridge.rs#L108) rejects out-of-range integer lifts. Its field bound must hold before any attempt to map paid projections onto strips.
* **Matrix clients.** [Native barrier tests](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs#L4350) cover paid query gating and [the C++ tests](../../dark-pouw/test-stream-reinspire.cpp#L122) exercise corrupted replies. This is a distinct encrypted service with its own per-query receipt.
* **Restart.** The [encrypted prefix vault](../../hfhss/crates/dark-pouw/src/kv_prefix_vault.rs#L220) stores 3-bit KV codes with side data. The [paid engine](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L2378) compares FP32 cache bits and recurrent state. Reusing the storage primitive requires a lossless state encoding, a separately pinned current checkpoint and identical next-step results after restart.

## Reproduction

Set `BONSAI_MODEL` and `DARK_3PC` to matching warm rlib paths from the same test build. The [arithmetic pool](../../hfhss/crates/dark-3pc-core/src/par.rs#L18) defaults to available CPUs independently of DSIG and Rayon, so this probe also sets its count to two explicitly. Omit `--head-control` for the smaller run.

```sh
out=$(mktemp -d)
rustc --edition 2021 -C codegen-units=1 -C opt-level=2 \
  -L "dependency=$(dirname "$BONSAI_MODEL")" --extern "bonsai_model=$BONSAI_MODEL" \
  --extern "dark_3pc_core=$DARK_3PC" docs/notes/compute-reuse.rs -o "$out/probe"
DSIG_THREADS=2 RAYON_NUM_THREADS=2 "$out/probe" --head-control
```
