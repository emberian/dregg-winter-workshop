# How much does checking a whole Bonsai answer cost?

16 December 2026 · AMD Radeon 890M and Ryzen AI 9 HX PRO 370 · warm synchronized medians

Native Vulkan generated 16 greedy tokens in about 1.64 seconds. Replaying the answer in batches was faster on that fixture, but **batching changed two honest answers on twelve other prompts**. Those timings characterize an alternate numerical computation. The standalone Vulkan checker regenerates the answer with the reference schedule. The portable arithmetic admitted a different experiment with bit-identical batching.

[Co-design results](arithmetic-and-evidence.md) · [Exact decision certificate](cox-decision.md) · [Recurrent memory experiment](../../scripts/epoch27/rollback.md)

## Common workload

The public [Ternary Bonsai 2.5 27B PTQ1_0 MTP checkpoint](https://huggingface.co/prism-ml/Ternary-Bonsai-2.5-27B-GGUF/tree/28a7093cc25bc151cc2b284c5570f12ce343fdcf) has SHA-256 `e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431`. We used the complete 64-layer trunk, all 48 recurrent and 16 attention layers, final normalization, and the 248,320-way head. The 65th block is the optional MTP drafter, enabled only for speculative tests. The fixed prompt IDs are `760 6511 314 9338 369`. The first five greedy IDs are `11751 13 248046 198 248045`. We continue through EOS to make the length fixed. Five draws consume nine input positions. Sixteen draws consume twenty.

The timed comparisons below pair each variant with its own clear implementation. Context management, arithmetic and scheduling differ across implementations. Use total wall time through the final check or queue drain. The short repeated runs on a shared machine characterize these fixtures and do not establish a service latency distribution.

## Native Vulkan, open weights

[Plain generation](epoch27-clear-vulkan.json) using the Prism llama.cpp fork offloaded all trunk blocks and the readout, synchronized after each draw, checked finite values and scanned the vocabulary. A separate control with no instrumentation took 577 ms for five draws and 1,655 ms for sixteen, roughly 10 tokens/s after prefill. The pinned CPU and Vulkan greedy fixtures agreed.

### Capture during generation

[All trials and digests](epoch27-vulkan-receipt.json) · [recorder](../../scripts/epoch27/vulkan_receipt.cpp)

| Draws | Clear | Serial SHA-256 | Two-slot CPU queue | Extra wall time with queue |
|---:|---:|---:|---:|---:|
| 5 | 554.48 ms | 575.64 ms | 575.48 ms | 3.79% |
| 16 | 1,643.53 ms | 1,700.03 ms | 1,654.32 ms | 0.66% |

The runner alternates order for four measured repetitions per arm. Every recorded logit digest matched the clear warmup. Both schedules agreed on a digest covering all 64 layer input rows at each position, final hidden row per draw, full logits, checkpoint, prompt and draws. The CPU hashes an immutable buffer while the next GPU step runs. At 16 draws the worker did 55.4 ms of hashing with a 3.1 ms final drain. The 10.8 ms median increment fits inside run-to-run variation. Short answers showed little overlap benefit.

Capture raised the Vulkan compute buffer reservation from 262.50 to 619.75 MiB. Two host buffers reserve another 15,134,720 bytes combined. A 32-byte digest binds the supplied record. A dishonest provider can choose a different record. Digest equality cannot show the provider used particular weights, or prove a transition. This recorder has no authenticated random openings yet.

### When does batched replay implement the same function?

[Replay measurements](epoch27-vulkan-replay.json) · [verifier and benchmarks](../../scripts/epoch27/vulkan_replay.cpp)

Concatenate the prompt and every claimed token except the last. Check logits from the final prompt position onward against **every** claimed token, including the last. The batched verifier needs the public weights. The answer itself supplies all the candidate input tokens.

| Draws | Replay schedule | Matched serial generation | Batched replay | Replay / generation | Largest absolute logit difference |
|---:|---|---:|---:|---:|---:|
| 5 | All 9 positions | 608 ms | 997 ms | 1.64× | 0.203 |
| 5 | Prompt then 4 | 618 ms | 375 ms | 0.61× | 0.133 |
| 16 | All 20 positions | 1,663 ms | 1,043 ms | 0.63× | 1.205 |
| 16 | Prompt then ≤8 | 1,755 ms | 764 ms | 0.44× | 0.214 |
| 16 | Prompt then ≤4 | 1,729 ms | 807 ms | 0.47× | 1.227 |
| 64 | Prompt then ≤8 | 6,420 ms | 2,247 ms | 0.35× | 0.214 |

The native Vulkan source at `10b5d71239847277619548bc1b3fc952d408822e` sets `mul_mat_vec_max_cols` to eight in `ggml-vulkan-types.h`. The dispatcher in `ggml-vulkan.cpp` uses that cutoff when selecting its multi-column matrix-vector path. This is a plausible reason why nine positions in one call were so much slower than five followed by four. The measurements do not isolate kernel selection from other batch-dependent costs.

On this one prompt all six schedules recovered the expected greedy IDs and rejected changed first, middle and final IDs. For the 64-draw, eight-row schedule, 15,644,064 of 15,892,480 logits differed bitwise. Two alternating warm trials gave **1.35×** generation time including replay. The checker can work on another machine, but that machine still needs the public model and the prompt. Only the first 16 tokens are independently pinned in the harness. The longer comparison uses sequential native decoding as the oracle. The observed maximum deviation cannot certify any future answer. For a binding contract, specify the arithmetic, row grouping, state updates, tie rule and complete sampler, or use an exact deterministic replay path. [Portable replay](../../scripts/epoch27/teacher.rs) checked every 16-draw logit digest. Verifying output consistency says nothing about whether the provider used an alternate model to find the answer.

The [varied-prompt control](epoch27-vulkan-varied.json) used 24 draws on twelve prompts. The coffee prompt diverged at draw 20, with token 11190 ahead by 0.0550 on the original schedule and 46368 ahead by 0.0242 on the batched schedule. The garden prompt diverged at draw 2. Each result reproduced on its own schedule, and replay with one-row suffixes matched the original logits bit for bit in both cases. Shortening the coffee suffix changed the result even on the same prefix. The standalone checker uses the original prefill, then one row per decision. Forced multirow claim checks are refused. This is the test oracle for that pinned native engine, not a general requirement on other verifiers.

The [exact portable experiment](epoch27-teacher-exact.json) used these two prompts and a third control. Across 72 greedy draws and 90 input positions, all 17,879,040 logit words and 29,491,200 reconstructed layer output words matched bit for bit. Internal KV and recurrent storage were not compared directly. Both edited claims failed at the intended decision. Batched projection calls fell from 6,144 to 256 per prompt, but on this CPU replay took 21.45–22.66 s against 20.68–21.96 s sequentially. Both arms included instrumentation. No speedup.

## Portable 27B computation with private checks

[Trial data](epoch27-matched.json) · [driver](../../scripts/epoch27/driver.rs) · [report](../../scripts/epoch27/matched.py)

Each pair uses the same ChunkBuf window of eight, ColMaxNorm7 scales, ten-bit activations and packed CPU matrix scans. There are 256 trunk projections per pass, 1,280 calls and 2,304 projected rows per request. All 21 generations matched the pinned activation and logit transcript `71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691`. Timers cover fresh state, prefill, dependent decodes, local nonlinearities, projection IPC, the vocabulary head, greedy decisions and transcript construction. They exclude model load, preparation, plan pinning and the final comparison with the known transcript. Each pair uses a warmup followed by three trials per arm in alternating pairs. CPU load changed between pairs.

| Five draws on cores 0–7 | Matched clear | Checked | Warm ratio |
|---|---:|---:|---:|
| Clear activations with [masked authentication tags](../../scripts/epoch27/masked_pilot.rs) | 5.839 s | 5.988 s | 1.025× |
| Buyer-masked projections with one [isolated scan worker](../../scripts/epoch27/buyer.rs) | 3.706 s | 4.053 s | 1.094× |
| [Five masked M31 tags in the ternary matrix](../../scripts/epoch27/trit_tags.rs) | 2.977 s | 3.095 s | 1.039× |

* The first pair isolates the cost of generating and checking one M31 tag per row in a single helper. Private checking takes about 124 ms. The setup took 45.62 s, including 17.82 s preparing tags. A real designated verifier needs to protect its key, authenticate setup, obtain the projection inputs and answers, and enforce the transitions. The clear helper sees the inputs. Repeating the same request with the same weights cannot establish freshness or detect reuse of a correct answer.
* The second pair sends only masked activations to an isolated worker. The buyer checks four private projections before unmasking. Clear scans stay in the buyer. Preparing four complete inventories took 12.45 s inside 44.52 s total setup. **Charge about 3.11 s of consumable work per request**, even with a warm service. Preparation requires the weights. The buyer sends 77,859,328 bytes and receives 140,378,112 bytes per request. At 100 Mbit/s these sequential transfers alone take 17.46 s, before 1,280 round trips. The experiment used local pipes. An ordinary phone would face both this transport cost and large local computation.
* The third pair compiles the tags into 100 balanced-ternary columns padded to 112. The integer inference kernel computes them in the same scan. Its 14.94 s of setup produced an additional 62,562,304 packed bytes on top of 6,287,392,768. The 3.94% overhead includes the private check locally. The helper sees all secrets and outputs. The [construction and limits](arithmetic-and-evidence.md) explain why this is an arithmetic measurement.
* The 4.05 s masked request still costs roughly 7.3 times the 0.55 s native Vulkan request before stock or networking. That is a deployment comparison across arithmetic contracts. The earlier [encrypted BSGS run](epoch27.md) reproduced the same portable transcript. Its estimated 12.68 s generation after removing timed controls was about 23 native Vulkan request times, with different scheduling and setup. Both approaches leave nonlinear operations with the buyer. Neither measures a single-server encrypted whole transformer.

## Single-server FHE and CPU/GPU overlap

[Full timing records](pipeline-ffn.json) · [pipeline](../../hfhss/crates/dark-pouw/examples/pipeline_ffn.rs) · [arithmetic and security scope](vfhe-ffn.md)

The encrypted path supports a three-block polynomial FFN fixture with public coefficients, 64 input and output channels, width 128 and 9,216 packed positions. The clear control uses the same inputs, affine maps, biases, elementwise products and residuals in tiled Vulkan FP32. These are synthetic blocks without attention, recurrent state or token generation.

| Warm wall through synchronized readback | Configuration A | Configuration B |
|---|---:|---:|
| Clear FP32 | 1.295 ms | 1.253 ms |
| Encrypted evaluation, final readback | 719.8 ms | 772.9 ms |
| Encrypted with three readbacks and serial checking | 3,008.8 ms | 3,299.0 ms |
| Encrypted with three readbacks and pipelined checking | 2,586.6 ms | 2,960.9 ms |
| Reduction from overlap | 14.0% | 10.2% |
| Pipelined / clear | 1,998× | 2,363× |

The GPU continues with block i+1 while the CPU checks a private copy of block i. The checker always starts from the last verified prefix. All six paired trials improved. The host recorded 361–525 ms of verification during GPU fence waits. Integrated graphics and CPU contend for resources. Reserving another host core did not help. There is still a roughly **556×** gap in A before any checking. Eliminating verification entirely could not deliver a twofold target for these kernels.

The clear control used a separate block of twenty warm samples. Encrypted modes rotated order for three trials each. All encrypted results matched the reference encrypted residues and metadata. One changed middle word was rejected. FP32 maximum absolute error against FP64 was 1.65e−7. The larger observed decrypted error was 3.54e−4. Timings exclude setup, uploads, networking, independent controls, final session budget check and decryption. Key generation plus encryption took 121–132 ms and decryption took 31–32 ms separately. Transferring all encrypted boundaries would cost 160,432,128 bytes. The CPU checker is a local implementation of the private verifier. This benchmark does not release a result on its own. The independent checked-decryption control repeats verification once.

## TPU status and reproduction

The [previous physical v5e session](tpu-bonsai.md) measured kernels. For the full model we use the pinned [GwenTsang engine](https://github.com/GwenTsang/bonsai-tpu/tree/8345ca30e4d4664c35d2f27805b7932b04dd1cac) externally and remove the optional MTP block from the trunk count. The [four full programs compiled](epoch27-tpu-compile.json) for one v5e using JAX 0.12.0.1. The compiler reported 7.63 GB of arguments, 139 MB temporary for decode and 142 MB for decode with traces. Compilation gives neither device speed nor numerical agreement. TPU traces cover post-layer outputs and full logits for every position. The benchmark consumes the prompt one row at a time in the three matched arms. A separate 32-row padded prefill checks the batched arithmetic.

* Build the Rust helpers with `scripts/epoch27/build "$bin"`, then run `scripts/epoch27/run "$bin" "$model" "$new_private_dir" matched` on Linux with bubblewrap, GNU time, sufficient memory and the resource wrapper. Use a fresh directory. The runner checks the GGUF hash and every transcript.
* For native Vulkan use the matching Prism fork, verify the GGUF SHA-256, then follow the compile commands in [clear_vulkan.cpp](../../scripts/epoch27/clear_vulkan.cpp), [vulkan_receipt.cpp](../../scripts/epoch27/vulkan_receipt.cpp) and [vulkan_replay.cpp](../../scripts/epoch27/vulkan_replay.cpp). Check the loader log for full GPU offload. Use `REPLAY_CHUNK=8` only for batch diagnostics. For standalone verification leave it unset or use 1.
* Run `cargo run --locked --release -p dark-pouw --example pipeline_ffn -- 3 12` on a compatible Vulkan host with glslc and twelve available cores. The recorded affinity settings are in the JSON.
* Put the pinned upstream checkout on PYTHONPATH. [tpu_compile.py](../../scripts/epoch27/tpu_compile.py) describes the GGUF and compiles from shapes on a Linux CPU with libtpu. [tpu_model.py](../../scripts/epoch27/tpu_model.py) runs the actual checkpoint on a TPU. Host control tests with synthetic typed outputs exercised serial and pipelined hashing plus first and last answer mutations at five and sixteen draws.


### How much can the compiler tell us?

[Inspect the schedule](../../scripts/epoch27/tpu_schedule.py) · [Full AOT result](epoch27-tpu-schedule.json) · [Compiler calibration](epoch27-tpu-calibration.json)

The four optimized programs each retain all 257 packed projection calls. The decode schedule passes 6,399,590,400 bytes of codes and 399,974,400 bytes of scales, without a standalone HBM expansion to int8. The compiler schedules 175 of 225 explicit weight transfer intervals across at least one intervening projection. That is an overlap opportunity. Instruction order does not establish a device timeline.

The [calibration script](../../scripts/epoch27/tpu_calibrate.py) recompiles the shapes from [the v5e run](tpu-vfhe-v5e.json) with JAX 0.12.0.1. Argument and temporary byte counts agreed on all 34 rows. Fused gate/up at 256 and 1,024 columns per tile had identical summed entry hints of 19,001 cycles, but measured 627.55 and 360.90 μs. The down projection had identical 22,159-cycle hints, yet measured 383.10 and 264.47 μs. The hint sum omits work inside custom calls. Treat it as a compiler diagnostic.

[Wider 5,120-column tiles](../../scripts/epoch27/tpu_tiles.py) reduce trunk grid iterations from 6,784 to 5,312 at fixed weight volume. The CPU interpreter changed 7,204 of 10,240 FP32 decode entries in two synthetic controls. This makes the proposed geometry an alternate numerical implementation until agreement is established for the intended semantics. [The driver](../../scripts/epoch27/tpu_model.py) also supports a device loop without per-token host dispatch. Neither has whole-model silicon timings. The [C127 traffic model](../../scripts/epoch27/tpu_fhe_budget.py) is conditional on which buffers actually cross HBM. The [clear FFN control](../../scripts/epoch27/tpu_clear_ffn.py) matches the Rust coefficient digest, uses the same deterministic input and requires PyCryptodome. Its local CPU control ran, TPU timing remains unmeasured.
