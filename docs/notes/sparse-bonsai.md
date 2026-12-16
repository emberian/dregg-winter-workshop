# Catching a quant substitution when the answer stays the same

The provider can commit to this fixture with **32 extra bytes alongside the answer**. Hash the ordered hidden states between layers, then bind those hashes, the exact logits digest, the answer, prompt and execution plan into one root. The auditor can recompute it from an authenticated model. A phone can retain it. The phone still needs a way to obtain independent checking.

I would use two kinds of sampling. Draw a few layers to catch widespread changes quickly. Independently draw occasional complete requests to catch isolated changes. Retain the ability to dispute a single calculation in either case.

See [the batch scheduler, Lean guarantees and checksum experiments](bonsai-signals.md) for the subsequent implementation and its limits.

## What actually failed

The [sparse audit example](../../dreggference/crates/dreggference-node/examples/sparse_audit.rs) ran the entire Bonsai 2.5 27B fixture on December 16. Five prompt tokens followed by five greedy draws gave nine consumed positions. Every run crossed the ChunkBuf flush at position eight. The checker reconstructed each layer from position zero with the pinned 10-bit ColMaxNorm7 projections and portable nonlinear arithmetic. It checked the embedding and readout separately. The vocabulary head was unchanged in the substitution trials.

| Provider calculation | Greedy tokens matching | Identical logit digest | Failing layer transitions |
|---|---:|---|---:|
| Pinned | 5/5 | Yes | 0/64 |
| 8-bit trunk activations | 5/5 | No | 64/64 |
| Dropped five fraction bits of every stored PTQ1_0 trunk group scale | 5/5 | No | 64/64 |
| 8-bit activations only in layer 37 | 5/5 | No | 1/64 |

The group-scale experiment modifies the weight values in memory. It does not measure the cost of a commercial quant or establish that other quants change every layer. All outcomes use one public fixture. A protocol can establish consistency of the committed computation. A provider with an exact cached trace can return it, and a provider is free to use any implementation that produces the identical committed values.

The first shared-host trial measured a median **125–126 ms** per isolated layer and **139–166 ms** for the endpoints with the GGUF and model plan already loaded. A slower archive run measured 310–311 ms and 436–453 ms, respectively. Each timing covers the entire prefix. Both runs tested every layer in every variant. A random check missed the isolated error in both runs. Exhaustive checking established the exact number of invalid transitions for these records.

## Why the second check can be small

Let H[i] be a digest of the complete residual stream entering layer i, with H[64] at the readout. The [isolated layer evaluator](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L2481) starts with fresh state, replays the original pass lengths and reconstructs attention, convolution and recurrent state internally. For a challenged index i the referee receives just X[i], checks H[i], runs layer i and compares its result with H[i+1]. Both the linear and nonlinear steps are checked. A wrong input opening leaves the challenge unanswered.

* **Provider** sends the answer and a root. Opening the full list of digests takes 2,132 bytes here, comprising 65 hashes, one logits hash and five u32 answers. An arbitrary spot check also needs 184,320 bytes of input. Checking the endpoints adds one final residual stream. The example retains 11,980,800 bytes of raw states for all possible openings. An implementation could regenerate them or stream only hashes if it supports solely the full-audit dispute path.
* **Auditor** can independently recompute the trace from the claimed prefix. The first differing boundary localizes a disputed transition. Every previous boundary agrees, so the auditor can supply the corresponding input from its own computation. This path needs no provider activation files. A full honest replay took 9.31 seconds after load. The isolated mismatch was located in 5.59 seconds. A separate pass using the original schedule confirms the disputed transition before exporting it.
* **Referee** checks one bit of an auditor's 64-bit report. The report root binds the ordered pass mask to the provider root. The referee must receive both roots independently of the submitted opening. In separate processes, the checker reconstructed a byte-identical layer-37 input from just the pins and model. The referee refuted an all-pass report on 37 and upheld an accurate failure report there. Checking 38 alone upheld that bit of the all-pass report. The referee rejected a layer-37 input submitted for layer 38 without assigning a verdict. The provider can resume correct computation on a corrupted state. A report about one transition grants no verdict about its neighbors.

A false report can always claim success without doing work. Rechecking one uniformly random bit catches b false bits with probability b/64. If a dishonest auditor and provider collude, count only independent rechecks toward the guarantee. For k distinct uniformly sampled layers, the miss probability is C(64−b,k)/C(64,k). A targeted error confined to one layer is caught with probability k/64. A public code over unverified pass bits cannot improve this guarantee because an auditor can encode the all-pass vector honestly.

If a primary auditor checks k distinct random layers, and the only independent referee rechecks one of those k uniformly, the referee has still effectively sampled just one layer. Spreading checks over independent ordinary requests helps with systematic substitutions. A dispute over a specific layer should name it directly.

A complete audit sampled independently with probability q catches at least one of m inconsistent records with probability 1−(1−q)^m, assuming exact replay and binding. At q = 1%, that reaches 99% after 459 inconsistent records. It leaves a single targeted deviation with 99% escape probability. Deterrence also requires an enforceable consequence. For a high-stakes individual response, use complete replay or a proof covering every transition.

## What every request can afford

The example's `issue` command keeps 65 incremental boundary hashers and one logits hasher as the pinned model decodes. It consumes live values once and writes the 2,132-byte pin record. The 32-byte root can travel with the answer. A verifier must obtain the root independently from an authenticated receipt. The command writes no activation archive. This suffices for `locate` and challenger-supplied disputes. To open an arbitrary layer on demand, the provider needs retained data or recomputation.

```sh
umask 077
bin=target/debug/examples/sparse_audit
"$bin" "$model" issue new-pins
# Use the independently pinned provider digest. The last path is created only on a disputed layer.
"$bin" "$model" locate "$provider" new-pins new-witness
```

On the 27B fixture the streaming record was byte-identical to the Pinned archive. The independent replay accepted all boundaries and draws. On persvati, the completed command spent 7.67 ms encoding and hashing within 8.31 s of CPU generation. Replay took 7.86 s. Times exclude loading, model-plan hashing and writing the file. For an order-of-magnitude check, a separate instrumented CPU run in one process took 1.15 s to hash the model plan once, 19.69/19.77/20.73 s for ordinary generation and 19.90/19.85/19.85 s with incremental commitments. Directly timed commitment work was 5.89–6.02 ms. The difference between wall times is too noisy to infer a precise overhead. GPU synchronization, production serving, proving and network costs remain unmeasured.

## What the client can infer

A commitment is useful for accountability even if the client cannot replay. A lightweight client can insist that its own request be challenged immediately after commitment. One randomly chosen layer check per request gives evidence about that particular layer. A model-holding client can do this itself, or an auditor can do it and leave a recheckable record. A client relying on the auditor still needs a reason to believe the verdict, such as independent rechecks or a cryptographic proof. The 184,320-byte opening grows by 20 KiB per input position. At 4,096 positions it is 80 MiB. Even with a layer-specific loader, the four packed projection weights for a layer alone occupy 81,428,480 or 83,722,240 bytes on this GGUF. The current checker loads the complete model.

[Verity's proof layer](https://github.com/compute-verification/verity/blob/66a76f326df502047360dbbfa9eec6e104d71f03/verity/protocols/proof/README.md) samples committed circuit blocks with SPOT and uses Flock to prove the sampled statements. Its statistical bound concerns the population of blocks. [Attestable's benchmark](https://attestable.com/blog/proving-llms-scale) describes a proof of the whole benchmarked execution after decoding, with dynamically quantized integer matrix operations. The execution contract must fix precisely which quantization the buyer accepts.

[FlashProve-Next](https://arxiv.org/abs/2611.33741) is an independent experiment in sampling within each request. Its [published bundle](https://github.com/s-JoL/FlashProve-Next/tree/8cff1243ef4d761980e3584ddb1672ce5ee5e0de/demo/real_llm_bundle) contains a Qwen3-4B proof. On an M2 Max the supplied WebAssembly verifier in Node checked that proof in 210 ms first call and 172–174 ms warm, with the descriptor, proof and pins already in memory. It rejected a one-byte proof edit and an incorrect statement pin. This exercises the published verifier on a supplied fixture. It does not reproduce the GPU prover, audit its soundness or time a phone.

## Running the experiment

Use the [pinned GGUF](../../scripts/epoch27/run-open) and the designated build wrapper. Build with `cargo build --locked -p dreggference-node --example sparse_audit`. These are local research commands. The verifier expects the exact model and plan. Keep activation openings private to authorized parties.

```sh
umask 077
bin=target/debug/examples/sparse_audit
"$bin" "$model" export new-directory
# For the Single record, use provider and all_pass_auditor from the printed line.
"$bin" "$model" locate "$provider" new-directory/Single/pins new-witness
"$bin" "$model" referee "$provider" "$all_pass_auditor" ffffffffffffffff 37 new-directory/Single/pins new-witness
```

For that negative control, both commands exit unsuccessfully. The first writes the disputed input. The second reports a false audit verdict. Using the actual auditor root and observed mask reports an accurate rejection. For the Pinned case, locate exits successfully without a witness. Export writes private test files including deliberately false reports. The referee checks only the challenged transition. It does not decide a dispute about the embedding or final readout.

Production requires a unique authenticated receipt on ordinary traffic, including a fresh request identifier, exact semantics, response and terminal condition. Fix both parties' statements before a fresh independent challenge, enforce one statement per job, and count withheld openings as failures. The fixture uses local pins and an OS draw, no signature, finality service, reward, penalty or network. The fixed prompt is replayable. A live trial must sample real traffic unpredictably. This design discloses hidden states on challenge and relies on an auditor with the model. It does not provide closed-weight or prompt privacy.

## Open inference with no activation record

When the auditor already has the authenticated model, the provider can send just the answer. [The teacher-forced control](../../scripts/epoch27/teacher.rs) concatenates the prompt and all claimed output tokens except the last. It runs the portable causal trunk over that entire input once, then checks every greedy draw. The first incorrect claim must disagree with the prediction conditioned on the preceding correct prefix. This requires the batched model to be causal and the arithmetic to be invariant under batching.

The portable API returns only the final hidden row. The local backend reconstructs all other hidden rows by adding the attention or recurrent output and FFN down output to the embedding in engine order in each layer. It checks the final row bit for bit and applies the same local vocabulary head to the preceding requested rows. In benchmark mode, the independent sequential transcript must match the digest of every full logit row and all selected tokens. The claim-only mode needs no provider logits, proof or transcript.

A shared-host trial on persvati with eight pinned cores, a 15 GiB cap and the pinned 27B GGUF used the same five-token prompt and ChunkBuf width eight as open replay. Timings exclude model loading. A changed first token failed at draw 0 and a changed final token failed at draw 4.

| Greedy draws | Positions | Sequential seconds | Audit seconds | Trunk projection calls | Logits checked via digests | Token bytes |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 9 | 7.6313 | 6.1456 | 1,280 → 256 | 1,241,600 | 20 |
| 16 | 20 | 15.5625 | 14.4090 | 4,096 → 256 | 3,973,120 | 64 |

These checks crossed one and two ChunkBuf flushes respectively. The speed ratios were only 1.24× and 1.08×. All dense products still run locally. The extra record disappears, while local compute remains substantial. A phone without the weights needs a different verifier. This check establishes the answer for the given public fixture and draw count. It provides no proof of provider execution, attribution, private inputs or a continuation state.

Run `teacher PINNED_GGUF 5` or `teacher PINNED_GGUF 16` for the differential controls and `teacher PINNED_GGUF 5 11751,13,248046,198,248045` for a stand-alone check. Authenticate the GGUF independently before running.
