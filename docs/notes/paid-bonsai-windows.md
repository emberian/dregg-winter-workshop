# Certifying short Bonsai continuations

The [funded demo](funded-inference.md) charges per verified token. A useful alternative is to auction the next few generation steps as one lease. Generation remains sequential. Once the candidate sequence exists, a causal forward pass can check several positions together, as in [DeepProve §3.1](https://eprint.iacr.org/2026/1112). For sampled generation, membership in the next-token distribution is insufficient. Every output must be the draw selected by its prescribed randomness.

## What the real weights establish

On persvati, the cold paid replay path verified token 11751 (“ Paris”) for the prompt “The capital of France is”. The acknowledged first tick cost two quote. The 40,194,091-byte response took 1,055,905 ms through client verification and checkpoint comparison, including the worker's first offer and preparation. Buyer setup happened earlier. This was a local cleartext worker with 97 projections, Everyday80 pool proofs and Standard128 Akita weight commitments. The step timer excludes acknowledgment. Worker collection is a separate ledger transition.

The second step produced token 13 (“.”) in 608,015 ms with 21,910,266 response bytes. The test deliberately interrupted payment after local verification. The response size is the full replay transport, including projection outputs. It is not a standalone proof size.

After retrying payment and restarting the worker, the client verified token 198 (newline) in 979,467 ms with 21,910,326 response bytes. The worker collected 6 quote and the buyer recovered 134 of the original 140. Without work the buyer recovered all 140. This used local pipes and the in-memory Pool5 host with test identities. Live settlement and confidential execution are separate milestones.

A separate persvati process loaded the same file with vocabulary loading disabled and ran `precommit_stapled_model_weights(&model.worker_weights(false, true))` with the compact ternary cache. It retained all 97 projections and reproduced `24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e`. With DSIG_THREADS and RAYON_NUM_THREADS set to 8, precommit took 298.89 seconds. Linux reported 2,300,976 KiB resident and a 2,330,416 KiB high water mark while the model and cache were live. The older paid worker was observed around 37.6 GiB during proving. These measurements cover different phases. The compact prover's peak during a live opening remains to be measured.

The [window regression](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/replay/window.rs) uses the same pinned file and the local paid replay projection arithmetic. Run with the model path exported as in the funded demo.

```sh
DSIG_THREADS=4 cargo test -p dreggference-node --lib portable_window_matches_paid_replay -- --ignored
```

Use the fixed reference continuation [11751, 13, 198, 760]. The batch takes five prompt tokens and the first three continuation tokens. Rows 4 through 7 predict the four draws. The last draw is still pending. Compare each of the four complete 248,320-entry logit vectors with sequential replay. Check the trunk state at position eight, consume the pending token, and compare the fifth logit vector, activation digest, logit digest and resulting state. The test exercises the portable math mode explicitly. The public speculative helper selects platform math.

The fixed continuation is a test input. The three paid-path outputs above were measured separately. This parity test neither samples nor generates proofs. Batch and sequential transcript bytes need not agree.

## Measure the paid path through collection

Run the [lease driver](../../scripts/measure-funded-inference.py) twice with the pinned GGUF and current funded example. The second run loses the payment after draw two. It must restart the worker, recover the exact receipt history and acknowledge that draw before it counts toward throughput.

```sh
DSIG_THREADS=2 python3 -B scripts/measure-funded-inference.py --registered --tokens 3
DSIG_THREADS=2 python3 -B scripts/measure-funded-inference.py --registered --tokens 3 --retry-at 2
python3 -B scripts/test-measure-funded-inference.py
```

The summary appears only after balanced local settlement. It includes startup through first acknowledgement, mean subsequent step time, replay response bytes per accepted token, elapsed time from last acknowledgement through collection, total time per token and settled tokens per second. Polling and retry delay count toward elapsed time. Byte counts cover each unique replay response once and exclude protocol overhead. The driver checks the model pin, cursor, receipt history, restarted process and final balances. It trusts the native verifier and local host for the computations behind those receipts.

This measures sequential sampled service. Independent executions may select different tokens. The fixed-continuation logit comparison above remains a separate arithmetic control. A paid window benchmark still needs proof and payment for a committed accepted prefix before its numbers can be compared here.

## What should cross a lease boundary

* Pin a model release including the GGUF digest, projection commitment and execution plan. Workers cache public matrices independently of customer sessions. A trusted checkpoint saves buyer setup. A digest alone cannot supply missing matrix or cache data.
* Fix the prior generation head, context, sampling policy, lease and draw schedule before accepting a candidate. Prove that every shifted input is the preceding selected output. Bind the actual accepted prefix length and the new head. A retry must replay the same authorization.
* Keep the terminal draw pending exactly once. The next worker needs authorized recurrent state or a reproducible prefix. The matching state test exercises continuation on one host.
* Account for payment latency. If payment follows window verification, the worker advances up to a window of service. A client that needs verified streaming can choose smaller windows. The [rolling tender simulation](token-auction.rs) models price and timing only.

## Which weight checks can disappear

The [existing prefill code](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs) supports local evaluation against packed public weights and a joint WHIR opening for clients without them. Both require connecting the proven operands to the actual forward computation. [FUSE](https://opencryptology.org/2026/3324) suggests reusing sampled checks for that connection. Its group-based argument cannot be assumed to carry over to the binary or lattice backends.

[Maverick](https://arxiv.org/abs/2609.10264) is already represented in [request_ceremony.rs](../../hfhss/crates/dark-pouw/src/request_ceremony.rs). Its public preprocessing is especially relevant for repeated queries. Its arithmetic and verification interface differ from the paid Fp61 projection path. Measure the whole lease, including loading, commitment preparation, per-pass work, response bytes, verification, restart and collection, before choosing a backend.
