# Inference configurations and measured progress

These services have separate privacy and verification contracts. Open weights with provider-visible inputs are the immediate full-model target. Closed weights require hiding throughout the proof. Single-server confidential inference remains an optimization and architecture research target.

| Configuration | Existing evidence | Remaining work |
|---|---|---|
| Open weights, provider-visible inputs | [Sparse layer checks, disputes](sparse-bonsai.md) and complete 27B replay | Authenticated service integration, transferable proofs |
| Closed weights, provider-visible inputs | Executable disclosure test against current WHIR transcript | Hiding release commitment linked to a complete zero-knowledge execution proof |
| Confidential inputs, single server | CPU and Vulkan encrypted polynomial stacks | Stock-model nonlinearities, full depth, bandwidth, malicious execution verification |

## Open weights

For an auditor with pinned weights, start with [sparse replay and disputes](sparse-bonsai.md). A five-token answer and 32-byte commitment suffice to bind a complete fixture trace. The previous experiment below measures the alternative of sending every projection and reducing local matrix work.

Run `scripts/epoch27/build BIN` on the designated Linux build host, then `scripts/epoch27/run-open BIN MODEL NEW_DIRECTORY` under its resource wrapper. The runner pins the GGUF and compares independent reference, provider record and buyer replay transcripts.

The December 16 run covered all 64 layers, 256 trunk projections, five forward passes and 2,304 projection rows. It replayed the nonlinear, recurrent, residual, KV and token-generation computation locally. The output head remains local. The complete transcript matched the reference. Changing one residue in matrix 255 at position 8 caused rejection.

The provider record was 140,378,112 bytes. Private checks took 0.102 seconds of arithmetic, with 17.03 seconds of fresh check preparation. Complete buyer generation after setup took 2.842 seconds. Process wall time was 38.39 seconds, including model loading and preparation. Setup counters omit the separate integer-range scan. Provider process wall time was 43.13 seconds and generation took 7.270 seconds. These are single shared-host observations.

The verifier freezes the entire tape before drawing four independent M31 probes per matrix. It checks canonical field elements and uses an integer-range bound. This is private randomized verification with full local transition replay. It produces no transferable zero-knowledge proof and provides no prompt privacy. The benchmark uses a fixed public prompt and trusted local driver. The runner does not implement a network request authentication protocol. Fresh probes are generated for every verification.

See [coding and sampling alternatives](coded-open.md) and the [closed-weight disclosure and construction requirements](closed-weight-boundary.md). A proof of a projection alone cannot establish the complete generation contract.

## Single-server FHE

The follow-up [C127 checker](vfhe-ffn.md) verifies every block of the three-FFN profile before decryption. [Physical TPU results](tpu-bonsai.md) cover individual arithmetic kernels. [The related experiments](vfhe-branches.md) address reversible state, late polynomial challenges and coded gates.

The implementation now streams key switching by prime and channel, shares rotation preparation, dispatches 30-bit arithmetic to AVX-512 where available, consumes temporary ciphertexts, and encodes constant biases once per W plane. The ordinary encrypted FFN path runs through Vulkan with dense evaluation keys. All three FFNs remain encrypted until final decryption.

On the existing AMD Strix Halo host with 12 CPU threads, unchanged synthetic benchmark suites measured the following server time.

| Complete synthetic stack | Original CPU | Updated CPU |
|---|---:|---:|
| Three biased gated FFNs | 8.04 s | 3.33 s |
| Two windowed dot-attention and FFN blocks | 47.87 s | 10.94 s |
| Three FFNs with flooded output | 54.99 s | 17.45 s |

Peak process RSS across the suites fell from 21.83 GiB to 8.07 GiB. Runs share a host and are individual observations. Timing variation prevents treating these ratios as controlled isolated speedup measurements.

Vulkan evaluated the complete three-FFN stack in 710.9 ms cold and 662.3–667.7 ms warm. Every one of 9,437,184 output residues matched the CPU oracle. Maximum decrypted error was 0.000331. Warm execution used one submission. Bias storage fell from 537,919,488 to 525,312 bytes. Upload was 44,826,656 bytes, evaluation keys 7,603,232 bytes and reply 35,389,440 bytes. The measured stage sum was about 1.33 seconds, excluding driver initialization and the CPU oracle.

These measurements use synthetic widths 64/128 for FFNs and 32/16/64 for attention. Packed slots are independent workload positions, so dividing elapsed time by slot count does not measure autoregressive token latency. GPU attention and full Bonsai FHE execution remain unimplemented. The attention example uses polynomial windowed dot products. Padding can change through biased layers, so it does not establish stock causal softmax semantics.

The flooded benchmark produced unusable numerical output in both original and updated implementations, with updated maximum absolute error about 6.4e8. Its timing is only a stress measurement. Encryption correctness does not establish malicious-server execution correctness.

The scoped release suite passed 31 tests, including independent SIMD and key-switch comparisons, compact-bias equivalence, multi-layer encrypted execution and request-ceremony arithmetic. The wide-residue request-ceremony dot products also received overflow-safe chunk sizes.

Open service integration needs an authenticated per-request pin and unpredictable selection. Closed inference needs a hiding release-to-output relation. Confidential inference needs support for actual model nonlinearities and full depth. Each needs its own end-to-end acceptance measurement.
