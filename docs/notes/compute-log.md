# Paid encrypted Bonsai on persvati

15 December 2026 · compute · loopback only · source base 2e274549

[private_step](../../dreggference/crates/dreggference-node/examples/private_step.rs)
runs a native buyer and a child C++ DPW1 worker. Use a private build tree and
a Vulkan llama-dark-pouw-worker built with this tree's dark-pouw sources.

```sh
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export DPW_LIVE_WORKER_BIN="$HOME/mdpool/dww-compute/profworker"
export RAYON_NUM_THREADS=2 SWARM_MEM_MAX=16G
swarm-build cargo build --locked -j2 -p dreggference-node --example private_step
run_step() { swarm-build taskset -c 4,5 target/debug/examples/private_step "$@"; }
DPW_STREAM_PROFILE=1 REPEAT=1 run_step gate 2>profile.log
FAULT_FIRST=1 run_step gate
CPU_WORKER=1 run_step gate
PACKED_ROWS=8 SPLIT_SETUP=1 run_step gate
PACKED_ROWS=8 run_step gate
run_step decode
```

* `gate` sends layer 0's fused FFN gate + up on both passes.
  `decode` does local prefill and sends all 96 trunk projections on the
  next step. `all` requests the trunk for both passes (expensive).
  The client keeps embeddings, nonlinearities, recurrent state, vocabulary
  head and selection. The worker gets public tensors, encrypted queries,
  timing, row buckets, channel and signed authorizations. The fixed test
  prompt is public by construction. Neither process isolation on the same
  account nor this benchmark establishes protection against host compromise.
* [PaidModel::load](../../dreggference/crates/dreggference-node/src/paid_service.rs)
  checked 429183456 bytes, SHA-256
  `36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa`,
  24 layers and width 2048. No fixture branch. Registration checks column
  scales and binds per-group weight digests. Correctness relies on private
  packed Freivalds sketches derived from buyer weights with fresh secret
  probes, receipt checks and trusted client code. Cached records are
  authenticated locally. A file hash or worker signature alone cannot
  prove use of a matrix. No transferable proof of the whole token here.
* Same five prompt IDs as funded_inference, 760 6511 314 9338 369. Portable
  ChunkBuf W=8, ColMaxNorm7, 10-bit absmax, zero temperature. Local packed
  CPU reference and encrypted path compare chained activation and logit
  digests, positions, input and selected tokens through continuation
  **11751, 13**. The [market replay](inference-protocol-paths.md) exposes
  the prompt to the proving worker. This driver exercises Everyday80
  StreamReinsPIRe, signed QAUTH, pinned test Ed448 and ML-DSA-44 keys
  and a file-backed test DRGTAB01 payer. Zero advance observed. Each
  successful packed query earns one 100-unit tick, delivered on the next
  barrier or final flush. Earlier ticks can survive a later failure.
  No funded lease, on-chain operator check, real balance, collection or
  token-atomic payment. Test keys, slot and tab identifiers are fixtures.
* FAULT_FIRST flips one bit of the first packed response before signing.
  One rejection, zero secret reads, zero ticks released or confirmed,
  one blocked payment and one retained evidence item. No court invoked.

## Gate measurements

Ryzen AI 9 HX PRO 370, Radeon 890M (RADV STRIX1), Vulkan 1.4.335,
two logical CPUs shared by buyer and worker. Warm Rust dev dependencies
(litesvm-harness), native optimized C++ with existing Vulkan shaders.
Concurrent builds, single observations, no page cache flush. Setup is
outside pass time. The CPU one-row PTQ1 path dispatches to AVX512 VNNI
on this machine. Local gate took 7.27 ms prefill and 1.63 ms decode
in repeat.log, whole local passes 621 and 221 ms.

| R | Cold client preparation | GPU pack wall sum | First / next pass ms | KSK / query / reply payload bytes | ticks |
|---|---|---:|---:|---|---:|
| 1 | 5.747 s fused + 728 ms register | 2049 ms | 3039 / 629 | 1069056 / 136755 / 802152 | 9 |
| 1 warm | same worker and sketch, fresh masks | 1651 ms | 2223 / 575 | same | 9 |
| 8 | 65.940 s fused + 816 ms register | 2184 ms | 2017 / 1314 | 237568 / 134326 / 801872 | 2 |
| 8 | 133.166 s split setup and register | 2232 ms | 2171 / 1435 | same as R8 | 2 |

Fused preprocessing uses the existing single-pass Horner mask and
adjoint builder before connecting. This avoids repeating the pass in
uncached registration. Private DRGSKT04 sizes 624313 and 4989625 B.
R1 sends eight padded prefill queries and one decode. R8 saves seven
uploads but packs 48 blocks even on decode vs six for R1.

In profile.log pin/load took 755 ms and startup plus attach 103 ms.
Two iterations transferred 2413580 B in and 1664503 B out at worker
frame level. Sum [stream-io] and [stream-prof] fields up to each
iteration line. First / warm Vulkan uploads were 15753224 / 2506752 B
and took 211.8 / 600.6 ms host wall including queue waits. Both downloaded
1769472 B in 0.54 / 0.50 ms GPU time including barriers, excluding host
memcpy. Shader timestamps in ms were CHAIN 1833 / 1516, DFT 127 / 79,
SCAN 10.24 / 2.73, COLSPEC 29.49 / 0. Worker scan wall includes
scheduling and transfer waits. Overlapping times cannot be summed.
The warm bottleneck is fresh mask packing.

With CPU_WORKER=1 and R1 the encrypted worker also matched and paid
nine ticks. Packing took 21204 ms across nine queries (zero GPU blocks).
Passes took 20051 / 2794 ms. This control keeps encryption, unlike the
local AVX512 reference.

## Complete encrypted decode after local prefill

Persvati `~/mdpool/dww-compute/decode2.log`, R1. The first five prompt
tokens ran locally (608 ms) and selected 11751. The encrypted continuation
took **12336 ms** vs **206 ms** for the equivalent local decode. All 96
trunk projections ran remotely, with 96 authenticated sketch hits, 96
compact receipts checked, 96 successful decryptions and zero rejects.
The client selected 13 and matched the reference transcript tip.
The last response left 95 ticks acknowledged. Flushing confirmed tick
96 (9600 test units). No encrypted full-prompt trunk timing claimed.

| Phase or counter | Observation |
|---|---:|
| Buyer pin + load | 640 ms |
| Fused sketch preparation | 277.940 s, 43786990 bytes |
| Worker launch + test tab attach | 92 ms |
| Registration with prepared sketches | 36.512 s |
| Stage one KSK | 7.10 ms, 118784 bytes |
| Queries / replies | 2171424 / 4146432 bytes |
| Worker frame input / output | 2316591 / 4461497 bytes |
| Packing / scan wall sums | 10621 / 3503 ms |
| GPU packing blocks / total | 282 / 282, no scan fallback logged |
| Waiting for mask after scan | 163 ms |

The worker overlaps packing and scan. A shared KSK already spans the
trunk. The next useful comparison is independent checks on a retained
private sketch cache across sessions, including durable rejection and
retirement. Never share the secret probes with the worker.

Measured with rustc 1.99.1 linked to the warm dev node library
`50db6cc75d2a4283` and dark-pouw `8f4bd8e36f355b0f`. The separate cold
library build was stopped after warm reuse. The warm tree predates the
additional sampling checker and channel pay_at API. This path uses greedy
generation and the packed payer's pay method. The decode run used the
driver before adding repeat, fault and CPU controls and the worker before
transfer instrumentation. The gate controls exercised those additions.
Missing model and wrong length both exited before worker startup.
