# Funded Bonsai on hbox · 15 December 2026

**Yes, the gains carry over.** On hbox the lowest warm cost in this
comparison came from Vulkan input preparation and Horner packing on
the RX 6750 XT with the encrypted scan on the i9-12900. All 96 outputs
matched the independent CPU path bit for bit. The signed packed checks
and payment rules are unchanged. Local prefill selects 11751 and the
encrypted continuation followed by a local head selects 13.

| Worker and buyer state | Register | Encrypted decode | Purchase including claim |
|---|---:|---:|---:|
| Earlier worker, first buyer validation | 29.75 s | 6.90 s | 42.48 s |
| Optimized GPU, fresh worker and warm buyer | 2.09 s | 3.77 s | 11.54 s |
| GPU, both warm, two leases | 174–176 ms | 4.13–4.16 s | 9.84–9.89 s |
| Hybrid, fresh worker and warm buyer | 2.09 s | 3.71 s | 11.38 s |
| Hybrid, both warm, two leases | 174–177 ms | 3.30–3.33 s | 9.02–9.23 s |

The first row uses the C++ worker at bee2ced1b, with the current Rust
driver and empty registration memos. The other rows use aa07b4eef with
71116f52a stage telemetry, authenticated memos and one new worker per
three-lease series. These are wall observations on a shared machine,
not medians. All exclude the initial private sketch build, **367.84 s**
for 43,786,990 B on hbox, compared with 249 s on persvati. Do not
transfer sketch keys or private caches between operators. The hbox
loader independently checked the pinned 429183456-byte GGUF.
See [the persvati measurements](compute-log.md) for the same contract.

Two logical CPUs, native optimized C++, CPU GGML 0.27.0 with the
worker's separate Vulkan kernels, RADV NAVI22, Rust 1.99.1 with
compatible warm workshop libraries. The old and new workers used
the same precompiled shader tables. Device selection was restricted
to the Radeon ICD. DPW_WINDOW_BLOCKS defaults to 8 on the new worker.
The 10240 MiB spectrum-cache budget fits this 12 GB card. Peak host
process RSS was about 2.25 GiB, excluding separate GPU allocations.
The old worker spent 5.33 s in CHAIN. The warm hybrid spent 2.45–2.48 s
there. Queue waits matter: the warm GPU scan shaders took about 95 ms
but total upload calls spent 1.76–1.78 s on the host. In hybrid mode
upload wall time was 57–72 ms. Do not add overlapping timers.

Each purchase used fresh local D12 Everyday80 auction proceeds, the
Everyday80 encrypted R1 path, a 10-unit reservation, four acknowledged
two-unit vouchers and cold proof verification. Worker 8, buyer 132.
The timing includes two deliberately lost acknowledgements per tick.
The operator still risks the last unpaid group. These are local test
ledgers and identities. The fixed benchmark prompt is public.

## Check the whole path

Build the examples and set PRIVATE_BUYER, PRIVATE_SKETCH_DIR,
DPW_LIVE_WORKER_BIN and DREGG_BONSAI_2B_GGUF as in the
[compute instructions](compute-log.md#reproduction). Use the current
worker, not a binary predating stage telemetry. Use fresh private
output directories. The harness retains private records. The following
runs are separate purchases so a claim has only one settlement path.

```sh
export SWARM_MEM_MAX=10G RAYON_NUM_THREADS=2 DPW_FHAT_CACHE_MB=10240
export DPW_STREAM_CPU_SCAN=1
swarm-build cargo build --locked -j2 -p dreggference-sdk --example earned_exit
examples="${CARGO_TARGET_DIR:-target}/debug/examples"
swarm-build taskset -c 6,7 scripts/check-purchase-journey \
  "$examples/private_purchase" my-full --expect hybrid
swarm-build taskset -c 6,7 scripts/check-purchase-journey \
  "$examples/private_purchase" my-exit --expect hybrid --withdraw "$examples/earned_exit"
```

Use Node 22.18+ for the first command's receipt exporter. For all three
stages on the GPU, unset DPW_STREAM_CPU_SCAN and pass --expect gpu.
For timing repeat buyers use `AUDIT_PROJECTIONS=1 DPW_STREAM_PROFILE=1
DPW_RESIDENT_LEASES=3` with `private_purchase resident`. Check its
stderr with `scripts/check-compute-backends --leases 3 --expect hybrid
--negative-controls LOG`. Hbox passed 288 stage records and nine
tamper controls in each backend configuration.

* **Buyer.** A fresh process independently replayed the 144-byte answer
  against the model and a separate 32-byte pin with no worker or wallet.
  Both reviewers identified the orphan-pin crash window. Publication
  now syncs the record before its pin, accepts identical partial retries
  and refuses replacement. See [private delivery](private-delivery.md).
* **Browser.** Import only [the actual aggregate](compute-hbox.json)
  or my-full/summary.json into the paid inference workbench. Offline
  Chromium accepted this run and rejected retry overpayment and altered
  earnings. With Playwright and Chromium installed, run
  `node scripts/check-purchase-browser.mjs docs/notes/compute-hbox.json`.
  This exercises the actual receipt component in isolation. It checks
  accounting, not proof validity or a live balance.
* **Worker.** A separate purchase stopped before collection. The new
  host received only ledger.bin and claim.bin with independent authority
  and fixture worker custody. The harness checked the answer's leaf
  against the operator grant and funding output (channel, change, fee).
  The Rust receiver verified the 261450 B claim and produced a 265848 B
  withdrawal proof. Termination before terminal publication and loss of
  the success reply both converged to the same spend bytes and end pin.
  The accounting audit independently checked 250 → 250 → 242 quote.
  These files need authenticated storage and one authoritative host.

The [wiring inventory](compute-wiring.md) separates source markers
from process tests. The [native CLI](compute-cli.md) still uses a
different tab contract. The visible-prompt whole-model verifier also
has its own payment path. This check makes no claim about deployment.
