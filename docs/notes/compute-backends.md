# Which kernels ran for the verified answer?

15 December 2026. A packed device block can mean the accelerator prepared
inputs while the CPU ran Horner. The operator's startup message is a
request. Engine initialization is lazy, and a scan can fall back later.
Use the verbose worker's `[dpw-exec]` records to check all three stages
of the response actually returned. The worker associates the selected
packing stages with the consumed mask, including when it was prestaged.
A device is classified separately. Forced software Vulkan is ineligible
for the hardware comparison. Metal currently reports no chain-pack
support, so its accelerated path can still use CPU Horner.

## Reproduce

Rebuild the C++ worker and all dependencies on `stream-reinspire.h`.
Use the environment, pinned GGUF, private directory and two-thread
resource controls from [the funded run](compute-log.md). Keep logs in
private storage. For the three-lease resident experiment, capture merged
stderr with `AUDIT_PROJECTIONS=1` and `DPW_STREAM_CPU_SCAN=1`. Require
a successful process exit and exactly one worker startup banner, and
read each `[dpw-exec] layer=N rows=R inputs=X horner=Y scan=Z` record:
every one of the 96 layers per lease must name the expected device for
all three stages, with no `packed GPU scan fallback to CPU` line.

This is not hardware attestation. The log is trusted local test output,
and the independent CPU comparison and receipts establish arithmetic
parity in that experiment. They cannot prove the use of a specific
physical device by an untrusted provider.

## Persvati controls

Using a fresh private gate cache, run this from the checkout with
`PRIVATE_BUYER`, `DPW_LIVE_WORKER_BIN` and `DREGG_BONSAI_2B_GGUF` set.
The gate uses a test tab and the real layer-0 fused gate + up matrix.
It exercises two projections in nine packed queries, not a funded
whole-trunk purchase.

```sh
export PRIVATE_SKETCH_DIR="$(mktemp -d)" AUDIT_PROJECTIONS=1 RAYON_NUM_THREADS=2
export SWARM_MEM_MAX=12G PACKED_ROWS=1
for mode in gpu hybrid split cpu; do
  unset CPU_WORKER DPW_STREAM_CPU_CHAIN DPW_STREAM_CPU_SCAN DPW_STREAM_VERIFY_TWICE
  case "$mode" in
    hybrid) export DPW_STREAM_CPU_SCAN=1 ;;
    split)  export DPW_STREAM_CPU_CHAIN=1 ;;
    cpu)    export CPU_WORKER=1 ;;
  esac
  log="$PRIVATE_SKETCH_DIR/$mode.log"
  swarm-build taskset -c 8,9 "$PRIVATE_BUYER" gate >"$log" 2>&1 || exit 1
  grep -c '^\[dpw-exec\]' "$log"
done
```

| Observed path | Inputs | Horner | Scan | Prefill / continuation ms |
|---|---|---|---|---:|
| gpu | Vulkan | Vulkan | Vulkan | 2327 / 401 |
| hybrid | Vulkan | Vulkan | CPU | 2434 / 408 |
| split | Vulkan | CPU | Vulkan | 14435 / 2056 |
| cpu | CPU | CPU | CPU | 20088 / 3351 |

Single samples, Radeon 890M RADV STRIX1. All four matched IDs 11751
then 13 with nine receipts each. Each split dispatch still counted six
device input blocks but **zero** device Horner blocks. In a separate startup-only check, restricting the Vulkan
loader to lavapipe refused automatic selection. Explicit index zero
reported `vulkan_device=SOFTWARE`. No Metal hardware was tested.
