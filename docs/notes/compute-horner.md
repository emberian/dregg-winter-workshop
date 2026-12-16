# Horner arithmetic sweep on persvati

15 December 2026. Keep the existing [Vulkan chain](../../dark-pouw/stream_chain_pack.comp).
No tested local arithmetic rewrite demonstrated a win outside the spread of
the unmodified controls. All 13 experimental binaries passed the real R1
Everyday80, 96-projection CPU bit comparison, selected 11751 then 13, and
collected eight units in the [local funded purchase](compute-log.md).

Each candidate changed only the n=2048 chain specialization, compiled with
`glslc -fshader-stage=compute --target-env=vulkan1.2 -O -DN=2048 -DLOGN=11 -mfmt=num`.
Other kernels and the buyer remained fixed. Single observations, warm
buyer, fresh worker. Unmodified controls bracketed the sweep. Times are
sums of 48 Vulkan CHAIN timestamps in seconds per decode. They exclude
DFT, FIN, uploads, client work and settlement.

| Variant | CHAIN s |
|---|---:|
| Unmodified before sweep | 2.924 |
| Unroll middle radix-8 stages | 3.057 |
| Replace shifted complement with a direct multiply | 3.190 |
| Native 64-bit low product and modulus multiply | 3.193 |
| Remove redundant shared memory barriers | 2.996 |
| XOR address bit 6 into shared-memory bank bit 3 | 3.046 |
| Lazy signed digit twist and widened butterfly offsets | 3.098 |
| Let compiler hoist twiddles | 3.007 |
| Form 9q before shifting left 28 bits | 3.035 |
| Explicit 32-bit complement multiply and high correction | 3.158 |
| Specialize eight 8-bit digits | 3.008 |
| Signed 32-bit digit extraction | 3.463 |
| Three radix-29 sums instead of 128-bit carries | 3.742 |
| Unroll inverse final stage and remove redundant barriers | 3.486 |
| Unmodified after sweep, first resident lease | 3.518 |

The next two resident leases measured 3.414 and 3.431 s CHAIN inside
5.278 and 5.331 s encrypted decode. The change in baseline alone exceeds
most differences here. Each step still depends on the previous inverse
transform, with eight forward transforms per step and 1023 steps per
sign. Occupancy, memory traffic, clock variation and barrier stalls were
not independently isolated. A stronger experiment would interleave
candidate and control at matched group widths over independent leases
and compare the distribution of per-dispatch device timestamps.
Specialized experiments are workload probes only, with no claim of
validity for other profiles or of preserving all intermediate bounds.

## Repeat the baseline

In a private directory on persvati, using the prebuilt buyer-owned
cache and local binaries retained for this sweep:

```sh
D="$HOME/mdpool/dww-compute"
export PRIVATE_SKETCH_DIR="$D/final-cache"
export DPW_LIVE_WORKER_BIN="$D/local-gpu/project/build/dpw/llama-dark-pouw-worker"
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export PRIVATE_BUYER="$D/local-gpu/final" RAYON_NUM_THREADS=2
export AUDIT_PROJECTIONS=1 DPW_STREAM_PROFILE=1 DPW_FHAT_CACHE_MB=10240
export DPW_STREAM_CPU_SCAN=1 SWARM_MEM_MAX=10G
swarm-build taskset -c 6,7 "$D/local-gpu/purchase" resident >run.log 2>&1
awk '/stream-prof/{for(i=1;i<=NF;i++)if($i~/^CHAIN=/){split($i,a,"=");s+=a[2]}} /iteration 1 matched/{print s " ms";s=0}' run.log
```

Use `full` for a single fresh worker. The initial control was measured
before a diagnostic compiler run reused its log filename. The separate
compiler-dump control measured 3.005 s. Variant scripts, worker binaries
and retained local logs are under `~/mdpool/dww-horner` and include
private run directories. Keep them local.
