# Preparing encrypted Bonsai before the first purchase

15 December 2026 · compute · private workshop hosts only · DRGADJ02

| Host | Prior CPU setup | Local GPU setup | First registration after GPU setup |
|---|---:|---:|---:|
| persvati, Radeon 890M | 249.31 s | 19.07 s | 1.62 s |
| hbox, RX 6750 XT | 367.84 s | 13.97 s | 2.03 s |

Fresh directories on the registered 429183456-byte Ternary Bonsai 2B,
R1 Everyday80, two logical CPUs per job, optimized C++ and dev Rust.
These are observations under varying shared load. Times in the setup
columns exclude loading the GGUF. The output remains a 43786990-byte
authenticated DRGSKT04 cache with 96 records. The accelerated path also
builds 96 authenticated registration memos, so the first purchase already
has all 96 hits. The [warm worker](compute-log.md#performance-pass--15-december-persvati)
and its GPU memory budget are independent of this setup.

## Trust and arithmetic

Use only a **buyer-controlled local helper and trusted Vulkan device**.
The verifier's two private random test vectors can reveal how to fool its
checks. They never belong at the outsourced worker. The new helper uses
private pipes, with no service address, prompt, payment preimage, or worker
key. The session runs in a separate process after setup exits. This does
not protect against a malicious local GPU driver, a compromised helper,
a shared-account attacker, memory snapshots, swap or crash recovery.

The CPU still chooses the probes, expands PTQ1 with exact per-column
scales, computes the court roots and weight digests, checks bounds and
encodes the final record. For each of the two signs the specialized
[Vulkan kernel](../../dark-pouw/stream_chain_pack.comp) runs the same
Horner recurrence as the server. Instead of multiplying digit spectra
by the session key, it multiplies by the corresponding rotated probe
coefficients. Each invocation accumulates its own transposed key slots.
Rust adds both signs and all blocks modulo the original field, applies
the transpose transform and constructs the original sketch. The buyer
borrows the pinned GGUF columns directly. The reader decodes one matrix
ahead, while CPU weight hashing and probe scans overlap the device.

Rebuild **both** binaries together. DRGADJ02 passes 1371537408 public
weight bytes through a reusable anonymous 64 MiB mapping (sealed size
on Linux). The child maps it read-only. The parent waits for each
response before overwriting it. The two private pipes carry 166339584 B
plus the greeting, down 89% from DRGADJ01. This removes a receiving copy.
It does not eliminate the parent write or reduce online network traffic.

The default compares one complete matrix to independent CPU preparation.
It prefers a single-block matrix and uses the last one if all are wider.
Use `--audit-setup` for every matrix. On persvati all 96 sets of public
masks and private contractions matched the CPU on identical probes
(283.18 s including the CPU pass, all-audit.log). This comparison measured
the original GPU recurrence before pipelining and memo emission. Fresh
random probes mean separate runs do not produce identical cache files.
The worker still checks canonical weights, and the buyer still checks
signatures and sketches on each answer. No GPU attestation is implied.

## Run

Build the Vulkan worker as usual and include target
`llama-dark-pouw-local-adjoint` (Unix, Vulkan, glslc). Build the Rust
buyer, purchase and exit examples as in [the hbox guide](compute-hbox.md).
Use absolute paths. Keep buyer and worker programs distinct.

```sh
export PRIVATE_SKETCH_DIR="$(mktemp -d)"
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export PRIVATE_BUYER="$PWD/target/debug/examples/private_step"
export DPW_LIVE_WORKER_BIN="$BUILD/bin/llama-dark-pouw-worker"
helper="$BUILD/bin/llama-dark-pouw-local-adjoint"
export SWARM_MEM_MAX=16G RAYON_NUM_THREADS=2 DPW_STREAM_CPU_SCAN=1
swarm-build taskset -c 4,5 "$PRIVATE_BUYER" prepare-vulkan "$helper"
export PRIVATE_PURCHASE="$PWD/target/debug/examples/private_purchase"
export EARNED_EXIT="$PWD/target/debug/examples/earned_exit"
swarm-build taskset -c 4,5 cargo test --locked -j2 -p dreggference-node \
  --test native_r1 -- --ignored --exact native_r1_terminal
```

For preparation alone run `private_step prepare-vulkan HELPER` with
the absolute helper path. Optional `--audit` checks every matrix.
`--audit-gate` builds only the fused first gate for differential tests
in a separate directory. A missing device or failed check aborts. Omit
the setup option to reuse an existing cache or the original CPU path.

## Current measurements

* Persvati `v2-purchase.log` took 36.40 s from an empty directory through
  independent buyer replay and browser report acceptance, previously
  46.01 s. Peak process RSS 2339316 KiB. Hbox `adj/v2.log` took 29.46 s
  through cold withdrawal and recovery, previously 43.40 s. Peak process
  RSS 2351940 KiB. The 261666 B claim and 263312 B spend took the local
  vault from 250 to 242. The table excludes the model load. These runs
  had all 96 registration memo hits, bit-identical outputs, continuation
  11751 → 13 and four payments totalling eight quote units.
* The 96-matrix CPU differential on persvati took 16.919 s before and
  3.914 s after vectorization. All 1371537408 integer bytes, scales,
  norms, RMS and column roots matched. The loaded-model builder's
  authenticated provenance, layer parameters, public masks and scale
  bytes matched the original CPU cache. All 96 private record digests
  differed as expected with fresh randomness.
* The [receipt measurements](compute-receipts.md) explain the saved
  first-key commitment and the directory sync before a duplicate ACK.
  The integrated interruption run finished with 48 + 48 paid projections.
  A signed fault at 54 earned only four quote units. One record was
  refreshed in 1.52 s and the next purchase retained 95 registration
  hits. Review concerns about missing memos were tested: these entries
  are hints. The buyer still registers the weights and performs full
  validation on a miss. Neither an invalid sketch nor a failed helper
  permits service. Legacy, modified, late-failing and trailing helper
  replies were refused. 39 focused Rust tests passed, six ignored.
* On the RX 6750 XT set `DPW_WINDOW_BLOCKS=12` for the fastest observed
  warm resident trial. At 8 / 12 / 16 / 24 blocks the two warm decode
  ranges were 3.38 / 3.03–3.04 / 3.06–3.08 / 3.17–3.21 s. The 24-block
  limit was a private experiment. The shipped cap remains 16 and default
  8 for the lower scratch budget. At 12, a complete warm purchase took
  8.51–8.54 s. All four series passed backend checks on 288 responses
  each, plus nine refusal controls. The [13 shader experiments](compute-horner.md)
  did not beat the persvati control range reliably. Keep the original
  modular arithmetic.

## Earlier DRGADJ01 observations

* On hbox the pipeline run (adj/pipeline.log) took 43.40 s from an
  empty cache through a paid purchase, private answer replay, claim and
  independent withdrawal. The buyer completed the encrypted decode in
  3.63 s. All 96 projections matched CPU bits. The new host checked
  a 257650 B claim and a 260920 B spend. Both interruptions recovered
  with the same proof and terminal pin. Quote vault 250 → 250 → 242.
  A separate cut at 53 accepted projections produced two ticks, no
  completed answer and one four-unit withdrawal, vault 250 → 246.
* On persvati (final-purchase.log), setup plus model load took 30.79 s,
  purchase 13.49 s and the entire check including fresh buyer replay
  and browser export 46.01 s. All 96 outputs matched, continuation
  11751 → 13. The worker received 8, buyer 132. An earlier trial using
  the old controller interleaved an ACK with another log line. The
  exporter failed closed, and the rerun used the atomic writer.
* These local auction and wallet fixtures use real D12 proofs but no
  external assets. The earlier [terminal withholding](compute-log.md)
  limitation still applies. There is no cheaper claim on a partial group.

Both independent reviewers flagged the first-step geometry and the risk of
publishing after a failed helper. The shader takes m=N/2 directly, and the
sentinel's top bit excludes the bounded iteration indices. Mask output
comes from the inverse transform, not the skipped session accumulator.
The helper disables core dumps and clears private buffers on successful
dispatch. The parent verifies header, geometry, output range, EOF and
exit before publishing. A changed contraction, a late nonzero exit and
trailing data each failed without publishing the record or memo. A clean
retry in the same directory succeeded. The C++ stream regression passed,
as did 24 Rust import, sketch and memo tests with 3 ignored.

A second review raised two concrete risks. A wide-only plan could miss
the automatic comparison, so the last tensor now serves as a fallback.
For the registration shortcut, both paths require ColMaxNorm7, authenticate
the scale bytes themselves and still exchange the weight and scale hashes
with the provider. In diff-registration.log I forced all 96 memos to miss
and compared each replacement with its accelerated original. All matched
byte for byte. Ordinary registration took 23.06 s versus 1.62 s with the
same prepared cache. The confirmed purchase still settled 8 / 132.

Implementation commits d6e12c9db (Vulkan) and 236e4d4fe (buyer). The
helper and worker built from the CMake targets with a warm GGML library.
A persvati run with the old, non-atomic controller was excluded from the
browser result above, not from setup timing. The new buyer keeps the helper process isolated.
See a6069d79e, 1f92af972, 74a869720, 323a066ff and 44ccc984b for the
subsequent CPU, transport, receipt, durability and integration changes.
