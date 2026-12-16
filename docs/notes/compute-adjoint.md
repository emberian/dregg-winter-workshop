# Preparing encrypted Bonsai before the first purchase

15 December 2026 · compute · private workshop hosts only

| Host | Prior CPU setup | Local GPU setup | First registration after GPU setup |
|---|---:|---:|---:|
| persvati, Radeon 890M | 249.31 s | 24.82–30.15 s | 1.61–1.72 s |
| hbox, RX 6750 XT | 367.84 s | 26.18 s | 2.50 s |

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
the transpose transform and constructs the original sketch. The 1.538 GB
of traffic counted by the buyer goes through **local pipes**, not over the
service link. The reader decodes one matrix ahead. The bounded channel
prevents a second copy of the entire expanded model.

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
swarm-build taskset -c 4,5 scripts/check-purchase-journey \
  target/debug/examples/private_purchase new-run --expect hybrid \
  --prepare-vulkan "$helper" --withdraw target/debug/examples/earned_exit
swarm-build taskset -c 4,5 scripts/check-buyer-adjoint "$helper"
```

For preparation alone run `private_step prepare-vulkan HELPER` with
the absolute helper path. Optional `--audit` checks every matrix.
`--audit-gate` builds only the fused first gate for differential tests
in a separate directory. A missing device or failed check aborts. Omit
the setup option to reuse an existing cache or the original CPU path.

## Integrated observations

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

Implementation commits 76ab4b9bd (Vulkan) and 2f6af2e87 (buyer). The
helper and worker built from the CMake targets with a warm GGML library.
A persvati run with the old, non-atomic controller was excluded from the
browser result above, not from setup timing. The next measurable costs
are CPU tensor conversion, court commitments and copying expanded integer
weights to the helper. Moving this code into the trusted buyer process
could remove copies but would also change crash isolation.
