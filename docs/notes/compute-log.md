# Paid encrypted Bonsai on persvati

15 December 2026 · compute · loopback only · source base 1998a414

For a first paid run, see [buyer-local Vulkan preparation](compute-adjoint.md)
and [the full purchase and exit checks](compute-hbox.md). Fresh 96-matrix
setup now takes 14–19 seconds on the tested buyer GPUs. The original
CPU timings below remain useful when the buyer lacks a trusted device.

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

## Funded encrypted continuation · 15 December, second cycle

[SDK purchase](../../dreggference/crates/dreggference-sdk/examples/private_purchase.rs)
→ [buyer](../../dreggference/crates/dreggference-node/examples/private_step.rs)
→ [GPU operator](../../dark-pouw/dark-pouw-worker.cpp)
→ [cold claimant](../../dreggference/crates/dreggference-sdk/examples/private_purchase/cold.rs).
The earlier test tab is absent in this path. The SDK runs a local auction,
reopens 140 quote units and spends the note into a registered D12 Pool5
lease for 10 plus change 130. No RPC. Trusted initial reserves, fixture
wallet identities and a local ledger. Both cryptographic profiles Everyday80.

**Decision.** Pay two units for each consecutive 24 checked projections
(six complete layers), at most four payments. The fifth tick is unused.
These are cumulative DTIK0001 frames on the funded PayWord channel.
No credit for 23 projections or an incomplete group. Credit survives a
later bad response or failure to finish the local head. This schedule
prices equal layer counts, not equal seconds. It stays inside the
registered circuit's small chain limit and avoids claiming token atomicity.

The buyer checks the GGUF and uses the same five-token prefill locally.
One R1 KSK covers all 96 ordered decode matrices. QAUTH uses the live
funded leaf as channel and zero **additional** DPW tab fee. The controller
pins the bank and supplies the buyer opening on a private pipe. The
buyer advances its release code after receipt and pre-decrypt checks.
The mailbox checks terms, scope, exact progression and preimage before
syncing the cumulative frame. The operator publishes a 33-byte local
permit from that durable result. Each group needs the previous permit.
The single-connection worker refuses other request modes and extra KSKs.
The operator directory must be private. No payer-supplied credit file
or restart of the same lease at zero is safe. No hostile same-account
isolation, proof of honest buyer release or on-chain generation proof.

The separate provider process receives a 4724-byte opening at funding
and later a 108-byte cumulative frame. It checks the path and descriptors,
signs with its fixture spend authority and proves the split with no buyer
key input. A new process can run `private_purchase prove DIR >claim.bin`.
Only the package (public statement, slab proof and two encrypted discovery
memos) goes to the ledger. Keep the directory private. The parent checks
the proof against the pinned VK, applies the nullifier, and separately
reopens both wallets. A stale root, payer timeout race or loss of the
ledger is outside this single live host test. Possessing a voucher does
not reserve settlement priority after expiry.

### Reproduction

Build the C++ Vulkan worker with this revision's `--pool5-window`.
On persvati, in the private source tree, the binary is `restartworker`.
Run from a private writable directory. The sketch directory must be new
or trusted. It contains verifier secrets. A failed check retires one sketch. The next
run takes an exclusive cache lock and regenerates retired entries only.

```sh
export SWARM_MEM_MAX=16G RAYON_NUM_THREADS=2
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export DPW_LIVE_WORKER_BIN="$HOME/mdpool/dww-compute/boundedworker"
export PRIVATE_SKETCH_DIR="$(mktemp -d)"
swarm-build cargo build --locked -j2 -p dreggference-node --example private_step
swarm-build cargo build --locked -j2 -p dreggference-sdk --example private_purchase
export PRIVATE_BUYER="${CARGO_TARGET_DIR:-target}/debug/examples/private_step"
purchase="${CARGO_TARGET_DIR:-target}/debug/examples/private_purchase"
PREPARE_ONLY=1 swarm-build taskset -c 4,5 "$PRIVATE_BUYER" decode
for mode in timeout full cut lost predelivery withhold fault stranded resume endwithhold; do
  swarm-build taskset -c 6,7 /usr/bin/time -v "$purchase" "$mode" || break
done
```

### Measurements and cuts

Persvati private tree, dev opt-level 1, two shared taskset CPUs, optimized
Vulkan worker. Source 114961e2d + 79efcc3ac. SDK and original
funded_inference Cargo builds passed. The buyer was linked to the node
rlib from the same build. Measurements are single observations under
shared load. `final-full.log` used the registered funding constructor.

| Full purchase | Result |
|---|---:|
| Auction / prove and verify funding | 793 / 942 ms |
| GGUF pin and load / local control decode | 636 / 133 ms |
| Cold private cache, outside session | 249.31 s, 43786990 B |
| Worker ready / register 96 cached groups | 101 ms / 40.390 s |
| Local prefill / encrypted decode | 635 ms / 10.727 s |
| Pack / scan / post-scan mask wait (overlap) | 10145 / 4547 / 272 ms |
| KSK / queries / replies | 118784 / 2171424 / 4146432 B |
| DPW payload in / out, 194 request-reply pairs | 2306079 / 4461473 B |
| Voucher sends including retries / one-byte replies | 1296 / 12 B |
| Cold proof / package | 266138 / 270697 B |
| Cold claimant / verify + apply + reopen | 1140 / 13.6 ms |
| End-to-end, including controls | 56.71 s |
| Largest process RSS / sampled sum of three main processes | 2343888 / 3060696 KiB |

DPW counters exclude 16 B per frame in each direction. The separate
payment pipe also carries 192 B of initial buyer authority. RSS sums
double count shared pages and omit short mailbox helpers. The full run
matched 11751 → 13 and the chain tip, with 96 compact receipts and 96
decryptions. Four acknowledgements succeeded after eight intentionally
lost replies. Each mailbox process synced before exiting. Exact retries
left the earned frame unchanged. Wrong scope, changed root, flipped frame,
stale tick, truncated claim, damaged proof and second close were rejected.

| Trial | Last worker tick | Worker / buyer quote |
|---|---:|---:|
| Full continuation | 4 | 8 / 132 |
| Cut after 53 accepted projections | 2 | 4 / 136 |
| Signed bit flip at 54, zero key reads for rejected answer | 2 | 4 / 136 |
| Buyer and outbox unavailable before second delivery | 1 | 2 / 138 |
| Buyer exits before second delivery, outbox redelivered | 2 | 4 / 136 |
| Buyer lost after second durable worker write, no ACK | 2 | 4 / 136 |
| Withhold first voucher, query 25 refused, timeout | 0 | 0 / 140 |
| No service, timeout | 0 | 0 / 140 |

Cut, lost, predelivery and withholding controls used the earlier compatible
warm SDK constructor with the same D12 verifier, reserve and explicit cap.
Full, corruption, stranded and expiry passed on the registered SDK. A bad answer
at 54 produced 53 accepted decryptions and no third voucher. The worker
can collect its latest frame even if the buyer refuses to retry. It cannot
compel payment for a response still held only by the buyer.

The first cutoff refused answer 25 but packed 89 groups. After 79efcc3ac,
the same trial packed exactly 24. This still leaves up-front registration
and at most one unpaid group. The gate assumes a single trusted supervisor,
one active session for the opening and no rollback of its private files.


After the bit flip, one mask/sketch record was renewed with fresh probes
in 1.785 s, preserving original layer and binding indices. The writer
rewrites the 43786990-byte container atomically. The next real purchase
accepted that replacement. In `stranded`, the buyer exited at tick two
before delivery. Without consulting the outbox, the claimant produced a
261578-byte proof for tick one, receiving two units. The durable delivery boundary determines what a
worker can prove even when an acknowledgement is lost.

### Independent withdrawal and restart

Market's 9796496eb export consumed the same R1 path. Set
`DREGG_EXIT_PIN` to a fresh private path outside the job directory for
`full`. In the persvati run ending in 434980 the buyer matched both
passes (616 ms prefill, 9536 ms encrypted decode). The funding parent
exited without applying the claim. Market reported on board #933 that
a fresh host accepted the 11314 B pre-service ledger and 269393 B
claim with an independently supplied 72 B pin (digest, expected channel
nullifier and amount) and fixture worker custody. Withdrawal of 8 took
vault backing from 250 to 242. Replay and redirect failed. Never import
the opening, worker folder or buyer files as a substitute for public
evidence. This relies on an authenticated latest pin and a unique host
ordering state. Copying an in-memory ledger does not establish finality.

**Fresh reviews.** GLM and Kimi independently flagged that collecting a
prefix did not complete the original job. In `resume`, the buyer exits
after tick two was delivered but before ACK. The operator and buyer
restart. The surviving supervisor checks the live lease, verifies the
stored voucher and exact outbox match, then supplies the same authority.
The new buyer recomputes the paid prefix locally with the pinned model and
fixed prompt. It registers only the remaining 48 matrices, uses fresh
masks and QAUTH sequences 49–96, and compares the full chain against
local execution. Both halves used 48 checked remote answers each.
Registration took 40.10 + 20.60 s, second continuation 4.72 s, total
78.24 s including controls and settlement. Worker 8, buyer 132. This
tests one clean paid boundary with the supervisor alive. Arbitrary
mid-query retries and concurrent controllers are outside that guarantee.

GLM's terminal withholding prediction reproduced exactly. In
`endwithhold` all 96 answers verified and the buyer selected 13, but
with tick four suppressed the worker could collect only 6 and the buyer
recovered 134. **One group of unpaid risk remains**, including the last
group. Moving payment before verification would shift that risk to the
buyer. The current operator limit bounds exposure without promising
fair exchange. The lease reserves 10, leaving 130 in immediate change.
The five-tick capacity and four-tick service cap are deliberate.

Both reviewers questioned the decryption counter. It belongs to the
Rust buyer, where verification precedes decryption. The worker key file
is for signing receipts. No production isolation is demonstrated by
fixture keys or local processes. The original buyer already compared
portable transcript digests and selected tokens. The transformed
values and secret sketch probes stay off the payment pipe.

Kimi suggested testing the saved package itself. Reopening claim.bin
through the normal ledger consumer rejected 16 changes to the public
statement, VK, statement root, slab, count, tier or delivery memos.
The original still settled. A fork of the same funding ledger rejected
the refund proof at slot 499 and accepted at 500. The live host then
refunded once. Buyer outbox publication now uses a unique temporary file
so an abandoned partial write cannot block the next publication.

A second review focused on restart. The suggested double-skip and
reset-counter failures did not reproduce. The registration loop skips
paid matrices. The generation loop still visits them and applies local
integer arithmetic. The operator initializes both prefix and answered
from the durable credit. The second session began at block 12, GID 1,
QAUTH 49 and produced 48 verified receipts, followed by a four-tick close.
Neither the controller seed nor activation state goes to the restarted
worker. Both code reviews used scoped source only, with no run directories.

`AUDIT_PROJECTIONS=1` additionally compares every returned float bit
against the independent CPU integer projection before voucher release.
All 96 matched in audit.log. CPU comparisons cost 183 ms inside a
9.577 s decode. Registration took 40.818 s, of which 18.872 s was
reported inside the C++ worker. End to end 56.07 s. For this buyer
with resident weights, local calculation remains far cheaper. The next
performance target is retaining independently verified prepared weights
across leases on both sides while refreshing session masks and retaining
retirement state. No result here establishes a speed advantage.

## Performance pass · 15 December, persvati

Run the reproduction above with the new worker and the same trusted
R1 cache. The final binaries in the private tree can also be run directly.

```sh
cd ~/mdpool/dww-compute
export DPW_LIVE_WORKER_BIN="$PWD/operator" PRIVATE_BUYER="$PWD/buyer-final"
export PRIVATE_SKETCH_DIR="$PWD/purchase-sketch" RAYON_NUM_THREADS=2
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export AUDIT_PROJECTIONS=1 DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=10240
export DPW_RESIDENT_LEASES=3
SWARM_MEM_MAX=16G swarm-build taskset -c 6,7 /usr/bin/time -v ./perf-purchase resident
```

`resident` buys the same fixed continuation on three independent local
auction ledgers. Each has a fresh funding leaf, keys for encrypted work,
buyer process, outbox, claim and settlement. One C++ process retains
public weights and their device copies. It admits each new leaf once, one
client at a time. Set DPW_RESIDENT_LEASES from 1 to 4096 (default 4096).
The worker exits at that limit instead of evicting replay history. Only the trusted local operator
writes the credit file. Restart and export tests remain separate.

| Controlled change | Measurement |
|---|---|
| PTQ1 panels, packed trit extraction | Worker registration 18.87 → 8.25 s |
| Four independent TurboSHAKE leaves per vector | 8.25 → 6.59 s |
| 16×16 byte transpose in registers | 6.59 → 1.43 s |
| Buyer registration memo hit | Non-worker portion about 21 s → 0.2 s |
| Reuse warm device and quantized weights | Both sides together 0.19 s |
| Joint Vulkan dispatch, 8 blocks | CHAIN timestamps 7240 → 3173 ms, decode 9.59 → 6.46 s |
| CPU AVX512 scan plus Vulkan packing | Warm 5.19 / 5.18 s vs 6.19 / 7.29 s for both GPU stages |

The CPU reconstructs signed dot products from two 31-bit radix limbs
in i128 before reducing modulo the stream modulus. The Vulkan path
remains available by unsetting DPW_STREAM_CPU_SCAN. GPU scans were
only 45 ms of shader time in one warm run, but synchronous uploads
waited 1889 ms on the queue. In the hybrid path those waits fell to
40 ms. Timings overlap. Staging before prefill moved some work into
local prefill without a consistent total improvement, so it was dropped.

For a joint pack the DFT still uses the distinct public spectra for
each matrix. Consecutive results occupy different ranges of a common
buffer, followed by one dispatch of independent Horner chains. At
n=2048, scratch costs 32 MiB per block. DPW_WINDOW_BLOCKS defaults to
8 (256 MiB), 1 disables grouping, maximum 16. No batch crosses a paid
window or KSK. A larger F-hat cache matters on this APU. With the old
8192 MiB budget, repeated sweeps evicted public spectra. At 10240 MiB
the warm traces had no column transform or transpose work. A resident
DRM sample reported 9525 MiB of VRAM allocations. The integrated GPU
shares system memory. Do not add this figure to process RSS as if both
were disjoint. Cold / warm hybrid host uploads were 356474888 / 2621440 B.
GPU readback was 4620288 B. DPW payload sizes did not change.

Buyer memos total 2288640 B and are built only after full registration.
Their keyed tags cover the sketch entry digest, raw PTQ1 blocks,
dimensions, name, index and scales. A hit still checks the authenticated
record, non-degeneracy, scheme, CRS, layer, geometry and remote hashes.
A damaged memo caused one miss and 95 hits. The sketch itself remains
mandatory. Corruption at answer 54 burned one record. The next purchase
refreshed just that one in 1.90 s and invalidated the corresponding memo.

GLM and Kimi suggested byte comparisons, resource bounds, failed memo
I/O and zero-column controls. Optional memo I/O now falls back to full
registration. The C++ regression passed including partial columns,
zero/invalid scales, SIMD/scalar digests and signed scan extremes. The
Rust packed client passed 14 tests with 3 ignored. DPW_WINDOW_PARITY=1
compared all 96 masks against independent per-matrix dispatches. With
GPU verification doubled and a first-run fault injected the worker
still stopped at 24 accepted queries without payment. Restart finished
48 + 48, and signed corruption earned only the first two ticks.

Registration memo 957c361f0, kernels fdfd740f3, resident driver 738c19d5c.
The registration sequence was measured progressively on the same file.
No pre-existing memo means full buyer validation (about 21 s beyond
worker preparation). Creating the private sketches is still a separate
249 s first-use cost. Profile traces are from persvati in the private
compute tree (memo1, memo2, joint8, simd-gpu, simd-hybrid, transpose,
parity, serial, allgpu). Independent leases retain no previous buyer
session. The grade of confidentiality is unchanged. A trusted operator
must rotate the process and never republish a spent grant.

A follow-up review suggested checking the high-limb accumulator and
admission at capacity. Both the source and test binary use the high
accumulator for the high product; the reported low-accumulator typo
was absent. The signed extreme-value test and real projection oracle
passed. An idle TCP connection could have burned a leaf before work.
Admission now consumes the grant on first successful group registration.

Final unprofiled operator.log included a zero-frame probe before the first
registration and retirement at three leases. One operator quantized
96 matrices total. All three jobs passed bitwise CPU comparisons, 96
receipt checks, four ticks, 16 malformed-claim controls and 8 / 132
collection. First lease with buyer memos but a new worker took 13.46 s.
Warm leases were 11.25 / 10.98 s end to end, including 5.77 / 5.47 s
for decode, 189 / 201 ms registration. Peak process RSS 2339196 KiB.
The fastest warm hybrid control was 5.11 s at 10.36 s end to end.
The public registration cache changes startup cost, not the protocol's
network volume. Roughly 3.2 s of measured CHAIN shader work remains per
decode even after grouping. These timings are observations, not a lower
bound. Local CPU decode with resident weights was still around 0.14 s.

## 16 December · retirement inventory for Ember

Board #1782 and #1801. Retired on 17 December. No Python file below
participated in the native R1 recovery test.

* `community_press/*.py` (24 files, 2,822 lines) and
  `scripts/check-community-press`: the mock host, applications,
  orchestration, tests and the offline reader. The Rust `capital.rs`
  experiment is now the `replacement_capital_*` unit tests in the SDK's
  `dreggfi_router/retained_tests.rs`.
* `scripts/compute_service/*.py` (13 files, 3,360 lines) and
  `scripts/compute-service`, `scripts/compute-service-link-test`,
  `scripts/check-service-network`. The settlement check
  `scripts/check-pool5-claim-only` is now the `retained_claim_*` and
  `two_retained_claims_fill_the_last_leaves` SDK unit tests in the same
  module. The native local path does not provide the Python pilot's
  multi-host service management.

### Owner recovery at projection 23

Persvati, 16 December. [Native Cargo test](../../dreggference/crates/dreggference-node/tests/native_r1.rs)
`native_r1_partial_first_group` passed in 39.59 s. Same registered PTQ1
model, Everyday80, local D12, Radeon worker and private sketch directory
as the [group run](native-r1.md). The buyer received SIGKILL at 23.
The funding controller exited without issuing a voucher. The owner
automatically entered its expiry wait. The test killed the supervising
market process too, moved the worker directory offline and launched a
fresh market-node with cleared environment and the fixture wallet.
Wallet 44 was refused without a spend. Wallet 42 recovered 10 plus 130
change. Losing the local refund reply and reopening yielded the same
bill, one additional leaf, one consumed channel and unchanged vault.

The ordinary noncompact `buy-encrypted ORDER` command returns exit 76
with a refund bill. No controller, worker, sketch or model path is
required on owner-only reopen. Retain the original private order,
including the buyer opening, first mandate, authenticated funding pins
and ordered market. The existing first-group portal slot fences out
a competing release before ServiceWatch requests the SDK timeout.
Selected work, including a missing selected body, must never be inferred
idle. This assumes intact local storage and the pilot's wallet identity.
SlotClock conservatively restarts the local 450 to 500 wait on cold open
(400 ms per slot). It establishes no remote chain finality.

With the native R1 build and exports from that run, execute on persvati:

```sh
swarm-build taskset -c 8,9 cargo test --locked --offline --profile dev -j2 \
  -p dreggference-node --test native_r1 -- --ignored --exact \
  native_r1_partial_first_group --nocapture --test-threads=1
```

## 16 December · From group authorization to operator-held collection

On persvati the live primary now has two independent processes connected
over pinned iroh. The buyer has no DPW executable. The provider has no
buyer model verifier, sketch directory or PayWord seed. Its local worker
loads the pinned PTQ1 model and serves the encrypted stream on loopback.
The provider authenticates the funding caller, checks the funded D12
opening and pinned snapshot and starts a fresh worker key. Each group
requires its cumulative payment on a separate control stream before the
C++ window advances. The normal path returns the operator's own claim to
the withdrawal wallet. The pilot trusts the funding peer for the snapshot,
the local operator for its key custody, and one ordered host for settlement.

### What Lean establishes

* [R1Authorization](../../panzk/lean/PanZk/Bushel/R1Authorization.lean)
  links each successful group to 24 consecutive model observations with
  the expected identity and payment bindings, no local debit and an
  external increment of two.
* [R1Session](../../dreggference/lean/Dreggference/R1Session.lean) models
  one-shot settlement by nullifier, including interleaved timeout and
  collection attempts. At expiry either can win first. Replacements
  cover the remaining absolute positions and preserve the eight-unit sum.
* [R1Schedule](../../dreggference/lean/Dreggference/R1Schedule.lean)
  characterizes the ten primary and suffix rows. The Rust buyer and
  cold claim paths call the generated table. A D12 witness test checks
  proceeds and refunds against those rows. Schedule generation is compared
  byte for byte. The fifth reserved primary tick buys no model work.
* [R1Delivery](../../dreggference/lean/Dreggference/R1Delivery.lean)
  proves, for histories over its eleven-event prerequisite order, that the
  buyer's projection cannot distinguish an unsent frame from provider
  custody after a lost reply, and that credit permits local proof creation
  before any ACK. The events are not derived from the Rust code.
* [R1Composition.earned_split](../../dreggference/lean/Dreggference/R1Composition.lean)
  derives the checked prefix and the single payout/refund split for a
  valid first claim under the same order and publication assumptions.
  Authenticated events, correct arithmetic checks, storage durability,
  valid proof admission and atomic ledger consumption are assumed. This
  is not an implementation refinement proof or an eventual-payment theorem.

### Operator-first recovery

[Cargo test](../../dreggference/crates/dreggference-node/tests/native_r1_peer.rs)
`collect_after_loss` stops the provider after synchronizing its fourth
credit and **before** returning the ACK or generating the claim. The buyer
retains its own final authorization and answer but observes only three
credits. The CLI refuses to infer receipt. A cold operator with the
original ordered market runs `private_purchase r1-collect JOB`. The
test moves the buyer directory offline. The operator proves and withdraws
eight, then recovers the same terminal. The returning buyer replays the
answer and the funded withdrawal, sees 130 change plus two refunded, and
recovers tokens [11751, 13]. Its mirrored worker file still says tick three.

The buyer now receives an independent approval secret over its private
pipe. A suffix that exhausts its channel reveals its final PayWord
preimage, so using the payment seed to derive the approval key would
expose a separate authority. Use matched buyer/controller builds. The
controller remains responsible for that secret during unfinished work.
The paid operator needs neither secret after receiving its fourth frame.

### Reproduction

Use the private exports and warm sketch instructions in [native R1](native-r1.md).
Run the producer/controller with the test hook only on disposable state.

```sh
(cd dreggference/lean && swarm-build taskset -c 12,13 lake build Dreggference.R1Composition)
swarm-build taskset -c 12,13 scripts/check-r1-schedule
swarm-build taskset -c 8,9 cargo build --locked -j2 \
  -p dreggference-node --features dreggference-node/fault-injection,dreggference-sdk/test-funding-interruption \
  --example private_step --bin market-node \
  -p dreggference-sdk --example private_purchase --example earned_exit
swarm-build taskset -c 8,9 cargo test --profile dev --locked -j2 \
  -p dreggference-node --test native_r1 --test native_r1_peer \
  -- --ignored --test-threads=1
```

For a normally connected primary, create separate fresh identity files
with `private_purchase r1-identity NEW_KEY_FILE`. The provider's file is
`identity` under a new private state directory. Give that provider the
trusted buyer ID and run `private_purchase r1-provider 127.0.0.1:0 STATE BUYER_ID`.
The buyer sets `DREGG_R1_IDENTITY` to its own file and `DREGG_R1_PROVIDER`
to the descriptor from `STATE/ready` after independently checking the ID.
Use `market-node buy-encrypted ORDER`. Reopen the same order after a cold
collection. The provider's private job is under `STATE/job`. Collection
requires `DREGG_LOCAL_WORKER=43`, the real `DREGG_MARKET_ROOT` and
`EARNED_EXIT`. Do not give the provider a fork of the market.

Scope is one operator per private peer session, workshop identities 42/43,
fixture time and local D12 test assets. Settlement keys and enrollment
remain under one administrator. A single-use endpoint is not an unattended
multi-tenant worker. The test does not establish remote ledger access,
cross-host connectivity or network privacy against traffic analysis.

Measured on persvati, Everyday80 R1, Radeon Vulkan with CPU scanning.
The generated schedule matched byte for byte. All 11 focused Rust tests
passed. The five native local interruption cases passed in 133.50 s.
The final three peer cases passed in 52.67 s with warm private sketches.
In the lost-ACK case the test additionally removed the provider's cached
funding snapshot. The wallet rebuilt it from the authoritative ordered
history and matched the old bytes. The cold claim envelope was 267,881
bytes. The ordinary peer path returned 268,345 bytes. Both trials
recovered the exact output IDs and one D12 spend, vault 250 to 242.
Those sizes are individual randomized proofs with their envelopes.
The Lean build checked the linked statements with standard axioms.
No Python, public deployment, external funds or production credentials
participated. The private Cargo lane used the prior warm R1 build tree
and matching source changes, without unrelated concurrent workshop edits.

## Dec 16 · Native R1 in fi-demo Compute

Choose Native R1 in Compute or Find (`#buy/native`). The static build reads a
signed order, including a bundled real 24 + 72 handoff. The private loopback
build also starts and reopens one local D12 order. [Launch instructions](../../dreggference/web/README.md#native-r1-in-compute).
The browser controls the Rust buyer. The native buyer owns verification and
the Bushel grants. Browser WASM, Solana and Sepolia settlement stay separate.
No public origin was contacted or deployed for these tests.

The host checks the original channel, ordered funding and first spend, selected
R1 publications, buyer authorization, terminal record and recovered wallet
notes. Idle expiry requires the selected retirement digest. No worker mirror
determines the bill. The browser checks a domain-separated Ed25519 attestation
and the table emitted from the same Lean policy as Rust. Local delivery opens
a salted commitment to the two little-endian IDs and exact continuation
bytes. The opening, prompt, answer, order path, ledger and payment credentials
are excluded from export. A new key in the same file cannot authenticate an
issuer. Compare a separate key pin. The host and its fixture ledger are
trusted. This signature cannot establish model use, confidentiality or
finality. No theorem connects the HTTP server, browser or signature to Lean.

Run in the private environment above after building the web assets. Use
new owner-only test directories. Test builds enable the interruption hooks.

```sh
umask 077
export DREGG_R1_WEB_DIST="$PWD/dreggference/web/dist"
check=dreggference/web/scripts/native-r1-check.mjs
swarm-build taskset -c 12,13 scripts/check-r1-schedule
(cd dreggference/web && swarm-build taskset -c 12,13 npm run check &&
 swarm-build taskset -c 12,13 ./node_modules/.bin/vite build)
swarm-build taskset -c 8,9 node "$check" "$DREGG_R1_WEB_DIST" "$PWD/fi-new"
NATIVE_R1_CRASH=1 swarm-build taskset -c 8,9 node "$check" "$DREGG_R1_WEB_DIST" "$PWD/fi-cut"
swarm-build taskset -c 8,9 cargo test --profile dev --locked -j2 -p dreggference-node \
  --test native_r1 --test native_r1_peer --no-fail-fast -- --ignored --exact \
  native_r1_partial_first_group collect_after_loss --test-threads=1 --nocapture
```

Persvati, warm sketches, two CPU threads, Everyday80, pinned Ternary Bonsai
2B PTQ1_0, Chrome 154, Node 24.22.3. The production bundle used the workshop's
existing WASM assets. The Rust build reused the private R1 source lane with
the scoped changes, excluding unrelated concurrent work. Times below are
single observations including UI polling, not distributions.

* Text input `The capital of France is` delivered `[11751,13]` and exactly
  ` Paris.` in 22.273 s. One token chosen locally, one paid continuation.
  Four 24-projection groups at two each. One 10-unit reservation, 8 paid,
  2 returned, buyer 140 to 132 and vault 250 to 242. Initial cold-process
  reopen took 4.083 s. The old 2 s poll could add nearly another 2 s.
  Completion now wakes waiting pages immediately.
* Exact IDs `[760,6511,314,9338,369]`. Killed only the web host at 7.452 s,
  after first authorization and before result publication. The native buyer
  survived. Two new hosts recovered the same 638-byte envelope and delivery
  in 2.236 and 2.235 s after clicking reopen. Native calls took 2.132 and
  2.099 s. The market head did not change between reopens. The complete
  crash test took 23.50 s. Browser response bytes across all pages were
  476,362, including assets. GNU time's 851,576 KiB max RSS omits the
  orphaned buyer. A first harness attempt reused a download folder and
  stopped before comparison. The passing rerun used unique folders.
* Live cut at projection 23, no voucher, funding process gone, supervisor
  killed, worker removed, timeout spend recovered after losing even the
  refund response. Chrome reopened with model and helpers unset in 212 ms.
  0 paid, 10 returned, 130 change, buyer 140, vault 250. Receipt 640 bytes.
* Pinned loopback peer quit after credit four before ACK or claim.
  Operator collected independently with buyer files offline and provider
  cache absent. One 272,513-byte claim, 8 withdrawn. Chrome reopened in
  2.252 s, same delivery, receipt 637 bytes. 96 worker layers on AMD Radeon
  Graphics RADV STRIX1 Vulkan 1.4.335, CPU scan and Horner. Stream counters
  recorded 194 uploads (356,474,888 bytes, 105.49 ms wall) and 48 downloads
  (4,620,288 bytes, 0.92 ms GPU). These counters cover device transfers,
  not network traffic. Receipt sizes are compact JSON without a newline.
  The two Cargo cases with Chrome took 59.23 s total and 2,338,616 KiB
  GNU time max RSS. They share one private machine and fixture clock.

Final text-path runs after anonymous stdin and completion notification,
with the same DOM checks, host restart and independent static import:

| Prompt | Exact output | IDs | Native buy | Click to verified delivery | Reopen |
| --- | --- | --- | ---: | ---: | ---: |
| The capital of France is | ` Paris.` | 11751, 13 | 18.938 s | 19.029 s | 2.255 s |
| The capital of Japan is | ` Tokyo.` | 25358, 13 | 16.334 s | 16.498 s | 2.250 s |

Both receipts were 638 bytes. The France run took 24.75 s including
Chrome startup, restart, static verification and screenshots, 2,337,300
KiB max RSS. The Japan case first compared DOM bytes to the private saved
result. The test now pins that separate regression vector. The same
receipt was checked again in the portable HTML opened from disk, without
a buyer. The driver counted zero off-host HTTP(S) requests in the pages
it instrumented. This is a browser observation, not network attestation.
One early test overlapped Cargo relinking the host with a reopen and
failed to find the old executable. Linux host launches now use
`/proc/self/exe` to keep the same running image.

```sh
export NATIVE_R1_PORTABLE="$PWD/DreggFi-R1.html"
swarm-build taskset -c 12,13 node dreggference/web/scripts/pack-workbench.mjs "$NATIVE_R1_PORTABLE" --native
NATIVE_R1_ALTERNATE=1 swarm-build taskset -c 8,9 node "$check" "$DREGG_R1_WEB_DIST" "$PWD/fi-japan"
```

The assembled HTML SHA-256 was
`c434b3ae87bcf20130ea7607f29a8a5f5a55bbb7617e899f8aa2dfc6932ca7f2`.
It includes other workshop tools. The notice module used the current
CallTree source in a private WASM build. Only the R1 route was exercised
in this package. Remaining work includes an independently anchored issuer
and ledger, separate administrative domains, and authenticated execution
evidence a third party can verify. A portable signature alone grants none
of those properties.
