# A verified R1 group survives the buyer process

Compute · persvati · 16 December 2026 · private workshop assets

The unit of payment is **24 consecutive checked projections on one funded
channel**. Four such groups buy one greedy continuation after local prefill.
A completed group is eligible for release. An operator has a collectible
claim once it holds the cumulative voucher. Settlement still requires the
D12 host to accept it before a competing close. A published buyer checkpoint
alone gives the worker no spending power.

## What actually runs

[market-node buy-encrypted](../../dreggference/crates/dreggference-node/src/market/encrypted.rs)
launches the [Rust SDK purchase](../../dreggference/crates/dreggference-sdk/examples/private_purchase.rs).
It opens a private D12 auction, checks the live funded leaf and retains the
payer seed. The ordinary noncompact managed purchase and its suffix use
the [group policy](../../dreggference/crates/dreggference-node/src/paid_service/r1_group.rs).
A matching [private buyer](../../dreggference/crates/dreggference-node/examples/private_step.rs)
and a C++ Vulkan worker perform the encrypted work. No Python process
participates. The model path is mandatory. The loader checks the registered
429,183,456-byte Ternary-Bonsai-2-2B-PTQ1_0.gguf with SHA-256
`36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa`.

1. [Funding admission](../../dreggference/crates/dreggference-node/src/paid_service/r1_group/funding.rs)
   checks the opening, original ordered snapshot, channel position, current
   unspent leaf, delivery descriptors and terms. The buyer binds the prompt
   digest, pinned worker keys, model, funding, previous decision and local
   tick before dispatch. A suffix enters at the absolute model position
   with a fresh channel and a local tick counter starting from zero.
2. [BushelHost](../../dreggference/crates/dreggference-node/src/paid_service/r1_group/host.rs)
   suspends one owner-signed ModelReceipt form per query before sending it.
   Each accepted result writes one addressed cell. Each subsequent form
   references its predecessor. The observation class has an empty method
   table and no local debit. The buyer's native verifier checks the
   response and sketch. The [accumulator](../../dreggference/crates/dreggference-node/src/paid_service/r1_group/evidence.rs)
   consumes the corresponding VerifiedPayment with the worker receipt,
   including absolute sequence, matrix and output binding. At 96 the buyer
   must publish the transcript and pin before releasing the last tick.
3. Persist the group digest, delivery digest, Bushel checkpoint pin, final
   boundary and checkpoint. AES-256-GCM-SIV uses a key derived per decision
   and authenticates its binding. Exact retries must yield the same bytes.
   The [existing portal](../../dreggference/crates/dreggference-node/src/paid_service/r1_group/publication.rs)
   selects one body per funded leaf and local tick in the trusted outbox.
   The buyer reopens the selected image and checks funding again before
   issue. A missing selected body is an error. A freshly launched buyer
   rechecks all earlier decisions without reissuing earlier frames.
4. The controller checks publication, validates the exact 108-byte frame,
   records worker credit and acknowledges. The worker's proof and
   [earned_exit](../../dreggference/crates/dreggference-sdk/examples/earned_exit.rs)
   consume the channel. The test independently reads ordered snapshots,
   checks first spends and invokes each wallet again without buyer state.

## Reproduce on a private build host

Use the current Vulkan worker built with `--pool5-base` and
`--pool5-ticks`. Earlier resident workers can finish the primary and
then fail to start the suffix. Keep the buyer's sketches, logs, openings,
test keys and order directory private. Use absolute paths throughout.

```sh
umask 077
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=16G
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
export DPW_LIVE_WORKER_BIN=/absolute/path/to/llama-dark-pouw-worker
export PRIVATE_SKETCH_DIR="$(mktemp -d)"
export DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=10240 AUDIT_PROJECTIONS=1
swarm-build taskset -c 8,9 cargo build --locked -j2 \
  -p dreggference-node --bin market-node --example private_step \
  -p dreggference-sdk --example private_purchase --example earned_exit
debug=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd -P)
export MARKET_NODE="$debug/market-node" PRIVATE_BUYER="$debug/examples/private_step"
export PRIVATE_PURCHASE="$debug/examples/private_purchase" EARNED_EXIT="$debug/examples/earned_exit"
swarm-build taskset -c 8,9 "$MARKET_NODE" buy-encrypted "$PWD/fresh-order"
```

For the [fault suite](../../dreggference/crates/dreggference-node/tests/native_r1.rs),
use the same exports and a private test build. The tests start fresh orders.

```sh
swarm-build taskset -c 8,9 cargo build --locked -j2 \
  -p dreggference-node --features fault-injection --example private_step
swarm-build taskset -c 8,9 cargo test --locked --profile dev -j2 \
  -p dreggference-node --lib -- r1_group:: r1_projection_evidence_is_single_use_and_ordered --test-threads=1
swarm-build taskset -c 8,9 cargo test --locked --profile dev -j2 \
  -p dreggference-node --test native_r1 -- --ignored --nocapture --test-threads=1
```

## Observations and failure boundaries

Earlier native runs used explicit opt-in. The final suite clears that
variable so it tests the noncompact managed default. A fresh order opens
one local ledger with an auction allocation of 140 buyer units. The
initial reservation holds ten. The quoted continuation costs eight.

On persvati the five live SIGKILL histories ran serially in **101.70 s**
with warm sketches, maximum RSS 2,337,596 KiB from GNU time. Ten focused
Rust tests passed in 3.20 s, including a small-ring transport control.
Those ten are separate from the pinned model evidence. Cargo built the
executables and library tests from the full workspace with the locked
iroh dependency. The live integration test harness was linked directly
with rustc against the matching warm Cargo libraries to avoid rebuilding
unrelated binaries. The private build used base `2ca9747d7` plus the
changes to the managed purchase and its tests.

| Buyer interrupted | Observable obligation |
|---|---|
| After 23 checks | No voucher, worker credit or replacement. The funded leaf remains unspent. Refund after expiry is outside this test. |
| After authorizing the first complete group, before issuing its frame | Cold buyer recovers tick 1. Two discarded acknowledgments yield identical bytes. First worker withdraws two. |
| After syncing the first frame, before sending | Recovery compares the fresh frame with the durable original before accepting it. Same payout after two lost acknowledgments. |
| After 30 checks | First worker keeps one tick. Six extra projections earn nothing. Replacement reconstructs the first 24 locally and starts at 25. |
| After publishing the answer, before issuing tick 4 | Restore and validate all four selected images, recheck the pinned result and settle eight without replacement. |

The split histories verify both wallet withdrawals again after the last
spend, unchanged first-spend pins, refusal of a changed prompt and
identical order replay. Initial vault 250, then 248, then 242. The paid
sequence consumes 96 verified projections. The 30-check interruption
performs 102 remote projections including six discarded checks. The exact
input IDs `[760, 6511, 314, 9338, 369]` produce output IDs `[11751, 13]`
and bytes ` Paris.` including the leading space.

In the first case with a completed group on the default route, the four
8,233-byte encrypted images occupied 32,932 bytes before mandates and
portal records. The four groups spent 184.495 ms in the instrumented
suspend and acceptance paths, 89.476 ms sealing and committing, and
44.247 ms in five authorization calls including recovery. These are
component timings, excluding process start and model loading. The cold
buyer reloaded the pinned GGUF in 604 ms. Its authorization call took
5.349 ms. The two D12 exit proofs were 269,424 and 260,232 bytes and took
945 and 952 ms to produce. This includes no public chain transaction.

The AMD Radeon Graphics device used RADV STRIX1 and Vulkan 1.4.335 with
CPU scanning. The 96 worker profiling records reported 2,918 ms of CHAIN
shader time. The buyer also compared every paid projection with CPU
integer execution. On the 30-check cut the two paid spans recorded
2,171,424 query bytes, 4,146,432 response bytes and 237,568 KSK upload
bytes. These counters exclude the six discarded checks, framing, setup,
proofs and storage. One cold generation of the 43,786,990-byte private
sketch cache took 251.79 s. That first trial paid the first worker, then
the cached worker binary refused the replacement flags. The subsequent
runs used the current worker source linked to compatible warm Vulkan
objects and a warm sketch cache.

## What must survive

The original SDK funding controller holds the PayWord seed, authenticated
terms and exclusive job lock. A buyer process can die. A lost funding
controller is a different failure. The signer uses a group-specific
ML-DSA identity derived from buyer custody. The observer checks the
worker's ML-DSA receipt. The buyer's packed verifier and pinned inputs
supply arithmetic assurance. A third party cannot infer weight use or
plaintext correctness from the receipt signature or the encrypted image.

The host directory, pilot clocks, initial identities, matched executables
and private files remain trusted. The buyer checks funding at admission,
commit and release. The SDK checks again before credit. These operations
do not share a distributed atomic commit. Rolling back the only ordering
store is outside the guarantee. An absent selected body fails closed.
Mid-group exposure cannot be undone. This recovery covers one primary
interruption between complete frames. Torn frames, replacement loss,
refund scheduling and complete controller loss need separate protocols.
The compact signer service, ETH service and original Python LAN
supervisor are outside the tested path.

Review led to a separate encrypted image key, repeated live funding
check, parser controls, the synchronized-frame case and the partial group
cases. The EOF probe reads a one-byte Rust array `[0]`. The current
consumer uses the existing Market, BushelHost,
portal, PayWord, SDK and wallet code. There is no general SemVM application
installation claim here.
