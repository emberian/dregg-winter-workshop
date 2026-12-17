# Which DreggOS component made the decision?

16 December 2026 · Compute · persvati · Private tests only

**Later result.** [Native R1 group recovery](native-r1.md) connects 24 live
encrypted projections to one collectible local D12 tick and exercises the
replacement through the final token. The two narrower experiments below
remain useful controls.

Two native results now meet different parts of the purchase contract.
A real encrypted Bonsai receipt can resume a Bushel after restart. A Lair
can pay for an accepted class upgrade and recover the spend after losing
the acknowledgement. **The upgrade earned the money. The Bonsai test
wrote a result and earned zero.** Neither test runs the press.

## Trace the authority before counting a feature

| Path | Decision and durability | Boundary |
|---|---|---|
| Encrypted R1 purchase | [Packed client](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs) checks the receipt and sketch. [Private step](../../dreggference/crates/dreggference-node/examples/private_step.rs) counts verified projections, issues PayWord per 24 and persists the frame. Managed mode publishes the result before the final voucher. [Market node](../../dreggference/crates/dreggference-node/src/market/encrypted.rs) recovers the funded prefix and replacement. | In this pilot the buyer controls the release. The [LAN service](../../scripts/compute_service/runtime.py) and [funding observer](../../scripts/compute_service/observer.py) also rely on Python for role operation, custody and admission evidence. Each order has a separate local market. |
| Whole-pass purchase | [InferencePolicy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) resolves a Soonvar through Powercall and checks the admitted replay before paying. [Recorded client](../../dreggference/crates/dreggference-node/src/paid_service/client/recorded.rs) persists the callback. | The worker sees the prompt. [Recovery evidence](controller-restart.md) from this path cannot establish confidential execution. |
| Model receipt | [AgentPendingForm](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs) pins channel, model ID, sequence, query root and worker key hash. [Bushel](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs) checks the ML-DSA signature, parks evidence and requires separate authority to resume. | The model result digest covers output roots and fee. The model receipt alone supplies no arithmetic proof or right to charge. [The zkML caveat](../../panzk/crates/panzk-zkvm/src/zkml_oracle.rs) checks a different public layer relation. |
| Paid class change | [Lair](../../panzk/crates/panzk-zkvm/src/lair.rs) prepares the Pool5 cell turn, runs the Bushel ratchet, checks its measure, signs the BeltLatch and commits the award. [Portal](../../panzk/crates/panzk-zkvm/src/anchor_powercall/publication.rs) selects one successor in trusted local storage. | The [Spined daemon](../../panzk/crates/panzk-zkvm/src/spined.rs) routes ordinary signed calls to Bushel. A network call to change a class does not automatically execute the Lair bounty wrapper. |
| Personal and consensus | [Personal continuation](personal-continuation.md) uses Lair and a strict local origin program. The [new reservation delegate](consensus-native.md) uses the native Lair obligation book. | The reservation delegate collects signed capacity receipts before funding. The [conditional ETH experiment](conditional-projection.md) still made voucher release decisions in Python. |
| Settlement | [Retained claim](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/retained.rs) checks an ordered SDK effect, preserves exit space and supports recovery. | A receipt for a claim does not authorize the next purchase. The next spend requires a separate proof and authority. |
| Community press | [Python kernel](../../community_press/kernel.py) owns application decisions, signer checks and balances. | Exclude all 45 decisions and all 39 tests from DreggOS execution evidence. No production entry point changed. |

This is a source trace of specific paths. The other lanes' full workloads
were not rerun here. The [manual](../manual/one-turn.md) asks the stronger
question of what a recipient can recover and spend.

## Run 1 · Real R1 → parked reply → cold Bushel

[New Rust test](../../dreggference/crates/dreggference-node/tests/conditional_bushel.rs)
· [Native verifier](../../dreggference/crates/dreggference-node/examples/conditional_replay.rs)

The first process opens a local agent and suspends from the saved request
and test pins before it opens the responses. This replays a previously
captured request. The original buyer did not suspend this Bushel before
network dispatch. The input is projection 24, matrix index 23, of the
private Everyday80 R1 capture. The verifier checks signed QAUTH, worker
Ed448 and ML-DSA evidence and recomputes the encrypted answer at offset
zero using the pinned 429,183,456-byte PTQ1 model. The test compares the
verifier's request and receipt digests before parking the evidence and
making an owner resume tag.

A valid signed receipt for 23 fails the pending form. A changed output
root fails the signature. Keeping the authentic receipt and changing
the ciphertext fails the separate verifier. The pending image stays
unchanged. The process exits after exporting a 5,471-byte parked snapshot.
A fresh process without the fixture, verifier or model paths checks the
snapshot, refuses an older image and a missing approval, then commits the
result digest once. A second restore from 1,358 bytes refuses redelivery.
The accepted turn has no asset delta. Final observed run 2.29 s, maximum
RSS 954,580 KiB. This is one encrypted projection, with no token generation.

The test trusts its configured verifier, capture pins, fixed local MAC keys,
test registration floor, clock and temporary checkpoint directory. The
signer approves after verification. There is no independent backup freshness
service, preauthorized deputy or proof that a particular machine ran the
model. The worker signature and independent arithmetic check answer
different questions.

## Run 2 · Native payment through an interrupted upgrade

[New restart test](../../panzk/crates/panzk-zkvm/src/lair/tests/funded_upgrade/native_recovery.rs)
· [Shared phase checks](../../panzk/crates/panzk-zkvm/src/lair/tests/funded_upgrade/restart.rs)
· [Prior funded upgrade](funded-upgrade.md)

The previous supervisor selected a phase and supplied the latest image.
Each Rust child now follows the existing portal decisions from a slot
derived from the host and bounty terms. The [Lair archive](../../panzk/crates/panzk-zkvm/src/lair/continuation/archive.rs)
durably stores the body before publishing its address. The parent starts
processes and injects failures. It never tells a child which stage won.

| Selected state | Image bytes | Check |
|---|---:|---|
| Parked | 48,705 | A live reservation blocks installation. No award. |
| Paid | 51,035 | After expiry the original proposal installs and pays 25 local units. Worker exits before ACK. |
| Delivered | 4,983 | The pending 45,868-byte Catena evidence is delivered once. |
| Spent | 5,173 | A second cell spends the contributor's output. Supply stays 25. |

Withhold the paid body, leave the older image intact, and try to replace
the selection. The portal refuses. A fresh process without certificates
halts before starting delivery. Restoring the exact selected body allows
progress. A genuine earlier ledger combined with the genuine paid latch
fails even under a recomputed outer pin. The final process finds two
spent inputs, one signed emission and no pending call.

The fresh test took 0.93 s and 53,672 KiB maximum RSS, excluding certificate
production. Standard128 genesis and replacement certificates were
1,148,476 and 1,144,284 bytes. Production took 37.43 and 36.89 s.
A first 9 GiB scope was too small. Both succeeded under the host's shared
slice with a 19 GiB job limit. The worker exits deliberately after commit.
No machine power loss was simulated. This test assumes one intact trusted
directory. The archive address authenticates the selected bytes. The
phase's SHA-256 is derived locally. Rolling back the directory or running
two independent stores defeats freshness. The checkpoint covers Bushel,
Pool5 and latch state under a reproducible funded fixture and keys.
It does not migrate a general live vat.

## Reproduction

Use an offline workshop host with compatible dependencies. Keep all
capture files private. The two tests are ignored by default. Check that
each exact invocation reports one passing test.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 CARGO_PROFILE_TEST_DEBUG=0
export DWW_R1_CAPTURE="$HOME/mdpool/dww-activities/buyer/conditional24"
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
swarm-build taskset -c 6,7 cargo build --locked --offline -j2 -p dreggference-node --example conditional_replay
export DWW_R1_VERIFIER="${CARGO_TARGET_DIR:-target}/debug/examples/conditional_replay"
swarm-build taskset -c 6,7 cargo test --locked --offline -j2 -p dreggference-node --test conditional_bushel -- --ignored --exact r1_bushel --nocapture
export DWW_FUNDED_UPGRADE="$(mktemp -d)"
swarm-build taskset -c 4,5 cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example upgrade_producer
for name in genesis upgrade; do
  SWARM_MEM_MAX=19G swarm-build taskset -c 6,7 "${CARGO_TARGET_DIR:-target}/debug/examples/upgrade_producer" "$name" "$DWW_FUNDED_UPGRADE/$name.cert"
done
swarm-build taskset -c 4,5 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- --ignored --exact lair::tests::funded_upgrade::restart::native_recovery::paid_restart --nocapture
```

On persvati the full workspace lacked the offline iroh index entry.
I used a private source export at `16a80918a` plus the two test changes,
narrowed the private workspace member list to panzk-zkvm and its path
dependencies, and let Cargo prune the private lock offline. The fresh Cargo
test build took 14m36s. The R1 test was linked with rustc 1.99.1 against
the resulting zkVM library and compatible cached dependencies. The existing
conditional_replay binary matched the example's source checkout and had
SHA-256 `67d3a1a1327c8762fb1ab0ba73298c4bc6ffa2e5bd5501f74e4be5017bfed4c9`.
The producer used current witness inputs and a warm zkVM library. The fresh
receiver checked both certificates. No checked-in build configuration
changed. Seven additional native controls and the three-process live
upgrade test passed.

## The next decision

Give one already funded R1 group a native suspended call before dispatch.
Bind the original channel, provider, exact ordered work, price, expiry and
prior earned tick. Require the buyer's actual verification of all 24
projections, and preserve delivery before the last tick. Stop after
verification but before issuance. A replacement must recover the original
authorized result and deliver the same voucher or show exactly what right
is missing. The substantive test is whether one paid prefix remains
collectible and a second charge is impossible after losing the ACK.
Keep local Bushel accounting at zero when the same value settles in D12.
