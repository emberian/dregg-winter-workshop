# What the handoff actually proves

The Lean Solana client result depends on a **patch against
`~/dev/dregg-lean-solana` outside this repository**. The
[patch and reproduction notes](../../consensus/research/lean-client/README.md)
describe that fork. A workshop checkout by itself cannot reproduce the
client result. The Ethereum checkpoint writer uses a separate Rust verifier.

## Ethereum finality now gates the Solana fill

16 December 2026, board #1780. The [native checkpoint program](../../dreggference/crates/dreggference-eth-checkpoint/src/lib.rs)
runs the [Fulu verifier](../../consensus/src/bin/eth_replay/mod.rs) in
the Agave runtime. The adapter requires the writer ID, the **one enrolled
account address**, the exact 212-byte layout and the published DRGXCP02 tag.
The genesis DRGXIN02 account cannot authorize a fill. Neither can an
identical copy under the right owner at another address. The legacy
private relay's DRGXCP01 export has no authority over this path.

A permissionless [SDK submission](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter/ethereum.rs)
uses the adapter's signed upload and close instructions. Publication
reads the assembled evidence without trusting the upload keys. The
caller requests a specific execution hash. Only a matching **finalized**
execution leaf can advance the head. The writer checks the current
committee against the retained beacon root, verifies SSZ execution and
finality branches and a two-thirds BLS aggregate, and checks a committee
handoff when the next period signs. It retains the new finalized beacon
root and slot. Chain, vault, runtime digest, Spine, genesis validators
root and the trusted observation ceiling remain unchanged.

### What the tests distinguish

* The historical mainnet update contains both a signed attested execution
  block at 26,635,769 and a finalized block at 26,635,692. The first
  request returns the writer's target-mismatch error after signature
  verification. The second advances the checkpoint to beacon slot
  15,876,128. The mainnet capture has no workshop fill.
* The [funded SDK test](../../dreggference/crates/dreggference-sdk/tests/support/origin_adapter.rs)
  uses two **real Osaka block 3 headers with the same parent**. One
  contains a valid fill. The other reaches expiry with no fill. The
  [test committee](../../dreggference/crates/dreggference-sdk/tests/support/finality.rs)
  uses 512 local BLS keys and synthetic SSZ envelopes around these
  execution hashes. The SBF programs check actual header, code, account,
  storage, receipt and order evidence. The test binds the approved code
  digest independently of the supplied fill.
* In the losing branch the committee attests the fill while only its
  parent is final. A later update finalizes the competing block and
  attests its captured child. The original fill fails **at the adapter
  instruction**. Escrow and solver balances stay unchanged. A separate
  bank fork finalizes the fill's own hash and the same evidence pays the
  solver 5,000,000,000 test lamports. The two forks diverged before
  finalization. Neither run rolled back a finalized payment.

Two writer tests and five SDK checks passed on hbox. The second-update
test rejects an otherwise signed successor that opens a different
same-slot parent. Changing a finality branch under an intact aggregate
also fails. The original successor passes. A later signature past the
receiver's fixed ceiling fails without moving the head.

| Update | Payload | Uploads + publish + closes | Signatures | Temporary rent | Fees |
|---|---:|---:|---:|---:|---:|
| Mainnet fixture | 137,354 B | 45 + 1 + 3 | 97 | 699,891,920 | 485,000 |
| Private committee | 59,197 B | 19 + 1 + 1 | 41 | 301,431,960 | 205,000 |

Figures are for the local 4,096-byte signed frame profile. Rent and
fees are test lamports. Closing returned all page rent. These counts
exclude the separate escrow, claim and negative controls. The real
mainnet capture includes transaction and receipt material the writer
does not need. Its publication transaction took 75.68 ms in one
optimized LiteSVM run, excluding upload and close. The private hbox
logs are `writer.log`, `writer-only.log` and `funded.log` under
`/home/hbox/lanes/dww-ethfill.GNCL5xMw`.

### Reproduction on hbox

From a private workspace with SBF v3 and cached Cargo dependencies:

```sh
export SWARM_MEM_MAX=10G CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 DSIG_THREADS=2
export SOLANA_RAYON_THREADS=2 TOKIO_WORKER_THREADS=2
out=$(mktemp -d)
for crate in dreggference-fill-adapter dreggference-program; do
  swarm-build cargo-build-sbf --arch v3 -j2 --manifest-path "dreggference/crates/$crate/Cargo.toml" \
    --sbf-out-dir "$out" -- --offline --locked
done
export DREGG_FILL_ADAPTER_SO="$out/dreggference_fill_adapter.so"
export DREGG_PROGRAM_SO="$out/dreggference_program.so"
swarm-build cargo test --locked --offline -j2 -p dreggference-eth-checkpoint --lib
swarm-build cargo test --locked --offline -j2 -p dreggference-sdk --test solana_origin -- \
  finality:: origin_adapter::signed_checkpoint_settlement --include-ignored --nocapture --test-threads=1
```

Use the built-in order fixtures, with SOLANA_EVIDENCE_DIR unset. Signed
SBF tests require the two binaries. The ordinary mainnet refusal test
can use a read-only archive account without an SBF build.

**Trust boundary.** The workshop installs a native built-in and a trusted
genesis state in LiteSVM. Stock Solana lacks this built-in. The private
runtime must enforce the canonical account and program installation.
The verifier assumes independently authenticated bootstrap and lane
parameters, the Fulu domain, registered committee keys and Ethereum
consensus safety. It does not re-execute Ethereum. The fixed observation
ceiling spans at most two committee periods from the initial anchor.
Later use needs a fresh independent trust decision. Missing evidence
cannot advance the head. The built-in's fixed 100,000 CU is a local
charge, not a calibrated price for BLS, hashing or JSON parsing.

## Separate reservation audit

16 December 2026. This audit follows one buyer from selection to
collection of the signed capacity receipts. The [shared broker](../../dreggference/crates/dreggference-sdk/examples/shared_service.rs)
is a pre-funding example with simulated chain state, prices and time.
The signatures, queue files, Lair events and publication checks are real.
It pays **zero**. The encrypted R1 purchase and the Agave withdrawal are
different experiments.

## The native path

| Decision | Existing owner | What must survive |
|---|---|---|
| Which request and operators are acceptable? | [FullPassTender](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass.rs) binds the pinned routes and identities into the request. | Original request, owner policy, ordered bidder identities and independently refreshed directory and chain observations. |
| What can the buyer afford? | [Budget](../../dreggference/crates/dreggference-sdk/src/provider_market/pricing.rs) checks signed offers and estimates overhead. The broker compares complete assignments. | Buyer limits and price assumptions, including fixed expenses and delivery. |
| Which offer won? | [Market](../../dreggference/crates/dreggference-sdk/src/provider_market.rs) selects leases and consumes the request ID. The broker restores awarded IDs from its separately pinned log. | Award history, winning plan and original signed asks. |
| What may the delegate finish? | [ReservationTask](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/decision.rs) binds the exact approval to [Book](../../panzk/crates/panzk-zkvm/src/lair/obligations.rs). | Signed parent prefix and pin, selected delegate, tender, policy and ordered SDK reservation wires. |
| Who has capacity? | Each [Queue](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/queue.rs) verifies its own proposal, persists a hold and signs its acceptance. | The one authoritative queue, queue pin, eligible signing identity and a still-open activation interval. |
| What did the buyer receive? | The delegate verifies every signed hold before publishing the result. A returning reader independently checks the live evidence and the current parent. | All receipts, original selection and a shared publication directory. A parent digest alone cannot activate service. |

The market and the parent have different keys for good reason. The
broker excludes another award for the same tender ID. The parent
authorizes one exact collection task. Changing a cap, leaf or signed
ask changes the task even when the amount happens to be the same.
Admitting another task cannot enforce tender uniqueness across independent
markets. Keep the broker log and one authority per queue. The owner must
supply the actual award and privately computed output commitments.

The existing [Lean allocation model](MarketAllocation.lean) explains
the buyer arithmetic. [Activity](../../activities/Core.lean) models
interrupted execution and [the Bushel elaborator](../../panzk/lean/PanZk/Bushel/ProtocolClassElab.lean)
produces SemVM methods. The new adapter calls the Rust Lair obligation
book directly. There is no claim of a compiled Bushel method or of a
Lean refinement proof for these Rust calls.

## Native replacement ledger

The 16 December migration removed all 48 Python files from `consensus/`,
the departure controller, rescue signer and signer tests in dreggference,
and the proof-retention adapter. The captures remain versioned. No new
Python module replaces them. The separate PanZK and bank-gate fixture
scripts still use Python to invoke [footer-open](../../consensus/src/bin/footer-open.rs).
They no longer implement the authenticated footer opening. A private hbox
source tree without the retired files ran both funded modes below.

| Retired files | Current decision path | Evidence and limit |
|---|---|---|
| 9 Agave, 4 bank, deployment and difference | [Capture and fund](../../consensus/agave/native-capture.md), [bank receiver](../../consensus/src/bank.rs), [delta](../../consensus/src/delta.rs) | Three 197-byte EVM records. A signed difference constrains the aggregate of account images. Correct membership depends on the stated [difference assumptions](solana-bank-binding.md). |
| 6 epoch, 3 Lean replay drivers, 1 Votor | [Votor vectors](../../consensus/research/votor/src/bin/replay_vectors/README.md), [authority](../../consensus/research/epoch/authority/README.md), [Lean replay](../../consensus/research/lean-client/README.md) | 35 targets from a retained checkpoint, 46 replay blocks and 20 historical verdicts. The captured signer kept one key. It cannot demonstrate admission of a successor key. |
| 1 Ethereum, 2 history examples | [Historical Fulu replay](ethereum-finality.md) and [historical reads](history-queries.md) | The replay authenticates its pinned fixture through the receipt. The Osaka example takes a separately trusted execution tip. There is no automatic bridge between those two experiments. |
| 3 policy, 1 proof adapter | [policy-history](../../consensus/src/bin/policy-history.rs), [interval trees](proof-retention/README.md) | Fresh LiteSVM paths yielded watermarks 65,000 and 55,000 despite equal final policy. The signed meter distinguished them. A consumer still needs independently held endpoints and complete events. |
| 1 compiler, 11 recovery, 3 wallet scripts | [Lean compiler and tests](recovery-synthesis.md), [SDK reservations and node dispatch](recovery-compiler.md) | 102,400 forward/backward checks and 256 CLI cases. The signed rehearsal uses direct private deposits and browser invoices. It exercises neither EVM funding nor an R1 purchase. |
| 4 recovery evidence, 3 retention | [Route selection](../../consensus/src/bin/route-compare.rs), [retention](receipt-retention.md), [journal cuts](meter-defense.md) | The eight routes agree on all three records. An independent process recovered without the ELF within 20,364 bytes. Both publisher orders restored seven readers. Recovery grants no spend authority. |

Run [scripts/check-consensus-wave](../../scripts/check-consensus-wave)
with the [mode and prerequisite table](consensus-wave.md#run-the-checks).
The separate [retention gate](../../scripts/check-retention) also checks
the actual publisher cut and the two forwarding orders. The shared broker
below remains independent of the wallet and the funded bank runs.

### Review findings and outstanding work

* The controller can die between reserving funds and saving the wires.
  Recovery at the retained head preserves both holds and refuses a competing
  lamport. Progress at that cut still needs the signer. Once both wires and
  the pin survive, losing the signer after submission is recoverable. A pruned
  transaction and an expired blockhash leave the hold unresolved. A balance
  alone cannot identify a particular transfer.
* The [SDK book](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue.rs)
  replays its local history on each operation. Checkpointed state needs a
  verified prefix, head comparison and concurrency tests before scaling this
  beyond the short purse. The book and chain do not commit atomically.
* Reversed allowances strand cash even with zero purse slack.
  [Departure.reversed_idle_exact](../../consensus/compiler/Departure.lean)
  proves the idle amount equals capacity minus twice the smaller debit
  when the pair fits. Adding 17 lamports distinguishes this amount from
  the shortfall of the two independent maxima.
* A marker may remain after an upgrade. The code-opening path checks
  deployment and credits in a single authenticated opening. The proof path
  still relies on stopped-ledger replay for deployment. The separate
  verifier's two wrong-proof controls exited by panic. Clean typed refusal
  in the PanZK verifier remains open.

The discarded negotiation prototype had invented a separate offer format,
issuer and decision store. The actual broker uses the SDK and node interfaces
above. No model suggestion is needed for a reservation.

## Check

Run [scripts/check-native-handoff](../../scripts/check-native-handoff)
on a private Linux checkout with Lean 4.37.0-rc2, Rust, offline dependencies
and jq. The shell checks MarketAllocation, builds and locates the executables. The broker and
node test executable run with an empty inherited environment and a
nonexistent executable search path, with explicit thread limits. Set
DREGG_BONSAI_2B_GGUF for the separate registered-model restart check.

The hbox run passed 36 native checks, then the registered worker restart
test separately. The unrelated two-proof D12 test stayed excluded. The
broker recovered both admitted decisions, held 12 quote units and
forecast 19 including expenses. The model test loads the registered
2B model and restores the pinned queue at tick zero without rebooking.
It does not run an inference. The run used the private warm worker tree
with the changed sources synchronized. Its log is
`/home/hbox/lanes/dww-meter.lgd5yVbd/handoff-checked.log` on hbox.

The two-lease regression uses three offers. The cheapest complete
award reserves six units. After the owner key is dropped, each queue
loses its first reply and reopens against its own pin. A failed parent
signature after selection leaves a stale parent head. Catch-up finishes
the original decision. A second signature is unnecessary to read the
completed parent. Reversed, missing and expired holds, a changed payee,
a changed buyer cap and a delegate's unsupported terminal must fail.
The parent and queue transitions are separate local operations.
The test retains the original proposal inputs. It makes no guarantee of
external funding, delivery, global order, rollback protection or survival
of an operator that loses its signing key.

Both independent reviewers asked whether a receipt issued at slot 502
could verify at slot 504. The [SDK reservation digest](../../dreggference/crates/dreggference-sdk/src/provider_market.rs#L296)
binds the exclusive activation deadline. The caller's current slot is
used to decide eligibility. We compare both the original receipt and
the one returned at slot 503 against the same fresh observation at 504.
They verify the same statement. At slot 510 the current check refuses it.
