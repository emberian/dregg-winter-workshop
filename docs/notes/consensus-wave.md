# What survives a handoff?

The current [workshop gate](../../scripts/check-consensus-wave) uses
Lean for decisions, Rust for evidence and recovery, and a Node/Chrome
fixture for browser invoices. The wallet and funded bank modes start local validators.
The earlier Python-controller measurements are identified separately
below. The [market-to-Lair audit](consensus-native.md) concerns a
different handoff and supplies no payment evidence for this wallet.

## A withdrawal after the funding signer has exited

The [paired Rust test](../../dreggference/crates/dreggference-node/tests/paired_departure.rs)
deposits two notes in one private Agave vault. One upload is partial
and permits cleanup after expiry. The other is complete and permits
payment before expiry. Both writers go out of scope and the sponsor
key is dropped. The supervisor retains the live account reader, job
commitments, recipients, replacement keys and exclusive authority over
one rescue purse. It rechecks the stage, lease, quote and balances and
sends a snapshot to [Departure.lean](../../consensus/compiler/Departure.lean)
before binding the pair. A quote cannot publish a hold or transfer.

| Reservation | Lamports |
|---|---:|
| Protected balance | 890,880 |
| Incomplete job, cleanup only | 900,880 |
| Complete job, payment and recall | 2,078,120 |
| Total including the protected balance | 3,869,880 |

Promising each independent operator its maximum before learning
readiness requires 4,156,240 spendable lamports. The purse has
2,979,000. A fixed allocation in the wrong order strands 1,177,240.
The [SDK partition test](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue/tests.rs)
separately checks disjoint allowances. A trusted installer and one
canonical directory per operator are essential. Two copies of the same
authority can still allocate the same funds.

The [SDK book](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue.rs)
selects one successor through AnchorPortal. It narrows the first maximum
and binds the second assignment in that same publication. A competing
lamport that lands first leaves the original hold intact and prevents
the pair. A restart checks a separately retained prior pin, the scope
and the staged bodies. The directory must be shared by all writers and
protected against rollback.

The supervisor kills the binding controller after publication and before
signing. At the recovered tip the same assignment is idempotent and a
competing one-lamport hold fails. Both reservations survive, but the
signed file is still absent and the payer balance is unchanged. The
enrolled funding process must survive this first cut.

The [funding child](../../dreggference/crates/dreggference-node/src/chain/payword/rescue.rs)
signs and syncs two exact transfers before sending either. It supplies
the supervisor with a digest bound to the payer, genesis, capital,
assignments and signed bytes. The supervisor verifies that dispatching
the second transfer first is refused. It then lets the child submit
a selected wire and kills it before receiving settlement confirmation.
The second-cut run first reconciles cleanup and closes its reservation.
The surviving supervisor reopens the book and signed pair. It reconciles
the same signatures with the loopback bank, checks terminal operations
and retries the completed releases. An unresolved transfer never frees
capacity. After both jobs it checks the protected balance, a recipient
transfer and independent browser reads of both notes.

The signed wires remain spendable while their blockhash is valid.
The bank does not enforce the supervisor's order. No recovery step can
change the recipient, sign under a fresh blockhash or recreate a lost
operator key. This uses trusted confirmed RPC history and separate local
publication. There is no atomic transaction spanning the two.

### Native wallet results

Both Everyday80 runs passed in 186.02 seconds total on hbox. Each
killed the controller before signing. The table shows slots from two
distinct local ledgers. The second cut names the lost signer reply.

| Signer lost after | Cleanup funding | Sweep | Payment funding | Paid | Exclusive deadline | Recall |
|---|---:|---:|---:|---:|---:|---:|
| First submission | 193 | 195 | 199 | 252 | 298 | 299 |
| Second submission | 193 | 195 | 199 | 252 | 298 | 299 |

Each run found exactly two successful funding signatures, rejected a
changed destination and paid 11,000,000 lamports in 30 signed turns.
The recipient sent 1,000,000 onward. The purse spent 2,979,000 and
retained 890,880. Both cold browser reads agreed with the terminal
states. The controller test uses fresh seed-based browser sessions and
direct deposits. It does not exercise the separate passkey UI or the
Anvil origin path. The hbox log is
`/home/hbox/lanes/dww-meter.lgd5yVbd/final-wallet.log`.

## Replaying a decision

[Dispatch](../../consensus/compiler/Dispatch.lean) proves the minimum
cash top-up and uniform deadline extension across serial orderings
for ready jobs with a common packet latency bound. The witness names
a deadline at which aggregate work exceeds capacity. Extension is a
diagnostic. A receiver cannot alter signed terms. [Message](../../consensus/compiler/Message.lean)
chooses the cheapest fields sufficient to pick a common action for each
observation. A one-bit projection of already checked stage completeness
selects cleanup or payment here. It cannot authenticate the stage itself.

The [recorded quote](../../consensus/recovery/paired.json) is a diagnostic
snapshot of a private run. At slot 167 the first deadline was 192.
With two slots per packet, funding before expiry, sweep and recall
give a modeled next start of 196. The second deadline is 294 exclusive.
Funding plus up to 36 pre-expiry packets gives latest start 219.
Recall happens after expiry. At 23 extra slots the quote still passes.
At 24 extra slots and one competing lamport it reports both shortfalls.
Raising latency to three slots leaves a 16-slot deficit.

```sh
(cd consensus && SWARM_MEM_MAX=4G swarm-build lake build departure)
out=consensus/.lake/build/bin
"$out/departure" paired consensus/recovery/paired.json --delay 23
# Expected refusal (exit 1), reporting one extra slot and one extra lamport.
"$out/departure" paired consensus/recovery/paired.json --delay 24 --other 1
```

An earlier Python-controller run exposed 20 slots between cleanup confirmation and
payment dispatch while the first browser reopened. We moved both browser
reads after both jobs. In the paired run the first recall and second
dispatch both occurred at 194, payment landed at 225, and recall at 295.
The controller rechecks timing before funding. The quote assumes bounded
packet delays, responsive local services, exclusive queue use, working
actors and surviving evidence. It does not reserve network inclusion.

## A policy window can disappear between reads

The [LiteSVM driver](../../dreggference/crates/dreggference-node/examples/config_history.rs)
loads both workshop SBF programs, initializes a real config account
and makes two signed UPDATE_CONFIG calls in each history. It rotates
the signer at slot 21,000 and rotates back at 32,000. A wrong signer
was refused before each valid update. Both histories have the same
initial and final 174-byte config, update count and slots.

| At slot 65,000, for a receipt issued at 10,002 | Steady | Extended |
|---|---:|---:|
| Middle challenge window | 14,400 | 24,400 |
| Latest possible opening slot | 24,402 | 32,000 |
| Last possible defense slot | 63,432 | 71,030 |
| Earliest possibly live issue slot | 11,570 | 1,570 |
| Disposal clock for the fixed journal | 65,000 | 55,000 |
| Openings recovered from two signed answers | 0 | 2 |

An opening can precede issuance by up to ten slots. A window w active
on [a,b] permits an opening at most at min(b, issue + w), provided the
time constraints have a solution. Treat both versions as possible in a
transition slot. At horizon H, consider only intervals intersecting
[H − 39,030, H]. Each contributes max(0, max(a, H − 39,030) − w).
Take their minimum c. For an issue no later than H + 10, the history
could still require the opening exactly when the issue is at least c.
The journal uses min(H, c + 53,430), preserving its existing minimum.

[PolicyHistory.lean](../../consensus/compiler/PolicyHistory.lean)
proves both the cutoff and the connection to the journal predicate.
At a fixed horizon, local reductions compose by minimum after the
[Rust reader](../../consensus/src/bin/policy_history/log.rs) checks adjacent endpoint pins.
A later horizon needs a new reduction. The [history command](../../consensus/src/bin/policy-history.rs)
compares a cold child process with the local fold and Lean results.
The history gate supplies the clocks to the real
[worker test](../../dreggference/crates/dreggference-node/src/stream_dispute/tests/meter.rs).
It reopens separate copies of one journal containing two verified signed
answers. This tests retention against the two simulated timelines.
It does not claim a dispute was filed on either chain.

Without a storage constraint, always retaining is safe in both histories.
If prompt disposal matters too, the common endpoint fails to distinguish
the required actions. The compiled disclosure table selects the live bit
derived from the complete checked history.

The local capture process supplies all writes and the receiver pins the
hash-linked update cursor. The on-chain config itself has no such cursor.
[Fixture pins](../../consensus/policy/receiver.json) are reproducible
controls. A peer's own pins or a hash of an incomplete archive give no
assurance that a policy was never active. Neither sampled RPC responses
nor this private run establish public finality. The ordinary HTTP worker
still uses the current policy. The historical adapter is exercised at the
journal boundary only. A live version needs a certified complete cursor,
policy changes that respect existing cases, and an independent upper
bound on retroactive extensions.

## Authority and evidence are separate inputs

The [cold authority replay](../../consensus/research/epoch/authority/README.md)
starts with the independently selected local slot-30 snapshot. The Lean
client executes slots 31–65 and derives the new epoch-2 distribution at
32. A separate Lean reader follows the signed ancestry and checks each
certificate. Agave checks the same 35 aggregates. At 64 the weight has
changed from 999,999,997,717,120 to 1,000,099,995,434,240. Slot 65 carries
the certificate for 64. The sole validator still passes with the old
weight. The enrollment, including possession, is a fixture trust input.

The [three-voter fixture](../../consensus/research/epoch/quorum/README.md)
uses generated local keys, account-bound proofs of possession and real
aggregates. Changing the same signers' share from 80% to 79% changes
the verdict for each fixed vote. [Lean and Agave](../../consensus/research/epoch/lean/README.md)
agree. Forcing a different history's same-epoch signer cache changes both
two-signer decisions. A branch-aware reader needs table identity in the
cache or invalidation at the switch. A single captured multi-validator
handoff joining both results remains open.

[Route selection](../../consensus/src/bin/route-compare.rs) rechecked
three 197-byte EVM inputs under eight admissible Run10 evidence routes.
The native packet, SlotHashes, public and Qrom128 alternatives share some
files. Missing shared registration removes all dependent paths together.
Rust checks each route and supplies its packet dependencies and costs to
[Lean](../../consensus/compiler/Retention.lean). The selector chooses
once before a single modeled loss. The table uses the retained original
gzip envelopes. A fresh native repack may produce different lengths.

| Equipment and assumed losses | Additional retained bytes | Worst transfer |
|---|---:|---:|
| Locally approved 2,382,344-byte ELF, itself losable | 36,835 | 20,364 |
| Cold without ELF | 1,056,547 | 1,036,183 |
| Cold, registration guaranteed to survive | 735,259 | 372,755 |

A new process using the selected archive without the ELF recovered all
three inputs. The minimum is over one copy of each whole candidate
packet. It excludes verifier software, enrollment, staging and coding.
Corruption is a refusal. Recovering observations grants no right to
publish a payout. The destination publisher in this test remains trusted.

## Run the checks

Use a private Linux checkout with the workshop's pinned Rust toolchain,
Lean 4.37.0-rc2 and populated offline Cargo caches. The script prints a
fresh output directory, limits each build to two threads and uses
swarm-build where available. The modes accept combinations such as

```sh
scripts/check-consensus-wave core history
```

| Mode | Inputs and checks |
|---|---|
| core | Native Lean regression and paired snapshot, Rust consensus checks, captured policy replay, SDK book and node funding tests, and interrupted journal replacement. |
| history | Offline SBF v3 build tools, fresh LiteSVM config histories, local enrollment, cold comparison and a signed meter test under the resulting clocks. |
| wallet | [Wallet prerequisites](recovery-compiler.md#run-the-wallet), including DEPARTURE_WEB, DSIG_SOLANA_SBF_SO, Chrome and the loopback validator. Interrupts the controller before signing and the signer after each possible dispatch in separate runs. |
| join, joined | [Fund three local escrows](../../consensus/agave/native-capture.md#funded-local-run) with an independently held live validator pin. Check a same-bank deployment opening or verify a joined XOF proof with stopped-ledger deployment replay. |
| bank | Set FROZEN_CERT for the [bank replay](../../consensus/src/bin/bank-replay.rs). RUN10_APPROVED optionally supplies the approved ELF. |
| routes | Set RUN10_NATIVE, PUBLIC_AGENT_FIXTURES, RUN10_APPROVED, FROZEN_CERT and BANK_XOF as below. Tests the native reader, exports the selected archive and resumes without the ELF in a fresh process. |
| eth | Runs the [historical Fulu replay](../../consensus/src/bin/eth-replay.rs) and controls against its local fixture. |
| vectors | Set VOTOR_ARCHIVE to the offline solana-thin 0.2.0 crate and FROZEN_CERT to the trusted verifier. Checks the pinned archive and local epoch boundary. |
| quorum | Builds the [Votor binaries](../../consensus/research/votor/Cargo.toml). Optionally set VOTOR_NATIVE for a different local verifier, LEAN_SOLANA_FORK for the Lean differential, and FROZEN_CERT for the additional control. |
| authority | Includes quorum. Supply LEAN_SOLANA_FORK, EPOCH_SNAPSHOT and EPOCH_BLOCKS per the [replay guide](../../consensus/research/epoch/authority/README.md). |

For routes, use absolute executable paths for FROZEN_CERT and BANK_XOF.
PUBLIC_AGENT_FIXTURES is the existing Run10 evidence directory with
public and proof packet trees and a checked registration. RUN10_APPROVED
is the independently approved program ELF. RUN10_NATIVE is a directory
containing full.gz, compact.gz, history-full.gz and history-compact.gz.
To rebuild all four envelopes from the committed capture on hbox, run

```sh
RUN10_NATIVE=$(mktemp -d)
export RUN10_NATIVE SWARM_MEM_MAX=10G
swarm-build cargo build --manifest-path consensus/Cargo.toml --locked --offline -j2 --bin bank-replay
pack="${CARGO_TARGET_DIR:-$PWD/consensus/target}/debug/bank-replay"
source_packet="$PWD/consensus/agave/code-opening.json.gz"
"$pack" pack "$source_packet" "$RUN10_NATIVE/full.gz" --full
"$pack" pack "$source_packet" "$RUN10_NATIVE/compact.gz"
"$pack" pack "$source_packet" "$RUN10_NATIVE/history-full.gz" --full --history
"$pack" pack "$source_packet" "$RUN10_NATIVE/history-compact.gz" --history
scripts/check-consensus-wave routes
```

On hbox the native reader reproduced the entire earlier Run10 result on
the same original packets, including request pin, all eight transfer
prices, three retention profiles and all three consumer records. A fresh
Rust repack of the committed capture also reproduced the pin and records.
Its SlotHashes envelopes measured 17,699 bytes with the local ELF and
1,050,700 standalone. This changed warm and cold retention to 38,063
and 1,071,064 bytes. The registration-survives price stayed at 735,259.
The comparison and a fresh read without the ELF succeeded with a nonexistent executable
search path and explicit verifier paths. Four scoped Rust tests passed.
The native comparison records are in
`/home/hbox/lanes/dww-route-native.vMtUxc`.

## Earlier wallet measurements

The following private hbox runs on 16 December 2026 used a Python
controller and SQLite. They exercised both positions of the lost
acknowledgment. These are historical observations, separate from the
two native runs that interrupt the same transfers.

| Lost acknowledgment | Cleanup confirmed | Second dispatch | Payment landed | Exclusive deadline | Recall |
|---|---:|---:|---:|---:|---:|
| First transfer | 193 | 193 | 224 | 291 | 292 |
| Second transfer | 182 | 182 | 213 | 270 | 271 |

Both post-precommit runs killed the signer, reconciled the original
signature in a new process and reopened both browser wallets with only
two confirmed funding debits. The controller and operator processes
survived. The earlier unit controls included process death before a send,
receipt persistence failure after landing, reordered roles and a simulated
BlockhashNotFound response after signer death. No general restart of a
validator or the whole stack is claimed. The private fixture directory
is removed when its enclosing run exits.

GLM and Kimi reviews motivated a real first-transfer cut, durable paired
admission before cleanup, a one-lamport competitor and a stale head
check against the exclusive purse. They also identified the limitations
of the one-voter enrollment and the cost of one verifier process per
aggregate. The local replay permits exactly the captured key for the
single-voter enrollment exception. A reusable public verifier would
require authenticated registration. A batched native receipt reader
would need explicit completeness checks for missing or repeated targets.

Historical logs on hbox are in `dww-departure.8k5lyAlJ/{firstcut,secondcut}.log`,
`dww-meter.lgd5yVbd/{wave,final-core,authority}.log` and
`dww-evidence-route.RZuNCT/route-gate.log` under `/home/hbox/lanes`.
No public deployment or real funds were involved.
