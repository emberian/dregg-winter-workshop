# What survives a handoff?

**Scope correction.** The wallet experiments below use a Python
controller for custody, signing, reservations and reconciliation. The
history and archive readers also make decisions in Python. Lean and
Rust check specific parts. The [native handoff audit](consensus-native.md)
identifies each boundary and the separate Rust market-to-Lair path.

16 December 2026. Private workshop runs on hbox, with two CPU threads
per build or verifier and at most 10 GiB per heavy job. These are
independent local exercises. Only the wallet controller submits
transactions to the local Agave validator.

## A withdrawal after the funding signer has exited

The [driver](../../dreggference/scripts/agave_departure.py) prepares
two funded orders. The sponsors and original writers disappear. One
upload is incomplete and permits cleanup after expiry. The other is
complete and permits payment before expiry. The local reader checks
the deployment ID, genesis, marker, terms, stage, writer, reserve and
deadline. The replacement actors also check their assigned stage.
The controller keeps exclusive authority over one rescue purse.

| Reservation | Lamports |
|---|---:|
| Protected balance | 890,880 |
| Incomplete job, cleanup only | 900,880 |
| Complete job, payment and recall | 2,078,120 |
| Total including the protected balance | 3,869,880 |

Promising each independent operator its maximum before learning
readiness requires 4,156,240 spendable lamports. The purse has
2,979,000. A fixed allocation in the wrong order strands 1,177,240.
[Partition](../../consensus/recovery/partition.py) separately tests
escrowing disjoint allowances in advance. A trusted installer and one
canonical file per operator are essential. Two copies of the same
authority can still allocate the same funds.

The active driver [binds both holds](../../consensus/recovery/reserve.py)
in one SQLite transaction. The controller narrows the initial maximum
to the exact cleanup assignment and simultaneously holds the payment
amount. Reopening before any transfer recovers both. A competing
lamport cannot enter. If another job reserved it first, binding fails
with the original hold still intact. This admission policy is specific
to the chosen cleanup and payment branches. A book shared by all writers
and independently preserved against rollback is required.

[Rescue](../../dreggference/scripts/agave_rescue.py) signs two exact
transfers into a synced private snapshot before sending either. The
signer holds a temporary test key. A fresh process receives the original
purse address, capital, genesis, independently held snapshot digest and
job assignment. It must recover the signed wire from storage, verify
the Ed25519 signature, match the open hold and check the original
transaction with the local bank. The next wire becomes pending only
after the earlier debit is reconciled. The controller checks that exactly
two distinct funding signatures landed. An old pre-debit snapshot is
refused against the final purse balance.

The signed transactions are themselves spend-capable. The trusted
controller must keep them private and ordered. The bank is not enforcing
the local order of two separately signed transfers. Recovery after signer
loss cannot change a recipient, obtain a new blockhash, replace an expired
wire, or regenerate a missing operator key. An unresolved transfer retains
its hold. The independent snapshot pin still matters, especially if both
the book and the RPC observation could roll back. This is a confirmed
loopback RPC and a local store without distributed atomicity.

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
consensus/compiler/build-wave.sh "$OUT"
export DEPARTURE_COMPILER="$OUT"
python3 -B consensus/recovery/departure.py --delay 23
python3 -B consensus/recovery/departure.py --delay 24 --other 1
```

An earlier live run exposed 20 slots between cleanup confirmation and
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
[reader](../../consensus/policy/history.py) checks adjacent endpoint pins.
A later horizon needs a new reduction. We compared the native executable
with a cold Python reader and supplied the results to the real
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

[Route selection](../../consensus/recovery/route_compare.py) rechecked
three 197-byte EVM inputs under eight admissible Run10 evidence routes.
The native packet, SlotHashes, public and Qrom128 alternatives share some
files. Missing shared registration removes all dependent paths together.
The compiler chooses once before a single modeled loss.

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

[scripts/check-consensus-wave](../../scripts/check-consensus-wave) prints
a fresh output directory. Use a private Linux checkout with the workshop
Lean and Rust toolchains. Set AGAVE_PYTHON to a Python 3.11+ interpreter
with the [Agave packages](../../consensus/agave/requirements.txt) and
cryptography. Select one or more modes.

| Mode | Inputs and check |
|---|---|
| core | Native Lean decisions, captured config history, signer, reservation, partition and timing tests |
| history | Offline SBF build tools, LiteSVM and the signed meter exercise with fresh histories |
| wallet | [Local Agave wallet prerequisites](recovery-compiler.md), including ROW_STAGE_TEST_BINARY, DSIG_SOLANA_SBF_SO, local Osaka tools and browser. Reserve the loopback validator port. Set RESCUE_CUT to 0 or 1 for the lost acknowledgment. |
| routes | Set RUN10_NATIVE to the evidence.prepare archive, PUBLIC_AGENT_FIXTURES to the public-agent evidence and RUN10_APPROVED to the approved ELF. Requires frozen-cert and bank-xof. |
| quorum | Offline Cargo cache or VOTOR_NATIVE. Set LEAN_SOLANA_FORK to the compatible private fork for the independent differential. |
| authority | Also set EPOCH_SNAPSHOT and EPOCH_BLOCKS per the [replay guide](../../consensus/research/epoch/authority/README.md). Includes the quorum checks. |

The final hbox runs passed 29 core policy, reservation and departure
tests, 11 signer tests, the signed journal integration, four route
checks and the two epoch readers. The intermediate compiler checks also
compared 150 dispatch instances against permutations, 768 disclosure
instances against an independent finite search and 262 policy queries
against slot enumeration. Those additional exploratory comparisons ran
in private scratch. The source includes proved controls for each model.

| Lost acknowledgment | Cleanup confirmed | Second dispatch | Payment landed | Exclusive deadline | Recall |
|---|---:|---:|---:|---:|---:|
| First transfer | 193 | 193 | 224 | 291 | 292 |
| Second transfer | 182 | 182 | 213 | 270 | 271 |

Both post-precommit runs killed the signer, reconciled the original
signature in a new process and reopened both browser wallets with only
two confirmed funding debits. The controller and operator processes
survive. The separate unit controls include process death before a send,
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

Private logs on hbox are in `dww-departure.8k5lyAlJ/{firstcut,secondcut}.log`,
`dww-meter.lgd5yVbd/{wave,final-core,authority}.log` and
`dww-evidence-route.RZuNCT/route-gate.log` under `/home/hbox/lanes`.
No public deployment or real funds were involved.
