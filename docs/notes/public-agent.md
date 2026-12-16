# A public observer that survives its operators

[Run the experiment](../../scripts/check-public-agent) · [Observer](../../panzk/research/public_agent/agent.py) · [Direct reader](../../panzk/research/public_agent/query.py) · [Lean](../../panzk/research/public_agent/Agent.lean)

The Run10 observer answers a public subscription to three funded orders.
The first ten proposers can go away. A replacement can recover the first
answer and release the five pending projections using the slot-12
checkpoint, an independently held digest and one new signed slot packet.
It needs no executor secret, bank files, earlier headers, witness archive
or database to compute and check that successor.

This is an offline historical experiment with eleven consecutive signed
slots. The orders came from the [funded Run10 capture](frozen-bank.md).
The program serves 15 questions about three orders. Counts measure
served questions. No payout or new chain transaction occurs here.

## Two kinds of authority

Any reader can compute the unique next answer given the same enrolled
program, genuine order observations and signed block history. The
executor supplies no special authority. A reader can check a successor
without the proposer, or replay the trace independently from slot 2
and check a particular checkpoint at a slot it selects.

Exactly one externally visible publication needs an ordering rule.
The [local model](../../panzk/research/public_agent/publication.py) lets
a transition checker compare and advance a single durable SQLite row.
Only this checker may write it. The proposer has no database role.
Two independent copies can each choose a winner. The SQLite checksum
detects damage but cannot detect a valid older copy. This demonstrates
the dependence on a common rollback-protected head for global effects.
The local store is replaceable for readers who just need the logical
answer. There is no distributed consensus or general live validator set
in this experiment.

## What the observer does

The immutable program contains the funded order scope, clock prior,
deployment registration hash, admitted block IDs and indexed release
schedule. A version labels the transition semantics. A new meaning
requires a new version. A request takes its ID from its position in the
program. A response includes that ID and scope, order, field, release
slot, observed kind and projected value.

The [clock](../../panzk/research/public_agent/chain.py) starts with an
independently pinned slot-2 BlockId. Each step verifies an epoch-zero
Agave fast certificate and a footer proof of the previous block link,
bank and final tick. It requires consecutive slots, the local registered
voter and historical valid-block assumptions. It checks every clock
step including the failed transaction slot. A clock packet alone says
nothing about an account outcome. The observation reader checks the
bank changes, deployment and order under the same slot, BlockId and
bank hash. Recorded outcome time comes from the account, independently
of footer time. The signed LtHash assumption and approved deployment
conditions are those of [the fragment experiment](panzk-fragments.md).

| Clock slot | Work | Newly served |
|---|---|---:|
| 3–9 | Check seven consecutive public headers | 0 |
| 10 | Check the credited fill, answer outcome, payer and recipient | 3 |
| 11 | Release the stored outcome time | 1 |
| 12 | Check both expiries together and answer outcome, payer and time for each | 6 |
| 13 | Release three singleton roots and two recipient answers | 5 |

The observer works backwards from due questions. The first request for
an order checks its source once and retains only fields required by later
requests. Retained values are public. Their scheduled release is a
logical clock rule, not secrecy before a deadline. The final step drops
all staged fields. Timings, evidence representation and proposer identity
stay outside canonical state. An omitted-body proof proposal and public
replay at the checker gave identical bytes.

History uses two independent append-only frontiers for headers and
answers. The [history code](../../panzk/research/public_agent/history.py)
binds the absolute index, record and count with SHA256. It follows the
peak order of the existing MMR but uses its own domains. A small witness
for question zero is renewed as the history grows. The other records
may be archived by anyone. A reader can verify an external opening,
or update a previously held witness with just the new suffix. The root
cannot recover unavailable data. The CLI's two frontiers and one witness
are bounded by 64-bit counters. Deferred output storage depends on the
subscription. This program has a fixed finite workload.

## What a participant paid

Hbox, two threads, local Rust verifiers and separate Python processes.
The ten handoffs used fresh proposer directories. The replacement copied
only the verifier code, local fast certificate checker, signed next packet
and pinned state. No bank verifier executable or previous observation
packet was present there. An independent reader checked the successor
without database access before the ordering test.

| Object | Bytes |
|---|---:|
| Ten-step checkpoint at slot 12 | 1305 |
| Separately retained digest, binary | 32 |
| Slot 13 packet, canonical JSON | 3149 |
| Final checkpoint | 1353 |
| Opening supplied by an archive for question 6 at slot 12 | 529 |
| SQLite file for the local publication experiment | 16384 |
| Eleven public headers together, gzip | 12602 |
| Receiver's anchor and order policy | 3758 |
| Shared deployment registration | 3118 |

For a full independent rebuild add 17,246 B of public bank packets or
714,895 B of transparent Qrom128 fragment proof packets. The latter
omit unrelated long payloads. They offer no general confidentiality.
The application pin and receiver software must be obtained independently.
The 32-byte digest and checkpoint cannot both be supplied as authority
by a stranger. A publication pin authenticates the reader's accepted
head at a given revision. It does not establish that no later head exists.

## Compile only the requested answer

The [planner](../../panzk/research/public_agent/observations.py) groups
orders by bank, prices complete available files, verifies a bank once,
restores repeated requests in caller order and refuses a damaged group.
The omitted policy admits only proof packets. Public permits either
representation. Invalid selected evidence fails the whole request.
The selected packet may contain more public information than the value
returned. The measured minimum is for these two packet families.

A direct reader pins each source bank and checks only the contiguous
successors needed for a later release. It can read the expiry questions
while credit evidence is unavailable. It proves the answer is derivable
and due. Proof of actual publication is a different request and needs a
pinned head and inclusion witness. The ordered agent itself pauses before
a slot whose due answers cannot be verified. Retry with the missing
evidence advances it without skipping that slot.

| Requested IDs | Additional release headers | Public B | Omitted B |
|---|---|---:|---:|
| 0, did the credit fill? | none | 11578 | 356836 |
| 4 and 5, both expiry decisions | none | 11904 | 364295 |
| 11 and 12, both expiry roots | 13 | 13504 | 365895 |
| 10, 11 and 12, all three roots | 11 through 13 | 24476 | 722125 |

These direct packet totals include one registration and any needed
gzip release suffix. The 3,758-byte receiver policy is separate. The
sender does not choose the requested indices or select the trusted
policy. All direct responses matched full replay.

## Reproduce

From a private checkout on hbox with cached dependencies, choose a new
directory. The runner uses swarm-build when installed. PUBLIC_AGENT_CERT
may point at a compatible receiver-owned frozen-cert binary. The measured
run used the workshop's warm checker. With it unset the runner builds
Consensus's local checker.

    scripts/check-public-agent /tmp/watch-run
    PA=panzk/research/public_agent
    R=/tmp/watch-run/run
    E=/tmp/watch-run/evidence
    python3 -B "$PA/query.py" list
    python3 -B "$PA/query.py" check 5 4 5 --trusted "$E/public/trusted" --evidence "$R/query-public-4-5"

Pass --cert to the Python commands if the checker is outside its default
location. The runner retains report.json with the measurements, portable
query folders and an archive for the opening demonstration. To recover a
pin without trusting the report, use the independent audit first.

    python3 -B "$PA/agent.py" audit --slot 12 --before "$R/replacement/checkpoint" --evidence "$E"
    PIN=d098b485b8d02105f1d58a8b7c091717f5404e28731e936ac3316258fd167251
    python3 -B "$PA/agent.py" answer --before "$R/replacement/checkpoint" --pin "$PIN" --index 0
    python3 -B "$PA/agent.py" check --before "$R/replacement/checkpoint" --pin "$PIN" --packet "$R/replacement/next" --proposal "$R/replacement/new"

For the measured program the slot-13 digest is
1c7962dc8d30690538dc66714a6453513b67657a791c2988cfa5b0532595fd44.
Use the printed pin from a successful check for a separately archived
answer. The prefix opening for slot 12 will fail against this newer head.

    FINAL=1c7962dc8d30690538dc66714a6453513b67657a791c2988cfa5b0532595fd44
    python3 -B "$PA/agent.py" open --before "$R/replacement/new" --pin "$FINAL" --archive "$R/archive.json" --index 6 > /tmp/watch-opening.json
    python3 -B "$PA/agent.py" answer --before "$R/replacement/new" --pin "$FINAL" --index 6 --opening /tmp/watch-opening.json

## Verification limits

The Lean model proves uniqueness of authenticated answers, rejection of
a repeated ID, count conservation, logical confluence across executors,
checkpoint resumption and preservation of an old opened answer. It models
the request stream. Clock validation, wire extraction, cryptographic
binding and availability remain outside the theorem. The one-winner
publication theorem assumes an ordered winner per actual predecessor.
The five audited statements depend only on propext, Classical.choice and
Quot.sound.

The implementation tests include a damaged certificate, a valid order
from the wrong bank, a mismatched release header, competing publishers,
an interrupted write, lost acknowledgement, changed pending output,
stale pin, stale opening and altered archive. GLM and Kimi review led to
reopening every proposed state before publication, a poisoned witness
renewal test, clean refusal of oversized inputs, explicit slot contiguity
and archive opening issuance. Missing evidence still stalls ordered
execution. No arrangement of hashes guarantees that somebody will
retain data or supply the next step.
