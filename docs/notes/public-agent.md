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
pinned head and inclusion witness. The synchronous observer pauses before a slot whose due answers cannot
be verified. The delayed observer below can keep following the clock
and answering independent questions.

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

## What survives a missing bank packet?

The [delayed observer](../../panzk/research/public_agent/watch.py) accepts
a signed clock update independently of the evidence for its bank. At a
source slot it records the exact slot, BlockId and bank hash. Anyone can
later supply a matching certified observation. A later credit or an
otherwise valid answer from another fork cannot clear the wait.

Two outputs have different jobs. `available` contains newly answerable
questions. `committed` is an ordered list of IDs whose history entries
are now contiguous. A consumer should send replies from `available` only.
An ID may appear in both outputs in one step. Each answer's `released`
field is the scheduled eligibility slot. The response's `slot` field
records how far the observer had advanced when the data became available.
A delayed observation does not claim earlier publication.

The [handoff](../../panzk/research/public_agent/late.py) withheld the slot-10
credit packet. After verifying the slot-12 bank, it released IDs 4–9.
The next signed header made IDs 11–14 available without further bank data.
The history prefix still had zero entries because question zero was
unanswered. A separate reader replayed through slot 13 using only expiry
evidence and independently authenticated that waiting checkpoint.
Another process with no old headers, expiry packet, reply archive or
database then completed the work using only the waiting checkpoint, its
separately trusted pin, the deployment and request policy, the two
verifier executables and the late proof packet.

| Measured object | Bytes |
|---|---:|
| Slot-13 waiting checkpoint | 1219 |
| Separate binary digest | 32 |
| Late proof and manifest | 353718 |
| Alternative public credit packet | 8460 |
| Deployment registration, common to either route | 3118 |
| Reader anchor and orders | 3758 |
| Completed ordered checkpoint | 1353 |
| Fifteen archived reply bodies | 2854 |
| SQLite database including replies | 20480 |

Exactly five new replies appeared when the credit arrived. All fifteen
entries joined the ordered prefix. The resulting bytes matched on-time
replay under both packet formats. All ten legal total orders of the two
bank resolutions and the eleven clock updates reached the same completed
state. The checks also compared partial states at every equal clock and
set of resolved banks. This is a finite subscription. The checkpoint
retains projections beyond a gap and a bank commitment per unresolved
source. Longer schedules need a bound on outstanding work or a separate
authenticated archive. If the packet never arrives, those dependent
answers and the completed ordered history remain unavailable.

With `--db`, the checker stores public replies by request ID in the same
transaction as the head. Exact retries return no new replies. An operator
can recover missed notifications by reading the archive against the
pinned head. Recovery reconstructs the ordered frontier and checks the
remaining replies against the staged records. These 15 reply bodies are
additional storage. The standalone path does not need them to advance.
Neither path guarantees network delivery or payment exactly once.

The delayed Lean model proves monotone readiness, partition of newly
eligible answers across transitions, no second logical emission, commuting
bank admissions and equality of an early answer with its eventual ordered
entry. It assumes the same certified inputs and a stable observation
policy. The proof does not derive ledger validity, packet availability
or SQLite atomicity from Lean.

Two reviewer leads were tested directly. A rival proposal returns conflict,
while retry requires the identical predecessor and successor. No losing
candidate was exported. A stale but genuine snapshot could previously
be closed even when a newer database head had an unresolved bank. Store
inspection and closure now require the exact head. A standalone historical
projection is labeled with its own slot and makes no freshness claim.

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
and archive opening issuance. Missing evidence still stalls the ordered
answer prefix. No arrangement of hashes guarantees that somebody will
retain data or supply the next step.

## Check a delayed handoff

The same runner writes the delayed experiment in `delayed/`. From
the repository root, with the same PA, E and receiver-owned cert as above,
reconstruct the waiting state without any credit evidence.

    D=/tmp/watch-run/delayed
    python3 -B "$PA/watch.py" audit --slot 13 --resolved 12 --before "$D/new-reader/waiting" --evidence "$D/expiry-evidence" --trusted "$E/proof/trusted"

The expected pin for this fixed run is
`5c0b99db3c004e4a7b7bb347d149da7a68f3175b44ac3c8b65689ce24a4718ce`.
The replacement can now finish from its own directory with only the
late packet. Choose a fresh output path.

    W="$D/new-reader"
    PIN=5c0b99db3c004e4a7b7bb347d149da7a68f3175b44ac3c8b65689ce24a4718ce
    python3 -B "$W/panzk/research/public_agent/watch.py" resolve --slot 10 --before "$W/waiting" --pin "$PIN" --trusted "$W/trusted" --cert "$W/cert" --policy omitted --evidence "$W/credit-evidence" --out "$W/independent"

`ordered_pin` agrees with the earlier slot-13 synchronous checkpoint.
The outer delivery pin is distinct because it also covers pending state
and a separate protocol scope. The runner tests lost replies, retry,
rival clock progress and corrupt archives. Supplying an invalid source
never yields a partial batch. A single bank is the unit of admission.

## Long streams with old unanswered requests

The [bounded ledger](../../panzk/research/public_agent/ledger.py) separates
request order from completion. A request has a position, one of the
15 questions and a 32-byte public audience context. The position is
assigned by the ordered stream. Identical questions can occur for many
audiences. An audience digest does not grant spending rights.

A new position holds either a checked reply or a reservation. When a
reservation is filled, the checker derives the original request from
the pinned checkpoint and gets the answer from certified evidence.
The pending leaf and its answer share the same inclusion path, but use
different status tags. Every other pending leaf in that peak changes
exactly one sibling, at the most significant differing bit of their
indices. The old answer log is unnecessary. The new protocol has its
own scope because a reservation may be replaced once. The earlier
observer's history remains append-only.

The binary checkpoint contains a 41-byte header, up to 64 Merkle peaks,
and a 41-byte request for each outstanding position. Its path to a peak
can have up to 63 siblings. Complete subtrees containing another pending
request are reconstructed. External siblings are emitted once in
height and position order. The reader derives each position from the
count and sorted ordinals. Four unresolved requests is an experimental
capacity choice. The conservative checkpoint bound is

    41 + 64 × 32 + 4 × (41 + 63 × 32) = 10,317 bytes.

The [handoff](../../panzk/research/public_agent/handoff.py) uses the
three historical funded outcomes above. It generates audience digests
and repeats the pinned projections to stress the lifetime of the
obligations. It does not create 65,536 distinct payments or bank
updates. The original process checks the public expiry packet once
and memoizes its projections. Four credit questions remain open while
65,532 later requests receive answers.

A replacement directory has the checkpoint, an independently supplied
32-byte pin, verifier code, trusted policy (3758 B), and only the late
credit proof package including registration and clock suffix (358447 B).
It has no expiry evidence, earlier response log or subscriber openings.
It fills positions 2, 0, 3 and 1, serializing and restoring between
fills. A separate audit replays the same request stream in order using
public evidence. The two final roots agree.

| Requests | Waiting checkpoint B | Closed checkpoint B | Extension for subscriber 7 B | Late changes for subscriber 7 B |
|---:|---:|---:|---:|---:|
| 65535 | 1133 | 553 | 864 | 33 |
| 65536 | 685 | 73 | 416 | 33 |
| 65537 | 717 | 105 | 448 | 33 |

These are measured binary payloads. A power-of-two count collapses the
peaks to one. The maximum checkpoint observed in these runs was 1133 B.
At count 65536 the earlier independent-path encoding used 2285 B.
The bounded experiment on hbox took 2.41 s and peaked at 24632 KiB
including the subprocesses measured by GNU time. This included
independent replay. The main loop measured serialization at every
step and did not perform 65,536 durable database commits.

The subscriber who received position 7 at count 8 kept a 537-byte
receipt. It needed thirteen additional sibling hashes after 65528
appends. One still-open position in its original peak supplied that
shared path. The old peak must be unchanged. Without a suitable retained
path, the checker requests archived siblings. Filling the last pending
leaf can end this opportunity, so issue the extension first. There is
no universal recovery guarantee for subscribers who did not save a
receipt or whose required path has disappeared. A separate retry reply can
sometimes supply the path even after the checkpoint forgets it, as below.

The four late completions changed only one sibling in each of the
sampled subscriber openings. The replacement sends the changed sibling
position and its new hash (33 B) instead of the full 6214-byte JSON
change trace. Other positions can require multiple replacements. The
subscriber checks both its prior and updated opening against independently
accepted roots and counts. This establishes membership of an unchanged
answer. The patch alone never establishes that the new history is
authoritative or that arbitrary intervening transitions were valid.

## Durable admission and its price

[service.py](../../panzk/research/public_agent/service.py) uses the
existing single-winner SQLite store. It accepts reserve, answer and fill
actions under a fresh scope. One immutable state value includes the
ledger, a 32-byte retry identity and the most recent reply (bounded to
16384 B with a two-byte checkpoint length). The ledger size in the
table excludes these extras, the database, independent pins, evidence,
recipient receipts and verifier binaries. The last reply survives
a lost acknowledgment and an immediate identical retry needs no bank
packet. An earlier reply requires recipient retention or an archive.
The publication pin changes on a fill even though the request count
does not. A trusted canonical, rollback-protected head is still required.

A fifth deferral is refused until a waiting position is released. Ready
requests can still proceed with four missing replies if the revision
budget permits. At the end of the 64-bit revision space, every pending
request owns one remaining turn. A new deferral consumes two units
of slack, a ready answer consumes one, and a completion releases one
reservation while consuming one turn. The
[Lean arithmetic](../../panzk/research/public_agent/Reservations.lean)
proves the admission inequality tight, preserves the invariant across
arbitrary valid operations and permits draining the pending set if all
necessary evidence becomes available. The checkpoint theorem assumes
the stated structural bounds. It does not verify the Python encoder,
the hash function, disclosure policy, scheduling fairness or data
availability. Four abandoned reservations could deny further deferrals.
There is no eviction or expiry policy.

The existing runner also executes the long handoff. For only this
experiment use a fresh directory on the private host. The bank and
certificate binaries must already be built.

    PA=panzk/research/public_agent
    E=/tmp/watch-run/evidence
    SWARM_MEM_MAX=1G DSIG_THREADS=2 swarm-build python3 -B "$PA/handoff.py" "$E" --save /tmp/long-reader

The full run writes bounded/measurements.json. Independent controls
compare every unaffected receipt after every permutation of four fills
with a separate full-list tree, exercise random cut points and a
synthetic maximal-height checkpoint, and reject wrong pins, stale
ordinals, invalid audience bindings, damaged proofs, duplicate updates
and changed roots. Both independent reviewers identified the original
parent-height mismatch. All verification paths now use the same branch
routine. Availability checks cover both successful catch-up and loss
of the one remaining path. A separate real packet test injects a failure
before commit, discards a successful terminal reply, and recovers the
identical stored answer from another process.

## An activity that waits for a witness

What must a replacement reader observe before it can renew an old
receipt? [ReceiptActivity.lean](../../panzk/research/public_agent/ReceiptActivity.lean)
uses the Personal lane's Lean activity compiler. Its source has two
routes to a second opening, the service retry slot and a forwarded
reply. The reader can erase which route supplied the opening. If it
also erases whether combining the openings succeeded, the compiler
produces two conflicting next operations after the same visible
history. One must retain the renewed proof and the other must await
repair. The impossibility theorem concerns this particular interface
and control policy over Boolean answers. It assumes an honest host for
interpreting the answers. It says nothing about inferring other facts
from application data.

The [executable host](../../panzk/research/public_agent/receipt_activity.py)
runs the generated six-row table. Two local SQLite services answer the
same 16 synthetic audiences about one checked Run10 expiry outcome.
Positions 1 and 15 start pending. The reader keeps its answer at index
7 from count 8. Both histories end at revision 18 with an identical
73-byte ledger checkpoint and answer root. The service pins differ
because their retry records differ.

| Fill order | Inputs in addition to the old receipt and trusted heads | Reader outcome |
|---|---|---|
| 15, 1 | Last reply 1 | Saves a 289 B JSON proof |
| 1, 15 | Last reply 15 | Waits at `awaitRepair` |
| 1, 15 | Forwarded reply 1 from the first run | Saves the identical proof |
| 1, 15 | Last reply 15 and a 32 B hash saved locally after fill 1 | Saves the identical proof |

The retry evidence for 15 covers leaves 8–15. The old receipt is
missing the updated hash for leaves 0–3. A bystander watching fill 1
can keep just that hash. Its full opening becomes stale after fill 15,
but the hash still works. The reader restarts at entry, checks the
heads and verifies the assembled proof before saving. A flipped hash,
a valid old opening presented as current and a changed audience all
interrupt the invocation. A failed combination of two valid openings
leaves the reader waiting. In a three-leaf regression, a different
archive route still answers the same request.

The [path projection](../../panzk/research/public_agent/history.py)
works for arbitrary ordinal pairs. Starting where the two paths meet,
send the other branch's hash, the shared upper siblings and the other
peaks. The wire length fixes the split. Previously known siblings below
that split must still work. A fill changes only its leaf, so the same
siblings open the pending leaf at the prior root and the completed
answer at the new root. The caller pins each root and count separately.
The result establishes membership of the original answer. It supplies
no authority to publish, proof of history continuity, guarantee of
future availability or hiding of access patterns.

At 65,536 requests the last fill alone supplied a **448 B** projection
of a 1,433 B JSON opening for the subscriber at index 7. This verified
after all four fills, without the earlier 416 B bridge or the 33 B
patch. The original two-stage computation independently produced the
same opening. On hbox the complete handoff with both routes took
2.45 s and peaked at 24,464 KiB. The two small service histories and
controls took 1.22 s and 25,116 KiB, excluding Lean compilation.
Their final service records were 855 and 856 B. The 32 B rescue is
specific to this schedule and excludes the local last reply. The
experiment provides neither a scheduler nor a storage promise.

After `scripts/check-public-agent`, reuse its evidence and verifier.
The fixture suite includes the activity replay. `lake build` in `consensus/` builds the
table's reader (`receipt-activity`, with `activities/{Core,Lease,Projection}.lean`);
`scripts/check-retention` compares its output with `receipt_activity.table`.

    PA=panzk/research/public_agent
    PUBLIC_AGENT_FIXTURES=/tmp/watch-run/evidence
    PUBLIC_AGENT_CERT=${PUBLIC_AGENT_CERT:-consensus/agave/target/debug/frozen-cert}
    (cd consensus && lake build receipt-activity)
    consensus/.lake/build/bin/receipt-activity | cmp - "$PA/receipt_activity.table"
    SWARM_MEM_MAX=2G DSIG_THREADS=2 RAYON_NUM_THREADS=2 swarm-build \
      python3 -B "$PA/receipt_activity.py" "$PUBLIC_AGENT_FIXTURES" "$PUBLIC_AGENT_CERT"
