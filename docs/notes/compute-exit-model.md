# When can an operator stop waiting?

## Predictions frozen before inspecting the new implementation

16 December 2026. This is a forecast from the [swarm plan](compute-next-swarms.md)
and [prior decision model](compute-recovery-model.md). The workshop board
and handoff already disclosed that a compact path exists and several positive
cases passed. I have not examined the new implementation or its traces.

* The buyer may disappear before proving. With an exact earned voucher,
  the operator's own opening and wallet, authenticated lease and fresh
  compact evidence, the operator can withdraw without the buyer or a copy
  of the ledger. Removing only the opening, before a first attempt, leaves
  a live right but no spend. A different beneficiary or a contradictory
  higher authorization must also stop the spend.
* A crash leaves identical operator files immediately before and after
  host commit. Without an authenticated outcome the operator must reconcile
  before starting a new attempt. On exact prior commit, a retained signed
  intent and matching terminal yield the original receipt with zero new
  debit, even after an unrelated append. A conflicting terminal or unavailable
  authority cannot certify success. A matching nullifier alone is insufficient.
* The first and second lease can pay in either order. After loss at 29
  the amounts are two and six, even if the buyer is offline. After a second
  loss at 25 more projections the amounts are two and two. The second
  provider can collect without producing a complete token or acquiring
  authority for a third lease. A duplicate recovery adds zero.
* Distinct valid requests competing for one seat have one durable winner.
  The loser gets busy before funding. An exact retry recovers the same
  hold after a lost response or restart. A changed request under the same
  identifier cannot replace that hold. Process death alone never frees
  the seat. A confirmed release lets the other request win. A delayed
  release for the old request cannot affect the new winner.
* A valid hold without confirmed funding cannot activate. The first
  authenticated activation consumes admission exactly once. Replaying
  it can recover the bound receipt or be refused. A different session
  cannot obtain the same computation again. A stale grant, wrong peer
  or contradictory clock cannot authorize work.

## Compare a run to the forecast

The first commit of this note is `0cf238d11`. Use
[scripts/compute-exit-model](../../scripts/compute-exit-model) with Python
3.10+. The no-argument test uses no model weights or ledger.

```sh
scripts/compute-exit-model
scripts/compute-exit-model --summary summary.jsonl
scripts/compute-exit-model --order private-compact-run
scripts/compute-exit-model --trace - <<'JSONL'
{"case":"lost","worker":45,"step":"missing-channel","tick":3,"commits":0,"returned":"none"}
{"case":"lost","worker":45,"step":"intent","tick":3,"commits":0,"returned":"none"}
{"case":"lost","worker":45,"step":"host-crash","tick":3,"commits":1,"returned":"none"}
{"case":"lost","worker":45,"step":"retry","tick":3,"commits":0,"returned":"original"}
{"case":"lost","worker":43,"step":"intent","tick":1,"commits":0,"returned":"none"}
{"case":"lost","worker":43,"step":"submit","tick":1,"commits":1,"returned":"original"}
{"case":"lost","worker":45,"step":"retry","tick":3,"commits":0,"returned":"original"}
JSONL
```

Three kinds of observation answer different questions.

* `--summary` consumes one or more JSON lines from check-compact-order.
  It checks the two fixture scenarios, conservation, completion status and
  that both operators withdrew in either order. It cannot show a retry.
* `--order` reads a quiescent, private, completed check-compact-order tree
  with exactly four ordered ledger transitions and the original sample
  prompt. Run this only on the trusted host. It parses the D12 snapshot
  balances, funding positions and spent markers independently of the Rust
  interpreter, checks the voucher and grant seal binding, finds the first
  spend of each channel and checks the corresponding buyer terminal digest.
  It infers the buyer remainder from 140 and the vault delta. It cannot
  demonstrate independent decryption of change. It checks structural
  consistency under a trusted history, not signatures, proof correctness,
  absence of hidden copies, physical separation or the timing of a crash.
  Do not transfer snapshots to the operator for this test.
* `--trace` consumes ordered, redacted JSONL observations. One case is
  one order using 43 for the initial lease and 45 for the successor.
  `tick` is the actual entitlement for this lease throughout.
  `commits` counts **new** accepted spends during that attempt.
  `original` means the returned receipt equals this job's accepted
  terminal, even when another spend has changed the tip.
  `missing-channel`, `wrong-wallet`, `wrong-tick`, `no-seal`,
  `higher-pending`, `conflict` and `no-authority` expect no spend
  and no terminal. `missing-intent` tests a post-commit loss before a
  valid receipt was cached. These are single-attempt probes. Restore the
  missing item before a subsequent retry. A signed intent and no reply
  are compatible with two outcomes. A `retry` after only `intent`
  should commit once. Add `host-crash` between them and that same retry
  should commit zero times.

The same checker accepts seat observations in this form.

```json
{"case":"sole-seat","op":"reserve","token":"A","session":"","outcome":"reserved"}
{"case":"sole-seat","op":"reserve","token":"B","session":"","outcome":"busy"}
{"case":"sole-seat","op":"restart","token":"A","session":"","outcome":"unchanged"}
{"case":"sole-seat","op":"reserve","token":"A","session":"","outcome":"recover"}
```

Give each exact authenticated grant a distinct opaque token. A model
release represents authoritative completion or cancellation. The
classifier never derives release from elapsed wall time. Replaying
historical credit for a released token may recover its old ACK, while a
new reservation on that retired grant must be refused. A new transport
session requires fresh authority. The checker accepts partial traces,
so a run ending before a terminal establishes no liveness claim.
The emitter must authenticate the observations. In particular a
`returned` label cannot replace byte comparison.

## Evidence

The no-argument check exercised 260 modeled withdrawal observations,
780 single-effect mutations and 48 restart schedules spanning both
possible seat winners. These are tests of the reference rules. They
do not count independent system runs.

The read-only extractor passed on a completed hbox `finish` tree.
It found vault debits 2 then 6 for 43 then 45, two distinct first spends,
one refunded lease, one exhausted lease and a retained buyer receipt
matching each terminal. The implied remainder was 132. This observation
alone says nothing about which machine produced a proof. The two-loss
case, alternate ordering and activation tests require their own traces.
