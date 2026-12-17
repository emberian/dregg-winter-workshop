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

## Where the decisions run

The compact withdrawal decisions, including a signed intent followed by
a lost reply or host death and the retry that must recover the original
terminal, are made by the [market node payout](../../dreggference/crates/dreggference-node/src/market/payout.rs).
[payout_test.rs](../../dreggference/crates/dreggference-node/src/market/payout_test.rs)
`compact_worker_after_intent_and_host_death` and
`retained_worker_after_intent_and_host_death` replay them against a paid
network run. Seat reservation, busy, restart and recovery are the
[seat](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/seat.rs)
test `one_seat_survives_loss_and_rejects_double_booking`.

A Python reference model classified aggregate summaries, completed
order trees and redacted JSONL traces against the forecast above. Its
observations named the step (`missing-channel`, `wrong-wallet`,
`wrong-tick`, `no-seal`, `higher-pending`, `conflict`, `no-authority`,
`missing-intent`, `intent`, `host-crash`, `retry`), the entitlement and
the number of new accepted spends. A signed intent and no reply are
compatible with two outcomes: a retry after only `intent` commits once,
and with `host-crash` between them the same retry commits zero times.

## Evidence

The reference model's self-test exercised 260 modeled withdrawal observations,
780 single-effect mutations and 48 restart schedules spanning both
possible seat winners. These are tests of the reference rules. They
do not count independent system runs.

The read-only extractor passed on a completed hbox `finish` tree.
It found vault debits 2 then 6 for 43 then 45, two distinct first spends,
one refunded lease, one exhausted lease and a retained buyer receipt
matching each terminal. The implied remainder was 132. This observation
alone says nothing about which machine produced a proof. The two-loss
case, alternate ordering and activation tests require their own traces.
