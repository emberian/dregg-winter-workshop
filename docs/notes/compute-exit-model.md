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
