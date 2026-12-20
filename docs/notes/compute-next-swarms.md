# Next encrypted node swarms

Planning proposal · 16 December 2026 · baseline e63e9f3e1

[Wave results and remaining gates](compute-host-compact.md) · [Recorded observations](compute-wave6.jsonl)

**The next claim to earn is that a provider can leave with its money.**
In the [cross-host run](compute-acceptance.md), persvati had a signed
reservation and the final voucher. Hbox still made both wallet exits.
Unmounting worker files after the terminal tests replay. Taking the buyer
offline before the terminal tests independence. Run both.

Keep the [preproduction gates](compute-preproduction.md) and private
test assets. The owners below are suggested pairings. No work is
assigned and no rollout is implied.

## Wave 1 — parallel contracts and counterexamples

| Pairing | Deliverable | First discriminating test |
|---|---|---|
| Compute + Market | At funding, provision the operator with a verified encrypted lease, its own opening, wallet access and pinned payout authority. Use the [compact wallet API](../../dreggference/crates/dreggference-node/src/paid_service/compact.rs). | Stop the buyer before claim creation. Deny the operator the buyer tree and full ledger. The operator must collect from its retained evidence. Repeat after removing just the opening. |
| Transport + Compute | Bind the encrypted grant to the authenticated peer and session. Reuse market RPC identity and reservation checks, keeping the prompt local. | Replay a valid grant over a different connection. Reconnection must recover the existing activation or refuse it, never admit a second computation. |
| Personal + Consensus | Specify which records can safely be discarded after each decision, including the deadline and authority that can resolve a pending claim. | Same worker tick three, different buyer evidence. Preserve a later authorized fourth tick across restart and compaction. If evidence is unavailable, refuse an irreversible lower close. |
| Operator + Performance | Enforce capacity across distinct requests and persist admission across workers. Keep session keys, masks, private buffers and credit separate. | Two different valid jobs contend for one seat. One wins, the other receives a recoverable busy answer before funding. Kill the winner, restart, then offer both jobs again. |
| Independent tests | Extend the [decision model](compute-recovery-model.md) and record evidence from normal CLI executions. Model the possibility of missing information. | Predict outcomes before reading the implementation. Keep one deliberately incorrect rule for each distinction and show the test catches it. |

**Shared decision before parallel edits.** Write one example record per
role at reservation, funding, delivery and withdrawal. Agree on the
canonical bytes each role authenticates, who can read them, which
record survives a crash and when it may be discarded. In particular,
a remote provider needs more than a PayWord to construct a claim.
Avoid giving the host its signing seed or giving the provider a full
ledger. Mark statements checked only by the trusted observer. Never
put the private records in the shared test report.

## Wave 2 — make the pieces meet

Use one customer command on the real pinned 2B model. The harness can
inject faults and observe outcomes, but it cannot choose a successor,
drive a wallet, supply a missing opening after the fact or repair a log.
Use separate provider credentials, a private authenticated ledger host
and a buyer whose filesystem is unavailable to either operator. Run both
host assignments. Record any roles that still share administration.

1. Run one clean order and then the 29-projection loss. The first
   channel reserves ten and earns two. The successor reserves six and
   earns six. Exercise the two-output refund and exhausted one-output
   paths. Check both withdrawal orders, the buyer's 132 and exact replay.
2. Cut the buyer after authorization, the operator after saving its
   withdrawal intent, and the host after commit before ACK. Interrupt
   one role at a time first. Move the head with 209 unrelated deposits.
   Require the original terminal, or an explicit unresolved decision
   if authority is unavailable. No competing debit, no silent downgrade.
3. Combine two provider losses with independent payout. Require 2 + 2
   earned, no token and no third lease. Account for remaining funds and
   any still-open reservation separately. Exercise loss before voucher
   one, stale grants and expiry races with an advancing authenticated clock.
4. Repeat the successful and failed paths on a warm worker alternating
   two independent buyers. Test queue saturation, cancellation, isolation
   and recovery after a process restart. Compare the same prompts and
   fault schedules cold and warm, including bytes, time, memory and
   customer-visible price.

**Evidence to reuse.** [Market's measurements](market-node.md) give a
registered-service reference of 2,404 versus 19,858 application bytes
after 209 deposits. A separate regression covers an exhausted channel.
Neither establishes encrypted operator payout. Measure both fetch and
submission bytes with real encrypted leases and retained data by role.
The [13 observed decisions](compute-cuts.jsonl) are the regression
baseline, not coverage of the new paths.

## Wave 3 — independent rehearsal

An operator who did not implement the feature installs from a clean
checkout, provisions test identities, starts service, drains admission,
rolls a worker and reconciles outstanding rights from the documented
records. Another participant predicts the results and independently
replays a receipt. Keep a list of every undocumented intervention.
Turn each into a product fix, test or explicit trust requirement.

At the review, separate four questions. Was the answer correct? Was
it delivered? What is collectible? What may safely be retried or
discarded? Keep the smallest pair of histories where one answer
changes and the others stay the same. Record disagreements before
revising either code or expected behavior.

**Decision gate.** No wider trial while any run needs manual settlement,
exposes another customer's records, admits duplicate work, silently loses
an earned right or treats an unknown outcome as final. Before the load
run, agree a resource budget and service objective using the cold baseline.
Publish sample counts and failures alongside latency percentiles. A clean
private rehearsal earns a review of the remaining trust assumptions.
Public deployment remains a separate decision.
