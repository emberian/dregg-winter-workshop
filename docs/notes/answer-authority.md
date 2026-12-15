# Which part of a parked reply can be reused?

A source-level cost model for the [live-agent restart](live-agent-upgrade.md). No change to the acceptance path is proposed until the equivalence test below passes.

The first reply in the [three-process exercise](../../panzk/crates/panzk-zkvm/src/agent_continuation/live_tests.rs#L68) encounters four checks of the same evidence along the ordinary successful path.

| Step | What is checked | What changed since the last check |
| --- | --- | --- |
| First parking | [Check the tool answer](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs#L127) against the form and registered kernel. | New evidence |
| Repeated parking | Verify again before comparing to the parked answer. | Identical fixture reply in the same process |
| Restore after exit | [Rebuild the kernel registry and check parked evidence](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/snapshot.rs#L186). | New process, independently configured host |
| Deliver after upgrade | [Verify the reply inside resume](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs#L1019), compute the result write and check the action. | A handler is now available. Current authority and the live state determine whether the write may proceed. |

The attempted resume while the handler is absent is a refusal control. The second pending operation has its own evidence and budget. The table counts only the named calls above, not total verifier invocations in every part of the harness.

## Separate the costs

For one immutable reply, let V measure the actual tool check, E an exact match against retained canonical evidence and A the current authorization and transition cost. With d identical extra parking requests, r cold restores and one delivery, the named checks cost (2 + d + r)V + A. A candidate implementation retaining a typed, locally checked result in each process would cost (1 + r)V + dE + A plus any registry validation and retention costs. On this schedule d = r = 1. Halving the count of evidence checks is only useful if those checks dominate. This is an operation count, not a measured speedup.

An implementable first experiment is to compare the canonical bytes of a repeated reply to those of an already accepted answer for that exact form and immutable checker registration. Measure the cost of obtaining canonical bytes too. A process-local value should be produced only by the ordinary verifier and rebuilt on cold restore. A general implementation would have to distinguish evidence types whose verdict depends on changing external policy. Start with the fixed registered kernel from the fixture.

Keep current expiration, handler, owner authentication, captured grant identity, membrane, accumulated debit, pending-call consumption and sibling write checks on every delivery. A changed registry or computation request makes a new evidence question. The output digest alone cannot stand for all of its inputs.

## Acceptance experiment

Run the current restart fixture and a candidate with identical deterministic public operations. Count evidence checks, equality work, bytes retained, peak memory and wall time per process. Require equal results, authorized writes, spent totals and outstanding obligations after each transition. Vary duplicate count, substitute a different valid output for a different pending request, change the grant while parked, finish the sibling first and restore from a cold checkpoint. Compare refusal results as well as accepted ones.

A checkpoint can describe a local history. An externally spendable effect also needs a decision about which history the consuming host recognizes. In the [watcher integration](../../dreggference/crates/dreggference-sdk/tests/delegated_watch.rs), the requested effect is only scheduling a collection attempt. The worker still needs its own witness and an unspent Pool5 note. Measure the time to an independently usable output separately.
