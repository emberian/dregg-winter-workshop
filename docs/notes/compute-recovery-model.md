# What distinguishes a lost reply from a lost payment?

16 December 2026 · one managed encrypted token · four groups of 24 projections · two fixture quote per group

The first positive payment that can accidentally close **below** a
higher authorized amount occurs at projection **48**. Compare two cuts
on the original channel.

| Evidence at the cut | Reply 48 lost | Voucher two lost |
| --- | ---: | ---: |
| Worker answers produced | 48 | 48 |
| Worker mailbox tick | 1 | 1 |
| Buyer ACK seen | 1 | 1 |
| Buyer answers verified | 47 | 48 |
| Buyer durable authorization | 1 | 2 |

The worker cannot distinguish these cuts from its own counters. In
the second history, a perfectly valid one-tick settlement destroys the
chance to collect tick two. At 24 the mailbox would still be empty.
At 96 there is a further decision. The buyer must durably publish and
check the result before releasing tick four. The [real paired terminal
cuts](conditional-inference.md) show why answer counts cannot substitute
for delivery. Never infer publication from a voucher count in a trace.

## The model

The decisions are stated in Lean.
[R1Delivery](../../dreggference/lean/Dreggference/R1Delivery.lean)
`ambiguous_loss` says a synchronized outbox with no reply fits both a
lost frame and a provider that already holds the proof;
`terminal_requires_publication`, `cold_claim` and `collect_after_loss`
cover publication before the final release and collection after a loss.
[R1Session](../../dreggference/lean/Dreggference/R1Session.lean)
`early_close`, `expiry_race` and `at_most_once` cover a close below a
higher authorization, the expiry boundary and repeated settlement.
These hold for the hand-written event order in those files. A Python
model constructed histories in event order, labeling each possible cut,
and a separate classifier saw only the resulting observations. The
checks below were modeled cases, not live jobs.

The node policy modeled the intended safety contract of the
managed [controller](../../dreggference/crates/dreggference-node/src/market/encrypted.rs)
at 929ff4e2b. It holds if the durable lease checkpoint is absent. The
first example row deliberately fails against that baseline.
The proposed policy adds final voucher reconciliation. With an independently
checked saved result and final authorization, redeliver the **same**
frame if the mailbox is behind. With the final frame already received,
reconstruct the checkpoint and settle without requiring its ACK. Both
policies hold on a missing result before the final voucher is recovered.
A hold preserves the possibility of collection. It grants no right to
discard evidence or settle for less.

The first version of the model disagreed with the live two-loss run.
At base 1, after 25 more verified answers, there is no third lease or
complete answer. But one group on the second lease was independently
authorized and delivered. Collection and permission to rotate are
different decisions. The revised policy requires an explicit disconnect,
matching records and a durable checkpoint for this partial payment.
See [the observed cases](compute-acceptance.md).

Example: after 53 verified projections settle two ticks for four. Start
the successor with `base=2`, local earned tick zero and projection 49.
Its two ticks earn another four. The three rejected trace histories in
the self-test tried repeating each payment or starting a successor at a
different boundary.

## What would falsify it?

The self-test compared 4,520 policy outcomes across every answer and
verification cut, each group barrier, all four lease lengths and two
clock conditions. It found ten indistinguishable worker-view pairs,
including shorter leases. It composed 72 paid-prefix losses with
complete successors. Nine deliberately wrong rules each had a
counterexample. They pay incomplete work, pay by answered count,
erase earnings at expiry, repay a committed terminal, close below a
higher authorization, pay from publication alone, require a voucher
ACK despite receipt, charge the paid prefix twice or withhold a
successor’s earned payment just because no further lease is allowed.

The checker assumed a trusted extractor that separately authenticates
the order, signatures, positions, chain, exact voucher bytes and saved
result. It could not derive those facts from counts or detect a dishonest
extractor. If evidence is unavailable, do not invent a count. This is
a partial safety oracle. It does not prove progress, fair exchange,
privacy, a refund decision or physical model execution. In particular
a reported committed terminal cannot by itself establish that the
buyer still has a readable local result. The [slot gate](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
allows a tick claim while unspent even after expiry. A timeout that
actually won needs separate terminal reconciliation. Do not encode that
as an unspent lease.
