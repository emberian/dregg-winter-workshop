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

## Exercise the model

Run [scripts/compute-recovery-model](../../scripts/compute-recovery-model)
with Python 3.10 or newer. It uses no network, weights, wallet or Rust
bindings. One function constructs histories in event order, labeling
each possible cut. A separate classifier sees only the resulting
observations. The following checks are modeled cases, not live jobs.

```sh
scripts/compute-recovery-model
scripts/compute-recovery-model --trace - --policy proposed <<'JSONL'
{"case":"last","base":0,"answered":96,"verified":96,"authorized":4,"earned":3,"saved":true,"checkpoint":false,"decision":"redeliver","quote":0}
{"case":"last","base":0,"answered":96,"verified":96,"authorized":4,"earned":4,"saved":true,"ack":3,"decision":"settle","quote":8}
{"case":"last","base":0,"answered":96,"verified":96,"authorized":4,"earned":4,"saved":true,"spent":4,"decision":"recover","quote":0}
JSONL
```

The default `--policy node` models the intended safety contract of the
managed [controller](../../dreggference/crates/dreggference-node/src/market/encrypted.rs)
at eb485650f. It holds if the durable lease checkpoint is absent. The
first example row deliberately fails against that baseline.
`--policy proposed` adds final voucher reconciliation. With an independently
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
The earlier policy remains selectable to reproduce the difference.
See [the observed cases](compute-acceptance.md).

Each JSONL row describes one observed decision with the evidence available
**before** its effect. Give one purchase a stable `case` string and emit
its rows chronologically. Rows for different purchases can interleave.

| Field | Meaning |
| --- | --- |
| base | Number of groups already paid on the preceding channel, zero for the original |
| answered, verified | Relative projection counts on this channel, including any answer lost in transit only in answered |
| authorized, earned | Highest verified cumulative tick on buyer disk and worker disk respectively, both **relative** |
| saved | Boolean for the verified durable result at this lease, including matching order and pin |
| checkpoint | Boolean for the controller's durable agreed progress, defaults to true. Set false for earlier cuts |
| disconnected | Optional confirmed transport loss. False bars partial settlement. An incomplete successor requires explicit true |
| ack | Optional highest voucher acknowledgement observed by the buyer |
| spent | Worker ticks already irreversibly committed, zero by default. A conflicting prior amount is rejected |
| expired | Optional boolean, defaults to false. Expiry allows a competing refund but cannot by itself erase an earned right |
| decision, quote | Actual next effect and incremental worker payment. Only settle pays. Hold, redeliver and recover pay zero. Use lowercase action names |

Example: after 53 verified projections settle two ticks for four. Start
the successor with `base=2`, local earned tick zero and projection 49.
Its two ticks earn another four. The three rejected trace histories in
the self-test try repeating each payment or starting a successor at a
different boundary.

## What would falsify it?

The self-test compares 4,520 policy outcomes across every answer and
verification cut, each group barrier, all four lease lengths and two
clock conditions. It finds ten indistinguishable worker-view pairs,
including shorter leases. It composes 72 paid-prefix losses with
complete successors. Nine deliberately wrong rules must each have a
counterexample. They pay incomplete work, pay by answered count,
erase earnings at expiry, repay a committed terminal, close below a
higher authorization, pay from publication alone, require a voucher
ACK despite receipt, charge the paid prefix twice or withhold a
successor’s earned payment just because no further lease is allowed.

The checker assumes a trusted extractor that separately authenticates
the order, signatures, positions, chain, exact voucher bytes and saved
result. It cannot derive those facts from counts or detect a dishonest
extractor. If evidence is unavailable, do not invent a count. This is
a partial safety oracle. It does not prove progress, fair exchange,
privacy, a refund decision or physical model execution. In particular
a reported committed terminal cannot by itself establish that the
buyer still has a readable local result. The [slot gate](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
allows a tick claim while unspent even after expiry. A timeout that
actually won needs separate terminal reconciliation. Do not encode that
as an unspent lease.
