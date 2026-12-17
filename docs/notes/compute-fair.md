# How much encrypted work can go unpaid?

15 December 2026 · persvati · private local admission test

Keep the one-use admission rule across provider failover. A fresh worker
needs a funded suffix with its own payee and a bound on the number of
attempts. A quote covering only one uninterrupted completion understates
the possible cost.

## Where payment stops

The [native buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
verifies each projection and releases a cumulative voucher every 24.
At every 96th projection it also compares the continuation with local
replay, checks the transcript and saves the prefix **before** releasing
that voucher. The local first token earns nothing.
The [operator](../../dreggference/crates/dreggference-lease/src/bin/supervisor.rs) checks the
mailbox credit before acknowledging. A lost ACK can therefore leave
the provider with an earned voucher. A buyer who keeps the prefix and
never sends the voucher creates a different outcome.

Run `swarm-build scripts/compute-fair` from the repository root with
Python 3 and a C++17 compiler. The [probe](../../scripts/compute-fair)
extracts the current [worker](../../dark-pouw/dark-pouw-worker.cpp)
`pool5_decode_window` and canonical wire constants. It walks every query
in order and tries withholding at every boundary. It also tries the
wrong channel, premature credit, replay before and after the durable
credit changes, and a new key upload past the cap.

| Funded ticks | Admitted projections | Durable ticks needed to reach last answer | Maximum uncredited projections |
|---:|---:|---:|---:|
| 4 | 96 | 3 | 24 |
| 8 | 192 | 7 | 24 |
| 12 | 288 | 11 | 24 |
| 16 | 384 | 15 | 24 |

These are window admissions under successful query handling. The probe
writes fixture credit files and supplies only the fields inspected by
the barrier. It does no cryptography, inference, funding or settlement.
A buyer source check flags release schedule drift. See the separate
[encrypted endwithhold run](compute-log.md) for a real final answer
with three earned ticks at two units each, and the
[multi-token run](confidential-operator.md) for five earned ticks after
a cut. The operator guide prices each tick at one test lamport.

## What the bound covers

With monotone durable credit t and a single admitted session, the next
successful query after a answers requires t = floor(a / 24). A success
increments a by one. Hence a − 24t ≤ 24, including the last answer.
At a token boundary a customer can withhold exactly one tick and keep
the token. Crossing that boundary on the same session requires the
missing credit. This assumes an honest credit publisher and intact
lease storage. A tick is permission to claim, subject to funding, expiry
and inclusion. Setup, failed requests, packing, memory and elapsed time
have separate costs.

The bound applies **per admission**. A sequence of K independent
admissions can expose 24K projections, including zero-voucher disconnects.
Even an honest retry can duplicate work. After a cut at 53 the worker
has two ticks and five projections beyond the paid boundary. Restarting
at 48 on a fresh provider requires 48 projections for the same token.
That gives 101 total projections and four service ticks across the two
providers. Restarting at zero instead costs 149 projections and six
ticks. Both figures assume the replacement finishes and gets paid,
excluding fees and local replay.

For failover, retain the original worker's highest durable voucher and
resolve any ambiguous ACK before pricing the suffix. Reject a second
attempt on the same admitted grant. Fund only the remaining groups
under a new identity with a fresh session and an explicit retry budget.
The current private socket refuses nonzero initial credit and the
ordinary launcher sells whole tokens. The [local encrypted handoff](compute-handoff.md) now exercises
that suffix with a separate loopback credit adapter. Shorter payment intervals would reduce the
projection count at risk while adding voucher traffic and round trips.
Moving the final voucher ahead of delivery instead exposes the buyer to
a missing answer. Neither approach supplies atomic exchange.
