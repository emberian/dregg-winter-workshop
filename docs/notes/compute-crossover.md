# When does buying an encrypted continuation pay?

15 December 2026 · Ternary Bonsai 2B, one R1 session per paid token

**Run locally for latency on the measured class of machine.** The buyer
already needs the pinned 429,183,456-byte model, local prefill, state and
readout. The first selected token is local. Buying the next five moves at
least 33,739,405 bytes of additional projection traffic, even with a warm cache.
A buyer might value independently checked work or freeing a scarce local
resource. Neither a battery saving nor a smaller memory requirement has
been demonstrated.

## Reproduce the comparison offline

```sh
scripts/compute-crossover
scripts/compute-crossover --tokens 64 --cache hbox
scripts/compute-crossover --tokens 4 --up 10 --down 100 --rtt-ms 20
scripts/compute-crossover --tokens 5 --local-ms 133 --setup-s 0
```

The defaults use a historical [persvati local control](compute-log.md)
of 206 ms for the 11751 → 13 continuation. Another control took 133 ms.
These are single steps under different loads. The five-token comparison
extrapolates a constant local time. The [private WebSocket runs](confidential-operator.md#checks)
took 29.63 s for two paid tokens and 76.4 s for five, or 14.82 and
15.28 s per paid token. The latter included independent replay, an hbox
buyer, a persvati Vulkan worker and two leases. These observations used
synthetic funding. They give context across different builds and hosts.
They cannot establish a paired slowdown. The calculator keeps them
separate from hypothetical link and preparation costs.

## What even a free GPU cannot remove

Subtract the one-token C++ payload counters from the two-token counters.
The resulting increment predicts the four-token counters exactly. Each
additional token requires 2,291,805 B up and 4,456,076 B down. The
[current buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
waits for a fresh key acknowledgment and verifies each of 96 blocking
projections before proceeding. For uncompressed payload rates U and D
in decimal Mbps, constant unloaded RTT in ms, N paid tokens and S seconds
of non-overlapped preparation, budget at least this many ms per paid token

```
1000 S / N + 97 RTT + 0.008 (2291805 / U + 4456076 / D)
```

This optimistic model drops constant per-lease traffic, framing, payment
round trips, encryption, compute, verification, replay and contention.
It assumes a complete request precedes each response. Changing the
blocking protocol or compressing payloads requires a new model.

| Scenario | ms per paid token | Time left from 206 ms |
|---|---:|---:|
| Warm, 1 Gbps both ways, 1 ms RTT | 150.98 | 55.02 ms |
| Warm, 10 Mbps up, 100 down, 20 ms RTT | 4129.93 | none |
| 64 tokens, hbox setup, 1 Gbps both ways, 1 ms RTT | 369.26 | none |

At zero RTT, even warm service needs over 262 Mbps symmetric to beat
206 ms. Infinite bandwidth leaves less than 2.13 ms per round trip.
At 1 Gbps and 1 ms, setup alone must fit in 3.52 s for 64 tokens.
The fastest [local GPU preparation](compute-adjoint.md) took 13.97 s
on hbox and 19.07 s on persvati. Those are separate helper measurements.
The confidential buyer's own cold preparation may differ. Use
`--setup-s` for the actual buyer. A zero ceiling means no positive
budget remains. A positive ceiling is necessary and insufficient.

## Price and decision

The [service schedule](buy-confidential.md) charges one Devnet lamport
per verified 24 projections. For a complete run the outlay in test
lamports is `4 N + ceil(N / 4) × deposit_fee + initial_vault_rent`.
Fees and rent default to zero for a service-only comparison. Supply
`--deposit-fee` and `--vault-rent` explicitly. Token five adds a second
deposit. An interrupted run can earn partial ticks without delivering
another token. The calculator assumes completion. The private Pool5
auction's eight fixture units per token have no implied exchange rate.

A useful next experiment is to run the same IDs and decoder locally and
through the paid path on one constrained buyer. Compare every selected
token, peak resident memory, buyer joules and first and later token
times with and without preparation. Count retries and actual billed
groups. Compare the buyer's measured savings against service, data and
deposit costs in a common unit. Until then, prioritise fewer serial
round trips over shaving another millisecond off a shader on a WAN.
