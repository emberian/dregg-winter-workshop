# Picking up a searched theorem after the publisher exits

15 December 2026. The [local experiment](../../scripts/check-proof-delivery) connects [certificate search](math-certificates.md), the [proof repository](proof-repository.md) and [Dragon's Breath pickup](market-delivery.md) through their existing CLIs. The public request is a proof that a prime exists at least as large as 2026, under the example's pinned HOL library. There is no fee, chain transaction or external service.

## Results

Two searches each tried four derivations and capacity choices. The same theorem ID survived two different receipt digests. Each run used two loopback replicas per route, with eight slots sized to their contents. Each object was replicated to both servers. Both pickups completed before the servers exited. The temporary publisher copy was then discarded. The verifier used the separately retained public article. On the coded route it also had the 97-byte release, its ID, the 298-byte manifest and the locally checked permit list.

| Measured quantity | First run | Second run |
| --- | ---: | ---: |
| Four trials including local checks | 4.106 s | 4.831 s |
| Selected receipt | 448,752 B | 447,048 B |
| Whole receipt, two DPF reply bodies | 897,728 B | 894,400 B |
| Two coded groups, four DPF reply bodies | 1,048,960 B | 1,048,960 B |
| Recovered receipt matches original digest | yes | yes |

DPF response sizes follow the [wire layout](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs). Each replica responds with one slot and 32 bytes of digest. Counts exclude HTTP, metadata, queries, tickets, posting, local proof checks and storage. Direct delivery checks the requested theorem in a fresh process. A request for 2027 refuses the same proof. The reader then removes the direct receipt. With only group 2, repository recovery fails. Adding group 3 recovers the exact bytes and the theorem verifies again.

The coded path offers a different recovery guarantee. Both replicas held all four groups, so the test demonstrates missing group tolerance after pickup. It does not demonstrate that two-server private pickup survives the loss of a replica. Independent storage operators, durable retention, authenticated ticket delivery and noncollusion still require separate tests. This example uses public inputs and local operator credentials. Neither the selected shape nor the posting length is hidden.

## What to price

The [search](../../panzk/crates/panzk-zkvm/src/zolean/search.rs) distinguishes a future production plan from delivery of receipts already on hand. The first run's smaller transitivity receipt cost 51.26 ms more to make than the small equality-transport candidate and saved 0.1605 ms per median verification. With free transport that difference would pay back at roughly 320 checks if it persisted. The second run favored transitivity on all three measurements. Neither comparison pays for the whole search. Production timings are observations, unsuitable as a worker's payment claim.

Price the actual transport separately. The [repository encoding](../../panzk/crates/panzk-zkvm/examples/repository/da.rs) rounds the column count to a power of two. Both winners therefore have the same 262,144-byte group size. For a 524,288-byte receipt, one extra byte would double it. A fixed-size shared delivery board can also hide the entire byte saving within a class. A verifier planning repeated purchases should compare actual verification work, occupied slots, required replicas, retention and recovery terms under one fixed claim. A failed pickup entails another retrieval attempt, not a new theorem or a second reward.

## Reproduce

Use warm binaries for `hol_library`, `proof_repository` and `dragon_dead_drop` under the test profile. The script defaults to the OpenTheory article in the [search instructions](math-certificates.md). Override the path with `--article` or reuse an independently verified candidate with `--receipt`.

```sh
scripts/check-proof-delivery
```
