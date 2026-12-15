# Picking up a searched theorem after the publisher exits

15 December 2026. The [local experiment](../../scripts/check-proof-delivery) connects [certificate search](math-certificates.md), the [proof repository](proof-repository.md) and [Dragon's Breath pickup](market-delivery.md) through their existing CLIs. The public request is a proof that a prime exists at least as large as 2026, under the example's pinned HOL library. The default run exercises delivery alone. Add `--paid` to fund two local LiteSVM escrows and spend both awards. All services run locally.

## Delivery without payment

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

## One theorem award plus independent recovery

The [sponsor](../../dreggference/crates/dreggference-node/examples/proof_bounty.rs) funds both escrows in one transaction before the searches start. It constructs the Everyday80 request and exports the permitted public sizes from its own [pinned library](../../panzk/crates/panzk-zkvm/examples/math_support/prime.rs). The repository checks the receipts using that admission list. Changing one bit of the library root causes refusal in the repository, sponsor verifier and funded obligation check. A request for 2027 also fails.

A paid run searched the two public sizes separately for transitivity and equality transport. The two accepted receipts measured 450,760 B and 451,616 B. Both were picked up over the whole-object route with 1,806,976 B of DPF response bodies total. They shared [theorem identity](../../panzk/crates/panzk-zkvm/examples/repository/identity.rs) `d82c0548…e83f2997`. The first receipt earned 4,000,000 lamports. The second had a different digest and earned zero. The recipient signed a transfer of the entire award to a fresh account.

With the direct copies removed and only group 2 available to the reader, recovery failed. Group 3 allowed the repository to reconstruct the exact winning receipt. The coded pickups used 1,048,960 B of DPF response bodies. The sponsor refused a second theorem award and paid 1,000,000 lamports to the separately designated recovery key. That recipient independently spent the full award. Repeating the recovery claim earned zero.

| Signed operation | Legacy packet bytes | CU | Fee in lamports |
| --- | ---: | ---: | ---: |
| Fund both quotes | 264 | 300 | 5,000 |
| Transfer theorem award and record receipt | 351 | 300 | 10,000 |
| Producer spends proceeds | 311 | 150 | 10,000 |
| Transfer recovery award and record receipt | 351 | 300 | 10,000 |
| Provider spends proceeds | 311 | 150 | 10,000 |
| **Total** | **1,588** | **1,200** | **45,000** |

The [shared payout harness](../../dreggference/crates/dreggference-node/src/chain/artifact_bounty.rs) uses the System Program. The sponsor pays all transaction fees. Only the sponsor gets genesis funding. Each award transfers the quoted amount and atomically assigns the escrow's remaining 650,240 lamports of rent to an owner address committing to the escrow, obligation, receipt, recipient and amount. This permanently ties up **1,300,480 lamports** in the two local records. A unit test refills a paid escrow and checks that even a fresh transfer signed by its old key fails.

The sponsor owns the escrow keys before payout, runs the HOL verifier on the host and chooses the recipients. The two provider identities are local keypairs. The script exercises real pickup and reconstruction, but the payment is for delivering the selected bytes and does not establish independent storage or continued availability. The VM checks signatures and value movement. Its CU exclude proof production, verification, courier work and genesis funding. The guarantee covers one funded authorization inside one local run. Starting a new run creates a new bank and new authorizations. The harness gives no remote finality, persistent admission service or unilateral collection from an uncooperative sponsor.

## What to price

The [search](../../panzk/crates/panzk-zkvm/src/zolean/search.rs) distinguishes a future production plan from delivery of receipts already on hand. The first run's smaller transitivity receipt cost 51.26 ms more to make than the small equality-transport candidate and saved 0.1605 ms per median verification. With free transport that difference would pay back at roughly 320 checks if it persisted. The second run favored transitivity on all three measurements. Neither comparison pays for the whole search. Production timings are observations, unsuitable as a worker's payment claim.

Price the actual transport separately. The [repository encoding](../../panzk/crates/panzk-zkvm/examples/repository/da.rs) rounds the column count to a power of two. Both winners therefore have the same 262,144-byte group size. For a 524,288-byte receipt, one extra byte would double it. A fixed-size shared delivery board can also hide the entire byte saving within a class. A verifier planning repeated purchases should compare actual verification work, occupied slots, required replicas, retention and recovery terms under one fixed claim. A failed pickup entails another retrieval attempt, not a new theorem or a second reward.

## Reproduce

Use warm binaries for `hol_library`, `proof_repository` and `dragon_dead_drop` under the test profile. The script defaults to the OpenTheory article in the [search instructions](math-certificates.md). Override the path with `--article` or reuse an independently verified candidate with `--receipt`.

```sh
scripts/check-proof-delivery
```


For the paid path, run the following scoped commands when the corresponding artifacts need rebuilding. `--paid` generates both derivations afresh and cannot be combined with `--receipt`.

```sh
export DSIG_THREADS=2
cargo build -j2 --profile test -p panzk-zkvm --example hol_library --example proof_repository
cargo build -j2 --profile test -p dragons-breath-condenser --bin dragon_dead_drop
cargo build -j2 --profile test -p dreggference-node --features litesvm-harness --example proof_bounty
scripts/check-proof-delivery --paid
cargo test -j2 -p dreggference-node --features litesvm-harness --lib chain::artifact_bounty
```
