# QSAG quorum custody and consensus scaling

A public committee proof authenticates a signer bitmap and message against validator keys. A regional hierarchy carries the child proofs needed to verify its quorum. A high-arity `QSAGIVC2` batch proof authenticates a contiguous run of completed Jorts committees in one stacked or interleaved WHIR proof. These formats answer different bandwidth questions.

## Reading the sizes

- **Public committee.** The two `QSAGHQM2` lengths below come from the same deterministic Jorts fixture with active indices 0, 2 and 3. The test pins the serialized length and SHA-256 digest. Both Canopies use Quintic `Fp5` challenges and the same Stage-0 query schedule. Other signer sets can produce different openings. [Sparse wire vectors](../crates/qsag-agg/src/hem_quintic/tests.rs)
- **Regional hierarchy.** `QSAGHEM\x04` binds each region's policy, message, epoch and quorum. A `PreparedPolicyRegistry` caches the policies and committee roots and exposes a 32 B registry root. Full hierarchy verification checks the attached regional proofs. [Hierarchy and registry](../crates/qsag-agg/src/recursive.rs)
- **High-arity committee aggregation (`QSAGIVC2`).** The public `IvcSubtreeStatement` binds the IVC registry root, message digest, half-open shard interval and total unique signers. `HighArityProof` (`QSAGIVC2`, Johnson profiles tags 16 and 17; retiring the former fixed-639,673 B binary `QSAGIVC1` format) commits up to 131,072 distinct `(shard, signer)` leaf assignments into one stacked or interleaved table and publishes one 42-byte roster record per shard. The table below lists measured serialized `TurboShakeJohnson400` release sizes on distinct one-member Jorts committees (`high_arity_batch_timings`). Transfer time counts proof bits divided by link rate and excludes framing, network latency and computation. [Committee API](../crates/qsag-agg/src/zk_hem/recursive_ivc.rs) · [High-arity prover and codec](../crates/qsag-agg/src/zk_hem/recursive_ivc/high_arity_ivc.rs) · [Wire codec](../crates/qsag-agg/src/zk_hem/recursive_ivc/high_arity_ivc/wire.rs)
- **Consensus traffic.** Alpenglow exercises a 64-vote FTS batch and a separate two-region Jorts finality workload. The payload totals count raw signatures before aggregation and exclude headers. [Alpenglow example](../crates/qsag-agg/examples/mock_solana_alpenglow.rs)

For larger validator sets, the payload comparison assumes full participation. A height-20 Jorts signature carries 128 chain nodes and 20 authentication nodes. A hypothetical 96 B aggregate signature with one participation bit per registered validator fits a 1,232 B payload through 9,088 validators. These columns count bytes only.

<!-- BEGIN GENERATED SCALING TABLES -->

### Sparse HemQuintic128 wire vectors (`QSAGHQM2`)

| Canopy | Digest bytes | Encoded bytes, 3 of 4 active |
| --- | --- | --- |
| TurboShake400 | 50 | 360,391 |
| Poseidon2Gl24 | 56 | 381,661 |

### [DKT26] packed-fiber schedules

| log₂ cells | Stage-0 fiber queries |
| --- | --- |
| 16–23 | 267 |
| 24–28 | 266 |

### High-arity committee aggregation (`QSAGIVC2`)

| Shards (1 signer each) | Code log | Stripes | Proof bytes (`TurboShakeJohnson400`) | Transfer at 100 Mbit/s (ms) |
| --- | --- | --- | --- | --- |
| 2 | 18 | 1 | 350,127 | 28.01 |
| 4 | 19 | 1 | 376,071 | 30.09 |
| 16 | 21 | 1 | 477,147 | 38.17 |
| 64 | 23 | 1 | 585,707 | 46.86 |
| 256 | 24 | 2 | 761,549 | 60.92 |

### Signature payloads in the Alpenglow example

| Workload | Signatures | Bytes per signature | Raw signature bytes |
| --- | --- | --- | --- |
| Votor Compact1122 | 64 | 1,122 | 71,808 |
| Jorts finality, 2 regions × 32 | 64 | 4,328 | 276,992 |

### Validator-set payload arithmetic

| Validators | Raw Jorts signatures at height 20 (MiB) | 96 B signature + bitmap (B) |
| --- | --- | --- |
| 1,500 | 6.83 | 284 |
| 9,088 | 41.39 | 1,232 |
| 10,000 | 45.55 | 1,346 |
| 100,000 | 455.47 | 12,596 |
| 1,048,576 | 4,776.00 | 131,168 |

<!-- END GENERATED SCALING TABLES -->

## Custody and aggregation

A threshold committee can produce one validator signature under a shared key. Its internal share count affects signing work, while the aggregate sees one validator key. For a symmetric stateful latch quorum, safety requires $2q>n+f$ so that any two certifying quorums intersect outside the fault set.

## Reproduce

```sh
python3 scripts/quorum_and_consensus_scaling.py --write-tables
python3 scripts/quorum_and_consensus_scaling.py --self-test
python3 scripts/quorum_and_consensus_scaling.py --ivc --link-mbps 1000
```

Release workloads and timing columns are in the [performance guide](PERFORMANCE.md).
