# Delivering a recursive receipt after the first relay leaves

The [endpoint recursion](endpoint-recursion.md) experiment supplies a
525,240-byte SSP1 carrying 32 calls and 43 SemVM transfers. Its 2,814
zero bytes put the single-call Osaka calldata floor at 20,946,180 gas,
before any further framing. This exceeds the 16,777,216 transaction cap.
The padded 616,960-byte frame would cost 21,863,470 at the floor. A receiver
can reconstruct its public length and zero padding.

I used a [625-byte Lean EvmDsl contract](../../dreggference/lean/Dreggference/Evm/ReceiptParts.lean)
to split public receipts into chunks of at most 96 KiB. Every submission
carries the length and eight ordered digest slots, its own index and the
corresponding bytes. The contract checks that part and logs the manifest
digest, index and chunk digest. Its runtime stores no per-job state.
It has no settlement authority.

The local test sends the last part first. Incomplete recovery must fail.
A second account supplies the rest in reverse order. A reader takes only the
contract address and manifest digest, retrieves the logs and corresponding
transaction input through loopback RPC, reassembles the parts in order and
recomputes the whole manifest. Replaying an identical part adds no new
information. This test uses direct transactions. Proxy callers that bury
the bytes in internal calls are outside the retrieval rule.

| Public receipt | Payload | Transactions | Total Osaka gas | Largest call |
|---|---:|---:|---:|---:|
| Endpoint chain | 525,240 B | 6 | 21,105,630 | 3,950,930 |
| Four-seal diamond | 770,624 B | 8 | 30,910,200 | 3,951,440 |

All calls paid exactly their calldata floor. One-time deployment was
185,196 gas. The chain transport cost 490,829 gas per transfer at this
particular occupancy. There is no on-chain proof verification in that
number. Both recovered bodies matched byte for byte. Only the diamond
was passed to a fresh cryptographic verifier in this experiment.

The [native receiver](../../panzk/crates/panzk-zkvm/examples/recursive_dag.rs)
used the independently retained 160-byte approval, its registered programs
and the reconstructed diamond. The decision took 64.94 ms after setup.
It rejected the order, key, tip, intermediate, length and cycle controls.
The approval is a separate trust input. The manifest only identifies
bytes and another party must retain any missing parts until publication.
An unavailable archive, censorship or lost expected frontier can still
prevent independent recovery. Neither receipt establishes private Pool5
spend authority.

[Recorded receipts](receipt-parts.json). The [driver](../../dreggference/scripts/receipt_parts.py)
takes the public framed chain, raw diamond, independent approval and warm
native receiver. It launches a local Osaka Anvil only.

```sh
DSIG_THREADS=2 LEAN_NUM_THREADS=1 python3 -B dreggference/scripts/receipt_parts.py \
  --frame "$CHAIN" --dag "$DIAMOND" --pin "$APPROVAL" --verifier "$NATIVE"
```
