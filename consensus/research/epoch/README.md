# What changes at a Votor epoch boundary?

A signed delegation in a private Agave 4.5.0 test ledger changed the
weight of the sole BLS key. Two membership snapshots from the same chain
can therefore agree on every valid certificate while reporting different
stake. Checking a child certificate cannot in general authenticate its
rank table.

| Finalized RPC context slot | Epoch 0 weight | Epoch 1 | Epoch 2 | Epoch 3 |
|---|---:|---:|---:|---:|
| 3 | 999999997717120 | 999999997717120 | unavailable | unavailable |
| 35 | same | same | 1000099995434240 | unavailable |
| 67 | same | same | 1000099995434240 | 1000099995434240 |

The 100 test SOL stake account was delegated by slot 7. Subtracting its
2,282,880 lamport rent reserve gives exactly the increment. In this
capture, the two stake accounts' delegation fields at slot 31 already sum
to the epoch 2 weight. By slot 66 they sum to 1000108156439327 after
rewards. Neither summing the live stake fields nor asking which validator
signed selects the correct table for all three epochs.

The retained [public fixture](boundary.json) includes four fast certificates
from following footers and openings of their own blocks. Agave's native
verifier accepted slots 31, 32, 63 and 64 with the corresponding tables.
It refused a changed slot and an unrelated valid BLS key. It also accepted
all four with a weight of one or with the other epoch's weight, since a
single signer retains the entire denominator. The footer extraction matched
independent ledger replay and the producing validator's frozen bank. Each
boundary's child links to the certified parent. The RPC tables, stake
images and replay totals are test observations. The fixture gives no proof
of their provenance, no key rotation and no public chain trust anchor.

## Snapshot selection

For the no-warmup 32-slot schedule with offset 32, genesis seeds epochs
0 and 1. At the start of epoch 1, Agave activates stakes and installs
the filtered distribution for leader schedule epoch 2 before distributing
commissions. This selection uses the epoch schedule. For verification
the bank selects the epoch of the **certificate target slot**, which
can differ from the carrier epoch.

Relevant v4.5.0 code at 889c59a6 is in runtime/src/bank.rs lines
1360–1365, 1864–1876, 1935–1955, 2545–2554, 2743–2771 and 6008–6030.
runtime/src/epoch_stakes.rs lines 70–133 discard zero weights, invalid
keys and candidates with duplicate node or BLS identities. Eligible
ranks sort by descending stake then ascending compressed BLS key.
rpc/src/rpc.rs lines 1019–1058 return the cached requested epoch from a
finalized context. The next test should derive the full filtered snapshot
from independently anchored execution and require two or more validators
whose old and new weights change a quorum verdict.

## Reproduce

Follow the [native Rust replay and capture instructions](../votor/src/bin/replay_vectors/README.md).
For an existing build, run from the workshop root with B set to the
directory containing both native binaries.

```sh
swarm-build "$B/replay-vectors" boundary consensus/research/epoch/boundary.json "$B/frozen-cert"
```

On hbox, extracting from a private copy of the original stopped ledger
reproduced the 18,036-byte publication with equal JSON values. A separate
Rust capture sampled fresh local Agave 4.5.0 banks at 3, 35 and 67 and
verified the four epoch boundaries with new keys. The narrow local profile
assumes timely activation, rewards and contiguous slots.

## Independent Lean implementation

The [native differential](lean/README.md) presents the four captured fast
certificates to both the Lean client's Alpenglow.finalProven and Agave's
native verifier. The 20 decisions cover valid certificates, a one-lamport
single-rank control, and changed slot, shred version and block ID.
The [three-key tests](quorum/README.md) separately use generated local
votes with a stake-sensitive 80% versus 79% outcome. Neither control
authenticates the stake distribution of a public chain.
