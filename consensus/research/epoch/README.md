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

Use the [Agave setup](../../../docs/notes/frozen-bank.md), including
its Python environment and frozen-cert binary. From this directory run
`../../agave/env/bin/python -B check.py` for cold verification.
FROZEN_CERT can override the binary path. For a fresh isolated capture
with 4.5.0 tools on PATH, choose a new private directory and run

```sh
export SOLANA_RAYON_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=8G
D=$(mktemp -d)
gcc -shared -fPIC ../../agave/loopback.c -ldl -o "$D/loopback.so"
P=$PWD
cd "$D"
swarm-build "$P/../../agave/env/bin/python" -B "$P/observe.py" v1
swarm-build agave-ledger-tool -l v1/ledger accounts --no-snapshot --halt-at-slot 31 --output json >v1/31.json
swarm-build agave-ledger-tool -l v1/ledger accounts --no-snapshot --halt-at-slot 66 --output json >v1/accounts.json 2>v1/replay.log
swarm-build "$P/../../agave/env/bin/python" -B "$P/check.py" v1
```

Reserve loopback ports 28421–28423 and 28500–28600. Use only disposable
local keypairs and keep the ledger private. The new public extract is
v1/boundary.json. The harness targets the exact two-stake, one-validator
schedule above and assumes timely activation, rewards and contiguous slots.

## Independent Lean implementation

On hbox the sibling lean-Solana-client at bd073d9 reproduced its checked-in
tests/expected/bls.txt exactly, including four-key fast and slow threshold
cases. [compare_lean.py](compare_lean.py) then fed the same four captured
fast certificates to its Alpenglow.finalProven and Agave's native verifier.
All 20 decisions matched. Both accepted the genuine certificates and the
one-lamport single-rank control, and refused changed slot, shred version and
block ID. Both received decoded fields and a supplied key. This comparison
does not exercise parsing, stake provenance, replay or settlement.

In a private Linux scratch directory containing the sibling's bootstrap/leanc,
lib and rt from that revision, set E to this epoch directory and run

```sh
SWARM_MEM_MAX=4G swarm-build python3 -B "$E/compare_lean.py" "$E/boundary.json" "$E/../../agave/target/debug/frozen-cert"
```
