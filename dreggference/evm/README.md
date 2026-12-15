# Vault liveness and proof costs

## Publishing a note

For a wallet depositing one note, call `depositEthAndCommit` or
`depositErc20AndCommit` on a vault that supports these selectors. The parameters
match `depositEth` and `depositErc20`. The result is `(leafIndex, cm, root)`.
The root covers the new note and every earlier pending leaf. Both paths use
the same deposit logic and the same depth-16 frontier as the lazy calls.

For a group of payments already funded, append the notes and publish on the
last one. Flush a partial group immediately. A count threshold alone leaves
the last user waiting indefinitely. The contract has no timer that sends a
transaction. This also matters for leaves appended by spends and sweeps.

For lazy deposits or older vaults, recover the note commitment from the logs
even if the note has no path yet. Use a published snapshot whose leaf count
is **greater** than the note's zero-based index. If none exists, any funded
account can call `commitRoot()`. Use the actual snapshot and its logged prefix
to build the path. Other leaves may arrive between the deposit and publication.
Later commits preserve previously known roots. A sender or sponsor still
needs to pay for inclusion. A third-party publisher can avoid linking a new
account to a deposit through its gas payment.

[Walk-away recovery](test/DreggFiWalkAwayExit.t.sol) exercises the lone-user
case with a cleartext witness verifier. It is a test harness. Never publish
the witness as a private spend.

## Measurements

Run `python3 dreggference/scripts/deposit_gas.py` from the repository root.
It measures receipts on a fresh Prague Anvil with the Lean vault runtime,
checks the root and count at every publication, and appends a one-note tail
after 128 deposits. Means below cover leaves 64 through 127, in gas per leaf.
A first-ever direct deposit with immediate publication cost 154,582 gas.

| ETH payment pattern | 1 | 4 | 16 | 64 |
| --- | ---: | ---: | ---: | ---: |
| Separate transactions, last deposit publishes | 98,350 | 59,065 | 49,852 | 47,701 |
| One payer funds all notes in one test bundle and publishes | 110,545 | 41,703 | 22,344 | 16,968 |
| Separate deposits plus a separate publication transaction | 126,328 | 66,060 | 51,601 | 48,138 |

Only the bundle combines funding in a single transaction. The other two rows
share the cost of publishing a root. The benchmark assumes no queue or
authorization protocol between unrelated payers.

## Proof boundaries

* [WHIR](../lean/Dreggference/Evm/WhirKeccakVerifier.lean) verifies an opening
  bound to a statement. On the n16 ZK fixtures, the Foundry transaction model
  fell from 2,796,116 to 2,550,762 gas at Johnson106 and from 3,445,320 to
  3,151,304 at Johnson128. The vault fixture costs 2,683,882 gas including
  settlement. Its proof demonstrates a polynomial opening. A spend verifier
  must also derive and check the claims required by the JoinSplit relation.
  Multiple evaluations of **one** committed table can share that opening.
* [The mixed Keccak benchmark](../../dsig-v2/crates/dsig-slab/examples/keccak_mix.rs)
  checks 42 full Keccak and six TurboSHAKE permutations per lane on random
  inputs, with masked gathers and a shared Standard128 opening. Both runs use
  4,096 words per lane. The two checks start with the same random input states.
  Midpoints occupy 1,050 additional words per lane in the checkpointed run.

| Lanes | GKR layers | Hidden proofs + opening, bytes | Counted Ext320 products | Carryless products |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 24 + 12 | 136,448 + 172,368 | 94,536 | 1,676,746 |
| 1 | 12 | 51,752 + 130,320 | 64,128 | 1,310,637 |
| 16 | 24 + 12 | 147,088 + 241,608 | 128,408 | 2,306,226 |
| 16 | 12 | 55,592 + 240,872 | 103,011 | 1,905,506 |

The operation counters cover native verification. Vectorized products may
only appear in the carryless count. These numbers exclude the surrounding
JoinSplit relation and outer framing. The 16 lanes share a prover.

## Integration work

1. Replace the flat [witness layout](../crates/dreggference-wire/src/pool5_joinsplit_evm.rs)
   in the Lean relation and Rust witness builder together. At depth 16 it
   needs 29,059 words and the flat path caps depth at six. Retaining IO and
   full midpoints gives an estimated 4,309 words before additional constraints.
   Reusing one constrained zero across eight capacity words on each of the 32
   path nodes would bring this to 4,054. Check the actual padded size. Bind
   every port, padding byte, absorption XOR, sibling order, amount and public
   field. Use the same committed words on both sides of every full midpoint.
2. Close the proof before crossing the EVM boundary. Even the single-lane
   182,072 bytes exceed the vault's 131,072-byte proof cap. The opening alone
   takes 130,320 bytes. The binary slab, the Ext3 slab front end and the
   prime-field WHIR verifier have distinct proof formats. Keep individual
   proofs live while testing aggregation of independently proved statements.
3. Connect the actual child obligations to the recursive statement.
   [Fixed-point recursion](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
   checks the leaf on the host and samples fresh public-matrix evaluations.
   [DAG PCD](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) extracts deferred
   claims but passes an empty sumcheck list in that path. Bind the child spend
   statements, ordered state transition, verifier checks and terminal opening.
   Demonstrate rejection when a child statement, transition or opening changes.

## Replaying the checks

From the repository root with the WHIR fixtures available locally, run

```sh
(cd dreggference/lean && lake exe emit-dreggfi-evm)
(cd dreggference/evm && forge test --match-path 'test/DreggFi*.t.sol')
(cd dreggference/evm && forge test --match-path test/WhirKeccakEvmBench.t.sol -vv)
cargo run --release -p dsig-slab --example keccak_mix --features dsig-binfield/opcount,dsig-field/opcount
```
