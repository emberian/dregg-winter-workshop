# 320 and 3,840 ERC-20 transfers as one proof

One circuit proves a batch of WETH9 transfers between two Ethereum state roots
([`Weth9BlockCircuit`](../../dreggference/lean/Dreggference/Evm/Weth9BlockCircuit.lean)). On one core of a laptop CPU it
proves 320 transfers in 3 to 11 seconds, by how many accounts they touch, and 3,840 among 640 accounts in 11. When 3,840
accounts take part it needs 50 seconds on 16 threads and 27 GB. **No contract here verifies this proof on Ethereum**; the
section "On Ethereum" says what is missing.

## What an accepted proof says

Seventeen public words, whatever the batch: the state roots before and after, the token's address, the digest of the
posted batch, the number of transfers. `batch_sound` (Lean, standard axioms) says that some posted words have that digest
and that count, and that for every Ethereum state held by a trie with the root before, unless Keccak-256 has a collision:

* the token's account holds WETH9's deployed bytecode;
* the posted transfers, in order, each run that bytecode to success under Jaune's EVM semantics, on the storage the ones
  before left, with exact gas and refunds (`Weth9.transfer_ran`);
* the state with the token's balances so moved, everything else unchanged, is held by a trie, and every trie holding it
  has the root after.

A recipient that held nothing, a sender that sends all it holds, an amount of zero and a transfer to oneself are all
transfers like any other. `batchKey_sound` says the same of the circuit a receiver computes for itself from the shape it
is sent.

It does not say who signed the transfers, nor cover nonces, fees or failed transactions. The proof system's own soundness
is outside these theorems: the opening's error bound is proved for its parameters given the proximity theorem of
arXiv 2611.15128 as a named hypothesis.

## Where the work went

Each node of the storage trie and of the account's path is hashed once before the batch and once after. The balances
between transfers are witness words, so a transfer costs a subtraction and an addition and no permutation of its own
beyond its share of the posted batch.

| Batch | Transfers | Holders touched | Holders of the token | Inserted / removed | Keccak-f, one path at a time | Keccak-f, this circuit |
|---|---:|---:|---:|---:|---:|---:|
| A | 320 | 320 | 4,096 | 64 / 26 | 36,006 | 3,129 |
| B | 320 | 640 | 65,536 | 122 / 43 | 41,036 | 9,270 |
| C | 3,840 | 640 | 16,384 | 114 / 46 | 463,486 | 8,045 |
| D | 3,840 | 3,840 | 65,536 | 732 / 265 | 493,624 | 39,806 |

"One path at a time" counts both storage paths and the account's path opened and rewritten for each transfer. The tries
hold every holder at its real key; the token's account sits under seven full branches, as on mainnet. In B no two
transfers share a sender or a recipient.

The trie keys cost no rows. They are constants of the shape, and the receiver finds them distinct by sorting them and
comparing neighbours (`sorted_lt_implies_pairwise_ne`).

## Measurements

Ryzen AI 9 HX PRO 370 (a laptop part), `--profile measure`, hiding proofs. "One core" is one isolated core pinned at
4.0 GHz while the rest of the machine ran other work. Huge pages were off (`DSIG_HUGE_PAGES=0`): under that load their
compaction stalls took one run from 3.2 s to 8.8 s with the same instructions. Each time is one run; repeats of A and C
were within 10%.

`Common128`, the rows chosen for fewest bytes (`chain`):

| Batch | Prove, one core | Instructions, whole run | Verify | Proof | Peak memory |
|---|---:|---:|---:|---:|---:|
| A | 3.2 s | 17.0 G | 35 ms | 219,088 B | 1.7 GB |
| B | 11.2 s | 48.6 G | 101 ms | 272,544 B | 6.6 GB |
| C | 11.0 s | 43.2 G | 121 ms | 269,928 B | 6.6 GB |
| D | 49.6 s on 16 threads | not counted | 295 ms | 310,744 B | 27.0 GB |

Other rows, one core:

| Batch | Profile | Prove | Verify | Proof |
|---|---|---:|---:|---:|
| A | `Common128`, fastest (`offchain`) | 3.2 s | 38 ms | 284,008 B |
| C | `Common128`, fastest (`offchain`) | 11.8 s | 111 ms | 466,376 B |
| A | `Standard128` (128 bits against quantum queries) | 3.3 s | 38 ms | 398,480 B |
| C | `Standard128` | 15.1 s | 106 ms | 493,952 B |

**More threads did not help here.** On the shared cores of the loaded machine A took 3.6 s on 4 threads and 5.3 s on 16,
and C 13.8 s on 16. A quiet machine is needed to say what this prover does in parallel.

Where A's 219,088 bytes go: the opening 108,720, the Keccak coprocessor 103,288, rows and wiring 7,080.

**The verifier's other cost.** The circuit depends on the batch's shape, so a receiver is also sent the shape (A 16,911
bytes, B 39,343, C 46,862, D 212,459) and derives the circuit from it before it can verify. The verify times above start
from the derived circuit. Deriving it, with every check of the shape, takes 0.25 s for A, 1.05 s for B, 0.56 s for C and
7.1 s for D in the compiled Lean receiver on a desktop i7-10700KF (`emit-evm-weth9-batch --receive`). That is most of
what a receiver spends.

## Beside a published rollup prover

The published figures of a post-quantum GKR and WHIR rollup candidate, on one 575 W RTX 5090:

| | Theirs, 320 | A | B | Theirs, 3,840 | C | D |
|---|---:|---:|---:|---:|---:|---:|
| Signatures, nonces and fees | none stated | not proved | not proved | none stated | not proved | not proved |
| Prove | 39.8 s, GPU | 3.2 s, one core | 11.2 s, one core | 306.8 s, GPU | 11.0 s, one core | 49.6 s, 16 threads |
| Proof | 1,403,796 B | 219,088 B | 272,544 B | 1,403,572 B | 269,928 B | 310,744 B |
| Shape sent beside it | none stated | 16,911 B | 39,343 B | none stated | 46,862 B | 212,459 B |
| Batch data | none stated | 20,832 B | 28,224 B | 136,380 B | 169,344 B | 245,952 B |
| Derive the circuit | none stated | 0.25 s | 1.05 s | none stated | 0.56 s | 7.1 s |
| Verify | about 4 ms | 35 ms | 101 ms | none stated | 121 ms | 295 ms |

What this table does not settle:

* **The times are not of one statement, so neither is faster.** Ours says that a list of transfers takes one state root to
  the next by the token's bytecode. It does not say that any holder asked for one: `batch_sound` leaves who signed, the
  nonces and the fees to its caller, and there is no caller. A rollup has to prove them. `TxSigLink.senders_linked`
  has a block's signatures and is joined to nothing here; the comparison is due when it is. Their workload's holders
  and trie depth are not published; A to D span a range because of that.
* **They verify much faster.** The proof check alone is nine times theirs or more, and deriving the circuit adds a quarter
  of a second to seven seconds.
* **Both sides credit grinding.** `Common128` grinds 22 bits for A and 26 for C and counts them in full. `Standard128`
  grinds too. The published candidate counts 21 bits or more toward 140.4.
* `Common128` is this repository's comparison profile; no deployment defaults to it.

## On Ethereum

Neither side verifies its proof in standard EVM bytecode today. Theirs uses a node precompile. For ours:

* `KeccakSlabVerifier` takes circuits whose permutations are written out as rows and whose key fits in call data. This
  circuit calls a Keccak coprocessor, and the circuit of batch A is 3.9 MB.
* `WhirKeccakVerifier` checks that a committed polynomial opens to stated values, not what those values mean. Its
  `n20 Johnson128` fixture costs 4.05M gas. That is the price of an opening of unrelated data and must not be read as the
  price of settling a batch.
* `Zku1SemVmVerifier` checks pieces of this proof format and has no receipt entry point.

A circuit whose key changes with each batch cannot be checked by a fixed contract. The missing step is a recursion that
verifies the batch's proof and its shape under one fixed key, then an EVM verifier for that key's proof. Neither exists.

What was measured on Cancun is posting the batch: the contract hashes the posted words to the proof's public digest and
writes a root ([`Weth9BatchPosted.t.sol`](../../dreggference/evm/test/Weth9BatchPosted.t.sol)). The digest it computes for
the emitted batch of 24 is the proof's.

| Transfers | Holders | Posted | Call data gas (16/4) | Execution | Total | A transfer |
|---:|---:|---:|---:|---:|---:|---:|
| 320 | 320 | 20,832 B | 208,164 | 11,669 | 240,833 | 752 |
| 3,840 | 640 | 169,344 B | 1,436,568 | 83,104 | 1,540,672 | 401 |
| 3,840 | 3,840 | 245,952 B | 2,539,332 | 120,171 | 2,680,503 | 698 |

These rows carry no proof and establish nothing about the root they write. Amounts are shaped below 2^80; larger ones have
fewer zero bytes and cost more.

## Reproduce

```sh
scripts/emit-all dregg/weth9-batch            # the batch of 24, every kind of transfer
cargo test --locked -p dreggference-sdk --test evm_erc20_batch_bench a_batch

cd dreggference/lean && lake build emit-evm-weth9-batch
E=.lake/build/bin/emit-evm-weth9-batch        # <dir> <name> <transfers> <holders> <population>
$E $DIR a 320 320 4096; $E $DIR b 320 640 65536; $E $DIR c 3840 640 16384; $E $DIR d 3840 3840 65536

DSIG_HUGE_PAGES=0 DSIG_THREADS=1 EVM_BATCH=$DIR/a EVM_BATCH_PROFILE=common EVM_BATCH_DEST=chain \
  cargo test --locked --profile measure -p dreggference-sdk --test evm_erc20_batch_bench measured -- --ignored --nocapture

cd dreggference/evm && forge test --match-path test/Weth9BatchPosted.t.sol -vv
```
