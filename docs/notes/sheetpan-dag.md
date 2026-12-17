# One native opening for a DAG of sealed Sheetpan proofs

[Graph](../../dsig-v2/crates/dsig-sheetpan/src/transition/join.rs) folds a
receiver-selected tree or DAG of independent SSP1 receipts into one SDG1
proof. It uses the existing Sheetpan verifier, Keccak coprocessor, unified
sumcheck, Slab claim batch and binary PCS. A new verifier needs the
registered relations, graph, expected output and SDG1. The original
application witnesses and SSP1 files can stay with their producers.

**The boundary is the output type.** A seal may cover many steps of
[recursive execution](endpoint-recursion.md). A pair node can feed further
pairs and seals in the same graph. SDG1 is a terminal decision. Its
variable-width verifier has no recursive circuit yet. Combining two
already folded SDG1 files alone remains open. A repository that wants to
relink a release should retain its graph and original SSP1 objects.

A separate two-input control used saved 32-call and 12-call recursive
receipts from the [endpoint run](endpoint-recursion.md). The original
525,240 and 527,064 bytes folded into 535,544 bytes in 15.19 seconds.
The decision took 30.61 ms after registration. This control proves
the ordered conjunction of two histories. It claims no distinctness
of their underlying payments.

## The measured diamond

Four separate producers ran the payment book, using two different keys.
A and C permit single and paired payments. B and D permit single payments.
Each history covers four invocations. The four starting account roots are
independently specified. H is the same eight-word to four-word TurboSHAKE12
operation that commits the endpoint frontier.

```text
A  = seal(approved frontier A)
B  = seal(H(account B, A))
C  = seal(H(account C, A))
BC = H(B, C)
D  = seal(H(account D, BC))
```

The root A occupies one verifier table and supplies both branches.
The join BC is a constrained input to D. No native child verification
or producer's acceptance bit is used. These are dependencies between
distinct accounts. Reusing evidence of A does not duplicate its funds.
The graph gives no authority to pay, authorize a fork or merge competing
spends. An effect needs an explicit resource relation and Lair policy.

| Local measurement | Result |
|---|---:|
| Input SSP1 bytes, including extension canopies | 522,776 + 524,488 + 526,968 + 526,216 |
| Separate receipts | 2,100,448 B |
| SDG1 | 770,624 B |
| Independent request pin, outside the proof | 160 B |
| Proving the join, excluding issuance | 31.00–33.01 s |
| Fresh decision after registration | 59–64 ms |
| Peak resident bytes in the first joint run | 16,533,962,752 |

The [runner](../../scripts/check-recursive-dag) gives the receiver its
own pin before issuance. It contains the initial A frontier, three
starting account roots and expected terminal D commitment. The receiver
builds the registered keys and topology locally. The verification command
reads the pin and one proof. It does not reconstruct any payment sequence.

Each verifier table contributed 50,736 bytes of Keccak proof, 10,520 of
canopy proof and 35,328 of unified proof. The four tables consequently
cost 386,336 bytes before framing. The one Slab opening costs 383,952
bytes including the commitment and claim batch. The remaining 336 bytes
are the tag, seven intermediate 32-byte values and thirteen lengths.
The saving in this run is 1,329,824 bytes, or 63.3%. Verifier work and
the component proof bytes still grow with the number of distinct seals.

The [local delivery run](receipt-parts.md) split the same proof over
eight Osaka publications. A fresh receiver recovered the exact bytes and
verified them natively using the independent request. The EVM handled
delivery only.

Two complete negative candidates reached the final verifier. A 765,040-byte
proof with a different incoming history for C failed the outer equation.
Changing one byte of B's Merkle canopy, with the four statements unchanged,
produced a 761,400-byte proof that failed the inner equation.

## How the joint proof works

1. The caller supplies a topological list of `Seal` and `Pair` nodes
   and the registered key of each seal. A source is a literal or an
   earlier output. Forward edges, cycles, unused components, incompatible
   block counts and missing keys fail construction. A receiver may pin
   a different registration at each seal.
2. Each child proof fills the same witness table as a recursive
   predecessor. The terminal relation removes the new application's
   batch links and adds public pins for the full 17-word parent statement.
   No new application step is counted. The original compiled verifier,
   original program digest and key checks remain in the table.
3. Pairs use the freed application permutation slots. The public input
   projection binds all 25 input words, including domain and padding,
   and the four output words. A referenced value appears once in the
   transcript's graph and is reused at all its ports. The terminal
   verifier computes the input placement and checks the proof equations.
   It never uses a native hash comparison as a verdict on a pair.
4. The joint commitment concatenates aligned 2²⁸-bit verifier tables,
   padding the count to a power of two. Each view runs its local Keccak,
   canopy and unified reduction under one outer transcript. Its last
   claim gains the little-endian Boolean bits selecting that view.
   Slab folds these claims to one point before opening. A 4-seal graph
   uses 30 variables and 116 queries. The transcript binds the graph,
   keys, logical step counts and values before any local reductions.
5. Each table has 66 slots for pair operations. Logical fan-in is
   expressed by binary pairs. Actual capacity is also bounded by Slab
   placement and machine memory. Four distinct seals were exercised.
   The construction is transparent and uses Classical128 PCS parameters.
   No joint hiding or whole-DAG security estimate is claimed.

[SheetpanDag.lean](SheetpanDag.lean) connects selector lifting to the
existing Slab theorem and proves derivability by induction on topological
order. For fixed local contracts, coverage, table and claims, a failed
sink can satisfy the interactive batching equation for at most K−1 of
any distinct field challenges, where K counts the local verifier views.
The proof does not model adaptive Fiat–Shamir security or establish
the concrete Rust verifier contracts.

## Replay

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --offline --locked --profile test -j2 -p panzk-zkvm --example recursive_dag
scripts/check-recursive-dag target/debug/examples/recursive_dag --negative
(cd docs && lake build WorkshopNotes)
```

The measured runs used scoped rustc builds against warm dependencies.
Use `--inputs DIR` to reuse the four raw SSP1 files `leaf0` through `leaf3`.
The example also tests changed order, key, expected output, intermediate
value, truncation and a forward edge. The negative mode requires complete
joined proofs to reach the final proof equations. It substitutes an
independently issued branch with the wrong history and separately changes
a canopy byte while preserving the full graph and all public statements.
