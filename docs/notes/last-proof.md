# The last proof before Solana

What Solana charges for, which proof that favours, and a thin thread of the one chosen: a prime-field, hash-based proof whose check is
written in Lean. Measured on 2026-12-22 in LiteSVM 0.18.3 unless a line says *estimate*.

## What Solana charges

A program pays one unit an instruction. A call of the runtime's own code pays a price that is often far under what the same work costs in
instructions. Feature states were read from mainnet at slot 484,861,773.

| Call | Units, call and loop | What of ours can ride on it |
|---|---|---|
| SHA-256, Keccak-256, SHA-512 of `n` bytes | `94 + n/2`; a Merkle node 126 | Trees and transcripts of every hash-based proof. The one subsidy that carries a post-quantum check |
| `memcpy`, `memcmp` | 16 up to 1 KB, 38 for 8 KB | Moving and comparing proof bytes, not arithmetic |
| `%` (one instruction) | 1 | A product modulo a 31-bit prime is two instructions |
| Poseidon over BN254, 2, 4, 12 inputs | 797, 1,529, 9,337 | Nothing: six to twelve times a Keccak node, over a field we have no proof in |
| BN254: add, multiply, pairing of 1, 4 pairs | 345, 3,851, 36,684, 73,623 | A classical wrapper with a trusted setup |
| BLS12-381: add, pairing of 1, 2, 8 pairs | 140, 25,457, 38,480, 116,618 | The same; aggregate signatures |
| Ristretto: add, multiply, sum of 32, 128 products | 533, 2,220, 26,742, 102,390 | Classical commitments without a setup |
| Ed25519, secp256k1, secp256r1 precompiles | paid per signature in the block's cost, not by the program | Committee signatures |
| `sol_big_mod_exp`, a square of 64, 256, 512 bytes; **not active** | 2,056, 15,465, 44,723 | Nothing. A product of `GF(2^192)` spread over integers fills some 432 bytes: at least 34,000 units (*estimate*) against 1,241 in software |
| BLAKE3; **not active** | as Keccak-256 | |
| Keccak permutation at 12 or 24 rounds; SIMD-0579, merged, no feature key yet | 70, 130 in the proposal | The step ledger's own hash, 6,600 units in software. See *Running a batch* |

Only sBPF v3 can be deployed, and it has no instruction for the high half of a product, so a 61- or 64-bit prime is dear. Rent was 2,575 lamports a
byte, with 1,322 and 696 pending.

| One product | Units |
|---|---|
| `GF(2^192)`, in the check of a batch, Rust | 1,241 |
| `GF(2^192)`, written in Lean as sBPF | 773; 607 with a prepared factor |
| `F_p[X]/(X^6 - 31)`, `p = 15 * 2^27 + 1`, 185 bits, Rust | 195 |
| the same, written in Lean as sBPF, counted | 138 with its call |

## The candidates

Units and transactions are of one settlement. A transaction carries 3,600 bytes of proof. "ROM" is the random oracle model, with the proved
proximity bounds.

| Last proof | Units | Transactions | Proof | Prover | Assumes |
|---|---|---|---|---|---|
| Today's: binary, `GF(2^192)` | 55 to 77M | 61 to 84 | 194 to 300 KB | 0.4 to 2 s | ROM |
| Today's, with products and their number cut (*estimate*) | 20 to 30M | the same: bytes set it | the same | the same | ROM |
| **Prime field, one layer, saying "the binary check accepts"** (*estimate*) | 3 to 5M | 42 to 52 | 150 to 180 KB | 17 s of one core for the products of a batch, measured; see *The prover* | ROM |
| The same, two layers, the inner one hashed with Poseidon2 (*estimate*) | 1 to 1.5M | 22 to 25 | 75 to 85 KB | more | ROM, and Poseidon2 as a hash |
| Lattice opening (OuterLab71; Akita's figures) | over 100M | 20 and more to carry it, 80 and more to compute | 59 to 76 KB | seconds | Module-SIS |
| Lattice fold a batch (PikkuFold) with a decider now and then | 2 to 3.4M a fold, and the batch's sum-checks | 3 to 5 for the fold | 11 to 17 KB for the fold | small | Module-SIS; the decider is not built |
| Check only what is challenged | under 0.1M unchallenged; 1.4M for a disputed crank | 1; 3 to 5 disputed | published, not sent | as today | ROM, one honest watcher, the data, a window |
| Pairing wrapper (Groth16) with the post-quantum proof beside it | 0.1 to 0.3M | 1 | 128 to 260 B | minutes of wrapping | Pairings, a setup; ROM only for who checks the other proof |

### Lattices

A lattice proof is short and its check is long. Two rounds of OuterLab71 over 32 ring elements, 25,391 bytes, took 109.1M units in 120 cranks at Everyday80 and
199.6M in 206 at Standard128; half of it is one product of a public matrix. The published Akita's check of two chains of SHA-256, compiled to
RISC-V, takes about 10^9 cycles (ePrint 2026/3289), and a unit is an instruction. Solana subsidises hashing and not this. At the sizes a last
proof has (`2^20` to `2^27` cells) the bytes do not favour lattices either: 59 to 76 KB for Akita against 67 to 148 KB here.

A fold is affordable: 11,384 to 17,070 bytes, 3 to 5 cranks, 1.98 to 3.44M units. It folds a claim about a commitment. The batch's sum-checks
still have to be checked beside it, and nothing is settled until a decider has run, which on Solana is an opening like the one above. Merging
batches in one proof before Solana, as spans do, gives the same amortisation and is settled at once.

Where lattices do fit is before the last proof: its witness is bits, and committing bits by adding columns of a matrix needs no encoding.

### Check only what is challenged

The check is already a machine whose state between cranks lies in an account. A claimant would post the root of the states after each of its 80 or so cranks and
of the proof's bytes; a challenger names one crank; the claimant opens the two states and the bytes between, and L1 runs that crank: 1.3M units at most, one
round. The bond has to exceed the challenger's cost and what a false settlement delays, not what it steals, if the vault holds exits for the window. A
watcher needs the published proof and 30 ms. The window is what is paid: exits wait for it, and it must outlast censorship of one
transaction and withholding of the data, which a day does and an hour does not clearly do.

### Running a batch

Three actions run on L1, with no proof, take 16.2M units and 57 KB, nearly all of the units 2,400 or so permutations of 12 rounds in software. With
SIMD-0579 the same run is about 1M units (*estimate*) and the bytes stay: 16 transactions. For a handful of actions no proof is cheaper than that.

## Why a prime field

Most of today's check is products, and three quarters of those evaluate public polynomials. A field whose product costs a sixth to a ninth
shrinks every one of them, and the openings too. Other hash-based checks on Solana agree: 1.29M and 2.63M units for two circuits at 100 proven bits
over BabyBear (`blueshift-gg/starkraft`), 1.15M units and 55,815 bytes at 100 bits over a 31-bit field, stated in Lean (`DJBarker87/aspisZK`). Those are
their authors' figures.

What the last proof has to say is "the binary check accepts": some 35,000 products of `GF(2^192)`, and the hashing of the binary proof. The products were the open
question, because a carry-less product is foreign to a prime field. `Dsig.LastProof.Arith` is the answer: over the integers,

    a(X) b(X) + q(X) φ(X) + c(X) = v(X) + 2 h(X)

for bits `q` and small carries `h` exactly when `v = a b + c`; the coefficients are far below the prime, so it is one equation in the extension at a
random point, linear in committed bits on each side of one product.

## The thin thread

A run `V[i+2] = V[i+1] V[i] + c` of `2^k` values of `GF(2^192)` with public ends. It is proved over `F_p[X]/(X^6 - 31)` and opened by WHIR on interleaved words, each round at `2^-128` in the
proved Johnson regime with 20 bits of grinding (`Plan.plans_sound`), the convention of today's Common128. One transaction checks it.

| Values | Units | Proof | Upload | The products alone on L1, at 1,241 |
|---|---|---|---|---|
| 64 | 576,934 | 52,559 B | 15 tx | 0.08M |
| 256 | 666,774 | 63,647 B | 18 tx | 0.32M |
| 1,024 | 865,391 | 84,783 B | 24 tx | 1.27M |
| 32,768 | 1,363,394 | 138,440 B | 39 tx | 40.7M |

The units are of a statement with nearly every bit set, which costs about 10,000 more than a sparse one; the last row is 36,606 under a transaction's limit.
A proof's length depends on the places its rows are drawn at, by a few hundred bytes.

A row of the table is 2,048 cells, each a digit below five: 192 for a value, 192 for its quotient, and three for each of 384 carries. Nothing in the
identity asks for bits, only that no coefficient reach the prime, so one check of degree six says every cell is a digit, and a carry costs three cells where it
cost seven. The table of 32,768 products is `2^26` cells; it was `2^27`.

* **Lean, proved** (`Dsig/LastProof`): the product identity over digits read modulo two; the table; both sum-checks against any prover; `accepted_run`: when
  the checks pass and the opening is true of the committed table, the digits are a run between the public ends, or the coins fell in one of six cases whose
  shares are bounded and sum to under `2^-170`.
  `Multiproof.opened_paths`: the rows of a round, opened together, each have the path they would have alone.
* **Lean, the program** (`SolanaLift/LastProof`): the field, the transcript, the paths and the whole check as sBPF, assembled and read back by trjitt's loader and verifier.
* **Rust** (`dsig-v2/crates/dsig-lastproof`): the prover, and the runs above, each with a changed bit in 9 places of the statement and 151 of the proof, all refused;
  tables with a cell that is no digit, or a row that is no product, are stopped by the check meant for them; so are rows in another order, under
  another draw's number or sent twice, and siblings missing, added or moved.

Not proved: WHIR's soundness over a prime field, which `accepted_run` takes as its opening; that `X^6 - 31` is irreducible; that the public factors the program
evaluates in closed form are the extensions the theorem names; that the program computes `Accepts` (the assembler's semantics has no system calls yet).
The trees' digests are 32 bytes of SHA-256.

### Rows opened together

The rows a round reads were opened one by one: each brought its whole path to the commitment, and at 32,768 products paths and commitments were 88,672
of 143,304 bytes. Near the top of a tree the paths of 55 rows run through the same nodes. So the rows are now sent in the order of their places, each
climbs alone only as far as two rows seldom meet, and from there the nodes in hand climb together: two that are siblings are hashed with each other, and
a node reads a sibling only when it is not in hand (`Dsig.LastProof.Multiproof.level`). The siblings read together are the end of the proof.

* `opened_paths`: an accepted opening gives every row the path it would have alone, to the node of the commitment above it, whatever the hash. What
  holds of rows opened one by one holds of these.
* `opened_tree`: a tree's own rows and siblings are accepted. `read_length`, `above_increasing`: no sibling is read that is in hand.
* A row carries the number of the draw it answers, and the program takes the rows in one order only (place, then draw). The claims the rows make are
  combined by the powers of a challenge in the order they come, so the order may not be the prover's to choose; a proof made in another order has every
  hash right and is refused (`rows_not_opened_as_drawn`).

Measured at 32,768 products, each line with the program Lean writes for it:

| Commitments, in digests | Levels climbed together | Units | Proof | Uploads |
|---|---|---|---|---|
| 64, then 32 | none: rows one by one, as it was | 1,364,893 | 143,304 B | 40 |
| 64, then 32 | 5, the plan in the tree | 1,363,394 | 138,440 B | 39 |
| 128, then 64 | 4, then 3 | 1,350,966 | 141,768 B | 40 |
| 8 | 8, 7, 7, 6, 6 | 1,382,972 | 136,680 B | 38 |
| 1, the roots | 11, 10, 10, 9, 9 | 1,385,851 | 135,176 B | 38 |

Each plan draws other places, so lines differ by a few hundred bytes of chance. It saves 5 to 8 KB of 143 and no units worth the name: one hash in
twenty-five is saved, and keeping the nodes in order costs about as much. It does not make room for a faster code.

## The prover

32,768 products. One core is an isolated core of a Ryzen AI 9 HX 370 held at 4.0 GHz with nothing else on it (`perf stat`, `/usr/bin/time`). The threads
are a 12900's, 22 of them, while other builds ran (load 5 to 8); the second line's time on them is of `def62630b`, two steps before the last, after which
both machines were too busy to time (load over 20: 7 to 24 s for the same processor time).

| | One core | Instructions | Memory | 22 threads | Processor time on them |
|---|---|---|---|---|---|
| As first written (`7d9ad616e`) | 660 s | 7,378 G | 28.7 GB | 216 s | 3,040 s |
| Now | 17.4 s | 174 G | 7.4 GB | 4.6 s | 55 s |

Of the first prover's time, eight tenths were three codes and their trees: the table's, the table's after the first six folds, at rate `2^-8`, and the next.
The cells' check and the weights of the opening were passes over `2^27` elements of the extension. What changed:

* The table is half the size, and the second code is at rate `2^-6`; nine more rows are read for it.
* A code's points are cosets of the roots of the word's own size, so a word of `2^20` coefficients is sixteen transforms of `2^20`, each in cache, and not one of
  `2^24`. A transform is eight residues at a time, its coset shift and three widest passes one sweep.
* The trees and the transcript are SHA-256, which Solana charges as Keccak and processors have instructions for. A code stays word by word, as the
  transforms write it; a row is gathered only to be hashed, and the tree is built in that order.
* No pass is made over `2^26` elements of the extension. A cell is a digit, so a sum over cells is a sum of small multiples kept unreduced; the first three rounds of
  the cells' check sort pairs, fours and eights of digits into classes that share a polynomial; the opening's weight is a sum of three products of a function of a
  cell's first six bits and a function of the rest.

Where the 17.4 s go: the two codes' transforms 5.1 s, their rows' and trees' hashing 6.3 s, the cells' check 2.9 s, everything else 3.2 s. The hashing is some
175 million compressions at the speed the processor's instructions give. The transforms take 1.3 cycles a butterfly, eight residues to a vector. The
cells' check is `2^23` elements of the extension at degree six. With more of the same work this plan might reach 13 to 15 s a core (*estimate*); it will
not reach 5.

### The dial between proving and checking

Past that, the time is the cells times the codes' size, and the codes' size is paid back in rows read on Solana. Each line is measured: one core, the proof checked by the
program Lean writes for that plan.

| Rates of the first and second code | One core | Memory | Units | Proof | Uploads |
|---|---|---|---|---|---|
| `2^-5`, `2^-7` | 29.1 s | 14.4 GB | 1,251,034 | 127,255 B | 36 |
| `2^-4`, `2^-6`, the plan in the tree | 17.4 s | 7.4 GB | 1,363,394 | 138,440 B | 39 |
| `2^-3`, `2^-5` | 11.5 s | 3.8 GB | 1,542,206 | 155,398 B | 44 |
| `2^-2`, `2^-4` | 8.2 s | 2.1 GB | 1,905,765 | 190,975 B | 54 |

One transaction holds the first two. The last two need the check split over two transactions, with its state kept in an account between them, which the
program does not do yet. On the 22 loaded threads the plan in the tree took a quarter of the one core's time; what a quiet machine of sixteen cores gives
was not measured.

## What is left for the real one

1. The hashing of the binary proof in the same table: 2,500 to 3,600 permutations, about as many cells again as the products. The binary proof should then hash
   with 12 rounds, which halves it.
2. Wiring: which value goes where. The binary verifier is already a list of operations that Lean emits; it becomes a fixed committed column, read by a memory
   argument. A `large` room's check has 38,105 products today, not 32,768, so one row a product is a table of `2^27` cells for the products alone and twice the
   times above. 9,500 of them are already sums of products with one reduction, and a row holds a sum as well as a product, with one quotient and one set of
   carries: rows, not products, are what the prover pays for.
3. Fewer cells a row. A lookup for the carries would bring a row to 1,024 cells only with a second commitment or some 280 more rounds of sum-check on Solana
   (*estimate*: 0.3M units), which the transaction has no room for. Digits of base ten and values packed three bits to a cell fit 1,024 cells with one
   commitment, at a check of degree eleven, which costs the prover about what the smaller codes save (*estimate*).
4. The check in two transactions, which opens the last two lines of the dial.
5. Each doubling of the table costs the check some 60,000 units at the same rates (*estimate*: a node more on every path, a variable more in every row's
   weight, and one more fold): at `2^27` cells one transaction holds the first line of the dial and not the plan in the tree.
