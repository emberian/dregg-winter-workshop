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
| `GF(2^192)`, written in Lean as sBPF, 0.4 MB of tables | 773; 607 with a prepared factor |
| the same with 6.8 MB of tables | 540; 456 with a prepared factor |
| `F_p[X]/(X^6 - 31)`, `p = 15 * 2^27 + 1`, 185 bits, Rust | 195 |
| the same, written in Lean as sBPF, counted | 138 with its call |

**What the product with the large tables would do for the check of today**, without a last proof: the vault's program with its field work done by those kernels settled the same test
batches for 44% fewer units (2026-12-23, LiteSVM: `small` 55.3M to 30.9M, `large` 63.2M to 35.4M, `open` 77.5M to 43.0M), in as many transactions. The program is then 7,249,224 bytes
for 817,824, some 19 SOL held as rent at 2,575 lamports a byte. By count the 0.4 MB tables would save about 27% (*estimate*); that product is proved (`SolanaLift.Asm.Product.mul_exec`),
the one with the large tables is not and is not in this tree. No program that settles uses either.

## The candidates

Units and transactions are of one settlement. A transaction carries 3,600 bytes of proof. "ROM" is the random oracle model, with the proved
proximity bounds.

| Last proof | Units | Transactions | Proof | Prover | Assumes |
|---|---|---|---|---|---|
| Today's: binary, `GF(2^192)` | 55 to 77M | 61 to 84 | 194 to 300 KB | 0.4 to 2 s | ROM |
| Today's, with products and their number cut (*estimate*) | 20 to 30M | the same: bytes set it | the same | the same | ROM |
| **Prime field, one layer, saying "the binary check accepts"** (*estimate*; its runs and claim batch alone are measured: 1.8M units, 195 KB, see *A real batch*) | 3 to 5M | 55 and more | 195 KB and more | 39 s of one core for the steps of a batch, measured | ROM |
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

## The table

What the last proof is of is a **circuit**: rows of gates over `K192 = GF2_64[Z]/(Z^3 + Z + 1)`, the binary proofs' own field, that read their
values by address (`Dsig.LastProof.Gate`). A row says `V = R_0 R_1 + κ + R_2 + R_3` of four values it reads and a constant word, or copies three
words into a value, or compares two words. The steps Lean emits for a room's verifier (`TransparentRun.VOp`, the list today's check runs) compile to
such rows, equal ones shared (`PanZk.Zkvm.LastProofSteps`, `ssq-lastproof-emit`). It is proved over `F_p[X]/(X^6 - 31)` and opened by WHIR on
interleaved words, each round at `2^-128` in the proved Johnson regime with 20 bits of grinding (`wiredPlans_sound`).

**A row** is 2,048 cells, 32 blocks of 64, each cell a digit below five, and a block is a word of `GF2_64` read modulo two. A product of `K192` is three
identities over the integers, one a word, each three to five products of words with one quotient and its carries (`K192Row`); at `X^0`, `X^128`,
`X^256` they are one identity of degree below 384, checked at a random point. So no change of basis stands between the binary proof's words and the
table. Blocks 0 to 2 are the row's value, 3 to 5 the quotients, 6 to 25 the carries in base five, three digits a place and a fourth at the middle places
of two identities.

**The wiring** is the last five blocks of every row: the constant, and the four addresses one-hot by pairs of bits. It is public and fixed for a room,
so it is not the prover's: it is committed once, in a tree whose commitment the program holds, and opened beside the prover's at the same places in the
first round. Two sum-checks beside the cells' and the rows': the values the rows' check ended on are the words at the addresses (one sum over addresses),
and the weights of that sum are what the one-hot cells say (one of degree 12 over rows). No lookup argument and no second commitment by the prover.

**The streams.** The steps read streams of words: what the binary proof's transcript absorbed, what it drew, what one run hands another, and the words
of the trees its opening reads (each block and the digest after it). The
words lie in rows after the gates', whose own equation over `K192` a fixed cell switches off (word 31, cell 7: the rows' check sums the equation times one
less that cell). An absorbed or drawn word, a block's or a digest's is a word of the rows of the Keccak call that takes or gives it. The prover fills those rows
(`dsig_lastproof::hashing`), and one sum-check over cells says each satisfies the equation of its row's kind (`Dsig.LastProof.Hashed`), in the prover and
in the program. Two more streams are words of the others read alone: the 64 lanes of the opening by columns, which one linear check of the table ties to
the lanes, and single words of leaves. A value whose three words are side by side is read where it is; any other
is a row that copies three. Sixteen rows are public: `1`,
`Z`, `Z^2` and the statement's 39 words.

* **Lean, proved.** `Dsig.LastProof.Hashed.accepted_hashed`: where the checks pass and the opening is true of the committed table, the table is of
  digits, every row that is on holds in `K192`, the public rows are the public values, every cell satisfies the two equations of its row's kind, and the
  columns are the lanes' rows exchanged; or the coins fell in one of fifteen cases, each counted. `KeccakTable.perm_words`, `KeccakSponge.hashed_of_defects`,
  `chain_of_hashed`, `sponge_of_hashed`: where those equations hold, a call's last row is `Keccak-p[1600,12]` of the state before with its block, calls laid
  end to end are the word duplex's (`Dsig.Emit.Duplex`), and a tree's are `TurboSHAKE256`. `LastProofSteps.Circuit.check_sound`: the
  compiler checks its own output, and where the check holds and the rows hold, every step's program accepts the streams the table holds
  (`TransparentRun.accepts`), the header's statement words are the public ones, and the wiring run's copies of them are the header's, which no step says.
  `LastProofHashing.transcript_of_hashed`, `trees_of_hashed`: the emitter checks that the rows' kinds are the calls' and that the streams' words are the
  calls' words, and then stream 1 is what the duplex draws from the zero state on the blocks of stream 0, and each sponge's words are the hash of its message.
  **`LastProofAccepted.accepted_whole` is all of it together**: an accepted proof's table holds a binary proof that its verifier's programs accept, with
  its transcript and its trees hashed. `LastProofOpened.accepted_opened` says it of the opening, whose program is among them: the streams satisfy
  `TransparentOpeningWhole.Opened` (the lanes' value, the rounds, the drawn words' bits, the queries, the canopies' blocks), the claim the sum-check
  starts from is the ring-switch claim of the lanes the transcript absorbed, and every digest a query's steps read, of a leaf, of a block on the way up
  or of a canopy's block, is `TurboSHAKE256` of the block it follows. `Multiproof.opened_paths`: the rows of a round, opened together, each have the path they would have alone.
  **`TransparentOpeningAcceptedQueries.accepted_verifier` says it in the binary verifier's own terms**: where the last proof's checks pass, the
  streams are a binary proof's and `Dsig.Spine.Batch.binPcsVerifyAt` over `GF(2^192)` of the opening's claim returns `true` on the lanes, round
  polynomials, last polynomial, coins and drawn places the streams hold, with the verifier's true weight (`TransparentOpeningWeightTrue`), its
  folds and last code word (`Dsig.Spine.BinPcsQueryGeneric`, equal to `BinPcsVerify`'s at `GF(2^320)`) and its canopy-path query phase over
  `TurboSHAKE256`; or the coins fell in a counted case. That verifier's soundness is `binPcs_opening_sound`, which takes
  `CWYZ26_AffineBaseFoldSound` as `verify_opening_sound` does for `GF(2^320)`. One side condition depends on the shape: `TwReg` of the code's
  table, decided by the kernel for folds 5, 4, 4, 3, for the earlier `large` with folds 6, 5, 5, and for the
  recorded rooms in the table below (`TransparentOpeningTwRegShape`).
* **Lean, the program** (`SolanaLift/LastProof`, `Wired.lean`): the whole check as sBPF, for a plan and a circuit's commitment, which `SolanaLift.LastProof.Cap` makes from the rows (`circuitCap`: the fixed words' code on the first round's points and its tree; `capBytes_eq`: the transforms and the hashing on machine words that compute it, `Cap.capBytes`, give those bytes; `fixed_of_cells`: a table with the cells it commits to has `Fixed`).
* **Rust** (`dsig-v2/crates/dsig-lastproof`): the prover; circuits of `2^6` to `2^8` rows accepted (746,312 to 852,692 units), one of them with the calls of a transcript and two trees' messages in its rows, each with a changed bit in
  every word of the statement and about 200 places of the proof, all refused; a cell that is no digit, a value digit of the other parity, a quotient bit, a
  carry, a public word that is not the statement's, and rows that differ from the committed ones in one address are each stopped by the check meant for
  them; so are rows in another order, under another draw's number or sent twice. The equations of the rows that hash hold on every table the prover
  fills, those of `large` among them (53,837 rows of 1,994 calls), and a changed cell breaks one (`tests/hashing_rows.rs`).

### A real batch, checked whole

`large`, a real proof of a batch on the native wire (Common128, word duplex, TurboSHAKE256 trees, rate `2^-8`, folds 6, 5, 5, a last polynomial of six
variables, 29 queries under canopies of 32 digests, 20 bits of grinding), its shape files and streams recorded at `212b409b8`: the emitter's checks pass at
217,262 rows of `2^18`, 121,924 gates and 94,434 rows that hash (1,772 calls of the transcript, 1,398 messages of the trees); the table filled from its
streams holds every gate, every hashing equation of every cell and the lanes' columns. Proved, and checked in LiteSVM by the program Lean writes for
this circuit's commitment, with the hashing's check and the columns' check in it; a changed word of the statement is refused by the first call, a
changed byte of the proof by the second.

| | |
|---|---|
| Units by call | **891,628, 879,391 and 759,952**, 2,530,971 in all |
| Proof | 209,961 B, 59 uploads of 3,600 B; 19,920 B of state |
| One isolated core at 4.0 GHz, the machine's others at load 27 | **100.1 s**, 926 G instructions, 26.2 GB |
| The circuit's commitment, once a room, four threads | 25.8 s |
| The program | 320,144 B, heap 27,824 of 32,768 |

Of the 100 s: the table's code and tree 46.7 s, the hashing's check 25.8 s, the circuit's code and tree 18.3 s (in the prover's run, once a room
otherwise), the second code and tree 9.8 s, the cells' check 4.1 s. The prover was that of `340a5c191`; `main`'s since `e3836b577` makes the same bytes with 6.9 GB less. The program was written from
`main` of the same hour. A second run of the same prover on four shared threads made the same proof in 75.5 s. What an accepted proof says of the binary proof is `TransparentOpeningAcceptedQueries.accepted_verifier` (above).

### A real batch

`large`, the proof of a batch of 21 actions (Common128 at rate `2^-6`): its verifier's steps compiled by `ssq-lastproof-emit` from the shapes at
`fe6d9a543`, 99,628 rows, so `2^17` rows and `2^28` cells; its three streams taken from the binary proof. Every row holds, the proof was made, and the
program Lean writes for this circuit's commitment accepts it in LiteSVM.

| | |
|---|---|
| Units, one call with the limit raised | 1,804,878 |
| Proof | 194,641 B, 55 uploads |
| One core at 4.0 GHz, isolated, the machine's others busy, with the prover of `77451f555` (`prover-ceiling.md`) | **26.2 s**, 356 G instructions, 11.4 GB |
| Three such cores | 11.0 s |
| One core at 4.0 GHz, isolated, the machine quiet, with the prover of `9cea05489` and huge pages off | 39.2 s, 525 G instructions |
| The same with huge pages as the crate asks for them by default | 54.3 s: 13,945 stalls of the kernel's compaction |
| The same core with the prover as it landed (`f07f43e4f`), the machine's other cores at load 20 | 66.7 s, 790 G instructions |
| Memory of the provers before `77451f555` | 33.3 GB |
| 8 threads of a machine at load 17 (the same room as first compiled, 99,121 rows) | 17.6 s |
| The circuit's own tree, once a room | 14 s of one core |

The four provers make the same bytes. Of the 39.2 s: the first code and its tree 22.3 s (transforms 12.7, rows' digests 5.6, tree 2.8), the second
code and its tree 7.8 s, the cells' check 2.5 s, the three other sum-checks 1.9 s, the rows read and the later rounds 2.8 s. Of
the units: the rows read in the five rounds 1,027,340, the weights of the rounds and the last comparison 343,927, the weights of the claim 113,949, the
four sum-checks 192,678, the folds 79,984, the public rows and the table that is sent 47,178. The check is more than one transaction's, so the program runs it in several calls (`Verifier.inCalls`; a plan says where it is
cut), here in two. The first call ends after the second round's rows and saves, in an account of the program's own, the heap, the first account's address, who
opened the check, and a SHA-256 of the statement and the whole proof; the second finds that digest unchanged, puts the heap back, finishes, and
writes the statement's 39 words beside a word that says "checked". **982,878 and 1,017,530 units**, each under a transaction's 1,400,000, about
97,700 of each for the digest of 195 KB; 16,368 bytes of state. Whoever reads that account in a later transaction, a settlement, has from it the
circuit's name and the statement of which one run of the whole check succeeded; it must check the account's owner and the name. Who opened the
check closes it and has the rent back (162 units). That the two calls are one run is argued in the program's comment and tested (a changed byte
anywhere in the proof or statement between the calls, a second call without the first or twice, another proof's state, a state closed between the
calls: each refused), not proved. So are three calls. No time was taken on a quiet
machine with many threads.

**`2^18` rows** (`2^29` cells), by the prover and program that have the hashing's check and the columns'. The table of a real proof of `large`
(121,924 gates, 94,434 rows that hash: 1,772 calls of the transcript and 1,398 messages of the trees; the lanes by columns): every gate
holds, no cell fails a hashing equation, the columns are the lanes' bits, and its last proof is accepted in LiteSVM by the program Lean writes
for its commitment in three calls of **891,628, 879,391 and 759,952 units**, 19,920 bytes of state, on 209,961 bytes of proof, 59 uploads.
A changed word of the statement, a changed byte in the middle of the proof and another circuit's proof are refused. The prover took 75.5 s on four
shared threads of a machine at load 26 to 50 (927 G instructions, the circuit's own tree, 13 s, in them), of which the hashing's check 25 s;
not yet timed on a quiet core. A made-up circuit of 87,459 gates and 164,319 rows that hash, without lanes: 905,313, 880,531 and 744,558
units, 210,193 bytes; 105.8 s of one isolated core at 4.0 GHz (1,035 G instructions, 26.2 GB), the hashing's check 49.0 s of it with its
second round still in the field (13.9 s; it is 2.1 s of four threads on the digits) and its bound table whole (its first rows are since made from the digits, `e3836b577`). Before the
hashing's check that circuit took 80.8 s and 22.8 GB. The first call ends after the first round's rows and the last begins before the
weights of the claim; the calls have 495,000, 519,000 and 640,000 units left.

With the hashing's check the same circuit took the prover 26.2 GB, since the check held the table with one variable bound, in the field, 6.4 GB of it. Its
rounds two to five now make the rows they read from the digits (`dsig_lastproof::hashed::packed`; Lean: `Dsig.LastProof.BoundRows`), and the table of
elements is built with five variables bound. The proof is the same bytes. One run each, back to back, on isolated cores at 4.0 GHz of a busy machine, at `a22ed5b46`:

| | One core before | after | Three cores before | after |
|---|---|---|---|---|
| The hashing's check | 47.1 s | 41.0 s | 19.5 s | 14.4 s |
| of it, binding the table | 6.7 s | 0.3 s | 4.6 s | 0.1 s |
| The whole proof | 117.2 s | 115.3 s | 43.5 s | 35.1 s |
| Instructions, the circuit's tree with them | 1,035 G | 1,023 G | 1,036 G | 1,024 G |
| Peak memory | 26.2 GB | 22.1 GB, some of it swapped out | 26.2 GB | 22.9 GB |

The peak is again what it was without the check, so it is elsewhere in the prover. The message of `e3836b577` says 19.3 GB: that run was swapping, and the figure
leaves out what was swapped. Parts the change does not touch differ by seconds between the runs, so the check's own time says more than the whole's.

**The measurements of this section before the real batch's are of made-up circuits of the same size.** The real one is above, and the
settlement of one through the node is under *A batch settled by it*.

**Earlier counts of the emitted steps and the machine.** `large` has 81,832 products as Lean emits them, 66,938 after equal ones are shared; today's on-chain
machine does 34,297, because its key maker loops and shares them in Rust and compares the result with the steps on random words. The table proves the
steps. Rows by room, at `fe6d9a543`: small 79,465, large 99,628, huge 116,375 (`2^17` rows); open 133,075, claims 137,389, span 139,921, floor 144,375
(`2^18`). Of these 11,000 to 17,000 a room are the copies of stream values.

Not proved: WHIR's soundness over a prime field, which `accepted_hashed` takes as its opening (outside this tree the mutual correlated agreement of a line
in the Johnson regime is formalized over any field, and STIR and FRI, in ArkLib; WHIR is not); that `X^6 - 31` is irreducible; that the program computes
`AcceptsH` (the assembler's semantics has no system calls yet); that the commitment a program holds is that of the rows Lean wrote (anyone can make it
again). The trees' digests are 32 bytes of SHA-256.

### The run that came first

The first table was a run `V[i+2] = V[i+1] V[i] + c` of `2^k` values of `GF(2)[X]/(X^192 + X^7 + X^2 + X + 1)` with public ends, 1,536 cells of a
2,048-cell row used; one transaction checked it. It is deleted with the commit that brought this section (`e64ac18ac` still has it). Its sizes, and
the measurements of the next three sections, are of it:

| Values | Units | Proof | Upload | The products alone on L1, at 1,241 |
|---|---|---|---|---|
| 64 | 576,934 | 52,559 B | 15 tx | 0.08M |
| 256 | 666,774 | 63,647 B | 18 tx | 0.32M |
| 1,024 | 865,391 | 84,783 B | 24 tx | 1.27M |
| 32,768 | 1,363,394 | 138,440 B | 39 tx | 40.7M |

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
* The trees and the transcript are SHA-256, which Solana charges as Keccak and processors have instructions for. Since
  `77451f555` a code's words lie side by side and a row is hashed as it is made and not kept (`prover-ceiling.md`).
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
run's program did not do and the table's now does. On the 22 loaded threads the plan in the tree took a quarter of the one core's time; what a quiet machine of sixteen cores gives
was not measured.

## A batch settled by it

The vault's program takes the statement from the state account of the last proof's program and goes on as after a check of its own
(`dsig_solana_wire::semvm::last_proof`). `TAKE` reads the word "checked", the circuit's name and the 39 words, of which the first 32 are the batch's
and the rest must be zero, and makes a finished check of them, whose key is a digest of that program's address, the circuit's name and the five words of the
statement a proof may not choose. Then the batch's flows are told and the vault settles, by the same instructions as today. A vault settles so only if
whoever opened it named that key; nothing about the state account has to be trusted, for another program's makes a check under a key nobody
named. Only the opener of the state may take it, since who carries a check is paid for it.

Every node includes the prover. The Rust vault needs its own `last-proof` feature for this instruction. The deployed Rust vault lacks that instruction. What an accepted last proof
says depends on its circuit, and the key that a vault names has the circuit's name in it. A vault that names the key of a room's whole circuit has the
theorem above (`accepted_verifier`): the batch's proof is one that its verifier accepts. A vault that names another circuit's has its committee's word and no
more. The gate of the whole path settles a batch by a circuit of 400 rows that knows nothing of batches; a real batch by its room's whole circuit was
settled once, by hand (below), and its test runs in no gate, because it takes a prover of 23 GB and files that are not in the tree.

The node (`solana-squared-node`, `l1::last_proof`) makes the proof, writes it to L1, has it checked in the two calls and settles, by the program made
from `activities/Settlement.lean`: a settlement stopped after any of its transactions goes on from there, and one that finds another proof's work closes it
first. The transaction that makes the check closes the proof's account and the other program's state, so their rent is back before the vault settles.

**A real batch through the node, by the last proof of its proof on the native wire** (`l1::tests::by_last_proof::a_real_batch_both_ways`,
at `29f6887a9`): the batch is proved twice, for L1's check of its proof and on the native wire (`LastOpening::ROOM`), both leaving the same
ledger; the room's rows are emitted for that proof's shape (170,939 rows of `2^18`: 99,184 of programs, 70,921 that hash, 1,044 calls of
the transcript), the program is written for their commitment, and the vault settles by each.

| | By the last proof | By the check of its proof |
|---|---|---|
| Transactions | **66** | 95 |
| Units, all transactions | **2,609,103** | 42,986,369 |
| Bytes on the wire | 228,377 | 183,980 |
| The most units in one | 895,170 | 1,117,771 |

The 66 are the proof's account, 58 uploads, the three calls of 895,170, 877,979 and 760,070 units, and the transactions that make the check,
tell the flows and settle. The last proof is 210,209 B and took 131.8 s of one isolated core at 4.0 GHz (the circuit's tree 12.5 s, the
whole test 22.9 GB); another prover shared that core for about two minutes of the run, so the time is not a quiet one.

One batch of three actions in the room `large`, proved, given its last proof, and settled in LiteSVM through both paths, with the shapes at `2f5bf19fc`
(98,354 rows). A transaction is as a cluster takes it, up to 4,096 bytes; the Ed25519 precompile is a stand-in there that costs one unit.

| | By the last proof | By the check of the binary proof |
|---|---|---|
| Units, all transactions | **2,075,263** | 55,042,598 |
| Transactions | **65** | 75 |
| Bytes on the wire | 211,654 | 260,278 |
| The most units in one | 1,017,447 | 1,227,670 |

The 65 are one that makes the proof's account, 55 uploads, the two calls of 984,835 and 1,017,447 units, one that makes the check and closes the other two
accounts (3,866), two that tell the flows (18,912 and 18,856), one that names the vault's key (714), the settlement (14,105), and two that close the check and
the deposit's record (371 and 4,991). The other column had its key and its circuits' rows on L1 already. The last proof took 52 s on 8 threads of a machine at
load 50 and 33 GB; the 39 s of one quiet core above are of nearly the same circuit. The program is 225,640 bytes and is of one circuit, so a room whose shape changes needs another.

## The custody vault's circuit

The vault of seven instructions (`SolanaLift.Vault.Clean`) takes a batch on the account that a last proof's program leaves, and reads 32 words of it
in an order of its own (`SettleStatementV3`). `ssq-lastproof-emit <dir> custody` writes the rows of a circuit with those public words
(`LastProofSteps.Shown.custody`), for a proof of the custody book (`SolanaSquaredBook/SettleV3Program`): the closed step book with an entry that
walks the vault's inbox records, the exits and the committee, and returns the vault's words. The standard emitter uses the full room from
`step/custody_room.rs`. The figures below describe the original single-key deployment.

```sh
scripts/emit-all solift/last-proof-custody
```

proves one full batch of that room, records its shape, and writes to `dsig-v2/crates/dsig-lastproof/artifacts/` the rows
(`last_proof.rows`), the program (`last_proof.so`) and the circuit's name (`last_proof.name`), all three of one commitment.

The rows are written by a job of their own, `panzk/last-proof-custody-rows` (8 to 20 s), and the program and the name from them in some 35 s
on eight threads, 8 GB, nearly all of it the commitment to the circuit's words (`Cap.capBytes`). Two machines wrote the same name for the book pinned as `085a247e…`: `8c9a1c3b…c6af`.

`l1::external::custody::a_custody_batch_settles_by_the_proof_of_its_own_run` settles one batch by it on `vault_node.so` in LiteSVM: a deposit of
lamports and one of tokens, which go back, past the force window and with no committee. A settlement that a committee approved has not run end to
end. Measured on 2026-12-26 on a shared 48-core machine:

| | |
|---|---|
| Rows | 256,835 of 2^18 = 262,144: 159,373 of programs, 95,817 that hash |
| Units by call | 895,000, 878,373 and 760,048; the settlement 3,954 |
| Last proof | 210,465 B in 23.7 s |
| The batch and its proof | 2.3 s |

A changed bit in any of the frame's 28 words after the vault's key, or in the proof's last byte, gets no receipt, and the vault does not move.
That version of the room leaves 5,309 rows, about what two regions of the step book cost. A book with more needs a smaller room or a plan of 2^19.

### Where the rows of one custody batch go

The 2026-12-26 measurement above uses the earlier compiler. With the same recorded
custody input (artifacts of `6f8ea4493`), the compiler at `2a592a2c43` produces
the following counts. Each line includes the changes above it. The emitter
checked the rows against the original programs and checked their read order.

| Compiler | Program rows | Rows in use |
|---|---:|---:|
| Earlier | 159,373 | 256,835 |
| Factor quadratic terms | 159,207 | 256,643 |
| Evaluate shifted products in Newton form | 156,731 | 254,147 |
| Share pairs across product chains | 149,005 | 246,467 |

At the last line the hash rows start at 149,056, after alignment to 64. They
occupy 95,817 rows and the remaining stream words occupy 1,594. That leaves
15,677 spare rows in the same table of 262,144. Fitting 131,072 would require
saving another 115,395. Even halving the original program rows would leave
too little room for the hashing.

A gate adds two values and a constant beside its product. Factoring `n`
products can spend all `n - 1` saved rows forming their sum. The compiler
uses scaled linear equations for those rewrites. Reassociating three or more
factors needs higher degrees. The checker expands the specified saved rows
and compares the resulting polynomials exactly. The hints do not enter
`LPROWS04`. Changing the gates does change the commitment, so regenerate the
rows, verifier and name together.

The same checks on the other native openings give these counts. The small
and open fixtures are from `6f8ea4493`. The large fixture was recorded with
`record_shapes last` at `3189e613a`. The kernel checks the domain-halving
condition at each of these shapes in `TransparentOpeningTwRegShape`.

| Room | Folds | Program rows | Hashing rows | Rows in use | k |
|---|---|---:|---:|---:|---:|
| small | 6, 5 | 74,094 | 51,818 | 126,735 | 17 |
| large | 6, 5, 4 | 84,149 | 72,163 | 157,186 | 18 |
| open | 6, 5, 4 | 103,361 | 79,642 | 184,339 | 18 |
| custody | 6, 4, 4 | 149,005 | 95,817 | 246,467 | 18 |

A separate count isolates the Rust graph passes from the machine operations
that `semvm/key.rs` recognizes. Before `ownRows`, take the 216,290 keys
in order, giving every distinct stream and offset one input, stream 1 a
`Drawn` input. Use `Graph::sum` and `Graph::mul` for the linear and
multiplication keys. The roots are the 14,539 distinct values to be checked
for zero. The custody opening program is included.

| Stage in `semvm/graph.rs` | Nonconstant products reachable from the roots |
|---|---:|
| Before shrinking | 100,689 |
| Flatten | 100,448 |
| Interpolate, flatten | 96,200 |
| Factor, flatten | 89,207 |
| Factor, flatten again | 88,479 |
| Pair | 83,681 |

That last graph still has 8,937 terms with nonunit coefficients in 68,310
sums. The product count excludes those weights and the costs of sums,
copies, comparisons and hashing. The older 34,297 figure for `large`
counts a machine with its own operations for loops, tables and runs.
It does not predict the number of gate rows of a custody opening.

The custody opening has folds 6, 4, 4, six final variables and 29 queries.
Its three tree heights are 22, 18 and 14. The 2,081 transcript permutations
take 56,186 rows, the lane columns take 64 and the trees take 39,567. For
each tree of height `h` with canopy depth `c`, count `2^c - 1` canopy nodes
and `29 (h - c)` path nodes. A node takes 26 rows. A leaf with `w` words
before the address takes `27 (1 + floor((w + 1) / 17)) - 1` rows. Its
width is `2^fold` in the first tree and three times that in later trees.

| Folds | Canopy depth | Tree rows from the schedule |
|---|---:|---:|
| 6, 4, 4 | 4 | 40,581 |
| 6, 4, 4 | 5 | 39,567 |
| 6, 4, 4 | 7 | 42,531 |
| 6, 4, 4 | 8 | 50,253 |
| 8, 6 | 5 | 41,574 |
| 6, 8 | 5 | 60,308 |

The two-tree entries hold the total fold count and query count fixed.
The extra permutations for wider leaves outweigh the removed paths.

### One batch settled in two calls

With `b7ac619679`, the five prover trees send one root each. The first
round merges 12 levels, the other rounds 11 each, and the fixed tree five
below its cap of 256 digests. The check pauses after the second round's
rows. The 128-bit plan checks, query counts, rates and grinding are
unchanged. The plan description is part of the circuit name. Regenerate
the plan file, rows, name and verifier together. This changes the circuit
that a newly configured vault must name.

These are two runs of the same `a_custody_batch_settles_by_the_proof_of_its_own_run`
binary on dregg-burst-2, pinned to CPUs 0–2 with three Rayon threads,
on December 26–27, 2026. The node was built at `3189e613a`. One run
read the original `6f8ea4493` circuit and the other the newly emitted
circuit of that same room. Both settled the inbox and paid the exit once.
The test also refused changed proof bytes, changes to the public frame
and changes to the inner witness. The two runs create their own vaults.
This comparison predates the later change to the token operation.

| Measurement | Earlier circuit | New circuit |
|---|---:|---:|
| Rows used | 256,835 | 246,467 |
| Table rows | 262,144 | 262,144 |
| Proof including statement | 209,633 B | 205,857 B |
| Uploads at 3,600 B apiece, by division | 59 | 58 |
| Verifier calls, CU | 893,901 + 875,761 + 759,632 | 1,132,381 + 1,310,004 |
| Verifier total, CU | 2,529,294 | 2,442,385 |
| Separate settlement, CU | 9,954 | 11,454 |
| State account | 19,920 B | 19,128 B |
| Inner batch, proof and streams | 7.3 s | 6.9 s |
| Last proof | 76.0 s | 90.9 s |
| Peak RSS of the test process | 23,018,976 KiB | 23,016,752 KiB |

The row savings leave the prover at the same power of two. This pair of
shared-machine runs shows no speed or memory improvement. The upload
counts are the payloads divided into chunks, rounded up. They do not
measure all transactions sent by the node.

On dregg-burst-7 the new circuit also settled, with 206,689 bytes and calls
of 1,135,437 and 1,312,161 CU. The separate settlement took 3,954 CU. The
proof length depends on the drawn positions. The last proof took 188.2 s
on three shared cores and the process peaked at 23,016,732 KiB. The
verifier was 319,320 bytes, used 27,824 bytes of heap and took 1,311.67 s
to compute its fixed commitment once. That setup time is separate from
the time to prove a batch.

### Single custody room with shared claim coordinates

The full room at `16ed21191a` includes one account creation and one fee
draw. Both measurements use the same recorded shape, with 311 pieces,
2,122 duplex calls and 1,253 sponges. They cover one batch at a time.

| Rows from `ssq-lastproof-emit` | Previous layout | Shared layout |
| --- | ---: | ---: |
| Program gates | 156,711 | 142,932 |
| Alignment to 64 | 25 | 44 |
| Transcript, hashes and columns | 94,633 | 94,633 |
| Remaining stream words | 1,767 | 922 |
| Total | 253,136 | 238,531 |
| Rows above 131,072 | 122,064 | 107,459 |

Sharing saves 14,605 rows and leaves 23,613 free in the 262,144-row
table. Both layouts use `k = 18`. With the same hash and stream rows,
`k = 17` would leave at most 35,517 rows for gates and alignment.
The shared layout uses 103,733 product gates alone.

Many checks equate a claim coordinate to zero, one or the same draw.
`LastProofSteps.exportSources` assigns those coordinates a common address
before numbering products and sums. A coordinate occupies three words
at a multiple of four. The fourth word stays independent, including when
a read overlaps two coordinates. The compiler also reuses two-factor
products in longer chains and orders operands of commutative arithmetic
rows. Copy and comparison operands keep their roles.

Only the `custody` emitter opts into this layout. The `custody-span`
recording still produces the same 364,433 rows and plan 19 verifier.
The emitter runs `Circuit.check` on the original programs. The 32 public
comparisons, the 34 wiring comparisons and the fixed words stay in the
circuit. Rust permits duplicate export addresses only beyond the last hash
row and checks every supplied occurrence against the word there.

### Shorter openings in plans 17 and 18

The verifier now holds 8,192 fixed digests (256 KiB), up from 256 (8 KiB).
This removes five levels from each fixed path. Only two levels of those
paths are merged below the cap. The prover trees still merge 12 levels in
the first round and 11 thereafter. The check pauses after round two.

The schedules use 21 grinding bits and 54, 36, 27, 20 and 16 queries.
The last two codes have rates 2⁻¹¹ and 2⁻¹⁴. `plans_sound` checks the
128-bit query, fold and next-list separation bounds. The list parameters
are 39, 26, 20, 5 and 3 for both plans. These are per-round arithmetic
checks. The opening argument in `OpeningRbr` still assumes `DktLineMca`.

For plan 18, the fixed portion of the proof shrinks from 169,489 to
161,577 bytes before the extra 24 bytes for lane columns, the shared
siblings and the 312-byte statement. The state between verifier calls
shrinks from 19,128 to 18,936 bytes. The installed verifier grows from
320,880 to 573,272 bytes. The larger fixed cap is paid for at deployment.

#### Cost of changing the layout and plan together

On dregg-burst-2 the same optimized test binary at `16ed21191a` settled
the same two-entry fixture with each layout twice, in the order below.
Each run used six Rayon threads and constructed its own vault. Both
layouts use the Rust prover that rebuilds low Merkle levels on demand.
The times cover the last proof after table fill. RSS covers the test
process. The two CU columns count verifier instructions only.

| Layout | Last proof | Peak RSS (KiB) | Staged bytes | Writes | Call 1 CU | Call 2 CU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Previous | 47.3 s | 11,565,160 | 206,465 | 58 | 1,134,419 | 1,310,950 |
| Shared | 57.1 s | 11,566,360 | 192,249 | 54 | 1,077,970 | 1,252,647 |
| Shared | 63.3 s | 11,562,900 | 193,369 | 54 | 1,078,698 | 1,258,164 |
| Previous | 49.3 s | 11,566,096 | 205,921 | 58 | 1,132,727 | 1,310,479 |

On average the new plan saved 13,384 staged bytes and 110,548 verifier
CU. Four fewer writes saved 20,000 lamports per batch. The tradeoff on
this shared host was a **24.6% longer last proof**, 60.2 s on average
against 48.3 s. Peak RSS barely changed. The two samples per layout
include variation from machine load and the proof draws.

#### Full settlement costs on LiteSVM

The direct settlement test on dregg-burst-1 used the Rust prover at
`878f6db51` with six Rayon threads and this circuit. It rejected a one-bit
change to the final proof byte, changed public words and altered inner
witnesses. The vault stayed put on failed settlement. The valid batch
settled two inbox entries and the exit paid once.

| Measurement | Direct test | Nine-process network |
| --- | ---: | ---: |
| Proof without statement | 192,129 B | 192,033 B |
| Staged with 312-byte statement | 192,441 B | 192,345 B |
| Writes of at most 3,600 bytes | 54 | 54 |
| Verifier program CU, first call | 1,077,012 | 1,079,567 |
| Verifier program CU, second call | 1,255,174 | 1,255,567 |
| Vault settlement transaction CU | 16,650 | 5,800 |
| All settlement transactions | 60 | 60 |
| Serialized transactions | 206,651 B | 206,547 B |
| Total transaction CU | 2,358,423 | 2,350,520 |
| Transaction fees | 300,000 lamports | 300,000 lamports |

The direct test spent 58.9 s in the last prover after filling the table.
The whole test process peaked at 11,564,716 KiB RSS. See [the Vulkan measurements](last-proof-vulkan.md) for
different circuits and runs.

The network ran `live_multiprocess_custody_batch_settles_with_last_proof`
with the settled inbox and state checks from `c9c411b724`. Its batch had
a deposit, a signed payment and a withdrawal. The two verifier transactions
used 1,080,167 and 1,255,717 CU. The vault program itself used 5,650 CU.
Settlement took 57.15 s from certification through both closes. The 60
transactions count one stage open, 54 writes, two verifier calls, stage
close, vault settlement and receipt close. They exclude the deposit and
exit claim. The fees exclude rent. Shared sibling counts vary with the
draws, so another proof can have a different length.

Both tests used the circuit named
`bee83a163bc153e9e9c87fb33743453a32bb4f0709e3c4b7fa1c0ba325d97491`.

Regenerate `solift/last-proof-custody` with `scripts/emit-all` before
proving. Keep the recorded room, `last_proof.rows`, `wired-18.plan`,
`last_proof.so` and `last_proof.name` together. The row format stays
`LPROWS04`. The name commits to the plan description and the installed
cap. An existing vault that names an earlier circuit needs its matching
artifacts. A different recording can fail as early as the first draw of
stream 1, even if the old cap and old plan agree with each other.

### Why these changes still need a 262,144-row table

On the earlier fee-draw room at `16edd465a8`, before account creation,
sharing reduced the table from 249,489 to 235,748 rows. Running the Rust
`semvm::graph::shrink` passes on that room's distinct inputs and zero
checks, including the opening, left the following nonconstant products.

| Pass | Original exports | Shared exports |
| --- | ---: | ---: |
| Before shrinking | 104,871 | 102,493 |
| Flatten | 104,581 | 102,203 |
| Interpolate and flatten | 100,440 | 98,062 |
| Factor and flatten twice | 91,049 | 88,906 |
| Pair | 85,995 | 83,354 |

Even at one row per product, 83,354 products plus the earlier room's
`27 × 2,100 − 1 = 56,699` transcript rows take 140,053 rows. This
excludes sums, copies, all tree paths, leaf hashes, lanes and alignment.
It rules out a fit by this compilation strategy alone.

For a tree with 29 queries, at most `min(29, 2^d)` internal nodes are
occupied at depth `d`. The maxima can coincide at every depth. The
five-level canopy already meets that worst case. Sharing paths according
to the drawn positions could reduce the average work, but the fixed table
must accommodate the worst case.

### What an outer proof has to check

The burst-7 custody proof has 312 bytes of statement, 169,489 bytes
at fixed offsets, a further 24 for the lane columns, and 36,864 of shared
siblings. The latter are 1,152 digests. Counting only leaves misses most of
the work in `Verifier.queriesF`.

| SHA-256 calls in a direct replay | Count |
|---|---:|
| Leaves of the prover and fixed trees, then of the other four trees | 2 × 55 + 37 + 28 + 22 + 19 = 216 |
| Levels climbed alone | 55 × (15 + 14) + 37 × 14 + 28 × 12 + 22 × 10 + 19 × 8 = 2,821 |
| Levels with a sibling read from the pool | 1,152 |
| Subtotal | 4,189 |

The subtotal excludes hashes joining two nodes in hand and the transcript.
Even at one row per hash, replaying those operations separately exceeds the
4,096 rows of a `k = 12` table. The current rows check Keccak-p and binary
field products. They do not have a one-row SHA-256 operation or a native
product of the verifier's prime-field extension.

The fixed tree alone can account for at most 55 × (27 − 8) × 32 = 33,440
sibling bytes, even if every path were disjoint. Removing that much would
still leave 173,249 bytes. To replace those paths a verifier would have to
bind the ten fixed columns at the very same drawn positions to the
installed circuit. Accepting an arbitrary new commitment from the prover
would lose that binding.

**One-call capacity measurements.** Two synthetic circuits test just the size
and cost of an outer schedule. Both use `sample_lanes(k, 1400)`, with 1,400
gate rows and 387 hashing rows. Neither implements recursive verification.
The plans have no cuts, 20 grinding bits, a fixed cap of depth 8 with five
merged levels, and three rounds with `(k, D, cap, m)` equal to
`(6, 23, 0, 12)`, `(5, 22, 0, 11)` and `(5, 20, 0, 11)`.
Both passed `Plan.sound` by `decide +kernel` in the experiment.

| Table k | Queries by round | Final variables | Proof without 312-byte statement | Prove on three threads | One call in LiteSVM |
|---|---|---:|---:|---:|---:|
| 11 | 31, 20, 16 | 6 | 101,667 B | 7.121 s | 1,253,657 CU |
| 12 | 37, 22, 17 | 7 | 115,748 B | 9.487 s | 1,428,865 CU |

These are measurements of `last-proof-wired prove` and
`on_solana::a_proof_made_elsewhere` on the same burst-7 build. That test
allows a single call to run beyond the transaction budget to report its
cost. The second exceeds 1,400,000 CU. Neither reaches 1,100,000 CU or
82,000 bytes. The two experimental schedules are outside the shipped
program list.

## What is left for the real one

1. **A real batch settled by it, by anybody.** A real batch settled through the node in LiteSVM (66 transactions, above). A
   room's shape directory for the last proof is not in the tree, so nobody can repeat that run from a checkout: the runs' transcript and the step book
   still move, and one test run re-records it. On a cluster it has not run.
2. **What is taken, not proved.** `accepted_verifier`: an accepted last proof is of a binary proof that `binPcsVerifyAt` over `GF(2^192)` accepts,
   query phase included, or the coins fell in a counted case. It takes the last proof's own opening as true of the table (WHIR over a prime field),
   that the program computes the checks, and that the commitment a program holds is that of the rows Lean wrote.
3. **The Rust vault.** Its `last-proof` feature controls the instruction that takes a checked proof. The vault beside a verifier uses receipts.
4. **Fewer rows.** The table is the emitted steps. Each loop the on-chain machine has and the Lean emitter lacks (tables of `eq` by doubling, the links' runs) is rows to save, with its theorem; at the machine's count the steps of a room might fit `2^16` rows (*estimate*).
   The runs' transcript is the largest part of the hashing (1,646 of `large`'s 1,774 calls), so a shorter transcript is rows twice.
5. **The prover.** At `2^28` cells the plan in the tree is 26 s of one core, half of it the first code, and near what the processor can do (`prover-ceiling.md`). The dial below applies: the rates `2^-2`, `2^-4` took 47% of the time
   of the plan's at 41% more units on the run.


### One vault with several custody circuits

Each entry pairs the program that owns the receipt with the circuit name at byte 8. The leaf remains
`Keccak256("SSQVVK01" || program || circuit || vault)`. A singleton stores that leaf. For two through eight
distinct pairs, put the primary pair first and repeat the final leaf to fill eight positions. Each parent is
`Keccak256("SSQVKS03" || left || right)`. The vault stores the root in the existing `v3VkHash` field. The escape pin is separate.

The singleton uses the original 1-byte or 65-byte settlement instruction. With a set, append the leaf index
as a little-endian 64-bit word and three 32-byte siblings, starting at the leaf. At each level a set bit
places the running digest on the right. The rotation, if present, retains its offsets. `Clean.settled_vk` relates
the receipt bytes and the stored pin. `Clean.approved_member` gives membership or two distinct inputs with
equal digests, one in the pinned tree and one reachable from the receipt.

For a private measurement directory, first emit the normal prerequisites and plans with `scripts/emit-all solift/last-proof-custody`.
From the repository root, in a build workspace, run the following for each shape. `custody` is the existing full room.

```sh
root="$PWD/.lb/room-comparison"
(cd panzk/lean && lake build ssq-lastproof-emit)
(cd solana-lift/lean && lake build solana-lift-last-proof)
for shape in micro small custody; do
    cargo run --locked --profile test -p panzk-zkvm --example record_shapes -- "$root" "$shape"
    dir="$root/sem_vm/last_proof/$shape"
    panzk/lean/.lake/build/bin/ssq-lastproof-emit "$dir" custody
    solana-lift/lean/.lake/build/bin/solana-lift-last-proof network "$dir/lastproof.rows" "$dir"
    CUSTODY_ROOM="${shape/custody/large}" CUSTODY_DIR="$dir" cargo test --locked -p solana-squared-runtime \
        --lib one_payment_in_a_custody_room -- --ignored --nocapture
done
```

For a worker, install each optional shape’s `lastproof.rows` as `$LAST_PROOF_ROOM/<shape>/last_proof.rows` and copy the matching `last_proof.name` beside it. Deploy the matching `last_proof.so` under the configured verifier address. The full room keeps its original files at the root of `LAST_PROOF_ROOM`. The worker checks its own manifest after decoding an assignment and again before submitting or retrying it.

The test uses the same signed native deposit, two-leg transaction and exit in every room. It times key setup
and calibration separately. The transport totals cover staging, verification and refund of the checked receipt.
The vault settlement itself is measured by `settlement_requires_an_approved_pair_and_its_path`.

On the five-seat, four-signature custody book, `ssq-lastproof-emit` produced the following sizes for the three rooms. The inner proof is the input to the last proof. It does not go on the wire as-is.

| Room | Program rows | Hash rows | Total including padding and overhead | k | Inner proof bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| micro | 126,827 | 82,836 | 210,878 | 18 | 175,073 |
| small | 130,028 | 85,642 | 216,929 | 18 | 183,625 |
| large | 152,814 | 96,816 | 251,341 | 18 | 208,241 |

All three still use the same size outer table. The VM already omits inactive regions when it builds the trace shape. With this opening and book, even the hashing rows alone put the smallest run above the `k = 15` target.

The eight-pair LiteSVM test used 1,444–1,446 CU to settle an unrotated checked receipt and 1,658 CU with rotation. This covers the vault instruction alone. Altering the index, a sibling, the owner or the circuit caused rejection.

#### One payment on the two-call plan, 2026-12-27

Shrinking the room saved two uploads in this run. It gave no measurable proving advantage.
The micro run activated 19 of 41 regions, used 4,712 arena words and ran 2,171 hash operations.
Full used 29 regions, 21,888 words and 10,551 operations. The last verifier still had 1,590
transcript permutations for runs and 1,044 opening-path nodes in micro, against 1,910 and
1,131 in full. In particular, deleting unused region definitions would not eliminate this work.

| One signed transaction | Micro | Full |
| --- | ---: | ---: |
| Key setup and room calibration (s) | 12.290 | 11.800 |
| Proving (s) | 127.215 | 122.039 |
| Peak process RSS (KiB) | 22,933,396 | 23,017,284 |
| Proof with 312-byte statement (bytes) | 204,929 | 206,753 |
| Serialized transactions (bytes) | 266,068 | 268,412 |
| Transactions through receipt refund | 233 | 235 |
| First verifier call (CU) | 1,134,465 | 1,140,041 |
| Second verifier call (CU) | 1,308,744 | 1,312,552 |
| Total through receipt refund (CU) | 3,024,347 | 3,038,771 |

This is the loader transport before verifier-owned staging. The totals exclude vault settlement.
Each room ran once in a separate process on shared dregg-burst-7 with
`RAYON_NUM_THREADS=3 MALLOC_ARENA_MAX=2` and the test profile. Use `/usr/bin/time -v`
on the compiled test executable to exclude Cargo from the memory measurement. Do not infer
a stable timing difference from one pair of trials. The executable used the burst-1
`deb8d4ee5` build base with the custody book re-emitted, the two-call plan from `b7ac619679`,
the changes in `74c322d28e`, `54bee235e4` and `9f35b1a64e`, and the benchmark and verifier routing
from the work that landed in `5297ed098e`. This test supplies each prover separately. It measures
proof and receipt costs independently of the worker's selection and retry tests.
