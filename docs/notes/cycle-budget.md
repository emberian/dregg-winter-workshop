# Fixed transport for a payment cycle receipt

The [recursive cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs)
running the payment program fits a **334,664-byte frame** at the base adapter
and every successor. The frame is the little-endian eight-byte raw length,
the raw receipt, then zero padding. The raw limit is 334,656 bytes. This is a
sharp reservation over possible draw lists for the three-node payment
fixture, with its two intermediate outputs, 207 + 151 anchor coordinates and
224 carry fields. Recompute the fixed terms for another registration: the
statement tail grows by eight bytes for each state or published word of the
program. The step counter is five words and cannot wrap.

The fixed terms below were measured with a one-word counter. The five-word
counter adds 32 bytes to the first row and to both totals above.

## Fixed terms

| Wire component | Bytes |
|---|---:|
| Tag, count, two states, 582 fields | 23,360 |
| SFP1 tag and four lengths | 40 |
| Packed Keccak proof | 49,776 |
| Five-limb lookup | 6,984 |
| Unified reduction, including five FFT layers | 16,080 |
| Fixed part of the SPO2 opening | 26,016 |
| **Fixed raw bytes** | **122,256** |

SPO2 includes a 48-byte root and one unbatched claim. The opening sends
64 lane values, 21 pairs of sumcheck terms, 12 pairs of fold terms, two
inner roots and 513 final coefficients. Its counts, nonce and empty
canopy marker are included above. The base and step keys need the same
wire dimensions. Their equations may differ.

## Joint maximum

The 27-bit table has 21 word variables. Rate 1/16 adds four bits.
Folding by [6, 3, 3] gives tree heights 19, 16 and 13. Write qᵢ for
the distinct leaves after the corresponding shifts and sᵢ for the
merged siblings. The same 87 draws determine all three sets. In
particular qᵢ₊₁ ≤ qᵢ ≤ 8qᵢ₊₁. Each distinct prior result replaces
one symbol on the next wire. The [PCS serialization](../../dsig-v2/crates/dsig-binfield/src/pcs.rs)
therefore adds

    512 q₀ + 40 (8 q₁ − q₀ + 8 q₂ − q₁) + 48 (s₀ + s₁ + s₂).

Using split depth seven in the [merged sibling bound](merged-frame.md)
gives sᵢ ≤ 128 + (heightᵢ − 8) qᵢ even with repeated draws. Every
coefficient of the qᵢ after substitution is positive. Setting all three
counts to 87 gives sibling counts at most 1,085, 824 and 563, respectively.

A single draw list attains the three maxima simultaneously. Take one
representative in each of the 64 six-bit prefixes. Put another in the
other half of the first 23 prefixes. In the height-19 tree these indices
are `(2*i+j) << 12` with j = 0 for all i and j = 1 for i < 23.
Right shifts of three and six preserve those seven leading bits. All
87 leaves remain distinct at each stage and all subtrees above the
seven-bit cut are occupied. This costs 93,264 bytes of symbols and
118,656 bytes of siblings, hence 211,920 variable bytes. Attainment
describes possible indices, without assuming a particular Fiat–Shamir
transcript generates them.

## Other registrations: measured

The frame above is for a chain over a 27-variable table. A registration
over a 28-variable table (`Size::Wide`, and every tree: a leaf, a Step and
a Join key) has Merkle heights 20, 17 and 14, so the variable part of the
bound above becomes 93,264 + 48 (1,172 + 911 + 650) = 224,448 bytes, 12,528
more. Its fixed terms have not been recomputed, so no sharp frame is stated
for it; the measured receipts are below.

Measured on hbox from the integrator's test build of the tree synced at
07:25 on 2026-12-17, `DSIG_THREADS=4`, one test at a time, with the box at
a load average of 38 to 77 on 24 threads. The times are therefore upper
readings, not a quiet-box measurement; bytes, rows and memory do not depend
on load. Peak memory is of the whole test process.

| Registration | Key | Prove | Verify | Receipt bytes | Peak memory |
|---|---|---:|---:|---:|---:|
| Chain, 27 variables (mixer) | leaf | 1.8 s | 0.07 s mean | 309,848 | 0.72 GB |
| | Step | 4.8 to 5.1 s | | 309,832 to 310,176 | |
| Chain, 28 variables (mixer) | leaf | 5.1 s | 0.12 s mean | 342,384 | 1.23 GB |
| | Step | 9.1 to 10.8 s | | 341,200 to 345,408 | |
| Tree, 28 variables (payments) | leaf | 4.0 s | 0.12 s | 344,696 | 1.43 GB |
| | Step | 8.9 to 10.9 s | 0.17 to 0.18 s | 346,376 to 351,272 | |
| | Join | 21.4 to 22.9 s | 0.21 s | 348,360 to 351,704 | |

The chain rows are `dsig-sheetpan` test `cycle`
(`mixer_cycle_from_constant_leaf` and its `_wide` twin); the tree rows are
`panzk-zkvm` test `cycle_merge`, three payment histories joined into one
receipt that a fresh receiver accepts. A receipt has the same length at
every depth of a tree. A Join verifies two children and folds three times,
and costs a little over twice a Step.

Keccak rows of each key, from `Cycle::hash_rows` (the Merkle-path rows are
reserved for every key of a registration, whether it verifies a child or
not). The tree rows are from the run of 2026-12-17 10:16 on the tree at
`009e5ec7d`, in which a fold's stream is its two answers and its quotient
and a tree has four keys; before that change a tree's Step took 1,441
transcript calls and its Join 3,048. The chain rows were measured before
it and should each have about 210 fewer transcript calls now.

| Registration | Rows | Merkle paths | Transcript calls | Free |
|---|---:|---:|---:|---:|
| Chain, 27 variables, Step (before) | 8,192 | 5,092 | 1,372 | 1,727 |
| Chain, 28 variables, Step (before) | 16,384 | 5,307 | 1,390 | 9,686 |
| Tree, Step | 16,384 | 10,614 | 1,231 | 4,538 |
| Tree, Join and the fourth key | 16,384 | 10,614 | 2,490 | 3,279 |

The times in the first table predate the prover-core seat's work. In that
10:16 run (four threads, load average 12) the payment tree's leaf proved
in 1.6 s, a Step in 2.6 to 4.4 s and a Join in 4.9 s; a receiver decided a
Step in 31 to 47 ms and a Join in 40 ms; receipts were 346,000 to 350,264
bytes and peak memory 1.33 GB.

One opening at 28 variables takes 5,307 rows: 87 draws, each ten leaf
blocks and 51 path nodes. A tree's table has 83,738,624 of its 2^28 bits
free; a 27-variable chain has 43,442,176 of 2^27 free.

Nodes proved without their own opening and opened together
(`Cycle::bundle`, `panzk-zkvm` test `cycle_bundle`): two Steps of the
payment tree are 542,384 bytes with one opening of 364,352 bytes, against
695,392 bytes as two receipts; a receiver decides the bundle in 0.10 s
(run of 2026-12-17 11:58, after the bundle's opening stopped absorbing a
statement of its own).

The fourth key of a tree (kind 3) verifies one opening of both its
children's tables in circuit (`Cycle::join_shared`, `panzk-zkvm` test
`cycle_shared`). Its transcript is 2,292 Keccak rows against the Join
key's 2,490, on the same 10,614 rows reserved for paths (it uses 7,395 of
them). Measured on hbox on 2026-12-17 12:10, four threads, load average
about 50 on 24 threads, so the times are indicative; the whole test
process peaked at 2.62 GB:

| | Shared Join (kind 3) | Verifier Join of the same two children |
|---|---:|---:|
| Children | held in 4.09 s + 4.92 s | closed in 5.60 s + 5.47 s |
| Join | 9.28 s | 6.84 s |
| Total prove | 18.29 s | 17.91 s |
| Receipt bytes | 351,560 | 349,976 |
| Verify | 63 ms | 65 ms |

At two children the shared Join saves the children's openings and pays one
opening of two tables, so the totals are about equal; its purpose is a
node of four children, which an opening per child does not fit.

A tree whose fourth key takes four children (`Cycle::register_tree_with`)
has child slots of one-table size for the third and fourth child: data at
21 variables, paths for the first tree only, fibers at 23. Measured for
the payment tree on hbox on 2026-12-17 (registration only): every key has
124 regions (of 128), link dimensions 32 (of 43) and 26 outer variables (of
31); the paths reserve 11,571 of the 16,384 Keccak rows, leaving 4,813; and
the fourth key's transcript is 4,620 permutation calls:

| Part of the fourth key's transcript | Calls |
|---|---:|
| a child's statement | 91 |
| a child's Keccak argument | 467 |
| a child's lookup | 82 |
| a child's unified argument, at 124 regions | 396 |
| each child, with one call to align | 1,037 |
| the one opening of four tables | 291 |
| four links and three merges | 182 |

It does not register: a key's tape is at most 4,096 calls, the 2^16 stream
words that the fresh point's sixteen transcript powers index. A
seventeenth power lifts that limit, and the rows then fit with about 190 to
spare for the join program's digest blocks and hashes.

## Reproduce

`cargo test --locked -p panzk-zkvm --test cycle_payment -- --nocapture`
issues a base and four payment blocks, frames each receipt at the fixed
length and has a resumed journal decide them. It prints the raw lengths,
which stayed between 324,888 and 326,760 bytes. The test also proves a
candidate block outside the payment relation and a receipt presented under
other requests, and checks that the receiver decides against each.
