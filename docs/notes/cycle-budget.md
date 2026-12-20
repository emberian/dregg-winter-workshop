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
not). The tree rows are from the run of 2026-12-17 14:39 on the tree at
`9c8bad42d` (payment trees, test `cycle_merge` and `cycle_shared`): a
fold's stream is its two answers and its quotient, a tree has four keys,
and a child's statement and prior claims enter its transcript once. The
chain rows were measured before both changes and should each have about
320 fewer transcript calls now.

| Registration | Rows | Merkle paths | Transcript calls | Free |
|---|---:|---:|---:|---:|
| Chain, 27 variables, Step (before) | 8,192 | 5,092 | 1,372 | 1,727 |
| Chain, 28 variables, Step (before) | 16,384 | 5,307 | 1,390 | 9,686 |
| Tree of two, Step | 16,384 | 10,614 | 1,125 | 4,644 |
| Tree of two, Join | 16,384 | 10,614 | 2,278 | 3,491 |
| Tree of two, the fourth key | 16,384 | 10,614 | 2,080 | 3,689 |
| Tree of four, Step | 16,384 | 11,571 | 1,175 | 3,637 |
| Tree of four, Join | 16,384 | 11,571 | 2,378 | 2,434 |
| Tree of four, the fourth key | 16,384 | 11,571 | 4,184 | 626 |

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
`cycle_shared`). Its transcript is 2,080 Keccak rows against the Join
key's 2,278 and a Step's 1,125, on the same 10,614 rows reserved for paths
(it uses 7,395 of them). These counts are after `9c8bad42d`: a child's
statement and its four prior claims enter its transcript once, which took
109 calls per child off every recursive key (a Step had 1,234, a Join
2,496, the fourth key 2,298). Measured on hbox on 2026-12-17 14:43 in a
quiet window, four threads, load average 9 to 10 on 24 threads; the whole
test process peaked at 2.73 GB:

| | Shared Join (kind 3) | Verifier Join of the same two children |
|---|---:|---:|
| Children | held in 1.59 s + 1.57 s | closed in 2.91 s + 1.89 s |
| Join | 3.71 s | 2.44 s |
| Receipt bytes | 347,664 | 351,632 |
| Verify | 23 ms | 24 ms |

The first closed child includes the process's first proof. At two children
the shared Join saves the children's openings and pays one opening of two
tables, so the totals are about equal; its purpose is a node of four
children, which an opening per child does not fit.

A tree whose fourth key takes four children (`Cycle::register_tree_with`)
has child slots of one-table size for the third and fourth child: data at
21 variables, paths for the first tree only, fibers at 23. For the payment
tree every key has 124 regions (of 128), link dimensions 32 (of 43) and 26
outer variables (of 31); 2,453,504 of the table's 2^28 bits are free
(87,408,640 in a tree of two); the paths reserve 11,571 of the 16,384
Keccak rows, leaving 4,813; a Step's transcript is 1,175 permutation
calls, a Join's 2,378 and the fourth key's 4,184:

| Part of the fourth key's transcript | Calls |
|---|---:|
| a child's statement | 91 |
| a child's Keccak argument | 467 |
| a child's lookup | 82 |
| a child's unified argument, at 124 regions | 287 |
| each child, with one call to align | 928 |
| the one opening of four tables | 291 |
| four links and three merges | 182 |

That tape is past the 4,096 calls that sixteen binary powers of the
transcript coordinate index, so the fresh claims of this registration
carry seventeen (`Cycle::transcript_powers`; the number is registration
data, sized from the longest tape, `a80663b16`). The fourth key has 626
Keccak rows left for the join program's digest blocks and hashes over its
three applications, a Step key 3,637.

Four held Steps joined in one node, beside the same four Steps closed and
joined by three verifier Joins of the same registration (`cycle_shared`
test `four_held_payment_nodes_join_under_one_opening`; hbox, 2026-12-17
14:41, quiet window, four threads, load average 10 on 24 threads;
registration 1.87 s; the whole test process peaked at 4.70 GB):

| | One shared Join of four | Three verifier Joins |
|---|---:|---:|
| Children | held in 1.64, 1.66, 1.83, 1.81 s | closed in 2.33, 2.20, 2.18, 2.08 s |
| Joins | 5.36 s | 2.61 + 2.98 + 2.79 s |
| Total prove | 12.30 s | 17.17 s |
| Nodes | 1 | 3 |
| Receipt bytes | 352,400 | 354,408 |
| Verify | 35 ms | 26 ms |

In the tree of two, the same four Steps closed and joined by three verifier
Joins take about 4 x 1.9 s + 3 x 2.4 s = 14.9 s from the rows above (not
run as one test), so the node of four is about a sixth less proving than
the fastest alternative, in one node instead of three; a receiver pays
about 10 ms more for the longer tape. What a tree of four costs is room:
its table is nearly full, so its programs must be small.

## Reproduce

`cargo test --locked -p panzk-zkvm --test cycle_payment -- --nocapture`
issues a base and four payment blocks, frames each receipt at the fixed
length and has a resumed journal decide them. It prints the raw lengths,
which stayed between 324,888 and 326,760 bytes. The test also proves a
candidate block outside the payment relation and a receipt presented under
other requests, and checks that the receiver decides against each.
