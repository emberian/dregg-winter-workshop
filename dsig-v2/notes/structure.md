# The structure of `sem_vm`, and what closes its recursion fixed point

2026-12-12, lane `lane-structure`. A design, with the measurements it rests on. Code at
`ea1652e6`. Nothing in the tree was changed for it: the measurements were taken on a copy with
`dsig-v2/notes/structure/measure.patch` applied (hbox, i9-12900, 8 threads, release,
`-C target-cpu=native`, `--features dsig-field/opcount`, one run each; operation counts are
deterministic, and an `opcount` build is not a timing). Raw output:
`dsig-v2/notes/structure/measure-1-vp.txt`, `gather-1.txt`.

Tags: **[M]** measured, **[C]** counted from code or from a proof's shape, **[E]** estimated (the
assumption is stated). `vp_cNN` is the program that verifies one `BinPcs` opening of a
`2^NN`-bit table (`SemVmQueryPhase.vpBook`, `ports.md` 12 to 16).

## 0. What I found

1. **The opening is the small part of verifying the verifier program's proof.** At `vp_c22` the
   proof's verifier does 1,747,737 `GF(2^320)` products and 73,546 permutations; the opening
   inside it is 17,889 products (plus 54,301 by constants) and 4,832 permutations: 1% and 6.6%
   [M]. The rest has three sources, all structural:
   * **ports**: the arena link is 65.9% of the proof's bytes, 58.8% of the products and 24.6% of
     the permutations. Each of the program's 2,021 arena ports costs 14 field elements (560 B) in
     the proof, 508 products and 9 permutations to verify [M];
   * **the program's description**: 41,567 permutations (56.5%) hash the book: the statement
     absorbs its 1.9 MB, and the region and field coprocessors each hash their systems again
     when they are constructed [M; C for where];
   * **public matrices evaluated by the verifier**: the regions' constraint rows at a point are
     295,703 products for 49,395 terms, the field systems' 52,339, the claim batch's tiling
     weights 147,747 for 120 claims [M].
2. **A third of the committed table is zeros the layout commits** (section 1.4): of 141.9M
   bits at `vp_c22`, 28.8M are the gap between a lane's body and its aligned slot block and at
   least 16.5M are slot tails and unused slots [M, C]. Another fifth is the arena as a
   blackboard: cells, pointer words, and each port's address and value words. The protocol's own
   work (2,679 permutations, 19,287 products) is 22M bits at the unit costs of a chain: the
   table is 6.4 times that floor.
3. **Idea 1 is right about the claim and wrong about the table.** A region with one lane already
   is "`k` rows of gates wired by a public table": its constraint rows name their operands by
   public index, and its proof is `O(log k)` bytes. What grows with the program is not rows but
   (a) ports, which send per-port values, (b) the verifier's evaluation of every public matrix,
   which a recursive verifier must carry instead of compute, and (c) the number of tables and
   link hosts, each of which costs its own chain of sum-check rounds at 3 to 4 permutations a
   round. (c) is the real case for few generic tables: `vp_c22`'s proof has about 2,560 rounds
   [C]; one or two tables with one public wiring would have about 500 [E].
4. **Ports as rows** (the port index a variable of the link's sum-check, the port list a public
   gather) removes (a). Measured with the link as it is, on the same reads laid out as rows
   (section 4.1): 608 ports of one lane, proof 296,748 B to 6,188 B, verifier 280,323 products
   to 2,452, 4,310 permutations to 183; 21 ports of 1,024 lanes, 16,588 B to 7,388 B. The prover
   pays 1.1 to 1.6 times on hosts of many lanes [M].
5. **The fixed point** (section 2) [E]: with ports as rows, the book bound by a digest and
   public matrices carried, the model closes at about `2^31` on today's layout; cutting the
   committed zeros and replacing the arena by static reads brings it to `2^29`; a verifier of few
   tables with lean transcript framing to `2^27` or `2^28`, against a floor of `2^26` to `2^27`.
   None of this needs idea 3. Idea 2 is the smallest lever here (15% of the table) until the
   other two are taken.
6. **A verifier circuit or a verifier book** (section 5): the circuit is the better end state,
   and it is the same Lean code. I would build first what both need (ports as rows, static keyed
   reads, carried claims), measure, and then collapse the book's regions.

## 1. Where the bytes, the operations and the bits go (idea 5)

`query_phase_measure` on the committed books `vp_c13`, `vp_c17`, `vp_c22`, with a trace of the
verifier's operations per coprocessor run and prints of each proof part, each port list and each
lane's words by class (`measure.patch`).

### 1.1 Proof bytes [M]

| part | `vp_c13` | `vp_c17` | `vp_c22` |
|---|---|---|---|
| whole proof | 1,012,781 | 1,431,585 | 1,815,893 |
| arena link | 597,428 (59.0%) | 863,588 (60.3%) | 1,197,468 (65.9%) |
| opening (claim batch and `BinPcs`) | 190,546 | 278,284 | 318,272 (17.5%) |
| permutations in place (GKR 48.8 KB, port word values 42 KB at c22) | 71,926 | 107,158 | 106,438 |
| adjacent link | 46,680 | 57,672 | 62,872 |
| calls with carried inputs (7 or 8 links) | 46,012 | 57,528 | 60,728 |
| field coprocessors (9 or 10) | 22,228 | 25,800 | 28,040 |
| regions | 21,544 | 24,712 | 25,312 |
| call link, entry, wiring, shape | 16,294 | 16,712 | 16,632 |

The arena link's bytes are its ports: at c22 its 16 hosts carry 29,867 elements, of which `en`,
three coordinates, five chunk values and five mirror values per port are 28,294 (2,021 ports
times 14). The claims
lane alone (608 ports, 2 lanes) is 8,593 elements.

### 1.2 The verifier's operations, `vp_c22` [M]

| phase | `GF(2^320)` products | permutations |
|---|---|---|
| statement binding (1,914,844 B) | 0 | 14,101 |
| other hashing outside the runs (the coprocessors' system digests) | 0 | 27,466 |
| entry | 1,037 | 75 |
| regions (`RaggedSimdWordAndCo`, 15 regions) | 295,703 | 883 |
| field coprocessors (10) | 52,339 | 1,080 |
| arena link (16 hosts, 2,021 ports) | 1,027,312 | 18,093 |
| call link | 6,338 | 416 |
| calls with carried inputs (8 links) | 35,358 | 1,801 |
| adjacent link (13 hosts) | 45,419 | 1,618 |
| permutations in place (21 ports) | 114,889 | 1,953 |
| wiring | 3,706 | 42 |
| claim batch (120 claims) | 147,747 | 1,186 |
| `pcs::verify` | 17,889 (+54,301 by constants) | 4,832 |
| **total** | **1,747,737** | **73,546** |

`vp_c13`: 1,017,063 and 41,548; `vp_c17`: 1,387,115 and 54,949. Verify time 25, 32 and 60 ms in
this build. For comparison `tree 13` (`recursion.md` 1.2): 40,104 and 8,292, of which the opening
23,600 and about 7,100: there the opening dominates, here it does not, because this program has
15 regions, 49,395 constraint terms, 2,021 arena ports and 39 link hosts.

**A sum-check round costs 3 to 4 permutations** [M]: the regions' 273 rounds take 883, the field
coprocessors' 274 take 1,080 (an absorb with its label and length, then a squeeze). `vp_c22`'s
proof has about 2,560 rounds [C from its shape: regions 273, fields 274, arena link 562, calls
about 550, adjacent 383, permutations about 450, batch and opening 68], so about 9,000 of its
permutations are rounds [E], more than the opening's Merkle paths.

### 1.3 Ports [M]

Arena ports per region at c22: claims 608, sumcheck end 253, `frobCoeffs` 232, codeword chains
192 and 164, entry 137, `W` 103, final evaluation 75, `sigma` 71, leaves 59 and 51, transcript
28, climbs 21 each, queries 6. In one honest run the addresses of 973 are the same in every lane
and 686 are affine in the lane index; of the other 362, the transcript's 28 are named by the
lane's row of its public table, the climbs' 24, the second leaves' 32 and the queries' 3 are
data-dependent as far as I read (`ports.md` 13, 14), and I did not classify the first codeword chain's 160,
`W`'s 51 and `sigma`'s 64. Weighted by lanes there are 97,435 port instances, 25,231 of them
(26%) data-dependent. So at least 82% of the ports are reads at an address the program fixes,
proved through a committed one-hot pointer.

### 1.4 Committed bits, `vp_c22` [M unless tagged]

141,944,064 data bits in a `2^28` table. The regions' lanes are 2,040,072 words (130.6M bits):

| class of word | words (lane-weighted) | bits | share of the regions |
|---|---|---|---|
| slot blocks (`2^slotVars` slots of 8 words; 3 of 8 are tail zeros) | 687,872 | 44.0M | 33.7% |
| in the body, no row defines it (the gap up to the aligned slot block) | 449,565 | 28.8M | 22.0% |
| port and record words | 524,553 | 33.6M | 25.7% |
| output of an AND row | 185,160 | 11.9M | 9.1% |
| a materialized linear form | 156,215 | 10.0M | 7.7% |
| advice (oracles, scans) | 36,707 | 2.3M | 1.8% |

The rest of the table: the arena 4.3M bits, the pointer segments 6.2M [C], the entry and the
padding instances. Three readings:

* **Zeros.** `SP.regionC` puts the slot block at the first multiple of its own size past the
  body, and `build_plain_layout` gives the lane one word axis live up to `word_count`, so the gap
  and the whole block are committed: a `W` lane is 4,096 words, of which 441 body words are
  used and 2,048 are a 256-slot block. The gap is 28.8M bits [M]; the slot tails alone are 3/8 of the blocks, 16.5M [C], and
  unused slots add to it. At least 32% of the table.
* **The arena as a blackboard.** Cells (4.3M), pointer words (6.2M), and in the lanes each
  port's address and two value words (up to 18.7M [C, upper bound]; the port class less the
  permutation states' 8.3M and the records' about 3.2M leaves about 20M). About a fifth.
* **Row interiors** (AND outputs and materialized forms) are 21.9M bits, 15% of the table, with
  AND depth 3 to 76 by region (transcript 21, claims 66, `frobCoeffs` 76).

Per unit of protocol work: a transcript lane is 911 words (58 kbit a permutation, against 4,545
bits for a permutation in a chain, `ports.md` 10), a climb lane 218 words (14 kbit a node), a
first-stage leaf lane 2,048 words for 36 products and 2 permutations, a `W` lane 4,096 words for
about 80 products.

## 2. The fixed-point condition

A proof `π` of a program `P` on a `2^n`-bit table costs its verifier

    H(π) = H_open(n) + H_desc(P) + c_r · R(P) + bytes(P) / 136
    M(π) = M_open(n) + M_pub(P) + M_port(P) + M_r · R(P)

permutations and products: the opening; hashing the description of `P`; `R(P)` sum-check rounds
(`c_r` = 3 to 4 [M]); the proof's other bytes; the public matrices of `P` evaluated at a point
(constraint rows, wiring, tables, tiling weights, Keccak's linear layer); and per-port work. A
verifier program `V` commits

    T(V) = ω · (b_H · H + b_M · M + |π|)        b_H = 4,545, b_M = 512 bits [M, C]

with `ω` the factor of its layout over the floor. **The fixed point is the least `n` with
`T(V) ≤ 2^n` when `π` is a proof of `V` itself on `2^n` bits.** It exists only if `H` and `M`
of `V`'s own proof do not grow with what `V` computes, that is if `H_desc`, `M_pub` and `M_port`
are taken out and `R` is a constant.

**The opening's floor** (the coordinator's arithmetic, which I checked): at `2^27`, 4,416
permutations and 26,707 products (`recursion.md` 1.2) are 20.1M + 13.7M = 33.7M bits, `2^25.0`,
plus the opening's bytes once (about 3M bits). Today `vp_c22` is at `ω = 6.4` for the opening
alone. **The whole verifier's floor is higher**, because the rest of a proof's verifier is the
larger part even after everything public is carried: `R` rounds at `c_r` permutations.

| step | what changes | `H` of `V`'s proof | `M` | `ω` | fixed point [E] |
|---|---|---|---|---|---|
| today | | 73.5k, and it grows with `V` | 1.75M | 6.4 | none: each level is larger |
| S1 | book digest; ports as rows; public matrices carried | 5.3k + 12k | 30k + 150k | 6.4 | `2^31` |
| S2 | S1, the committed zeros cut | same | same | 4.1 to 4.4 | `2^30` |
| S3 | S2, static reads instead of the arena | same | same | 2.7 to 3.0 | `2^29` (98% full at 3.0) |
| S4 | S3, a round costs one permutation (framing), fewer claims in the batch | 5.3k + 3k | 30k + 80k | 2.7 to 3.0 | `2^29` (it just misses `2^28`) |
| S5 | S4, a verifier of few tables (`R` about 500), interiors not committed or framed away | 5.3k + 1.8k | 30k + 20k | 1.7 to 2.0 | `2^27` |
| floor | S5 at `ω = 1` | | | 1 | `2^26` |

Every row below "today" is an estimate: `H_open`, `M_open` at `2^28` from `recursion.md` 1.2 and
1.3; `ω` from section 1.4's classes on the opening's program, assumed to hold for the whole
verifier's; the rest from section 1.2 with the parts each step removes (S1 keeps the rounds, about
2,560 at 3.3 permutations, and for products the rounds, the links' row sides at the measured
2.9k a host, the claim batch at a third and the Keccak GKR's verifier with its linear layer
carried, which is `recursion.md`'s unmeasured 5k). The first measurement that can refute the
table is S1's own: after ports as rows, `vp_c22`'s proof should verify in about 0.83M products
and 59k permutations and be about 0.7 MB; after the digest, 17k permutations. Time at the fixed
point: `vp_c22` proves in 2.4 s on a `2^28` table today (the coordinator's figure); I expect 2 to
4 s a step at `2^28` and about 10 s at `2^30`, not measured.

## 3. One mechanism

Every check of this machine is a public sparse matrix applied to the committed table: the
constraint rows of a region (operands named by public word index and shift), the wiring, a
static link (which row a port reads), a public table, and the list saying which words of a lane
are a port. Each ends in two things: values the prover sends, and the matrix's multilinear
extension at a random point, which the verifier computes in time proportional to its non-zeros.
A lookup is the one case where the matrix is data: the pointer is committed.

The spreadsheet picture says the same from the other side (a formula's references are relative,
absolute or cross-sheet: public; a lookup is the data-dependent one), and it is right as far as
it goes. What this picture predicts that it does not:

* a check whose proof carries one value per non-zero has not put that index under its
  sum-check (the ports: section 4.1);
* the verifier's cost is the non-zeros of the program plus the number of matrices times
  `log`, so a recursive verifier must carry every matrix claim, and a program of many small
  tables is dearer to verify than one of few large ones (section 1.2);
* a table whose rows have no free inputs needs no keys (section 4.2), and public wiring that is
  acyclic by inspection needs no fuel (section 5).

## 4. The ideas

### 4.1 Idea 1: a third shape for straight-line code

**Verdict.** Not a new table. Three constructs, in this order.

**(a) Ports as rows.** A host of `2^m` lanes with `P` ports is a virtual host of `P · 2^m` rows
with one port: row `(p, u)` holds lane `u`'s words at port `p`'s indices. Run the link's row
side over `(p, u)` (the weights `mu_p` become `eq(tau_pi, p)`, the `P d` mirror weights `d`).
It ends at `(pi*, rho)` with `1 + C + 2 d` values instead of `P (1 + C + 2 d)`. The pointer
segment is already indexed by `(port, lane)`, so its claims are point claims; the host's are
*gathered*: `en~(pi*, rho) = sum_p eq(pi*, p) Host~(e_p, rho)`, one linear claim on the host
whose weights are the public port list, which the existing word batch takes as a sparse weight.
The same change applies to the adjacent and static links (values per column and port) and to the
permutations in place (25 values per port and boundary).

*Experiment* (`structure/gather_bench.rs`: the same random reads of a `2^15`-cell arena proved by
`PointerLinkCo` as it is, once as `P` ports and once as rows with one port; the gathered columns
are a committed segment here, so the gather's own weight is not in the second line) [M]:

| ports × lanes | proof B | verifier products | verifier permutations | prover products |
|---|---|---|---|---|
| 608 × 1 | 296,748 → 6,188 | 280,323 → 2,452 | 4,310 → 183 | 1.78M → 0.24M |
| 232 × 1 | 115,948 → 5,708 | 96,834 → 2,252 | 1,748 → 173 | 0.56M → 0.13M |
| 192 × 64 | 98,188 → 7,148 | 81,034 → 2,852 | 1,506 → 202 | 2.23M → 2.49M |
| 103 × 128 | 55,548 → 7,148 | 42,112 → 2,852 | 902 → 202 | 2.11M → 2.50M |
| 59 × 256 | 34,508 → 7,148 | 23,752 → 2,852 | 601 → 202 | 2.26M → 2.53M |
| 21 × 1,024 | 16,588 → 7,388 | 9,632 → 2,952 | 348 → 206 | 3.05M → 4.83M |

The prover's extra is the ports padded to a power of two (21 to 32) and a few more rounds of
degree `d + 2`. The gather's weight costs the verifier one product per port coordinate and an
`eq` table over the lane's words [C], about 60k products over `vp_c22`'s 16 hosts [E] against
the link's 1,027k; in a recursive verifier it is a carried claim.
*Soundness*: the defect identity is the present one at `P = 1`, `m + log P` row variables
(`PortChecks.static_link_rejects`, `Dsig.Piop.PointerLinkSound`): the term `P / |S|` becomes
`log P / |S|` and the row sum-check has `log P` more rounds. New in Lean: the gather identity (a
block statement of `PortChecks.mle_blocks`' kind) and the instances. No parameter changes.
*Invalidates*: every `sem_vm` proof's bytes (`PointerLinkCo` has no other user; the hiding link
is separate).

*Built* (2026-12-12, `pointer-link.md` section 10). One thing differs from the sketch above: a
row of no port holds the zero word, not a pointer, because the tiled layout commits nothing
there; the mirror check reads such a row against zero and weights the target's `pi` term by the
rows that are ports. Measured at `vp_c22` against section 2's prediction (0.83M products, 59k
permutations, 0.7 MB): 855,038 products, 50,079 permutations, 710,299 B [M]. The prover: 1,618 →
1,491 ms (median of 5, hbox, 8 threads), with 5.9% more field products [M]; the 1.1 to 1.6 times
of the experiment above did not appear, since a row sum-check over a few long tables is faster
than one over many short ones.

**(b) Static reads.** A read whose address the program fixes should not be a lookup: no pointer
word, no one-hot check. With (a) in place this is the static link with a per-port public
position, gathered the same way; its meaning is a read whose key the link pins (section 4.2).

**(c) Carried claims.** The verifier's evaluations of public matrices (`eval_step_weight` of the
regions and field systems, the gather and wiring weights, a public table's `Y`, the tiling
weights, Keccak's linear layer) become claims `(matrix, point, value)` that a proof's statement
lists and a decider evaluates; a native verifier is the core plus the decider, at today's cost; a
verifier inside a program runs the core and folds the child's claims on each matrix with its own
by one sum-check (`claim_batch_sound`'s shape, no proximity). This is `recursion.md` stage 4 and
ZoltraaK's `MatrixPair` (`~/dev/zoltraak/src/verifier/accumulation.rs`; their paper states no
soundness for it). Binius64, whose constraint model is ours, has the same gap and leaves it open:
"the verifier reads the circuit description" (blueprint 4.7.2, 1.1).

**The literal third shape** (operands copied into rows of one generic gate) is an interpreter:
it commits about three slots a product where a compiled lane commits one, and gives the verifier
nothing that carrying does not. Its true advantage is section 1.2's: few tables, so few rounds.
That advantage is had without the copies by few compiled tables (section 5).

### 4.2 Idea 4: rows have keys

The machine's fact is `StaticFact`: an enabled read holds the record of *some valid lane* at the
row. Position names the lane you mean only when the row has no free inputs or the reader fixes
them. Three cases, and what the language should do in each:

* **The arena and public tables**: the address is the key and the link checks key = position
  (`TableFact`; a static arena read is the same with the arena as the table). Always sound to
  mean.
* **A lane read with its inputs**: `SOp.look` takes the inputs the reader intends
  (`arg0, arg1, carry`) and the compiler pins the read record's input words to them, so the
  reply is the output of a run on exactly those inputs: a call that costs nothing. A read
  without a key is no longer expressible, and the forgery of `ports.md` 13 cannot be written.
* **A row of a chain read by position** (a challenge of the transcript, by lanes that do not
  hold the sponge): sound when row 0's inputs are keyed by a pinned lane and the chain reaches
  the row, because each later row is determined by its predecessor's adjacent call. The second
  condition is a property of the program. The machine can make it one of the table instead: a
  region declared a single chain, with the check "an enabled row past the first is the adjacent
  callee of the row before it" (one more shift check of degree 2). Then position is a key of
  the table and only the head needs one.

Lean: `Query.look` carries the inputs, `callRec` gives the record on them, and `book_sound_ports`
gains the single-chain fact with a tooth (a second chain in the table). The cheapest experiment
that could show the second case wrong is that forgery rerun against a keyed read; it is the
first test of the construct.

In a verifier circuit (section 5) the question does not arise: every row's inputs are wired.

### 4.3 Idea 2: commit only what crosses a port

What could leave the commitment is what an explicit row determines: 21.9M bits at `vp_c22`, 15%
of the table and 28% of its live words (section 1.4). Scan words (carries, comparisons) are
implicit and stay committed, as Ceno's advice does (2024/387, section 2.4: asserted, no
measurements). The price is one sum-check per AND layer and region: depth 3 to 7 for the hashing
regions, 21 for the transcript, 66 and 76 for two single lanes, so several hundred more rounds
at 3 to 4 permutations each on a proof that already has 2,560. For this program it is the
smallest lever and it raises the term that section 2 says to lower. It becomes the next lever
once the zeros and the arena are gone (then interiors are 37% of what is left), and it is best
where the layers are wide and shallow (the transcript's masking and shifting, which a
word-aligned framing would remove outright). I would not build it before S3 is measured. The
Lean lead (arXiv 2610.05335) is Isabelle/HOL, interactive soundness only, gates linear, product
and cube: a statement to imitate, not to import.

### 4.4 Idea 3: the row as the codeword

One codeword per lane makes a query a column across the lanes: at `2^10` lanes and 100 queries,
0.8 MB of leaves, and a verifier linear in the lanes. The version that works is `tiling.md`
2.3 (a): `2^k` row blocks with `k` the first fold (Flock's interleaved first code, 2026/1329,
Johnson radius with an out-of-domain sample, soundness "sketched"; ReedWeave, 2026/2147, needs
odd characteristic and does not apply). It saves the prover's commit (0.35 to 0.73 of it by
`tiling.md`'s proxy) and leaves the in-circuit verifier where it is: the same tree height, a
combination of `L` leaf symbols per query in place of `f0` fold rounds. It moves `ω` only
through the final power of two. **The fixed point does not need it**; it stays a prover-side
proposal for ember, with `tiling.md`'s costs.

### 4.5 The committed zeros (new)

Section 1.4's first reading. Two fixes, both in the layout: give a lane's word axis its live
ranges (the body's used words and `8 · nslot` slot words) instead of one prefix, which costs
pieces, and so claim batch work, per region; or, for lanes that are exactly a body block and a
slot block, two axes cut at the larger extent, which the present tiling already expresses. At
`vp_c22` the first removes at least 45M of 142M bits and puts the table at `2^27`. It changes the
bytes of every proof of a book with field rows. A layout change, not a commitment change, but
it moves bytes: ember's call (section 7).

### 4.6 The description

A verifier that hashes 1.9 MB of statement and then the same systems twice more pays 41,567
permutations before it checks anything. The statement should absorb a digest of the book
(computed once, pinned by a recursive verifier as its key), and the coprocessors' digests should
be that one. This changes what the transcript absorbs: ember's call.

### 4.7 Hosting an emitted word circuit, and 32-bit code

The first real program for the machine (the per-exchange check of a notarized response,
`docs/sealed-runs/DESIGN.md` 6) needs ChaCha20 and SHA-256, whose Lean-emitted word circuits
exist with their theorems (`PanZk.ZkTls.ChaChaPolyEmit`), and the production step relations
(`panzk/docs/ZKVM_CONVERGENCE.md`) are emitted `WordCircuit`s too. Two ways in: a region hosts an
emitted circuit as a block of its rows, or the language gets a packed `add32` and the circuits
are written again in `SP`.

**Choice: host the circuit** (`SOp.block c ins`). Reasons:

* the emitted ChaCha20 block is already at one row per packed pair of additions: 168 AND rows
  and 182 words [C, `DESIGN.md` 5.1], which is 80 quarter rounds of 4 additions on two packed
  lanes (160) and 16 final additions (8). Writing it again with `add32` saves no bits and drops
  its soundness theorems;
* it is the same adapter the step relations need, and they should not be written twice;
* the machine does not change. A block is more rows of the region's own constraint system: no
  coprocessor, no link, no new proof part, and no codec change if the compiler inlines the rows.

**Construction.** `SOp.block (c : WordCircuit) (ins : List Nat)` gives `c.outputWords` values.
The compiler maps the circuit's input words to its arguments' words, its other words to fresh
words of the lane, appends the renamed AND rows, and passes `c.mulRows` to the integer multiplier
as `SOp.mul` does. *Meaning*: a query `Query.block c ins` whose reply `ReplyOk` holds to the
circuit's own relation (some assignment satisfies `c` with these inputs and these outputs), as
a hash's reply is held to the sponge's. `compile_refines` logs it, and `book_sound` needs no new
hypothesis: the reply is good because the lane's rows contain the circuit. The gadget's theorem
(`chacha20_enc_block` computes the block function) then applies wherever a program's meaning is
stated. *Teeth*: a lane holding a known-answer block satisfies its rows; one output word changed
does not; and each hosted circuit is shown satisfiable on every input, so a region with a block
can always run.

**What it needs.** (i) `WordCircuit.Sat` under a renaming of words, the lemma
`ZKVM_CONVERGENCE.md` 3a already asks for. (ii) One shift operation: `ChaChaPolyEmit` has its own
`ExtShiftOp`, `WordLin` and `WordAndRow`, equal to `WordCompile`'s but for `laneRot32` (tag 8,
which Rust's `ShiftOp` has). Merge it into `WordCompile.ShiftOp` and delete the twins (V2-10 of
the same document); that is the "lane rotation the compiler lacks". (iii) The executor's staged
solver must solve the block's rows from its inputs; the older crate fills ChaCha20's witness
with a native function (`fill_chacha20_witness`), so whether the solver handles the packed
additions' carry words is the first thing to check. About 400 to 600 lines of Lean besides the
merge [E]; no protocol change.

**What it costs in the table.** A ChaCha20 block region is 182 block words [C] and about 20 of
record and carried state [E]: 13 kbit a 64-byte block when the lane's live words are committed,
210M bits a mebibyte (the sealed-runs note's `2^28` is the same lanes padded to 256 words). As a
table it is the regions coprocessor's best case: one constraint system, one lane per block. Its
16 output words do not fit a record that returns one word: they reach a reader as the next
lane's carried inputs or through the arena. A record with several return words is the fix, and
section 5's Merkle lookup needs it as well; it belongs with the keyed reads.

**`add32` in the language** is small if wanted later for new 32-bit code: one row and one word
per packed pair, the 64-bit `add64Row` with the carry cut at bit 32, and its simulation lemma,
about 150 lines [E]. It is not the way to get ChaCha20 or SHA-256.

**Poly1305 is not helped by either.** Its step is 29 words and one 130-bit product; on the old
path the product is 8,192 committed bits and Poly1305 is 78% of a record proof's bits
(`DESIGN.md` 5.1, 5.2). Hosted, the product goes to `IntMulCo` through `mulRows` (its slot takes
130-bit operands, `bundle.rs` `INTMUL_OFF_B = 130`). What a product costs there in the
transparent mode I have not measured, and it is the number that sizes the record check. Integer
multiplication is the one place in that program where not committing the interior (idea 2) could
matter more than anything in section 4.3.

## 5. A verifier book or a verifier circuit; recursion as a port

A verifier has no data-dependent control but one thing: which Merkle nodes are shared, since the
opening deduplicates queries and merges paths. Everything else (the transcript, the folds, the
field checks, the replay of each coprocessor at a fixed shape) is straight-line.

**The circuit**: a few tables of rows (one per repeated piece: transcript step, leaf and fold,
Merkle node, and one lane for the field checks), wired by public static links, inputs wired from
a committed stream, no records, fuel, status, calls or arena. In this machine that is not a new
kind of object: it is regions compiled by `SemReg.compile` from the same `SP` code, with only
static, table and in-place ports. What it gains over today's book:

* rounds: about 500 against 2,560, so about 1.8k permutations and 20k products in the rest of
  its proof's verifier against 12k and 150k after S1 [E]: this is the difference between `2^29`
  and `2^27` in section 2;
* no pinning question, and no derivation by fuel: the wiring is public and can be checked
  acyclic when the book is built;
* acceptance is satisfiability, so no trap paths to prove.

What it does not gain is bits: records, enables and the adjacent ports' copies are 3 to 5% of
`vp_c22`'s table [E from section 1.4]. The bits were the arena and the zeros, which a book can shed too.

**The Merkle multi-opening** is the one join that is data. Three ways: keep it a lookup (a node
calls its children: calls and fuel are exactly right for it, and the record needs a wide return
instead of the arena); verify fixed full paths (5,253 nodes for 2,980 at `2^27`, `ports.md` 14,
at about 5.5 kbit a node [E] against today's 14: fewer bits, 1.76 times the node permutations); or change
the opening's format for recursion-bound proofs. The last is ember's.

**Recursion as a port.** `exec_lookup_derives` takes any `Runs`. A call answered by a proof is
`Runs r calls ∨ (Certified r ∧ calls = [])`: one more port kind in `book_sound_ports`, whose
link is a verification, done by the circuit above on the same table or deferred as a carried
claim like any other. Values cross by content (a digest, as `ArenaHashPtr` does), since a
child's pointers mean nothing to its parent.

**The Lean.** `BinPcsVerify.verify` and the 51 cases are the yardstick either way: the circuit
must be satisfiable exactly on the cases the model accepts. The missing statements are the same
(each compiled piece computes the model's function), and easier for pieces with no oracle but
the stream. Composition is by induction along public wiring instead of `Derives`. The knowledge
soundness of the verified protocol stays the hypothesis it is today (`recursion.md` 5, 6).

**What survives of the verifier program**: every straight-line body (`foldSP`, the sponge and
node hashes, the codeword layers, the field checks, the transcript's templates and its public
table), the plans, the test harness and its 51 verdicts, `verify_ok_iff`. What goes: the entry's
calls, the chains' records, the arena layout of advice, `readCells`, and the queue if the Merkle
join changes (`qrun_iff_rootFromOpening` then goes with it).

**Position.** The circuit is the end state. It needs ports as rows (one lane with hundreds of
ports), static reads and carried claims first, and each of those is measurable on the present
book against the 51 cases. So the order is section 7's, and the collapse of the book's regions
into few tables is its last step, decided on the S3 measurement.

## 6. What others have done

Read by a helper from the texts in `~/paperbin`; tags are theirs to the paper, not mine to the
idea. Our accounting for comparison: `2^-128` after `2^64` queries, `GF(2^320)`, a proved
quantum bound (`dsig-binfield/src/accounting.rs`).

* **Binius64 blueprint** (2026-11): our constraint model; verifier `O(constraints + circuit)`,
  succinct verification "left for future work"; soundness asserted in prose; no recursion.
* **Ceno** (2024/387): commits the GKR circuit's inputs, advice included; identical opcode
  circuits as data-parallel copies; no measurements; relation correctness proved, no soundness
  theorem end to end.
* **Vector Commit-and-Reduce** (2026/2790, "Canopy"; sections 1, 2.3, 2.4 and 9 read by the
  coordinating session, the figures below checked against its tables): cut each oracle's Merkle
  tree at depth `d`, map the block roots into the field, encode that vector with a lower-rate
  code and commit it with a second Merkle tree. A query is then a depth-`d` path and a claim on
  the root vector, and those claims become one sum-check evaluation claim batched with the ones
  the opening already proves. It needs an out-of-domain sample to bind the root vector (the top
  code is used in the list-decoding regime), which ember has decided against for our opening.
  Setting close to ours: `GF(2^256)`, additive FFT on subspace domains, Johnson radius
  `1 - 1.05 sqrt(rho)`, 128 bits round by round. Their Table 1, WHIR at `N = 2^30`, one oracle:
  rate 1/2 with Merkle 503.7 KiB, 11.02k verifier hashes, 262 s prover; rate 1/4 with Merkle
  338.3 KiB, 7.31k, 425 s; Canopy on rate 1/2 410.5 KiB, 7.53k, 329 s. Their accumulation at
  `N = 2^24`, one fresh input: 8.90k, 4.72k and 5.04k verifier hashes. So the measured gain is
  what halving the rate gives the verifier, at about half the prover cost of halving the rate,
  from baselines at rate 1/2 and 1/4. We are at rate 1/16, where a lower rate buys about half a
  bit on two bits a query: 10 to 15% fewer verifier hashes for about 20% more prover work, a
  second committed oracle and the out-of-domain sample [E, the coordinating session's]. Its
  `sqrt(log N)` result is for accumulation and at `2^24` is not below its own rate-1/4 Merkle
  accumulation (about 5k hashes a step, against 4,416 permutations to verify our whole `2^27`
  opening). **Verdict: the Merkle-opening format is not designed around it.** The idea worth
  keeping is the one of section 4.1 (c): reduce a check to a claim the surrounding protocol
  batches or carries.
* **Flock** (2026/1329): section 4.4; measured 252k Keccak a second on 10 threads of an M4 Max,
  at 100-bit round-by-round security in the Johnson radius.
* **Jagged commitments** (2025/917): a dense commitment with the heights in the clear and a
  proved reduction (`2m / |F|`); the verifier evaluates a branching program per column. It is the
  relative of our tiling, and a way to commit live ranges without more pieces.
* **GKR in Isabelle/HOL** (arXiv 2610.05335): section 4.3.
* **ZoltraaK**: carried matrix claims exist in the code, not in the paper; no soundness
  statement.

## 7. Order of building, and what is ember's

1. **Ports as rows** in `PointerLinkCo` (done 2026-12-12, section 4.1), then the adjacent link and the permutations' values;
   Lean in `Dsig.Piop.PointerLink*` and `PortChecks`; refusals as today (each shown to pass with
   its check off); target: section 2's S1 figures on `vp_c22`.
2. **Static keyed reads**: the arena at a public position, `SOp.look` with its inputs, the
   single-chain check; `evalSrc`, `compile_refines`, `book_sound_ports`; the transcript and the
   field half moved onto them; target: no pointer segment for a fixed address, the table at
   `2^27` with item 4.
3. **Carried claims** in the slab's statement with a decider, first for the regions' and field
   systems' weights and the gather.
4. Then, on the measurements: the verifier as few tables (section 5), and idea 2 where layers
   are wide.

Beside these, and independent of them: **hosted blocks** (section 4.7), with the shift
operation's merge and the record's several return words, whose first user is the per-exchange
check's ChaCha20 region. It touches the region compiler and its refinement only, so a helper
can build it while item 1 is in the slab.

**Ember's decisions**, with the numbers: (i) the statement absorbs the book's digest, not the
book: 41,567 permutations of 73,546 at `vp_c22`; (ii) the lane's word axis by live ranges: at
least 45M of 142M bits, and the bytes of every proof with field rows; (iii) a framing in which a
sum-check round is one permutation and absorbed data is word-aligned: about 6k of the 9k round
permutations, and most of the transcript lane's 911 words; (iv) the Merkle opening's format for
recursion-bound proofs (section 5); (v) idea 3: not needed here.

**Open.** The S rows of section 2 are a model. What a 130-bit product costs in the transparent
`IntMulCo` segment is unmeasured (section 4.7). The Keccak GKR verifier with its linear layer
carried is unmeasured. I did not classify 275 ports' addresses. The measurements are one honest
run per shape at `2^13` to `2^22`; `lane-recursion-gate` is measuring `2^27`. The helper could
not fetch one paper (Mikros). Prover times here are from an `opcount` build and are not timings.

## 8. Files

`dsig-v2/notes/structure/`: `measure.patch` (the trace and prints, against `ea1652e6`),
`parse_vslab.py` (section 1.2's table from the log), `measure-1-vp.txt`, `gather_bench.rs` (an
example for `dsig-slab`, run with `--features dsig-field/opcount`), `gather-1.txt`.
