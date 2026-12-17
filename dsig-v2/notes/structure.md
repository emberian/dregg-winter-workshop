# The structure of `sem_vm`, and what closes its recursion fixed point

2026-12-12, lane `lane-structure`. A design, with the measurements it rests on. Code at
`5e46f9a0`. Nothing in the tree was changed for it: the measurements were taken on a copy with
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
   * **the program's description**: 28,216 permutations hash the book: the statement absorbs
     its 1.9 MB (14,101), and the region and field coprocessors hash their systems again when
     they are constructed (14,115) [M; C for where]. (This line said 41,567 until 2026-12-12:
     the measuring test hashed the proof's own bytes inside the counted span, 13,353
     permutations that are no verifier's work; section 1.2 has the correction. The statement
     now absorbs a digest, section 4.6.)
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
| the coprocessors' system digests | 0 | 14,113 |
| the measuring test's digest of the proof (1,815,893 B; not verifier work) | 0 | 13,353 |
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

**Correction (2026-12-12).** The permutation totals of this section, of section 0 and of
`pointer-link.md` section 10 were counted by `query_phase_measure` with its own digest of the
proof's bytes inside the span: `bytes / 136` permutations too many. The verifier's own count is
the total less that: `vp_c22` 60,193 (not 73,546), and after ports as rows 44,856 (not 50,079);
`vp_c13` 34,101 then 26,898; `vp_c17` 44,422 then 33,703; `vp_c27` 65,918 then 48,696. Products
are unaffected. The test now counts before it hashes.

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
and 59k permutations and be about 0.7 MB; after the digest, 17k permutations. Measured
(2026-12-12, sections 4.1 and 4.6, the test's own hashing taken out): 855,038 products and 44,856
permutations at 710,299 B after ports as rows; 855,038 and 15,991 at 708,199 B after the
digest. Time at the fixed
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

*Built* (2026-12-12, lane `lane-structure-2`; `tiling.md` 7.8. The layout is `982e8c67`; the
`sem_vm` side and its tests are in `14f11284`, a checkpoint commit of the whole working tree that
another session made while this change was in the gate, which it then passed on `cf50423e`). The first fix. A segment of the layout is a list of parts, each its own axes
(`Layout::tiled_parts`, `Pad::Only`), and a region with a field block is two: the body's words
by the lanes, and five limbs of eight words by the live slots at the block's index by the lanes.
The body ends one past the last word below the block that a word row, the record, an effect or a
port names, and the live slots at the last one a field row or a named word uses
(`FieldBlock::{body_words, live_slots}`, found when the book is loaded; a book that names a
slot's tail word or a word past the block is refused). On every field region of the four `vp`
books and of the two small field books the body is `ret0 + 1`, Lean's `body` [M, asserted in the
measuring test and in `field_lanes_commit_their_body_and_their_live_limbs`].

**Where a range is cut.** Each binary digit of an extent is a piece, times the covers of the lane
axis, and every piece costs the claim batch's verifier its weight in each claim on the segment:
390 products a piece at `vp_c22` [M: 108,510 more products for 278 more pieces]. Cut at their
exact extents the ranges saved the opening 778 products and 520 permutations and cost the claim
batch 108,510 products, which is the case this note said to fall back from. The fallback it named
(eight words a slot) is worse on both counts than rounding each extent up to two binary digits,
which commits under a third more than the range:

| rule, `vp_c22` | committed bits | pieces | claim batch products |
|---|---|---|---|
| before: one prefix of words | 141,944,064 on `2^28` [M] | 363 [C] | 147,747 [M] |
| exact extents, five limbs | 89,084,800 on `2^27` [M] | 641 [M] | 256,257 [M] |
| exact extents, eight words a slot | 100.48M [C] | 559 [C] | about 224k [E] |
| at most three digits, five limbs | 90.91M [C] | 489 [C] | about 197k [E] |
| **at most two digits, five limbs** | 93,177,600 on `2^27` [M] | 437 [M] | 174,247 [M] |
| a power of two, five limbs | 102.73M [C] | 403 [C] | about 163k [E] |

([C]: from the regions' extents, by the count that reproduces the measured rows exactly; [E]: at
390 products a piece. Before the two-digit row was measured the same count gave 93.18M bits, 437
pieces and about 177k products.) But a cut may not cost a power of two: at `vp_c27` two digits
commit 139,276,544 bits, past `2^27`, where the exact extents commit 131,726,528 [M]. So the
layout takes the coarsest of three cuts (two digits, three, exact) whose committed table is no
larger than the exact extents would make it (`build_plain_layout`, `CUT_DIGITS`); both sides
derive it from the book and the counts.

**Measured** (hbox, `opcount` builds of `1eaacfb8` and of it with this change, one run each,
deterministic; the verifier of the program's own proof):

| shape | committed table, data bits | proof B | products | permutations | claim batch | opening |
|---|---|---|---|---|---|---|
| `vp_c13` | `2^25` 25,371,648 → `2^25` 18,865,408 | 475,069 → 472,469 | 598,004 → 618,829 | 11,381 → 11,334 | 109,742 → 130,567 | 14,222 and 2,674 → 14,222 and 2,621 |
| `vp_c17` | `2^27` 77,953,856 → `2^26` 45,536,576 | 647,391 → 578,291 | 767,560 → 799,212 | 14,966 → 14,030 | 149,577 → 184,217 | 17,132 and 4,317 → 14,144 and 3,377 |
| `vp_c22` | `2^28` 141,944,064 → `2^27` 93,177,600 | 708,199 → 667,951 | 855,038 → 880,739 | 15,991 → 15,454 | 147,747 → 174,247 | 17,896 and 4,801 → 17,097 and 4,261 |
| `vp_c27` | `2^28` 221,043,968 → `2^27` 133,244,416 | 750,453 → 719,715 | 951,549 → 1,025,693 | 17,302 → 16,945 | 179,372 → 254,280 | 17,896 and 4,735 → 17,132 and 4,374 |

(The opening's column is products and permutations.) Against section 9's figures for `vp_c22`
(at most 97M bits on `2^27`): 93.2M on `2^27`. The proofs of books without field rows are
byte-identical before and after: `sem_vm_bus_profile` tree 10 and 13, Merkle 512 and 4096, the
same Keccak-256 digests of 216,633, 306,809, 285,811 and 325,033 bytes [M]. The prover at
`vp_c22` does 135.2M field products where it did 163.1M (`opcount` build, whole prover) [M].
No timings: hbox was at load 20 to 86 throughout. `vp_c27` takes the three-digit cut: two digits commit 139,276,544 bits and stay on `2^28` (750,583 B, 1,001,164 products), the exact extents 131,726,528 with 727 pieces and 1,074,766 products, three digits 133,244,416 bits (99.3% of `2^27`) with 603 pieces [M, all three].

What the verifier's products say about the fixed point: the table lost a third of its bits and
the verifier gained 3% in products at `vp_c22`, all of it tiling weights, which section 4.1 (c)
carries. Until they are carried, pieces are the price of every cut, and the lane axis is the
larger factor: a region's pieces are its word covers times the binary digits of its activation
count plus one (636 lanes: seven covers). Rounding the activations up the same way would commit
whole padding lanes and change every proof's bytes, tree 13 included; not done.

**Tests.** `layout::tests` (8, with five mutations of `layout.rs` that each fail one, `tiling.md`
7.8); `tests/sem_vm_fields.rs`: `field_lanes_commit_their_body_and_their_live_limbs` (the
committed bits of each field region are its two cuts by its lanes and the padding lane),
`words_outside_a_lanes_parts_have_no_commitment` (a set bit in the gap, a slot's tail or a slot
past the cut, in a live lane and in a padding lane, has no commitment; a word inside a cut that
nothing names is committed and free), `field_rows_refuse_forgeries`. With the conformance check
off the last two fail [M]. Not proved in Lean: that `body_words` and `live_slots` are what the
compiler lays out (they are computed from the book's bytes and compared with `ret0 + 1` in
tests); the tiling identity for parts is `Dsig.Spine.Tiling.parts_instance_identity` and needs no
new statement.

### 4.6 The description (built 2026-12-12)

A verifier that absorbs 1.9 MB of statement and then hashes the same systems again paid 28,216
permutations before it checked anything. Now:

**What is hashed.** `bookDigest = TurboSHAKE256(SVB6 bytes, domain 0x2F)` at the width of the
commitment's digest (`dsig_field::keccak::Digest`, 50 bytes today; `DOMAIN_SEM_BOOK`; Lean
`SemVmBookDigest.bookDigest`): the bytes of the
`.sembook` file, as Lean's `encodeSemBook` emits them and `SemVmProgram::from_lean_book_bytes`
decodes them. Name, hash kind, root mode and every region's cost, circuit, record, effects, ports
public tables and field system are in those bytes; the old statement bound the circuits' Rust
re-encoding and neither the ports nor the public tables' contents (`DRIFT_LEDGER` V2-9). It is computed once, when a book is loaded
(`SemVmProgram::book_digest`).

**Where it enters.** The statement the slab binds (`dsig-spine/statement`, after the layout's
descriptor and the opening's parameters, before the root) is `bookDigest | hash domain byte |
rounds | the public statement | the trace's shape`: the hash kind is beside the digest because a
loaded book's can be overridden (`with_hash_kind`). **No coprocessor absorbs a description of
its own**: the entry's, the regions' and the field coprocessors absorbed a 32-byte digest of
their systems, and the pointer, adjacent, aligned and in-place links their hosts' port lists as
bytes (65,448 B for the arena link at `vp_c22`); in `sem_vm` they are built `bound` and absorb
their label alone (`WordAndCo::bound`, `SimdWordAndCo::bound`, `RaggedSimdWordAndCo::bound`,
`SimdBinExtMulCo::from_seg_bound`, and `.bound()` on `PointerLinkCo`, `AdjacentLinkCo`,
`AlignedLinkCo`, `KeccakInPlaceCo`). Other users of those coprocessors keep what they absorbed.
The hiding link (`pointer_link_zk.rs`) still absorbs its description. `wire.md` 2.3 puts the
digest in the header after the layout and before the public values, which is where it is.
Protocol labels `sem-vm/binpcs/v8`, `outerlab/v8`,
`zk/v10`, `zk-oblivious/v10`; the proof's bytes have the layout they had.

**What a verifier that holds only the digest must be given.** Everything its checks read from
the book, since it cannot recompute any of it: (a) what fixes the layout and the links, each
region's word count, slot block, record width and port lists (a few kilobytes; for a verifier
program these are constants of its own book, so they are bound by *its* digest); (b) the value
of each region's and each field system's constraint rows at the points the sum-checks end on,
and of each public table at its link's point: 15 + 10 + the tables' claims at `vp_c22`, which
is what "carried claims" carries, to a decider who holds the description (section 4.1 (c)). The
digest itself it absorbs and never opens.

**Measured**, `vp_c22` (hbox, `opcount` build of origin/main `3a65aa35` plus this change, one
run, deterministic): permutations 44,856 to 15,991 (predicted about 17k); products 855,038 to
855,038; proof 710,299 to 708,199 B (the challenges moved, the protocol's messages did not). By
phase: the opening 4,801, arena link 2,291, permutations in place 1,890, calls with carried
inputs 1,749, adjacent link 1,565, claim batch 1,185, fields 1,081, regions 883, call link 403,
entry 76, wiring 43, statement binding 24. Of the 28,865 removed, 14,077 were the statement,
14,113 the coprocessors' hashing of their systems and 675 the links' descriptions (481 of them
the arena link's). `vp_c13` 26,898 to 11,381, `vp_c17` 33,703 to 14,966, `vp_c27` 48,696 to
17,302. Prover time not measured (hbox was at load 30 to 290 all through): it hashes the
description once when the book is loaded where a proof hashed it three times.

**Tests.** `a_proof_for_another_book_of_the_same_shape_is_refused`: the same regions under
another name (one byte of the book), so that nothing but the digest tells the two apart; a
proof for one is refused under the other in the transparent and the hiding mode, and accepted
with the digest left out on both sides (`skip_check("book")`). `book_digests_are_the_lean_ones`:
Rust's digest of the 17 embedded books against `book_digests.txt`, which Lean's emitter writes.

**Not proved.** There is no Lean statement beyond the definitions. That two books with equal
bytes are the same compiled book is the injectivity of `encodeSemBook`: no Lean decoder exists
(`ZKVM_CONVERGENCE.md`, `decodeSemBook_encode`). **Width.** The digest is a
`dsig_field::keccak::Digest`, so it follows the wire switch to 48 bytes with the roots
(`wire.md` 4.1). My first version had 32 bytes, as the digests it replaced; `lane-wire` and the
coordinator caught it: by the accounting's collision term `4 t^2 / 2^D` at `t = 2^64` a 256-bit
digest is `2^-126`. The verifier program's own `stmtDigest` is still 32 bytes, because it is
exposed as the VM's four-word root (section 9, item 1).

**The tree-13 resume position stays a constant** (23 before this change, 112 after it). I was
asked to make it an input of the opening's verifier program and did not: the position is where
the opening's stream sits against the duplex's 136-byte blocks, and the transcript program's
whole layout is compiled against it (`SemVmTranscript.txPlan`: which lanes absorb and which
refill, each lane's 95-word template, the arena's cells). As an input it needs every transcript
lane to rotate its 17-word chunk by a variable byte count (about 136 AND rows on a lane of about
900 words) and each refill lane to choose between the sponge before and after its block's
permutation, on every lane of every resumed program; or 136 template tables for the verifier to
evaluate. The pin ends cheaply in the framing instead: if the opening always starts on a block
boundary (one aligning absorb before `pcs::open`, at most one permutation a proof), the constant
is `.resume 0` for every shape and never moves. That changes what every slab proof absorbs, so
it is put to `lane-wire` and not built here. A program that verifies a whole proof starts from a
fresh transcript and has no such constant: the pin belongs to the opening-only stage. The
statement does bind it now, through the book's digest, and
`verifier_program_refuses_an_opening_at_another_position` shows the program compiled for byte
112 trapping on an honest opening of the same proof that starts at byte 133. (No check of the
program can be switched off to make it accept: at another position every block the sponge
permutes differs.)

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
* **Proof-Carrying Data via Holography Accumulation** (Paslis, Ràfols, Zacharakis, 2026/538;
  I read the introduction, the contributions, the definition of the relation in 2.2 and 4, and
  the decider's overview, not the reductions or their proofs). **Verdict: it is the statement
  section 4.1 (c) lacked, for the part we need, and its headline decider does not transfer.**
  A verifier's work is split into checks on the witness and *holographic checks*, evaluations
  of public matrix polynomials `M(X, Y)` at points the verifier chose; those claims (a point and
  a value: short and public) are accumulated across steps by a sum-check reduction
  (`Π_GBF`, a relation of inner products of Hadamard products with vectors `M v`), without
  auxiliary commitments in its "commitment-free" form, for CCS and in a multilinear form (I did
  not check that form for an assumption on the characteristic). It supports a commitment "whose evaluation proof verification can be efficiently
  arithmetized" (it names FRI, STIR, WHIR, Binius, Basefold): the opening is verified in the
  circuit and only the holographic claims are carried, which is our arrangement. What fits:
  the regions' and field systems' constraint rows at a point, the gather's weights and public
  tables are such `M`; the tiling weights are the layout's 0/1 matrix at `(z, r)` and fit too.
  What does not transfer: the efficient decider needs a homomorphic commitment to the matrix
  polynomials (one linear combination and one evaluation proof); with a hash-based opening our
  decider evaluates each matrix once at its accumulated point, `O(nnz)` products, once at the
  end of a chain. Its security is by the compilers of BCMS20 and BMNW25: the usual heuristic
  step of a random oracle evaluated in a circuit, with no query budget or quantum bound stated
  beside ours. Its claims are theorems on paper; I did not look for an implementation or
  measurements.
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
  opening). **Verdict: the Merkle-opening format is not designed around it** (nor is standalone
  mutable dynamic state, where `AjtaiVerkle71` and single-tree `OpeningEncoding::CanopyPaths` in
  `wire.md` §3.3 strictly dominate 2026/2790's two-oracle + OOD construction). The idea worth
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
book (decided yes, built, section 4.6): 28,865 permutations of 44,856 at `vp_c22`; (ii) the lane's word axis by live ranges
(decided yes, built, section 4.5): 48.8M of 142M bits at `vp_c22`, and the bytes of every proof
with field rows; (iii) a framing in which a
sum-check round is one permutation and absorbed data is word-aligned: about 6k of the 9k round
permutations, and most of the transcript lane's 911 words; (iv) the Merkle opening's format for
recursion-bound proofs (section 5); (v) idea 3: not needed here.

**Open.** The S rows of section 2 are a model. What a 130-bit product costs in the transparent
`IntMulCo` segment is unmeasured (section 4.7). The Keccak GKR verifier with its linear layer
carried is unmeasured. I did not classify 275 ports' addresses. The measurements are one honest
run per shape at `2^13` to `2^22`; `lane-recursion-gate` is measuring `2^27`. The helper could
not fetch one paper (Mikros). Prover times here are from an `opcount` build and are not timings.

## 8. Files

`dsig-v2/notes/structure/`: `measure.patch` (the trace and prints, against `5e46f9a0`),
`parse_vslab.py` (section 1.2's table from the log), `measure-1-vp.txt`, `gather_bench.rs` (an
example for `dsig-slab`, run with `--features dsig-field/opcount`), `gather-1.txt`.

## 9. What remains, for the next agent (rewritten 2026-12-12 by `lane-structure-2`)

**State.** Committed: this note; ports as rows in the pointer link (`ab68837c`, section 4.1,
`pointer-link.md` 10); the book bound by its digest and no description absorbed by a coprocessor
(section 4.6); rows packed by live ranges (section 4.5, `tiling.md` 7.8). The keyed static read is in (item 3 below). Not
started: the single-chain check, the arena at a public position, ports as rows for the other
links, carried claims. The wire switch is
`lane-switch`'s (`dsig-v2/notes/wire.md`, section 9 there); the hosted circuits are `9b1cef5c`.

**A red default target.** `panzk/lean`'s default target fails on `origin/main` `7e78d4bc` in
`PanZk.Bushel.SurfaceSyntax` (lines 1037 to 1051, "failed to synthesize") and its test
[M, bb2 shared tree synced from `origin/main`]; its imports are Bushel's and the last change
under `PanZk/Bushel` is the checkpoint `14f11284`. The `SemVm*` modules build (210 jobs).

**How to measure** (hbox, `/home/hbox/lanes/dww-lane-structure`, its own source copy and target;
scripts there). `s2-count.sh <tag>` copies the files under `s2-after/` over `src/`, builds the
`panzk-zkvm` lib tests plain and with `dsig-field/opcount` into `bin/<tag>-{plain,opcount}`,
stops if either build fails, runs the named lib tests, `hbox-count.sh` (counts on
`c13,c17,c22,c27`) and `s2-trace.sh` (`SEMVM_VERIFY_TRACE=1`: the verifier's counts by phase,
with each segment's pieces and each field region's ranges); `s2-mut.sh` runs named tests under
one mutation of a file at a time and restores it. Three things went wrong here and are worth
knowing: `hbox-base.sh` copies the newest binary even when the build failed, so a stale binary
gets the new tag (check for `could not compile`); a file synced from the shared tree can carry
another lane's uncommitted hunks (`sem_vm_query_tests.rs` did: build from `git archive` plus
your own version of each file); and `scripts/hbox_gate.sh` exits 2 without a word when another
lane holds the `hbox-gate` lock past its wait (retry until its log has `hbox_gate: origin/main`).
`bb2`'s shared Lean tree must be synced from the current `origin/main`, not from an older export:
an older `Dsig.lean` there removes another lane's module from the build.
**How to re-emit tree 13** when the opening's position moves:
`sem_vm::query_tests::tree_opening_probe` (ignored) prints `pos`; set it in
`SemVmQueryPhase.vpShapes` (`.resume <pos>`); on bb2's shared tree under `bb2-shared-build`,
`lake build PanZk.Zkvm.SemVmQueryPhase`, then `lake env lean --run` a file whose `main` is
`PanZk.Zkvm.SemVmQueryPhase.emitQpArtifacts "<out>" ["c22", "t13"]`; `vp_c22`'s three files must
come out byte-identical to the committed ones; copy `vp_t13.sembook`, `vp_t13.qpplan`,
`tx_t13.txplan`. `book_digests.txt` is written by `SemVmBookDigest.emitBookDigests`.

**Next, in order.**

1. **The statement digest of the verifier program is still 32 bytes** (`SemVmQueryPhase.stmtDigest`
   and `stmtWords`; Rust `stmt_digest`, `sem_vm_query_tests.rs`). It cannot be widened alone: the
   program exposes it as the VM's settled root, four words everywhere
   (`SemVmStatement.{pre_root, settled_root}`, `EntrySystem.w_post_root`, Lean `entryCircuit` and
   `entryArenaPorts`, the four `.sementry` artifacts, the root record of two cells in
   `ArenaHashPtr`). Either the VM's root takes the digest type or the verifier program gets a
   statement of its own beside the root. `lane-switch`'s, with the switch.
2. Rows packed by live ranges: done (section 4.5). Left open there: the tiling weights are 174k of
   the verifier's 881k products at `vp_c22` and grow with every cut, so they are the first
   public matrix to carry (item 5); and the lane axis's cut (the digits of each activation
   count) multiplies every region's pieces.
3. **Static keyed reads** (section 7 item 2, section 4.2). The keyed read is built; the
   single-chain check and the arena at a public position are not.
   * *Built* (2026-12-12, `lane-structure-2`). `SOp.look c src pos a0 a1 carry` (`SP.look`) is
     the keyed read: the port holds the reader's own words of `a0`, `a1` and `carry` where the
     record holds its inputs (materialized as a call's arguments are, no row compares them), four
     oracle words `fuel_in, ret0, fuel_out, status`, and the fuel scan as before. `Query.look`
     carries the inputs and `callRec` builds the record on them, so `book_sound`'s derivation of
     an enabled keyed read is a run of the source *on those inputs*; `compile_refines`,
     `book_sound`, `book_sound_ports` hold as stated (`sim_look`, `good_look`). The read by
     position is `SOp.peek` (`SP.peek`, `Query.peek`): what `look` was. `LookPort.keyed` tells
     them apart (one byte after the position in effect tag 7; Rust `LookPort::{oracle_words,
     key_words}`, and the executor refuses a keyed read of a row whose lane ran on other
     inputs). Instance: `tooth_static_reads_satisfiable` (the run of `staticReadsBook` with its
     keyed read enabled), `staticReads_start_read_keyed`; tooth `tooth_keyed_read_other_lane`
     (the chain's two rows exchanged: the obligation of the start's read fails).
   * *The first test* [M, hbox, release, `sem_vm::tests`]. `staticReadsStart` is now
     `SP.look one 1 (.row 0) z n [s0]`, its five check rows and its trap gone
     (`static_reads.sembook` 6,888 to 6,351 B; the other 15 books of `allSemBookArtifacts` are
     byte-identical). The forgery of `ports.md` 13 (`static_reads_forged_chain`: a second chain
     from another `s0` laid out first) is refused by `adjacent_link`, with every lane's rows
     holding and no lane trapped, and verifies with `skip_check("static")`
     (`a_static_read_trusts_only_a_pinned_row`). Before, it was refused because the start
     trapped.
   * *The second forgery is still accepted* [M]. The outside review
     (`docs/review/2026-12-12-astra/report-t2a-ports-reads.md`, finding 1) moves the called
     *reader* instead of the source: the called source chain stays at rows `0..n`, a second
     valid chain sits at rows `n..2n`, and the start's call (a lookup, which pins no row) lands
     on a reader chain at rows `n..2n`, whose `.shift 1` reads see the second chain. Its
     regression, verbatim, on `origin/main` `7e78d4bc`: `prove_verify` returns `Ok` (the test
     fails at its `expect_err`); the same after the keyed read, as it must, since the keyed read
     pins row `0` of the source and nothing pins the reader's row. It is committed as
     `a_reader_at_another_row_reads_a_second_chain`, which asserts the forgery verifies and
     says what will refuse it. I agree with the report that the two verifier books have no
     read of this class: every region of `vp_c13` to `vp_c27` has `static 0` [M, the run of
     section 4.5], their reads are arena reads by a committed pointer and public-table reads
     whose record carries its key.
   * *Next: the single-chain check*, which is what refuses the second forgery (with no second
     chain, row `j` of the source is the chain's `j`-th lane, and the reader's own check
     `arg0 = u + 1` then holds it to row `u`). On a local shift host with `chain` set
     (`adjacent_link.rs`, `RecordSource::Host`, `Shift(1)`), with `e(u)` bit 0 of the adjacent
     port's `en` word and `a(v)` bit 0 of the record's `en` word: one more term
     `mu' · a(u + 1) · (1 + e(u))` in the shift check's summand (degree 3 with `eq`, as now), so
     one more table and one more value `E(rho)`; in the lane batch `E(rho) = sum_v S(rho, v)
     a(v)` joins `Y` with one more power of `beta`, one more value at `rho2` and one more word
     claim (bit 0 of the record's `en` word). It changes that host's messages, so `lane-switch`
     must hear of it first. Lean, to prove: the defect `sum_u eq(tau, u) a(u + 1) (1 - e(u))` is
     zero on at most `(m + 1) / |S|` of `(tau, mu')` (a multilinear in `tau`, nonzero on the cube);
     `ChainFact tabs` in `SemVmRefine` (row `i + 1` enabled gives row `i`'s adjacent port
     enabled), from which with `AdjFact` row `j` is the `j`-th adjacent callee of row `0`; tooth:
     the second forgery's table. Then `SOp.peek` is allowed only of a region declared a chain
     (refused on load), and "an unkeyed read cannot be written" is true of the language; today
     it is true of `SOp.look` only.
   * *The arena at a public position* is not started and needs item 4 first. I read
     `adjacent_link.rs` whole: a host has one target for all its ports
     (`AdjacentHost.target`), so 973 cells would be 973 hosts, each its own shift check. In
     rows form (item 4) the target is per port: `N(pi, u) = Y(r_pi)`, and at the point the
     source's claim is one gather over cells, `sum_p eq(pi*, p) Y(r_p)`, which the claim batch
     already takes (`Weight::Gather`). Two things do not fit as they are: `check` requires a
     port's first value word to be its own `en` word (what refuses an enabled port past the
     last lane, whose record is the zero tuple), and an arena cell has no `en` column, so a
     `Row` target needs that requirement dropped for it (a `Row` target is never past the end);
     and the 686 addresses affine in the lane need a target `a + b u`, which `StaticTarget`
     does not have and whose source claim is a weight of `P 2^m` terms, or one more sum-check
     over the lanes. `PortChecks.static_link_rejects` already takes any pointer `sigma` of the
     row, so the Lean defect is the present one over `(port, lane)` rows. Section 2's S3
     (the layout factor from about 4.1 to about 2.7 to 3.0) is not measured.
   * *The table encoding* (the review's `report-t2b-digest-hosted-verifier.md`, finding 1): not
     fixed, and I did not run its regression. I read the two sides: `encodeEffect` writes a
     table read's row count and then every row's words with no row length
     (`SemVmRegionsEmit`, effect tag 8), and Rust reads `nrows` rows of the read's width, so a
     ragged table and a rectangular one with the same words have one encoding. A fix that
     keeps every shipped byte: the compiler and `estep` take the table through
     `normTbl n` (each row cut or zero-filled to the read's width `n`), so the effect's table
     is rectangular by construction, the stream is exactly `nrows · n` words, and a source
     program with a ragged table means its normal form on both sides of `compile_refines`
     (`sim_tread` and `good_tread` are generic in the table). Then Rust has nothing new to
     refuse. A round-trip statement needs a Lean decoder of `SVB6` and `decode (encode b) = b`
     over `compile`'s image; none exists (`SemVmBookDigest` records injectivity as unproved).
   * The hosted ChaCha block's docstring (same report, finding 3: it says `counter >= 1` and the
     relation is total) is untouched.
4. **Ports as rows** for the adjacent and static links and the permutations in place: 1,565 and
   1,890 permutations and 45,419 and 114,889 products at `vp_c22` [M, `1eaacfb8`]. Not started.
   The pointer link's change (`pointer-link.md` 10) is the template: a row is one port of one
   lane, the row sum-check runs over port and lane variables, and the host's claims become
   gathers (`Weight::Gather`), which the link's claim batch already takes.
5. **Carried claims** on public matrices (section 4.1 (c); section 6 on ePrint 2026/538), the
   tiling weights first.
6. `pointer_link_zk.rs` (the hiding link) still absorbs its description; it is
   `lane-hiding-design`'s file.

**What blocks what.** 1 waits for the wire switch. Of 3, the single-chain check changes the
adjacent link's messages for a chain host and nothing else; the arena at a public position needs
4 (a target per port) and re-emits every `vp` book, so it follows the switch's re-emission or is
agreed with `lane-switch` first; 4 touches only `dsig-slab`'s links and their Lean. 5 needs nothing above and
is now the largest single term a cut adds to. The resume position (section 4.6) moves with 3 and
4 for any shape whose transcript changes; rows packed by live ranges did not move it (tree 13 is
byte-identical).
