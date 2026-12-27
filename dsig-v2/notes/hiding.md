# What hiding should be

2026-12-12, lane `lane-hiding-design`. Tags: **[M]** measured (machine and run stated), **[C]** counted
from code at `7a0b59b0` plus this lane's files, **[E]** estimated (derivation stated).

## 0. Answer

Hiding should be three things, each implemented once, under coprocessors that do not know about it:

1. **Pads on the transcript.** Every field element a coprocessor's prover sends is sent as
   `m + pad`, the pad a slot of the mask bank committed with the table. The verifier runs the
   *same* verifier code on hidden values (a public constant plus a linear form in the bank); each
   of its checks becomes a linear query on the bank; a product of two hidden values costs three
   more slots and two more queries. This is built (`dsig-slab/src/hidden.rs`, section 3) and is
   the answer to "can a coprocessor be hiding without a twin": yes, the adjacent link, which had
   none, now runs hiding with no protocol code of its own.
2. **Pads on what the opening shows of the table** (queried code symbols).
3. **One mask on what the opening folds.**

Today (2) and (3) exist twice (ZK-Ligero, coset ZK-BaseFold) and (1) is done by hand in each of ten
coprocessor twins with blinding rows inside the table. The twins are the second proof system. With
(1) generic, the hiding table is the transparent table, hiding gets every transparent coprocessor
the day its verifier is written on `Algebra::V`, and one simulator covers all of them.

This is the VEIL compiler (Dalal, Hemo, Rabinovich, Rothblum, ePrint 2026/683) mapped onto the
slab; section 2 says what the paper proves and where our setting differs. Candidate 2 (hide only at
the edge of a recursion) is not an alternative: the wrapper is itself a hiding proof of a verifier
program, so it needs (1) to (3) anyway and adds the verifier's hashing as witness (section 4).

Built since the first version of this note (section 3a): the word rows of `sem_vm`'s hiding mode
(the entry, every region, the sponge) are the transparent word coprocessors under `run_hidden`.
`tree 13` hiding went from 3.27 s to 1.60 s and from 1.56 MB to 1.16 MB with only those moved.

The single opening (section 5) is built at the level of the opening (section 5.5: two parameters
of `BinPcs`, the layout with its uniform words and the prover's check), run at the sizes of
`tree 13`'s table (276,536 B at `2^27` bits against 274,786 B transparent and ZK-Ligero's
795,837 B) and not yet in the slab or `sem_vm`: that part waits for the wire switch
(section 8, item 5). The test of section 5.1 settles where the uniform words
of a hiding table must sit (one pad block in each row of the first fold, the code evaluated on a
coset) and finds three things the proposal lacked: the opening sends 440 words of view before
any uniform row is folded in, the bank's linear queries need a claim the transparent opening
does not have, and the data must be cut around the uniform words. Section 5.3 says what each
takes; section 8 is the list of what remains, written for whoever continues this.

## 1. What exists [C]

| part | where | non-test lines |
|---|---|---|
| hiding coprocessor twins (`WordAndZkCo`, `WiringZk`, `ChannelZkCo`, `IntMulZkCo`, `BinExtMulZkCo`, `TwistZkCo`/umem, `SelfShoutZkCo`, `ShoutZkCo`, `CircuitZkCo`, `PointerLinkZkCo`) | 10 files of `dsig-slab/src` | about 7,540 |
| the hiding slab (commit, mask bank, claim blinding rules, masked batch) | `dsig-slab/src/zk.rs` | 1,691 (before this lane) |
| ZK-Ligero with the trace layer | `dsig-binfield/src/zk_ligero.rs` | 2,122 |
| coset ZK-BaseFold | `zk_basefold.rs`, `zk_basefold_plan_rows.rs` | 4,081 + 284 |
| older openings (`zk_pcs`, `zk_bitpcs`), masks, wire | `dsig-binfield/src/zk_*.rs` | 811 + 446 + 339 + 120 + 120 |
| hiding Keccak GKR (own layer protocol, `dsig-agg` only) | `dsig-keccak-gkr/src/zk.rs` | 1,619 |

Each twin is a different protocol from its transparent original, not a wrapper: the hiding pointer
link adds a blinding segment of 512 bits per revealed value, an extra round on a blinding
variable, run-time span checks, and a second masked sum-check over the whole table
(`pointer_link_zk.rs:33-49`); `IntMulZkCo` runs 36 masked sum-checks; four twins add a variable
to their segment for blinding quadrants. What every twin does the same way is already generic: the
masked sum-check (`zk_sumcheck.rs`), the bank and its linear queries (`zk_masks.rs`,
`TraceLinearQuery`), the hidden final evaluation (`mu_blind = m~(rho) + p_otp`). What is bespoke
is one thing: **claim values are revealed in the clear and hidden by random table bits**, which
forces blinding rows into every segment, the relation to hold on them, a rank condition on every
point, and a re-derivation of each protocol around those.

Consequences, measured before this lane: hbox, 8 threads, Everyday80 against Classical128,
median of 3 (`cv show 01a26267 --agent a7a6f2f827e18fe0d --last 1`) [M]:

| workload | prove hiding / transparent | proof | committed table |
|---|---|---|---|
| `tree 13` | 3,155 / 507 ms | 1.56 MB / 311 KB | 2^28 / 2^27 (72 M bits tiled) |
| `merkle 4096` | 13,328 / 277 ms | 3.01 MB / 327 KB | 2^30 / 2^25 |

`merkle 4096` at 8 threads splits into batch 3.4 s, three pointer links 1.4 s each, wiring 1.4 s,
sponge 1.8 s, commit 1.2 s, opening 1.2 s [M, same source]: 82% of the time is coprocessors and
batch on a table 32 times the transparent one, not the opening. 29-34% of a hiding table is data,
28% blinding, the rest padding to a power of two [M].

## 2. The published transforms, judged

**VEIL, ePrint 2026/683** (`~/paperbin/2026-dalal-...-veil-...-683.txt`, read: sections 1, 4, 5).
*Proved:* an honest-verifier zero-knowledge compiler for multilinear IOPs whose verifier decides by
field arithmetic on the prover's messages plus one evaluation claim. Lemma 4.3: commit a random
vector, send every message padded, prove in zero knowledge that the pads open so that the base
verifier's predicate holds (Remark 4.4: the predicate as many linear constraints and a small R1CS).
Lemma 4.7: a zero-knowledge multilinear opening from any plain one for an interleaved code:
`k` random symbols on each row hide the queried columns (the code is `k`-ZK), one extra uniform
row masks the row combination, and the plain opening then runs on a uniform vector, so it need not
be zero knowledge. *Measured:* M4 laptop, 31-bit prime field, degree-4 extension, BaseFold,
Poseidon2, traces of 2^25 to 2^29: prover 1.03-1.04x, verifier 1.22-1.28x, proof 1.12-1.17x.
*Accounting:* 100 bits, unique decoding throughout (Remark 1.3 leaves list decoding for the inner
system to future work), no query budget, nothing quantum. Ours: `accounting.rs`, a `2^64` query
budget, `GF(2^320)` challenges, the transparent opening at the Johnson radius with a proved QROM
envelope.
*What maps:* Lemma 4.3 maps exactly, and our inner system already exists: the bank's linear queries
in the one opening. So we need no second commitment and no Hadamard code, only the product check
of section 3. Lemma 4.7 maps with two differences (section 5): our rows are `GF(2^64)` words under
`GF(2^320)` challenges, so the mask is five rows' worth, not one; and our claim is on bits, which
the Frigo-shelat trace layer (already in both hiding openings) reduces to words.

**Frigo, shelat, "Sumcheck bit packing", ePrint 2026/2770** (read whole). Proved: a bit-linear
claim on packed witnesses reduces to linear relations on the packed elements with error `2^-m`,
zero knowledge with `m` trace-zero pads and one committed square. We ship it (`u_trace`, `a_trace`
in `zk_ligero.rs`). It answers a different question (bits under a field commitment); it is the
piece that lets (2) and (3) be stated for a bit table.

**"Sum-Checking SmallWood", ePrint 2026/2880, and Plonky3's ZK-WHIR** (Chiesa, Fenzi, Weissenberg,
ePrint 2026/391): not read beyond abstracts and VEIL's own comparison, which places 2026/391 as the
"modify every component" route with additive overhead and high intrusiveness. Not judged here.
They matter only if (3) by mask rows (section 5) turns out too expensive.

## 3. The generic layer: construction, cost, evidence

**Construction** (`dsig-slab/src/hidden.rs`, 600 non-test lines including 55 of header [C]).
A coprocessor implements `Coprocessor`: `prove_in` sends through a `Tx`, `verify_in<A: Algebra>`
computes on `A::V` and states checks with `A::zero`. `Plain` is the transparent mode (`V = BinExt`):
`CoProver`/`CoVerifier` are three-line delegations, with the same transcript and the same field
operations as before. `Recorder` is the hiding mode (`V = Hid`). `ZkSlabProver::run_hidden` runs
the prover with a padded `Tx`, replays the coprocessor's own verifier on the padded proof to
collect the queries and the products' factors, refuses a witness that fails a check, and sends the
product messages; `ZkSlabVerifier::run_hidden` runs the same verifier code. Claims carry hidden
values (`Blinding::Pad`); the batch absorbs their public parts and its one final query gains the
hidden part times `prod_k L_1(rho_k)`. Proofs without hidden claims are byte-for-byte as before
(the new terms are empty). The layer is independent of the opening: the tests run on both.

**The adjacent link** (`adjacent_link.rs`: 800 -> 849 non-test lines for both modes together [C])
is hiding in every variant: local shift, static links to another segment by shift and by row,
public tables. For a host of 16 lanes, one port, three columns: 49 padded values and one product,
52 bank slots (260 words of the commitment), 3 field elements (120 B) more than the transparent
proof [C, tests]. A twin in the existing style would have added 512 table bits per revealed value
(10 values), a blinding round, and a table-wide masked sum-check.

**Soundness.** The hidden values are fixed when sent (pad committed before, padded value absorbed),
each query is the transparent check on them (`Hid.query_iff`), products are exact up to `2^-320`
each (`product_check_sound`), so the transparent protocol's analysis applies to the hidden values
unchanged, plus the opening's binding of the bank.

**Zero knowledge.** One simulator for every coprocessor: the view before the opening is uniform
(`view_shift`, `shift_shift` in `Dsig/Crypto/HiddenAlgebra.lean`; Rust
`the_pads_of_one_witness_explain_the_view_of_another` on the real link). Hypotheses the full
statement needs and Lean does not have: the opening's zero knowledge for linear queries and the
batched claim (ledger Z-1 stands: no Lean for ZK-Ligero), and Fiat-Shamir. The statement is
honest-verifier, fixed coins.

**What the shape reveals.** `HiddenShape` (sends, products) is a function of the layout and the
coprocessor's public parameters, checked exactly on both sides; a product of a public and a hidden
value is decided by structure, never by a value. So a hiding run reveals what the transparent
proof's *shape* reveals (segment sizes, rounds, ports) and no value. Size classes remain public
in plain `prove_zk` and hidden only by `prove_zk_oblivious`'s envelope; that is unchanged.

**Evidence** (Mac, debug test profile, before the tree's `target` was cleaned; rerun on hbox by the
gate): `hidden::tests` 4, `adjacent_link::tests` 8 (4 new), and `zk::tests`, `pointer_link`,
`aligned_link`, `keccak_in_place`, `hiding_attacks_c`, `slab_circuit::` 49, all pass [M]. The
refusal test: the honest prover refuses a false table; a prover that ignores the shift check is
refused at the opening; with that check dropped by both parties the false table is accepted. A
forged product is refused by the product check and accepted without it. Lean: `lake build` of the
whole default target on bb2's shared tree, 921 jobs, with `#assert_std_axioms` on the ten theorems.

**Cost of the whole migration** [E]. The hiding table becomes the transparent table plus the bank
(5 words per slot; `tree 13` has 1,090 mask slots today). The coprocessors' work becomes the
transparent coprocessors' plus one verifier replay. Scaling today's commit, batch and opening
linearly from the measured split: `merkle 4096` goes from 2^30 to 2^25 bits, about 0.2 s of
commit, batch and opening on top of the transparent 0.28 s, so about 0.5 s against 13.3 s;
`tree 13` goes from 2^28 to 2^27 (untiled: a hiding table is still committed whole), about
1.0-1.2 s against 3.2 s. Proof bytes follow the opening: ZK-Ligero at 2^25 is 0.63 MB and at 2^27
is 1.17 MB (bb2 table, `recursion.md` 1.8 [M]), against 327 KB and 311 KB transparent. So the
layer removes the time gap and the feature lag; the size gap is the opening's (section 5). These
are estimates until `sem_vm`'s coprocessors are moved; the cheapest experiment that could refute
them is the word coprocessor under `run_hidden` on `tree 13`.

## 3a. Measured: the word rows of `sem_vm`'s hiding mode on the layer

`WordAndCo`, `SimdWordAndCo` and `RaggedSimdWordAndCo` implement `Coprocessor`
(`word_ops.rs`): their provers send through a `Tx`, their verifiers are one generic function each
with a shared inner half, and `CoProver`/`CoVerifier` delegate (the transparent verifier's field
operations are the same count as before). `sem_vm`'s `prove_zk` runs the entry as `WordAndCo`,
every active region in one `RaggedSimdWordAndCo` batch and the sponge as `SimdWordAndCo` (one lane
per instance), all under `run_hidden`, on the transparent mode's segments: no blinding halves, no
tiled region systems, link hosts of the transparent geometry. The links, the multiplier and the
wiring are still their twins. `WordAndZkCo` has no caller left in `sem_vm`; its other callers are
deployed paths and stay.

hbox (i9-12900, P-cores), 8 threads (`DSIG_THREADS=8`), `--release` with `-C target-cpu=native`,
Everyday80, `sem_vm_bus_profile tree zk 10 13`, median of 3 runs, 1-minute load 0.6 to 1.2 at the
start of each run (the box was not idle between this job's own runs; the three runs agree to
0.6%) [M]:

| `tree 13` | before (`461f2f01`) | word rows on the layer | transparent (`Classical128`) |
|---|---|---|---|
| prove | 3,274 ms | 1,599 ms | 415 ms |
| verify | 121 ms | 64 ms | 2.2 ms |
| proof | 1,558,394 B | 1,155,098 B | 311,221 B |
| table committed | 2^28 bits | 2^27 bits | 2^27 bits (72 M in pieces) |
| mask bank | 1,090 slots | 833 slots | none |

| `tree 10` | before | word rows on the layer | transparent |
|---|---|---|---|
| prove | 467 ms | 193 ms | 59 ms |
| proof | 630,554 B | 450,386 B | 219,035 B |

| `merkle 512` (`merkle zk 512`, three links and the sponge) | before | word rows on the layer |
|---|---|---|
| prove | 1,905 ms | 796 ms |
| verify | 72 ms | 41 ms |
| proof | 1,169,258 B | 828,162 B |
| table committed | 2^27 bits | 2^26 bits |
| sponge rows | 335 ms (`WordAndZkCo`, tiled system) | 65 ms (`SimdWordAndCo`, a lane per instance) |
| mask bank | 1,121 slots | 950 slots |

Where `tree 13`'s time goes, by the slab's trace (one run of each) [M]:

| phase | before | after | transparent |
|---|---|---|---|
| commit | 216 ms | 116 ms | 101 ms (with tiling) |
| entry rows | 1.5 ms | 0.65 ms | 0.43 ms |
| region rows | 416 ms (two `WordAndZkCo`) | 55 ms (one ragged batch) | 62 ms |
| arena link | 505 ms | 309 ms | 23 ms |
| call link | 607 ms | 416 ms | 44 ms |
| wiring | 376 ms | 187 ms | 0.1 ms |
| batch | 790 ms (6 claims) | 326 ms (6 claims) | 59 ms (13 claims) |
| opening | 322 ms | 175 ms | 101 ms |

The word rows under the layer cost what they cost transparent: the verifier replay does not show.
They use 195 bank slots (59 for the entry: 56 sent values and one product; 136 for the two
regions: 130 sent values and two products) and add 11 linear queries to the one opening (4 and 7);
queries cost no proof bytes. Proof bytes by part, before and after: opening 1,507,990 and
1,116,726; entry 3,792 and 2,360 (transparent 2,252 with framing); regions 15,656 and 5,440
(transparent 5,220); call link 14,992 and 14,864; arena link 12,152 and 12,024; wiring 3,812 and
3,684. The table halved because the word segments lost their blinding halves, and that is what
made the twins that remain faster: each of them runs a sum-check over the whole table.

**Against the estimate.** Section 3 estimated 1.0 to 1.2 s for `tree 13` once *every* coprocessor
is on the layer. With the word rows alone it is 1.60 s, of which 912 ms is the two links and the
wiring, still twins. Their transparent versions take 67 ms. So the same estimate from today's
measured parts is: 116 (commit) + 56 (word rows) + about 70 (links and wiring on the layer) + the
batch + 175 (opening). The batch is the unknown: 326 ms at 6 claims, and its first six rounds
cost per claim, so at the transparent proof's 13 claims it is more, about 0.4 to 0.6 s [E]. That
gives 0.8 to 1.0 s [E], inside or under the earlier estimate; nothing measured contradicts it.
What the measurement adds: after the migration the hiding batch is the largest part (the
transparent claim batch does the same reduction in 59 ms), so the batch should become the
transparent claim batch with padded messages, which the single opening of section 5 needs anyway.

**Tiling.** `run_hidden` still refuses tiled layouts and `sem_vm`'s hiding layout is whole.
Lifting it in the slab takes: committing `Layout::committed_table`, and batching each claim as its
terms on the committed table (`Layout::terms`, with one more term for the blinding half of a
twin's claim); about 60 lines of `zk.rs`. It is not done, for two reasons measured above. A hiding
proof may only cut by public counts (a lane's unused words, a host's unused ports), not by the
activation counts the transparent proof publishes, so at `tree 13` it would commit about 72 M bits
in the same 2^27 table. And the twins that remain run over the logical table, which tiling does
not shrink. Tiling belongs with the batch: the transparent claim batch already proves claims as
terms on a committed table.

**Refusals** (all [M], named in section 7's list of tests). A false row is refused by the honest
prover; by the verifier at the opening when the prover skips the outer final check; accepted when
both skip it; and refused by the verifier when the prover makes every check and goes on. That last
one runs directly on coset ZK-BaseFold in every build; the ZK-Ligero prover asserts its own
combined query under `debug_assertions`, so there the direct refusal was run once with
`CARGO_PROFILE_TEST_DEBUG_ASSERTIONS=false` (the test accepts the prover's assertion only in a
build that has it). One changed element of a hiding proof is refused. Two tables under one system
give one view under shifted pads, for each of the three coprocessors.

**Cost model of a hiding link.** The layer costs one bank slot per field element a coprocessor
sends and three per product its verifier takes; nothing scales with the table. Today's links send
a set of values per port (the adjacent link: `1 + C` values and one product per port), so a hiding
link's slots grow with ports per lane as the transparent proof does. lane-structure's "ports as
rows" (`notes/structure.md` 1.3, 3, 7) makes the port index a variable of the link's sum-check:
the padded values and the products per link then stop growing with the ports (rounds grow with
their logarithm), and the hiding cost falls with the transparent one, with no change to the layer.

**What it invalidates.** Nothing yet: no deployed path uses `run_hidden`. Each coprocessor moved
changes the bytes of every hiding proof that runs it and its layout (blinding rows go away), so
stored commitments of tables that contain blinding rows (memory snapshots, onion stamps, cap-fold)
are invalidated when their coprocessors move, coprocessor by coprocessor.

## 4. Hide only at the edge

With recursion a prover could make transparent proofs and wrap the last. The wrapper is a hiding
proof whose witness is a transparent proof and whose relation is its verifier: field rows, table
reads, and 8,292 permutations of hashing at `tree 13` (`recursion.md` 1.2 [M]). It needs a hiding
mode with exactly the features hiding lacks today, so it moves the lag to the one place that needs
all of them at once, and it adds a full recursion step to paths whose statements are small (a
stamp, a cap-fold, a passkey half). VEIL's introduction rejects it for the same two reasons
(hashing as witness, latency). It is right where a path already recurses (the layerless spine's
turns, sheetpan): there the last step's wrapper should be the verifier program under `run_hidden`,
which is the generic layer again. So: not instead of (1), and only after it.

## 5. The opening: one opening, on the transparent one

Both hiding openings do (2) and (3); they differ in cost. bb2, Everyday80, `tree 13` (2^28 bits),
8 threads [M, `recursion.md` 1.8]: Ligero commits in 0.36 s and opens in 0.52 s, proof 1.56 MB,
verifier 8.48 M products; coset BaseFold commits in 5.5 s and opens in 6.5 s, proof 0.61 MB,
verifier 172 k products, 2.5x the memory. BaseFold's cost is its mask: a second, independent
message `omega` of `GF(2^320)` elements as long as the table, five sixths of the committed bytes.

**Proposal (ember: "prototype and test first"; the test is done, the opening is not built).** The
hiding opening is the transparent `BinPcs` on a table that also holds uniform words: a pad block
in every row of the first fold stage, and a few rows that are uniform throughout. Its soundness
is then the transparent opening's own accounting and Lean, which neither hiding opening has. The
experiment below settles where the uniform words must sit and how many, and finds three things
the proposal as first written did not have (5.3). So this section ends in a changed plan, not in
a built opening.

### 5.1 The experiment

`dsig-binfield/src/pcs_fiber_pads.rs` (six tests, `cargo test -p dsig-binfield --lib -- fiber_pads::`,
4.7 s on the Mac in the dev profile) [M]. Once the verifier's coins are fixed, everything an
opening shows of the table is linear over `GF(2^64)` in the table's words: the 64 lane
evaluations (as the 320 words `c_k` the verifier packs them into), `(c0, c2, e0, e1)` of each
fold round of the first stage, the polynomial after the first stage (every later message, tree
and fiber is a function of it), and the opened stage-0 fibers. "Hidden" is then linear algebra:
every change of the data is matched by a change of the uniform words that leaves all of it
unchanged. The tests decide that by elimination over `GF(2^64)`, running the opening's own
prover functions (`first_round`, `fold_round`, `lane_evals_by`) with the coins injected.

* **The model is the opening** (`the_model_is_the_opening`). A real `commit`, `open` and `verify`
  at `2^16` bits, rate 1/4, one stage of fold 4; the verifier's coins and positions are replayed
  from its transcript, and the model gives the proof's lane evaluations, its first-stage rounds,
  its final polynomial and its opened fibers.
* **Pads at the low end do not reach the message subspace**
  (`a_low_end_block_does_not_reach_the_fibers_of_the_message_subspace`). The table is `2^f0` rows
  of the first stage (row `u` is the words `u + 2^f0 y`), and the fiber at index `o` shows, of
  each row, its multilinear extension at `(What_f0(o), ..)`. For `o` in the first `2^k` points of
  the domain that point is `(.., 1, 0, .., 0)` with the `1` at `o`'s top bit `t`: it reads the
  row's entries `[2^t, 2^(t+1))` and nothing else. With a block of `2^s = 8` uniform entries at
  the low end of each row, 56 of the 256 fibers (21.9%, `rho - 2^(s + f0 - d0)` of all positions)
  cannot be moved by the pads at all: the test checks that every pad word has weight zero in all
  16 symbols of each of them. This is the tooth the correction of the earlier version predicted.
* **Three layouts work** (`the_three_layouts_explain_two_to_the_s_opened_fibers_and_no_more`).
  For `2^s` opened fibers in the worst places, the pads take them to any values with (A) one
  block at the low end of each level `[2^t, 2^(t+1))` of every row, any position opened; (B) one
  block per row and the code evaluated on the coset `X^d0 + U`, any position opened; (C) one
  block per row and no position opened inside the first `2^k` points. One fiber more than `2^s`
  is out of reach in each, and one position inside the message subspace breaks (C).
* **Uniform rows and the first stage** (`five_uniform_rows_are_one_element_short_under_the_affine_fold`).
  With the plain fold `p_e + alpha p_o` the polynomial after the stage is `sum_u c_u f_u`, `c_u`
  in `GF(2^320)`, and five uniform rows explain it, four do not. The opening's fold is the affine
  one, `p_e + (alpha + beta Y) p_o`: a row's weight becomes `c_u0 + c_u1 Y`
  (`FiberPads.affine_fold_weights`), the polynomial has one more coefficient, and five rows are
  short by exactly that element (five words) when the pad blocks are all used by opened fibers.
  A sixth row closes it, or two spare entries in each pad block. Four seeds each.
* **Two tables, one view**
  (`a_shift_of_the_uniform_words_explains_stage_one_and_the_fibers_of_another_table`). With six
  uniform rows of sixteen and a pad block in each other row, the data of a second table is given
  uniform words under which its polynomial after the first stage and its six opened fibers are
  those of the first table, at the same coins and positions; the equality is recomputed from the
  shifted table, not read off the solver. **The same shift does not explain the lane evaluations
  or the first stage's rounds: both differ** (asserted).
* **What is sent before the first stage ends**
  (`uniform_rows_in_general_position_explain_the_lanes_and_the_first_rounds`). The lanes are 320
  words of view and the rounds `20 f0`. At `2^17` bits the whole view is 1,141 words; eight
  uniform rows (1,088 words with the pads) do not explain it (one seed) and nine (1,208) do
  (three seeds). So uniform rows explain everything as soon as they have the words, **in general
  position**: I have no argument that the position is general for every choice of coins, only
  these instances.

Lean (`Dsig/Crypto/FiberPads.lean`, standard axioms, an instance and a tooth each): a coordinate
equal to `1` kills a pad's weight (`padWeight_eq_zero`, `symbol_ignores_pad`); where the weight
is a unit one pad explains one position (`one_pad_explains`) and a block of two explains two
positions with different coordinates and not two with equal ones (`two_pads_explain`,
`two_pads_do_not_explain_equal_coordinates`); the affine fold's row weights (`affine_split`,
`affine_fold_weights`, `plain_fold_keeps_constants`, `affine_fold_leaves_constants`). These are
the identities, not a zero-knowledge statement: nothing in Lean speaks of `2^s` positions, of
the rows' span or of the opening's view.

### 5.2 The layout, from numbers

Per row of the plan table (`Classical128`; `s = ceil(log2(queries + 2))`; the pad block is
`2^(f0 + s)` committed words; capacity is what is left for data with 6 uniform rows) [C, from
`pcs_plan_rows.rs`]:

| table | rate, `f0`, queries | one pad block (B, C) | per-level blocks (A) | data capacity, B or C | data capacity, A |
|---|---|---|---|---|---|
| 2^17 bits | 1/2, 4, 452 | 8,192 words, 4x the table | does not fit | none | none |
| 2^20 | 1/8, 5, 127 | 50% | 100% | 40.6% | none |
| 2^21 | 1/4, 5, 179 | 25% | 75% | 60.9% | 20.3% |
| 2^22 | 1/4, 5, 181 | 12.5% | 50% | 71.1% | 40.6% |
| 2^25 | 1/16, 6, 89 | 1.6% | 10.9% | 89.2% | 80.7% |
| 2^27 | 1/8, 6, 117 | 0.4% | 3.5% | 90.3% | 87.4% |

The smallest table that holds a payload: 2^17 bits of data need a 2^20-bit table with one block
(8x) and 2^21 with per-level blocks (16x); 2^22 bits need 2^23 and 2^27 need 2^28 either way (a
full power of two always doubles; `tree 13`'s 72 M bits fit in 2^27 either way).

What each changes in the transparent opening as it stands:

* **(A) per-level blocks:** nothing in the opening. The layout must keep `q 2^f0` words free at
  the low end of every level of the committed table, and no table below 2^21 bits can hold them.
* **(B) the code on a coset:** the domain. `Subspaces` gets an offset (`X^d0`, so the points are
  the second half of the next larger subspace): the encoder's lookup tables, `fold_code`'s and
  the verifier's `twiddle` and `point`, `final_codeword`, and one more integer in the
  descriptor. The sum-check, the messages and the proof's size do not change. The accounting's
  arithmetic takes a length and a dimension only (`BinPcsAffine.lean`, `accounting::proximity`),
  so no row changes, provided the proximity theorem it instantiates holds for a Reed-Solomon code
  on that evaluation set. I have not checked that against the statement lane-proximity is
  porting (`notes/proximity-lean.md`); it is the one thing to check before choosing (B).
* **(C) no query in the message subspace** (the coordinator's candidate): the sampler's range,
  `[2^(k - f0), 2^(d0 - f0))`. The proximity test is then of the code punctured to the
  complement: length `n (1 - rho)`, rate `rho / (1 - rho)`. At `-log2 sqrt(rate)` a query that is
  2.4% more queries at rate 1/16, 6.9% at 1/8, 26% at 1/4, and **no code at all at rate 1/2**
  (punctured rate 1), which is the rate of every row up to 2^17 bits. The fold maps the
  complement onto the next level's complement and the final comparison is only at folded
  positions, so the checks stay right; the rows, the query counts and the Lean rows would all be
  new for the punctured code.

**Chosen: (B), one block per row and the code on a coset**, subject to the check above. It has
(C)'s table and none of its accounting change, and it is one parameter of the one opening:
transparent proofs keep offset zero. (A) is the fallback that needs no change to the opening and
costs 3.5% of a 2^27-bit table and half of a 2^22-bit one. Whatever the layout, **small hiding
tables need rows of their own**: at the transparent rows nothing below 2^20 bits can hold its
pad block, because those rows have 450 queries at rate 1/2. A row at rate 1/16 with a small
first fold would hold a 2^17-bit payload in 2^19 bits [E]. That is a plan-table proposal for
ember, not something to change in rows transparent proofs use.

### 5.3 What the first version of the proposal did not have

1. **The opening speaks before it folds.** The 64 lane evaluations and four elements a round of
   the first stage are sent before any uniform row is folded in: 440 words of view at `f0 = 6`.
   The first version said "padded by the bank". That is circular: the bank's linear queries are
   settled by this same opening, and the coefficients of the relation those pads would have to
   satisfy are the first stage's own coins. The test shows uniform rows explain them in general
   position. Three ways to make that a statement: (i) the prover checks, before it sends
   anything, that its uniform words explain the view at the coins it drew (a rank of 440 on the
   free part of the rows) and aborts otherwise; zero knowledge is then exact and the unproved
   fact is a completeness error, which can be measured; (ii) prove general position; (iii) keep
   a full-length mask as coset ZK-BaseFold does, which is exact and is the cost this proposal
   exists to remove. I would build (i).
2. **The bank's linear queries need a claim the opening does not have.** The hiding slab hands
   its opening one evaluation claim and linear queries on the bank
   (`zk_ligero::open_trace(state, rho, mu_blind, extra, t)`). `BinPcs` proves evaluation claims
   only. With the bank inside the table as words, a combined query is `sum_y P(y) V(y) = c` for a
   sparse `V` with `GF(2^320)` weights: one more term in the weight of the opening's one
   sum-check (its dual is supported on the same block when the bank sits at the low end), about
   30 lines in `open_pre_and_post` and 30 in `verify_inner`, and a change to the claim binding.
   The evaluation itself is then revealed in the clear (the uniform rows make it uniform), so
   `p_otp` and the trace layer go.
3. **The uniform rows are counted by three needs, not one.** Six rows explain the first stage
   (5.1). An unopened leaf of the stage-0 tree is hashed without a salt, and what the view
   leaves free of it is `64 (J - 5)` bits for `J` uniform rows [E, by the same count]; 256 bits
   need `J = 9`. An argument that does not lean on general position for the first stage needs
   the rows' weights `(c_u0, c_u1)` to span `GF(2^320)^2` over `GF(2^64)`: ten rows [E, argued,
   not tested]. So: 8 of 64 rows (an aligned eighth, 12.5% of the table) if general position is
   accepted, 16 of 64 (a quarter) for margin on all three. The first version said 5 to 8.
4. **Rows are rows of the committed table, so data must be cut around them.** A row is the
   words with the same low `f0` bits of the committed index. Committing the logical table with
   its top `f0` word-index bits moved to the bottom makes the uniform rows one aligned block of
   the logical table (its top eighth) and the pad blocks one aligned block of `2^(f0 - 3 + s)`
   words in each of its other eighths. No data segment may contain a pad block, so a segment
   larger than a sixteenth of the table has to be cut. That is tiling, by public counts, and it
   is what the transparent claim batch already does (claims as terms on a dense table): the
   single opening, the claim batch with padded messages and tiling in hiding are one piece of
   work, not three.

### 5.4 What it would cost

Proof bytes of the openings alone on equal tables, one evaluation claim (and two mask queries
for Ligero), from `examples/zk_opening_profile.rs` at `57d227f1` (sizes do not depend on the
machine; run on the Mac in the dev profile) [M]:

| table | transparent `Classical128` | transparent `Qrom128` | ZK-Ligero `Everyday80` |
|---|---|---|---|
| 2^27 bits, 833 mask slots | 274,786 B | 387,940 B | 795,837 B |
| 2^26 bits, 950 mask slots | 214,188 B | not run | 593,133 B |
| 2^20 / 2^21 bits | 82,386 / 123,208 B | not run | 104,213 B at 2^19, 78,293 B at 2^17 |

ZK-Ligero's numbers are after `ffac9a48` (it now commits only the rows that hold payload), so
they are below section 3a's 1,116,726 B for the same table. Coset ZK-BaseFold was not run on
these tables, and no times were taken with this example: hbox stayed above the load limit.

For `tree 13` the single opening would commit the same 2^27-bit table (72 M bits of data, an
eighth of uniform rows, 0.4% of pads and the bank fit in it), so its opening is the first
column's, at a higher target than `Everyday80`: about 0.27 MB of opening and 0.04 MB of
coprocessor messages against 1.16 MB measured in section 3a, with the transparent opening's
commit and open times (101 ms and 101 ms in section 3a's transparent run, against 116 ms and
175 ms) [E, from measured parts]. An `Everyday80`-level row (168 round-by-round bits in place
of 192, 32-byte digests) would be about 0.19 MB at 2^27 [E: queries 117 to about 102, the
digest-dependent 60% of the bytes scaled by 32/50]. For small tables the single opening does not
win on bytes at the transparent rows: a 2^17-bit payload is 82 KB (in a 2^20-bit table, at
`Classical128`) against Ligero's 78 KB (at `Everyday80`). Which tier hiding paths run at is
ember's decision.

**Accounting.** Soundness is the transparent opening's, unchanged: the uniform words are table
content, the word-weight claim adds one term to the claim-batching count the accounting already
charges at `MAX_CLAIMS`, and (B) changes no length or dimension. The new term is on the
zero-knowledge side only: the probability that the coins are not in general position, which
route (i) turns into a completeness error.

**Decisions for ember, with the next agent's first week depending on them:** (B) against (C)
against (A); route (i) for what is sent before the first fold; 8 or 16 uniform rows; hiding rows
for small tables; and, later, the target hiding paths run at. Until then: keep both hiding
openings, Ligero as the default, and do not move coset ZK-BaseFold to the affine fold on its own.

### 5.5 Built: the two parameters, the layout and the prover's check (lane `lane-hiding-opening`)

Commits `15b82cba` (the parameters, the layout, the check), `0b64a3b3` (the check by the stage's
transpose, the real-size run), `42225023`, `01546420`, `5a752377` (Lean).

**In the one opening** (`dsig-binfield/src/pcs.rs`). `BinPcsParams::domain_offset` (`on_coset`,
`subspaces`): `Subspaces::on_coset` adds each step's image of the offset to `twiddle`, `point` and
the byte tables, so the encoder, `fold_code`, `OpenedFibers::rebuild` and `final_codeword` follow;
a nonzero offset must have a bit at `d0` or above, and the descriptor gains `/coset` and the offset
only then. `WordClaim { terms: Vec<(usize, BinExt)>, value }` (`open_with_words`,
`verify_with_words`, `open_with_coins`): `sum_j w_j P(word_j) = value` enters the one sum-check
at `eta^K` (weight `W + eta^K V`, sum `sigma + eta^K value`), bound after the claims only when
present, with `K + 1 <= MAX_CLAIMS`: a false word claim or lane value survives `eta` with
probability at most `K / 2^320`, the batching term of `K + 1` claims, so the accounting's charge
at `MAX_CLAIMS` covers it. It costs no proof bytes. The prover keeps its weight on the subcube of
the indices' bits (`WORD_CLAIM_INDEX_BITS = 22`), so the bank should sit where its committed
indices share few set bits. `open_with_coins` returns the coins the opening drew
(`OpeningCoins`), so nothing replays its transcript.

`zk_basefold::CosetDomain` (`zk_basefold.rs:960`) is now a second copy of the domain:
`CosetDomain::new(d, steps, shift)` computes `tw` and `sh` by the recurrence
`Subspaces::on_coset(d, steps, offset)` computes `twiddle_basis` and `offsets` by, `twiddle` and
`byte_luts` are the same functions, and `CosetDomain::disjoint` is the coset `X^d + U` this
opening uses. It lacks only `leading` (the constants of multiplication by `Y`, which the plain
fold does not need). Whoever keeps coset ZK-BaseFold after the wire switch, where
`Subspaces::on_coset` is the one domain (`wire.md` 5, 9.3), replaces its
`CosetDomain::new` sites by `Subspaces::on_coset` and deletes the type and its export from
`lib.rs`; the opening's `coset_shift` stays a parameter of that call. Whoever retires it deletes
the type with the file, and `pcs::additive_fft_luts` (the encoder with the layer tables and a
`stop` layer passed in, which exists for that opening's partial transforms) folds back into
`additive_fft`. `dsig-solana-wire/src/field.rs` has a type of the same name over its own field
types; it is not a user of this one.

*Controls* [M]: the eight transparent digests of `sem_vm_bus_profile` (`tree 10 13`,
`merkle 512 4096`, `Classical128` and `Qrom128`; hbox, `--release`, `-C target-cpu=native`) are
identical between `3a3a59ce` and that revision plus the change;
`pcs::verify_kat::binpcs_verify_kat_file_is_current` passes without rewriting its file (the 51
verdicts of the Lean model); the fast gate passes. The second piece of work (the cheap check,
below) does not touch `pcs.rs`; its control is the opening profile's digests, identical between
the binary of the first piece and its own for the transparent opening at `2^27` and `2^26` bits
(`4d507aebda2e1475`, `4e455befbab16653`) and for ZK-Ligero at `2^27` (`633d11b3a9f510d9`).
The Lean model of the verifier
(`Dsig/Spine/BinPcsVerify.lean`) is the transparent opening's and assumes offset zero and no
word claim in `twBases` (the basis `1, X, ..`), in `rowOf` / `descriptor` (a coset descriptor is
not a table row and is refused), and in `bindStatement`, `sigmaOf` and `wEvalOf`. Its soundness
statement takes the query phase as `CWYZ26_AffineBaseFoldSound r.shape`, a length and a dimension;
`Batch.lean` names no domain.

**The layout** (`dsig-binfield/src/pcs_uniform.rs`, `UniformPlan::new(bit_vars, target,
uniform_rows)`). The table index is `(u << (k - f0)) | y`, so row `u` of the first stage is an
aligned block; the code is committed at `(y << f0) | u` and a claim's point is rotated to match
(`code_index`, `code_point`). The last `uniform_rows` rows are uniform, and the first `2^s` words
of every other row, `s = ceil(log2(queries + 2))` (`reserved_blocks`, `is_uniform`,
`data_words`). `commit(table, uniform)` fills them; `open(state, claims, words, t)` runs
`open_with_coins` and the check, and returns `UniformError::GeneralPosition` instead of a proof
when the check fails; `verify` is `verify_with_words` on the rotated claims.

**Why the view is hidden, and what route (i) checks.** At fixed coins the opening shows the
opened fibers `F`, the polynomial after the first stage `S = sum_u (c_u0 + c_u1 w) f_u` (rows as
polynomials in the stage-1 coordinate `w`), and the lanes and first-stage rounds `LR`; all are
linear in the table. A change of the data is undone in three steps. (1) Pads fix `F`: a pad block
is `g(w) prod_(t >= s) (1 + W_t(w))` with `g` of degree below `2^s`, the product is nonzero on
the coset, so `g` interpolates any values at up to `2^s` opened fibers; no condition. (2) Uniform
rows fix `S` by multiples of `V = prod_o (w - w_o)`: every polynomial of degree at most `N` must
be `sum_v (c_v0 + c_v1 w) e_v` with `deg e_v < N`, which holds for all `N >= N0` once it holds at
`N0 = ceil(5 / (J - 5))` (shift and add), and there it is the rank of a `5 (N0 + 1) x J N0`
matrix. (3) Syzygies `sigma` of the pencil `(c_v0 + c_v1 w)_v` give rows `sigma_v V w^j` that
change neither `F` nor `S`, and their `LR` must span everything `LR` can be on such tables. That
is `320 K + 20 f0 - 5` words, not `320 K + 20 f0`: the sum-check's claim after the stage is a
function of `S`, one relation of five words (found by the check failing at exactly `-5`). The
word claim reads no uniform word (`open` refuses one that does), so two tables under one claim
differ by a table to which this applies. The relation is exactly five words: the claim after
the stage is a combination of the lanes and rounds in which the last round's `c0` has
coefficient one. `general_position` computes the two ranks without running the first stage on
the rows `sigma_v V w^j`. `LR` is linear, so it is computed once for `V w^i` in each uniform row
(`Family`): the lanes by their formula (`c_k = sum_c bit_k(z^c) p_c`, so a row's lanes are its
columns' lanes times the row's monomial), the rounds by the transpose of the stage
(`stage_rounds_transpose`: each round message as a functional of the coefficients, pulled back
through the folds before it, 24 vectors at `f0 = 6`). The syzygies are taken as generators
(`J - 5` of them), and the rank is an elimination that stops at `320 K + 20 f0 - 5`. The check
works on the first `2^c` columns of the rows, a few hundred; that is exact because a member's
degree is two below that count and the stage raises a degree by one. Tests hold the transpose
to `first_stage` on dense random tables, and every member of the family to the opening's own
functions (zero opened fibers, zero polynomial after the stage, the same lanes and rounds, at
the truncated and at the full size); `first_stage` is held to a real proof by
`the_model_is_the_opening`.

*The event*, exactly. The first rank (step 2) is a function of the first stage's coins
`(alpha_t, beta_t)`, `t < f0`, and of nothing else: a row's weight `(c_v0, c_v1)` is the fold of
a unit row, which no claim enters. The second (step 3) is a function of those; of the set of
opened stage-0 fiber indices (through `V`, and its size through the number of columns); of `eta`
and the ring-switching `alpha`; of the word coordinates `z[6 .. 6 + f0 + c]` of each claim's
point, `2^c` the columns (9 for 8 uniform rows and 8 for 16, at `2^27` bits); and of the word
claim's indices and weights. It does not read: the table; a claim's six bit coordinates, its
higher word coordinates or any claimed value; the lane values; the coins of later stages; the
final polynomial; the grinding nonce. It fails for the plain fold (`beta = 0`), for a claim at a
cube point, and when a row is too short (all three are tests).

*Failure counts* [M: counts, so the machine does not matter; hbox, release, the example's
`check` mode, each draw with fresh claim points, word-claim weights, coins and opened fibers;
the small shapes on the Mac by `route_i_failure_rate_at_small_shapes`]:

| shape | uniform rows | claims, word claim | draws | failures |
|---|---|---|---|---|
| 2^21 bits (`f0 = 5`, 179 queries) | 8 of 32 | 1, yes | 4,000 | 0 |
| 2^21 bits | 16 of 32 | 1, yes | 4,000 | 0 |
| 2^21 bits | 8 of 32 | 2, yes | 500 | 0 |
| 2^20 bits (127 queries) | 8 of 32 | 1, yes | 1,000 | 0 |
| 2^22 bits (181 queries) | 8 / 16 of 32 | 1, yes | 1,000 each | 0 |
| 2^26 bits (`f0 = 6`, 88 queries) | 8 / 16 of 64 | 1, yes | 500 each | 0 |
| 2^27 bits (117 queries) | 8 / 16 of 64 | 1, yes | 500 each | 0 |
| 2^27 bits | 8 / 16 of 64 | 2, yes | 300 each | 0 |
| 2^27 bits, `Qrom128` (174 queries) | 8 of 64 | 1, yes | 200 | 0 |
| 2^17 bits, one stage of fold 4, 1 to 8 opened fibers | 9 of 16 | 1, no | 4,000 | 0 |
| the same | 10 of 16 | 1, yes | 4,000 | 0 |
| 2^18 bits, the same stage | 11 of 16 | 2, yes | 4,000 | 0 |

26,300 draws, none failing. That bounds the failure rate of a shape with 4,000 draws below
`7.5e-4` at 95% confidence and says nothing finer: the conjecture that it is negligible (the
ranks fail on the zero set of determinants over `GF(2^64)`) is route (ii), and is not shown by
a sample.

*Cost of one check* [M, counted with `--features opcount`; carry-less 64-bit products, every
field product included]:

| table, uniform rows | products of the check | of which `GF(2^64)` products (the elimination and the family's views) | the transparent opening's products | check / opening |
|---|---|---|---|---|
| 2^27 bits, 8 of 64 | 74,787,538 | 33,191,778 | 448,183,833 | 16.7% |
| 2^27 bits, 16 of 64 | 50,659,542 | 31,965,797 | 448,183,833 | 11.3% |
| 2^26 bits, 8 / 16 | 65,126,764 / 48,183,704 | 33,150,219 / 31,958,294 | 349,570,416 | 18.6% / 13.8% |
| 2^21 bits, 8 of 32 | 66,923,126 | 30,648,801 | 3,068,709 | 21.8 times |

The check's cost does not depend on the table: it is set by `320 K + 20 f0` (an elimination of
about 28 M products for one claim) and by the rows and columns it works on. At `tree 13`'s size
it is a sixth of the opening's field work; on a small table it is the whole cost of the opening
many times over, which is one more reason small hiding tables are not this opening's case
(5.4). Before the transpose it was 590 to 730 runs of the first stage, 535 to 849 ms on the
Mac's dev profile; the same profile and machine now take 31 to 42 ms [M, load 18, one run of 16
draws; not a timing]. No times were taken on hbox: its 1-minute load was 7 to 35 throughout. For
orientation only, one release run at load 9 printed 154.2 ms for the opening with its check and
27.2 ms for the check alone at `2^27` bits with 8 uniform rows, against 154.1 ms for the
transparent opening of the same size.

*Two findings.* Constant syzygies, which exist from eleven rows on, do not span the rounds (80
of 100 words at 16 rows): the check takes generators of every syzygy of degree at most
`N0`. And route (ii)
would need the two ranks as nonzero polynomials: the entries are `GF(2^64)` limbs of products of
the coins, so a Schwartz-Zippel bound is over `GF(2^64)` with a degree in the thousands, a
statistical error near `2^-50` and not `2^-320`, unless the argument is redone over the
challenge field; one explicit choice of coins at which both ranks hold symbolically is the
missing witness.

*Not covered by the linear argument:* the stage-0 Merkle siblings (hashes of unopened fibers;
each has at least `64 (2^s - q)` uniform bits a data row behind it, a random-oracle argument), and
Fiat-Shamir.

**In Lean** (core Lean, standard axioms, the default target built whole on bb2, 935 jobs,
spec-locked; an instance and a tooth for each statement).
`Dsig/Crypto/OpeningMask.lean` (`42225023`, `01546420`): the three steps as named hypotheses
on additive maps `Fib`, `S`, `LR` (`PadsReachFibers`, `RowsReachStage`, `KernelReachesEarly`,
the last with the premise `Fib x = 0`, `S x = 0` that the relation above forces), their
composition `masked_of_three`, the translation of the uniform words with its inverse
(`two_tables_one_view`, `shift_view`, `shift_shift`, `one_translation_per_data`), the step from
one degree bound to the next for the pencil (`reaches_succ`, `reaches_mono`), and step 2 from
the pencil's reach: `rowsReach_of_reaches` and `rowsReach_of_reaches_le` derive
`RowsReachStage` from `Reaches C0 C1 N0`, `N0 <= N`, given that a table with zero fibers has
`S x = V T` for a `T` of `N + 1` coefficients (`hfac`, the factor theorem) and that `S` of `V e`
on the uniform rows is `V` times the pencil's product (`hstage`). Both are discharged in a
six-word model for every opened point and data weight (`six_affine_rowsReach`); with plain
weights on the uniform rows the reach fails and so does the conclusion
(`six_plain_not_rowsReach`, `six_plain_not_reaches`), which is
`five_uniform_rows_are_one_element_short_under_the_affine_fold` in miniature.
`Dsig/Crypto/OpeningPads.lean` (`5a752377`): step 1 for `2^s` opened points. `mlRead` is the
multilinear read of a pad block (tied to `FiberPads` by `mlRead_one_char_two` and
`padFactor_eq_padWeight`); `mlRead_reaches_novel` is the change of basis to
`PadsInterpolation`'s novel basis; `pad_block_interpolates` takes `2^s` pad words to any
targets at `q <= 2^s` distinct points with nonzero pad factors, by Newton interpolation
(`PadsInterpolation.interpolate`, `inSpan_of_poly`); `block_pads_reach` is `PadsReachFibers`
for a table of rows with a pad block each. Teeth: equal points, a zero factor, one point too
many, a zero normalization, a coordinate equal to `1`.

It leaves as hypotheses, with what each needs: that the pad factor is not zero on the coset
(the additivity of the subspace polynomial in characteristic 2, which `PadsInterpolation` does
not have; the Rust test `the_coset_code_is_the_table_at_the_shifted_points` checks it
exhaustively at one shape); that the opening's fibers are `blockFib` for first-stage rows (the
composition of subspace polynomials across the first fold); `hfac` and `hstage` outside the
six-word model; the two ranks (the prover's check); that the opening's messages are those
additive maps (Rust: `the_model_is_the_opening`); the hashes and Fiat-Shamir.

Tests (`dsig-binfield`, `pcs::fiber_pads::`): `the_coset_code_is_the_table_at_the_shifted_points`,
`a_word_claim_is_proved_in_the_one_sumcheck_and_refused_when_false`,
`the_transposed_rounds_are_the_rounds_of_the_first_stage`,
`the_family_is_in_the_kernel_and_its_views_are_the_first_stage` (both fail when a scale of the
transpose or the row's monomial is changed: tried),
`where_the_general_position_check_passes_elimination_explains_the_whole_view`,
`the_general_position_check_refuses_degenerate_coins_and_short_layouts`,
`a_table_with_uniform_words_opens_and_verifies_at_a_plan_size`, and by name (`--ignored`)
`a_table_with_uniform_words_opens_and_verifies_at_the_sizes_of_tree_13`,
`route_i_failure_rate_at_random_coins`, `route_i_failure_rate_at_small_shapes`.

**At the sizes of `tree 13`** [M: `examples/zk_opening_profile.rs`, modes `uniform`, `plain`,
`ligero` and `check`; hbox, release, `-C target-cpu=native`; sizes, digests and counts do not
depend on the machine]. A seeded random table, one evaluation claim, and for `uniform` a word
claim on the limbs of a bank of 833 slots (950 at `2^26`) in row 0 after its pad block; the
opening verifies, a changed claim value and a changed word value are refused, and so is a word
claim the committed table does not satisfy (`Sumcheck` when the prover opens the committed
table under it; `FinalPoly` when it runs the sum-check on a table that satisfies the claim and
opens the committed code, in `a_table_with_uniform_words_opens_and_verifies_at_the_sizes_of_tree_13`,
both sizes and both row counts).

Proof bytes by part, `Classical128`:

| | proof | framing, lanes, sum-check, inner roots, final | fibers by stage | siblings by stage | data capacity |
|---|---|---|---|---|---|
| 2^27, 8 uniform rows of 64 | 276,536 B | 60 + 2,560 + 2,640 + 100 + 20,520 | 59,904 + 32,760 + 31,480 | 59,550 + 42,000 + 24,950 | 87.2% |
| 2^27, 16 of 64 | 274,546 B | the same | 59,904 + 32,760 + 32,440 | 58,700 + 41,150 + 23,700 | 74.7% |
| 2^27, transparent | 274,786 B | the same | 59,904 + 32,760 + 31,480 | 58,950 + 41,400 + 24,400 | |
| 2^27, ZK-Ligero `Everyday80` | 795,837 B | | | | |
| 2^26, 8 of 64 | 210,878 B | 60 + 2,560 + 2,480 + 100 + 20,520 | 45,056 + 24,640 + 10,400 | 46,700 + 33,500 + 24,850 | 86.8% |
| 2^26, 16 of 64 | 209,398 B | the same | 45,056 + 24,320 + 10,440 | 46,250 + 33,150 + 24,450 | 74.4% |
| 2^26, transparent | 214,188 B | the same | 45,056 + 24,640 + 10,560 | 47,800 + 34,600 + 25,800 | |
| 2^26, ZK-Ligero `Everyday80` | 593,133 B | | | | |

Every part the queries do not choose is equal, byte for byte in count, to the transparent
opening's; the rest differs by which fibers the queries opened (the Mac's run of the same sizes
with other seeds gave 280,676 and 278,726 B at `2^27`, 211,788 and 212,538 B at `2^26`). The
12-byte trailer is the grinding nonce. At `Qrom128`, `2^27` bits, 8 rows: 387,790 B against
387,940 B transparent (pad blocks of `2^8` words for 174 queries, capacity 86.8%).

Operation counts at `2^27` bits (carry-less products; `Keccak-p[1600, 12]` permutations):

| | commit | open | verify, products | verify, permutations |
|---|---|---|---|---|
| uniform, 8 rows | 176,162,889 | 523,094,266, of which the check 74,787,538 | 913,898 | 5,772 |
| uniform, 16 rows | 176,162,889 | 498,966,270, of which the check 50,659,542 | 914,318 | 5,725 |
| transparent | 176,162,889 | 448,183,833 | 476,378 | 4,266 |
| ZK-Ligero `Everyday80` | 115,868,836 | 216,432,501 | 65,749,008 | 7,577 |

At `2^26`: uniform with 8 rows commits in 167,774,200 products, opens in 414,820,075 (check
65,126,764) and verifies in 1,019,939 and 5,091 permutations; transparent 167,774,200,
349,570,416, 521,099 and 3,480; ZK-Ligero 59,638,948, 108,365,811, 34,092,598 and 6,017. The
commit hashes 1.31 M permutations for the transparent opening and for the uniform one (the
example's draw of the uniform words aside) and 1.19 M for ZK-Ligero; the opening's
permutations are dominated by its 22 bits of grinding (a geometric count: 2.1 M, 1.6 M and 7.7 M in these three runs) and are not
compared. What the word claim costs: the prover 0.12 M products (its weight on 4,165 words); the
verifier 437,520 products, the evaluation of the weights' multilinear extension at seven
products a term (29,168 products in `GF(2^320)`; the terms sit at committed indices with the six
row bits zero, and a verifier that shares those factors would pay one a term), and 1,506
permutations to absorb the terms, which a proof whose transcript already fixes them does not
pay. Against ZK-Ligero the verifier is 72 times fewer products and the prover's opening 2.4
times more, at a higher target (`Classical128` against `Everyday80`). `UniformPlan::commit`
copies the table into committed order one word at a time (157 against 117 ms in the one loaded
run): the slab should lay its table out in committed order and hand `pcs::commit` that.

### 5.6 Direct prefix openings (opt-in)

`PrefixBinPcs::new_direct_hiding` selects `prfpcs/2`. Six fully random rows occupy
the top of the table. Stage 0 is a multilinear fold with weights `eq(r_row, u)`.
The six weights share the nonzero high selector. Their remaining factors are
`eq(r_row[..3])[2..8]`. Expressed in five limbs these give a **5 × 6** matrix.
The same matrix acts on every coefficient. The affine fold of `ZKU1` has
a second coefficient proportional to the evaluation coordinate and cannot use
this test. Its verifier and coin checks are unchanged.

The prefix mask tree commits the lane keys and two independent extension
coefficients per row round. For round k the factor is `a + b (X + X²)`.
Its endpoint sum is zero. A prefix product of earlier challenges scales both
sent coefficients and the running claim sets the linear term. Equation 3 of
`build_otp_slot_weights_and_targets` opens the matching linear combination of
the committed coefficients with both the prefix and suffix products. The
prover rejects zero row challenges and insufficient rank before returning a
proof. Restart from a fresh commitment on refusal.

The five-limb slab API pairs `commit_direct` and `open_direct` with
`new_direct` and `finish_direct`. Its `ZKU2` bytes require explicit
`direct_bytes` and `from_direct_bytes`. Select the backend in the enclosing
protocol before drawing any coins. The logical layout uses the existing
aligned bank and reserved block. Of the sixteen reserved rows, ten are
fixed to zero and omitted from the first tree. The placement of public pieces
and bank slots determines the last data row to encode. A separate tree still commits
the blinders. Compare the **whole** proof, including that tree.

The `zk_slab` word-system and wiring fixture, pinned to Qrom128 in a
single-thread SIMD128 WebAssembly build on x64 V8 (Node 26.13), gave the
following medians. Each size used one warmup then five alternating runs per
mode with seeds 39 through 43. Time includes commitment, the coprocessor
runs, opening and serialization. Bytes count the serialized opening alone.

| Table bits | ZKU1 time | ZKU2 time | ZKU1 bytes | ZKU2 bytes |
| --- | ---: | ---: | ---: | ---: |
| 2^20 | 312.6 ms | 92.2 ms | 102,080 | 131,072 |
| 2^22 | 480.9 ms | 228.3 ms | 172,160 | 210,408 |

The five-by-six check alone took 6.23 µs on the same architecture including
point generation (median of seven groups of 4,000). A phone and a dense
workload may give different results.

A claim batch also shows its final bit evaluation. `batch_reachable` checks
the binary images of a bank pad kernel and the one remaining direction of
the six-row matrix. Both must reach 320 bits. It uses multiples of the
opened columns' vanishing polynomial for both. The first check permits
bank-row corrections, and the second restores the public evaluation
without disturbing the folded polynomial. These checks are additional to
the five-limb rank test.

`Dsig.Crypto.UniformChar2MaskHvzk` proves the round identities and a
fixed-coin split-tape coupling under its stated hypotheses.
`ConstantFold.finiteRowsReach` gives the constant matrix correction on finite
tables for any shared linear encoding, preserving all opened fibers. Connecting all
the restricted tape coordinates, the batch checks and the exact byte
verifier to that experiment remains open. Pinned verifiers and collaborative
proofs continue to use their existing modes.

## 6. A zero-knowledge statement for what ships

For a proof made of `run_hidden` coprocessors: (a) `HiddenAlgebra.view_shift`/`shift_shift` per
coprocessor run; (b) the batch's masked sum-check, `ZkSumcheckChar2.
char2_masked_sumcheck_simulator_bijection`, with claim and final value now functions of public
parts; (c) a hypothesis `OpeningZk`: the opening's view is determined by the queries, their values,
`rho`, `mu_blind` and coins independent of the table. (a) and (b) are proved; (c) is the open
obligation for either opening. For the proposed one it is section 5.1's linear algebra, of which
Lean has the two identities (`FiberPads.lean`) and the tests have instances; the general
statement (any `2^s` positions, the rows' span, general position or the prover's check of it) is
not written. For proofs that still run twins, `ZkSpine.lean` models an older slab (ledger Z-1) and nothing
changes until the twins go.

## 7. Open, and not done

* Tiled layouts are refused by `run_hidden`; the hiding openings commit the table whole (section
  3a says what lifting it takes and why it waits for the batch).
* The transparent proof bytes are unchanged by construction (`Tx::plain`, `Plain`); the check is
  the gate's `sem_vm` and slab suites, not a byte pin.
* `sem_vm`'s hiding mode still refuses field rows, static reads, table reads, aligned ports and
  carried inputs (`refuse_fields_in_zk`), and its links, multiplier and wiring are twins.
* 2026/2880 and 2026/391 are not read.

Tests of the opening experiment (section 5.1): `dsig-binfield` `pcs::fiber_pads::`
`the_model_is_the_opening`, `a_low_end_block_does_not_reach_the_fibers_of_the_message_subspace`,
`the_three_layouts_explain_two_to_the_s_opened_fibers_and_no_more`,
`five_uniform_rows_are_one_element_short_under_the_affine_fold`,
`a_shift_of_the_uniform_words_explains_stage_one_and_the_fibers_of_another_table`,
`uniform_rows_in_general_position_explain_the_lanes_and_the_first_rounds`.

Tests of the word rows on the layer: `dsig-slab` `word_ops::tests::`
`the_word_coprocessors_run_hiding_on_their_transparent_segments`,
`a_false_row_is_refused_hiding_and_accepted_without_the_outer_final_check`,
`a_changed_element_of_a_hiding_word_proof_is_refused`,
`the_pads_of_one_table_explain_the_view_of_another`; `hidden::tests::`
`the_hidden_quadratic_rounds_are_the_transparent_ones`; `panzk-zkvm` `sem_vm::tests::`
`the_hiding_word_rows_refuse_a_false_row_and_a_changed_proof`,
`a_hiding_call_cannot_read_an_unconstrained_lane`, and the hiding scenarios of `tests/sem_vm_v2.rs`
(5, 7, 8, 9). Lean: `HiddenAlgebra.quadNext_eq`, `Hid.eval_quadNext`.

## 7a. An outside review (2026-12-12), unverified here

A different model, working from a clone at `a774fe46`, reviewed the layer and the single opening.
Its reports are `docs/review/2026-12-12-astra/report-t3a-hidden-layer.md` and
`report-t3b-uniform-opening.md`. They are claims, source-reviewed and not run: whoever takes
section 8 item 5 reads both first and reproduces each point before building on or against it.
What they say, in their own ranking:

* **The layer** (t3a): no soundness failure found. One latent zero-knowledge boundary failure:
  `run_hidden` checks only the counts of sends and products, and `HiddenProof<P>` is labelled a
  hiding proof for every `P`, so a coprocessor that pads every field element can still reveal a
  witness bit in its proof's shape or metadata. No such leak in the three present users.
* **The opening** (t3b): keep the prover's general-position check. For the first rank the failure
  probability "exceeds 2^-128 at eight rows, exceeds 2^-65 at ten, and is below 2^-252 from
  sixteen on", so eight uniform rows cannot carry a 2^-128 argument that counts a rejection as a
  loss. The second rank "needs a statement about the inputs": some accepted shapes and point
  descriptions have success probability zero even with fresh coins, so the number of claims must
  be checked before retrying. The Lean hypothesis H3 of `OpeningMask.lean` needs a domain
  restriction for word claims. The check's predicate is public on replay, and retries bias the
  coins without changing the law of the linear view under its stated hypotheses; hashes and
  Fiat-Shamir are outside that argument.

## 8. What remains, for the next agent

Written for someone who has not read the conversations behind this note. Paths are from the
repository root; line numbers are at `57d227f1` and will drift, so each item names the symbol
too. Read sections 0, 3, 3a and 5 first. The numbers to measure against are section 3a's
(hbox, 8 threads, `Everyday80`, `sem_vm_bus_profile tree zk 13` and `merkle zk 512`), and the
binaries for "before" (`profile.base-461f2f01`) and "word rows on the layer"
(`profile.layer-words`) may still be in `/home/hbox/lanes/dww-lane-hiding-design/bin`.

**How a coprocessor goes onto the layer** (do this the same way each time). Implement
`dsig_slab::hidden::Coprocessor` for the *transparent* coprocessor: its prover sends through a
`Tx`, its verifier is generic in `A: Algebra` and states every check with `A::zero`
(`dsig-v2/crates/dsig-slab/src/hidden.rs`; worked examples `adjacent_link.rs:695`,
`word_ops.rs:3955`, `4202`, `4570`). `CoProver`/`CoVerifier` become delegations with `Plain`.
Then the caller swaps the twin for `ZkSlabProver::run_hidden` / `ZkSlabVerifier::run_hidden`
(`dsig-slab/src/zk.rs:1257`, `1649`) on the transparent segment and drops the twin's blinding
segment from its layout. Tests to copy: `hidden::harness::{run, refusals, one_view_two_witnesses}`
gives the round trip, the refusal with its check off, and two witnesses under one view. The
transparent transcript must not change: the control is the gate's transparent suites
(`scripts/check.py run 'bash scripts/fast_gate.sh' --with <path>...`), not a byte pin.

1. **The wiring and the multiplier of `sem_vm`'s hiding mode.** Twins: `WiringZk`
   (`dsig-slab/src/wiring.rs:2241`, the masked sum-check over the whole table at `2654` on) and
   `IntMulZkCo` (`dsig-slab/src/intmul.rs:1238`, 36 masked sum-checks). Callers in `sem_vm`:
   `panzk/crates/panzk-zkvm/src/sem_vm.rs` `prove_zk` (`3561` to `3587`) and `verify_zk` (`3715`,
   `3723`), layout in `build_zk_systems_and_layout` (`2884`, the multiplier at `2976`). Measure
   against: wiring 187 ms hiding and 0.1 ms transparent, `tree 13`; the multiplier is not in
   `tree` or `merkle`, so pick a workload with `MulU64` rows before starting. Blocked by
   nothing. `WiringZk` has many other callers (below); only `sem_vm`'s moves.
2. **The pointer link.** Twin: `PointerLinkZkCo` (`dsig-slab/src/pointer_link_zk.rs:147`).
   Callers: `sem_vm.rs` only (`exec_zk_link` at `2770`, the arena and hash links at `2782`,
   blinding sizes at `2814`). The transparent link became "ports as rows" in `4eac8a8f`
   (`pointer_link.rs`, `notes/pointer-link.md`), so the padded values per link no longer grow
   with the ports. Measure against: call link 416 ms and arena link 309 ms hiding, 44 ms and
   23 ms transparent, `tree 13`; three links of about 100 ms each at `merkle 512`. Keep
   `a_hiding_call_cannot_read_an_unconstrained_lane` (`sem_vm.rs`, tests) passing: it is the
   forgery of 2026-12-10. This is the largest single gain left: the two links and the wiring are
   912 ms of `tree 13`'s 1,599.
3. **What `sem_vm`'s hiding mode refuses** (`refuse_fields_in_zk`, `sem_vm.rs:2862`): field
   rows, adjacent ports, static reads, table reads, aligned ports and carried inputs. The
   adjacent link is already on the layer in every variant (`adjacent_link.rs`), so adjacent
   ports, static reads and table reads need only `prove_zk` to run it under `run_hidden` and
   the refusal lifted, with a test each. Field rows need `BinExtMulCo`
   (`dsig-slab/src/binext_mul.rs`) on the layer; its twin `BinExtMulZkCo` (`1725`) proves one
   lane in its own segment and is not what a region's lanes need. Aligned ports and carried
   inputs need `aligned_link.rs` on the layer. The in-place Keccak permutation
   (`keccak_in_place.rs`) is the fourth feature the brief named; the sponge runs as
   `SimdWordAndCo` today. Say for each which did not come for free and why.
4. **The remaining twins and who holds each.** `WordAndZkCo` (`word_ops.rs:4729`):
   `slab_circuit.rs`, `dsig-compress` (`labinius71.rs`, `slab_circuit_slbz`), `panzk-zktls`
   (`lib.rs`, `schedule_circuit.rs`), `panzk-zkvm` (`bundle.rs`, `layerless_spine.rs`).
   `WiringZk`: those and `panzk-xorand`. `IntMulZkCo`: `slab_circuit.rs`, `dsig-compress`,
   `panzk-zktls`, `bundle.rs`, `sem_vm.rs`. `ChannelZkCo` (`channel.rs:2272`):
   `pointer_link_zk.rs` and tests. `TwistZkCo` (`twist.rs:207`): `panzk-zkvm` `zk.rs`,
   `bundle.rs`. `SelfShoutZkCo` (`self_shout.rs:670`), `ShoutZkCo` (`shout.rs:900`):
   `slab_circuit.rs`, `dsig-compress`. `CircuitZkCo` (`circuit.rs:388`): tests only.
   `BinExtMulZkCo`: `sem_vm.rs` imports it. All but `sem_vm` are deployed paths (onion stamps,
   cap-fold, the passkey, zkTLS, the layerless spine, slab circuits): moving one changes its
   proofs and invalidates stored commitments that contain blinding rows, so each is ember's
   word. A twin is deleted when its last caller has moved. From the passkey lane: half of the
   passkey's 2^19-bit binary table is the XOR-AND gadget's uniform upper half, there to hide
   one claim value; a hidden claim (`Blinding::Pad`) removes it and about 14.7 KB.
5. **The single opening, the padded claim batch and tiling in hiding: one piece of work**
   (sections 5.3, 5.5). *Done, at the level of the opening:* the decisions (layout (B) on a
   coset, route (i), uniform rows a parameter); the domain offset and the word claim in
   `pcs.rs`, transparent bytes unchanged; the layout and the prover's check, `pcs_uniform.rs`,
   the check by the stage's transpose, with its failure count and its cost; the real-size run
   (5.5); steps 1 and 2 of the argument in Lean with their remaining hypotheses named.
   *Waits for the wire switch* (`wire.md` 9: the slab's absorbs, `claim_batch.rs` and the
   coprocessors are rewritten there, so this is written once, after its flip F):
   (c) in `dsig-slab/src/zk.rs` a third `ZkPcsMode` that builds a
   `dsig_binfield::pcs::uniform::UniformPlan`, has `layout.rs` keep `plan.reserved_blocks()`
   free and place the pieces and the bank in the rest (tiling by public counts; the bank where
   its table indices share few set bits, for example in row 0 just after the pad block, which is
   also where the verifier's evaluation of the word claim is cheapest), lays the table out in
   committed order (`plan.code_index`), commits it, runs the claim batch (`claim_batch.rs`) with
   its messages through a `Tx`, reveals the batched evaluation in the clear, folds every linear
   query on the bank into one `WordClaim` (slot `j`, limb `l` at weight `coefficient_j Y^l`) and
   opens with `plan.open`; on `UniformError::GeneralPosition` the prover draws new uniform words
   and starts again, and `run_hidden`'s refusal of tiled layouts goes. Then `sem_vm`'s
   `prove_zk` / `verify_zk` behind a selectable mode, the two existing openings untouched; the
   refusal tests with their check off and two witnesses under one view at the level of the whole
   proof; `tree 13` and `merkle 512` against sections 3a and 5.4.
   *What the switch changes for it* (read `wire.md` 2.3, 5 and 9.3 first):
   * The coset is the one domain. `UniformPlan::new` then takes the transparent parameters of
     the size as they are and its `on_coset(1 << d0)` goes, with the `/coset` suffix of the
     descriptor (the offset is a descriptor word). A hiding table's commitment is then the
     transparent commitment of the same words: only the layout differs. The tests that compare
     the two domains (`the_model_is_the_opening`, `a_word_claim_is_proved_..`, both on
     `Domain::Subspace` and `Domain::Coset`) keep their subspace half only if offset zero stays
     constructible; the layout tests on `symbol_weights` do not depend on it.
   * Labels and lengths go. `bind_pcs_statement` today absorbs the word claim as
     `binpcs/word_claim` (a count), `binpcs/word_terms` (index and weight bytes) and
     `binpcs/word_value`. A bare opening after the switch absorbs, after the point claims, a
     count of terms, then per term its index (one word) and weight (five words), then the value
     (`wire.md` 2.3). An opening inside a proof binds nothing (`BoundStatement`, 9.2 E3) and
     starts on a block boundary: so `UniformPlan::open` and `verify` take what `pcs::open` and
     `pcs::verify` take then, and the hiding slab must itself have absorbed whatever fixes the
     word claim. As `hidden.rs` builds its queries today (section 3), the bank's place is in the
     layout words, a query's coefficients are functions of coins the transcript already holds,
     and its value is one the verifier computes from public values and those coins: none of the
     three is a prover's message, so none is absorbed again. If a later design lets the prover choose a term or send a value, that value is
     absorbed where it is sent.
   * The restart on `GeneralPosition` is from the header: the root is the header's last item
     (2.3, item 7), and new uniform words are a new root.
   * Digests are 48 bytes and the opening has two encodings. Proof bytes follow the
     transparent opening's (`bytes_with`); at `2^27` the siblings' 124,750 B become about
     119,760 B [E]. The canopy-path encoding sends each query's siblings with repeats: they are
     hashes of the same unopened subtrees, so the argument about siblings is the merged
     encoding's, to be said in the review.
   * `OpeningCoins` keeps its meaning (`queries` the distinct opened stage-0 fibers), however
     the indices are drawn.
   *Also open:* route (ii), which would remove the check (0 failures in the draws of 5.5; the
   check costs a sixth of the opening's field work at `2^27` bits and many times the opening on
   a small table); plan rows for small tables (nothing below about `2^20` bits holds its pad
   block at the transparent rows); the Lean hypotheses listed in 5.5; the hostile review. It
   invalidates nothing while only `sem_vm`'s hiding mode uses it.
6. **The Lean statement for what ships.** Have: `Dsig/Crypto/HiddenAlgebra.lean` (the layer:
   `view_shift`, `shift_shift`, `Hid.query_iff`, `product_check_sound`, the quadratic rounds),
   `Dsig/Crypto/FiberPads.lean` (the opening's two identities),
   `ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection` (the masked batch). Missing, in
   the order they are worth: the view of a whole proof as the product of per-coprocessor views
   and the batch's (prose in section 6); the opening's view for `2^s` positions and `J` rows
   (section 5.1's linear algebra, which needs a rank or span notion; ember allows Mathlib where
   the mathematics is involved; the composition of its three steps is
   `Dsig/Crypto/OpeningMask.lean`, with step 2 from the pencil's reach, and step 1 for `2^s`
   positions is `Dsig/Crypto/OpeningPads.lean`; section 5.5 lists what they leave as
   hypotheses: the pad factor on the coset, the factor theorem and the stage's linearity in
   general, the two ranks, the hashes); `Dsig/Crypto/ZkSpine.lean` still models the older slab (drift
   ledger Z-1) and should be replaced, not extended. Fiat-Shamir is a hypothesis throughout.
   Another prover is reserved for the full simulator; coordinate before starting it.
