# What hiding should be

2026-12-12, lane `lane-hiding-design`. Tags: **[M]** measured (machine and run stated), **[C]** counted
from code at `668f241b` plus this lane's files, **[E]** estimated (derivation stated).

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
Next, in order: the single opening for `sem_vm`'s hiding mode (section 5; ember: prototype, test,
mechanise the mask argument, measure, then decide), the wiring and the multiplier, and the pointer
link once lane-structure's "ports as rows" lands (one link sum-check to pad instead of one per
port). The twins are deleted as their callers move; deployed callers move on ember's word.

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

| `tree 13` | before (`6a9d481b`) | word rows on the layer | transparent (`Classical128`) |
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

## 5. The opening: which should exist

Both hiding openings do (2) and (3); they differ in cost. bb2, Everyday80, `tree 13` (2^28 bits),
8 threads [M, `recursion.md` 1.8]: Ligero commits in 0.36 s and opens in 0.52 s, proof 1.56 MB,
verifier 8.48 M products; coset BaseFold commits in 5.5 s and opens in 6.5 s, proof 0.61 MB,
verifier 172 k products, 2.5x the memory. BaseFold's cost is its mask: a second, independent
message `omega` of `GF(2^320)` elements as long as the table, five sixths of the committed bytes.

**Proposal (ember's decision; nothing here is built).** The hiding opening should be the
transparent `BinPcs` on a table that also holds the bank, `q 2^f0` uniform words at the low end
(the queried fibers' pads), and `J >= 5` uniform rows of the first fold stage (the mask), with the
messages sent before the first fold completes padded by the bank and the bit claim reduced by the
trace layer. Argument for the mask [E, not mechanised]: after the first stage of arity `f0` the
folded message is `sum_u eq(r, u) P(u, .)`; with `J` uniform rows whose weights `eq(r, u_j)` span
`GF(2^320)` over `GF(2^64)` it is uniform, and conditioned on the `q` opened fibers it stays
uniform on its coset, because the kernel of "encode and read `q` positions" over `GF(2^320)` is
the kernel over `GF(2^64)` tensored up. Everything after stage 0 is a function of that message.
Cost [E]: `J / 2^f0` more table (8/64 at `f0 = 6`), `q 2^f0` words of pads, proof and verifier
those of the transparent opening plus the bank's folded weight; soundness is the transparent
opening's own accounting and Lean (`BinPcsPlan`, the affine fold), which the hiding openings do
not have. It would replace both `zk_ligero.rs` and `zk_basefold.rs`. It changes every hiding
proof and invalidates stored coset ZK-BaseFold commitments; it needs a first fold stage of arity
`f0` in the plan table, which is `dsig-binfield`'s policy. Until it is decided: keep both, Ligero
as the default (prover time), and do not move coset ZK-BaseFold to the affine fold on its own,
since this proposal would retire it.

The cheapest experiment that could show the proposal wrong: in a test, commit a table with mask
rows through plain `BinPcs`, open at a point, and check on two tables that the stage-1 message
and the opened fibers are explained by a shift of the mask rows and pads (the analogue of
`the_pads_of_one_witness_explain_the_view_of_another`). Not run.

**A correction to the fiber pads, by analysis, not yet tested** [E]. `BinPcs` encodes the table's
Möbius transform, so the symbol at a domain point `x` is the table's multilinear extension at
`(W_0(x), .., W_{k-1}(x))`, the normalised subspace polynomials. For `x` in the first `2^k` points
of the domain (a fraction `rho` of the positions) that point has a `1` at the top coordinate `t`
of `x` and zeros above it: the symbol reads only the table's words `[2^t, 2^(t+1))`. Uniform words
at the low end of the table therefore hide the queried fibers everywhere except on that fraction.
The pads have to be one block of `q 2^f0` words at the low end of each level `[2^t, 2^(t+1))`,
about `k - log2(q 2^f0)` blocks (about 1% of a 2^27-bit table, more than a 2^17-bit table holds),
or the code has to be evaluated off the first `2^k` points, which is what coset ZK-BaseFold's
"disjoint coset" is and is not the transparent opening as it stands. Likewise the `J` uniform rows
cost `J / 2^f0` of the table whatever the level structure. The prototype has to settle these with
the test above before anything else; ember's answer to the proposal is "prototype and test first".

## 6. A zero-knowledge statement for what ships

For a proof made of `run_hidden` coprocessors: (a) `HiddenAlgebra.view_shift`/`shift_shift` per
coprocessor run; (b) the batch's masked sum-check, `ZkSumcheckChar2.
char2_masked_sumcheck_simulator_bijection`, with claim and final value now functions of public
parts; (c) a hypothesis `OpeningZk`: the opening's view is determined by the queries, their values,
`rho`, `mu_blind` and coins independent of the table. (a) and (b) are proved; (c) is the open
obligation for either opening and would be discharged by section 5's argument for the proposed
one. For proofs that still run twins, `ZkSpine.lean` models an older slab (ledger Z-1) and nothing
changes until the twins go.

## 7. Open, and not done

* Tiled layouts are refused by `run_hidden`; the hiding openings commit the table whole (section
  3a says what lifting it takes and why it waits for the batch).
* The transparent proof bytes are unchanged by construction (`Tx::plain`, `Plain`); the check is
  the gate's `sem_vm` and slab suites, not a byte pin.
* `sem_vm`'s hiding mode still refuses field rows, static reads, table reads, aligned ports and
  carried inputs (`refuse_fields_in_zk`), and its links, multiplier and wiring are twins.
* 2026/2880 and 2026/391 are not read.

Tests of the word rows on the layer: `dsig-slab` `word_ops::tests::`
`the_word_coprocessors_run_hiding_on_their_transparent_segments`,
`a_false_row_is_refused_hiding_and_accepted_without_the_outer_final_check`,
`a_changed_element_of_a_hiding_word_proof_is_refused`,
`the_pads_of_one_table_explain_the_view_of_another`; `hidden::tests::`
`the_hidden_quadratic_rounds_are_the_transparent_ones`; `panzk-zkvm` `sem_vm::tests::`
`the_hiding_word_rows_refuse_a_false_row_and_a_changed_proof`,
`a_hiding_call_cannot_read_an_unconstrained_lane`, and the hiding scenarios of `tests/sem_vm_v2.rs`
(5, 7, 8, 9). Lean: `HiddenAlgebra.quadNext_eq`, `Hid.eval_quadNext`.
