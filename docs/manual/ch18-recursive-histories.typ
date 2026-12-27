#import "_style.typ": *

= Recursive payment histories <ch-recursion>

A stranger receives a claim about a payment book. Starting with a million
units, the payer now has 999,003, the recipient has 954, and the book has
collected 43 in fees. The sum checks out. Did all 32 invocations follow
the agreed program? Did the last four extend the history the recipient
accepted yesterday? Which successor did the Lair publish?

Each question requires something different from the stranger. For the
first, a verifier with the registered program, initial and expected final
commitments and count can check one recursive receipt. For the second,
the recipient needs an independently retained checkpoint and its own
record of the new requests. For the third, an observer needs evidence
from the particular authority that orders changes to this book. Two
histories can each pass the first test and compete for the same funds.

== Giving a history a name

Consider the smaller account in the payment fork test. A single payment
of 17 takes the payer from 100 to 82 after the unit fee. Another payment
of 23 leaves 58. A second entry point performs both transfers in one
invocation. It reaches exactly the same account root. A count distinguishes
those plans, yet even a count of two leaves the order of 17 and 23
undecided. A recipient who acted on the intermediate balance needs the
order too.

The recursive endpoint compiler in `word_ivc/sem.rs` gives each invocation
a *frontier*, a pair of four-word values. Write $s_i$ for the account
root after $i$ calls and $h_i$ for the history digest. Here $H$ consumes
two groups of four 64-bit words in order and returns four words using the
registered TurboSHAKE12 sponge. With entry number $e_i$, arguments
$x_i, y_i$ and fixed fuel cost $f_i$, the three links for one call are

$ C_i &= H(s_i, h_i) \
  h_(i+1) &= H(C_i, (e_i, x_i, y_i, f_i)) \
  C_(i+1) &= H(s_(i+1), h_(i+1)). $

The new history absorbs the entire incoming commitment. Reversing the
two payments changes the first balance from 82 to 76. Even when the
balances converge at 58, two different ordered histories of equal length
with the same final commitment would give conflicting hash openings.
The initial $h_0$ is the journal registration digest. It
binds the application domain, genesis, admission rule, the leaf, Step
and ordinary Join key digests, book, effective sponge and channels.

There is a second obligation hidden in these equations. Anyone can choose
a fictitious $s_(i+1)$ and compute all three hashes. The chosen program
must establish the transaction that connects $s_i$ to $s_(i+1)$.

== The payment step inside Sheetpan

The Lean source `PaymentBook.lean` supplies two SemVM regions. Both read the
balances, a fee counter, a reserved zero and four owner words from the
Arena. Each transfer guards against zero amount, arithmetic wrap and
insufficient funds. It credits the recipient, charges one extra unit to
the payer and advances the fee counter. The paired entry repeats the
checks on the resulting balances. The single entry requires its unused
argument to be zero.

Each account root hashes the book's domain word, the two balances, the
counter and the same owner words. The region returns a pointer to a
two-cell allocation containing $H(s_i, s_(i+1))$. This convention makes
both endpoints visible to the relation. A generic SemVM pre-root used
for failure recovery would leave the contents of the starting Arena
unaccounted for.

Following #link(<ch-compiler>)[Chapter 17], the compiler embeds both
emitted word systems. Issuer and receiver independently load the book,
override its default Keccak256 with TurboSHAKE12 and register entries
0 and 1 with four live lanes using `EndpointIvc::register`. They supply
the key, domain and initial account root to `EndpointJournal::inductive`.
A key for the single entry alone gives a different registration.

Each enable word must equal its one-bit rotation, so all its bits agree.
Pairwise exclusion and odd parity select exactly one region. It must
succeed with the prescribed fuel, read the sequential cells and return
the prescribed allocation. The two payment regions share three one-block
hash ports. Slot $j$ serves request $j$ of the selected region. The three
frontier links bring the total to six per invocation, or 24 per four-call
block. `CycleHashBank.payment_iff` proves equivalence to the padded
relation under the selector and three-request conditions. The test
`shared_payment_hashes` checks the capacity and perturbs the routing.
The previous layout reserved 36 slots. The saving of one third is a
count of hash slots, with no timing claim.

=== The SCYC receipt

The verifier in Sheetpan's `transition/prefix/cycle.rs` reads a
`SCYC` frame. A leaf represents the empty segment and has count zero.
A Step adds one block to a segment. A Join adds one to the sum of its
children's counts. Two nonempty segments must meet. An empty child
leaves the other segment unchanged. The tree registration has
a Step key and two binary Join keys, one for separate openings and one
for a shared opening, besides the leaf key.

A fresh issuer extends a segment with its previous node count, ending
frontier and receipt, plus the new witnesses. It can do this without a
native verdict on the previous proof or an archive of earlier Arenas.
The receiver supplies its own expected count. `Cycle::verify` checks
the count, key selection, proof and terminal scalar.
`EndpointIvc::verify` compares the resulting nine words to the
nonempty mask and both expected frontier commitments. It makes no
comparison with the separate digest of the execution tree.

For eight straight appends, 32 calls mean eight Steps and a
node count of eight. A tree that instead joins two four-block segments
has count nine. The journal's `verify_extension` checks a 32-bit
cumulative call count divisible by the lane count and asks for that
quotient in nodes from genesis. Its separate `verify_joined_extension`
requires a request split into two nonempty block-aligned pieces.
It folds both from the current checkpoint and checks one receipt for
the outside endpoints and the node count including one extra Join.
The receiver does not pin where the proof tree branches.

== Eight issuers and one final verifier

The generator in `src/lair/tests/journal.rs` numbers calls from zero.
It sets $x_i = 17 + (3i mod 11)$ and adds a second transfer of 23
whenever $i mod 3 = 1$. Both entries cost two fuel units. The first
block therefore pays 17, then the pair 20 and 23, then 23, then 26.
The recipient gains 109 and the payer loses 114.

#figure(
  manual-table(
    (0.75fr, 1.16fr, 1fr, 0.8fr, 1.36fr, 1.04fr),
    [*Calls*], [*Payer*], [*Recipient*], [*Fees*], [*SSP1 bytes*], [*Prove (s)*],
    [4], [999,886], [109], [5], [527,256], [10.63],
    [8], [999,744], [245], [11], [526,392], [7.65],
    [12], [999,633], [351], [16], [527,064], [7.02],
    [16], [999,518], [461], [21], [526,872], [7.08],
    [20], [999,375], [598], [27], [526,776], [7.03],
    [24], [999,263], [705], [32], [525,608], [8.24],
    [28], [999,147], [816], [37], [524,376], [7.55],
    [32], [999,003], [954], [43], [525,240], [7.19],
  ),
  kind: table,
  caption: [Historical SSP1 run at revision `5817ee797`. Each row replaces the previous receipt. Balances and fees are
    cumulative. Time covers one successful append in a fresh issuer process
    with two workers. SSP1 includes both Merkle canopies.],
) <tab-recursive-payment>

Eleven paired calls among 32 invocations give 43 transfers. The account
arithmetic is the same in both experiments. The receipt sizes and times
in the table come from the earlier SSP1 experiment at revision
`5817ee797`. In that run eight blocks gave height seven, counting from
zero. The Sheetpan counter `total_txs` read 512, charging 64 physical
units per 4,096-word block. The eight append times summed to 62.39
seconds. A fresh process checked the last proof in 20.0~ms after key
construction. Given the book and genesis, it received the count,
64-byte frontier and final frame. The receiver computed that frontier
independently. Taking it from the sender would let the sender choose
which history to prove.

For the SSP1 key, `Transition::receipt_bound` budgeted 116 queries, each
with up to 64 base words, 16 extension symbols and sibling digests along
paths of heights 19 and 15. Shared paths shortened the opening. An
eight-byte length and canonical zero padding brought each frame to
616,960 bytes. The length was readable. These figures apply to the
transparent `Classical128` experiment, whose security accounting also
depends on history length.

== Checking a continuation and publishing it

Suppose the receiver stopped at 28 calls. The 68-byte checkpoint image in
`fp_checkpoint.rs` contains a 36-byte head (count and history digest)
and the 32-byte account root. Recovery recomputes a 32-byte pin over the
registration and image and compares it to a separately retained current
pin. Taking both from the same untrusted backup would permit rollback
of the pair.

Starting there, the receiver requests the pair 24 and 23, then 27, then
19, then the pair 22 and 23. It folds these commands and the four proposed
account roots into the frontier equations. The expected recipient gain
is 138 and the expected fee increment is six. `verify_extension` checks
one SCYC frame against genesis, eight nodes and this computed commitment,
returning a `CheckedSuffix`. Its work grows with the *new* calls.
`EndpointIvc::verify` alone suffices for a verifier that already knows
the expected frontier. Neither interface can recover a missing order
from a balance. The test changes one proposed root and separately swaps
the first two requests. The same valid frame fails both comparisons.

At publication, `Lair::anchor_journal` compares the live predecessor pin
again. The signed Anchorcall burns one eternal nullifier derived from the
kernel and old pin and publishes the new pin. A second preparation from
the same predecessor is stale. Even a replica still at the old pin meets
the spent nullifier at the shared portal. The test restarts the application
receiver while keeping the Lair and portal alive. Crash recovery across
all three, asset redemption and external finality lie outside this test.
The publication mechanism is described in #link(<ch-anchors>)[Chapter 5].

#counterexample-box("Extend the false parent first")[
  Start with four genuine calls. Alter the preceding history or increase
  the payer balance by one in the second lane of the new block. In each
  case produce an eight-call receipt and append four continuous calls to
  it *before verifying either receipt*. The SCYC test requires a verifier
  error at the claimed endpoint for each parent and each descendant.
  A parser error or refusal by the prover would miss the question of
  whether a later valid block could conceal a false ancestor.

  The historical SSP1 experiment also damaged a predecessor canopy,
  giving three parent and three descendant refusals.
]

== What follows from acceptance

For the tree registration, `CycleStep.block_field` gives the whole
block relation for any positive number of copies. `step_field` specializes
it to one. Each lane advances the digest, including intermediate states
within a block. `CycleResidualSound.residual` carries that digest in the
induction state and assembles all six fields of `CycleSound.Residual`
for repeated Steps and the two Join programs.

`CycleResidualSound.endpoint` specializes this result to four copies,
an empty nine-word start and two binary Joins. Given the registered
keys, layout and geometry, child extraction (`CycleResolve.Extraction`),
a verifier decision and exclusion of the stated failure events, it
derives a segment in the registered lane relation and an execution tree
with the stated node count and digest. A nonempty segment gives a path
between the commitments. Applying this to payment bytes still requires
relating Rust decoding and registration to that model, binding the
opened tables to commitments and showing what each payment lane does.

The earlier transition model asks whether the requested suffix is
legal. Its induction runs backwards. In `EndpointInduction.lean`,
`peel` compares the last output hash, then the command hash, then the
incoming hash. Each comparison recovers the required inputs or identifies
two distinct openings at that boundary. Iterating yields
`accepted_suffix`. Given the lowering, count, transcript log and local
application contracts, acceptance yields a trace to the retained frontier
and a legal ordered suffix, or a located hash conflict, a framed XOF
collision or a bad opening in the extracted chain.

`PaymentCheckpoint.lean` derives the guarded arithmetic from the emitted
payment slices. Connecting all reads, hash effects and status to those
slices, proving the Rust lowering and byte verifier correspond to the
model, and bounding the combined Fiat–Shamir error remain obligations.
Rejection tests provide no numerical bound on that error.

=== Which program checks a child?

The recursive payment journal above uses Sheetpan. Three other
registrations matter when reading the SemVM experiments and the node.

- The standard `fixed_point_semvm_verifier.sembook` has thirteen
  regions. Its child row is `fpChildPlanRowWith none`. The
  `DWW_FP_PCS_INLINE` override in `fixed_point_recursion.rs` is
  compiled only for tests.
- For the parallel q22 book, `FixedPointRegistration::from_parallel_book`
  checks the receiver's digest for `fp_parallel_q22/fp_with_leaf.sembook`
  and compares the source table with the selected leaf program.
  `q22_native_two_leaf_consequence` assumes `RustLowering`,
  `Q22BookExtraction`, opening soundness for each leaf and good
  Fiat–Shamir challenges for each batch. The opening premises require
  the terminal values to follow from accepted openings. Advice in the
  present book leaves that obligation open.
- The Solana² node loads `solana_squared_fold.semstate` and the
  descriptors under `artifacts/sem_vm/verifier`. Its `foldBook` adds
  two regions to the nine of `TransparentMachine`. Given the circuit
  and field rows, links, sponges, entry and descriptor checks,
  `machine_trace_sound` yields proof streams and the stated output
  words or a different descriptor with the same name. With matching
  lowering, closing batch, cursors and opening shape,
  `accepted_opening` gives acceptance of the batch and binary opening
  at the exported point and value.

== Why a repeated width can mislead

The private SemVM experiment checks polynomial commitment openings
inside a guest program. It uses the original Keccak payment
book and the 100-unit starting balance. In its Qrom148 fork the second
parent checks openings for the predecessor and the new leaf. That parent
cost 1,795,952 bytes against 322,288 bytes for the two leaves. Its
registration accepts a q29 predecessor and produces a q31 second parent.
The next append would need a different route. The Lair still verifies
each new leaf natively before publication. This guest cannot advance
the inductive Sheetpan journal.

#block(breakable: false)[
  In this notation q32 means a committed table indexed by 32 bits. A separate
  counter experiment produced widths q28, q31, q32, q32, q32.
  The final two steps used the same 33,169,142 data words and 29,335
  mask slots. Their receipts occupied 1,880,336 and 1,882,128 bytes. In
  another registration the last Merkle traversal crossed a rounding
  threshold from 2,048 to 1,024 lanes, saving 240,640 words and 13 masks
  without changing q32.
]

Closure requires an allowed set of layouts containing the initial case
and closed under *every* legal append. The first counter has 17,003,530
words free after masks and alignment under assumed ceilings. The profiler
allows 16,384 duplex calls to absorb data and draw challenges. Steps four
and five used 13,851 and 13,872. One must still derive ceilings for all
admitted schedules, including matrix folds and mask placement, and bind
the hidden equations and coefficients to the authenticated computation.

Privacy requires a joint account of what the issuer, aggregator and
recipient see. Replaying the same opening adds no new equations on its
masks. Issuing another opening of the same commitment can. In a
fixed-challenge control with the payment layout and synthetic data,
each of two sets of opening equations separately allowed a mask
adjustment concealing a change to one bit. The commitment and some
path digests changed. No single adjustment worked for both sets.
It leaves joint hiding of the actual protocol open.

== Joining SSP1 histories and wrapping a join

The following experiments used SSP1 inputs. Revision `227105f142`
preserves their terminal join programs and measurements. Revision
`437c42ddfd` removed those programs. SCYC Joins can be extended.

Let $A,B,C,D$ denote final commitments for four accounts.
A *seal* checks an SSP1 history
from a specified starting commitment. A *pair* computes the ordered hash
of two values. The receiver fixes the graph, keys, counts and expected
$D$. Each account executes four calls. Accounts $A$ and $C$ allow both
entries, while $B$ and $D$ admit single payments only. With independent
starting account roots $b,c,d$ and approved initial commitment $a$, the
dependencies are

$ A &= "seal"(a) \
  B &= "seal"(H(b,A)) quad "and" quad C = "seal"(H(c,A)) \
  D &= "seal"(H(d,H(B,C))). $

Both branches refer to one verifier table for $A$. They reuse evidence
without duplicating funds. The joint proof binds each seal's statement
and each pair's inputs and output, then opens the combined tables with
one Slab opening. The receiver supplies $a,b,c,d,D$ as a 160-byte
approval. Substituting an independently issued branch with the wrong
incoming history produced a complete joined proof that failed the
outer equation. A damaged canopy failed the inner equation.

The four SSP1 files occupied 2,100,448 bytes. The
SDG1 join took 770,624 bytes. Sharing the Keccak and lookup reductions
in SDG2 brought this to 590,304 bytes at 32.18 seconds to join and
59.69 ms to verify after registration. These costs exclude issuance.
One local receiver accepted both formats for the same 848-byte statement
and recorded one checkpoint, even when two processes raced. Its SQLite
transaction grants no authority over a Portal reserve.

These joins were *terminal*. A recipient could verify one without its
inputs. Relinking required the SSP1 receipts, graph and matching verifier
keys. Compiler schedules can change keys. Proof size and verifier work
depended on the number of distinct seals.

A *wrap* would prove the join verifier itself under a relation the next
parent can consume. A two-key SDW1 join took 617,688 bytes for two
SSP1 inputs totaling 1,050,920 bytes. In a component proof the two
opening folds agreed at all 116 draws. Each draw selected the symbol in
the second fold that had to equal the output of the first. The later
SFR2 experiment covered the transcript, paths, canopies and outer
reductions of one SDW1 verifier. Its output was itself terminal.
The test for a reusable wrap would give a new producer only two prior
joins and ask a fresh receiver to check their descendant, including the
case of false ancestry.

== Reusing a recursive fragment

Two Solana banks in #link(<ch-foreign>)[Chapter 20] share ten BLAKE3
subtrees. The bank reader derives each position in the account encoding
and requires a checked triple of byte offset, length and non-root chaining
value (CV). Two producers proved five triples apiece. Checking both
batches together or extending either checked set with the other produced
identical 1,241-byte local state. A corrupted second batch left the
first usable. This cache belongs to the receiver.

One triple can itself come from a recursive history. At byte offset
1,024 in the SlotHistory account encoding, sixteen issuer processes
each compressed one 64-byte block. Write $v_i$ for the chaining value
after $i$ blocks, starting at the BLAKE3 initialization vector, $k$ for
the offset divided by 1,024 and $d$ for a fixed domain word.
`chunk_relation.rs` registers two TurboSHAKE12 ports linking consecutive
states of the form

$ S_i = H(v_i, (k, 2^i, d, 0)). $

The phase starts at one and doubles on each step. Bits zero and fifteen
select the first and last block flags. The receiver pins the offset,
exactly sixteen steps and the expected final CV. A fresh reader checked
the 525,032-byte final SSP1 against a CV computed independently by the
native BLAKE3 library. An altered parent yielded a complete 528,744-byte
child that failed the inner equation.

The proof establishes existence of a chunk yielding that CV. The bank
proof links the CV to the account tree. Identifying a particular source
file would require an independent binding to that file. A commitment can
bind the computation even when the receiver never sees the input. Hiding
is a separate property. These transparent proofs offer no zero-knowledge
guarantee for omitted bytes.

=== Trading prover time for memory

One field weight per bit of a $2^28$-bit table costs 10 GiB. The first
append exceeded an 8 GiB memory limit. In the run recorded at
`8e5b5da717`, Sheetpan's `WeightSink` accumulated a $64 times 64$ matrix
of products for the first six inner sumcheck rounds. With those challenges
fixed, the prover replayed the deterministic prefix on a cloned transcript
and accumulated one weight per word. It checked that the two prefix proofs agreed.
This extra work let the same append finish under a 2 GiB limit with
byte-identical output. The key and verifier stayed fixed.

#manual-table(
  (1.8fr, 1fr, 1fr, 0.9fr),
  [*First compression*], [*Peak RAM (KiB)*], [*Time (s)*], [*SSP1 (B)*],
  [Dense weights], [11,477,612], [11.95], [526,152],
  [Streamed weights], [1,203,292], [18.58], [526,152],
)

The full chain took 592.92 seconds on a shared two-thread run, peaking
at 1,208,184 KiB. A fresh check including registration took 186–285 ms.
The chunk was all zeros. Computing its CV directly is cheaper. Recursion
lets an issuer continue without earlier block witnesses.

=== Substituting evidence at one port

The recursive chunk and a native certificate for the other nine ports
took 866,168 bytes together with descriptors and index. A single native
batch for all ten took 344,656 bytes. Both existing bank receipts
verified unchanged and gave the same three outcome records. The reader
checks the selected certificates separately from the bank proof.
Recursion ends at the chunk. The mixed bundle and cache require explicit
`Classical128` admission. The default `Qrom128` reader refuses both.
See `panzk-recursive-fragment.md` and `panzk-reuse.md` in `docs/notes`
for reproduction.

== Choosing evidence for the next reader

#block(breakable: false)[
  The same choice of what to keep recurs for reusable mathematical facts.
  In `examples/evidence_plans.rs` a client explicitly accepts either two
  ordered HOL sequents for bounds 2026 and 2033 or a selector equality.
  The selector initially saves nearly half the bytes. Now also require
  the standalone 2026 receipt. Adding its 553,408 bytes to the joint
  plan changes the choice. The separate plan already contains it and
  wins by 54,792 bytes.
]

#manual-table(
  (2.1fr, 1fr, 1fr),
  [*Client request and producer access*], [*Selector route*], [*Separate route*],
  [Either representation, both derivations available], [607,784 B], [1,106,400 B],
  [Also deliver the standalone 2026 proof], [1,161,192 B], [1,106,400 B],
  [Only the sealed receipts survive], [Unavailable], [1,106,400 B],
)

The planner prices the union of dependencies across requests. It keeps
the goals distinct, checks ordered premises with multiplicity and
excludes producers lacking the necessary inputs. Given both sealed
receipts and the experimental book, a guest can check their openings. That fact has
its own goal in the catalog and satisfies neither request. Transport
rounding can erase the byte advantage, and file size only ranks
candidates. The receiver still runs the appropriate checker.

For a continuing SCYC payment history, keep the registered key, node
count, frontiers and last accepted SCYC frame for the next append. The
old terminal joins required their inputs for relinking. A theorem can
serve two readers. Every payment
still needs its own place in the ordered history.

== Reproducing the history

For SCYC, use the current tree with its emitted artifacts and warm
dependencies. From the workshop root on a build host, check the shared
ports and registration, then run the issuers and the final verifier.
The ignored test estimates about 12 GiB peak.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
scope=lair::tests::journal::induction
cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --exact word_ivc::sem::tests::shared_payment_hashes \
  "${scope}::registration" --test-threads=1
DWW_IVC_BLOCKS=8 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --ignored --exact "${scope}::independent_processes" \
  --test-threads=1 --nocapture
(cd panzk/lean && lake build PanZk.Zkvm.CycleResidualSound)
```

Check for the final balances 999,003 and 954, fees 43, and the two
parent and two descendant refusals. The fresh verifier also changes
the history, adds one node and flips the last receipt byte in separate
checks. Each must fail. Read the SCYC byte counts from this run.

To repeat the SSP1 measurement, use a separate checkout of revision
`5817ee797` with its matching artifacts. Run the same environment setup,
the registration test alone and the eight-block command there. Expect
the additional canopy case and its descendant, and a padding check.
The current checkout carries the transition proof in the target
`(cd docs && lake build WorkshopNotes)`.
Timings and raw openings can vary.

See `docs/notes/endpoint-recursion.md` for the historical SSP1 run and
`docs/notes/guest-capacity.md` for the guest experiments. The companion note `evidence-plans.md`
gives the delivery experiments.
