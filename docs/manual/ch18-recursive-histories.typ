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
binds the application domain, genesis, admission rule, compiled key, book,
effective sponge and channel configuration.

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
the prescribed allocation. Each region occupies three one-block hash
ports, even when inactive. The three frontier links bring the total to
nine per invocation and 36 per block.

The first block starts at genesis. Each successor checks the previous
proof, key, genesis, height and endpoint inside the recursive relation.
The issuer supplies the previous count, frontier and proof frame plus
the new witnesses. The proof serves as witness data without a native
predecessor verdict or archive of earlier Arenas. The rows of the relation
that check it (transcript, leaf hashes, paths, folds) are written in Rust.
The Lean induction (`CycleSound`) takes what they establish as the six
fields of `Residual`, and nobody has shown them for this key: that a
receipt implies its history is tested, and not proved. Programs that interleave
subcalls and allocation still need a separate lowering.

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
  caption: [Each row replaces the previous receipt. Balances and fees are
    cumulative. Time covers one successful append in a fresh issuer process
    with two workers. SSP1 includes both Merkle canopies.],
) <tab-recursive-payment>

Eleven paired calls among 32 invocations give 43 transfers. Eight blocks
give height seven, counting from zero. The Sheetpan counter `total_txs`
reads 512, charging 64 physical units per 4,096-word block. The four
live lanes determine the application count.

The eight append times sum to 62.39 seconds. A fresh process checked
the last proof in 20.0~ms after key construction. Given the book and
genesis, it received just the count, 64-byte frontier and final frame.
The receiver computed that frontier independently. Taking it from the
sender would let the sender choose which history to prove.

For this key, `Transition::receipt_bound` budgets 116 queries, each with
up to 64 base words, 16 extension symbols and sibling digests along paths
of heights 19 and 15. Shared paths shorten the actual opening. An
eight-byte length and canonical zero padding bring each frame to 616,960
bytes. The length is readable. This is transparent evidence with
`Classical128` commitment parameters. The security accounting still
depends on history length, and the journal checks a 32-bit call count.

The final verification process repeats its check three times, changing
the history digest, adding four to the count and writing a nonzero byte
at the end of the padding in turn. Each change causes refusal.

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
one final frame against genesis, count 32 and this computed commitment,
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
  Starting from a genuine four-call proof, change the supplied preceding
  history, corrupt one Merkle canopy digest, or increase the payer balance
  by one in the second lane of the new block. For each fault, issue a
  full eight-call frame, then append four continuous calls to it *before
  verifying either frame*. Check each at its own claimed endpoint.

  The three parents failed the unified outer, canopy final and application
  batch outer equations respectively. All three twelve-call descendants
  failed the unified outer equation. Refusal by the prover, parser or
  public header check would have missed the question of whether a later
  valid block could conceal a false ancestor.
]

== What follows from acceptance

The inductive argument runs backwards. In `EndpointInduction.lean`,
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
Six rejections provide no numerical bound on that error.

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
fixed-challenge payment experiment, each of two observations separately
allowed a mask adjustment concealing a change to one bit. No single
adjustment worked for both. This control tests a proposed reuse of masks.
It leaves joint hiding of the actual protocol open.

== Joining histories and wrapping a join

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

These joins are *terminal*. A recipient can verify one without its
inputs. To relink, keep the SSP1 receipts, graph and matching verifier
keys. Compiler schedules can change keys. Proof size and verifier work
still depend on the number of distinct seals.

A *wrap* would prove the join verifier itself under a relation the next
parent can consume. A two-key SDW1 join took 617,688 bytes for two
SSP1 inputs totaling 1,050,920 bytes. In a component proof the two
opening folds agree at all 116 draws. Each draw selects the symbol in
the second fold that must equal the output of the first. A complete
wrap must derive challenges and queried values from the authenticated
transcript, bind both Merkle paths
and canopies, combine the outer reductions and fit its own successor.
The decisive experiment gives a new producer only two prior joins and
asks a fresh receiver to check their descendant, including the case of
false ancestry.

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
append exceeded an 8 GiB memory limit. Sheetpan's `WeightSink` instead
accumulates a $64 times 64$ matrix of products for the first
six inner sumcheck rounds. With those challenges fixed, the prover
replays the deterministic prefix on a cloned transcript and accumulates
one weight per word. It checks that the two prefix proofs agree.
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
excludes producers lacking the necessary inputs. With only sealed
receipts left, a guest can still check their openings. That fact has
its own goal in the catalog and satisfies neither request. Transport
rounding can erase the byte advantage, and file size only ranks
candidates. The receiver still runs the appropriate checker.

For a continuing payment history, the last accepted SSP1 frame supplies
the proof needed for the next append. A terminal join leaves its inputs
essential for relinking. A theorem can serve two readers. Every payment
still needs its own place in the ordered history.

== Reproducing the history

From the workshop root with warm dependencies, the first test checks
registration. The second runs the separate issuers, false parents and
final verifier. Allow about 12 GiB for the original prover. The last
command checks the conditional Lean results.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
scope=lair::tests::journal::induction
cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --exact "${scope}::registration" --test-threads=1
DWW_IVC_BLOCKS=8 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --ignored --exact "${scope}::independent_processes" \
  --test-threads=1 --nocapture
(cd docs && lake build WorkshopNotes)
```

Compare the final state and the six verifier refusals. Timings and raw
openings can vary. The recorded payment run used revision `5817ee797`.
See `endpoint-recursion.md` and `guest-capacity.md` in `docs/notes`
for the registration details. The companion note `evidence-plans.md`
gives the delivery experiments.
