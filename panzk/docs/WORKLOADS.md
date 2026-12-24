# What does a SemVM proof pay for?

[SemVM](../crates/panzk-zkvm/src/sem_vm.rs) runs a book of regions emitted by
Lean. A region is a circuit over 64-bit words with ports for effects. Rust
evaluates it in stages and batches activations of the same region. Reads,
calls and returns need their own consistency checks. The prover commits a
shared table and proves the regions and links against it. The recipient needs
the expected book, public statement and verifier policy.

This saves the cost of proving a CPU interpreter at every instruction.
It works particularly well for repeated calls to the same few regions.
An application can still pay much more for statements about memory, authority
or prior history that are proved separately.

## Reproduce

From the repository root, using the optimized test profile, run

```sh
DSIG_THREADS=3 cargo test --profile test -p panzk-zkvm --test sem_vm_payment -- --test-threads=1 --nocapture
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example sem_vm_dreggos_profile
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example umem_turn_profile
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example zkml_layer_profile
```

These are local CPU measurements on December 14, 2026. Timings vary by load.
The seeded payment comparison uses test randomness. The two DreggOS profiles
use fresh randomness, so the Merkle path counts vary too.

## Spending from a checkpoint

The [payment book](../crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean)
debits 17 then 23, one unit fee each, moving the payer from 100 to 58 and the
fixed recipient from 0 to 40. The private checkpoint includes both balances,
a fee counter that doubles as the sequence and the owner secret. The verifier
checks the book's result against H(trusted checkpoint || claimed successor).
The [test](../crates/panzk-zkvm/tests/sem_vm_payment.rs) includes an execution
over another heap that passes ordinary execution verification and fails the
checkpoint check. The host must atomically replace the accepted checkpoint.
A counterparty still needs the information to use its resulting state.

| Standard128, one seeded run, December 14 | Default proof | Compact20 proof |
| --- | ---: | ---: |
| First order | 154,720 B | 96,528 B |
| Second order | 156,496 B | 97,248 B |
| Both in one invocation | 156,536 B | 96,728 B |
| Joint proof generation | 45.74 ms | 135.20 ms |
| Joint decoding and verification | 5.13 ms | 5.47 ms |

Add a 32-byte successor per receipt plus the public order. One prover knows
both witnesses. No intermediate state is independently settled. The pair
adds just 440 B outside the opening relative to a single order. A proof
cannot choose the schedule.

These sizes are of December 14. Since December 17 the default schedule opens
a small table at rate 1/64 and the compact policy is `SemHidingPolicy::Compact`:
a single debit is 103,840 B and the pair 105,048 B by default, 97,392 B and
98,024 B compact ([next section](#where-a-small-turns-proof-goes)).

## Where a small turn's proof goes

A turn is small when its table is: a handful of activations, a few heap cells
and sponge blocks. Its cost is then almost all fixed. The
[cost test](../crates/panzk-zkvm/tests/sem_vm_turn_cost.rs) proves four
workloads as `Standard128` hiding proofs and itemizes each: a trivial book
(one activation, no heap, no hash), the tab escrow settle as a state book
(one activation, 16 arena ports, 2 sponge blocks), the payment book (1
activation, 8 arena ports, 3 blocks) and a ledger append (a 20-level Merkle
path climbed to its root: 21 activations, 162 arena ports, 20 blocks).

```sh
DSIG_THREADS=4 DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1 SEMVM_VERIFY_TRACE=1 cargo test --locked --profile test -p panzk-zkvm --test sem_vm_turn_cost -- --test-threads=1 --nocapture
```

Before the change of December 17 the tab turn's 154,280 B were:

| Part | Bytes | |
| --- | ---: | --- |
| Opening: Merkle paths | 38,256 | 797 siblings of 48 B for 167 distinct fibers |
| Opening: stage-0 fibers | 42,752 | 167 fibers of 32 words |
| Opening: final polynomial | 41,000 | 1,025 coefficients of 40 B |
| Opening: lanes, sum-check, fold terms, claim batch, root | 6,040 | |
| Entry rows | 2,480 | 61 mask slots |
| Region rows | 2,928 | 72 |
| Sponge rows | 3,448 | 85 |
| Arena link | 6,584 | 159 |
| Hash link | 4,792 | 116 |
| Call link | 4,824 | 117 |
| Wiring (the statement's pins) | 1,072 | 26 |
| Shape header and framing | 104 | |

The opening was 83% of the proof and the three links 62% of the rest. The
table tells the same story. Its data is 893 words (650 of them the two sponge
blocks, 122 the region's one lane). The committed table was 2²¹ bits, 32,768
words: 16,384 in the plan's sixteen uniform rows, 4,096 in the pad blocks of
the other sixteen, 3,390 in the mask bank (five words for each of the 636
mask slots and the claim batch's 42), and 893 of data. A proof's size class
is set by its mask slots, not by what it computes: the trivial book's 38 data
words sit beside 1,345 bank words.

The opening was the plan table's row for a 2²¹-bit table, shaped for large
tables' prover time: rate 1/8, 174 queries, a final polynomial of 2¹⁰
coefficients and 18 grinding bits, which took 8 ms of a 39 ms proof to save
six queries. The [sweep](../crates/panzk-zkvm/tests/sem_vm_turn_cost.rs)
(`opening_shapes_for_small_tables`) opens a random table under every
single-stage shape that fits a hiding plan. At 2²⁰ bits, the opening alone
(a proof's has its claim batch as well, 1.7 KB):

| Rate | Queries | Final | Opening |
| --- | ---: | ---: | ---: |
| 1/8 (the plan table's row) | 176 | 2⁹ | 93,064 B |
| 1/32 | 108 | 2⁹ | 81,424 B |
| 1/64 | 90 | 2⁹ | 75,592 B |
| 1/128 | 77 | 2⁹ | 74,632 B |
| 1/512, 16 grinding bits | 58 | 2⁹ | 69,136 B |
| 1/64, two stages | 92 | 2⁷ | 102,504 B |

A second fold stage costs more than the final polynomial it shortens, and a
wider first fold more in fibers than it saves in paths. Past rate 1/64 a
further halving of the rate buys 1 KB to 3 KB and doubles the code.

A hiding table of up to 2²¹ bits now opens under the first of the rows that
holds it (`SMALL_TABLE_ROWS`: 2¹⁹, 2²⁰ and 2²¹ bits at rate 1/64, one stage,
no grinding; rows to 2²⁴ bits below), its fibers sent without the five
symbols the final polynomial fixes. `SemHidingPolicy::Compact` uses rate 1/512 with 58 queries
(`COMPACT_TABLE_ROWS`, the old Compact20 shape and one row either side).
[Lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/SemTurnPlan.lean) proves each
row meets its target under the opening's exact accounting and misses it with
one query fewer, and the test holds the Rust rows to the Lean lines. Tables
past 2²⁴ bits take the plan table's rows.

| Workload | Before | Default | Compact | Before: opening + rest | Now: opening + rest |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trivial | 80,784 B | 74,904 B | 67,104 B | 71,152 + 9,632 | 65,272 + 9,632 |
| Tab turn | 154,280 B | 105,384 B | 99,080 B | 128,048 + 26,232 | 79,152 + 26,232 |
| Payment, two debits | 157,272 B | 105,048 B | 98,024 B | 132,000 + 25,272 | 79,776 + 25,272 |
| Ledger append | 204,112 B | 133,832 B | 116,904 B | 172,808 + 31,304 | 102,528 + 31,304 |

Fixed test seeds; the bytes are exact. The old compact schedule gave
98,408 B and 98,216 B for the tab turn and the payment and refused the ledger
append, whose table passed its one 9,216-word row.

Times are from the integrator's runs on hbox (i9-12900, `DSIG_THREADS=4`)
while it ran other gates, not from a quiet box. Before and after are two runs
twenty minutes apart; the verifier's unchanged steps took 6% to 9% less in
the second, which bounds the difference in load. Medians of five warm runs:

| Workload | Prove before | Prove after | Decode and verify before | After |
| --- | ---: | ---: | ---: | ---: |
| Trivial | 25.5 ms | 20.7 ms | 4.7 ms | 4.2 ms |
| Tab turn | 39.0 ms | 31.6 ms | 6.3 ms | 7.2 ms |
| Payment, two debits | 67.6 ms (least 37.0) | 34.9 ms | 6.9 ms | 7.8 ms |
| Ledger append | 77.1 ms (least 65.8) | 45.8 ms | 4.9 ms | 8.1 ms |

The second run's verifier paid for the new rows: a shape outside the plan
table had its query count searched again at every commitment, opening and
verification, in exact big-number arithmetic. The parameters are now built
once per shape. In a later run on a box 1.7 times as loaded the tab turn's
verification took 7.0 ms, which scales to about 4 ms; a quiet run is still
owed. Peak resident memory while proving and verifying one workload, the
process's high-water mark reset before each: 64 MiB for the trivial book,
70 MiB for the tab turn, 72 MiB to 78 MiB for the payment, 90 MiB for the
ledger append; under the compact rows 101 MiB, 136 MiB, 142 MiB and 346 MiB.

At the `Everyday80` profile (the 128-bit classical target, 66 queries for the
90 of `Standard128`) the same proofs are 63,072 B, 91,320 B, 91,344 B and
114,488 B.

Where the tab turn's 31.6 ms go now, in one traced run: 15.1 ms in the opening, of which the
opening's own phases are 1.5 ms and the rest is the check that the drawn coins
leave the uniform rows in general position; 8.1 ms in the seven coprocessor
runs (sponge rows 2.7, hash link 2.0, arena link 1.0, call link 1.0, regions
0.7, entry 0.5); 4.4 ms committing (2.1 the code, 2.2 its Merkle tree). The
general-position check is the largest item of a small hiding proof.

### What a step costs inside a proof

The same Merkle-climb book at four depths, default schedule:

| Levels | Data words | Mask slots | Proof | Opening shape |
| ---: | ---: | ---: | ---: | --- |
| 1 | 857 | 656 | 105,008 B | 2²⁰ bits, rate 1/64 |
| 20 | 12,539 | 761 | 132,776 B | 2²¹ bits, rate 1/64 |
| 160 | 102,171 | 897 | 233,808 B | 2²⁴ bits, rate 1/32, two stages |
| 1,280 | 800,795 | 1,016 | 423,504 B | 2²⁷ bits, plan table |

(hbox, December 17, b63e1c253; under the plan table the 160-level climb was
284,496 B.)

Twenty times the work adds 28 KB, and of that 24 KB is the step to the next
table size; the part outside the opening grows by 4.2 KB. Within a size class
a further step is close to free in bytes: mask slots grow with the logarithm
of the lane count. So many small turns proved together cost one opening.

The batch book (`SemVmProgram::embedded_tab_batch`, Lean
[`SemVmTabBatch`](../lean/PanZk/Zkvm/SemVmTabBatch.lean), `tab_batch_sound`)
proves `n` tab escrow calls under one call context. The root region opens the
escrow against `pre_root` and runs the first call itself; each further call is
one lane of a loop region, which carries the eight cells and three totals to
the next lane by an adjacent call, and the last call hashes the cells into the
post-state root. Every call is one Lean fragment (`tabLaneM`) proved once. The
operations are read from the arena and are not public; the totals (accepted
calls, asset, sum of deltas) are. `what_a_turn_costs_in_a_batch` in the cost
test, hbox, `DSIG_THREADS=4`, December 17 (b63e1c253). The bytes are exact; the
box ran at load average 50 to 90 and the times are not quiet:

| Calls | Data words | Mask slots | Opening | Default | Per call | Everyday80 per call | Compact per call | Prove, whole batch |
| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 942 | 684 | 2²⁰ bits, rate 1/64 | 105,816 B | 105,816 B | 94,920 B | 100,760 B | 84 ms |
| 2 | 1,083 | 993 | 2²¹ bits, rate 1/64 | 143,528 B | 71,764 B | 62,308 B | 56,036 B | 134 ms |
| 12 | 3,183 | 1,052 | 2²¹ bits, rate 1/64 | 144,928 B | 12,077 B | 10,517 B | 9,616 B | 143 ms |
| 60 | 10,095 | 1,128 | 2²¹ bits, rate 1/64 | 148,016 B | 2,467 B | 2,155 B | 2,190 B | 596 ms |
| 90 | 19,055 | 1,153 | 2²² bits, rate 1/64 | 173,352 B | 1,926 B | 1,692 B | none | 667 ms |
| 180 | 37,743 | 1,174 | 2²³ bits, rate 1/64, two stages | 202,776 B | 1,127 B | 949 B | none | 1.9 s |
| 360 | 73,583 | 1,191 | 2²⁴ bits, rate 1/32, two stages | 241,920 B | 672 B | 562 B | none | 1.5 s |
| 720 | 148,335 | 1,256 | 2²⁴ bits, rate 1/32, two stages | 247,624 B | 344 B | 283 B | none | 2.2 s |

A batch of one is one activation of the root region and costs what the
single-call book does (105,816 B against 105,384 B). The second call adds the
loop region, the root's eighteen-word call into it (a wide exec link, 141 mask
slots) and the adjacent link: 309 mask slots, and the 2²¹-bit class. Inside a
class a further call costs about 210 data words and 140 bytes (12 calls
against 2). Before the root ran the first call, a batch of one was 141,264 B;
before the rows past 2²¹ bits, 90 calls were 219,816 B under the plan table's
2²²-bit shape. Peak resident memory: 30 MiB for one call, 53 MiB to 2²¹ bits,
108 MiB at 2²², about 200 MiB at 2²³ and 2²⁴. The prover of a batch holds
every call's witness, and nothing is settled between its calls.

Every pointer link (arena, hash, call and wide call) now runs its host and
pointer segment claims as one ragged sum-check (`PointerLinkCo::shared_batches`,
Lean `Dsig.Spine.SharedLinkBatch.shared_link_batch_sound`) instead of a claim
batch per segment. A link with `h` hosts and `parts` target parts replaces its
`2 h` host and pointer batches by one sum-check over the largest segment and
makes `h + parts + 4` checks where it made `3 h + parts + 3`; each segment keeps
its own claim, and the run absorbs one more header word. The same tests, hbox,
December 17, bytes exact, both columns on one tree from before the switch was
committed:

| Workload | Before | Shared links | Mask slots | Everyday80 | Compact |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trivial | 74,904 B | 73,224 B | 219 | | |
| Tab turn | 105,384 B | 100,848 B | 564 | | |
| Payment, two debits | 105,048 B | 101,864 B | 542 | | |
| Ledger append | 133,832 B | 128,760 B | 657 | | |
| Tab batch, 1 call | 105,816 B | 104,520 B | 612 | 92,040 B | 98,024 B |
| Tab batch, 2 calls | 143,528 B | 113,448 B | 829 | 100,104 B | 106,712 B |
| Tab batch, 12 calls | 144,928 B | 138,512 B | 888 | 120,180 B | 108,588 B |
| Tab batch, 90 calls | 173,352 B | 167,752 B | 989 | 147,240 B | none |

The batch of two calls now fits the 2²⁰-bit class (opening 79,104 B), so a
second call costs 8,928 B where it cost 37,712 B. On the tree of the commit
that made the switch the mask slots and the part outside the opening are the
same, and the openings differ by at most 1.4 KB (the tab turn 101,832 B, the
batch of two 112,872 B, of ninety 168,952 B).

A hiding table of 2²² to 2²⁴ bits opens under rows of its own
(`SMALL_TABLE_ROWS`, Lean `SemTurnPlan`): against the plan table's rates and
folds at those sizes without its grinding (182, 180 and 180 queries; 174,408 B,
207,528 B, 246,376 B for the opening alone):

| Table | Shape | Opening | Code symbols |
| --- | --- | ---: | ---: |
| 2²² bits | rate 1/64, one stage of 6, final 2¹⁰ | 125,856 B | 2²² |
| 2²³ bits | rate 1/64, stages of 5 and 3, final 2⁹, full fibers | 151,144 B | 2²³ |
| 2²⁴ bits | rate 1/32, stages of 6 and 3, final 2⁹, full fibers | 193,784 B | 2²³ |

The rate-1/64 code is eight times the plan table's: the 90-call batch took
256 ms to prove under the 2²² row at load average about 80, against 108 ms
under the plan table at 30 to 56; a quiet comparison is still owed. A hiding child whose opening a registered book consumes is
proved at `Qrom148`, which has no small-table rows; the recorder refuses
inline advice for a child opened under any row.

### The floor

A hiding proof under this opening cannot be smaller than its opening at 2¹⁹
bits: below that a row cannot hold a pad block and the columns the
general-position check works on. That opening is 65 KB at rate 1/64 (91
queries of a 48-byte-digest path and a 27-word fiber, and 257 final
coefficients), 57 KB at rate 1/512. The trivial book adds 9.6 KB: the entry
rows, one region, the call link for the root call, the wiring. So about 75 KB,
67 KB compact. A turn with heap reads and hashes adds the two other links and
the sponge rows, 16 KB to 22 KB, and its 600 to 660 mask slots put it in the
2²⁰-bit class, 14 KB more of opening. Three changes to the shape of the runs
would take about 240 of those slots (10 KB) but not change the class: the
root call as a wiring copy in place of a lookup, the entry and sponge rows in
the regions' one batch, and one shared batch for a link's host and pointer
claims. They change what a parent proof verifies of a transparent child and
wait on that work. Below the opening's floor the routes are a batch of turns
under one opening, above, and a lattice opening in place of the hash-based
one.

A region's lane already commits only its boundary words, one word for each
AND row and one for each linear form it materialises (the tab turn: 122 words
for 88 AND rows and 22 equalities), and the hiding sponge one word for each
AND of chi. A program-walk form that composes shifts through the program
could drop at most 14 of the tab turn's 122 words, and 68 of the 1,270 of all
pinned regions, and no bytes of a small proof.

## Applications

* A [fill-policy decision](../crates/panzk-zkvm/examples/sem_vm_dreggos_profile.rs)
  took a median 60.54 ms to prove and 5.12 ms to verify over three warm runs.
  The median VM proof was 155,440 B. The policy assumes supplied facts.
  Checking it does not move funds or authenticate an external quote.
* A capability-ring push advanced the epoch from 5 to 6 and preserved a
  sibling in prefix memory. Median 341 ms to prove and 49 ms to verify over
  three warm runs with two threads on a shared 16-vCPU box. In one run the VM
  proof was 155,064 B and the theorem certificate 323,248 B, 478,312 B in all.
  The ring's page is a Twist port of the VM's own table (7,648 B of its proof),
  so the push has two openings. A memory chain beside the book had five, and
  896,856 B. This excludes framing, roots and public inputs.
* The [small zkML adapter](../crates/panzk-zkvm/examples/zkml_layer_profile.rs)
  took a five-run warm median of 15.67 ms to prove and 0.36 ms to verify.
  A synthetic public 16×256 ternary projection plus eight six-bit nonlinear
  lookups cost 5,517 + 7,938 proof bytes. These are native transparent WHIR
  checks outside the VM. The timer excludes grant verification, Twist and host
  resumption. This tests neither full-model execution nor prompt binding.
  The [manual's larger experiment](../../docs/manual/ch13-verifiable-inference-and-zoda.typ)
  measures synthetic Bonsai-shaped matrices and a separate weight opening.

## Where can we remove an opening?

The [RAM control](../crates/panzk-zkvm/examples/umem_turn_profile.rs) runs the
same push sequence. Each row covers only memory proof components.

| Boundary policy | One push | Two | Four |
| --- | ---: | ---: | ---: |
| Independent, 16 words | 279,232 | 558,800 | 1,123,952 |
| Independent, 32 words | 338,672 | 671,808 | 1,351,200 |
| Linked, 32 words | 340,176 | 543,752 | 963,768 |
| Uninterrupted, 16 words | 280,144 | 282,064 | 280,256 |

The independent rows omit continuity. A shared boundary needs enough blinding
for two adjacent claims. The 16-word page fails the span check. Padding to
32 words permits a fair linked control. Fusion works only if nobody consumes
an intermediate checkpoint. Audit the whole application before counting
that saving against the full bundle.

## Where the interfaces show their history

1. A book gets two word arguments and one word result. The initial prototype
   packed two small amounts into a single word. We moved the counter to the
   already authenticated heap, freeing both arguments for full 64-bit amounts.
   Wider requests should use an authenticated input record. Widening every
   internal call would tax small computations too.
2. Heap pointers guarantee consistent contents. The native allocator's fresh
   addresses are a strategy, while the relation permits equal records to
   share a pointer. Programs that need object identity should commit a logical
   identifier. A stateful book also needs explicit input authentication.
3. The ordinary hiding proof reveals which regions ran and size classes of
   activations, arena, hashes and multiplications. Use a public oblivious
   envelope when those facts matter. Its padding is a real cost.
4. Static cross-region shifts require anchored chains. Multi-origin row-zero
   anchors are unsupported. Before generalizing, specify which logical call
   owns each first row. The guard enforces an invariant, so relaxing the
   check alone would be the wrong abstraction.

## Constants a verifier book shares with Rust

A SemVM verifier book written in Lean checks a child's transcript against
words the Rust prover also writes. A Rust change that the Lean did not
follow refused honest children three times on 2026-12-17: the
integer-multiplication family tag 11, the hand-copied pointer-link
schedules, and the protocol label `zk/v11`. Before changing any Rust site
below, change the Lean site with it. "Derived" means the Lean computes the
word from the named source. "Ties" means Lean `FixedPointSemVmVerifier.rustTies`
emits it into `fixed_point_semvm_verifier.ties`, and the test
`fixed_point_recursion::lean_ties::lean_ties_match_rust` (`panzk-zkvm` lib)
compares it with the Rust site.

| Constant | Lean site | Rust site | How it is tied |
|---|---|---|---|
| Hiding protocol label `panzk-zkvm/sem-vm/zk/v11` | `FixedPointSemVmVerifier.semVmZkProtocol`, words by `labelWords` | `sem_vm::PROTOCOL_ZK` | derived words; ties |
| Uniform-mode label `dsig-spine/zk/pcs/uniform/v1` | `zkUniformLabel` | `dsig_slab::zk::LABEL_PCS_MODE_UNIFORM` | derived words; ties |
| Transcript format word `dsig/w1` | `Dsig.Spine.BinPcsVerify.Transcript.formatWord` | `dsig_binfield::transcript::FORMAT_WORD` | ties |
| Descriptor version `binpcs/4` (`fp_child_plan_row`) | `Dsig.Spine.BinPcsVerify.descriptorVersion` | `pcs::DESCRIPTOR_VERSION` | derived; ties |
| Fold-group label `panzk-zkvm/fold-group/v1` (`fp_group_loop`) | `foldGroupLabel` | `dag_pcd::FOLD_GROUP_LABEL` | derived words; ties |
| Entry layout header: `"entry"`, its 11 variables | `entrySegment`, `entrySegmentVars` | `WordAndCo::segment_vars` of the emitted plain entries | derived words; ties |
| Entry run: 10 outer rounds, 56 sends, 1 product | `FpBank.entryRun` | `WordAndCo::hidden_shape`, `transparent_row_vars` | ties, on both plain entries |
| Entry run offsets 277, 287, 297 | `FpBank.EntryRun.segValOff`, `crossOff`, `words` | the native transcript | `fp_bank` differential reads the run at these offsets |
| Coprocessor family bound (12) | `CoprocessorFamily.count`, length of `CoprocessorFamily.all` | `sem_vm::HIDDEN_FAMILY_COUNT`; `visit_hidden!` asserts each tag below it at compile time | ties |
| Grammar family filter (no Twist) | `FpPcs.grammar`: below `count`, not `twist.tag` | `visit_hidden!` passes no tag 10 | derived bound; the Twist exclusion is not tied |
| `SEMFPVK1`, `SEMFPST1`, `FPVPBUS1` | `domFpVk`, `domFpSettled`, `schemaFpVpBus` (`tagWord`) | `fixed_point_recursion::DOM_FP_VK`, `DOM_FP_SETTLED`, `SCHEMA_FP_VP_BUS` | derived from the strings on both sides; ties |
| Bank digest tag `DFPBANK2` | `fpBankTag` | `fp_pcs::BANK_TAG` | derived; ties |
| Sponge domains 0x2D, 0x2E, 0x30 | `SemVmQueryPhase.paramsDomain`, `stmtDomain`, `Dsig.Emit.Duplex.domain` | `sem_vm::DOMAIN_BINPCS_PARAMS`, `keccak::DOMAIN_SEM_STATEMENT`, `DOMAIN_DUPLEX` | ties |
| Uniform rows `J = 16` | `FixedPointSemVmSpec.planUniformRows` (circuit and `uniformPlanGuard`) | `pcs::uniform::MIN_UNIFORM_ROWS_128` | ties |
| Plan bounds: bit_vars 18..40, `f0 >= 5`, 1..8 folds, pad bits < 24, rate 1..6, `q + 5 <= 2^pad`, `q + ceil((344 + 20 f0)/11) + 2 <= 2^row_bits`, encoding word < 2 | `planMinBitVars` … `planNeedPerF0` (`FixedPointSemVmSpec`), used by the circuit and `uniformPlanGuard` | `UniformPlan::check_shape`, the plans `BinPcsParams::for_target` gives at the `Standard128` and `Qrom148` targets | ties: every Rust plan of 2^22 to 2^40 bits must pass each bound, and `check_shape(1, q)` must return the Lean degree and multiples |
| Security budget: 80, 128 and 148 QROM bits, profile ids 1 and 2, target tags 1 and 3, RBR margin 136 | `budgetEverydayBits` … `qromRbrMarginBits` (`FixedPointSemVmSpec`), used by `fp_entry`, `fp_child_plan_row` and `FixedPointSecurityBudget` | `EVERYDAY80`, `STANDARD128`, `QROM148`, `BinZkProfile::id`, `BinTarget::transcript_tag`, `accounting::QROM_RBR_MARGIN_BITS` | ties. The 256 target-bit and 32 headroom-bit ceilings are the verifier's own |
| Statement header (book at word 1, entry and arguments at 9, pre-root at 13, outcome at 19, settled root at 20, 24 words) and params descriptor (field positions, 10 words before the folds) | `stmtBookWord` … `stmtHeaderWords`, `descVersion` … `descHeaderWords` (`FixedPointSemVmVerifier`) | `SemVmProgram::statement_bytes`, `BinPcsParams::descriptor_words` | ties: the test reads each field at the Lean position in a statement it builds and in every plan above |
| Pointer-link shared-batch word `PLSGB001` | `SemVmLabels.pointerLinkSharedWord` (`TransparentLinks.bind`) | `pointer_link::SHARED_BATCH_WORD` | derived from the string; ties |
| Keccak statements `dsig-spine/keccak`, `keccak-in-place` | `SemVmLabels.keccakStatement`, `keccakInPlaceStatement` (`TransparentHash`) | `dsig_slab::keccak::STATEMENT`, `keccak_in_place::STATEMENT` | ties |

A sequential parent accepts only `PROTOCOL_ZK` as its child's label, not
`zk-oblivious` or `zk-compact`. The child recorder refuses a small-table
child, whose reduced fibers it does not replay.

## Does the faster payment encoder transfer to SemVM?

On December 15 we alternated the pre-change test executable with a new
build of `two_payments_independent_or_shared` three times on Apple Silicon
with two threads. The shared book used the same fixed test seed. The
[FFT changes](../../docs/foundations/recursive-proof-budget.md#what-a-larger-evaluation-domain-really-buys)
apply directly to Compact20. The default schedule has less expansion.

| Paired payment | Proof only | Median prove before | Median prove after |
| --- | ---: | ---: | ---: |
| Default | 156,536 B | 54.0 ms | 52.4 ms |
| Compact20 | 96,728 B | 190.4 ms | 123.0 ms |

Compact20 decoding and verification took 5.62 ms before and 5.64 ms
after. The 32-byte successor is extra. All six payment tests passed.

## Checking a HOL4 library theorem

The [library test](../crates/panzk-zkvm/tests/zkhol_library_theorem.rs)
replays fourteen of the vendored [articles](../articles/pancake), HOL4's
theories from `min` to `option`: 954 exported theorems, 448,050 primitive
inferences. It slices out one theorem's whole derivation, back to HOL's
axioms and to definitions, and proves it on `zkhol_semvm`. The receiver
builds the goal hash itself from the statement and computes the theory root
from the axioms. Each axiom is a definition `c = t` or one of 41 statements
that are theorems of the certified Lean kernel (`HolBase.base_holds`): the
thirteen axioms of `bool`, and what the articles take without proof about
numbers, products, sums and options. The derivation stays hidden apart from
its size class and which regions ran.

`admit_hol_theorem` then declares the theorem's Lean translation, with every
definition unfolded, and a certificate of the Lean book cites the declaration.

| Theorem | Primitive steps | Arena / memo rows | Axioms of the base | Definitions | Rows of the Lean statement |
| --- | ---: | ---: | ---: | ---: | ---: |
| `boolTheory.IMP_ANTISYM_AX` | 2,480 | 2,504 / 1,850 | 10 | 0 | 22 |
| `optionTheory.OPTREL_eq` | 10,979 | 12,453 / 17,434 | 14 | 1 | 55 |
| `pairTheory.transitive_LEX` | 25,242 | 24,889 / 49,048 | 15 | 3 | 106 |
| `pairTheory.WF_LEX` | 36,487 | 43,519 / 90,251 | 15 | 6 | 132 |
| `sumTheory.SUM_EQUIV` | 39,859 | 41,203 / 73,688 | 20 | 2 | 146 |

Each was proved, verified and taken to Lean on 2026-12-24 at `abfafff9c`, one at a time with eight threads on a Ryzen AI 9 HX PRO 370
that other builds were using, so the times are loose. Hiding proofs, Standard128 under the Qrom128 target. The peak is of the whole test.

| Theorem | Activations | Execute and prove | Decode and verify | Certificate | Peak memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| `IMP_ANTISYM_AX` | 27,539 | 4.7 s | 37 ms | 634,544 B | 3.1 GB |
| `OPTREL_eq` | 156,470 | 43 s | 55 ms | 799,904 B | 12.2 GB |
| `transitive_LEX` | 374,050 | 209 s | 58 ms | 864,480 B | 18.4 GB |
| `WF_LEX` | 627,970 | 237 s | 64 ms | 934,120 B | 24.9 GB |
| `SUM_EQUIV` | 584,804 | 187 s | 39 ms | 932,776 B | 24.2 GB |

The book takes up to 2^24 memo rows and 2^20 arena rows or steps.

## Checking a Lean kernel proof term

[Regime 1 of the zkLean benchmark](../crates/panzk-zkvm/examples/zklean_reproducible_bench.rs)
checks the proof term Lean's kernel exported for each theorem in the universal
`zklean_semvm` book. The verifier calls `verify_closed` with two values from
its own copy of the `.export`:

* the goal hash of the theorem's type as the file states it, every bound
  variable universal (for `u64_roundtrip`, the `∀ x : UInt64` statement);
* the environment root of the 2,116 `Init` declarations before the benchmark
  theorems: 7,682 Merkle leaves, root `d55962e0…`.

Every declaration under that root is taken by its stated type: definitions,
inductive types, recursors and the `Init` lemmas the proof cites are not
checked again. The theorem itself is not an entry of its own environment.

| Lean theorem | Facts (after ProofCompiler) | Activations | Arena cells | Sponge blocks | Proof | Prove | Verify |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ZkLeanBench.one_add_one` | 715 (708) | 5,906 | 18,036 | 1,284 | 763,760 B | 3.14 s | 46.1 ms |
| `ZkLeanBench.u64_roundtrip` | 25,085 (24,342) | 165,215 | 457,072 | 23,629 | 1,055,472 B | 46.2 s | 29.4 ms |

Standard128 hiding proofs under the Qrom128 target, fixed benchmark seeds.
Measured on hbox (i9-12900, 24 threads, all cores) on December 17, 2026:

```sh
cargo run --locked --profile test -p panzk-zkvm --example zklean_reproducible_bench -- --regime 1 --no-e80
```

The process peaked at 24,007 MiB. That run also proves `one_add_one` and the
reflective LRAT path for the same `u64_roundtrip` statement, so the peak is not
`u64_roundtrip` alone. On a 6 GB cap the process was stopped once
`u64_roundtrip` proving began. Executing the book natively took 1.3 s.

## Optimizing exported Lean derivations

The [private proof compiler](../crates/panzk-zkvm/src/proof_compiler.rs) rewrites
the derivation before SemVM execution. A scaffolding pass used to snapshot the
whole redirect table twice per fact. On a 64-bit host this requested
`16 × facts²` bytes of copying per pass, about 10 GB for the larger example.
Both walks now borrow the table. Between hash-consing and final pruning, level
and expression IDs are append-only. Each optimization round extends the metadata
of the previous prefix, hashing each node once. The fact traversals use bounded
premise buffers and reuse sub-DAG costs when no exact redirects occurred.

| Lean export | Input facts | Expressions | Before | After |
| --- | ---: | ---: | ---: | ---: |
| ZkLeanBench.one_add_one | 715 | 510 | 2.234 ms | 0.895 ms |
| ZkLeanBench.u64_roundtrip | 25,085 | 10,856 | 849.762 ms | 43.131 ms |

These are medians for `ProofCompiler::compile` alone on December 15, 2026.
A local comparison compiled the old (workshop `c6f1e001`) and new compiler
sections together at opt-level 3 against the same library, alternating order
over nine pairs. The resulting witness debug representations agreed. Both
executions reproduced each export's goal hash. The timings exclude parsing,
derivation generation, execution and ZK proving. Run the existing benchmark
at each revision to inspect this stage separately.

```sh
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example zklean_reproducible_bench -- --regime 1 --skip-prove
```
