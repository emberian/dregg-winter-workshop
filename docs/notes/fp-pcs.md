# Checking recursive openings in the SemVM guest

The main workloads are a zkLean upgrade and two HOL proofs from
a pinned prime library. A separate five-step counter tests whether the verifier can consume its own opening
under one registration. The standard 13-region verifier remains unchanged.
Both experimental routes use the fixed-point counter's Qrom148 budget.

The tables below are earlier baselines. For the current emitter see
[guest routing and relocation](guest-routes.md), [structural query
ordinals](guest-ordinals.md) and [the evidence planner](evidence-plans.md).
The positional comparison uses `--positional` before the workload flag.
The new registrations have different digests and must be kept with
their own receipts.

## Reflected zkLean upgrade

The [demo](../../panzk/crates/panzk-zkvm/src/fp_upgrade.rs) wraps the
[UpgradeFloor theorem](../../panzk/lean/PanZk/ZkLean/UpgradeFloor.lean).
The reflected command changes iterative spending to batched spending.
The approved goal requires refinement and liveness. In particular a live
tab can expire with its budget intact, and spending from a positive
balance decrements it. This is a proof experiment. It installs no code.

The first process parses 6,149 facts, reflects the upgrade in zkLean
and writes a real hiding certificate. The next process receives just
the certificate, registered programs and plans. It reconstructs the
public statement from the pinned environment, empty port list, approved
goal and reflected mode. The two halves of the Zolean settlement hash
are already suitable frontier values. A 35-region parent fixes entry
15, header cell 10 and command 67,174,913. It checks the pre-root and
the settlement hash and runs the q31 opening guest. The third process
reopens the public parent with the verifier registration and the embedded
zkLean book, without the child, its DAG or its opening plans. Changing
the final goal byte or switching to ordinary theorem mode failed.

| Stage | Observation |
|---|---:|
| Child proof including Zolean serialization | 906,136 B in 27.16 s |
| Child opening payload | 623,864 B |
| Host preflight / prefix and advice / matrix work | 7.8 / 55.7 / 6.9 ms |
| Valid guest execution | 361 ms |
| Parent committed data | 15,415,568 words |
| Parent proof generation | 31.51 s |
| Parent opening payload | 624,392 B |
| Parent DRGFP002 with 28 matrix groups | 1,484,312 B |
| Cold decision including registry | 406 ms |

The independently registered book is 4,389,167 bytes. The q31 parent
uses 20,571 mask slots versus 7,027 in the child. Both openings use
the same width but this registration only accepts one reflected leaf.
Wrapping increases the complete receipt by 578,176 bytes. The experiment
exercises the opening, transcript and frontier obligations below. It
does not replace the original upgrade gate's full certificate check.

Use the emitter and test executable from the reproduction instructions
below. Producer, wrapper and receiver are independent processes; the
receiver sees only the book and the parent, copied to a cold directory.

```sh
W="$D/upgrade-run"; mkdir -p "$W/cold"
t() { "$TEST_BINARY" --ignored --exact "fixed_point_recursion::upgrade::$1" --nocapture --test-threads=1; }
DWW_UPGRADE_DIR="$W" t produce   # also writes the leaf's run grammar, grammar.txt
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --upgrade "$D/upgrade" "$W/grammar.txt"
cp "$D/upgrade/fp_with_leaf.sembook" "$W/cold/"
DWW_UPGRADE_DIR="$W" DWW_FP_PCS_INLINE="$D/upgrade" t wrap   # prints guest_openings=1
cp "$W/upgrade.fp" "$W/cold/"
DWW_UPGRADE_DIR="$W/cold" DWW_FP_PCS_INLINE="$W/cold" t reopen
```

## Two independently issued HOL certificates

The [pair guest](../../panzk/crates/panzk-zkvm/src/fp_hol.rs) checks
the ordered results P(2026), P(2033), where P(n) means there exists a
prime at least n. Each producer replays the [OpenTheory article](math-hol.md),
specializes the approved unbounded-primes result, checks its conclusion
against a separately constructed target and issues a hiding certificate.
The receiver pins both full sequent hashes and the common theory.
These are public, unpadded trace classes. The two existential statements
can share a prime.

Both proofs have width q27. The book uses one compiled parameter schedule
and two relocated opening programs with distinct Shift(0) origins. Position
selects a program. Both leaves must be ordinary theorem entries under the
same theory binding. The first frontier half binds that theory and empty
ports. The second binds the two goal commitments in order. The cold check
rejected swapped goals, a duplicate first goal and a changed theory.
The result is a pair of sequents. Converting that pair to a single HOL
formula needs an introduction rule.

| Measurement | Result |
|---|---:|
| Child certificates | 553,408 + 552,992 B |
| Guest opening checks / native suffix checks during wrapping | 2 / 0 |
| Host preflight / prefix and advice / matrices | 7.6 / 42 / 289 ms |
| Matrix source claims → final groups | 44 → 22 |
| Guest execution / parent proving | 323 ms / 17.43 s |
| Tiled words / parent masks | 17,709,723 / 30,777 |
| Complete q31 parent including 620,472 B opening | 1,887,320 B |
| Cold decision including setup | 508 ms |

A producer with both derivations can instead run `hol_library` with
two bounds and one `--guest` path. Both direct routes were decoded
and checked against the independently constructed targets on seven
warm passes at Qrom148. Two separate checks took a median 35.683 ms
and used 1,106,400 B. One ordered HOL bundle took 20.522 ms and
607,784 B. Its shared derivation used 40 steps, 168 nodes and 153
memos versus 42, 220 and 152 in total for the separate derivations.
The bundle proves one selector equality. It needs access to both
derivations and cannot replace two already sealed proofs in place.
These warm times exclude registry setup and are not directly comparable
to a cold parent check.

The parent costs 780,920 B more than the two children. It moves both
opening checks into one execution. The [Everyday80 diamond](hol-diamond.md)
instead verifies four certificates on the host, reusing a shared bundle
and discharging the two projections into a single HOL formula. The two
experiments use different claims, profiles and disclosure policies.

After building the test executable and emitter below, use a fresh directory.
Only producers need the article. The book and parent go in a separate
directory for the cold check.

```sh
article="$HOME/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art"
cargo build --locked -j2 --profile test -p panzk-zkvm --no-default-features --example hol_library
W="$D/pair-run"; mkdir -p "$W/cold"
for b in 2026 2033; do
  /usr/bin/time -l target/debug/examples/hol_library --prime-at-least $b --guest "$W/$b.zolean" "$article"
done
t() { /usr/bin/time -l "$TEST_BINARY" --ignored --exact "fixed_point_recursion::hol_pair::$1" --nocapture --test-threads=1; }
DWW_HOL_DIR="$W" t grammar   # the run grammar both proofs share, grammar.txt
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --hol-pair "$D/pair" "$W/grammar.txt"
cp "$D/pair/fp_with_leaf.sembook" "$W/cold/"
DWW_HOL_DIR="$W" DWW_FP_PCS_INLINE="$D/pair" t wrap   # prints guest_openings=2
cp "$W/pair.fp" "$W/cold/"
DWW_HOL_DIR="$W/cold" DWW_FP_PCS_INLINE="$W/cold" t reopen
```

Report peak resident bytes for the two producers, `wrap` and `reopen`
separately (`time -v` on Linux). These are per-process high-water marks
including setup. The earlier timing table has no RSS sample. To reuse
existing certificates, copy `2026.zolean` and `2033.zolean` into `$W`
instead of producing them.

## What changed in the bank

Each coefficient weights five consecutive physical words. The new
`mergeBankWeights` groups the five limb contributions by column pairs,
then by groups of four after the low bits have been consumed. Upper
equality-table reads and products are shared only within a group. A
row rollover preserves these group boundaries when the reserved pad
is aligned. Otherwise the compiler skips that merge. On q31 and q32,
the per-slot region went from 66 to 42 cell reads, 40 to 29 field slots
and 467 to 328 body words before tiling. The bank hash still consumes
every coefficient in order.

The [query schedule](guest-bank-power.md) now derives the terminal scale
for each registered leaf from the authenticated λ and fixed run grammar.
This also checks the last product pair for each product-bearing run.
Two runs can have identical slot counts but different query counts.
Dynamic predecessors still owe the absolute query ordinal.


The same 906,136-byte upgrade child above also ran through the new
slot code and registered query schedule. The q31 guest used 13,843,984
tiled words, including 4,816,896 for slots and pointers. Its complete
parent grew by 1,512 B to 1,485,824 B and verified cold. These are
different registrations. Local runtime varies with concurrent work.

## Which child work moved in the sequential book

* The first step has one q20 leaf opening. Later steps require a predecessor
  followed by a leaf. The child row selects exactly one relocated verifier
  using the checked role and transcript bit width. Each route binds the
  full parameter digest, ordinary opening statement and bank digest.
  An unregistered predecessor width cannot fall back to a native opening.
* The [append harness](../../panzk/crates/panzk-zkvm/src/fixed_point_wire.rs)
  decodes the prior receipt in the combined experiment and compares the
  expected step count and endpoints. It does not first verify its proof.
  The prover checks public pins and matrix claims, verifies the hidden
  coprocessor prefix natively, and constructs both sets of opening advice.
  During recording it skips the native PCS suffix for each guest route.
  Preparing transcript views and fold advice still costs host work.
* The [shared tail region](../../panzk/lean/PanZk/Zkvm/FpPcs.lean)
  reads the actual packed coefficients used in the PCS. It locates the
  header via the selected opening's own field-advice pointer. The count
  must equal the child transcript's mask count and the pad width must
  equal the route's. The last 2n slots belong to the n ClaimBatch rounds.
  Going backwards, with output scale s and authenticated challenge r,
  the row requires c₀ = s and c₂ = sr + sr², then passes sr to the
  preceding round. This works at r = 0 and r = 1. The first scale read
  is the last c₀. Its zero status must match λ since earlier queries
  precede ClaimBatch. The exact exponent is checked for the three
  registered leaf schedules. The predecessor checks only the final
  channel pair relative to this scale.
* Each enabled role is tested separately. A changed last c₂ must trap
  in the first reverse row for that child, before hashing its bank.
  Additional tests change the bank digest, opening lane and relocation
  alignment. The verifier checks a fresh receipt without the producer's
  Arena, opening plans or earlier receipts.

The parent still needs constraints for the complete hidden coprocessor
algebra, logical matrix queries and bank derivation. Sharing work across
openings requires a joint hiding analysis including the published shape.
These results measure guest execution for a particular registered chain.
They do not establish arbitrary-depth induction.

## Five steps with factored slot arithmetic

The same 14,785,885-byte registration ran throughout. Each child after
the first came from a different producer process. At step five the guest
also rejected a changed entry product weight and a changed predecessor
channel weight before the respective reverse walks.

| Step | Width | Data words | Output masks | Opening B | Complete B | Prove s |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 28 | 2,268,928 | 16,152 | 453,584 | 1,108,656 | 2.42 |
| 2 | 31 | 18,611,152 | 28,160 | 624,408 | 1,764,880 | 18.31 |
| 3 | 32 | 33,483,126 | 29,294 | 697,304 | 1,883,496 | 36.55 |
| 4 | 32 | 33,169,142 | 29,335 | 692,504 | 1,880,336 | 36.70 |
| 5 | 32 | 33,169,142 | 29,335 | 694,296 | 1,882,128 | 35.17 |

All five cold checks passed. See the [capacity analysis](guest-capacity.md)
for which bounds are conditional and [Lean induction](guest-induction.md)
for the remaining implementation and extraction premises.

## Earlier comparison before factoring the slots

A single 14,714,405-byte verifier registration handled four successive
producers. Each successor used only the preceding public receipt, the
new transition and the registered programs and plans. Each cold process
checked the canonical round trip, count and endpoints. The default
registration refused the final receipt. qN means N bit variables, not N
sampled positions. Timings are single local observations with two workers.
The tests used a scoped rustc test build with optimization level one and
warm Cargo test dependencies. Guest milliseconds time one valid SemVM
execution. Parent proving excludes child production and host preparation.
Cold verification includes registry setup. Proof size varies with openings.

| Step | Guest openings | Parent | Tiled words | Guest ms | Prove s | Opening B | Complete B | Cold ms |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | q20 | q28 | 2,342,157 | 44 | 2.69 | 455,568 | 1,110,640 | 744 |
| 2 | q28, q20 | q31 | 23,303,146 | 314 | 20.84 | 624,408 | 1,764,880 | 849 |
| 3 | q31, q20 | q32 | 41,921,086 | 487 | 40.82 | 699,128 | 1,885,960 | 785 |
| 4 | q32, q20 | q32 | 42,242,210 | 605 | 40.79 | 689,784 | 1,878,256 | 783 |

A fresh leaf-only control including the reverse check cost 1,228,752 B
at step two with 5,884,472 tiled words. Adding the predecessor route
and its controls cost 536,128 B more here. At step four the host spent
11 ms on public preflight, 142 ms on prefix verification, recording and
opening advice, and 1.3 ms on matrices. Its two input opening objects
totalled 804,424 B. The guest checked 104 final bank slots in 52 rows.

Step four consumed 29,310 predecessor slots and produced 29,351 slots.
The q32 placement has 7,930,206 data words of slack on this trace.
The width repeated once. This is neither a fixed byte length nor a bound
for all challenge paths. Crossing 32,768 bank rows would double that
region's ordinary lane class.

## Plan for the next guest

1. **Reduce the bank first.** The new step-four profile charges 17,325,056
   words to the two slot regions and their Arena pointers, followed by
   7,323,648 for the duplex and its pointers. Together they use 74% of
   the layout. The reverse check itself takes 7,680 words with pointers.
   Derive the sparse query order and exact λ powers per family. Generate
   coefficients at their consumers, retaining a checked accumulator for
   overlapping slots. Compare to the native sparse query including zeros
   and pad crossings. The five-limb factoring above leaves the digest
   chain and a repeated stream of dynamic table reads.
   Keep the complete bank commitment until the replacement binds every
   coefficient and its order.
2. **Price a closed envelope.** Price the worst-case merged paths,
   transcript calls, physical Arena, all mask slots and the layout of
   the verifier that consumes that same envelope. Require the next shape
   to fit before optimizing any one trace. Repeating a disabled suffix
   needs the same checked placement in producer and verifier. Compare
   complete receipts and powers of two crossed, including the new
   obligations from step one.
3. **Move the shared dependency into the guest.** Use the [HOL diamond](hol-diamond.md)
   as the reference. Bind each imported sequent to a previously checked
   exported conclusion under the same theory. Prove a projection and a
   join, then test a diamond with one common lemma. A visited set on the
   host cannot justify skipping verification in the guest. Authenticate
   the set, the import edges and a decreasing rank, and charge once per
   distinct checked interface. Distinguish reusable mathematical facts
   from single-use Lair effects. Anchorcall and Powercall policy still
   owns authorization, effect identity and settlement.
4. **Instantiate the induction theorem.** Relate the guest checker to
   actual accepted child verification including the transcript grammar,
   every hidden equation, matrix points, bank and opening. Prove the
   base and recursive cases with an explicit remaining assumption set
   and a composition budget. Require the same statement and an independent
   joint hiding argument before replacing native checks in an application.

## Reproduce the combined experiment

Use the compiled test executable printed by Cargo. The emitter writes a
single registered book and per-width transcript and query plans. Keep the
book fixed across steps. Each append and each check is a fresh process;
the checker reads a cold copy of the book, and the default registry must
reject the last experimental receipt.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
D=$(mktemp -d /tmp/fp-guest.XXXXXXXX)
(cd panzk/lean && lake build panzk-fp-pcs-emit)
cargo test --locked -j2 -p panzk-zkvm --no-default-features --lib --no-run
TEST_BINARY=...   # the "unittests src/lib.rs" executable printed above
DWW_WRITE_GRAMMARS="$D" "$TEST_BINARY" --ignored --exact sem_vm::ordinals::tests::counter_registered_grammar
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --inline "$D" 20 190 "$D/counter.txt" 28/187 31/186 32/186
mkdir "$D/cold"; cp "$D/fp_with_leaf.sembook" "$D/cold/"
t() { "$TEST_BINARY" --ignored --exact "$1" --nocapture --test-threads=1; }
for n in 1 2 3 4 5; do
  DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=$n DWW_FP_PCS_INLINE="$D" \
    t fixed_point_wire::chain_tests::append_in_new_process > "$D/step$n.log" 2>&1
  mv "$D/root.next" "$D/root"
  DWW_FP_PCS_RECEIPT="$D/root" DWW_FP_PCS_INLINE="$D/cold" DWW_FP_PCS_STEPS=$n \
    t sem_vm::query_tests::fp_pcs::reopen_inline_counter_receipt
done
DWW_FP_PCS_RECEIPT="$D/root" DWW_FP_PCS_STEPS=5 \
  t sem_vm::query_tests::fp_pcs::reopen_inline_counter_receipt
```

Each step log prints `fp children=N host_openings=0 guest_openings=N`
(N = 1 at the first step, 2 after) and the receipt size. Use
[the shape profiler](../../panzk/crates/panzk-zkvm/examples/profile_recursive_shape.rs)
on each step log (see [recursive shape](recursive-shape.md)) to price the active regions and next bank.
The registry, query schedule and protocol profile must be chosen by the
verifier independently of the receipt.

## Earlier leaf-only control

The original experimental 28-region book extends the 13-region fixed-point
verifier with a complete one-claim, Qrom148 uniform opening verifier for
the counter leaf. One producer created the base receipt, another process
verified it and appended a transition, and a third reopened the public
two-step receipt. The test path defers the native leaf PCS check to
the parent execution. The predecessor's own PCS still runs on the host.

| Integrated counter | Step one | Step two |
|---|---:|---:|
| Leaf bit variables | 20 | 20 |
| Parent bit variables | 28 | 29 |
| Parent Arena words after execution | 84,664 | 215,700 |
| Complete DRGFP002 receipt | 1,082,712 B | 1,219,776 B |

The second receipt included 521,464 opening bytes. The cold checker had
the compiled counter, the independently supplied experimental verifier
book and the receipt. It used no producer Arena or transcript plans.
The local unoptimized wrapper took 753 ms including registry setup.
The ordinary registered book rejected the same bytes. The test separately
changed the expected count and endpoint and required rejection.

The remaining induction obligations include deriving the folded bank
from all hidden equations inside the parent, authenticating the full
prefix and leaf matrix claims, and checking the predecessor opening.
In particular, the commitment to the folded bank does not prove how
its coefficients were obtained. No joint hiding conclusion follows
from the opening experiment.

## Checked statement

The [opening book](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) reuses
`SemVmQueryPhase` for the aligned transcript, sampled queries, merged
Merkle paths, folds, final codeword, ring switching and ordinary field
advice. A replacement final region mirrors `SemVmQueryPhase.finSrc` with
the two additional terms in `dsig_binfield::pcs::verify_inner`. The
one-claim schedule adds η times the bank value to σ at the start and
η times the bank weight to W at the terminal equation. Both final
regions currently duplicate the common recurrence.

The book checks the weight using short equality tables computed from
the sumcheck challenges. It derives the address of every limb from the
registered layout. Start at row zero and column 2^pad_bits. After each
word advance the column, rolling over at the row boundary to the next
row's first unreserved column. The code index has the row in its low
f0 bits. Each mask slot has five consecutive words, including slots
that cross a reserved pad. Multiplying the equality factors by
1, Y, Y², Y³ and Y⁴ and summing them gives a single factor per slot.
The harness cross-checks the complete native sparse query, including
the five shifts and the physical indices. Suppressed slots receive zero.

Let D be the ordinary opening digest binding the parameter descriptor,
aligned 25-word state, commitment root, permuted evaluation point and
claimed value. Write H for TurboSHAKE256 with domain 0x2e, 32 output
bytes, and little-endian words. The extended digest is

```text
h₀     = H(0x324b4e4142504644 || D || bank.value || number_of_slots)
hᵢ₊₁   = H(hᵢ || coefficientᵢ)
result = h_number_of_slots
```

The [relocation pass](../../panzk/lean/PanZk/Zkvm/FpPcsLink.lean)
translates region IDs and Arena reads and passes a dynamic even cell
base through calls. It converts enabled allocator results back to
relative addresses and restores the absolute digest address at the
caller. The child region checks both D and the extended digest.
The extended digest feeds the existing salted VP accumulator after
the ordinary statement and opening digests. The three integrated
mutation controls change a bank digest limb, an opening lane word,
and the base alignment independently.

Each shape needs its own registered code. The Shift(0) transcript
template assumes one invocation per shape. The sequential leaf uses
the q20 book once. Source programs compiled with this optional check
have a different digest. The default 13-region book regenerated
byte-for-byte identically.

## What the bank compression buys

The previous verifier evaluated one complete equality product per physical
word. The new verifier carries one coefficient per logical slot and
reuses checked equality tables. These standalone executions and proofs
measure the opening component independently of the parent.

| Standalone Qrom148 | Counter leaf | First predecessor |
|---|---:|---:|
| Native bit variables | 20 | 25 |
| Fold schedule | 5 | 6, 3 |
| Queries | 190 | 187 |
| Physical terms | 2,815 | 39,820 |
| Logical slots | 563 | 7,964 |
| Equality table words | 1,536 | 2,304 |
| Earlier Arena words | 91,300 | 404,264 |
| Compact Arena words | 79,316 | 207,390 |
| Earlier hiding layout words | 8,388,608 | 134,217,728 |
| Compact hiding layout words | 4,194,304 | 16,777,216 |
| Compact layout committed variables | 27 | 29 |
| Example opening-verifier proof | 801,056 B | 977,704 B |
| Example proof time, two workers | 4.60 s | 24.71 s |
| Example verification time | 41.44 ms | 51.59 ms |

The predecessor here was produced by the original fixed-point book.
The opening verifier itself proved a q30 opening at the next layer.
Executing that q30 verifier took 10,087 logical slots, 292,934 Arena
words and a 33,554,432-word hiding layout with 30 committed variables.
The q30 opening execution succeeded. These observations cover two
successive shapes and give no general capacity bound. Arena sizes and
proof lengths vary with sampled paths.

## Reproduce the standalone and leaf controls

Run under the workshop Lean and Cargo locks. The emitter is the
`panzk-fp-pcs-emit` executable of `panzk/lean` (root
`PanZk.Zkvm.FpPcs`).

```sh
D=$(mktemp -d /tmp/fp-pcs.XXXXXXXX)
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
(cd panzk/lean && lake build panzk-fp-pcs-emit)
DWW_WRITE_GRAMMARS="$D" "$TEST_BINARY" --ignored --exact sem_vm::ordinals::tests::counter_registered_grammar
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --inline "$D" 20 190 "$D/counter.txt"
```

The last argument before any predecessor rows names the leaf's run grammars (`-` for none):
the counter's, written by the verifier's recorder (`SemVmProgram::registered_grammar`).

The Qrom148 schedule reuses the Qrom128 folds,
sets target tag 3 and recomputes the query count. The emitter takes
the native query count as input. The independent statement binds the
descriptor. The registered parameters must match the child.

Use the [test harness](../../panzk/crates/panzk-zkvm/src/fp_pcs.rs)
with a new directory for each receipt chain. Only test builds support
the experimental registry override. The test process chooses its book
once, before reading the receipt.

```sh
run_fp_test() {
  cargo test --offline --locked -j2 -p panzk-zkvm --lib -- "$1" --ignored --nocapture --test-threads=1
}
DWW_FP_PCS_INLINE="$D" DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=1 run_fp_test append_in_new_process
mv "$D/root.next" "$D/root"
DWW_FP_PCS_INLINE="$D" DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=2 run_fp_test append_in_new_process
mkdir "$D/cold"
cp "$D/fp_with_leaf.sembook" "$D/cold/"
DWW_FP_PCS_INLINE="$D/cold" DWW_FP_PCS_RECEIPT="$D/root.next" run_fp_test reopen_inline_counter_receipt
DWW_FP_PCS_RECEIPT="$D/root.next" run_fp_test reopen_inline_counter_receipt
```

For standalone differential execution, the ordinary q20 artifacts are
already present. The optional proof flag also proves the opening book
and verifies the canonical round trip and a changed expected root.

```sh
DWW_FP_PCS_DIR="$D" DWW_FP_PCS_PROVE=1 run_fp_test uniform_counter_child_opening
```

The standalone `--linked` emitter option adds a minimal caller at a
nonzero base. The standalone `DWW_FP_PCS_BITS` filter limits checks
to one child size. With `DWW_FP_PCS_NEST=1` and the proof flag, the
harness also executes the next opening. Emit its shape separately in
the same directory, for example `panzk/lean/.lake/build/bin/panzk-fp-pcs-emit "$D" 30 186`.
