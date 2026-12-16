# One Sheetpan proof of the two-key join verifier

[16 December update on two-segment Lair admission and the next verifier](folded-successor.md)

15 December 2026 · [Circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix.rs) · [Cold replay](../../scripts/check-folded-join) · [Queue](proof-queue.md)

A fresh issuer took the 617,688-byte SDW1 join of two payment
histories and the requested endpoint. The SFR2 receipt is **428,696
bytes** by default. With twice the encoded domain it takes **374,560
bytes** for four stages or **380,368 bytes** for three.
A separate receiver with its own application keys, graph, origins and
requested tip checked the receipt. It received no SDW1, SSP1s, original
openings, prefix reductions, verifier programs or previously checked
verdicts. The two intermediate four-word states remain public.

**One application of the join verifier is inside the proof.** The
earlier [SDC1](compact-join.md) reader ran all 132,136 prefix bytes
natively. The SFR2 reader checks a fresh Slab proof of the underlying
relation. SFR2 is still terminal. There is no rule here for consuming
two SFR2s and producing another SFR2. This transparent Classical128
experiment supplies neither joint hiding nor a quantified arbitrary-depth
soundness theorem. In particular, sharing the transcript does nothing to
justify joint hiding of correlated views, links, outputs and openings.

## Exactly what crosses the boundary

| Part | SFR1 at `01ca535d2` | SFR2 default | `--rate16` | `--three-stage` |
|---|---:|---:|---:|---:|
| Tags, lengths and two intermediate states | 128 | 112 | 112 | 112 |
| Keccak arguments | 145,488 | 49,776 | 49,776 | 49,776 |
| Final codeword lookup | 9,320 | 9,320 | 9,320 | 9,320 |
| Unified reduction | 25,184 | 25,064 | 25,064 | 25,064 |
| Single terminal opening | 346,160 | 344,424 | 290,288 | 296,096 |
| **Entire packet in bytes** | **526,280** | **428,696** | **374,560** | **380,368** |

SFR2 replaces SFR1. The issuer and reader select the same profile in
advance via `Graph::with_fold_profile`. A packet cannot request another
profile. Each uses 29 variables, 9 final variables, 22 work bits and the
same target. Standard and Compact fold [6, 3, 3, 2]. ThreeStage folds
[6, 4, 4]. Standard uses rate 1/8 with 117 draws. The other two use
rate 1/16 with 87 draws and double the encoded domain. These are
**output** parameters. The constrained SDW1 still uses [7, 4], 12
final variables, 20 work bits and 116 queries.

The default saves 97,584 bytes from SFR1. Two 47,856-byte proofs and
two length words disappear, the reduction loses 120 bytes and the
opening loses 1,736 bytes on this input. All three profiles use one
opening, which accounts for their entire size difference. Savings
from SDW1 are 30.6%, 39.4% and 38.4%, respectively.
A two-stage output probe with the SDW1 schedule cost 545,528 bytes
even before adding full canopies. The four-stage verifier still needs
to be priced inside a successor proof.

## Which receipt should the next verifier consume?

The [schedule search](../../dsig-v2/crates/dsig-sheetpan/examples/folded_schedule.rs)
enumerates all two- through four-stage schedules for each of the two rates
with the other parameters fixed. Across 594 choices, moving from the
smallest expected packet to the three-stage schedule saves 1,218
directed hashes for an expected 8,726 additional PCS bytes. The real
packet difference here was 5,808 bytes. This is a candidate for the
successor, whose complete verifier costs remain unmeasured.

| Profile | Separate paths | Shared upper bound | Shared on this receipt |
|---|---:|---:|---:|
| Standard | 8,775 | 6,007 | 5,590 |
| Compact | 6,873 | 4,945 | 4,725 |
| ThreeStage | 5,655 | 4,209 | 3,993 |

Each entry counts TurboSHAKE permutations for authentication only.
The directed strategy reconstructs each queried leaf and path. The
shared bound counts at most min(2^j, draws) occupied internal nodes at
depth j. On a verified merged receipt, d distinct open leaves and s
supplied sibling hashes need d+s−1 internal hashes. Recover d from
the symbol count after adding back one omitted symbol for each distinct
fiber in the previous stage. Both strategies pay for leaf payloads,
addresses and padding. The SDW1 directed strategy with two depth-eight
canopies calibrates this calculation at 4,106 rows.

Even twice 4,209 exceeds 8,192 before transcript work. Sizing by
the observed 3,993 would be unsound as a capacity argument. A shared
circuit must also enforce branch addresses, duplicate consistency and
routing. The counts do not establish the cost or existence of such a
circuit. Compare a larger permutation table with sharing the commitment
between the two child views before choosing a fixed layout.

## One permutation table

The [recorder](../../dsig-v2/crates/dsig-sheetpan/src/transcript_tape.rs)
aligns the duplex after the joint inner proof, records the boundary and
keeps writing to that same tape. Both sides of the boundary retain
their 2,048-call limits. One set of absorb, padding, capacity and squeeze
constraints covers 2,749 calls. The final prefix output also links all
25 aligned words into the opening circuit. Authentication starts at row
2,749, consumes 4,106 rows and leaves 1,337 of 8,192 rows free. Previously
we proved the 8,192-row table and two more 2,048-row tables. The compiler
checks aggregate capacity before materializing the tape. The separate
SDO1 verifier keeps its external aligned state.

## How the certificate is assembled

1. The receiver chooses the two registered programs, graph structure,
   initial states and logical invocation counts. Intermediate states
   are proposed in graph order. The receiver derives the per-view
   statement words, all join preimages and the expected final state.
   A caller needing a particular intermediate must separately make
   that a requirement. This example asks for existence of an ordered
   dependency between two histories.
2. The [prefix tape](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/tape.rs)
   covers the descriptor, layout, length-prefixed header, commitment,
   run indices, proof messages and squeezes. The outer table root is
   linked to the next verifier. The [32,768-state Keccak argument](wrap-gkr.md)
   and [packed SelfShout](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/lookup.rs)
   produce four boundary claims. Each gets the correct local segment
   selector, I/O bit where required, and final view coordinate.
3. Both [view circuits](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/view.rs)
   check their own sumcheck chains. The existing verifier VM produces
   the two targets and the two weights at the first 28 coordinates
   of the same 29-coordinate challenge. The programs are compiled from
   the registered specifications. Each VM operand has a [direct static
   link](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/weights.rs).
   There is no freely supplied program or second private lookup table.
4. The [joint inner circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/inner.rs)
   absorbs the four ordered claims, derives the mixer, checks 29 rounds
   and the terminal weight equation, and binds the table evaluation.
   The right view has no independent inner proof. The last coordinate
   selects the view.
5. The [opening circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/opening.rs)
   takes the 25 aligned state words, first root, point and value on
   internal links. Its second root is absorbed by the opening transcript
   and checked by its authenticated tree. All 187 former public opening
   inputs are internal. The original merged opening is expanded into
   fibers with directed paths and full canopies. This proves the
   opening relation, without requiring identity of a redundant upper
   sibling encoding.

The measured registration has 29 variables, 142 public words derived
from the request and intermediate states, 3,661 equality ranges and
1,342,486 word equalities. The application graph in the example has
three nodes and two different payment keys. Larger graphs still have
to fit the declared lane, pin, tape and instruction capacities.

## Registration, speed and controls

`Graph::register_folded` builds the verifier from the chosen graph,
blank outputs and fixed-shape placeholder messages. It discards the
assignment. `FoldedVerifier::verify` can reuse that registration for
another requested tip. The diagnostic compares the complete layout,
Keccak registrations, lookup and spec digest with real compilation.
It also compares the derived joint point, value and aligned state to
the native verifier. Neither issuance nor admission uses that diagnostic
as proof authority. The final producer also checks its compiled
registration against the independent key and uses the latter to issue.
This catches mismatched wiring before paying for proving. It accepts
false assignments for the negative experiment.

For a single link at word j, the strided sum is exactly eq(lane, 0)
times eq(point, j). A shared pair of half-size equality tables factors
the latter product without division. A differential includes all-zero
and all-one coordinates. Above 26 high address bits the reader keeps
the generic strided formula to bound auxiliary table size.

The [inner prover](../../dsig-v2/crates/dsig-sheetpan/src/weight_sink.rs)
groups weights of the form `c[word] * b[bit]`. Before binding the low
six variables it needs the 64 by 64 cross table. It can sum the addressed
witness words, weighted by c, **before** multiplying by b. A copy link
therefore scans the XOR of its endpoints. A false link contributes its
actual residual. After binding, the prover takes the dot product of b
with the low equality table once, then scales each word. The same rule
works for five extension limbs with a common X basis and successive Y
multipliers, including planar FFT storage. Transcript inputs and their
preceding outputs also carry a common coefficient. Accumulate both
before expanding any bits.

On the same default SFR2 input, the first merged prover took 77.78 s.
Factoring links and canonical tails took this to 43.66 s. Factoring
the identity extension basis in the VM, lookup and FFT took it to
11.99 s. These three issuances produced identical bytes. The baseline
SFR1 prover took 78.76 s. These are local opt-level 1 observations
under varying load. They do not establish a verifier speedup.

The final runs also factored the transcript. Each used two threads.

| Profile | Issue | Registration | Cold decision | Peak RSS across cases |
|---|---:|---:|---:|---:|
| Standard | 11.67 s | 106.6 ms | 197.3 ms | 3.99 GB |
| Compact | 12.05 s | 83.7 ms | 165.8 ms | 5.15 GB |
| ThreeStage | 13.36 s | 103.8 ms | 175.8 ms | 5.17 GB |

Registration and decision times exclude application key construction. The Standard receipt
matched the first merged version byte for byte. Before and after the
transcript change all four Standard candidates and both available Compact
candidates (valid and altered path) matched exactly.

| Deliberate change | Result |
|---|---|
| Alter an SSP1 child's canopy, issue an SDW1 and then fold it | Complete descendant refused at OuterFinal |
| Substitute a child from a different origin, keep its actual terminal value | Complete descendant refused at OuterFinal |
| Alter a lower sibling in the original SDW1 opening and fold it | Complete descendant refused by the coprocessor (Shape) |
| Change the requested tip, either intermediate state, registered key, rate or fold schedule | Refused |
| Damage the packet tag, final opening, length or trailing data | Refused |

Each profile accepted the valid case and refused every complete false
descendant. Their byte lengths varied with the transcript.

| Input change | Standard | Compact | ThreeStage |
|---|---:|---:|---:|
| Damaged child canopy | 427,024 | 372,448 | 380,976 |
| Different origin | 434,736 | 373,408 | 383,680 |
| Damaged SDW1 lower path | 427,272 | 372,448 | 383,104 |

The detached child changes the final commitment. Feeding the original
tip to its issuer initially produced incompatible merged query shapes.
The stronger test takes only the sibling's public terminal value, retains
the receiver's original starting anchors, and issues against the correct
transcript for that request. The resulting failure is in the proof
equations. No receiver treats an issuance error as a proof refusal.

## Run

Use a checkout with the workspace dependencies available. From the root:

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example recursive_dag
tool=target/debug/examples/recursive_dag
scripts/check-recursive-dag "$tool" --bridge --seals 2 --negative
# Set RUN to that command's printed artifact directory.
scripts/check-folded-join "$tool" "$RUN" --negative
scripts/check-folded-join "$tool" "$RUN" --negative --rate16
scripts/check-folded-join "$tool" "$RUN" --negative --three-stage
# Set FOLD to the printed directory of a verified run.
cargo run --locked --offline -j2 -p dsig-sheetpan --example folded_schedule -- "$FOLD/receiver-fold/folded"
```

Use `--reuse "$FOLD"` with the same profile to check the four cases
again without issuance. The second runner prints the location of the new receipts, sizes,
registration and decision times, and issues each candidate in a separate
process. It never copies original proofs into the final receiver's
directory. The earlier runner also supplies a fixture for the opening
tests. For the differential, set FOLD to the second runner's directory.

```sh
export DWW_SDW1="$RUN/receiver/fold"
export DWW_SDW1_STATEMENT="$FOLD/issuer-fold/statement"
export DWW_WRAP_FIBERS="$DWW_SDW1.fibers"
export DWW_WRAP_STATE="$DWW_SDW1.state"
export DWW_WRAP_CLAIM="$DWW_SDW1.claim"
cargo test --locked --offline -j2 -p dsig-sheetpan --lib -- \
  transition::join::prefix:: transition::join::wrap:: unified:: weight_sink:: transcript_tape:: \
  gadgets::wrap_fiber:: fft_gkr:: bshout:: step_vk_build_and_genesis \
  --include-ignored --test-threads=1
```

The local offline Cargo index lacked the newly locked `iroh` 1.7.0
of another workspace member. The measured run linked the current Rust
sources and example directly against warm dependencies in an isolated
directory. The workspace lockfile was left unchanged. All 33 scoped
tests passed. No live payment was made.
