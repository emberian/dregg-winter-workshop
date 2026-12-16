# One Sheetpan proof of the two-key join verifier

15 December 2026 · [Circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix.rs) · [Cold replay](../../scripts/check-folded-join) · [Queue](proof-queue.md)

A fresh issuer received the 617,688-byte SDW1 join of two payment
histories and the requested endpoint. It produced **526,280 bytes**.
A separate receiver with its own application keys, graph, origins and
requested tip verified those bytes. It received no SDW1, SSP1s, original
openings, prefix reductions, verifier programs or previously checked
verdicts. The two intermediate four-word states remain public.

**One application of the join verifier is now inside the proof.** The
earlier [SDC1](compact-join.md) reader ran all 132,136 prefix bytes
natively. The SFR1 reader checks a fresh Slab proof of the underlying
relation. SFR1 is still terminal. There is no rule here for consuming
two SFR1s and producing another SFR1. This is a transparent Classical128
experiment. It supplies neither a joint hiding result nor a quantified
arbitrary-depth soundness theorem.

## Exactly what crosses the boundary

| Part | Bytes |
|---|---:|
| Format tags, six lengths, two intermediate states | 128 |
| Paths and canopy Keccak proof | 49,776 |
| Opening transcript Keccak proof | 47,856 |
| Prefix transcript Keccak proof | 47,856 |
| Final codeword lookup proof | 9,320 |
| Unified reduction | 25,184 |
| Single terminal opening | 346,160 |
| **SFR1 packet** | **526,280** |

The net saving against SDW1 was 91,408 B (14.8%). Against the separately
measured 536,896 B SDC1 it was 10,616 B. The new opening is bigger than
SDC1's terminal opening. The important difference is which verifier is
responsible for deriving the opening statement.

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
from the request and intermediate states, 4,014 equality ranges and
1,369,513 word equalities. The application graph in the example has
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

The first isolated receiver took 5.27 s including registration.
Most direct VM links have count one. For one such link at word j,
the strided sum is exactly eq(lane, 0) times eq(point, j). A shared
pair of half-size equality tables factors this latter product with
no divisions. The [optimized reader](../../dsig-v2/crates/dsig-sheetpan/src/unified.rs)
accepted the same proof with registration 67–113 ms and decision
166–229 ms across local runs. A differential includes all-zero and
all-one coordinates. Above 26 high address bits the reader keeps the
generic strided formula to bound auxiliary table size. Times exclude constructing the application keys.
The full reissue took 77.18 s in the warm opt-level 1 build. An earlier
opt-level 2 probe took 50.46 s and peaked at 3,545,595,904 B. These are
single observations under varying load. The final reissue using the
independent registration took 78.76 s, peaked at 3,583,901,696 B,
matched the original packet byte for byte, and verified in 166.63 ms
after 67.24 ms of setup.

| Deliberate change | Result |
|---|---|
| Alter an SSP1 child's canopy, issue an SDW1 and then fold it | Complete 522,824 B descendant refused at OuterFinal |
| Substitute a child from a different origin, keep its actual terminal value | Complete 521,944 B descendant refused at OuterFinal |
| Change the requested tip, either intermediate state or the registered key | Refused |
| Damage the packet tag, final opening, length or trailing data | Refused |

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
```

The second runner prints the location of the new receipts, sizes,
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
  transition::join::prefix:: transition::join::wrap:: unified:: step_vk_build_and_genesis \
  --include-ignored --test-threads=1
```

The local offline Cargo index lacked the newly locked `iroh` 1.7.0
of another workspace member. The measured run linked the current Rust
sources and example directly against warm dependencies in an isolated
directory. The workspace lockfile was left unchanged. All 20 scoped
tests passed. No live payment was made.
