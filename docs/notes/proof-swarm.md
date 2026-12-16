# Recursive verifier and guest integration · 15 December 2026

[Proof log](proof-log.md) · [Application recursion](endpoint-recursion.md) · [Graph reduction](wrap-shapes.md)

## What a receiver can do

SSP1 extends one registered history. SDG2 combines two to four SSP1
receipts into a terminal decision. SDW1 fixes the two-input case to a
schedule we can compile. It also remains terminal. **A prover cannot yet
take two SDW1 receipts alone and produce a third.** No host decision of
child validity is an admissible substitute in that experiment.

One local replay used two independent keys for the single and double
payment entries. Each account executed four calls. The second history
started at the first history's final commitment. This binds a dependency
between two accounts without moving funds between them.

| Object or measurement | Observed |
|---|---:|
| First SSP1 | 526,584 B |
| Second SSP1 | 524,336 B |
| Sum | 1,050,920 B |
| SDW1 including both canopies | 617,688 B |
| Saved | 433,232 B (41.2%) |
| Join prover, excluding leaf issuance | 23.77 s |
| Fresh receiver decision, excluding key construction | 46.6 ms |

The receiver pinned the book, keys, origins, dependency and expected tip.
The linker produced complete candidates even for the detached origin
and the altered child. The receiver refused both at the algebraic checks.
It also refused changed canopy bytes, swapped inputs and a different
registered format. Native lengths vary with merged query paths.

The [streaming inner reduction](inner-stream.md) is enabled for binary
joins. It regenerates the left prefix, trading that computation for a
drop from 20 to 10.625 GiB of peak dense weight buffers. A separate
616,920-byte run peaked at 15,448,309,760 B for the whole process
including leaf issuance. This is a memory observation, not a speedup
estimate. [BinaryInner](binary-inner.md) bounds the interactive reduction
of six fixed claims to one for independent uniform challenges. It leaves
Fiat–Shamir, PCS and implementation correspondence open.

## What went into the recursive verifier

[Graph::bridge](../../dsig-v2/crates/dsig-sheetpan/src/transition/join.rs)
uses 29 variables, one unbatched opening, two 256-node canopies and
the `[7,4]` schedule at Classical128 with 20 work bits. This explicit
control is separate from the Everyday80 demo default. The normal verifier
checks canopy roots and the opening. `inspect_bridge` additionally records
the [32,768-state Keccak reduction](wrap-gkr.md) and replays the PCS
transcript through the next squeeze. Its exported `fold.fibers` is test
input only. A receiver never accepts the file as evidence.

The [fold gadgets](wrap-fiber.md) now agree with all 116 draws on the
two-key run, from leaf absorption through evaluation against the final
polynomial. They were tested on the same opening in separate regions.
The next joint proof must connect their ports, enforce the transcript,
select a symbol by the four low query bits, check both paths and the
lookup into the final codeword, and reduce the two outer verifiers and
shared boundary claims. It must fit its own next key. The decisive test
is still a fresh prover with just the two prior joins, then a fresh
receiver with just their descendant, including a false ancestry control.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
scripts/check-recursive-dag target/debug/examples/recursive_dag --bridge --seals 2 --negative
# Set RUN to the printed artifact directory.
DWW_WRAP_FIBERS="$RUN/receiver/fold.fibers" cargo test --offline --locked -j2 -p dsig-sheetpan --lib wrap_fiber_recorded_opening -- --ignored
```

## How much real computation fits

[Irregular weights](irregular-weights.md) and [scheduling](vm-scheduling.md)
raised word-only registration from **447 to 569 of 604** regions on
the [same census](proof-log.md). All 181 outside the vp_ and tx_ families
fit, including all 24 zkLean, 12 zkHOL and 13 fixed-point verifier
regions. Of the remaining 35, 32 exceed raw geometry and three exhaust
Xor7 in `binpcs_sumcheck_end`. Some keys changed. A retained prior
SDG2 receipt failed under the new compiler. Keep the original key and
verifier together or regenerate the receipt.

The [HOL environment entry](ivc-arena.md) produced a full receipt with
every initial cell fixed. The [call relation](ivc-calls.md) composed
two successful invocations and verified the second without the first.
The application compiler still needs calls and allocation on the same
execution trace. Word-only coverage cannot establish a whole kernel run.

Other connected work reduced [HOL substitution memos](hol-kernel-sharing.md)
by 12,476 and [Lean certificate work](spine-reuse.md) on real upgrades.
[Repository planning](plan-search.md) saved 62,584 cold packet bytes
for overlapping theorem requests. The 258-byte warm packet references
four complete cached receipts. [Powercall replay](powercall-evidence.md)
distinguishes sibling calls with identical public statements. It still
needs proof of the actor transition.

## Review and disclosure boundaries

* Kimi raised the difference between existence of an initial heap and
  execution on a particular heap. A fixed-prefix option was already
  available. The fixed registration now pins all cells and enforces
  successful root status at every step. Changing an unread suffix fails.
  The bounded size sweep in [Arena](ivc-arena.md) measured the decoder
  cost. Call carry widths are checked before the zipped assignment.
* GLM asked whether the additional view digit is tied to the numeric
  address. [SelfShout](../../dsig-v2/crates/dsig-slab/src/self_shout.rs)
  checks indicator parity, pair products and both address bits for all
  ten digits. In a full-size zero-valued table, the packed lookup accepted
  the correct digit and refused zero, two bits, three bits and another
  view's singleton at `OneHotFinal`. Registration now validates all rules
  before mutation, checks arena and Keccak widths and checks claim lengths
  before lifting them into the joint table.
* Kimi identified a missed cached product when the multiply bank fills.
  A one-lane, two-product test now verifies the fused operation with only
  one XOR left. The irregular compiler also handles empty coordinate
  vectors for singleton domains. Two consecutive odd dot products ran
  inside the external mirrored bank proof. The shift cache already keys on
  the complete packed shift operation. The fallback still uses a greedy
  capacity heuristic, with no global optimality guarantee.
* These receipts are transparent. The [fixed-tape privacy experiment](guest-privacy.md)
  distinguishes replay from a fresh opening of one masked table. Its
  synthetic second opening raised union rank from 188 to 364 against
  256 pad columns per data row. The current journal replays the original
  proof. Joint hiding still needs an argument across every disclosed
  view, mask, transcript and repeated use.
