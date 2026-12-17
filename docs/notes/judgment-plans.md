# What should a SemVM region mean?

15 December 2026 · [Proof log](proof-log.md) · [Previous integration](proof-swarm.md)

**Give the receiver a judgment and the producer a choice of evidence.**
A SemVM region is a useful unit of execution and scheduling. It is often
too early to commit to a particular region when naming the proposition
a caller wants proved.

The [existing source language](../../panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean)
already contains ordinary calls, adjacent calls and calls to physical row
zero. [SemBookWP](../../panzk/lean/PanZk/Zkvm/SemBookWP.lean) has a more useful
interface for a consumer, a contract with a soundness proof. The idea is
to let more than one checked realization implement a contract. Retain
the book as a deployable choice, including for programs whose dynamic
behavior really matters.

## The boundary that pays for itself

Let a request fix a predicate J, public inputs and outputs, an environment
of accepted facts, and permissible disclosures. A candidate plan specifies
a relation R and its required premises. Each implementation owes

    accepted premises ∧ R(request, witness) → J(request).

Completeness can be collective. A particular schedule may exclude some
valid executions if the producer can choose another schedule. Refusing an
unsupported schedule says nothing about the truth of J. The acceptance
theorem is per implementation. A packet never gets to supply its own
trusted predicate. The scope includes fuel, failure behavior, exact
assumptions, authority and identity where the caller can observe them.

Three questions decide whether apparent sharing is useful.

1. **What is equal?** Two proofs of the same sequent can have different
   dependencies. Two identical function results can be for different
   suspended calls. Include the relevant context in the judgment.
2. **What is observable?** A local result can survive a change to an
   unused cell. A claim about the entire pre-state usually cannot. A
   public routing choice can itself disclose which branch was taken.
3. **What is the cost after packing?** Count the compiled verifier's
   instruction banks, padded tables, complete receipts, prior artifacts
   and cold decision. Saving one word can halve a table at a boundary.
   Saving hundreds can leave the proof almost unchanged.

## A working instance

[ArenaQuery](../../panzk/crates/panzk-zkvm/src/word_ivc/arena/projection.rs)
asks whether one selected flat, memory-only entry returns a specified
four-word record successfully with the specified arguments, its exact
fuel cost and a particular immutable initial image. The receiver supplies
all of those values. There are two physical realizations.

* **Full** decodes runtime addresses against a fixed image, with the
  original constraints for conditional allocation and alignment.
* **Projected** carries one public index or off marker per read site.
  The receiver looks up the proposed pair in its own image when building
  the key. The equations check the enabled address and both words. A
  disabled read returns zero. An off marker forces disablement. The
  [Lean projection theorem](read-projection.md) quantifies over plans.
  Initial reads are covered. A read of a newly allocated pair needs the
  general route.

The packet contains one choice byte per observation, eight bytes per
read for projected plans, and one transparent cycle receipt (a leaf and
one Step at the head's input, decided at count one). The registration
depends on the selected layout. This is appropriate
for public, independently checked batches. It does not yield a single
recursive key extending arbitrary previous layouts. The witness evaluator
borrows the image, stages the emitted JIT and stores only new cells. Plan
discovery and witness construction currently evaluate that lane twice.

| Same 15-cell environment request | Logical words | Rows | Padded lane | Complete packet |
|---|---:|---:|---:|---:|
| Full | 382 | 1,023 | 2,048 | 525,305 B |
| Projected | 157 | 213 | 512 | 525,633 B |

In isolation the smaller relation cost 328 extra packet bytes. It freed
space in the fixed verifier. The projected version kept the same logical
dimensions at 40, 4,096 and 250,491 cells. The full version exceeded
capacity at 40. Each comparison used the same record with a longer
unused suffix. Re-synthesizing a candidate with another cell that held
the *same two words* yielded a 525,057-byte packet. The verifier rejected
the address mismatch at `OuterFinal`, with no trusted issuer verdict.

### An actual article and the importance of layout

The [HOL input builder](../../panzk/crates/panzk-zkvm/src/zolean.rs)
now exposes the immutable image before execution. On export zero of
`natural-prime-thm.art` there are 31,489 cells and 136 non-sentinel
environment entries. The requested result comes from the certificate
table and the region reads its separate item. The normal book checks
the minimum environment size in R_0 and the item header and index in
R_3. The standalone example constructs indexed, sentinel-bracketed inputs
from the same public builder. Region 9 alone does not check the whole
book's indexing invariants or prove the prime theorem.

The first eight requests together use 1,256 logical words and 1,768
equations including explicit bindings of all arguments and results.
The registration probe tried four placements. Concatenating whole
records exhausted the verifier's Xor7 bank with or without padding to
256. Transposing both words and equations fit with or without that
padding. For n observations local word j of observation i occupies
`j*n + i`. At eight observations the low three bits select the column,
so adjacent equations can share work in the wiring compiler.

The receiver rebuilds the requested ordered conjunction. Replacing only
the final request fails verification. A repeated observation is a fact
and carries no additional authorization to act.

| Proofs for exactly those eight observations | Packet bytes | Issuance | Receiver |
|---|---:|---:|---:|
| Eight separate | 4,209,672 | 67.0 s | 1.011 s |
| One interleaved | 529,872 | 9.88 s | 0.117 s |

The interleaved packet was **7.94 times smaller**. These are one-machine
wall times from separate two-thread invocations with warm dependencies,
including article import, key construction, and one wrong-request
refusal per receiver process. The first standalone receipt was reissued
under the final implementation to time it and matched the retained
packet exactly. A service retaining its article and keys would pay a
different bill. The measured saving comes from sharing one proof across
eight requests, not from faster standalone verification.

[ObservationBatch.lean](ObservationBatch.lean) proves a satisfying
interleaving exists exactly when each lane has a satisfying trace
with its port bindings. It allows unequal row counts given a loop bound
covering them all. Connecting these logical rows to the serialized Rust
circuit and its verifier is still open.

### Independent checks

GLM suggested distinguishing fixed and existential images, then asked
whether hand-supplied plans can omit successful status or change the
selected address. The lowering checks status in `ArenaRelation::lower`
and bounds in `Heap::project`. A trap with locally valid SemVM equations
failed both realizations even when the test bypassed the route finder
and expected output check. Kimi prompted the checks on route arity,
trailing receipt bytes, disabled reads, image reuse and the surrounding
HOL index invariants. The standalone checker now borrows its image and
uses the original staged evaluator with a private allocation suffix.

### Agreement with consensus consumers

[TrustedTip and Request](../../consensus/src/query.rs) and
[Agave acceptance](../../consensus/src/bank.rs) exhibit the same
separation. Keep their domain types. For any common interface, bind the
domain or network, independently selected anchor, requested statement
including its original execution time, and disclosure policy. Reusing
a historical fact must preserve its time and premises. Publication and
consumption belong to a new Lair decision with its own live predecessor
and pending call. A plan can change how the answer arrives, never who
may use it.

The [observation planner and cold replay](observation-replay.md) now
support larger requests and repeated indices. The CLI delegates group
selection to the producer. Refusal checks run in the replay script.

## Reproduce locally

Use the [article checkout](math-hol.md) with a warm build. The local
measurements used scoped Rust builds from warm dependencies. Both CLI
processes parse the article and rebuild the selected dependency slice.
They use that slice to obtain the public input. This is a cost of this
example. An admitted image can instead be retained by the receiver.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --example hol_library
tool=target/debug/examples/hol_library
article="$HOME/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art"
out=$(mktemp -d)
"$tool" --prove-env 0 0 8 "$out/all" "$article"
"$tool" --verify-env 0 0 8 "$out/all" "$article"
for i in 0 1 2 3 4 5 6 7; do
  "$tool" --prove-env 0 "$i" 1 "$out/one$i" "$article"
  "$tool" --verify-env 0 "$i" 1 "$out/one$i" "$article"
done
wc -c "$out"/one* "$out/all"
cargo test --offline --locked -j2 -p panzk-zkvm --lib word_ivc::arena::projection -- --include-ignored --test-threads=1
(cd docs && lake build WorkshopNotes)
```

## What to generalize next

* [HOL](hol-relations.md) substituted directly across typed source terms
  on seven real articles. It exchanged 112,902 memo rows for 6,685
  handles, with identical imports and exports. Its independent checker
  runs on the host. Derive checked substitution obligations from the
  shared term and environment tables before permitting a proof import.
* [Lean](lean-judgments.md) shared identity judgments and fused conversions
  in the real Slab producer. A 4,089-fact result crossed a padding
  threshold. The next experiment should compare the generated private
  circuits and complete receipts, including the two cases where the
  padding tier stayed put.
* [Powercalls](powercall-evidence.md) shared a 176-byte computation across
  two uses. Authority to deliver and a claim over a full memory frame
  have distinct premises. Preserve the Lair's chosen acceptance policy
  and the individual pending call at that boundary.
* [Recursive queries](wrap-selector.md) now connect the two SDW1 folds
  by a checked lookup across 116 draws. The new projection on the
  verifier side is a constraint on the same committed table. It still
  needs transcript and polynomial bindings and authenticated paths before
  a prior join can serve as a child. Keep [joint hiding](guest-privacy.md)
  separate from algebraic reuse.

A useful plan search has to preserve all of these distinctions. A
common language for requesting evidence can grow from the concrete
consumer interfaces. A universal evaluator would force several physical
decisions before it had the information needed to make them.
