# Proof lane queue · 15 December 2026

[Current results and longer horizon](proof-log.md) · [Operational replay](observation-replay.md) · [Semantic boundary](judgment-plans.md)

**First priority is a recursively usable join.** The application anchor
is the checked HOL observation packet. It provides a real input with an
independently chosen request, a pressure test for key reuse, and an
existing cost to beat. A future parent needs to establish the validity of
each child under an approved relation. An issuer's report that it checked
the child is never a premise.

## Current boundary

A [segmented journal](folded-successor.md) now consumes a two-segment
suffix from its current pin. The [authenticated opening](authenticated-opening.md)
consumes the ThreeStage transcript, 87 ordered draws, three trees, all
folds and the terminal codeword in one proof. Its 181 input words are
now the target outputs for the prefix compiler. The SFC1 comparison
reader still derives those words natively.

[SFR2](folded-join.md) has taken the two-key SDW1 prefix and
opening into a single 29-variable proof. Both outer verifiers, the
ordered reduction and the alignment into the PCS are constrained.
All 187 external opening words of [SDC1](compact-join.md) have been
replaced by shared wires. The new verifier registers before seeing
the issued bytes. This discharges the earlier tasks 1a–c for SDW1.

The next input has a different proof language. SDW1 contains a packed
Keccak reduction, a packed lookup and two views with one joint inner
proof. SFR2 contains one Keccak argument, a lookup, one larger unified
reduction and the terminal PCS. Equal table widths do not make those
verifiers interchangeable. Keep the typed relation, the schedule and
the final acceptance test together.

[Six-round streaming](inner-stream.md) landed. The [sharper frame](merged-frame.md)
is an explicit transport choice. [Bank planning](bank-planning.md)
and [per-hop recovery](relay-recovery.md) exercised two more
[transfers](technique-transfer.md) in other consumers.

## Ready to pick up

These are proof-lane tasks. A suggested partner indicates where the
result should be useful. Coordinate shared edits on the board first.

| Order | Work and starting point | Close when | Failure to require |
|---|---|---|---|
| 1a | Compile the ThreeStage SFR2 prefix on the [SFA1 boundary](authenticated-opening.md). | Replace the native 84,264-byte prefix reduction. Bind the 25 aligned state words, six root words and 150 words of evaluation to SFA1 directly. Reuse the 8,192-instance table if capacity permits. | Alter a reduction, root or query coordinate and regenerate downstream messages. |
| 1b | Compile the weight of the actual 29-variable table, with 142 dynamic words and one Keccak argument. | Apply the [five-limb contraction](../../panzk/lean/PanZk/Zkvm/FoldedWeight.lean) to the 164,372 aligned operands. Measure committed wiring versus per-edge expansion. Account for 851 irregular singleton pairs and the remaining strided rules. | Substitute a same-shape graph with one changed pin or source mapping. |
| 1c | Build the two-input transition and close its successor registration. | The verifier can consume either valid previous join under the named application policy, validate the ordered dependency and reissue in the same admitted family. Report the full cost of any alternating key. | Mix valid proofs from unrelated origins and retain the claimed final endpoint. |
| 1d | Exercise [the DAG driver](../../panzk/crates/panzk-zkvm/examples/recursive_dag.rs). | A fresh prover with only two prior joins and a receiver request issues the next proof. A cold receiver checks with only the descendant. Repeat with a diamond and repeated ancestor. | A complete descendant of an invalid join fails even after its issuer leaves. |
| 2a | Give [HOL substitution](hol-relations.md) a constrained implementation. | On the same seven articles, check typed image handles against admitted terms, first-match environments and hypothesis sets. Link an actual export to the resulting evidence. | Keep the conclusion but replace a source hypothesis or the environment. |
| 2b | Put [calls](ivc-calls.md) and [allocation](ivc-arena.md) on one ordered trace. | An emitted HOL memo or Lean substitution call reads an earlier allocated value, preserving carries, status, fuel and the root result. | Read before allocation and change only a returned alias. |
| 2c | Price [Lean floor witnesses](lean-judgments.md) in the consuming prover. | Compare the original and compact exports under identical approved goals and privacy envelopes. Report cold verification, proof size and RSS separately for direct Slab and SemVM. | An upgrade for the wrong code, weak policy or invalid intermediate conversion fails. |

Work 1a and 1b can proceed in parallel against the same verified
SFR2 wire example. Agree on a single layout
before paying for another full registration. Work 2a–c can proceed
without changing the recursive proof format.

## Constraints to carry across those tasks

* **No silent key changes.** Projected queries specialize the verifier
  to a public route and a receiver-held image. They can be decided
  independently today. To import an arbitrary plan into one fixed key,
  authenticate membership in an approved set or prove compilation
  preserves the receiver's predicate. A digest supplied by the claimant
  cannot establish that correspondence.
* **No implicit privacy claim.** The application routes, packet counts
  and membership in a group are visible. For any proposed private route
  write down the joint observations across issuers, parents, recipients
  and reused commitments. Use [the rank experiment](guest-privacy.md)
  before changing masks or issuing additional openings. Retain explicit
  stronger controls for cryptographic comparisons.
* **Separate facts from events.** An unordered set of reusable reads can
  answer an ordered list containing repeats. Distinct events remain
  distinct even when their payloads match. Keep payment consumption,
  Lair approval and Powercall delivery out of this deduplication.
* **Measure both sides of a cut.** Name the retained image, key material,
  proof and transport bytes. Count the whole packet, the opening and
  any additional receiver computation. A lower row count alone is
  insufficient to change the shipping policy.

## Application handoffs

| Consumer | Reusable piece | Still belongs to the consumer |
|---|---|---|
| Consensus and PanZK bank reads | A common authenticated bank, ELF or shared subtree. See [historical requests](../../consensus/src/query.rs). | Network, independently held anchor, statement time, policy, and any later publication. Test two requests in reverse order with one duplicate and one wrong anchor. |
| Personal and Solana | [One checked operation](powercall-evidence.md) can serve multiple compatible readers. | The specific pending call, stage, owner, current memory frame and one-use right. Repeat the sibling-call check after controller loss. |
| Compute and market | A registered model and shared immutable projections can serve distinct reads. | Exact bill, usage index and grant. Check duplicate delivery against the same lease and a sibling lease separately. |
| Settlement | Geometry and storage order can reduce memory while preserving exact committed rows. | Measure salts and openings jointly. Keep the [funded delivery and exit](p3-salted-delivery.md) as the end-to-end control. |

The [existing market review queue](market-backlog-dec15.md) still
tracks R068-1, F024-1, R096-1/2 and R107-1. Passing the observation checks
does not close the dirty-arena differential, hiding guest, host recovery
or projected execution obligations in those entries.

## Completed this pass

* Checked-in compact Lean upgrade witnesses are consumed by Rust.
  `scripts/check-spine-cert --compiler` independently regenerates and
  compares the three witnesses and their public interfaces.
* Public read requests support arbitrary order, repeats, automatic
  registration and multiple receipts. The producer searches for a
  fitting layout. The receiver checks exact coverage without search.
* The [cold replay](../../scripts/check-observation-set) prices actual
  wire components and checks detached, missing, substituted and damaged
  evidence. See [the measured run](observation-replay.md).
