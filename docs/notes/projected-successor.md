# Compiling the ThreeStage verifier against a registered table

16 December 2026 · [Circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard.rs) · [Public query](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/query.rs) · [Journal](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs) · [Queue](proof-queue.md)

A fresh receiver verified **308,624 bytes** for the two-key payment join
previously issued as 380,368 bytes of SFR2. Its directory contained the
candidate and a locally generated 160-byte request. No source proof,
prefix reductions, opening inputs or previously checked verdict were
present. The receiver already knew the program, profiles and graph.

## Where the communication went

| Component | Bytes |
|---|---:|
| SFQ1 framing and two graph outputs | 72 |
| 207 field coordinates, five words each | 8,280 |
| SFP1 tag and four lengths | 40 |
| Shared Keccak proof | 49,776 |
| Five-limb lookup | 6,984 |
| Unified reduction | 15,360 |
| New terminal opening | 228,112 |
| **Full SFQ1 receipt** | **308,624** |

The [SFC1 control](authenticated-opening.md) kept 84,264 bytes of graph
and reductions plus the outer root. The projected circuit derives that
root's binding, the aligned 25-word state, the 29-coordinate point and the
value on internal wires. The old 181-word interface and both inner roots
stay inside the new proof. The scalar answers to the matrix query are
never carried on the wire. The issuer exposes the query coordinates.
The remaining bytes pay for a proof on a new table, so the net saving
against SFR2 is 71,744 bytes (18.9%).

## What the receiver still computes

1. Select the book and graph, register the ThreeStage child and compile
   the successor using blank shapes. Retain the layout, proof parameters,
   digest, static equations, coprocessor registrations and ordered slots of
   the public query. Registration needs no actual child.
2. From the graph outputs and local request, reconstruct the child pins
   and the exact byte-packed Slab statement. An application may pin the
   whole sequence via `verify_outputs`. A tip-only request permits any
   intermediate outputs satisfying the registered graph.
3. Read 207 field elements in the registered order. These cover the
   ragged outer point, lookup and FFT coordinates, the inner point,
   mixers, link and tail challenges and transcript checks. The caller
   cannot select another projection. Evaluate the [registered linear
   query](../../dsig-v2/crates/dsig-sheetpan/src/unified.rs) to obtain the
   public correction to the target and the remaining weight. Its inputs
   contain no child proof messages or purported verification decision.
4. Verify one Slab proof binding the public values, including all five
   limbs of each coordinate and both locally computed responses. The
   challenges must come from the child transcript. The same query is
   used at issuance. An issuer cannot make its own answer authoritative.

The receiver still evaluates public matrix and transcript polynomials.
This is a holographic split with a registered verifier table. It is not a
claim of constant verifier work independent of the table. Verification
never calls the native SFR2 decision. The wiring diagnostic separately
replays the native proof, compares its claim, state and both inner
scalars after removing the four prior terms, and checks the assignment.

## What is constrained

The [Keccak GKR](../../dsig-v2/crates/dsig-sheetpan/src/keccak_gkr/packed.rs)
and [lookup](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard_lookup.rs)
reducers reuse the earlier two-view compilers. The single-view version
uses 8,192 Keccak instances, a degree-ten product check and four lifted
claims. The [unified recorder](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard_unified.rs)
uses one 22-variable arena. It binds the ragged outer chain, the truncated
seven-digit lookup, all six radix-four FFT layers, the inner chain and its
terminal evaluation. The [target](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard_target.rs)
and [prior claims](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard_claims.rs)
meet at the final inner equation.

The projection reserves the first four powers for the prior claims.
The circuit accumulates proof-dependent terms in reverse Horner order
and advances once through the public link term. The receiver supplies
the complementary public contribution computed in forward order.
[FoldedWeight.projected_target](../../panzk/lean/PanZk/Zkvm/FoldedWeight.lean)
proves equality of these expressions for arbitrary lists of rows and any
mixing challenge. It covers the algebraic split. Rust lowering, wire
authentication, knowledge soundness and composition need separate proofs.

The 924 prefix permutations and 223 opening permutations share one
recorder. A 2,304-row reservation precedes 1,218 leaf permutations and
4,437 path permutations in the same 8,192-row table. The actual total is
6,802. Registration fixes 194 equality ranges and 1,337 dynamic words
on the three-node graph. The 29-variable input has schedule [6,4,4].
The 27-variable output uses [6,3,3], nine final variables, rate 1/16
and 22 work bits. The first rate 1/8 output trial was 354,424 bytes.
Both use explicit Classical128 controls. These are transparent
experiments. Joint hiding of the correlated transcripts, outputs and
public queries remains unestablished.

## Cold controls

| Local observation | SFR2 | SFQ1 |
|---|---:|---:|
| Registration | 91.5 ms | 159.4 ms |
| Decision after registration | 141.9 ms | 76.7 ms |
| Registration plus decision | 233.4 ms | 236.1 ms |

Projection from an issued SFR2 took another 5.45 s. The isolated runner
reported peak RSS of 897 MB across its cases. These are individual
two-thread observations on warm dependencies, excluding application
key setup. The largest benefit in this comparison is to a receiver that
can reuse its registration.

| Input | Complete SFQ1 bytes | Receiver refusal |
|---|---:|---|
| Altered SFR2 sibling | 311,824 | InnerFinal |
| Altered lower SDW1 path | 307,072 | OuterFinal |
| Altered child canopy | 308,720 | OuterFinal |
| Detached origin at its actual endpoint | 308,224 | OuterFinal |

All four candidates were produced before the corresponding native
decision. The reader also rejected a different key or endpoint, changed
intermediate, first or last query byte, altered tag, damaged proof,
truncation and trailing data.

## Local Lair publication

`EndpointJournal::projected` selects a distinct registration, genesis
history and kernel. Existing enrollments retain their own rules. The
new one accepts full histories or a projected two-segment suffix from
the current pin. There is no automatic retry under SFR2. Separate
issuers created three four-payment histories. Starting at the retained
four-payment checkpoint, the receiver accepted 306,464 bytes instead
of the 380,848-byte SFR2 intermediate. The final consumer received
only the SFQ1 receipt, a 68-byte image and the independently retained
32-byte pin. It checked both requested segment endpoints.

A signed local Anchorcall moved the journal to payment 12 once. Replay
and resubmission from a stale image failed. A complete 307,616-byte
descendant of a disconnected segment failed at its actual endpoint.
Reissuance matched byte for byte after caching the registered digest and
skipping the public matrix calculation on the blank registration. The
cold journal decision then took 241 ms. This does not establish network
finality or crash recovery.

## Reproduce

Set RUN to the original [two-seal SDW1 run](folded-join.md#run).
Measured Rust executions used isolated opt-level 1 builds linked against
warm dependencies. The 54 scoped Rust tests and the Lean standard-axiom check passed. With workspace dependencies available, run

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example recursive_dag --example folded_journal
scripts/check-folded-join target/debug/examples/recursive_dag "$RUN" --three-stage --project --negative
scripts/check-folded-journal target/debug/examples/folded_journal --project --negative
(cd panzk/lean && lake env lean -j2 PanZk/Zkvm/FoldedWeight.lean)
```

## What prevents a fixed point

SFQ1 proves an SFR2 relation. Its own verifier sees a different opening
schedule, a tuple lookup, a larger public statement and another registered
matrix query. A parent that simply outsourced each child's query again
would accumulate work with depth. The next test must bind or fold those
outstanding queries, consume two projected receipts and return to a
repeatable registered shape. Neither a producer's Boolean nor an
unverified cache of the two public responses can close that obligation.
