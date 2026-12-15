# A single sibling tape for merged child openings

The [Rust experiment](../../dsig-v2/crates/dsig-binfield/tests/merged_sibling_tape.rs)
uses a Qrom148 UniformPlan bound opening of a 2²²-bit table with a bit claim
and a word claim. It captures 190 index draws from the verifier duplex after
the nonce challenge, computes one shared set of fork widths, discards every
sibling vector boundary, reconstructs them, and checks the original opening
again. This is a differential test. The first verification supplies an
independent oracle for the draws. The recursive implementation must derive
them during checked transcript replay.

| Stage height | Consumed | End cursor | Maximum |
|---:|---:|---:|---:|
| 14 | 1,072 | 1,072 | 1,206 |
| 12 | 705 | 1,777 | 826 |

Units are 48-byte digests. The compact tape uses 85,296 bytes. A fixed
allocation needs at most 97,536 bytes versus 237,120 for 190 separate
paths per stage. This reduces a hypothetical scratch allocation. The
existing merged proof already shares paths and still carries 1,777
digests. There is no measured saving against the current recursive proof.

For sorted draws, including repeats, compute the bit length d of the XOR
of each adjacent pair, with zero width for equal neighbors. At a right
shift s the number of occupied nodes is 1 + count(d > s). Shifting
preserves order. The shift for a stage is the initial height minus its
height h. The first leaf adds h parents. Each distinct later leaf adds
d − s − 1 new parents below the fork. With I occupied internal nodes and
k occupied leaves, 2I − (I + k − 1) child positions need sibling digests.
Thus each stage consumes

    h + sum(max(0, d − s − 1)) − count(d > s).

[Lean](MergedSiblingTape.lean) proves that this equals the sum of missing
children over all levels and fits 1 + Σ min(q, 2ʲ) for j = 0 through h − 2
when h is positive. Height zero requires no siblings. The proof assumes
the binary occupancy inequalities and a single root. The Rust tests
check against actual trees exhaustively through height four, then against
the BinPcs schedule for repeated, collapsed and random queries on shipped
Qrom148 UniformPlan shapes. They reject short or overlong compact tapes,
nonzero fixed slack and a changed digest.

## Where this enters SemVM

The existing [merged verifier](../../panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean)
already checks exact stage consumption in `climbSrc`. Its `qpEntryMerged`
reads `nsib` and `pSib` from each stage header. To make the sibling tape
contiguous, start at one fixed address, use the checked sorted queries
from `qSrc` and advance by three cells per missing sibling. A lower-cost
alternative to recomputing fork widths in the circuit is to return the
actual cursor from `climbSrc` when the root is reached and feed it into
the next stage. Enforce the global bound before every read and exact
end at completion. For fixed storage enforce zero slack separately.
Queue indices, root, tree address, digest order, fold and final polynomial
checks all remain necessary. Fixed tape capacity alone does not hide
data-dependent activation counts.

For integration, derive the nonce and draw stream from the child's
authenticated pre-opening state. The existing transparent verifier book
does not by itself enforce the hidden word-claim contributions to the
initial scalar and terminal weight. Nor does a verified sibling count
authenticate the missing child PIOP. The experiment uses the native
verifier for those obligations.

    DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-binfield --test merged_sibling_tape -- --nocapture
    (cd panzk/lean && lean ../../docs/notes/MergedSiblingTape.lean)
