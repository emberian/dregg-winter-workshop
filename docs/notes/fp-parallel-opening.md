# Parallel child PCS inside the fixed-point book

16 December 2026. This is an unfinished registered route for the real
four-shard RAM fixture. It concerns the q22 Qrom148 openings of the two
leaves in each first-level parent. The existing 13-region book still
uses native child PCS verification in ordinary production.

## What the diagnostic established

The q22 leaf has a `[5,2]` fold schedule and 190 PCS queries. Its
standalone opening book and a relocated one-child caller both accepted
the real proof. A two-child parent needs **two separate verifier region
ranges**, even when both children have the same width. The public
transcript table is addressed by the region's activation row. A single
range consumes rows 0–214 on child zero. Reusing it for child one starts
the child's local key at zero while the shared region is at row 215.
The emitter now assigns one range to each checked occurrence and refuses
an unmatched child index.

A private diagnostic book disabled only the q22 backward ClaimBatch pad
check. It accepted both child PCS openings inside each first-level
parent and completed the four-shard Qrom148 proof. The issuer called
`ClosedFixedPointRecursiveProver::prove_step_zk` directly with a freshly
altered child Merkle sibling, bypassing the convenience tree preflight.
That candidate trapped in the emitted book. The first-level parent
reported zero native child PCS decisions and two guest opening checks.

| Complete local run | Ordinary book | Diagnostic two-view book |
| --- | ---: | ---: |
| First-level receipt, first pair | 855,440 B | 1,678,984 B |
| First-level receipt, second pair | 855,664 B | 1,685,888 B |
| Root receipt | 989,176 B | 1,067,744 B |
| Cold root verification | 54 ms | 244 ms |

The opening paths are randomized, so one pair of complete receipts
does not isolate a fixed wire saving. The diagnostic moved four leaf
PCS suffix decisions into two first-level proofs. At the root, the two
recursive child PCS openings still receive native decisions. Twist,
child coprocessor replay, public matrix evaluation and the rest of the
SemVM transcript remain outside this inline PCS subclaim.

## Why the route is still blocked

The full q22 `FpPcs.checkTail` checks a reverse ClaimBatch bank
coefficient recurrence. Its header checks, mask count, pad width and
λ-to-scale nonzero condition all passed on the real parent. Adding the
reverse recurrence caused the honest book to trap. A native diagnostic
read the actual 22 coefficient pairs from the opening advice, inverted
`UniformPlan::code_point` to recover the actual round challenges, and
found that every pair satisfies the same formula
`c2 = c0·ρ·(1+ρ)`. The mismatch is in the book's pointer or challenge
handoff. Omitting this recurrence for admission would leave the bank
coefficient source insufficiently constrained.

The route also remains test-only. `sem_vm_query_tests::fp_pcs::prepare`
constructs its opening advice, and `record_zk_child` skips native PCS
only under the explicit test registration. Moving that advice
constructor into a production module and selecting its Lean book from
a receiver-pinned registration are required before ordinary admission
can use it. No host-supplied ClaimBatch weight or offset was removed.

Joint hiding is not established by these runs. The four child proofs,
their opening views, the two parents and root form one correlated
release. Any hiding claim must cover their commitments, roots,
challenge retries and complete PCS messages together.
