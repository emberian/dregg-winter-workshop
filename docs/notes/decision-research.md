# Certifying decisions and composing hidden computation

[Semisymbolic private inference and the 64-token reranker](syndropil/README.md) · [Block evidence](trajectory.md) · [Signal model](signal-machine.md)

[Closed-weight proof control](sealed-decision.md) · [Exact common-scale argmax](band-head.md) · [RMSNorm bracket](rms-bracket.md) · [Triangular GDN check](chunk-factors.md) · [Binary syndrome rounding](binary-round.md)

16 December 2026 · [Prior art](arithmetic-prior-art.md) · [Earlier co-design](arithmetic-and-evidence.md)

The strongest measured readout result is **29 exact row openings for 72 greedy decisions**, after a dense signed-eight-bit pass and assuming its results are authenticated. This is the minimum in the independent interval model with an informed one-bit hint. The adaptive procedure used 30 openings and never assumes that hint is honest. This is a saving in additional work. It does not eliminate the full coarse head or establish a cheap proof of every trunk operation.

## Catgrad and Catena

The actual [Catgrad Qwen3.5 graph](bonsai-catgrad.md) instantiated all 64 blocks, with 63,935 nodes and 55,210 surface operations. A grouped Bonsai projection ABI was derived and checked against all 851 nondraft checkpoint tensors. The [runtime join](epoch27-graph-trace.json) matched all 257 grouped projections. Sequential and nine-row execution agreed on every projection input and output, 1,241,600 logits and final recurrent and attention state. Mixer internals remain opaque in that graph. This is a checked bridge to the existing Rust engine, not a complete Catgrad numerical backend.

[Catena's compiled PTQ1_0 scalar code](bonsai-catena.md) matched 17,879,040 logit words across the 72 recorded decisions. Its two-sided bounds certified 54 winners without opening any exact row. Eighteen ambiguous decisions needed 42 exact rows. CUDA and HIP emission was tested, with execution of the emitted arithmetic on CPU. GPU performance is unmeasured. Both local Hellas checkouts were left intact.

## Completeness and cost

[Lean](../../hfhss/lean/Hfhss/BonsaiReadout.lean) proves four different things.

* Every correct bounded integer head produces acceptable ranges, authenticates for every challenge and has a finite exact certificate.
* For independent score intervals, a claim is forced exactly when its lowest possible score defeats every unopened rival's highest possible score, respecting IDs at ties.
* Every sufficient set of exact openings contains one of two canonical masks. One reveals the claimed winner. The other leaves it at its lower endpoint and reveals its challengers. An untrusted bit can choose between them.
* Given a fixed wrong coarse matrix, authenticated inputs, weights, monotone score conversion and exact opened rows, the fraction of five independent M31 probe tuples accepting any wrong decision in the batch is at most (2³¹−1)⁻⁵. The modulus is proved prime and the integer range excludes aliases. This bounds one fixed transcript before probes. It is not repeated-query security for a leaked or reused private table.

[The executable interval study](interval-strategy.md) includes false claims, ties, unequal costs, and tight adversarial examples. With unit costs, the measured adaptive strategy used at most one more query than the optimum. A work budget can still cause safe abstention. Completeness for every true answer does not imply a uniform cheap certificate.

## Additional constructions

| Direction | Measured result | Cost left open |
|---|---|---|
| [Stock fixed-seed Gumbel sampling](certified-sample.md) | At temperature 1, 31 exact dots for 72 decisions. Global-winner membership reduced the top-40 extension from 4,777 to 105. | Fixed prefixes and seeds. Seed grinding, authenticated logits and the top-k extension need explicit protocol treatment. |
| [Speculative verification](speculative-head.md) | Of 145 actual proposed drafts, 65 were checked through the first mismatch or the end of each round, comprising 45 accepted drafts and 20 first mismatches. Forty-seven of those required zero exact dots. | The measured decision time excludes dense passes. An early foil panel can reject some proposals before computing a full head, but savings on complete generation remain unmeasured. |
| [Packed residual correction](head-residual.md) | A 1,872-byte lookup reduced late packed reads from 1,680 groups to 886, completing only two whole rows. | The coarse scan remains. Streaming avoids late reads with extra work and local copies. |
| [Grouped energies](head-certificate.md) | 16× smaller coarse response, 62,080 bytes per draw, median 375 exact rows. | Generic private Gram preparation is costly. |
| [Interactive energy folding](energy-fold.md) | Three lanes use 123,984 bytes of one-time private material, 1,200 prover bytes and 25 rounds beyond the energies. | A new matrix projection per batch, setup trust, linear metadata and exact contender access remain. The separate-process protocol test enforces challenge order. |
| [Public argmax](argmax-proof.md) | Exact thresholds checked on every real logit, with real cryptographic openings in the small proof. | Projected short proofs require millions of group operations and soundly pinned column commitments. |
| [Commitment-free backward argument](adjoint-variant.md) | Eliminated the ideal product opening on a 64-layer synthetic factored network. | About 2.8–3.0× optimized clear execution at batch eight, many interactive messages, and weak M31 statistical parameters. |
| [Private refinement](private-winner.md) | A fixed top-three schedule covers the 72 earlier direct interval cases. | It costs 216 dots and hides only additional access information. The coarse transcript can already identify a prompt or disclose model information. |

The [phase map](head-phase.md) shows that the winner boundary and the certificate-work boundary are largely different. In its counterfactual two-dimensional slice, 60,325 of 66,049 points need zero exact openings. Near the actual garden state, only 11 of 81 do. [Coffee's interpolated path](reuse-head.md) changes winner three times in a narrow neighborhood because two integer coordinates move by one at each crossing. These examples show discrete sensitivity. They establish neither fractal geometry nor chaos.

## Tests of proposed architecture shortcuts

[Static clustering](cluster-head.md) failed to remove meaningful dense work. The best tested order removed only 0.174% of rows, fewer than the added center evaluations. The [two-query packing witness](cluster-lower-bound.md) excludes a uniform 2,500-survivor guarantee for any assignment to 1,024 static Euclidean centers under its stated sphere model. Blockwise, query-dependent and trained alternatives remain open. In [sampling controls](entropy-head.md), the quality of bounds and seeded margin explained more than entropy alone.

[Recurrent reversal](decay-rank.md) refuted the suggested rank-one backup for zero rounded decay. All 384 tested recurrent boundaries were recovered by retaining the lost bits and selectively replaying old update factors. That saved 130.25 MiB over dense fallback at about 70 ms extra reverse time. It is a witness reconstruction result, with factors and active state priced separately.

[Walsh-constrained quantization](walsh-quality.md) was measured on all 64 layers with 37 held-out natural next-token positions. All 322,048 original tiles were outside every tested real-valued code subspace even allowing movement within their original quantization cells. A weaker modular-three repair kept all 14 residue checks and had mean KL 0.00002359 nats, with no changed top predictions. It also admits an undetected edit of three. This tests quality of changed arithmetic, not malicious integrity.

## Connection to the market programme

The other window's [DecisionInterface](DecisionInterface.lean) identifies mutual market refinement with the continuation adequacy condition. [BoundedMenu](BoundedMenu.lean) extends its single-token result to simultaneous arbitrary adjustments to all fixed alternatives whose spread is at most B. Signed adjustments of magnitude b fit a spread budget 2b. The original clipped thresholds still suffice, and are coarsest for the full adjustment box. This result does not cover deletion of alternatives or a monetary budget with different adjustment costs.

The [executable control](../../scripts/epoch27/bonus_menu.rs) checked 1,728 full-vocabulary simultaneous queries and 15,625 three-route market examples. Under a one-logit spread, the 72 real decisions retain only 15 challengers across all heads, plus the winners. At a spread of 32 logits, 15,897,268 challengers survive. The scores are represented exactly in 2⁻⁴³ units with no later floating rounding. No modified decisions are fed back into the model.

[The evidence theorem](../../hfhss/lean/Hfhss/BonsaiEvidence.lean) makes the resource claim precise. Given an unchanged original label, the largest number of evidence distinctions inside one label determines fixed additional tag storage. Affine maps on the full additive domain have uniform fibers, giving the rank-difference formula from certified image sizes. Arbitrary nonlinear or reachable subsets need not. This is not a theorem about FLOPs, protocol bytes, latency or all proof systems.

## What has and has not been established about malicious security

The [quadratic circuit theorem](../../hfhss/lean/Hfhss/BonsaiQuadratic.lean) proves a bound for 146 constraints of the actual 64-layer example. Given fixed openings of the model, table, witness and initial prover commitments, a wrong table passes at most 147N of N² challenge pairs or exposes a commitment clash. The numerical scalar-field term is below 2⁻²⁴⁴. This is not a cryptographic bit-security claim. The [extraction experiments](cox-security.md) recover consistent openings from 438 registration branches and 729 local inner-product branches. They also realize nearly tight dishonest polynomial roots.

Whole-protocol soundness additionally needs authenticated graph and weight identity, linked inputs at every gate, trustworthy setup, range enforcement, correctly scheduled challenges, an extraction argument for adaptively chosen proof messages and composition with the actual lookup. Privacy needs its own argument covering queries, answer proofs, adaptive repetitions and observable failures. A graph match, matching greedy tokens, a local proof or a short digest establishes none of those by itself.

There is substantial prior art for exact coarse refinement, product-only witnesses and cut-based circuit proofs. [The comparison](arithmetic-prior-art.md) identifies concrete baselines and falsifiable incremental claims. A paper should price candidate completeness, model setup, verifier work, storage and the full execution on identical arithmetic at equal assurance. No SOTA claim is established by this experimental collection.

## Closing specific security gaps

The next security round targeted the dependencies in those conditional statements.

* [Registration and lookup](registration-composition.md) now have a written joint extraction reduction for provider integrity in a classical random-oracle model. It anchors the accepted exchange and extracts both table openings from the same statement. The implementation tests the fork algebra, not a deployed extractor or a machine-checked cryptographic reduction.
* [Lookup privacy](lookup-privacy.md) gives bijections on fresh random tapes producing identical complete transcripts for valid queries with the same authorized result. Malicious input validity, efficient simulation, visible output-dependent behavior and query budgets remain separate.
* [EnergyGame](energy-game.md) proves the full adaptive three-lane polynomial game in Lean, with false-table acceptance below 2⁻¹⁶³ under the stated uniform-challenge, fixed-statement and terminal-arithmetic assumptions. It permits messages to depend on the entire previous transcript. Reused or prematurely disclosed challenges defeat the claimed amplification.
* [BonsaiComposition](../../hfhss/lean/Hfhss/BonsaiComposition.lean) connects causal trace identity, exact checked local transitions, field projection checks and the bounded head. Its post-challenge response may select openings or abort, but cannot change the fixed trace. A five-probe bound for one false matrix suffices without multiplying by layer count. This is an ideal arithmetic theorem, not an implementation proof for all Bonsai operations.
* [Whole-model linkage](linkage.md) reproduced two mixer substitutions at layer 37. Every matrix and the final head could evaluate their supplied inputs honestly, yet the stronger substitution changed the last token. Independent replay localized the first discrepancy. A valid layer-38 suffix check alone did not catch the bad incoming state.
* [Private memory](private-memory-security.md) distinguishes Merkle record authentication from malicious-server query privacy. A raw linear check before decode has an explicit first-bad-event argument, at substantial setup and storage cost. Existing UC VPIR results require their own preprocessing proofs and setup assumptions.

The two interrupted experiments were completed in a follow-up. [The authenticated head control](head-anchor.md) derives its row commitment and metadata from the pinned checkpoint and rejects omitted challengers across all 72 recorded decisions. [The public opening argument](public-opening-security.md) gives a soundness bound in a classical random-oracle model with online algebraic representations, backed by exhaustive small-field and scripted curve controls. It needs additional work to apply to the shipped verifier as a cryptographic guarantee. Measurements used local CPU or compiler controls. No additional TPU was rented.
