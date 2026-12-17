# What can the person choosing a branch learn before committing it?

16 December 2026 · [Lean](BranchRights.lean) · [Finite experiments](epoch-mpc/branch_rights.py) · [Earlier choice and scheduling results](moving-decisions.md)

In [chapter 3 of Houyhnhnm Computing](https://ngnghm.github.io/blog/2015/08/09/chapter-3-the-houyhnhnm-version-of-salvation/), virtualization means branching a history. External interactions limit what can be undone. Here the interaction of interest is someone seeing the outcome of a branch that will never commit. A fork of a *local computation* and a fork of its *authority over a counterparty* are separable operations.

## A contract with two host interpretations

Each edge of a finite nonempty graph offers a fair draw of one of its two distinct endpoints. The holder accepts or rejects outcomes according to a predicate fixed independently of the draw. They can commit just one edge. All the potential replies come from a common draw on a finite sample space, with repetitions to represent rational probabilities. The implementation can choose the coupling, assuming no promise of independent draws or other constraint on the joint law.

* With ordinary use, choose the edge, then learn the result. For each preference the best success probability is the maximum over edges of the probability of a hit.
* With preview, the holder may inspect the hit bits for all edges from the same snapshot and commit a hitting edge if any exists. The committed result must match the preview. This is the probability of the union of the hit events.

Every replay of one edge from the snapshot gives the same answer. There is no repeated independent sampling. No coalition, cryptographic break, or double redemption is required. These measures concern success for the stated objective only. Equality does not establish privacy, strategic equivalence, or equality of the distribution of every selected transcript.

[Activity.Core](../../activities/Core.lean) supplies the real control table compiler and its correctness theorem. In the small host used by [the proofs](BranchRights.lean#L379), success and refusal both use up the local permission. `used_once` proves the result of the compiled one-step program. `fork_law` relates a collection of executions starting from one snapshot to the union above. Joining observations across these executions is the extra power. This says nothing about which workshop services actually permit preview.

## The triangle

With offers XY, YZ, ZX, a preselected edge gives at best 1/2 for a specified target. In every world at least two distinct targets are obtainable. Summing their indicators and averaging over worlds yields

    Pr(can select X) + Pr(can select Y) + Pr(can select Z) ≥ 2.

At least one fixed target succeeds with probability at least 2/3. The guarantee holds even when the runtime chooses the coupling first. A uniformly chosen omitted vertex and a fair orientation of the remaining edge attain 2/3 for each target. The target cannot be chosen by the runtime when deciding how to correlate the draws.

The same three uniform pairs occur in [Angel and Spinka's work on simultaneous coupling](https://arxiv.org/pdf/1903.00632#page=1). Compare [Specker's scenario](https://arxiv.org/abs/1010.1273) and the [global-section account of contextuality](https://arxiv.org/abs/1102.0264). Here a global table of *edge* replies exists. The obstruction is to assigning a single consistent win bit to each *vertex* across all its contexts. This is a classical model with no physical Bell experiment.

## Which menus permit free preview?

Ignore unused vertices. The conclusions below concern existence of a suitable coupling. A careless choice of coupling can change the odds even on a graph that admits a safe implementation.

**One specified target at a time.** Free preview for every singleton target is possible exactly on bipartite graphs. For any vertex, each incident win event has probability 1/2. If the union still has probability 1/2, the events coincide up to null sets. Each world therefore colours every vertex won or lost, with opposite colours on the ends of every edge. Conversely, pick one fair global bit and always return the endpoint of that colour. See `uniform_on_incident`, `single_necessary`, `colour_safe`, and `single_iff`.

There is a sign symmetry. Encode opposite colours by an edge label −1. A local change of convention at vertex i by sign gᵢ changes each incident label Jᵢⱼ to gᵢ Jᵢⱼ gⱼ. The product around any cycle stays fixed since each g appears twice. A product of −1 forbids a single assignment satisfying all the edges. The invariant survives renaming local signs. Changing what physical outcome the holder wants is a different operation.

**Any set of acceptable outcomes.** Free preview for every Boolean preference is possible exactly on complete bipartite graphs. The quantifier is one coupling for everyone, with a possibly different advance choice for each preference.

If vertices a and b share no edge, the preference {a,b} has advance value 1/2. Their win events must then coincide to avoid a gain. Thus opposite colours must be connected. Conversely, under the common colour coin, choose the best available representative from each colour class. Completeness gives an edge combining these two choices. This also works for real utilities that depend only on the awarded vertex. The Lean proofs `complete_of_safe`, `complete_safe` and `all_iff` cover Boolean preferences. `safe_iff` states the pointwise domination criterion. Necessity holds for arbitrary finite lists of coins, sufficiency uses a single fair bit.

On A–B–C–D the common colour coin protects all singleton preferences. The two end offers let someone who likes A or D win with certainty under preview. Before preview the three choices give 1/2, 0, 1/2. The compiled example is `Examples.path_endpoints`. If D–A is added, the same person can commit to it immediately. The apparent option value disappears because the ordinary interface has become more capable.

## How much choice is unavoidable?

For the singleton objective, let p be the worst success probability over active targets. The infimum over fair couplings is

    p* = 1 − 1/χ_f(G)

where χ_f is the [fractional chromatic number](https://www.renyi.hu/~simonyi/teaching/SU_fractchi.pdf). In the multiple-colour definition, assign b out of m colours to each vertex with disjoint assignments across every edge. Take the infimum of m/b.

1. In every world the set of vertices that fail to win any offer is independent. With m equally likely worlds, each vertex belongs to at least m(1−p) such sets. Trim excess memberships separately for each vertex. This yields a multiple colouring, unless p = 1 where the bound is immediate.
2. Conversely sample a colour and exclude the vertices carrying it. If one endpoint is excluded, select the other. If neither is excluded, flip a fair bit. Both endpoints have exclusion probability b/m, so each wins with probability b/m + (1−2b/m)/2 = 1/2. Every target loses all offers at least b/m of the time.

Lean checks both finite counting directions, including the required trimming (`lower`, `trim_law`, `extract`) and fairness of the constructed implementation (`upper`). Passing to ratios and the infimum is the paper argument. The optimization has a finite rational LP formulation. There is no claim of novelty for the graph identity.

For an odd cycle with n vertices, every independent set has at most (n−1)/2 vertices. Rotating a largest independent set attains this bound uniformly. The exact preview success probability is (n+1)/(2n), giving an advantage of 1/(2n). `Examples.triangle_bound` checks the three-vertex lower bound separately.

## Independent checks

The Python control checks the explicit coupling with exact rational arithmetic on C3, C5, C7, C9 and C11. Two numerical programs optimize over all worlds, for singleton targets and for arbitrary binary preferences respectively. A third optimizes over independent sets. They agree with the predictions on all 33 nonempty simple graphs with no isolated vertices through five vertices, up to isomorphism. The optimization columns below may use different couplings.

| Graph | χ_f | Optimal worst singleton | Optimal worst nontrivial binary target |
|---|---:|---:|---:|
| Triangle | 3 | 2/3 | 2/3 |
| Four-vertex path | 2 | 1/2 | 3/4 |
| Square | 2 | 1/2 | 1/2 |
| Pentagon | 5/2 | 3/5 | 4/5 |
| Complete graph on four | 4 | 3/4 | 3/4 |

A nontrivial target here contains no entire edge. All other binary targets can already be secured before observing the draw.

An extra check breaks the symmetry. Attach a pendant vertex to vertex 0 of the pentagon. Of the five rotated independent sets, three can include the new vertex. Using all three would treat the ends of its one incident edge unequally. Keep it in only two. The explicit coupling and the direct LP agree at 3/5, optimal by restriction to the original pentagon. This distinguishes the fractional calculation from both ordinary colouring and a bound using only the size of the largest independent set.

## Persistence and upgrades

A durable grant that consumes its exercise only at commit may silently allow its holder to inspect many continuations. A safe host could instead irrevocably reserve the selection before answering, allow previews only of facts with an adequate joint law, or explicitly sell the option to choose after observation. The programmer must also decide what a crash between selection and reply means. Retrying a pinned choice and making an alternative choice have different semantics.

This connects to [joint observations](JointObservation.lean) and [archival privacy](archival-privacy.md). A migration can preserve every one-branch law while changing what someone with both old and new views can establish. An external observer's actual history survives rewriting the effective upgrade history.

One other distinction concerns renewing evidence. Adding an accepted archival predicate about x alone leaves the old acceptance relation on its witnesses unchanged, since a true conjunct about x does not depend on the witness. This does not give a cryptographic security reduction. Preserving an old digest and preserving the authority of an offline claimant to open it uniquely are different goals. Compare [RFC 4998 §5](https://www.rfc-editor.org/rfc/rfc4998.html#section-5) on timestamp versus hash-tree renewal.

## Reproduce

Run at the workshop root with the Lean toolchain and Python with SciPy.

    d=$(mktemp -d)
    (cd activities && lean +v4.37.0-rc2 -j2 -o "$d/Core.olean" Core.lean)
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 docs/notes/BranchRights.lean
    OPENBLAS_NUM_THREADS=1 python3 -B docs/notes/epoch-mpc/branch_rights.py
