# When can a decision move?

16 December 2026 · [Earlier schedules and rights](unassigned-rights.md) · [Running signals and decision tubes](signal-cuts.md)

Some work can move before inputs arrive. Some obligations can move after their owner disappears. Neither transformation is justified by agreement on a single final answer. The relevant tests are whether a schedule still extends, whether the joint law is preserved and whether a verdict can be certified with the information available at the new point.

## One spare slot and an arbitrarily long inner product

The [original 14 jobs](SwitchChoice.lean) realize the CHSH condition on two local slot choices. [ChoiceResource.lean](ChoiceResource.lean) constructs a related family with four wires and 16n+5 jobs. Each input pair controls four successive banks P(x), Q(y), P(x), Q(y). P swaps wires 1 and 2 when enabled. Q swaps 0 with 1 and 2 with 3. A block exchanges 0 and 3 exactly when both bits are one. Alternation along two-slot paths forces the pinned jobs to satisfy

    a XOR b = XOR over i of (xᵢ AND yᵢ).

All other jobs can be scheduled jointly later. [Wiring.forced](ChoiceResource.lean#L298) proves necessity and constructs the extension for compatible pins. This is a family of constraints with a local-response obstruction, related to [Abramsky and Brandenburger](https://arxiv.org/abs/1102.0264). No general cohomological completeness result is assumed.

Fix any input-independent classical tapes. Alice sends m public bits and offers k pairs of bits to parallel ideal online oblivious transfers. Bob can use his private input and the message to choose the selectors. He XORs **all** returned bits with his local offset. In this model, perfect extension with two slots is possible exactly when

    m + k ≥ n.

To see necessity, normalize each row f(x,·) by its answer at a fixed reference input. The message and k differences of the offered pairs determine the normalized row. The inner product has 2ⁿ different such rows, as unit vectors distinguish distinct x. For sufficiency send m input bits and use a separate masked transfer for each remaining coordinate. The Lean file proves the lower bound and every split at equality. Extra capacity can be ignored. A third physical slot makes any pair of initial colors extendible: each remaining job has at most two neighbors and therefore at most two forbidden colors.

The statement is about **extendibility**, with a specified resource model. It is not a privacy equivalence. Sending input bits reveals them. A fresh uniform mask vector hides each pin individually when k is positive. Joint pins still reveal their parity. An ideal transfer depends on the live selector. Pre-shared random coins alone yield a mixture of local strategies, and a conventional Beaver multiplication still communicates masked differences online. The third slot permits a longer schedule. No conclusion about the privacy or cost of scheduling the other jobs follows.

[choice_resource.py](epoch-mpc/choice_resource.py) builds the job graph independently, checks 17,732 slot cases for n from one through five, and enumerates 65,536 Boolean tables of shape 4×4. Allowing Bob to ignore a transfer conditionally changes the answer on a small control. Arbitrary interactive protocols and nonlinear decoders need their own bounds. See also [Kaplan et al. on non-local box complexity](https://arxiv.org/abs/0903.2179) for related resource models.

## Move the source of randomness, then ask about the outcome

[ChoiceEffects.lean](ChoiceEffects.lean) models a participant as a policy from visible history to a binary action. Each action selects a finite lottery with uniform seed indices; repeated values encode multiplicity. Keep the draw and action together for the continuation. The executable predicate `canSwap` accepts moving a *resolved outcome* before this action for every policy precisely when:

1. Both action-dependent laws agree with the proposed early law, including multiplicities.
2. Every supported early outcome leaves the policy's view unchanged.

The proof tests constant policies to force the first condition. A policy that reacts to a changed view forces the second. `Same.bind` preserves this equivalence when later operations use retained outcomes. The programmer must specify all relevant effects, including addresses or refusal timing if visible. This is one compiler rule, not a general effect system or a computational privacy theorem.

The opposite result, `hoist_seed`, is useful in practice. A fresh private uniform **index** may move before the action if the eventual action still determines how that index is decoded. The twin-ticket example has probability 15/60 before a new admission and 12/60 afterwards. No fixed winning ticket can stand for both lotteries. The same hidden seed space works. Releasing the early draw to the policy also changes a matching probability from 2/4 to 4/4 with unchanged coin marginals.

This is the same scheduling distinction as preparing a model- and key-dependent correction before an activation exists. A legitimate optimizer moves an independent source of work without granting an early choice over the eventual answer. Enforcing seed freshness, one-time use, irrevocable cutoff and output availability needs a protocol.

## Lazy spanning-tree selection

[The tree experiment](epoch-mpc/tree_law.md) conditions on the state of a two-terminal component: does a tree inside connect the terminals, or does a forest separate them? A fixed replacement graph has a small set of admissible child patterns for each state. Only follow the branch of the next irrevocable claim. The cached state of a repeated component is per occurrence even when its static law is shared.

On a balanced depth-seven network of recursively substituted K₄ graphs, there are 279,936 edge tickets and 111,975 winners. Unit weights need at most seven visits and 28 fair bits per tap. Exact eager-versus-lazy comparisons covered 769 small adaptive schedules. A depth-18 regular graph can be described compactly because its static components repeat. Its 4,096 sampled taps do not demonstrate the admission or custody of 6¹⁸ independent deposits.

The construction fits substitutes and diversity. The squared-minor law gives covariance −Kᵢⱼ² between distinct edge indicators. A nontrivial all-or-nothing pair has positive covariance. One can make a whole kit a single ticket if its other constraints permit, but that does not by itself enforce shared budgets between kits. General matroids, hidden access patterns, selective abort and enrollment after the lottery freezes are open.

## What changes if the caller can preview different choices?

[Branching a history](branch-rights.md) distinguishes inspection of alternatives from the right to commit one outcome. For fair two-outcome offers, the graph of offers determines whether a shared random strategy can remove the advantage of previewing every branch. The criterion depends on which preferences the caller may have.

## Reproduce

    cd docs/notes
    lean +v4.37.0-rc2 -j2 SwitchChoice.lean
    lean +v4.37.0-rc2 -j2 ChoiceResource.lean
    lean +v4.37.0-rc2 -j2 ChoiceEffects.lean
    python3 -B epoch-mpc/choice_resource.py
    python3 -B epoch-mpc/tree_law.py
