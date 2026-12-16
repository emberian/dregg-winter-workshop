# What does a promise leave undecided?

16 December 2026. Thought experiments with schedules, private balances and market clearing. All code here is mathematics or clear reference execution. No deployed venue, cryptographic sampler, distributed availability or UC realization is claimed.

[When can a decision move?](moving-decisions.md) generalizes the switching example to a family of inner products, checks when a lottery can move across a decision, and tests a large structured spanning-tree lottery.

There are at least three ways for a state to be missing.

* **Freedom.** Any completion satisfying the rights will do. A later event can choose among them.
* **Chance.** The joint probability law has already been promised. A later event can condition it, but cannot silently change it.
* **Secrecy.** A particular outcome is fixed. Only an authorized observation may expose it.

The same wallet view can occur in all three. A compiler needs to know which future operations are legal before it can eliminate anything. The question for every experiment below is what happens if that choice changes.

## 1. Two local commitments can require a nonlocal correlation

Each job connects two resources for one whole slot. No endpoint can serve two jobs in the same slot. Two old jobs AX and BY use disjoint resources and can each take either slot. A later indivisible request is one of:

* **AY.** The two old jobs must run together to leave the other slot free at both endpoints.
* **AZ and BZ.** These two jobs must run apart because they share Z. The old jobs must therefore run apart too.

Both requests are perfectly serviceable until both old times have been promised. Even pinning just AX preserves the choice. With three slots *any* pair of old assignments works. This is an existence result about decisions made before service starts. Once time passes, a previously available option can expire.

Flip a fair coin for AX and choose BY accordingly. Each old customer individually gets the identical uniform distribution in both worlds. Together they learn the new request exactly. This is the [shared-mask obstruction](JointObservation.lean) in a physical resource schedule.

[SlotPrivacy.lean](SlotPrivacy.lean) checks the schedule and a tight tradeoff. Suppose the observer sees both old times, the two possible new requests are neighbors, and the old jobs always run. Let the worst probability of declining the new request be f. The event “old slots are equal” has probability at least 1−f in the first world and at most f in the second. Thus

    f ≥ (1−δ)/(1+exp ε).

At ε = log 2 and δ = 0, service in both worlds is possible with probability 2/3. Choose the compatible correlation two thirds of the time and decline the new request otherwise. Lean checks the six-coin construction. This protects only the old pair of times. Seeing the refusal as well can break it. The third slot permits exactly the same old schedule in both worlds and always serves the request.

### Can a purely local choice of wiring force a joint computation?

[SwitchChoice.lean](SwitchChoice.lean) constructs 14 mandatory jobs. Two schedulers must pin AX and BY separately, with outputs a and b. The first sees bit x and the second sees bit y. All other jobs can be scheduled jointly afterwards. Each private bit changes only its owner's switches.

Between the two jobs put three layers of three edges each. The first and last layers swap wires 0 and 1 if x is set. The middle swaps 1 and 2 if y is set. Wire 0 starts at X. End wire 0 connects to B through two jobs. End wire 2 connects to Y through one job. Each vertex has degree at most two.

The switches route the path from X to output 2 exactly when both bits are set. Its length then has the opposite parity. Adjacent jobs must alternate slots. Lean proves that the remaining schedule exists **if and only if**

    a XOR b = x AND y.

There is no parity constraint in the individual jobs. The constraint emerges after eliminating the intermediate choices. The [independent enumerator](epoch-mpc/unassigned.py) checks completion by trying the assignments of the other twelve jobs, knowing nothing about the target equation.

For independent uniform inputs and no communication before the pins, every shared-randomness classical strategy succeeds at most 3/4 of the time. This is exactly the [CHSH game](https://quantum.cloud.ibm.com/learning/en/courses/basics-of-quantum-information/entanglement-in-action/chsh-game), whose known entangled value is about 85.36%. No quantum experiment was performed. The reduction concerns advance pinning only. It does not cover service after the pins if the remaining wiring also has to be kept secret.

With one ideal 1-out-of-2 oblivious transfer, Alice chooses a uniform a and offers (a, a XOR x). Bob selects entry y as b. Both marginals are uniform, and the pins always extend. Lean checks that functional identity, not an OT protocol. A plain bit of communication suffices if input privacy is waived. A third time slot also suffices without communicating before the pins. With maximum degree two, each unscheduled edge has at most two colors blocked by its neighbors.

These are three different resources a compiler could spend: delay commitment, add physical capacity, or generate a correlation. They have different disclosure and failure properties.

## 2. How much slack buys independent execution?

Two venues can act independently after a common branch t is fixed. That means every legal left action can coexist with every legal right action in that branch. A genuinely shared nullifier, common log, or one-time device that arbitrates between them changes this assumption.

Suppose all splits (x,M−x) of M integer units must be supported. Suppose **separately authorized** resources permit at most M+S in total. If one branch supports both x and y, it permits the combined exercise (x,M−y). Thus |x−y| ≤ S. Every branch covers at most S+1 full splits. Partitioning into successive blocks of S+1 and granting their maximum left and maximum right amounts achieves the bound.

    minimum effective branches = floor(M/(S+1)) + 1.

[IndependentCover.lean](IndependentCover.lean) constructs the separated splits and matching upper construction. The same limits cover submaximal requests. With a hard owner budget of 1,000, full use and no external backing require 1,001 branches. To keep that hard cap and reserve 37 units of flexibility, promise only 963 freely splittable units. This needs 26 branches. Independent venues cannot safely grant a customer 1,037 spending authority on 1,000 of their own assets without some other agreement.

This result counts effective operational branches. It does not say a particular number of bits must be broadcast publicly. An encrypted credential may encode a private branch, and a cryptographic proof may establish its validity without opening the quotas.

### Different operation, same support constraint

A private fixed-price market has m funded buyers. There are x eligible one-lot sellers, each promised a sale. A reserve can buy A lots and supply D lots. If X buyers are filled, x−A ≤ X ≤ x+D. Set view = X+A. Then

    x ≤ view ≤ x+S,   S=A+D.

This is also the constraint on the left quota in the independent-spending example when that quota is observable. The services are different. Only the band is shared.

Take neighboring worlds x and x+1. For m ≥ S+1 put n=S+1, q=exp ε and H(k)=1+q+…+q^(k−1) with H(0)=0. Differential privacy of even this single integer requires

    δ ≥ 1 / ( H(floor(n/2)) + H(ceil(n/2)) ).

Indeed the event view>S is impossible at 0, and its complement is impossible at n. Propagate the two inequalities inward until they meet and add them. [The Lean argument](IndependentCover.lean#L113) uses finite equiprobable coins, integer q and a common probability denominator. It does not identify the number of random seeds with the number of independent spending branches.

For the buyer count, sample j in 0…S with weights q^min(j,S−j) and clamp x−A+j into [0,m]. The overlapping weights of adjacent shifted laws differ by a factor of at most q. Each unmatched endpoint has the indicated mass. This attains the lower bound. If m ≤ S, a common feasible count exists and the lower bound no longer applies. A uniform subset of the given size preserves the bound because its conditional law is fixed. See [one-sided padding](https://arxiv.org/abs/2110.08177) and [Harrison & Manurangsi, proposition 27](https://doi.org/10.4230/LIPIcs.FORC.2026.16).

For 64 buyers at q=2, cash for 19 units and inventory of 19 units attain δ=1/1,572,862. The [exact checks](epoch-mpc/soft_support.py) include every subset law for m up to 7. Assumptions include padded admission, pooled settlement, one call, and identical conditional laws for all remaining observations. Anyone observing both X and the reserve change can reconstruct x. That stronger view requires δ=1. Future admissions that reveal replenishment matter too. This is no result about unlimited probes or full [two-sided private auctions](https://arxiv.org/abs/2002.05699).

## 3. Which unassigned promises compose?

**Guaranteed service.** With r remaining identical slots and jobs on a bipartite multigraph, the maximum endpoint degree must be ≤ r. It suffices by [bipartite edge coloring](https://math.mit.edu/~goemans/PAPERS/CorreaGoemans-2007-SICOMP.pdf). Only dispatch one matching now. Certify that it covers every degree-r endpoint. The remaining jobs still fit. On all 511 nonempty simple 3×3 graphs the test agreed with exhaustive scheduling. In 36, a maximum-size matching could strand a later obligation. [LocalChoice.lean](LocalChoice.lean) treats another regime: a funded choice among complete routes with a certificate that all permitted rival actions together cannot block every fallback.

**Exchangeable lots.** At price 4, put Alice's two lots into a bin. Execute quantities 1,2,1 with arrivals either 0,5,0 or 1,2,2 just before those calls. Both end with three live lots, survival product 1/4 and cumulative return 3 per initial unit. But the probability both Alice lots survive is 0 versus 1/36 under uniform thinning. A fractional accumulator kept the mean and forgot the joint law. Permanent random priorities also differ from uniformly inserting into the current survivors.

[The delayed tree](epoch-mpc/claim_laws.py) keeps a live count at each node. A uniform fill reduces only the root. Before editing one leaf, split the survivors down its path by the conditional hypergeometric law. Nested uniform subsets are uniform. Freeze the pre-improvement count and price on a strict sweep to preserve old rights. This gave the same joint outcomes as eager labeled thinning on 12 tiny adaptive experiments. The number of draws per edit scales with tree height. Exact hidden sampling, storage, access traces and resistance to rerolls are separate costs. The connection to [delayed sampling](https://proceedings.mlr.press/v84/murray18a.html) is that a conditional distribution can itself be live state.

**Structured substitutes.** Give each ticket a two-dimensional vector. Promise to select a pair with probability proportional to squared area. [The experiment](epoch-mpc/unassigned.py) retains a Gram matrix of unresolved vectors and the already chosen vectors. The two branch masses at each irrevocable tap sum to the old mass. All 120 tap orders in a five-ticket example reproduced the same full law. Identical vectors never win together. Admitting a new twin reduces the original ticket's probability from 1/4 to 1/5. An admission can preserve schedulability and still violate a promised distribution. See [determinantal probability measures](https://arxiv.org/abs/math/0204325).

## 4. Other suggestions worth changing before implementing

* **What information can move off the critical path?** The [deferred order experiment](market-arithmetic.md#change-the-mandate) already has a grid-sized aggregate close after admission. That saves no work on authenticating a new row. [Verifiable distributed aggregation](https://petsymposium.org/popets/2023/popets-2023-0126.pdf) is a promising source of compact submissions. A valid point function must still be tied to the right asset, owner, encumbrance, expiry and single use. A private port address may require padded topology across update, proof and exit. Measure those together.
* **Which clocks can actually disappear?** Two curves can have a unique first crossing while a second buyer is eligible at the same instant for the same seller. Both pairwise witnesses check. A conflict decision is still needed. Disjoint authorizations can have separate histories. Shared authority needs either a common decision, a safe preallocation, or a proof that every permitted interleaving preserves the remaining rights. An authenticated computational mask is also a consumable right with a reuse restriction. It can back a promise of that specific service only with availability, compatibility and exclusive accounting.
* **What must remain invariant?** Adding a potential difference leaves all feasible cost differences unchanged at fixed net flow. It exposes cycle differences too. A primary input to a solver cannot be assumed independent of the solver's later answer. [A finite test](epoch-mpc/gauge_limits.py) found an imbalanced flow preserving the exposed scalar in every tested shift. A fresh independent check after binding a fixed defect missed 1/5 over the field of five elements. Bound integer cycle sums of r−c before lifting modular checks. For nonnegative integer flows and slacks, a single zero dot product implies complementary slackness. Computing or authenticating that dot product still has a cost.
* **Which moves can be revised?** A profitable closed cycle can consume the only cheap edge needed later. The test's irrevocable first choice cost 9 versus a joint optimum of 0. Reverse residual edges restore the optimum. An LP observes only net imbalance if every authorized observation factors through that imbalance, including fees, timing and future availability.
* **Which uncertainty is being priced?** On fixed support the Gibbs law is private under a bounded change in relative score. Deleting an offer can delete outcomes. In [the five-owner test](epoch-mpc/soft_support.py), one buyer's probability falls from 161/227 to zero. A separate path forces a 1/60 demand change to move 1/2 of the assignment regardless of entropic smoothing. Clipping preserves an argmin under its [specific edit budget](SaturatedDecision.lean), but 1,024 losing plans can move from total probability 1/1,025 to 512/513 after clipping. A sampler needs information about multiplicity.
* **Which questions are cheap?** [Chu spaces](https://ncatlab.org/nlab/files/Pratt-ChuSpaces.pdf) and [Dialectica](https://lipn.univ-paris13.fr/TLLA/2025/abstracts/20-bloomfield-jipsen-depaiva.pdf) suggest working with states and tests together. Full predicate pullback q ↦ q ∘ f works even for nonlinear f. The difficulty is closure of a restricted low-cost family of tests. [Our criterion](../../hfhss/lean/Hfhss/BonsaiContinuation.lean) identifies indistinguishable states for a fixed family. It does not yet prove a categorical equivalence or a general lower bound on prover time.
* **What should the geometry preserve?** Expansion can make a short path to many gates. It does not by itself make a small boundary or ensure that a random check sees a false transition. The actual [27B cluster test](cluster-head.md) and [zero-decay reconstruction](decay-rank.md) give concrete reasons to change the geometry: seek bounds tailored to reachable activations, and retain or replay the histories that erased coordinates instead of projecting the wrong state.

Run the four Lean files with `lean +v4.37.0-rc2 -j2`. Run `unassigned.py`, `claim_laws.py`, `gauge_limits.py` and `soft_support.py` under `docs/notes/epoch-mpc/` with `python3 -B`. The tests enumerate small distributions and finite feasibility constraints. No quantum computer or market service is involved.
