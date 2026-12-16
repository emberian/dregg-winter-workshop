# What does a running signal have to remember?

16 December 2026. Three different questions lead to three different checks. Can a protected monitor notice one substituted state? Can a proof enforce every step of a lossy computation? Can it certify the correct decision even when some steps differ? None of the results below is an end-to-end authentication claim about Bonsai.

## One changed state, then a faithful suffix

Two histories can reach the same output, even when the substituted state was significantly different. The relevant grouping is by the output of the *remaining* computation. Let Sᵢ(x) be the final observation obtained by starting with state x at cut i and running the suffix correctly. Fix the program and any future external inputs. The state can include the information needed for feedback. For each possible observation y, count the states with Sᵢ(x) = y.

**The minimum number of values of an additive side register is the largest of those counts across all cuts and observations.** The task is to distinguish any two states at one cut while the incoming register is the same. The checker has the correct reference pair for comparison. There is no demand to recover every intermediate state or identify the changed cut.

[OneSeam.lean](OneSeam.lean) imports [BonsaiEvidence](../../hfhss/lean/Hfhss/BonsaiEvidence.lean). A lower bound follows by holding the incoming register and the final observation fixed. For the upper bound, number the states within each fiber by a code cᵢ. Reuse the same register of size M at every cut. Add

    cᵢ(x) − cᵢ₊₁(Fᵢ(x))   modulo M

and add the last code at the terminal projection. All contributions from a correct suffix telescope to its initial code. Compute the correction from the **intended** transition Fᵢ. Subtracting the actually reported next code instead would make even an incorrect trace telescope.

This is a representation theorem with unlimited compilation and decoder costs. It applies to the specified state domain, which can overestimate the set of reachable states. The register must remain intact. A prover who chooses a convenient final report, or two coordinated substitutions, is outside its guarantee.

### Sparse construction for fixed linear chains

Over a finite field, the required width in field elements is maxᵢ nullity(Pᵢ), where Pᵢ is the suffix output matrix. [The compiler](../../scripts/epoch27/one_seam.py) uses the pivot routine from [the semisymbolic solver](../../scripts/epoch27/ports.py). The following argument explains the stronger update-cost property. It is tested separately from the Lean theorem.

Work backwards. Suppose the stacked rows of P and R recover the next state from its output and side register. Across a map A, stack PA and RA. The stacked matrix has rank rank(A). Keep independent rows, starting with PA. There are at least d = nullity(A) redundant register rows once the register is widened to the maximum suffix loss encountered. Pick d free input coordinates from elimination on A. Add one to each of d distinct redundant register rows at these coordinates. The retained rows still span the row space of A. Together with the selected coordinates they recover the input, since a vector in the kernel with zero free coordinates is zero.

Online, add just those d coordinates to the indicated register slots. At least d independent scalar observations there are necessary for arbitrary substitutions in ker(A). The width bound and update count have different meanings. A chain of 64 identical rank-63 projections on width 64 needed one running field element and 64 additions. A shift dropping a different degree of freedom at each step needed 64 field elements and 64 additions. The dense synthetic rank-63 chain in the fixed seed took one field element. Eighty rectangular examples passed too. No 27B performance measurement follows.

A pair of changes e before A and −Ae immediately after it restores the downstream state. Only the local monitor update B e remains. Detecting *all such pairs* would force B to be injective even at an invertible step. This is a sharp reason why extrapolating single-fault measurements to malicious computation is unsafe.

The scalar market example is useful too. Every suffix of the [clipped ladder](DarkLadder.lean#L188) is monotone. Each fiber is an interval. If its maximum size is M, summing the signed fills modulo M and observing the endpoint distinguishes one splice. Of 93,750 substituted state pairs on 625 request strings, 43,104 gave identical endpoints. The extra register distinguished every such pair. The experiment includes arbitrary states at each cut, without conditioning on a fixed known prefix.

## Force local errors to have one sign

For a candidate output y of a clipped gate with input z and positive capacity c, allow any 0 ≤ y ≤ c. Supply an upper spill u ≥ 0 and require the derived lower spill l = y + u − z ≥ 0. Then

    y² + (z−y)² + 2cu − z² = 2((c−y)u + y l) ≥ 0.

Equality forces the exact clipped output and spill. [ClippedSignal.lean](ClippedSignal.lean#L27) proves this integer relation. The extra loss term matters. In general the internal residual squares still cost work.

**A regime in which the internal squares disappear.** Take x in [0,c] and a public signed unit request. For an up request allow either staying put or moving up one, respecting the bound. For a down request allow the symmetric choices. All local checks are integer linear inequalities. Assign work W as follows.

    Up      W = 2x + 1 − (2c+1)(x+1−y)
    Down    W = 1 − 2x − (y+1−x)

The local defect y²−x²−W is zero on a correct update. An incorrect refusal costs 2(c−x) on an up request or 2x on a down request. The defects cannot cancel. Using the same y as the next x gives

    D = end² − start² − Σ W.

For every locally admissible history, D = 0 if and only if every update is exact. A field test needs integer range checks and a modulus above 2cT for T steps. Starting at 1 with c=3, falsely refusing both +1 and −1 reaches the right endpoint, but D=6. A zero test modulo 3 would miss it. Hidden direction bits would require private selection. A trusted wiring or proof is indispensable. Merely reporting D or separately chosen endpoints establishes nothing.

## A decision can be exact before the trajectory is

Obend's `lean/Obend/Analysis/NonlinearErrorTube.lean` proves a defect recursion under a Lipschitz assumption on a domain containing both trajectories. Its `Obend/Law/Machine.lean` permits a checker to finish without a verdict. We used these as design patterns. The result here specializes to a discrete, nonexpansive clipped update. It is not a continuum PDE error theorem.

Each wrong move changes a coordinate by one and costs at least two defect units. A correct clipping step cannot increase the distance between two inputs receiving the same request. Consequently, twice the terminal error in a channel is at most the channel defect if the initial state agrees. In a panel of independent channels, the error in *any pairwise score difference* is bounded by half the sum of **all** defects.

[DecisionTube.locked](DecisionTube.lean#L71) connects this result to [bounded winner menus](BoundedMenu.lean). If D ≤ 2B across the panel and later adjustments have spread at most C, the proposed winner remains correct whenever every challenger's tie-aware switching threshold exceeds B+C. A smaller bound for a particular pair can use just their two defects if those values are available. Possible control flow changes, such as generating a different next request, need separate treatment.

The [exhaustive example](../../scripts/epoch27/one_seam.py) checked 244 locally admissible scalar histories, including 58 internally incorrect histories ending at the exact value. Across 178,608 two-channel and edit-budget cases the sufficient check certified 7,251, including 4,051 with positive defect. No certified decision failed. Of the unresolved cases 87,095 had a stable decision anyway. An overlap is a reason to refine or abstain, and cannot localize an incorrect gate by itself.

The market version uses a different bound. [Excursion certificates](epoch-mpc/market_tube.md) compare feasible replacements for a segment of the proposed winning path. A common arc cancels. At 4,096 dense owners, conservative four-tick intervals and two permits, one rule needed 123 of 49,152 exact entries in two batches. The same routine still scanned the 98,274-arc graph repeatedly. The trace of opened addresses can be sensitive.

The [global minimum construction](global-minimum.md) asks what the cheapest different decision would cost. It derives a depth-independent bound for orthogonal GroupSort and an exact threshold for probability flows, then compares rounded computation with the precision needed to certify the result.

## Reproduce

From the repository root with the workshop Lean toolchain and NumPy:

    d=$(mktemp -d)
    (cd hfhss/lean && for m in BonsaiEvidence BonsaiContinuation; do lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/$m.olean" "Hfhss/$m.lean" || exit 1; done)
    (cd docs/notes && export LEAN_PATH="$d" && for m in OneSeam OpenMarket DecisionInterface BoundedMenu DarkLadder ClippedSignal DecisionTube; do lean +v4.37.0-rc2 -j2 -o "$d/$m.olean" "$m.lean" || exit 1; done)
    python3 -B scripts/epoch27/one_seam.py
    python3 -B docs/notes/epoch-mpc/market_tube.py
