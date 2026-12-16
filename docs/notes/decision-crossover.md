# Which distinctions can change a decision?

16 December 2026. [Bonsai continuation](../../hfhss/lean/Hfhss/BonsaiContinuation.lean) · [Market composition](open-markets.md) · [Interface theorem](DecisionInterface.lean) · [Joint proof experiment](../../dsig-v2/crates/dsig-dark-coord/src/bundle_proof.rs)

The useful unit of optimization is a computation **together with the questions its consumers can still ask**. Four different questions follow. Which alternatives can win? Which scores must be evaluated? What could a downstream program infer through repeated queries? Can the proof bind the original program after eliminating computations that cancel?

## A decision inside a decision

Consider the permit in the [five-party experiment](open-markets.md#what-the-three-role-proof-establishes). Keep the option to decline, then choose the route with higher surplus. At a strictly positive tie only, use the winner of a public linear head over five private four-bit features, one from each participant. The logits are

    L = x₀ + x₃ + x₄
    R = x₁ + x₂ + x₄

If R exceeds L the two-leg route wins. Otherwise the three-leg route wins. This is an experiment in composing computations. There is no claim that this head is a trained or desirable allocation policy.

The compiler subtracts the two coefficient rows before emitting the calculation. It evaluates g = 31 + x₁ + x₂ − x₀ − x₃. The high bit of the six-bit g is exactly the decision. Both absolute scores disappear. The feature x₄ cancels, but the commitment still binds it. The full coefficient rows also enter the statement. This distinction matters when policies with identical observable behavior have different identities.

The Rust test evaluates 64 independent lanes on three socket-connected proving roles. Each owner commits one schedule. Each role receives two of the three shares. The hidden preference bit sets the strict inequalities of the allocation certificate directly. The score of the winning route is determined by the idle slack and the activity bit, freeing its six witness bits for g. Both policies use 24 bits of decision witness per lane. The fused policy adds feature openings inside the five commitments. It has no separate head proof, public logits or public preference bit.

| Same 64 synthetic bid rows | Fixed priority | Private feature head |
|---|---:|---:|
| Idle / three-leg / two-leg | 9 / 34 / 21 | 9 / 18 / 37 |
| Proof bytes | 338,637 | 339,287 |
| Role execution and proving | 17.81 s | 18.87 s |
| Read and verify | 3.30 s | 3.31 s |

The test deliberately forces positive ties in 31 lanes. The head changed 16 decisions. The 650-byte difference is an observation from one matched Cargo run. Proof openings vary. These numbers exclude compilation, network deployment and ledger operations. The test harness generates the complete input with deterministic test seeds and knows the pads. The roles run in threads in one process. The prover assumes honest products. A recipient who knows there was a positive tie can infer the preferred route from their own allocation. This proof establishes no general malicious security, end-to-end hiding, authenticated funding, or full neural inference.

[FusedDecision.lean](FusedDecision.lean) checks the integer inequalities and the continuation criterion. Across this family of markets the bit suffices, and a single positive tie demonstrates necessity. When a tie is excluded, a constant label suffices. The execution still uses a fixed circuit to avoid branching publicly on the tie. The Lean file assumes the committed inputs and outcome flags have been recovered correctly. It does not verify Rust lowering.

Tests include every five-bit output pattern on five selected lanes, changes to hidden gap and slack bits, an alternate set of features with honestly recomputed answers, and a common shift that preserves decisions but changes the pinned policy. A valid proof under the old tag fails at the shifted tag.

## How much of an actual 27B head can matter?

[DecisionInterface.lean](DecisionInterface.lean#L147) gives the exact threshold for a one-token adjustment. When token w wins with lower-ID tie priority, challenger j needs

    thresholdⱼ = score_w − scoreⱼ + [j > w].

That is in integer ticks. For a maximum boost B, replace every threshold above B by the sentinel B+1. [The measurement](../../scripts/epoch27/decision_menu.py) uses the 72 fixed Bonsai 2.5 27B portable readouts from [the recorded trajectories](epoch27-teacher-exact.json). Every binary32 logit converted exactly to an integer at 2⁻⁴³ logit units. The script checked the winner digest and both sides of every challenger's switch point. There is no subsequent floating-point rounding or altered-token feedback into the model.

| Maximum boost in logits | Additional winning alternatives over 72 heads | Heads with a challenger | Sparse payload, bits |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 1,296 |
| 1 | 15 | 13 | 3,507 |
| 4 | 106 | 32 | 9,270 |
| 8 | 791 | 43 | 53,216 |
| 16 | 120,600 | 71 | 7,841,592 |
| 32 | 15,897,268 | 72 | 1,049,222,280 |

[All budgets and encoding](../../scripts/epoch27/decision_menu.json). At budget 1, the theoretical packed size is 439 bytes rounded up once across all 72. It stores 18-bit winners and counts, then 18-bit IDs and exact thresholds. No network framing, padding, authentication, prefix identifiers, or calculation of the original logits is included. The sparse encoding is already larger than raw binary32 scores at budget 32. The coarsest sufficient label need not be the shortest serialization. Revealing the challenger set itself reveals information.

## Two ways to avoid exact work

**Before a future edit is known.** [SaturatedDecision.lean](SaturatedDecision.lean#L141) extends the bounded-edit principle to paths. Suppose a base path attains the certified lower bound, and every other path's regret is a sum of nonnegative local slacks. If edit values differ by at most B across whole feasible plans, cap each slack at B+1. Every final winning plan and fixed tie priority survive. The cap applies after obtaining the exact slacks. The theorem does not preserve transfers, exact total cost or decisions after changing feasibility. Reweighting with potentials is related to [weight pushing in weighted automata](https://www.isca-archive.org/eurospeech_2001/mohri01_eurospeech.pdf#page=2).

**When the decision is due.** [DecisionRefinement.lean](DecisionRefinement.lean#L81) uses upper bounds on the gain over an incumbent. Only contenders that can beat it or win a tie require exact differences. The proof covers both [tokens](DecisionRefinement.lean#L116) and [allocations](DecisionRefinement.lean#L173). For an implicit family of binary plans, [adaptive_correct](DecisionRefinement.lean#L238) proves termination with at most one round per uncertain edge. Optimize at lower endpoints, challenge the result at its least favorable corner and resolve uncertain edges newly used by the challenger. A certified winner works for all completions of the remaining intervals.

The [market experiment](epoch-mpc/refine_plan.py) has 64 stages, a choice of idle or 3⁶³ routes, and 564 integer dot products of width 256. With four-way quantization and shared balance terms removed, a local five-run median gave:

| Method | Coarse dots | Exact dots | Refinement batches | Joined candidates | ms |
|---|---:|---:|---:|---:|---:|
| Exact | 0 | 564 | 0 | 1,560 | 9.90 |
| Resolve both sides of a disagreement | 564 | 46 | 1 | 3,996 | 14.92 |
| Resolve entering edges only | 564 | 37 | 2 | 6,268 | 19.95 |

Python gains no specialized byte arithmetic here. The last strategy spent an extra 5.03 ms and one additional interaction to avoid nine exact evaluations. A tie among 128 offers competing for one permit forced 128 entering-only rounds. A changed exact-read address distinguished two private inputs with the same released winner. Neither adaptive access nor a claimed upper bound is safe to expose or trust implicitly.

## One wiring diagram, multiple interpretations

[shared_cut.py](epoch-mpc/shared_cut.py) compiles one 69-gate finite factor graph. Sum-product evaluates a noisy parity model. Ranked min-plus retains the best two allocations and their global priorities. A reverse traversal supplies the exact response to replacing any one factor. Two changes can require a mixed term. Tests check 148 basis replacements and 192 exhaustive market comparisons. Breaking a shared variable changed posterior mass from 606/960 to 1/2 and admitted a forbidden double spend of the permit in the other interpretation. This is a clear compiler demonstration, with synthetic probabilistic inference and no cryptography.

[cycle_probe.py](epoch-mpc/cycle_probe.py) tests a possible verification analogue. Let D be the incidence matrix, c = Wx and r the full reduced costs. A random circulation h in the kernel of D checks

    ⟨h,r⟩ − ⟨Wᵀh,x⟩ = 0.

This checks whether r−c is a potential difference without supplying the potentials. Parallel edges give score comparisons invariant under a common offset. The experiment enumerates the five-element field, where each fixed non-gradient passed one fifth of challenges. An integer gap of five passed every field test. Range bounds on cycle sums, prior binding, nonnegativity, primal feasibility, tightness and authorized output remain essential. Clipping before checking also rejected a correct full certificate. A protocol should open one joint relation, since its separate terms can disclose scores.

Finally, [JointObservation.lean](JointObservation.lean) proves that for finite shared coins and bounded interaction, preserving the **whole joint law** for each fixed request sequence suffices even for adaptive clients with early stopping. One mask can make each individual answer uniform while two answers reveal an exact parity. The same distinction applies to model readouts, inspection of market receipts and later challenges. This is an exact finite model, without computational or approximate privacy.

## Reproduce

From the repository root, run the following. The private capture is needed only to regenerate the aggregate JSON. No private capture is committed.

    d=$(mktemp -d)
    (cd hfhss/lean && lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/BonsaiContinuation.olean" Hfhss/BonsaiContinuation.lean)
    (cd docs/notes && export LEAN_PATH="$d" && for m in OpenMarket HostileScore DecisionInterface DecisionRefinement FusedDecision JointObservation SaturatedDecision; do lean +v4.37.0-rc2 -j2 -o "$d/$m.olean" "$m.lean" || exit 1; done)
    python3 -B scripts/epoch27/decision_menu.py --test
    python3 -B docs/notes/epoch-mpc/shared_cut.py
    python3 -B docs/notes/epoch-mpc/refine_plan.py
    python3 -B docs/notes/epoch-mpc/cycle_probe.py
    DSIG_THREADS=1 RAYON_NUM_THREADS=1 cargo test --locked -j 2 -p dsig-dark-coord --lib bundle_proof:: -- --nocapture --test-threads=1
