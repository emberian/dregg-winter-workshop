# A one-bit choice between two exact argmax certificates

On the 72 whole-model readout fixtures the [two-sided interval rule](bonsai-catena.md) opened 42 exact rows. An adaptive greatest-upper-bound policy opened **30**. The cheapest certificate for these same intervals cost **29**. At global row 64 (ice, draw 17, counting from one within the prompt), querying just the rival certified the answer. Opening the winner first required both rows.

This is selection under [explorable uncertainty](https://link.springer.com/article/10.1007/s00453-022-01035-6). Adaptive maximum selection predates this work. Here the application is authenticated score intervals, asymmetric verification advice and fixed token-ID tie breaking. The bounds below concern **additional exact score queries only**. They exclude constructing and authenticating the intervals, reading a dense score vector and selecting the next query.

## Relative completeness

Use keys (score, −original ID) throughout. Scores must be finite, bounds ordered, and ties resolved after score conversion. Write L, U, v for the lower, upper and actual keys. Suppose the checker knows only the independent closed boxes, can open the exact value of each row at a fixed positive cost, and must be correct on every completion of the remaining boxes. Already exact intervals require no opening.

For a claimed winner c, two masks suffice.

1. **Take** c. Learn its exact score, then query precisely the rivals with Uᵢ > v꜀ and require all to lose to v꜀.
2. **Skip** c. Query precisely the rivals with Uᵢ > L꜀ and require all to lose to L꜀.

The checker recomputes the mask. The provider can choose the mode with **one untrusted bit**. A dishonest choice may force rejection or excessive work. Never omit a challenger based on the provider's list. If a budget would be exceeded, return undecided before crossing it. For a false claim, neither mode can establish dominance. For an honest provider possessing the scores, choose the cheaper feasible mode.

Proof of optimality. If a sufficient set reveals c, leaving any rival with Uᵢ > v꜀ unopened allows a completion that beats c. Therefore every such sufficient set contains Take. Otherwise set c to L꜀. The same argument requires every rival with Uᵢ > L꜀ to be opened and its actual value to lose to L꜀. Every such sufficient set contains Skip. Each feasible mask independently certifies c. Consequently a budget B admits an accepting transcript for an honest claim **iff** some sufficient set costs at most B.

This is an information bound in the interval model. A checker that exploits correlations among logits, extra authenticated projections or partial refinements may do better. A mask that occasionally costs too much is a liveness problem, not a reason to accept weak evidence. Authentication and secrecy of row access are independent obligations.

## Online selection without a hint

Maintain exact opened rows as point intervals. Let b maximize L and j maximize U. If no other upper beats Lᵦ, stop. While j differs from b, **j is mandatory**. If j wins, leaving it at its lower endpoint permits b to beat it. If another row wins, leaving j at its upper endpoint permits j to beat everyone. Query j and repeat. This prefix costs D and is contained in every certificate for the realized values.

At the first unresolved step with b = j, let C be the cost of b and S the total cost of rivals with upper above Lᵦ.

* **Leader first.** Open b. Continue by decreasing rival upper, retaining the best exact result, and stop as soon as no upper beats it. This is optimal among certificates containing b. No other row can win unopened because its lower endpoint is below b's now known score. Every rival opened before the true winner has upper above that winning value, and every subsequent queried rival still does.
* **Others first.** Open the rivals costing S. Return b if they all lose to Lᵦ. Otherwise query b and take the best known answer. This attains the skipping optimum whenever skipping is feasible.

The cheaper of these **realized** strategy costs is OPT. If skipping is optimal, leader first adds at most C to OPT = D + S. If taking is optimal, others first adds at most S to OPT ≥ D + C. Choose leader first when C ≤ S and others first otherwise for a worst-case 2× guarantee. With unit costs leader first is always within **one query** of optimum.

Randomize the order with probability S²/(C²+S²) for leader first. On any fixed realization, expected excess is at most SC/(C²+S²) times OPT−D, hence expected cost ≤ **1.5 OPT**. Randomness changes work only. Both bounds are tight for unrestricted boxes. With unit costs and intervals [1,4], [0,3], values (2,0) require only the second query and (4,2) require only the first. A deterministic first query costs two on one input. A uniform mixture forces expected cost ≥1.5 for any zero-error strategy. For the randomized bound the realization must be fixed independently of the scheduling coin.

## Controls and reproduction

[Executable](../../scripts/epoch27/interval_strategy.py). The exhaustive control enumerates 8,000 three-row realizations with endpoints and truths from {0,1,2,3}. It checks all eight subsets per realization, 16,000 false claims, and all 27 cost vectors over {1,2,5} (216,000 weighted cases). It includes ties and zero-width boxes. It checks both tight examples and compares expectations by integer arithmetic.

The 72 real rows per temperature use the [sampler harness](../../scripts/epoch27/certified_sample.rs). Both bounds and reference scores include the same fixed Gumbel offset per original ID. These are counterfactual decisions on fixed trajectories with one seed. The chosen algorithm cannot see the reference logits. We used the reference scores to compute the cost of an omniscient choice between masks.

| Q16 temperature | Always take winner | Max-upper policy | Optimal mask | Group-energy optimum, B=32 |
|---:|---:|---:|---:|---:|
| 0 | 84 | 30 | 29 | 84,509 |
| 16,384 | 87 | 33 | 33 | 87,786 |
| 45,875 | 85 | 33 | 33 | 91,968 |
| 65,536 | 85 | 31 | 31 | 92,611 |
| 131,072 | 92 | 50 | 50 | 57,523 |
| 262,144 | 108 | 79 | 79 | 2,187 |

Temperature changes the identity of the active rivals. For these cases the extra bit buys very little over the no-hint adaptive policy. The largest lever is how tight a certificate is available at the start. The group-energy scheme uses fewer transmitted scalars in exchange for substantially more local openings.

Run `python3 -B scripts/epoch27/interval_strategy.py` for the combinatorial checks. To replay the fixture, generate a diagnostic Rust harness with `python3 -B scripts/epoch27/interval_strategy.py --emit > "$private/strategy.rs"`. Use the same compilation command, capture files, GGUF and host controls as for `certified_sample.rs`. Its CSV lists energy mode, global row index, Q16 temperature, Take cost, rival count for Skip, Skip feasibility, OPT and adaptive cost. Sum the last two columns by mode and temperature. These are ideal counts with no proof bytes or timings.
