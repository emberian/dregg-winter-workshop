## The buyer can tell

Give a trusted clearinghouse the entire book. Let it return each trader’s result privately, leaving no public trace. Following Chiang, David, Gama and Lebeda [1], ask what the recipients themselves can infer. We use ordinary differential privacy on a specified observer’s view. For any event E and neighboring inputs u and v, in either order, require

= Pr[E | u] ≤ exp(ε) Pr[E | v] + δ.

Consider the only bidder. The clearinghouse has no inventory of its own. Compare an empty sell side with one eligible seller. A fill is impossible in the first book. If the buyer receives a fill with probability p in the second, then p ≤ δ for every ε. The buyer need only inspect its own account. Even a perfectly confidential implementation would reveal the seller’s presence whenever the trade succeeds.

Delaying delivery might make early and late sellers indistinguishable. Compare instead with a seller who never arrives. If collection by the deadline requires that seller, the same inequality applies to collection.

We therefore changed the contract in the model. At **award** the buyer irrevocably pays 40 Y for a funded right to 10 X redeemable from time T. At **dispatch** the clearinghouse chooses which inventory will supply X. At **discharge** the holder exercises the right and receives X. A refund in Y would break the promise. The clearinghouse now reserves enough X even if no seller arrives. An incoming delivery can replace that backing provided every holder retains the same terms and means of recovery, even while offline. But if the house grants the next quote exactly when replacement frees inventory, a second buyer can request that quote and learn whether the seller arrived.

## The cost of a sale report

Fix D one-lot purchases at one price and n outside suppliers, each with one slot good for one lot over the entire window. Any subset can be eligible. The house can supply all D lots. Each eligible slot can sell at most once. The total number of sales, including the house, is D. Suppose each eligible supplier learns only whether it sold. We now require exact invariance of this bit’s law under a change in any other slot’s eligibility. This is stronger than the approximate privacy used above.

**Bound.** For every 1 ≤ k ≤ n there is a book with k eligible suppliers where expected outside supply is at most

= k min(D/n, 1).

Flip other eligibility bits one at a time. Each supplier i has a single sale probability pᵢ across all books in which it is eligible. When everyone is eligible, these probabilities sum to at most min(D,n). Choose the k smallest. Their average cannot exceed the overall average. Linearity of expectation gives the bound even for dependent sales.

To attain it, draw min(D,n) distinct slots uniformly and take every eligible selection. Each eligible supplier thus sells with probability min(D/n,1). The house covers misses without drawing again. With eight slots, four eligible and four purchases, the house supplies two lots on average even though outside supply suffices. Pool eight purchases before dispatch and every eligible supplier can sell privately. This comparison assumes fixed supplier capacity and excludes the house’s inventory report.

## A feasible plan can come too late

Two jobs AX and BY each need both named resources for one of two time slots. Each resource serves one job per slot. Before execution a private request arrives for either AY or the inseparable pair AZ and BZ. AY needs A and Y free together, forcing the old jobs into the same slot. AZ and BZ share Z, forcing the old jobs apart. Each future admits a schedule in hindsight. No scheduler can promise both old times in advance and serve either future with certainty. Fixing AX alone and waiting to assign BY suffices.

Choose AX by a fair coin. Each old customer sees a uniform time. Together they identify the request exactly. Take the two possible requests as neighbors, always serve the old jobs, and let f be the larger refusal probability for the new request. Equality of the old times has probability at least 1−f for AY and at most f for the pair. Hence

= f ≥ (1−δ)/(1+exp(ε)).

At ε = ln 2 and δ = 0 this is tight. Independently of the coin, use the required correlation with probability 2/3 and otherwise reverse it and refuse. Each observed pair has probability 1/3 in one world and 1/6 in the other. Revealing refusal as well breaks this guarantee.

With three slots any old assignment works in both worlds. AY has at least one free slot. AZ and BZ each have at least two, so they can run apart. Deferring one choice restores feasibility. Hiding the correlation that choice creates can still cost capacity.
