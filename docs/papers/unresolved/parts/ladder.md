A liquidity provider (LP) funds a trading rule and asks to learn the result only on leaving. The exit request fixes the cutoff irrevocably before the venue reveals a payout. Can the venue dispense with the running account itself?

## A reversible book

Each provider lists nonnegative integer prices in nondecreasing order for one unit of X each, payable in Y. Merge these lists once in price order, breaking ties stably. At a common initial cut k, fund the first k lots with their exact sale proceeds and every remaining lot with one X. Write F(k) for the sum of the first k prices. A trade moving the cut from k to h delivers h − k units of X to the trader for F(h) − F(k) units of Y. Negative signs reverse the transfers.

On a fixed book without fees, intermediate payments cancel. The cut suffices to reconstruct every owner's inventory. Consider the merged prices 1B, 2A, 3B, 4A, 6A, 7B, 8B, 9A, with letters denoting owners. From k = 2, buying three units costs 13. Selling two back returns 10. Buying one directly costs the same net 3. Either way A can withdraw three X and two Y, and B two X and four Y. Delete the departing owner's lots on both sides and reduce k by that owner's sold count.

Lean proves that the merged prefix minimizes cost for its size, respects each owner's prefix and permits this deletion without changing any other immediate payout. Starting from a backed vault, every finite sequence of in-range trades and active exits preserves exact backing under atomic payment. The proof assumes the ordered book. Ledger order still matters. At the initial cut, moving B's exit ahead of a purchase raises the next price from 3 to 4. Even a single purchase can disclose inventory.

## Same mean, different claims

At one price, providers might authorize a hidden uniform ordering of initially unsold lots. With no arrivals, draw an exiting owner's sold count by sampling without replacement. Deleting that owner leaves a uniform order of survivors. If nothing else reads assignments, the draw can wait until exit. Exact comparisons with an initial shuffle agreed in 12,964 small cases involving two exits and an intervening trade.

Now change the rule. New arrivals mix uniformly with current survivors before each sale. Alice starts with two lots priced at 4. Sell 1, 2 and 1 lots, adding either (0, 5, 0) or (1, 2, 2) just before those sales. Both histories end with three live lots. Each original lot survives with probability 1/4 and earns 3 in expectation. In the first history the first sale must take one of Alice's lots. In the second, the probability both survive is (1/3)(1/6)(1/2) = 1/36. Alice's entry snapshot and these final accumulators cannot reproduce her payout distribution.

Keep one leaf per order in a population tree. A uniform sale reduces only the root count. Before an entry or exit, distribute the survivors down the affected path. Given older child counts a and b and s survivors, the count j on the left has the hypergeometric law

= P(j) = C(a, j) C(b, s − j) / C(a + b, s).

A uniform subset of a uniform subset is uniform. One split per level therefore suffices after successive sales. A sweep at a better price freezes the preceding count and the improved price for old claims. Exact enumeration matched eager joint payouts in twelve small adaptive experiments. Private draws, hidden access and protection against retries remain separate costs.
