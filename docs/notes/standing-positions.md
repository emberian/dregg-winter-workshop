# Which order matters to a sealed market?

See [Open markets](open-markets.md) for the million-ticket run, shared-resource constraints, and a separate collaborative proof of a five-party decision.

16 December 2026. [Clearing model](PositionCross.lean) · [Inclusion model](EpochInclusion.lean) · [Masked execution](epoch-mpc/positions.py) · [Cost measurements](epoch-mpc/measurements.json) · [LP policies](dark-ladder.md).

A trader escrows a limit position and can leave. The position participates in successive calls until it fills or the trader's mandate ends. An LP funds a reversible ladder. Its consumed lots can reverse later. In this experiment the roster and the first eligible call for every ticket are committed **before** the first call. Everyone receives a terminal result at a fixed horizon. Early withdrawal, signing amendments during the run, and live settlement remain outside the prototype.

## Time determines admission

Use a finalized predecessor and epoch to scope an order. Causal references can identify the reservation an amendment supersedes. Concurrent conflicting authorizations still need a deterministic resolution rule. A client timestamp cannot prove timely delivery. Even honest replicas can observe ABC, BCA, CAB, producing cyclic pairwise majorities. See [Order-Fairness for Byzantine Consensus](https://eprint.iacr.org/2020/269.pdf). A time-priority venue has to specify whose clock wins. This mechanism grants no time priority inside an admitted set.

The [inclusion theorem](EpochInclusion.lean#L150) assumes less than one third faulty weight and strict two-thirds quorums on a fixed predecessor. A validator prepares a checked request. A second STORE vote means it placed the request and a complete preparation certificate in its journal before freezing. Agree on a quorum of complete, available, signed journals, then take their validated union. The STORE signers of a receipted request intersect the selected journal contributors in at least one honest member. The request must be present even when nobody provides its final aggregate receipt. With four equal voters and one faulty, two STORE acknowledgments can allow omission. Three force inclusion.

The proof assumes data availability, agreement on the selected journals, capacity for the union and disciplined signers. It establishes neither timely close nor a fair admission policy. A missing receipt leaves inclusion uncertain. A real protocol must settle duplicate authorization, omission, delayed revocation, operator replacement and irrevocable exit at well-defined boundaries. [Narwhal](https://arxiv.org/abs/2105.11827) illustrates the separation of data availability from agreement.

The executable uses a simpler complete preassigned roster. It rejects missing, duplicated, altered or mis-scoped tickets. Its four local signers lock a single registration to one ranked book, with three signatures required before intake. A simulated ideal random seed sampled after freezing orders the public trader slots by hash. LP lots keep their existing relative order. The seed stays fixed across these calls. A real seed needs a unique, unpredictable source bound to the finalized book, with no choice among alternative seeds or selective retry. Local locks are volatile. This fixture does not implement the journal protocol, Byzantine agreement, a private shuffle or crash recovery.

## Price and allocation need no private sort here

Each active ticket holds one X or its limit in Y. Let K be the number currently backed by Y. Put the cheapest K limits on the Y side. Give the remaining tickets X. The first X-side limit is the uniform trader price p. With no X use the public maximum tick. Traders receive limit change where due. LP edges exchange at their own marginal prices and any positive spread accrues to a separate reserve in the accounting model. These are conditional orders. Earlier guaranteed delivery obligations cannot be rationed this way.

At equal limits, give Y to trader asks first, LP edges next and trader bids last. Within each class rank by the frozen ticket number. This favors lower ranks among sellers and higher ranks among buyers. Ranking only by ticket number across both sides could strand a compatible pair at the same price. The [Lean proofs](PositionCross.lean#L310) rule out that missed trader crossing and simultaneous contrary moves within a correctly funded LP prefix. They also check [permutation invariance](PositionCross.lean#L75), [reported welfare](PositionCross.lean#L180), [budget](PositionCross.lean#L229) and [rollover](PositionCross.lean#L282). No incentive compatibility claim follows.

For a public grid, add the shared histograms and find the first cumulative count strictly exceeding K. Open p. Every position below p gets Y and every position above p gets X. At p, count all earlier classes and the inclusive ticket prefix within the same class. A ticket receives Y precisely when that count plus the number below p is at most K. [scan_cut](PositionCross.lean#L441) proves this characterization for the model price. The implementation computes both possible private-side ranks for every row. Thus the only ordinary sort operates on public tie indices. Local scans still cost work linear in padded book size and grid width.

Unfilled trader lots carry forward. A filled trader leaves a zero row. LP lots switch to the opposite side when crossed. At the terminal call each ticket receives a masked word encoding its final side and, for a filled trader, its execution tick. From the original signed terms the wallet can reconstruct its portfolio. This word is neither a spendable note nor a proof. An LP retains its policy and receives one terminal result per lot. The market price at each call, roster linkage, activation schedule, role, capacity and traffic remain visible.

## What an opaque program would still need

[Indistinguishability obfuscation](https://ems.press/content/book-chapter-files/33314) compares equivalent circuits. It does not give a copyable program a monotonic clock, limit it to a single invocation, or make two policies with observably different answers equivalent. One can target a program that first verifies a finalized predecessor, one canonical batch, code policy and unique exit decision. Repeating an authorized invocation should reveal only the same permitted answer. Proving security of this construction would require more than citing iO. [Blockchain-based one-time programs](https://opencryptology.org/2022/549) are a close conceptual relative.

In the [fork test](epoch-mpc/fork.py) Alice asks 4 and the other seat bids either 3 or 4. Both histories report price 4. Alice retains X in one and sells in the other. A holder allowed to run both learns a counterfactual outcome. A fixed wallet mask reused across these books additionally leaks the XOR of the two answers to outsiders. The current output mask depends on the ranked book digest. The test rejects the second certificate with one equivocating signer and refuses a changed tie seed. Persistent anti-equivocation and release conditioned on the authorized state remain essential.

## What ran

One local Python process simulated three MPC roles and a trusted preprocessing dealer. The roles received real signed HPKE envelopes. Arithmetic shares use the ring modulo 2³². Boolean shares, masked comparisons and mixed selectors implement the secret steps. The test checks the result against a separate clear sorted oracle. Each client submits two seeded shares and a dense correction, with a domain-separated, decision-bound HMAC mask derived from each party’s seed. Per-ticket input costs 308 + 8G bytes for G ticks including signature, rank and ciphertexts. Every ticket is one lot. No compression of repeated lots was benchmarked.

| Synthetic book | 1,000 tickets, 64 ticks | 10,000 tickets, 256 ticks |
|---|---:|---:|
| Signed input once | 820,000 B | 23,560,000 B |
| Online per call, 14 rounds | 284,694 B | 2,804,082 B |
| Dealer material per call | 261,519 B | 2,580,837 B |
| Local online computation, two calls | 3.10 / 2.93 ms | 46.09 / 54.89 ms |
| Terminal masked publication | 4,000 B | 40,000 B |

For 10,000 tickets, 2,000 LP lots and 4,000 traders start at the first call. Another 4,000 were authorized at setup for the second. Calls cleared at ticks 127 and 128. Sequential client preparation took 2.62 s, signature verification and freeze 0.90 s, then intake and decryption across the three roles 1.46 s. Dealer generation took 19.61 and 16.50 ms. Role traffic is counted from packed messages, without transport. Output collection costs another 12 B per ticket. Timing excludes setup, network latency, funding, input validity proofs, distributed proving and settlement. The [aggregate-only run](epoch-mpc/README.md) measures only price discovery for the ladder.

The harness assumes honest client encoding, valid escrow, passive roles, authenticated setup and independent dealer material. Signatures authenticate bytes. A dishonest client can still encrypt malformed shares. The tests compare a two-close Lean fixture, all 256 small two-ticket histories, two explicit ties, 75 random histories up to five closes and both large books to the clear oracle. No model theorem verifies the implementation or establishes transcript privacy. The next experiment should require binding input-validity proofs and a collaborative transition proof without any prover seeing the complete book. [Merces](https://rwalch.at/publication/merces/) provides a useful comparison for private transfers. Preventing output withholding after a terminal cutoff is a separate obligation.

## Is twice a day private?

[A synthetic experiment](epoch-privacy.py) has eight persistent trader directions and overlapping known windows. An observer collecting LP settlement changes uniquely identifies 8 of 256 possible vectors from two daily payouts, or 176 of 256 from four half-day payouts. This is a counterexample to inferring anonymity from headcount. Timing resolution, public prices, predictable amounts, side information and repeated eligibility all matter. The experiment models linked exact net reports. A public price is a different signal. Neither experiment measures real-world anonymity.

[An independent recovery model](epoch-recovery.py) tested 21,600 redemption orders on each branch across 900 books. It publishes a full vector of salted commitments on mandatory terminal close, allowing a wallet to recover by enumerating bounded possible outcomes. Publishing the same data for a continuing LP would expose its running balance to that LP. The model runs in clear and uses different execution semantics. It is not integrated into the MPC.

## Reproduce

From the repository root with Lean 4.37.0-rc2 and Python with NumPy and HPKE support in cryptography (tested with 50.0.2), run

    lean +v4.37.0-rc2 -j2 docs/notes/PositionCross.lean
    lean +v4.37.0-rc2 -j2 docs/notes/EpochInclusion.lean
    python3 -B docs/notes/epoch-mpc/bench.py
    python3 -B docs/notes/epoch-mpc/check_positions.py
    python3 -B docs/notes/epoch-mpc/fork.py
    python3 -B docs/notes/epoch-privacy.py
    python3 -B docs/notes/epoch-recovery.py
