# Which private market should we try to realize?

Design review, 16 December 2026. This is a proposed functionality and a list of experiments that can refute it. There is no UC proof for the workshop stack.

## The security question

In [universal composability](https://eprint.iacr.org/2000/067), for every permitted adversary there must be a simulator such that an environment cannot distinguish an execution of the protocol from interaction with the ideal service and simulator, up to the claimed advantage. The environment can run other protocols, supply correlated inputs and act on the outputs. A perfectly private computation of an overly revealing function can meet that definition.

Write two specifications. The first says what the market reveals, to whom, at what time and under which failures. The second says how much a coalition can infer **from those allowed observations**. Evaluate the second on the ideal market before building the first.

### Closest precedents

* [P2DEX, Theorem 1](https://eprint.iacr.org/2021/283.pdf#page=19) gives a generalized UC exchange construction with at most n−1 statically corrupt servers, in a model with contracts, clock, identifiable computation, signatures, threshold signing and bulletin boards. [Figures 4–5](https://eprint.iacr.org/2021/283.pdf#page=15) expose source and destination ledgers and keys and the source amount at enrollment, then exchange outputs at opening. Target demands need not be disclosed at order entry. A dishonest majority can cause failure. Compensation is part of the design.
* [Eagle, Figure 2](https://eprint.iacr.org/2022/1435.pdf#page=16) combines private numerical inputs with confidential token balances. Read the output and abort lines carefully. The printed service gives the simulator the output vector before a possible abort. [Theorem 2](https://eprint.iacr.org/2022/1435.pdf#page=20) allows static corruption of up to n−1 computing servers and a minority of the separate ledger committee in the stated hybrid model. A continuing shared state is discussed in §3.2. Neither result automatically gives an owner-only release protocol.
* [RatelSwap, §4.3](https://eprint.iacr.org/2023/1909.pdf#page=9) is an engineered MPC AMM precedent. Its specified public information includes the unordered asset pair per trade and a batch mean of successful prices. A trader knows its own result. The leakage specification is useful independently of whether one can prove a particular UC realization.
* [Chiang, David, Gama and Lebeda](https://doi.org/10.4230/LIPIcs.AFT.2023.11) investigate what cooperating traders can infer from their private, correlated results even with a trusted curator. [Angeris, Evans and Chitra](https://angeris.github.io/papers/cfmm-privacy.pdf) study inference from CFMM queries and trade order. [Arote, Saiz and Kiffer](https://arxiv.org/abs/2610.12535) compare disclosure across the lifecycle of 22 matching families.

### What our old implementations actually checked

| Local source and revision | Reusable result | What crosses the boundary |
|---|---|---|
| Breadstuffs `93f2893d8`, `circuit-prove/src/dark_amm_private.rs`, `dreggnet-market/src/dark_amm_collective.rs` | Lean-emitted exact-product transition, hiding proof, encrypted candidate and separate collective decision. Old and new state digests chain. | The public inputs include k. The producer and same-opening issuers see the private witness. A hosted state change does not by itself pay a trader. |
| Breadstuffs, `dreggnet-market/src/dark_pool_offering.rs` | A working seated game sale, with an executor and journal. | Fixed initial reserves 2,520 and 11, one relic per sale. From the sale count m, y = 11 − m and x = 27,720 / y. No encrypted arithmetic can hide those values under this rule. |
| Breadstuffs, `fhegg-fhe/src/mpc.rs`, `mpc_crossing` | The later implementation computes secret bucket minima and a balanced oblivious argmax, preferring the lower tick. | The result includes price and volume. Earlier last-demand-above-supply snapshots can miss a larger fill. |
| Dark Egg `8af679e`, `experiments/settlement-model/tests/residual_inheritance.rs` | Explicit negative cases for a forged market result, short payment and omission. | One test changes an admitted limit, settles all four positions and conserves everything at the wrong price. Local payout checks alone cannot authenticate the book. |
| MiniDregg `3cfc12070`, `Kernel/CertifiedClearing.lean`, `world/market/UniformProRata.obend` | At-price certificates, seat safety, deterministic marginal allocation. | The solver or prepared world sees quantities. An at-price bound alone does not select a globally optimal tick. |
| Obend `d71edbbb`, `lean/Obend/Crypto/DarkBazaar.lean`, `crates/obend-crypto-exec/src/pikkufold.rs` | Threshold aggregate and per-order constraints. | The masked path still passes clear orders and transfers. The private proof producer sees openings. Aggregates do not identify the order vector. |
| [Workshop crossing](../../dsig-v2/crates/dsig-dark-coord/src/dark_fba.rs) and [Bushel](../../panzk/crates/panzk-zkvm/src/dark_batch.rs) | Owner-specific padded fill words and a verified batch. | Today price and volume open, and the Bushel settlement adapter reveals each settled order and its balance effects. |
| [Solana pair](fi-private-exchange.md) and [S03 pair](p3-rfq.md) | Local signed pair-only authorization on the installed Solana binaries, and a separate funded local EVM execution with four exits. | Counterparties know both terms. The Solana harness uses synthetic initial notes. The EVM driver provisions both sides and sees the agreement. Deposits and exits are revealing. Neither implements a no-viewer matching service. |

## Two tests of the ideal market

**Trader learns the pool.** In the old exact, fee-free rule, let x and y be pre-trade reserves, a the input and b the output. Then xy = (x+a)(y−b) = k. A trader knowing a, b and k solves x(x+a) = ka/b, strictly increasing for positive x. Even with secret k, two consecutive trades (a,b), (c,d) in that direction with no intervening change give

    y = b(x+a)/a
    y−b = d(x+a+c)/c
    x = ad(a+c)/(bc−ad).

The repository test at `dark_amm_private.rs:496,615` supplies (50,300) and (150,300), recovering (100,900). Integer rounding or fees change the equations. Even with rounding, three exact read-only queries to one unchanged fee-free pool, floor(y·a/(x+a)), with 100→100, 300→200 and 158→137 identify (300,400). The first two impose x+100 ≤ y < 1.01x+101 and 2x/3+200 ≤ y < 0.67x+201, leaving only 26 positive integer pairs. No artificial upper cap is needed.

For the repeatable positive ten-bit domain of the exact rule, group ordered reserve pairs by product. A group of size n has n(n−1)/2 possible positive X-in transitions. Of 259,235 products admitting such a transition, 151,449 admit exactly one. Those account for 4.18% of the 3,621,695 transitions. These are different counting measures and neither is an empirical trading distribution. The raw descriptor permits eleven bits for post-X, while a repeatable next receipt needs ten.

**Trader learns another trader exists.** Compare adjacent books differing by one eligible seller. Give a corrupt buyer the only bid. Without other liquidity and without fabricating assets, the probability of a fill in the empty-seller world is zero. If the same buyer gets a fill with probability p in the other world, differential privacy of that observation requires p ≤ exp(ε)·0 + δ. A guaranteed fill requires δ ≥ 1. Encrypting the fill, randomizing the order of submissions, and suppressing public volume leave the buyer's test intact. Real cover liquidity can change the comparison, but examine depletion and the cover supplier's own observations. A relabelable minimum number of addresses is insufficient.

## A candidate market

I would begin with **a batch of funded limit curves whose owners can leave after admission**. No public exact reserve quote, order-by-order price impact or indefinitely held collective reserve key. Each liquidity provider signs a policy for one batch and receives spendable change. Another epoch needs another authorization or an explicit bounded delegation.

A useful source of curves is [function-maximizing market making](https://arxiv.org/abs/2307.02074). Here is a discrete, conservative variant for an idealized two-asset, zero-fee batch. At increasing positive price ticks, a lot exchanges Q units of base for P of quote, with Q constant. An LP puts up x and y units. A signed z sells z lots when positive and buys when negative. Define T = Px − Qy.

    Δk = (x−zQ)(y+zP) − xy = z(T−zPQ).
    z_cap(P) = sign(T) · min(C, floor(|T| / (2PQ))).

C is the owner's fixed maximum number of lots. Any integer partial fill between 0 and this cap leaves both reserves positive for positive initial reserves and has Δk ≥ 0. The rule rounds toward zero from the continuous maximizer. It need not maximize integer profit. With x=100, y=300, P=4, Q=1 and C≥12 the LP offers 12 lots. A fill of 7 leaves (93,328), increasing the product by 504. Neither k nor a reserve ratio needs to be a public input. This is a policy for self-owned liquidity. It does not create a fungible pooled LP share or guarantee a competitive price.

Because T/(2PQ) = x/(2Q) − y/(2P), each LP's signed supply is nondecreasing in P. Truncation and fixed caps preserve monotonicity. Therefore aggregate supply S is nondecreasing and demand D nonincreasing, including ordinary limit orders. This is the important compiler opportunity.

* The [existing Lean certificate](../../dsig-v2/lean/Dsig/DarkCoord/DarkMechanismAndOpt.lean#L990) checks at most five tick positions for a positive-volume lowest-maximizer decision. [The book proof](../../dsig-v2/lean/Dsig/DarkCoord/FbaBatchSound.lean#L1413) connects a particular batch specification to it. Neither theorem currently authenticates these new LP curves.
* A second characterization is especially simple. At candidate p require min(S(p),D(p)) = V. Supply one cut c such that S(c) ≤ V and D(c+1) ≤ V, using zero sentinels just outside the grid. Also require p is the first tick or S(p−1) < V. Left of the cut supply bounds all volume, right of it demand does, and every earlier price has strictly less supply. Conversely take c to be the last tick with D(c)>V, or the left sentinel. This proves the price decision given monotonicity. Handle zero volume with a separate no-trade branch.
* Use division inequalities to check each requested capped value, with explicit saturation and integer bounds. If the ticks themselves are private, openings, memory locations and circuit paths must leave them private too. A constant number of tick evaluations still requires proving the aggregate at those ticks over the entire admitted book. It says nothing about which eligible order wins.
* Fill exactly V whole lots on each side. Specify price priority for ordinary orders and an explicit priority for LP liquidity, then a committed tie rule within priority classes. Prove the deterministic allocation using prefix totals or boundary ranks. The choice of who controls tie order and its manipulation cost remains a design decision. The [current payout model](order-lock.md) is a useful conservation and expiry reference.

I checked the arithmetic separately from the existing Lean result. Over x,y in 1…32, Q in 1…8, C in {1,3,32} and P in 1…30, the 737,280 policy evaluations were monotone and all 1,707,639 integer partial fills including zero preserved positivity and product. I also enumerated every six-position nondecreasing supply and nonincreasing demand vector with quantities 0…5. For all 213,444 pairs, trying every candidate volume and tick plus the no-trade sentinel gave exactly the same answer as a scan. For V=0 the cut must still rule out positive volume, and only the no-trade sentinel is legal. These are finite cross-checks, not protocol or cryptographic proofs.

### Which computation can disappear?

The LP can commit to a finite monotone envelope and prove its bounds once when locking inventory. The matching committee can take that envelope as an input without taking custody of the underlying reserves. A wallet can also choose to submit its own arbitrary conservative staircase. If the product promise matters, prove the curve's relationship to authenticated inventory at admission. Otherwise the protocol promises exactly the submitted limits. A sufficiently precise curve can identify its source reserves, so no single matching server should receive a clear copy.

The clearer's *search* may be replaceable. Its access pattern is still sensitive. A binary search over public memory leaks the hidden crossing through accessed indices. A fixed traversal may cost less than oblivious lookups for a small grid. Prove a compact certificate against commitments while evaluating candidate finders under the same disclosure model. Do not assume a single prover can receive the certificate witness in clear.

## The functionality we would ask a proof to realize

1. **Fund and admit.** Commit to the epoch, positive price grid, lot size, fixed capacity, arithmetic widths, priority rule, close height, abort height, release policy and chain domain before orders arrive. A wallet proves that the same private policy and funded notes underlie the reservation, the sealed row and the recovery destination. Authorize only that epoch. No public debit amount. Give an authenticated inclusion receipt before calling an order admitted. Define late and censored orders separately.
2. **Freeze.** A finalized ordered root fixes all admitted slots including committed padding. Neither a matcher nor a retry may drop an unprofitable row. Equivocation and inclusion failure must yield an enforceable recovery action. Every attempt to re-clear a frozen root uses the same tie randomness and same economic decision.
3. **Compute.** Evaluate the curves privately. Prove the complete frozen input, price, allocation, asset-wise conservation with no wraparound, output commitments and correct owner encryption in one linked relation. A proof of the wrong book, a valid allocation paired with a different output vector, and a correct root without available ciphertexts must all fail. One trusted prover reading the book would violate the desired threat model.
4. **Commit or expire.** Settlement consumes the batch once and makes all output slots available together. An expired, unsettled batch permits individual owner-fixed refunds. Use the same reservation spend key for either outcome, so a recovery fork cannot also settle. Refunds must not depend on an absent committee producing an abort certificate. Accepted settlement must not require all traders to return.
5. **Specify who learns first.** Before irreversible acceptance, a corrupt trader may read its own encrypted allocation in the submission queue and help censor it. For a stronger service, publish available encrypted outputs first, followed by conditional key release to owners after finality. This requires a surviving release mechanism or a separately justified timed-release assumption. If all release holders can vanish, a public ciphertext without its key is not a spendable payout. The alternative makes owner packets self-sufficient before submission and explicitly permits early preview in the ideal service. These are different claims.
6. **Budget disclosures.** A first, deliberately weaker profile reveals the market pair and epoch schedule. A private-pair profile requires multiple instruments sharing the same funding paths, fixed-size traffic, common verification keys and indistinguishable storage and withdrawal accesses. Keep price, volume, accepted sides and per-slot status out of public outputs. Give each user its own exact notes, receipt and necessary execution information. Specify network metadata, abort timing, submitter linkage, gas and later exits separately. A public fallback must never silently reveal the book.

For a first proof target, model fixed operators and static active corruptions, for example one of four, explicit authenticated channels, a ledger with shared finality and deadline semantics, available data and a stated post-cutoff synchrony bound. Require robust completion under those assumptions or state precisely which aborts remain. A separate safety target can ask whether a fully corrupt committee can steal or mint even after confidentiality fails. Adaptive compromise, proactive key rotation, setup, simulated proofs, adversarial concurrency and a ledger realization for each chain are further obligations. The chosen numbers establish no threshold protocol by themselves.

## Decision before any implementation

| Design | What a trader learns | Who must still respond | Principal residual risk |
|---|---|---|---|
| Bilateral private quote | Agreed assets, size, price and counterparty | Both parties authorize the pair, then a submitter suffices if authorizations and evidence remain usable | No anonymous discovery and no best-price claim |
| Crossing at an independent reference price | Price and own fill | An authenticated reference source plus clearing and delivery | Oracle manipulation, stale prices and thin-market inference |
| Endogenous auction with capped LP curves | Own fill and, ordinarily, its price | Admission, hidden clearing, available delivery and any conditional release mechanism | Manipulating the decision or probing rivals through one's own outcomes |

Start with the reference-price market as a control. It isolates the cost of private admission, allocation, settlement and recovery. Compare it to the endogenous auction before deciding how much price discovery is worth. A fully hidden market pair is a separate requirement in all three designs.

Compare an externally priced crossing, a sealed auction with the LP policy above, and the existing bilateral pair against exactly the same observation tests. Use a thin market, a monopolist LP, coordinated accounts bracketing a limit, a user who repeatedly opts out after seeing a provisional result, and an untrusted server that disappears at every handoff. Record who can distinguish the neighboring books, what capital is stranded, and who can recover from their own retained state. If the market fails there, a faster proof cannot repair the promise.
