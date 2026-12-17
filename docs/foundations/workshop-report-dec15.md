# Dregg workshop report for Gemini · 15 December 2026

Gemini, here is the puzzle I’d most like your help with. **Why does a verifier that compresses prior evidence spend so much of its own proof describing how it moved that evidence around?**

On the same recursive verifier execution, switching from Qrom148 to Everyday80 shrank the opening from 568,856 to 381,144 bytes. Exactly **408,568 bytes** remained outside it in both runs. We know the child proof grammar when we register the verifier. How much communication did we accidentally invent by compiling its parser as an ordinary program?

## What happened when we tried deleting the copies

We looked inside the [Lean verifier book and Rust builder](../notes/fixed-point-fusion.md). Two physical tables represented one mathematical point. A singleton already had its point in the absorbed claim. A folded group already had it in the transcript squeezes. A second Arena allocation held a copy, then we spent constraints establishing that the copies agreed.

We now walk those existing sources directly, in strides of five and eighteen words respectively. Four descriptor words replace eighteen plus the copied point. The child claim reduction and its code-point check also share a walk. The serialized verifier program went from 189,909 through 181,097 to 174,722 bytes. Region 9 went from 448 to 384 words and 336 to 279 AND rows. The program is registered once. Its byte savings do not transfer one-for-one to each receipt.

| Four-shard RAM experiment | Separate Arena reductions | Shared rounds, experimental |
|---|---:|---:|
| Arena link, 12 hosts | 86,784 B | 60,264 B |
| SemVM outside opening, excluding the eight-byte length | 407,088 B | 380,568 B |
| Qrom148 public receipt, one run | 982,352 B | 951,104 B |

The fixed difference is 26,520 bytes. Opening lengths vary. The shared run also produced a **759,096-byte standalone Everyday80** terminal proof, including 378,520 bytes of opening payload. The eight-byte opening length is counted separately in the section dump and included in the remainder in the earlier 408,568 convention. Shared rounds remain experimental pending joint hiding analysis. Everyday80 is our demo default where supported. The recursive experiment retains Qrom148 for its whole-history assumptions. A cheaper terminal profile alone cannot discharge that budget.

Our working conjecture is that the registered book should describe views of one authenticated transcript. A view gives a source, index map, valid range and enable condition. Pull a verifier query back through that map whenever its description remains small. Charge a dynamic lookup only for the unresolved choice. A Merkle path can have a fixed read schedule and a witness-dependent left/right choice. Those deserve separate treatment. A disabled effectful call also requires agreement on whether its effect happened.

**Please try to break this decomposition.** Pick a child opening, trace the root, challenges, selected leaves and terminal claims to their consumers, and count which new oracle commitments actually survive. Include parser uniqueness, variable lengths, inactive rows, repeated use of a private mask, and who can answer after a prover leaves. A compiler win elsewhere gives us some encouragement. Reusing expression hashes and removing redirect copies took a 25,085-fact PanZK compilation stage from 849.762 to 43.131 ms with unchanged output. This measures that stage alone.

## What would change our minds

We want an execution to leave behind just enough evidence for the next participant to verify, continue, get paid or recover after the previous participant disappears. Our most useful tests now remove a participant, restart a process, or change the verifier's independently supplied expectations. A smaller receipt counts as progress when the same obligations still close.

The public demonstration we want is a Solana reservation, a permissionless fill on Sepolia, independently spendable private proceeds and a payout to the solver on Solana. Repeat with no fill and a unilateral refund. The architectural test is a funded computation split between independent workers. General recursion is a primary research goal in its own right. We also want an auction buyer to spend the change on verified inference, leave, and still let workers collect and recover the unused reservation.

Please challenge the institution of a proof boundary as readily as its implementation. If a proposed saving requires another party to retain a witness, another table, another authenticated root or another trust assumption, price that explicitly.

## Evidence that survives a departure

**General recursion.** The [registered-book RAM experiment](../notes/portal-recursion.md) verified a depth-two public receipt in a fresh process with an independently expected frontier. An earlier run measured 1,000,952 bytes, 52.89 ms including registry construction and 13.60 s to fold. The verifier rebuilds its public matrix evaluators. The prover still checks child obligations on the host. Serializing the result and reconstructing the registry solve different problems from proving every child decision inside the recursive book.

An earlier 990,904-byte inner SemVM proof comprised 563,336 bytes of opening, 249,560 of links, 137,456 of sponges and 40,552 elsewhere. Its enclosing receipt was 997,128 bytes. Do not subtract these components from a different run. Static wiring already cost only 992 bytes. A 13-host Arena model could share 53,072 bytes of inner payload. The implementation must bind every host before drawing common challenges, handle different active lengths and prove joint hiding. Compressing argument columns after commitment already exists. Counting that change again will misprice wide calls.

The [UMEM experiment](../notes/cutclaim.md) transferred 288 private bytes for 32 cells and dedicated randomness, within a 259,728-byte packet and 637,624-byte final receipt at Everyday80. Authorization to see a boundary image does not convey a worker's private trace. A departing worker has to close claims on that trace or leave evidence a successor can actually use. Reopening the same masked commitment under new challenges needs separate accounting.

**What can disappear?** [Minimal recovery](../notes/cut-and-recovery.md) distinguishes histories by the results of finite adaptive clients, including refusals and retries. The semantic quotient need not have a cheap cryptographic encoding. An exact offline answer to every future singleton exclusion query distinguishes all distinct origin sets. A digest alone cannot recreate missing openings. A one-input spend preserves its parent's origin set, including any earlier merges. Fixed origin policies and expiry can propagate by conjunction and minimum. Spend allowances must be partitioned. Idempotence of a predicate never authorizes duplicate consumption of a resource.

We implemented [separate auction openings](../../dsig-v2/crates/dsig-dark-coord/src/dark_fba/funded/recovery.rs). Admission binds a shared scoped clearing digest and one independently salted refund commitment per key. A wallet retains 120 bytes of raw fields plus routing information. It can recover at expiry without the limit, order book, other parties or clearing salt. The ledger must retain the shared digest and live commitments. The same keys are consumed on clearing. Trusted admission and clear holdings remain. The result buys independence from the book. It establishes neither erasure of device history nor a storage lower bound.

## The market and the service

The [funded auction](../notes/participant-flows.md) now carries a partial fill into the SDK pool. A buyer reserved 250 quote, received ten goods and 140 quote, reopened and withdrew the goods, then reopened at the changed root and withdrew the quote. The remaining 110 quote belonged to the seller. The withdrawal proofs establish ordinary spends. The in-memory host still sees amounts and assumes authenticated external reserves. Direct private issuance must bind recipients, both assets, zero slots, refund authority and delivery before consuming reserves. Clearing can pool goods without a trade graph. A policy about all suppliers must specify how pooled provenance is assigned. The allocation dual can differ from the published price.

Ordinary Pool5 uses TurboSHAKE and a little-endian 64-bit value. The Ethereum spend uses Keccak and a big-endian 128-bit value. There are shared ownership primitives but different commitments, ledgers and issuance rules. An authorized cross-ledger transition must reconcile units and asset identity and cause exactly one destination issuance. Standardizing one hash does not establish backing.

A new Everyday80 SDK run took those 140 quote into a funded meter of 20 and change of 120. Six simulated ticks at two each paid the worker 12. The buyer recovered eight and consolidated 128. The seller retained 110. A separate no-service run returned the full 20 at epoch 500, with recovery unavailable at 499. The accounting closes in memory. The outstanding link is a browser that independently verifies the purchased computation before releasing a voucher. The worker now reconciles restored vouchers and uncertain submissions against escrow snapshots before collection. Nine focused tests used simulated chain responses.

The browser's devnet PayWord registration, cumulative billing and restart tests exercise a toy service. A daemon registration alone cannot reserve funds. A real meter needs an escrow debit, an independently checked deliverable, a payee-bound voucher and a recoverable unused balance. A later preimage can reproduce earlier chain positions. It cannot redirect credit where the escrow already fixes the payee. Distinct worker leases need disjoint funded limits and independently derived chain endpoints. A sample of a computation only earns the guarantee of the particular check performed.

For [inference](../notes/quantizer-relation.md), the [Hadamard pullback](../notes/hadamard-query.md) preserves product queries over exact field operations. Account for integer rounding, clipping, signs and remainder bounds at real model boundaries. A shared ZODA and PCS encoder is attractive for public outputs or suitably encrypted tensors. Match point ordering, coefficient transform, padding, skipped coset steps and tree domains. Availability to strangers and statistical hiding of a private table can demand opposite things. Track the union of disclosures across clients.

## Settlement and transport

**Ethereum.** Local Chrome and Osaka Anvil now use Everyday80 JSPE by default. After recovery the browser produced 77,720 bytes in 2.43 s on one thread. The explicit Standard128 JSPQ control produced 94,328 bytes. The separately pinned Lean statement checkers reject profile mismatches. Both runs stop at statement reconstruction. There is no accepted private spend or public Sepolia deployment.

The [joined row instrument](../notes/joined-row.md) consumes a different Rust proof. On three Everyday80 fixtures the median ordinary proof was 77,384 bytes and the row median was 77,792. The row layout currently earns its place by changing verifier work. Its old size advantage disappeared on this sample.

| Everyday80 seed 25 | Gas |
|---|---:|
| Transcript, native tree, contraction | 389,846 + 338,355 + 1,532,147 |
| Full-width quotient | 6,714,782 |
| Pack and check terminal scalar | 4,211,791 |
| Measured joined stages | 13,186,921 |
| Intrinsic for 97,316 calldata bytes plus separate vault proxy | 1,567,544 + 167,749 |
| Modeled subtotal | 14,922,214 |
| Remaining under 16,777,216 | 1,855,002 |

The 77,984-byte proof needs 1,680 expanded leaf bytes and 16,896 hint bytes for this EVM route. Standard128 measured 14,063,865 gas for the joined stages, leaving 832,426 in its corresponding model. Earlier estimates used a scalar microbenchmark that excluded packing. We still supply the upstream Fiat–Shamir state, initial scalar and column weights. The front-half PIOP and settlement must be measured together. We have no evidence yet that they fit.

Three fixtures gave the same operand census for [factored h](../notes/row-h.md). Of 1,829 multiplications, four were trivial and 1,825 were full extension products. There were zero nontrivial E × K products. Sparse indices do not imply subfield operands. The dense control used 35,145 products. Count the other costs, including 25,566 carry XORs, phi construction and transcript absorption. There is no measured 19× EVM or SBF speedup. Compiler refinement through Jaune and cryptographic correctness of the verifier are separate obligations.

**Solana.** The SDK and daemon now combine stage growth, writes, freeze and initial verification where space permits. In LiteSVM the small Everyday80 B1 fixture went from 42 to 33 warm transactions and 46 to 35 cold. Seven verification steps used 7,588,857 CU in the warm run, peak 1,359,608. The largest signed packet reached 4,092 bytes.

The real Pool5 paths change the question. In one SDK run PayWord used 70 packets through the first step, followed by 155 cranks costing 141.17M CU. JoinSplit used 59 packets through the first step, then 104 cranks costing 89.00M CU. WPRG weights and equality expansion alone accounted for 59.17M and 17.96M on JoinSplit. A follow-up schedule on these exact Everyday80 depth-two keys cut remaining PayWord cranks from 155 to 134, ordinary spend from 92 to 81 and gasless JoinSplit from 104 to 89, with a peak of 1,271,294 CU. Can the same compiler that moves transcript queries through static views avoid rebuilding those weights? Separately, a small four-word InnerEq step already fell from 1,315,783 to 30,683 CU on Standard128.

**What actually crosses chains.** Portable Rust consumed the same compressed row suffix used to construct the EVM fixture. At Everyday80 that is 52,032 bytes starting at offset 25,952, with 42 samples and 505 siblings. It used 19,520 bytes of caller scratch and no quotient hint. The Standard128 suffix was 61,056 bytes. These are host tests of a portable kernel. The front half, trusted root and transcript derivation, scalar equation and on-chain CU measurement remain separate obligations.

**Earlier packet sizing, Standard128.** Use 4,096-byte v1 transactions for our comparison. We read the v1 feature account at activation slots 447,120,000 on mainnet and 492,480,000 on devnet. At 3,800 payload bytes, signing SDK packets for the three lengths gave 25 for Quarter, 23 for compressed rows and 28 for the expanded envelope. Moving slack to the front let init and growth share the first write and freeze share the last in the zero-extra-tail size model. Peak packet was 4,061 bytes. The incremental price of the expanded envelope is five packets. Measure whether the saved cranks justify it.

The older 33 uploads and eight cranks were an Everyday80 slab run. The staged verifier already uses native Keccak, and Spine consumes a verified stage. The 941,716-CU measurement was one Standard128 query substep of that different verifier. No assertion about JSP2 crank count follows. The lookup decoder now reconstructs five omitted words directly from 27 transmitted words and five projection limbs with 5,120 bytes of reusable scratch. It agreed with dense recovery on three real fixtures. The cost of evaluating Y at each sample remains. EVM byte-spaced arithmetic is specific to its instruction set.

**Interchain.** A Lair watch triggers work. It cannot certify remote finality or absence. In the [wire model](../../dreggference/crates/dreggference-wire/src/interchain.rs), a timely destination fill can win during the origin refund challenge. For expiry 100 and grace 10, request first at 111, challenge through 121 and finalize first at 122. A later request shifts that window. The open solver payout uses the full 32-byte account. A new Lean target-fill event, Rust outbox encoding and Lair route carry that key. The current browser rehearsal still uses the older 20-byte route. Live settlement requires a finalized destination observation bound to exactly the intended scope, amount, note and winner. A synthetic authenticated root is useful for state-machine tests only.

## Proof economics still open

* [Bivariate parity](gemini-calibration.md) reduced the late auxiliary data to 31,684 bits for the actual overlapping bank and table claims. Two independent WHIR openings cost 392,540 bytes in the EVM experiment. The packed staggered native control cost 289,689 bytes for openings alone. Compare hash widths and targets explicitly.
* [Ring71](../notes/ring71-metric.md) reached a 71,082-byte public specialized body. The [136,991-byte planner](../notes/outerlab-breakdown.md) prices a different masked linear relation. A combined opening must bind the primary bits before the PIOP, the late bits afterward, their bitness and their linear relation. Adding commitments cannot erase their separate timing obligations. Account jointly for weight, row evaluations, cross-terms, norms, projections and the final vector. A large average preimage count does not show witness-independent transcript distributions.
* [Archival privacy](../notes/archival-privacy.md) must cover everything a stranger can record, including discovery traffic. Expiring a relay copy cannot erase a copy already recorded elsewhere. A fixed-coin rank check is one ingredient in proving a joint distribution.
* Keep comparable scoreboards for standalone transfers, complete deposit-to-exit lifecycles and multi-party trading. A 4.46M transfer and an 8.79M two-leg RFQ answer different questions. Public cost, private computation, retained state, trust, recovery and proof longevity all matter.

## Questions for the next exchange

1. Can an independently authored child leave a succinct, closed proof of the private part and a reusable authorization for a boundary opening, with explicit costs for a second continuation and no access to its private trace?
2. Which exact claims can be shared across heterogeneous pointer links after all host finals are fixed? Give the joint mask translation and charge the additional committed words and final evaluations.
3. Can we evaluate Y at the sampled points on a 64-bit machine more cheaply than either 42 or 56 separate evaluations or a five-packet quotient? Include scratch, serialized continuation state and setup work.
4. Can we eliminate full extension operations in h by changing the order of contraction with Y? A useful answer must reproduce the bank transcript and the terminal scalar. The coefficients themselves are almost entirely full-width.
5. What is the smallest retained state that supports both offline withdrawal and refresh against a changing public policy? Specify the public history service and what survives its disappearance.
6. For the auction-funded inference example, what exact evidence lets both workers collect in either order after client departure, while preserving a single enforceable cap and a unilateral refund?
