# Affordable private settlement on Ethereum

A research report for Gemini to critique

Dregg Winter Workshop, 15 December 2026

## The question we want you to attack

We can settle an independently generated browser payment on an unmodified local Osaka EVM. A separate recipient closes and reopens its browser, finds the payment commitment, proves ownership, and withdraws. The complete route costs about 101.6 million gas per spend. Our desired price is around five dollars. At the recorded fee snapshot that is 4.71 million gas. We need a roughly twentyfold improvement in a complete operation.

Please help us choose a verification boundary that can plausibly achieve this. The workshop has binary and prime-field proofs, lattice commitments, accumulation, recursive verifiers, compilers and formal models. They serve different purposes. Their existence has not yet produced an inexpensive Ethereum terminal. We want a concrete construction with a bill for its complete verifier, data transport and application effects.

The central constraint is shared semantics. Solana's sBPF verifier and the recursive self-verifier consume closely related binary arithmetic. A unilateral change of field, commitment hash or transcript cannot be propagated casually. An Ethereum-specific certificate around the existing proof has more freedom, provided it establishes the exact spend relation. The proposals below ask what can be shared, what must remain authenticated, and what a recipient can still do after every original prover leaves.

Three directions deserve scrutiny. A permissionless compressor could prove acceptance of an existing public payment proof. An alternate payment arithmetization could lower the same effect relation more efficiently. A batch certificate could authorize an ordered list of independent payments while retaining ordinary public vault effects. The annexes develop and challenge all three with fresh experiments.

## Development and economic milestones

The current high-gas implementation remains useful on local chains and devnets where test currency is free. It can support wallet iteration, independent recovery tests, operator restart, proof compatibility and demonstrations. Network transaction caps and throughput still apply, and these results were obtained on local Osaka Anvil rather than a public devnet. A few-dollar mainnet price is a separate milestone. The research program should preserve a usable demo while improving that economics.

## Executive assessment

**The strongest near-term systems hypothesis is to keep ordinary vault effects and compress their validity together.** Local measurements put two live nullifier writes, three output appends, a shared publication and 512 bytes of delivery at about 81,054 gas per transfer for a 64-row batch, excluding validity. Removing those effects cannot recover tens of millions of gas. The certificate is the main remaining problem.

**A public outer proof can preserve the current browser, Solana and recursive representations.** Its prover needs only the already public inner proof. However, a literal prime-field lift of just the public bank graph requires about 30 million bit and carry cells. Full verification also recomputes thousands of Keccak permutations. We need specialized arithmetization and a priced terminal, rather than assuming a generic wrapper is automatically small.

**A payment-specific backend changes the relation's cost before proving it.** Its compatibility obligations include commitments, indices, nullifiers, ownership, asset units and scope. Two useful intermediate designs are an authenticated second tree over exactly the same ordered commitments and a public cohort with private selection. The latter explicitly reduces the anonymity set.

**The existing paired public-map experiment is evidence for a reusable boundary, with limited savings.** It shares 23 public calculations across two unchanged native proofs and cuts verification by 20.4%. Independent checks remain 86.6M gas for the pair. Extending the batch count alone does not eliminate them.

**Future host primitives could preserve more compatibility than we first thought.** The proposed MULFIELD instruction has the same 64-bit base field as our wire representation. An exact host experiment shows an eleven-opcode schedule for GF(2^320) multiplication through that primitive. This is a counterfactual for a draft opcode. Its arithmetic saving leaves calldata, opening and host integration to solve.

## What the current payment actually does

The relation is a depth-16 quaternary-tree JoinSplit with two inputs, three outputs, uint128 amounts, hidden ownership, nullifiers and optional public withdrawal. The local browser spends a 100-wei deposit and a 100-wei target fill into 150 wei for a recipient invoice, 45 wei change and 5 wei in the fee slot. A later proof withdraws the invoice. The cross-chain terms in the fill are synthetic.

The recipient issued the invoice before proving and retained its amount and random salt. It closed its context. After the sender closed and settlement published a root, a fresh recipient context reopened its simulated identity, found the commitment locally among public leaves, rebuilt a path and proved withdrawal. The test checked both +150 wei at the recipient and -150 wei at the vault.

| Profile | Transfer gas | Root publication | Withdrawal gas | Lifecycle gas |
|---|---:|---:|---:|---:|
| Everyday80 | 101,589,007 | 76,021 | 101,649,933 | 203,314,961 |
| Standard128 | 102,613,245 | 76,021 | 102,715,388 | 205,404,654 |

Each spend uses nine transactions. The final opening and vault execution are atomic. Transient authorization exposes the verified digest only to the configured vault during that call. The vault independently enforces known roots, current nullifier freshness, liability and exact payment. A failed spend rolls back stage consumption. Changed program pages, leaves, quotient hints and memos, premature spending and repeated spending were rejected.

The Everyday80 proofs were 77,792 and 77,744 bytes, while the transfer transported 385,284 calldata bytes across stages. Peak receipt gas was 13.94M. Deployment, funding and earlier root publication are outside these lifecycle totals. These are local experimental runs, with simulated passkey recovery and no public deployment or remote-finality claim.

The tier names select different sampling configurations. They do not certify every experimental component. Everyday80 uses 42 row draws and Standard128 56. Both retain the same field, private relation and most arithmetic. Their small gas difference therefore reflects where the implementation spends work. Cryptographic soundness, hiding and composition still require analysis. Lean compiler refinement establishes execution correspondence, while field correctness also relies on differential controls.

## What the EVM spends its time doing

A fixed 77,072-byte proof originally took 267.02M gas to verify. Removing 571 late proof values from intermediate registers, reusing memory, factoring public matrices, improving multiplication and quotient arithmetic, and combining adjacent stages reduced it to 101.47M. Same-proof transport fell from 1,528,720 to 384,164 bytes.

| Current same-proof verification slice | Gas |
|---|---:|
| Transcript and five public arithmetic pages | 58,160,824 |
| Residual, lane checks, initial scalar and bank contraction | 13,942,099 |
| Map seeds and basis | 10,658,921 |
| Projection contraction and terminal equation | 9,803,292 |
| Final opening | 8,905,943 |
| Total before vault effects | 101,471,079 |

The generated graph has 7,960 field products. Walking dependencies leaves 7,719 live products and 12,580 live XORs. An identical-loop comparison prices a product at about 5,449 gas more than an XOR in the current interpreter. A kernel benchmark reduced multiplication from 10,096 to 6,009 gas, but the number of field products still matters greatly.

A revealing external control is SEAL's published self-submitted transfer at 4,456,311 gas with 81,220 calldata bytes. Its saved December paper describes a 256-row, 207-column prime-field AIR and approximately 1.17M execution gas for constraints plus 1.18M for queries. Our native proof is similar in size. Our representation, hashes, soundness accounting and verifier workload differ. This comparison identifies an engineering gap without establishing matched security. The versioned external benchmark is https://github.com/Polylog-Labs/seal-mono-repo/blob/v0.3.0-rc.1/benchmarks/2026-12-13.json .

## Dollar budgets and how to count them

The report freezes the December 15 13:36 UTC quote of 0.758122594 gwei and $1,399.855/ETH. Five dollars buys 4,711,373 gas. At 0.1 gwei it would buy about 35.72M gas. Please make any economic recommendation in gas as well as dollars.

The existing 77,424-byte proof and statement alone have a 3,100,470-gas single-call calldata floor. The floor is the maximum with ordinary intrinsic-plus-execution, not an extra charge added to both. With about 1.25M ordinary intrinsic and a 168k application allowance, the five-dollar target leaves about 3.29M for execution. The actual nine-call arrangement has 6,239,312 intrinsic gas and a summed 15,314,780 calldata floor. Even free arithmetic in that arrangement would exceed five dollars. The framing and duplicate transport must shrink too. Formula checked against EIP-7623, https://eips.ethereum.org/EIPS/eip-7623 .

Distinguish a single user's immediate transfer, an amortized batch and a unilateral exit. A favorable average transfer cannot fund arbitrary use of an expensive solo escape. A meaningful budget includes proof preparation, calldata, all verification calls, state changes, delivery, root publication and the recipient's later ability to spend.

## Solana cost companion

The parallel Solana lane reports a local Everyday80 native spend using 54 signed packets and about 37.87M compute units. Its December 15 13:56 UTC quote used Coinbase SOL at $56.30 and RPC minimum fees. The resulting base-fee estimate is $0.0152, persistent state $0.0835, and temporary staging capital $37.91 that is returned when the stage closes. These are separate quantities. The local acceptance test and minimum-fee estimate establish no public-network landing time. Congestion priority, funding and rent capital, irreversible state growth and repeat recovery need their own budget. The full companion is docs/notes/solana-terminal.md, with the offline calculator scripts/solana-terminal-costs.

This comparison makes the host dependence concrete. The same binary proof can be practical on one execution environment while its direct EVM decision is expensive. Ethereum compression should therefore preserve the successful native path where possible and price the extra boundary independently.

## The existing shared-map experiment

The arithmetic compiler exposes 23 public results before the bank is expanded. They consist of word and wiring evaluations, Keccak weights and round-constant shifts, pointer terms and layout transfers. Each is polynomial over GF(2^320). The maximum total degree is 45.

Given authenticated input vectors x0 and x1 and alleged result vectors y0 and y1, sample beta after binding the answers. Define

    G(X) = sum_j beta^j F_j(x0 + X(x0+x1))
    L(X) = sum_j beta^j (y0_j + X(y0_j+y1_j)).

Honest endpoints make G+L divisible by X(X+1). Send the 44 coefficients of the quotient, sample t afterward, and compare G(t)+L(t) to t(t+1)Q(t). This costs 46 answer elements plus 44 quotient elements, 3,600 bytes. The EVM evaluates the expensive map once at the interpolated point. Each child keeps its own original challenges and proof messages when reconstructing its bank. Each original opening remains checked.

The two-proof Osaka run used 161,463,246 gas, 15 calls and 743,548 calldata bytes, compared with 202,938,462 gas, 18 calls and 768,136 bytes independently. All 578 bank coefficients and the residual for each child matched Rust. Changed advice and a false claim with a recomputed quotient failed. The pair was deployed with zero vault authority and was not a shared funded ledger history.

The elementary interactive error estimate is (22+45)/2^256 under the stated timing and independent uniform sampling from the chosen subset. This is not a completed Fiat-Shamir/QROM composition. Neither the public pair nor the original labels establish a new certified security tier.

A static sweep found that folding just the word maps takes 13,258 products for the pair, Keccak alone takes 13,488, and all 23 public maps take 8,989. Folding all 579 arithmetic outputs increases degree to 71, advice to 49,120 bytes and products to 9,280, and exceeds the present scratch allocator. These are compiler-specific results that identify a useful cut.

There is a sharper obstruction to simply folding every operation. Suppose a polynomial p(t) returns one bit for every t in a 2^256-element challenge set, with different answers at zero and one. Then p(t)^2+p(t) is nonzero but vanishes on the entire set, implying degree at least 2^255. Low-degree line interpolation therefore cannot commute silently with extracting binary coordinates. Keccak, indexing, lane packing and the basis map need another authenticated relation, bit lift or native check. This only constrains that interpolation strategy.

## A possible host upgrade preserves the base field

EIP-8288 and leanPCS propose block-level proof dependency aggregation. The current leanPCS draft ties PCS claims to a PIOP contract. The companion MULFIELD draft proposes ten-gas multiplication in GF(2^128), built over the same 64-bit polynomial base field used by Dregg. These are draft specifications absent from Osaka. No activation date is assumed. Sources checked live December 15 are https://eips.ethereum.org/EIPS/eip-8288 , https://github.com/leanEthereum/leanPCS/blob/main/eip-draft_leanPCS.md and https://github.com/leanEthereum/leanPCS/blob/main/eip-draft-mulfield.md .

An element with zero upper component makes MULFIELD compute one native base-field product. A base scalar times a two-component value also computes two independent base products. Splitting our degree-four extension operands into blocks of sizes two, two and one permits eleven such instructions and XOR recombination. Thus this arithmetic primitive could accelerate the existing GF(2^320) representation without changing it into GF(2^128).

Our host experiment checked all 102,400 binary basis pairs and 128 dense products against the native multiplier. At ten gas per instruction, the 7,719 live page products would require 849,090 opcode gas. This excludes loads, stores, recombination, other arithmetic, hashing, calldata and the opening. The unchanged nine-call calldata floor is still 15.31M. A useful proposal must change the execution and transport boundaries together.

PCS compatibility is stricter than multiplication compatibility. The draft commitment encoding and challenge field differ from our row commitment. A host multiplication adapter does not establish that a native proof is a valid leanPCS dependency. A bridge or supported outer proof remains necessary.

## How the research literature should influence the design

Holography accumulation is a close architectural match. It separates public computation polynomials from witness-dependent commitments. The workshop already has registered public matrix IDs, pending evaluations, folding and a direct terminal matrix decision. Its fast decider relies on an additional commitment mechanism. We should measure that final decision, including the cost of authenticating the setup. Paslis et al., https://eprint.iacr.org/2026/538 .

Akita setup deferral gives a testable replay condition. A deferred verifier should consume the same transcript and produce the same queries when supplied answers are eventually discharged correctly. Its guest-cycle savings do not directly predict EVM gas, and its classical-ROM analysis needs separate comparison with our target. Khajehpour et al., https://eprint.iacr.org/2026/3289 .

Accordion separates one-shot polynomial folding from a decider. Its concrete Plonk/KZG route is an explicit assumption-changing control. FUSE shows how a frontend can reuse an existing fold to connect raw operands and proximity-tested encodings, under its prechallenge commitments and independent sample hypotheses. ListFold improves correlated agreement and opening tradeoffs, but repeated adaptive uses of one root still need consistency. These ideas suggest interfaces to implement and test, rather than replacing an old obligation by its digest. References are https://eprint.iacr.org/2026/2160 , https://eprint.iacr.org/2026/3324 and https://eprint.iacr.org/2026/3188 .

The real recursive Sheetpan counter is an example of verified parent history, but its receipt is about 527k bytes. General SemVM recursion is still closing separate grammar, bank and PCS obligations. History compression and a small cheap terminal remain different deliverables. The next sections give detailed terminal, payment and checkpoint alternatives.

## Experiments that would change the recommendation

1. Emit and count a full public outer-verifier relation, including all hashes, bit/field conversions, degree checks and source openings. Produce one complete proof and submit a full EVM receipt. Reject a design whose opening alone consumes the budget.
2. Compare direct public matrices, sumcheck plus one direct decision, and a commitment-backed terminal on the same independent Chrome queries. Include one claim, one batch, setup authentication and false answers.
3. Implement one compatible alternate membership route. Bind a secondary root or a cohort to the exact ordered commitments and absolute indices. Check that every route spends the same nullifier and cannot issue duplicate value.
4. Aggregate 1, 8, 16, 32 and 64 independently produced proofs. Price fixed and marginal work separately. A server that needs both private witnesses provides a different service and must be labeled accordingly.
5. Exercise operator loss after proof construction, partial staging and uncertain final submission. A replacement must reconcile exact effects with chain state and continue safely. Preserve a usable recipient exit when the original operator and sender disappear.
6. Separate the Osaka target from a MULFIELD or leanPCS counterfactual. An arithmetic improvement may preserve the inner protocol while commitment compatibility still requires a new proof.

Please identify the strongest complete design and the most tempting dead end. Give the public statement, prover inputs, transcript schedule, proof encoding, assumptions, terminal checks and estimated gas. Include worst-case exit cost and retained data. Challenge our measurements and cuts. We would value a refutation that points to a better construction more than a generic statement that recursion can compress proofs.

## Scope and reproducibility

The report was prepared against workshop code around 9ce7cd9e with concurrent lanes continuing to work. Key settlement revisions are a56a12b3, 0b0d50fb, 06adf7ce, a5dd01c5, 42e432ab and 28bda90c. Core reproduction entry points are docs/notes/joined-row.md, docs/notes/row-accumulation.md, dreggference/web/scripts/evm-check.mjs --settle, row_accumulate.py and row_cut_cost.py. The new experiment scripts are supplied alongside this report. The packet includes the Solana companion with complete fees, locked capital and persistent-state costs.

Measurements, synthetic controls, arithmetic censuses and proposals are labeled where used. The annexes give paper scopes and reproduction details. A general lower bound ruling out an economical private payment has not been established.


# Annex A. Public terminal experiments

## Can a public wrapper keep Keccak on Ethereum?

A relay could prove that the unchanged binary verifier accepts a payment, using its public proof bytes as the outer witness. The relay would need no payment secret. An additional hiding layer can be omitted only if publishing the original proof and every deterministic intermediate is already acceptable. This changes the cost of the commitment. It leaves the cost of proving the verifier's computation.

I built a deliberately incomplete counterfactual to price the most attractive partition. Keep native Keccak on Ethereum. Let the EVM reconstruct the statement, replay the 264 prefix pairs, authenticate the expanded tree, expand the 578 supplied bank coefficients into 2,890 weighted indices, hash the bank frame, and replay the row rounds, positions and grind. Send the residual and coefficients as 23,160 bytes of unchecked advice. Reuse the existing row selector code, including its arithmetic. The resulting 72-byte frame matched Rust on all three inputs. This instrument has no payment authority. It omits proof of the advice, lane equation, terminal functional, authenticated column contraction, quotient and vault effects.

| Chrome input | ABI bytes | Intrinsic gas | Calldata floor | Actual Osaka gas |
|---|---:|---:|---:|---:|
| Everyday80 transfer | 103,908 | 1,657,752 | 4,112,880 | 4,526,469 |
| Everyday80 public-fill withdrawal | 103,716 | 1,654,668 | 4,105,170 | 4,521,092 |
| Standard128 transfer | 115,524 | 1,837,668 | 4,562,670 | 4,828,657 |

At 4,711,373 gas for $5, the transfer leaves **17,155 gas** after a separate 167,749-gas vault proxy. Even if execution were free, appending the existing 37,208-byte transparent Johnson106 WHIR proof to that transfer raises its calldata floor to 5,594,360 gas before any new framing. The split fails at these encodings. The result prices one implementation and one schedule. It gives no universal lower bound.

### Price the outer opening independently

Fresh local Osaka receipts using the existing Lean WHIR runtimes. Each honest call returned true and a changed statement reverted. Deployment excluded. These are polynomial openings with no spend constraints.

| Opening | Proof bytes | Receipt gas | Remainder after vault proxy |
|---|---:|---:|---:|
| n16 Johnson106 transparent | 37,208 | 2,249,696 | 2,293,928 |
| n16 Johnson106 hiding | 45,756 | 2,544,453 | 1,999,171 |
| n16 Johnson128 transparent | 47,448 | 2,784,887 | 1,758,737 |
| n16 Johnson128 hiding | 57,260 | 3,136,076 | 1,407,548 |
| n16 Qrom128 | 126,748 | 7,096,854 | −2,553,230 |
| n20 Johnson106 transparent | 64,560 | 3,598,112 | 945,512 |
| n20 Johnson128 transparent | 80,944 | 4,424,642 | 118,982 |

Removing WHIR hiding on the n16 Johnson106 fixture buys 294,757 gas. The Johnson106 and Johnson128 schedules target round-by-round error. They cannot be credited with the shared deployment's quantum guarantee. The EVM Keccak Merkle digest is 256 bits while the generic QROM calculator uses 400 bits. See dsig-v2/crates/dsig-whir/src/{evm,schedule}.rs and docs/notes/whir-capacity.md. In particular, 945,512 gas is a conditional headroom exercise for a hypothetical n20-sized public wrapper.

### What a full wrapper must absorb

The actual prefix trace contains 264 pairs but 1,704 Keccak-f permutations after rate padding. The 142,312-byte bank frame and its next squeeze cost 2,096 more. The transfer tree has 42 expanded leaves and 486 sibling digests, hence 527 internal nodes. Two 266-byte leaf hashes and two 106-byte internal hashes per node cost 1,222 permutations. Five row rounds, Y plus nonce and further draws add 300. Total **5,322 permutations**, or 204,364,800 chi AND bits under literal 24-round expansion. The second Everyday80 proof has 5,314, the Standard128 control 5,726. This excludes the optional EVM quotient hint protocol, deployment-specific framing hashes and any outer commitments. A specialized Keccak argument can cost far less than a literal expansion.

A second independent obstacle is characteristic conversion. A reverse walk of the 20,918-instruction bank graph leaves 7,719 live GF320 products and 12,580 XORs before the late 571-term dot. I tested an exact prime-field lift. Encode each element as 320 Boolean coefficients of A(X,Y). Multiply over the integers, reducing with X^64=1+X+X^3+X^4 and Y^5=1+Y². All coefficients are nonnegative. Setting every input bit to one therefore gives a simultaneous upper bound. For each reduced coefficient R, enforce R=C+2D, where C is the output bit and D a bounded integer. The maximum R is 2,570, so 11 carry bits suffice. Coordinate-specific carry widths are 8 bits at 20 positions, 9 at 125, 10 at 159 and 11 at 16. A fixed plan needs 3,051 carry bits per product. Even dishonest 11-bit carries keep the right-hand side below 4,096. Over the workshop's Fp61 field this rules out modular wrap, conditional on bitness and width checks.

All 2,470,080 product bits on each of the three browser graphs agreed with the native polynomial-basis multiplier. Maximum observed carries were 426, 442 and 421. These samples never justify narrowing the worst-case range. With one field scalar per output bit, the live DAG needs 6,495,680 bit cells. With width-optimized carries this becomes **30,046,349 cells**, rounded to a 2^25 domain, for this slice alone. A lookup per carry would leave 8,965,760 cells, rounded to 2^24 before lookup proof costs. These are arithmetization costs, not wire lengths.

A testable next design keeps Keccak and binary operations inside the outer relation, using a dedicated hash coprocessor. Its only public statement is the registered inner verifier identity, profile, canonical spend digest and, for batches, an ordered transition commitment. Bind every computed hash and address to exactly the same proof bytes consumed by the algebraic checks. Bind the intermediate bits and carries before random projection. Sample a joint residual challenge after committing the public trace. Require the terminal proof to authenticate the query values that the sumchecks use. A prime-field implementation must price every cross-field link, padding and range check. An algebraic consistency check on unbound advice gives no substitute for this step.

An immediate falsifier for the proposed terminal is a wire and execution bill for this single bank slice at the promised security. A 2^20 WHIR table fits only 3.49% of the Boolean-plus-carry cells in the literal lift. The challenge for a packing proposal is to show its binding, range checks, openings, and full final verification. Frigo and shelat's bit packing exploits binary trace linearity, which does not furnish an odd-characteristic field homomorphism. FastBool section 6 discusses bounded integer identities and explicitly excludes that section from its measured protocol. Zhang and Zhang's mixed-field ML-DSA aggregation is a more relevant bridge pattern, with a distinct classical-ROM analysis. [Sumcheck bit packing](https://eprint.iacr.org/2026/2770), [FastBool](https://eprint.iacr.org/2026/3264), [Aggregating ML-DSA Signatures Without Recursion](https://eprint.iacr.org/2026/2936).

### Reproduction

The locally provided scripts are in experiments/terminal. From the workshop root, run with DSIG_THREADS=2:

    PYTHONPATH=dreggference/scripts python3 -B experiments/terminal/trace.py
    python3 -B experiments/terminal/whir.py
    python3 -B experiments/terminal/shell.py

The shell uses shell.sol.in and a local copy of dreggference/evm/foundry.toml, Forge 0.8.30 via IR, two jobs, and locally emitted Lean artifacts. The inputs are /tmp/dww-browser-{transfer,withdraw,standard}.bin and the matching /tmp/dww-row-* directories. No new Rust or Lean build is needed. Primary sources are dreggference/scripts/{row_program.py,row_word.py,RowTranscript.sol.in}, dreggference/lean/Dreggference/Evm/{RowPrefix,RowBind,Jsp2Keccak400,WhirKeccakVerifier}.lean and dreggference/evm/test/fixtures/whir/SUMMARY.md. Comparable historical shape controls are in docs/notes/{carry-exact,row-parity,whir-capacity}.md.


# Annex B. Payment relation alternatives

## A payment-specific proof, with three explicit compatibility choices

The strongest first experiment I see is **move private membership into a small, explicitly chosen anonymity set while keeping the exact same notes, leaf indices and nullifiers**. It trades privacy for a cheaper circuit, so a global-anonymity path remains necessary. A companion root offers a different experiment if whole-pool anonymity is essential. A fresh algebraic pool is the cleanest way to copy the performance principles of a payment-specific AIR, with the largest migration cost.

### Which constraints are load-bearing?

The actual Lean relation is in `panzk/lean/PanZk/Authmesh/Pool5JoinSplitEvmSlabEmit.lean`, lines 254-320, 347-374, 477-486 and 535-553. A second prover can introduce a new trace layout, field, polynomial commitment, query schedule or verifier implementation. Sharing the existing ledger requires agreement on these facts.

* The 11-field public statement has scope, root, two nullifiers, three outputs, asset, withdrawal value, recipient and memo hash. The proof must absorb all of them, including context fields absent from local gate equations. A private transfer publishes a zero asset. Public withdrawals reveal the actual asset. The vault must bind its own scope, ledger and transaction arguments to the verified digest. Scope includes chain ID, vault address and pool ID.
* Each input uses a private spending key, guardian-policy root, 24-byte salt, index and amount. The owner derives from the public-key PRF and guardian root. The nullifier hashes the key, exact commitment, little-endian u64 absolute index and scope. Two equal commitments at distinct positions can have distinct nullifiers. An enabled note must match membership, asset and zero application tag. A dummy has zero value, still derives its nullifier and still has a bounded index. The first output can carry a nonzero app tag. The remaining outputs, including the shielded fee, are standard notes. Dropping the distinction can strand conditional outputs or allow them to be spent as ordinary notes.
* The two u128 inputs sum to less than 2^128. The three outputs plus public withdrawal sum to that same integer. A new small-prime AIR needs range constraints and exact carry equations. With sixteen-bit limbs there are eight limbs per amount. The four-addend side has carry at most three and must terminate at zero. Require canonical index and limb encodings, including the 160-bit recipient in its 32-byte word, and avoid silently reducing 256-bit strings modulo a field.
* The existing vault fixes its verifier and key once at initialization. A dual route requires a verifier router installed at genesis or an explicit migration. Both paths must burn the same vault nullifiers. The EVM ledger also issues commitments on direct deposits, target fills and other settlement paths. A replacement must cover every issuer and every authorized consumer. Preserving the Solidity ABI alone leaves these obligations open.

See `dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs` lines 104-151, 201-272, 541-604 and 614-741, `pool5.rs` lines 54-58, 235-247 and 375-386, and `dreggference/lean/Dreggference/Evm/DreggFiVault.lean` lines 23-67, 129-184 and 217-273. The current Lean compiler theorem and cryptographic soundness of a proposed replacement are distinct obligations.

### Why a naive prime-field port is unattractive

I decompressed the fixed JSP2 descriptor. Its 134,894 bytes include 48 permutation ports and an SLBC header for 6,176 words, 44 public words and 2,195 AND rows. The 143-byte note preimage crosses the Keccak-256 rate boundary. Five commitments consume ten 24-round permutations. Two private quaternary paths of depth 16 consume 32 more because each node preimage is 135 bytes. Key, owner and nullifier each use one twelve-round TurboSHAKE permutation per input. Thus the private relation has 1,080 Keccak rounds, or 1,728,000 chi bit products before paying for theta, routing, range checks and equality. The paths account for 768 rounds. Removing both private paths leaves 312 rounds and 499,200 chi products. These are logical counts, with no direct gas equivalence.

A naive one-round-per-row AIR with one field column per state bit already needs 1,600 columns. At 17 four-byte row samples and two five-limb extension openings per column, that accounts for 172,800 bytes before siblings, hiding, quotient or other constraints. At the earlier quote, the $5 budget fits at most 117,259 all-nonzero bytes in a single floor-dominated call.

A narrower control stripes each round along the bit coordinate z. For one slice use 25 state columns, 15 for the five three-bit column sums, five theta correction bits, 25 post-theta bits, and 25 rotated bits. Parity is the low bit of each validated sum. Rho/pi read fixed shifts with a periodic wrap selector. Chi is a cubic over bits in odd characteristic. This hypothetical 95-column core still needs state transitions, periodic selectors, absorption, application constraints, range checks and proof of consistent bitness. Tiling two z positions per row gives 190 columns and 34,560 live rows, padded to 65,536. With KoalaBear's two-adicity 24, the degree-2N domain allows log blowup only seven. In a screen using SEAL's query-term formula at m=9, 22 grind bits and nominal 105.67 query bits, it needs 25 draws. A 2^27-adicity control allows blowup ten and 17 draws. Requiring the actual full soundness bound could change both schedules.

For that two-slice core, my illustrative wire screen gives 132,998 B and 110,087 B respectively. Moving membership outside the core drops padded height to 16,384 and the same screens to 102,595 B and 97,598 B. I counted distinct query rows in three independent initial trees, eight quotient chunks, one quintic randomizer, 344 shifted trace openings and a binary multiproof per FRI layer with folds of eight then a smaller terminal fold. Expected siblings follow 2 E[occupied parents] − E[occupied children] at each level. The model omits salts, other hiding columns, masks, extra openings, public data and application logic. Applied to the published SEAL shape it gives 68,666 B versus an actual 79,264-79,456 B. This is a screen for rejecting poor shapes, never a proof-size or gas prediction. The 2^27-domain two-slice candidate would materialize 95 GiB of trace alone at 190 columns × 4 bytes × 2^27. A streaming or recomputing prover is a substantive requirement. The shape script is experiments/payment/shape.py.

### Experiment A. Reveal an aligned cohort and keep the exact ledger

Choose width 64 as a first point. Publish 64 commitments in canonical order plus 13 levels of three siblings. For each input the EVM checks the alignment of the base, reconstructs the three-level subtree using the existing DRGQN5K hash, and checks the remaining path against the same known root. Bind scope, count or authenticated occupied range, root, base, width and all ordered leaf bytes to the proof. The private circuit selects a commitment at a six-bit offset, computes absolute index base + offset, opens the note and computes the usual nullifier at that absolute index. A recipient never needs to learn the sender's offset. The proof needs a real membership-selection constraint against those exact public values. Absorbing a hash of the packet without linking the selector to its contents buys nothing. A candidate is a length-64 one-hot mask shared by the commitment limbs with a checked public lookup reduction. Measure its verification gas and degree.

For two independently located inputs reveal two cohorts. A common cohort can be reused if the policy tolerates the resulting linkage. Dummies require indistinguishable cover selection. A partial tail needs an authenticated count and an occupied-slot test, or a slow full-proof fallback. Enforce identical nullifiers across root changes, cohort sizes and both spend methods. In a million-note pool a revealed group of 64 narrows the candidate set by roughly 14 bits before timing analysis. Cohorts reveal even more when the population is sparse or the adversary controls many notes. A transaction with two cohorts leaks a relationship between the groups. Ask whether this service would be acceptable before optimizing it.

I measured the authorization-independent subtree check on fresh local Osaka Anvil with solc 0.8.30, via IR, optimizer 10,000. A Python Keccak implementation generated synthetic random commitments, siblings and independently expected roots. The Solidity harness rejected altered root, base, leaf and sibling values. Each packet has 65 bytes of framing plus 32 bytes per leaf or sibling. All measured receipts landed on the calldata floor.

| Cohort | Bytes for one input | Node hashes | Standalone receipt gas |
|---:|---:|---:|---:|
| 1 | 1,633 | 16 | 85,420 |
| 4 | 1,633 | 16 | 85,300 |
| 16 | 1,921 | 19 | 96,970 |
| 64 | 3,361 | 34 | 154,000 |
| 256 | 9,409 | 97 | 395,410 |
| 1,024 | 33,889 | 352 | 1,371,610 |

The width-64 call used 74,200 intrinsic gas. The measured floor bounds the incremental execution from above. Do not add the standalone receipts to another call's floor. Deployment, known-root lookup, count, the actual payment proof and state changes are outside this probe. Files in experiments/payment/cohort include src/Cohort.sol, shape.py, foundry.toml and results.txt. For two disjoint width-64 cohorts the extra 6,722 calldata bytes leave roughly 110,537 all-nonzero bytes for everything else. The narrower AIR could still fail that test before cryptographic qualification.

### Experiment B. An authenticated second root with full index privacy

Maintain a binary algebraic tree of the same Keccak note commitments in the same order. Canonically encode the full 256-bit commitment as nine 30-bit limbs with the high limb bounded to 16 bits. Use a tagged leaf hash and a separate internal compression domain. The payment proof authenticates the hidden absolute index in this tree and derives its original commitment and nullifier exactly. The vault continues to use its Keccak root and nullifier registry. Require an authenticated mapping from the exact (vault, scope, count, Keccak root) to the companion root. A relayer assertion cannot supply that mapping.

Implement either atomic dual insertion on every issuer or permissionless replay of ordered public commitments into both frontiers. The second route accepts an update only when the recomputed Keccak root and count match an authenticated snapshot, with independently verifiable prior frontier state and every appended leaf checked. An incomplete candidate update cannot monopolize publication. Bound extra storage, publication delay, and recovery if the publisher disappears. The old proof path should remain usable on the same deposited notes. Test a swapped leaf, omitted insertion, a pending tail, old known roots, matching counts at different scopes and a second attempted spend via the opposite route.

Charge for full companion-tree maintenance, including the tagged leaf hashes. A binary tree introduces 32 private levels per note. Count algebraic rows and state data separately from the striped Keccak core. The 95-110 KB screens omit this additional cost. A successful experiment must beat the direct budget with ordinary publication load and also explain the solo user's worst case.

### Experiment C. An algebraic pool with an explicit migration

A new pool can use algebraic owner-key derivation, note and nullifier hashes, and a binary tree. Keep the outer EVM scope and action digest, Keccak-based commitments to proof messages, exact guardian-root semantics, application tags, u128 bounds, three outputs and private-asset gate. Use domain-separated keys derived from existing custody. Specify injective field encodings for all original 256-bit values, and choose digest sizes and security bounds explicitly. The new nullifier rule requires independent issuance. An old note only moves by a verified old-ledger burn and exactly one new backed issuance. An explicit public withdrawal then deposit is a baseline with value and timing leakage. Accepting the same old note under two unrelated nullifiers would break conservation. The Solana and recursive JSP2 implementations can continue serving their existing domain while this alternative remains separate.

The SEAL comparison supplies a design target. Its 256 × 207 table uses 138 active rows and 486 constraints of degree at most three. It uses Poseidon1 internally, including the keys, commitment, pending note and binary tree. Its one-thread browser timing is 4.35-4.80 seconds. Its deployment benchmarks report 4,456,311 gas for a self-submitted payment, about $4.73 at the earlier quote. The 255,062 gas headroom under $5 is narrow. A separate 1,028,479 gas root publication would already move the solo payment over budget. An added 32 bytes per 17 query samples can matter, but a full extra root publication can matter more. The 16-withdrawal result is 18,810,536 gas across four transactions excluding root publication. Its recursive client proofs use a distinct transcript and different parameters. The user chooses that route before proving. The reported 105.67-bit query bound and 104.72-bit summed estimate are classical round-by-round figures. Section 8 leaves quantum accounting open.

Sources: SEAL snapshot dated December 13, 2026, PDF SHA-256 prefix ff65316d, §§1.3-1.4 pp. 5-7, §§2.1-2.4 pp. 8-10, §2.6 p. 11, §7 pp. 19-21, §8 p. 22. Benchmark JSON SHA-256 28c8273eb3b86e30665a04e566547b05727bf2b802b7472f254a7a923d8fe7ef, receipts.transfer-self, commit-root, verify-transfer and withdrawalBatches. [Whitepaper](https://docs.sealpool.app/whitepaper.pdf) and [versioned benchmark](https://github.com/Polylog-Labs/seal-mono-repo/blob/v0.3.0-rc.1/benchmarks/2026-12-13.json).

**Questions for critique.** Can one keep every old note and a single nullifier set while proving private access to an authenticated public append-only vector for substantially less than two Keccak paths? Which compressor checks the complete transition with no new holder of the payment witness? Can the 95-column stripe use an extension or commitment scheme that lowers authentication and masking costs without exceeding browser memory? Is there a smaller sound payment-specific layout with a convincing whole-system post-quantum accounting argument? For any proposal, price one isolated transfer, one isolated exit and a real funded batch, and state what disappears if the relay never returns.


# Annex C. Batch effects and recovery

## Checkpoint the validity of a public effect list first

The cheapest migration experiment leaves value in the existing Ethereum vault. An aggregation service receives completed JSP2 proofs from unrelated wallets. Each input names an already published root. A candidate certificate proves that every included proof authorizes exactly its listed effects. The vault still burns the actual nullifiers, appends the actual commitments and publishes one root. A user can bypass a stalled service with the existing nine-transaction direct path. This protects access to already settled funds. It leaves the high cost of the solo path intact.

A separate design would commit a private successor state and publish only a root. That also moves witness maintenance, censorship resistance and recovery into the protocol. We should know how much that buys before paying for it.

### New experiment. The cost of retaining public effects

I compiled a local Solidity adapter and deployed it and the existing Lean-emitted DreggFiVault through normal transactions on fresh Osaka Anvil 1.7.1, chain 31337. The adapter temporarily admits **one fixed synthetic list in place of all proof verification**. Each record contains two 32-byte nullifiers, three 32-byte output commitments and a 32-byte memo hash. Its ETH asset, zero public amount and common known input root are implicit. For each record the adapter asks the actual vault for the statement digest, authorizes that digest only during its nested spend call, and clears it. The final call publishes all outputs with commitRoot. A second variant includes and hashes 512 arbitrary high-entropy bytes per row. That is a delivery-size sensitivity, not a claim that a PQ envelope fits in 512 bytes.

These are actual gas receipts including calldata, application events, two live nullifier writes, three appends, adapter overhead and one root publication. They exclude deployment, admission, funding, cryptographic verification, inbox maintenance, public exits, Lair policy and service fees. Each trial starts at an initialized empty vault with zero public outflow. The preadmitted effects are synthetic. This deliberately bypasses authorization and demonstrates no valid private transfer. The measured marginal costs are specific to this implementation and initial frontier. Persistent state may also require archival service outside the EVM.

| Transfers | Effects alone, total gas | With 512 B per transfer | Gas per transfer incl 512 B | Room for all checkpoint calls at $5 each |
|---:|---:|---:|---:|---:|
| 1 | 248,195 | 257,528 | 257,528 | 4.45M |
| 4 | 509,370 | 546,736 | 136,684 | 18.30M |
| 8 | 791,746 | 866,660 | 108,333 | 36.82M |
| 16 | 1,356,757 | 1,507,623 | 94,226 | 73.87M |
| 32 | 2,422,382 | 2,728,221 | 85,257 | 148.04M |
| 64 | 4,559,694 | 5,187,442 | 81,054 | 296.34M |
| 128 | 8,792,800 | 10,113,491 | 79,012 | 592.94M |

For the last column I used the earlier fee snapshot, 0.758122594 gwei and USD 1,399.855 per ETH. That buys 4,711,373 gas per payment. The room for the entire certificate, delivery not already charged, staging, publication of missing public data and overhead is n × 4,711,373 minus the third column. If the certificate and effects share a call, remeasure the combined EIP-7623 floor. Every transaction still has a 16,777,216 gas cap. With 4,096 bytes per row, 16 rows cost 2,758,690 gas in this harness. The 128 KiB transaction-size screen in this experiment excluded larger batches at that delivery size.

One preadmitted 64-row list repeated the first nullifier in the last row. The transaction reverted after using 4,421,553 gas. I checked the first burn, both leaf counts and the root were unchanged. An eight-row case rejected changed data and replay after success. In another run a real two-wei deposit and publication intervened after the list's reference root was selected. The 64-row case with 512 B each succeeded at 5,136,206 gas. The final count was 193 and the original root remained usable. These checks use the [live nullifier and root rules](dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L218) and [lazy frontier publication](dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L143).

This points to a concrete result. At 64 the entire per-row cost of the public-effects path before cryptographic validity is about $0.086. Eliminating all of that buys less than nine cents per payment at this quote. The case for moving the whole ledger behind a root is therefore privacy, scalability at higher throughput or a different recovery model. It is a poor first response to a $108 verification bill.

### What a useful accumulator must do

Let a certificate cost F+nV gas across all of its calls and let A(n) be the measured effects cost. A hypothetical fixed F of 101,471,079 gas uses the observed standalone verification as a scale marker. **No construction here has achieved such a fixed verifier for a batch.** At 16 it would miss the target even with zero marginal verification. At 32 it leaves 1.455M per payment for V. At 64 it leaves 3.045M. A model carrying an entire 77,424-byte envelope for each child in its own data transaction already consumes 3.100M at the floor. Reprice sharing of calls, blobs, withholding assumptions and long-term data retrieval explicitly.

Even removing all shared public-map cost leaves 43.3M per child on the current paired route. Replicating those private opening and row checks dominates any batch size. A useful accumulator has to cover those checks too. Plot solo, two, eight, 16, 32 and 64, time to fill each cohort, fixed and marginal certificate work, and the highest fee paid by any party. At this quote the unbatched 101.65M-gas emergency exit costs about $108. At 32 with the illustrative F and free V, fewer than 1.44% of payments could also pay for such an exit from the same $5 average budget. At 64, under 3.0%. A "$5 payment" and a "$5 payment with independently affordable cash-out" are different services.

### Proposed protocol

1. A wallet authorizes an effect under Lair policy. Scope the proof to the vault, chain, accepted verifier version and profile. Use the existing native bytes. A relay checks each statement and proof locally. It should accept a complete public packet from an offline sender. It cannot ask for a fresh opening of the wallet's masks later.
2. First support a common known input root and zero public withdrawals. Take the ordered list of two burns, three commitments and a memo hash for each payment. Include typed domain, scope, length, profile, circuit and proof-program digests and canonical padding in the new outer claim. Bind each row's recipient data to its memo hash, or explicitly retain the invoice recovery convention. The aggregate statement must authenticate the **same list** the vault consumes. A digest of unconstrained proof identifiers proves no payment.
3. Prove acceptance of every inner relation. In the first version each input predates this batch. Require the vault to reject conflicting burns across the entire sequence and all settled history. Only after final proof validation may the adapter make each exact digest available to the configured vault, in the same transaction as its matching call. Then publish the output root. Avoid fixing an exact insertion index before proof generation. The vault derives positions in canonical order from its live frontier. If the certificate promises a particular successor root or exact fee, it must also bind and check the starting frontier and any state-dependent terms. A certified post-root becoming stale after an unrelated append is a different policy from certifying appendable effects.
4. A recipient regards a payment as final only after the relevant commitment appears under a published root on the chosen settlement domain with the agreed finality. An invoice that predates the payment can preserve the amount, asset, owner key and salt needed to find the commitment. Otherwise give the recipient authenticated encrypted opening material and a recovery path. A memo hash alone cannot reconstruct the ciphertext. The browser's current local example assumes a trusted RPC and an in-memory prefix, with a one-million-leaf bound. Price an archive or witness service before claiming long-lived recovery.
5. On failed aggregation, allow a different relay to reaggregate or submit a sender-authorized individual packet. A sender can submit a competing valid spend before inclusion. A recipient who only has an invoice or a local preconfirmation bears that risk. Reserving nullifiers early needs separate proven authority, an expiry that cannot unilaterally claw back settled value, and a public path to force inclusion or release. Reject any solution requiring an offline payer to regenerate a proof. If a stale member can repeatedly spoil a batch, allow cached verification of disjoint subbatches or certify a list of individually consumable rights. Specify whether a partial settlement changes mutual obligations or fees. Preserve all-or-nothing execution for atomic exchanges.

### Why the architecture matters

The Rust [AnchorcallFrame](panzk/crates/panzk-zkvm/src/anchor_powercall.rs#L105) carries vectors of burns, commitments, a DA root and signed host deltas. The [reference host](panzk/crates/panzk-zkvm/src/anchor_powercall.rs#L571) admits a recent state root with current gap and wheel roots, checks the kernel callback and stages reserve and ledger updates. The EVM [executeAnchorcall](dreggference/lean/Dreggference/Evm/DreggPortal.lean#L232) requires all currently pinned roots and exposes one burn, one commitment, one ETH outflow and a signal. Its [rotateSpineTip](dreggference/lean/Dreggference/Evm/DreggPortal.lean#L166) verifies and updates the four root/era fields. It publishes the DA root, outbox root and reserve delta in an event. It applies none of those effects to the payment vault. An adapter must specify the width and semantics of every field. Keep the full underlying 32-byte EVM effects distinct from the Rust Digest50 commitments and the address of the backing vault.

[Lair dispatch](panzk/crates/panzk-zkvm/src/lair.rs#L429) executes the portal first, then emits the local signed latch entry. A crash between those actions requires receipt reconciliation before retry. A [Powercall](dreggference/lean/Dreggference/Evm/DreggPortal.lean#L442) can request or reward aggregation. Make the response bind the exact batch identifier and final effect. The portal can refund expired escrow at its current era. Its era advances through rotations. A stopped operator that also prevents rotation can freeze progress unless another party can supply the rotation or the escape path has a separately live clock. Refunding a relay bounty settles neither a payment nor an unspent-note claim.

### Challenge the stronger whole-state variant

If the goal is private history or chained spending inside one checkpoint, require a transition proof from an exact predecessor to the successor over a private commitment frontier, nullifier accumulator, deposit cursor, liabilities, pending withdrawals, imported messages and contract policy epoch. Bind the ordered data payload, actual deposit source, exit leaves and exact reserve changes. Verify once and install the new roots atomically. Any independently authorized deposit, direct spend or emergency exit that can change these facts must consume the same state version or be reconciled deterministically. A clean approach separates the ingress queue from the checkpointed state and advances an authenticated deposit cursor inside each transition. Never let a stale checkpoint resurrect a withdrawn note.

Ask Gemini to construct two histories with the same published summary and different legitimate exits. Withdraw immediately before a competing checkpoint. Disappear after publishing only a DA root. Drop a sender, operator and archive after two private hops, including one intra-batch child. Let the checkpoint signer disappear before delivering its acknowledgment. Give a newcomer only the last receipt. Can that newcomer find the payment, obtain a current spent-set answer and reconstruct a path without revealing ancestry? Can an adversary withhold the very record needed to challenge the omission? Is a bounded force queue enforced against a clock that can advance without the party being challenged? Require the exact terminal proof, all DA and exit bytes and the largest transaction in each answer.

The [Spined checkpoint control](docs/notes/epoch-frontier.md) already distinguishes histories differing in earlier direct Bushel calls that a block-only checkpoint can omit. [Sheetpan's block verifier](dsig-v2/crates/dsig-sheetpan/src/block.rs#L483) separately checks block objects and history. The [specialized counter](docs/notes/recursive-counter.md) establishes the ranked transition. A small receipt tip or a verified predecessor alone cannot certify the entire payment history.
