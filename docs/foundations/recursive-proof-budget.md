# What would a 22 kB Dregg receipt buy?

A recipient wants to know whether a payment extends the authorized state of a particular vault. They may have a recent checkpoint and a verification key. Can they go offline, return with those two things, and verify a new receipt without fetching its ancestors or contacting the prover? Count every fresh commitment and every proof needed to say yes. Count encrypted note delivery and state recovery separately. A compact history proof alone cannot restore the recipient's private data.

Use 22,000 bytes as a design exercise. Keep three measurements separate throughout. How large is the receipt, how much does the verifier do, and what must the recipient already have?

## What to borrow from Mina

[Mina's historical accounting](https://minaprotocol.com/blog/22kb-sized-blockchain-a-technical-reference) lists a 7,063 B blockchain proof, 822 B of protocol state, a 181 B account and a 741 B path. That example totals 8,807 B with a further 2,039 B verification key on disk. The headline is a poor proxy for the current wire size of a particular application proof.

Two ideas explain how this works.

1. [The inner product argument](https://o1-labs.github.io/proof-systems/plonk/inner_product/) uses an algebraic commitment. A public linear combination of commitments commits to the corresponding combination of the vectors, with blindings combined too. Each round sends two curve points for cross terms and uses a challenge to halve the vectors. For a toy length of 2²⁰ at 32 B per compressed point, the round points cost 1,280 B. This excludes the commitments, evaluations, blinding and final checks. The assumption is discrete log. There are no pairings here.
2. [Pickles](https://o1-labs.github.io/proof-systems/pickles/overview/) uses a cycle of curves to express arithmetic for one verifier inside the other. [Accumulation](https://o1-labs.github.io/proof-systems/pickles/accumulation/) separates a costly commitment check from the rest of the verifier. A challenge polynomial can be evaluated cheaply even when computing its commitment involves a long sum of basis points. Use the preceding challenge polynomial in the next opening to carry the obligation forward. The native verifier finally checks the outstanding commitment relation. The number of earlier blocks can grow without appending all their proofs. The terminal verifier still has real work.

Dregg wants to retain post-quantum assumptions. The transferable question is **which expensive calculation is identical in shape across steps and can be checked once?** A narrower version asks whether the shared public setup in two lattice verifications can be processed together. [Akita setup deferral](https://opencryptology.org/2026/3289) is a useful experiment for that question. Its recursive guest-cycle result under a classical random oracle gives us neither a byte estimate nor a QROM argument.

## Where the Quarter proof goes

Run `python3 dreggference/scripts/opening_budget.py` from the repository root. The [accounting script](../../dreggference/scripts/opening_budget.py) reads the seeded two-input [Quarter fixture](../../dreggference/evm/README.md), checks the opening vector lengths, reconstructs the sibling count from expanded query indices, and compares the sibling bytes. Rust and Wasm handle cryptographic verification. The EVM lacks a complete verifier for this spend.

| Component | Bytes | What consumes them |
| --- | ---: | --- |
| Tag, ordinary rows, public wiring | 5,640 | 8 + 4,000 + 1,632 |
| Hidden Keccak | 16,032 | 42 full and six shorter permutation slots, with shared boundary checks |
| Authentication | 28,368 | 591 sibling digests × 48 B |
| Sampled values | 27,376 | 58 distinct leaves × (64 − 5 reconstructed) × 8 B |
| Final polynomial | 10,280 | 257 coefficients × 40 B |
| Remaining opening | 5,960 | Commitment, batch, lane evaluations, sumchecks, folds, nonce and framing |
| **Total** | **93,656** | **21,672 before the opening and 71,984 in it** |

A Merkle commitment authenticates particular leaves. The verifier cannot form the commitment of a folded table by combining roots. We transmit enough data to recover sampled leaves, authenticate them and check agreement with the fold. The [reduced codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs) already uses five independent linear equations to omit 2,320 B on this seed.

A free opening leaves **328 B** of our 22,000 B target. Even those 328 B would be consumed by the eleven public words alone if the target included the whole call. For Ethereum the existing 94,404 B proposed call has a [calldata floor](https://eips.ethereum.org/EIPS/eip-7623) of 3,771,660 gas. The measured tree subcheck alone uses 32,385,074 gas. Changing the hash could substantially improve execution while leaving almost the same bytes. The [WHIR experiment](../../dreggference/evm/COMPARISON.md#target-for-the-terminal-verifier) checks a different opening plus public inputs for 2,594,318 gas. It still needs private constraints and settlement.

### How far can one fold move?

For 2¹⁴ packed words, let r be log₂ inverse rate and k the number of binary folds combined into a stage. Wider leaves cost more per query but halve the terminal polynomial with every extra fold. Screen r = 1…9 and k = 3…8. Assume q independent uniform draws with replacement. At depth i, the expected occupied node count is Oᵢ = 2ⁱ (1 − (1 − 2⁻ⁱ)ᵠ). Each occupied parent needs two children. Subtract the occupied children to get the missing siblings.

* Height h = 14 + r − k. Path bytes = digest length × Σᵢ₌₀…ₕ₋₁ (2 Oᵢ − Oᵢ₊₁).
* Sample bytes = 8 (2ᵏ − 5) Oₕ, assuming successful reconstruction.
* Coefficient bytes = 40 (2^(14 − k) + 1).

At the shipped (r, k, q) = (9, 6, 58), expectation for these three terms is 66,228 B against 66,024 B observed. [Lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean) checks a conditional opening bound with agreement 48729/2²⁰. For the screen alone, take 264 round bits less nine bits credited for 18 bits of grinding under the [QROM accounting](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsPlan.lean). Use q = ceil(255 / log₂(1/θ)), ignoring all other losses.

| Minimum expected sum of three terms | Best (r, k, q) | 48 B digest | 32 B digest | Free paths |
| --- | --- | ---: | ---: | ---: |
| Ideal Johnson θ = 2^(−r/2) | (9, 5, 57) | 63,720 | 53,424 | 32,831 |
| Hypothetical capacity θ = 2^(−r) | (9, 6, 29) | 39,665 | 34,432 | 23,967 |

These are optimistic comparisons within a single-stage family. Rows can violate hiding, rank, soundness or implementation requirements. Digest truncation changes security. The screen says nothing about a universal lower bound or even about multiple stages. It gives a reason to stop treating fold width as the primary route to 22 kB.

## Experiments worth running

### 1. Hold the payment fixed and change the opening

Replay a real Quarter witness through an alternative hiding commitment to the original bit table. Commit before the challenges. Prove the batched multilinear evaluation directly, with bitness, masking, any change of field and the final opening included. This could eliminate both the sampled preimages and the terminal polynomial. A compatible hiding linear commitment is the research problem here. The [Ring71 measurements](../../dsig-v2/notes/compress.md#measurements) on a different workload already spend 54.8 KiB in the lattice opening alone and [leave hiding open](../../dsig-v2/notes/compress.md#what-remains-open).

Keep the current proof as a control. First require a win against 71,984 B at equal guarantees. For a stretch goal, allocate 12 kB to the replacement opening and 10 kB to the rest. That requires separate savings in the permutation proof. Measure proving memory, time, bytes and verifier gas independently. A faster hash remains interesting even if it saves zero bytes.

### 2. Close two real transitions before scaling the history

[Sheetpan](../../dsig-v2/crates/dsig-sheetpan/src/step.rs) already checks a parent for a specialized receipt. [DAG PCD](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) can verify an ancestor slice. [SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) makes the program responsible for authenticating the initial heap against the prior root. A payment history proof needs all three concerns addressed.

[PikkuFold](https://opencryptology.org/2026/1809) reports 5.7 KB beyond fresh commitments. Our [local lattice fixture](../map/MAP.md) spends 7,630 B on a fold, 9,408 B on a fresh commitment and 32 B on a seed. That 17,070 B step took 16,069,743 gas on Osaka. The smaller [bridge fixture](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs) samples its witness independently of the statement. [Recording a periodic decision](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs) assumes a verified decision exists.

Pin a book, policy, chain and vault. Prove two authorized, consecutive state transitions including nullifiers, amounts, fees and outputs. Fold compatible obligations before opening each separately. Verify the accumulator updates and close the final relation, including the norm check. Give a fresh verifier the starting checkpoint, public parameters, final receipt and claimed effects, then disconnect the prover. Require acceptance and reject a mismatched intermediate root or omitted debit. Charge for any intervening chain calls.

Run once with one prover holding both witnesses and once with independent wallets that reveal only proofs and public statements. Extend to one, 64 and 65 transitions to expose solo and checkpoint-boundary costs. Report what the verifier stores and what each recipient needs for recovery. A win with shared witnesses alone buys a different service.

### 3. Change the payment itself

Try a separate fixed-denomination payment with one hidden input and one fresh output. Assign deposits to a canonical public group of up to 64 commitments. Permit authenticated prefixes from the first funded entry. The spender reveals the group, so a singleton has no sender anonymity. The point is to price that leakage and the loss of flexible amounts.

For private selection bits eᵢ require total XOR one and eᵢ AND (XOR of earlier bits) zero at each i > 0. A second selected bit would see prefix parity one. The final parity requires a first. This costs 63 binary products in one quadratic layer. The XORs are linear forms. Their implementation still has a cost.

[PrefixParity.lean](../../panzk/lean/PanZk/Authmesh/PrefixParity.lean) proves the Boolean characterization for every length and shows that every public bit column selects the same row. Use that fact for the commitment, index and a public occupancy column whose selected value must be one. This excludes padding provided the table and occupancy are authenticated. Circuit integration and authentication remain open.

Use separate domain tags to derive a commitment from a recipient secret and a nullifier from that secret and the immutable absolute position. Bind both to pool scope. A recipient can issue a commitment offline. Repeated commitments leak linkage but each funded position has a distinct spend. Bind the output, authenticated group, fee and chain to the payment proof, then update spent state and insert the output atomically.

[SmallWood+, Table 1](https://opencryptology.org/2026/2880.pdf#page=53) models 20.7 KB for two constrained Keccak permutations. Its input and output constraints differ from ours. Price the actual sponge layout, selector, public data authentication, transcript, hiding and QROM obligations before drawing conclusions. Supplying 64 full 48 B commitments alone would add 3,072 B to calldata. This path can test a much cheaper payment without weakening the general JoinSplit or claiming full SemVM settlement.
