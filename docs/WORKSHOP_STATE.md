# Winter workshop · 15 December 2026

[Cross-window handoff](notes/workshop-2026-12-15.md) · [Revised Manual](manual/dregg-manual.pdf) · [Stipend acceptance plan](manual/one-turn.md)

Price a complete useful operation. For Dreggnet count client, prover, validator and recovery work. For Ethereum and Solana count all bytes and transactions through acceptance. [Design map](foundations/proof-design-map.md) · [System atlas](map/MAP.md)

## Existing testnet wallets

Ember’s local public address book `~/.config/dreggfi/wallets.json` names the original Sepolia deployer (`eth`) and the Solana Devnet deployer (`sol`), the primary faucet destinations: `jq -r .eth.address ~/.config/dreggfi/wallets.json`. The funded secondary Sepolia wallet is `eth2`. The hbox operating wallet is separate (`relay`). For balances use `cast balance ADDRESS --rpc-url https://ethereum-sepolia-rpc.publicnode.com` or `solana balance ADDRESS --url devnet`. If the book is absent, consult the original deployment records before creating any new account.

## December 15 update

The [fresh-process RAM verifier](notes/portal-recursion.md#four-shards-two-folds-and-a-fresh-verifier) checked a 997,128-byte Qrom148 receipt. The host derives matrix queries from child transcripts. Closing those checks inside the recursive book and binding a consumed effect remain open. [Funded clearing and recovery](notes/portal-recursion.md#funded-orders-and-what-the-next-owner-must-keep) now exercise the price/dual example and overflow recovery. [Provenance](notes/Provenance.lean) characterizes which future questions survive forgetting.

[General recursion and authorized host effects](notes/portal-recursion.md) are the critical path. Bind actual child obligations and the surviving effect to one transition. Use the interchain private flow as the public demonstration. The Sepolia spend is its destination leg.

[Gemini calibration and open questions](foundations/gemini-calibration.md) · [Bridge draft](papers/keccak-bridge/main.typ) · [Auction draft](papers/auction-locks/main.typ)

The [joined EVM row opening](notes/joined-row.md) costs 9.83M execution gas on a real spend fixture. It still needs the earlier PIOP and terminal scalar check. The reference Quarter replay costs 131.74M gas with full leaves. It pins the earlier transcript. Replace those pins with verified PIOP and PCS inputs and check the final scalar before vault integration. The alternative bivariate replay fits 31,684 auxiliary bits. After [tuning](notes/whir-capacity.md), two synthetic EVM WHIR openings cost 345,760 bytes and 15.71M execution gas. Native 400-bit staggered opening saved 107,651 bytes against two separate openings. Resolve digest strength and shared authentication before pricing a full spend.

[Full native profile comparison](notes/seal-budgets.md) · [Succinct structures and Lean gas savings](notes/succinct-structures.md). The packed native pair measured 289,689 bytes before enforcing digit semantics. The [optimization pass](notes/optimization-pass.md) reduced row contraction from 3.53M to 2.51M gas. The Lean contraction now feeds the quotient directly. The quotient and conversion account for 7.69M gas. Apply the [135-byte note](notes/evm-asset-note.md) across [all consumers together](notes/note-compat.md). [Gemini follow-up](foundations/gemini-calibration.md) records scopes and remaining obligations.

## Full-strength synthesis

[Swarm findings and checked budgets](notes/long-horizon.md). Two smaller domains meet the conditional 148-bit row budget. The scalar replay and 320 parity equations share a physical table. The full hiding proof is still open. Keep the ordinary spend small and compare prepaid local order settlement with optional general VM policies.

## Private trading and reusable settlement

* [Ethereum benchmarks](../dreggference/evm/COMPARISON.md). Price a transfer (4,456,311 gas reference) and an atomic two-leg RFQ (8,790,619 gas) separately. Require independent witnesses, bound terms and expiry, both payouts recoverable and spendable, and no partial debit on failure. Count all transactions. Neither row has a complete DreggFi receipt yet.
* [Native auction](../panzk/crates/panzk-zkvm/src/dark_batch.rs). Clearing is proved. Settlement opens each participating order and compares public net flows. First try certifying a separate fill commitment inside clearing so owners can redeem without disclosing unused limits or original quantities. Measure extra work per admitted order versus a private proof per redemption. Public flows still expose executed quantities.
* Reuse the host check across a trade and a paid DreggOS job. Bind the certified result to the authorized asset changes, recipient and a unique consumption key. Test restart, duplicate delivery and an absent counterparty. Keep proof of work performed separate from authorization to charge.

## What the latest proposals actually changed

* [Opening](notes/hybrid-row.md). Moving five basis rows outside the lane computation changes the target to 370. One uniform row and 30 existing pad coordinates reached it for three seeds and eight placements. Repeat with the full earlier claim batch and live spend before pricing the 896 B sample saving as a verified reduction.
* [Ethereum](notes/quotient-hint.md). The projected quotient plus a batched check of interpolation weights measured 1,657,160 gas on packed arithmetic inputs. The 5,736 B of hints and omitted checks still need transaction pricing. A single 128-bit field check has insufficient margin for the existing profile.
* [Virtual query](notes/hadamard-query.md). Lean proves a Walsh output query reduces to a single input product query. For nonzero denominators it reduces to one ordinary multilinear evaluation. This targets exact field transforms in the compiler.
* [UMEM](notes/cutclaim.md). Bob continued in another process with a 259,728 B packet and separately pinned roots. The 288 B private portion reconstructs the intermediate image. The public receipt verified at 637,624 B for 32 cells, two 1,024-cycle turns and Everyday80. For [tiny RAM](notes/small-ram.md), price moving both snapshot digests into the turn itself.
* [Handoff and deployment assumptions](notes/continuation-costs.md). Measure the evidence each participant can still produce after another goes offline.

## Second round of construction tests

[Findings, measurements and links](notes/second-round.md). After fixing the projected polynomial and samples, one free uniform direction plus 15 existing pad coordinates reached rank 365 on the bank-shaped controls. Test six uniform rows with the earlier claim batch intact. The [adjoint](notes/packing-adjoint.md) and [blocked schedule](notes/packing-bsgs.md) can be evaluated independently. For the [RV64 merge](notes/rv64-vertical.md), count reservations and pre-existing roots separately from new witness rows.

## Which openings can disappear?

Before fusing two stages, identify what must be fixed before the next challenge, who retains the witness, and who can proceed if that prover disappears. An early commitment can support a later opening. A root alone cannot answer a fresh query. [Questions H and I](foundations/questions-for-gemini.md#6-when-can-we-defer-a-decision-across-independent-provers) apply this to independent payers and ordered VM execution.

| Workload | What we have | Next discriminating measurement |
|---|---|---|
| [RV64](notes/rv64-ordered-events.md) | Three existing hash ports expose each memory transition. The test pins the expected store and reload. | Join the ports to Twist and count the table growth against the cost of five openings. |
| [Auditor holding a model](notes/replay-costs.md) | The opt-in DRGRPLY1 codec saved 124 KiB across two steps. Weight openings still cost about 90% of the next-token receipt. | Price one local weight evaluation against replaying that token directly and against batching the same layer across jobs. HTTP and CLI defaults are unchanged. |
| [Private spend](notes/veil-hiding.md) | Two small fixed-coin tests match the joint algebraic view. | Show the mask translation across the full spend and earlier claim batch before relying on the new opening. |
| [Interchain fill](notes/fill-finality.md) | The test registrar supplies a root. The fill and the root publication are separate events. | Authenticate both receipts against a pinned block and derive the settlement statement. Separately authenticate the block. |

## Inference as an ongoing computation

* [Open inference](notes/nonlinear-replay.md). Omitting SiLU changed 1,019 of 1,024 quantized down-projection inputs in a one-layer fixture. Both bundles passed the five matrix checks. Portable replay with the agreed local model caught the first differing tensor. Next, bind the nonlinear program, quantization and carried state alongside the weights in the job request.
* [Confidential retention](notes/nonlinear-confidential.md). For Algebraic3 use dual features with off-diagonal weights 2 and 1. [Lean](../hfhss/lean/Hfhss/QuadraticAttention.lean) proves the polynomial identity before truncation. Recompute any dense history made with the rounded symmetric features. Keeping 32 rows of factors instead of dense coefficients costs 129× less logical storage in the model. Time the two private products, truncation and gate before choosing a flush policy.
* [One-server nonlinear FHE](notes/nonlinear-fhe.md). Two encrypted polynomial layers and one decryption worked at smoke-test parameters. This mixer changes the model. For stock [softmax](notes/softmax-buckets.md) the private bucket method has a numerical feasibility test. Price the full-width selection, division and verification together.
* [Questions for Gemini](foundations/questions-for-gemini.md) gives the self-contained mathematical brief. [Confidential inference](notes/stream-equations.md) follows the encryption, packing recurrence, sketch and client state. [Public inference](notes/public-inference-equations.md) distinguishes replay from isolated matrix proofs.
* [Sparse receipts and online state](notes/sparse-stream-batch.md). With at most h missing layers per token, assign each token a polynomial vanishing exactly at its holes. This yields at most h+1 terminal dots. Lean proves the contraction and the one-hole weights. The arithmetic has run on two real encrypted rows in opposite arrival orders across two layers. Old response bytes are unnecessary for those fixed moments. The accumulator still needs keys and public maps. Public proof, private routing and encrypted nonlinear steps remain open.
* [Which scores need a worker?](notes/projection-dimension.md) A small quadratic demo can cache 168 B before authentication. That moves computation to the client. The output contract and privacy of model weights determine whether this is useful.
* [Paid relay](notes/payword-collection.md) recovered 100 metered reconnects after restarting its registry and collected once for 845,000 lamports net on LiteSVM. A separate test carried a paid encrypted projection. The role demos in the web lab exercise worker selection, encrypted projection and tab collection separately.

## Who must be able to continue independently?

* [Native settlement](notes/native-turn.md). A loopback client checked four encrypted projections, released three ticks and recovered payment on a second Spined daemon. The client checks answers and the daemon checks vouchers. The [worker restart regression](notes/participant-flows.md) `restarted_worker_restores_escrow_bill` replays compacted vouchers through bounded checkpoints and preserves the paid frontier. Test all three processes restarting in the same loopback run. Reconcile the verifier's zero start in `dregg-tab/src/vault.rs` with an already-paid prefix and the node's billing offset before changing how journals replay.
* [Interchain](notes/interchain-status.md). Both escrow lanes honored a timely solver fill during a pending refund and the recipient recovered the note. This uses two domains on one test EVM, a trusted registrar and a clear witness. Replace the registrar with authenticated destination finality and test the Solana leg.
* [SemVM and UMEM](notes/rv64-boundary.md). The caller now pins initial RAM, boot inputs and program. Adjacent turns can open a precommitted intermediate snapshot together. [Ordered memory events](foundations/semvm-cuts.md#where-rv64-can-actually-lose-an-opening) still need a proof linking each live interpreter access to its Twist cycle. Preserve the ability to hand off private state when a prover leaves.

## One private transfer

[Security budgets](notes/seal-budgets.md) change which layout wins. At 19 draws and 32-byte digests Quarter wins by 2,504 expected bytes. At 56 draws and 48-byte digests the row experiment wins by 4,884. These comparisons hold sampling fixed, without certifying either schedule. [Scope of the lower bounds](notes/succinctness-scope.md) explains which costs depend on the construction.

Depth 16, two inputs and three outputs. The same native spend statement and 21,672 bytes of circuit messages in both runs. The experimental opening is gated by `row-lab`. The wallet and vault have no new acceptance path.

| Native measurement | Quarter | Degree-455 row experiment |
|---|---:|---:|
| Seed 23, full proof | 93,656 B | 87,248 B |
| Seed 23, opening | 71,984 B | 65,576 B |
| Sampled words | 27,376 B | 12,096 B |
| Authentication | 28,368 B | 30,480 B |
| Final polynomial or projection | 10,280 B | 18,240 B |
| Other opening messages | 5,960 B | 4,760 B |
| Seeds 23–25, median size | 94,376 B | 86,768 B |
| Same run, median prove / verify | 198 / 5.53 ms | 176 / 4.77 ms |
| Shape model, median / max | 93,896 / 96,200 B | 87,200 / 89,408 B |

These three paired native timings are a smoke test. Repeat with interleaved order and a larger sample before claiming a speedup. The [exact shape model](../dreggference/scripts/quarter_distribution.py) assumes 58 (control) or 56 (experiment) independent uniform draws before any selection or aborts.

**What bought the bytes?** Each sample now opens 32 words, five reconstructed, against a longer clear projection. Fixing 56 unused coordinates of every row to zero lets both sides omit 2,240 bytes from that projection. This consumes masking freedom. The [implementation](../dsig-v2/crates/dsig-binfield/src/row_lab.rs) retains 72 random pad positions per data row, leaving at least 16 after 56 samples. The degree-511 value encoding at d223f60e had an 88,592 B modeled median. Reading retained entries as contiguous coefficients lowers the degree to 455. Of the 1,392 B median gain, 696 B is attainable by retuning the old code in the model. Digest size stays at 48 B.

**How far will this go?** [Rank argument](notes/row-dimension.md) and [commuting folds](notes/fold-symmetry.md) locate the limit for a fixed summary of arbitrary tables giving exact answers to random linear queries. Change the query, interactivity or allowed witness family to test a larger gain.

[SEAL comparison](../dreggference/evm/COMPARISON.md) reports 79,264–79,456 B and 4,456,311 gas for self-submission, under different assumptions. We still need EVM verification of the full private relation. The prime-field WHIR public-prefix receipt took 2,594,318 gas. Adding even the smallest private messages in the original model put the calldata floor at 4.75M before wiring. Revisit if the encoded relation changes.

## What would make the new opening credible?

1. [Separate the bank claim](foundations/row-argument.md). Sending the proposed mixed lanes reveals an extra bank measurement. [Lean counterexample](../dsig-v2/lean/Dsig/Crypto/MixedLaneDisclosure.lean) rules out generic hiding for those messages. The experiment instead draws η after the lane messages.
2. [Prove the masks work together](notes/veil-hiding.md). A fixed-coin test matches the algebraic views of two witnesses for a small word-and-wiring circuit and another pair with one full 24-round Keccak permutation, shared 16-bit input prefix and private outputs. The [translation theorem](../dsig-v2/lean/Dsig/Crypto/JointMaskTranslation.lean) gives distribution equality given a checked linear map. Instantiate it for the spend including Keccak, mask-bank and earlier batch rounds. Bound rank failures and account for Merkle observations, adaptive challenges and aborts.
3. [Conditional error budget](../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean) gives 128.92 bits for the 56-query experiment, compared with 130.71 for the 58-query row control, under the stated reductions. Establish list consistency through the earlier claims and justify the grinding credit before treating this as Standard128. Match the executable word bank to the byte verifier in Lean, whose current theorem assumes no word claim.

## Alternatives worth keeping distinct

* [Two-stage accounting](notes/quarter-stages.md) and [binary WHIR](notes/binary-rate-switch.md). Include the authenticated projection needed to reconstruct omitted words. At 456 transmitted elements, a second tree has to cost under 15,920 B including all messages. The tested cost model gives 38,747 B. Revisit on longer projections.
* [Limits](notes/proof-limits.md). The old codec sends 27,376 B for 58 distinct samples even with free paths. The new codec changes the equations. Neither is a universal lower bound.
* [EVM arithmetic](notes/evm-convolution.md). A tower-basis product measured 149 gas versus 341 with expanded inputs. One full fold lost to SWAR, 2,085,483 versus 1,472,631 gas including conversions. [Keeping a basis](notes/native-basis.md) across all 58 sampled points changes the cost model. The native reduced verifier now evaluates each point once and checks the separately rebuilt fold against it. The new EVM domain remains a proposal. [Digest widths](foundations/digest-widths.md) explain why a 32-byte hash changes the budget.
* [Private cut-through and recovery](notes/cut-and-recovery.md). Check atomic closure, authorization and recipient recovery before erasing an internal edge.
* [Inference](notes/inference-boundary.md). The stream already seeds the public half of the switching key. Public settlement still needs evidence for the secret-dependent correction.
* [PayWord](notes/payword-collection.md). Workers can verify ticks locally and present a cumulative claim to collect escrow. Price the final claim and restart behavior separately from inference verification. [QSAG](foundations/qsag.md) is a separate aggregation tradeoff.

## dsig-v2 integrations to reconcile

* [Passkey verifier](../panzk/crates/panzk-passkey/src/zk_passkey.rs) links Circle-P256 and the slab. Match the 768-bit link and its challenges to the [Lean budget](../panzk/lean/PanZk/Passkey/ZkPasskeySound.lean) that still describes VOLE.
* [Keygate](../keygate/crates/keygate-broker/src/guardrail.rs) consumes XMSS aggregation. Compare the native trace, prover hints and emitted WOTS wiring on one input, then share the schedule.
* [IR loader](../dsig-v2/crates/dsig-piop/src/ir/loader.rs) and SAT checker have round-trip and differential evidence. Connect Rust decoding to the Lean checker statements.

## Reproduce from the repository root

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-wire -p dsig-slab -p dsig-binfield --lib --features dreggference-wire/row-lab -- row_lab --nocapture --test-threads=1
(cd dreggference/scripts && python3 -m unittest test_quarter_distribution && python3 quarter_distribution.py)
(cd dsig-v2/lean && for f in Dsig/ConcreteSecurity/QuarterRowBound.lean Dsig/Crypto/MixedLaneDisclosure.lean Dsig/Crypto/JointMaskTranslation.lean; do lake env lean -j2 -DwarningAsError=true "$f" || exit 1; done)
```

## Checks on the latest synthesis

* [Two quotient controls](notes/quotient-hint.md#keeping-the-whole-discrepancy) passed. Benchmark the original GF320 domain against two GF160 halves. Original costs just 232 extra hint bytes. Repeating one projected identity retains the projection error.
* Direct auction payouts should consume a locked budget and emit payout and change in one transition. For a bid for Q lots at limit L quote units per lot, lock QL, pay f lots and refund QL − fp at public price p. For an ask lock Q lots, pay fp and return Q − f lots. Convert lots to asset units, bound products and include fees separately. Preserve the [allocation rule](../dsig-v2/crates/dsig-dark-coord/src/dark_fba.rs#L570). One ask at tick 2 and two equal one-lot bids at tick 5 clear one lot at tick 2. Both bids beat 2 but only one fills. The private dual tick is 5. Test zero volume, deterministic recovery, expiry and exclusive consumption of locked funds.
* An independently salted snapshot lets two continuations use fresh proof masks. A spent-state rule still governs exclusive assets. A checkpoint chain still costs linear work in epoch count unless another mechanism summarizes history. Price state availability separately.

## Direct payout and lattice follow-up

* [DirectPayout.conserve](../dsig-v2/lean/Dsig/DarkCoord/DirectPayout.lean) derives exact conservation of both assets from the existing Lean clearing certificate checker, under full prefunding at the limit, no fees and natural-number arithmetic. The tie example above also checks. Next bind the ordered escrow inputs, unique consumption and two recipient outputs per slot inside clearing. Check finite widths and recovery from the public batch. The sealed Rust execution has no such issuance yet.
* [AjtaiVerkle71](../dsig-v2/crates/dsig-lattice-pcs/src/ajtai_verkle.rs#L896) already batches. For 512² leaves and 56 independent uniform draws expect 512(1−(511/512)^56) touched bottom nodes. The current layout carries about 28,353κ bytes in those commitments alone at 534 bytes per ring. A dense one-level layout avoids these nodes but the current OuterLab witness enumerates 262,088 unqueried siblings for 56 distinct positions. At six digits and 70 u64 coefficients per ring this is 880,615,680 bytes just for digits. These are layout estimates. Seek an opening with sublinear fresh witness work or account for reusable preprocessing before targeting 3–5 KB.

* [Direct scalar parity](notes/row-parity.md). The synthetic 30 × 456 terminal check now takes 6.49 ms for all 320 equations. The stock dense-bit lattice opening alone costs 121,839 B. Investigate a dedicated proof with late private carries.
