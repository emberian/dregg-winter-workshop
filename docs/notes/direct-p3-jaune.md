# Direct browser Plonky3 settlement through Lean EvmDsl

The [funded joint wiring experiment](p3-joint.md) now settles eight or sixteen independent browser payments and withdrawals on local Osaka. It shares the two wiring calculations. Each payment still supplies its own full proof.

Chrome produced direct Plonky3 proofs and local Osaka Anvil accepted the payment, independent withdrawal and bilateral ETH/token quote. All eleven direct verifier programs now compile from Lean EvmDsl to EVM bytecode through the Jaune compiler path. The folded rate-5 transfer costs **12,954,826 gas**, and rate 8 costs **11,676,872 gas**. Each includes the proof decision and live vault effect in one transaction.

These are **DirectP3Lab experiments with synthetic identities and local funds**, not Everyday80 or another certified profile. This route uses no JSP2 proof, hybrid replay, wrapper proof, operator approval or challenge window. The existing note formats and witness builder supply the private payment witness; the browser proves its relation directly. The [receipt archive](direct-p3-jaune.json) preserves setup, calldata wire counts, floors, proof sizes, browser timings and transaction hashes. The [historic archive](direct-p3-payment.json) remains intact.

## Payment through independent withdrawal

The sender funds a 100 wei deposit and synthetic 100 wei fill, pays a 150 wei invoice, retains 45 wei change and creates a 5 wei relayer note. The recipient reopens a fresh browser context, recovers the expected note from public commitments using its retained invoice, and proves its independent withdrawal. The harness checks the recipient's balance gain and vault's matching loss. This tests recovery with a prearranged invoice; it does not supply general encrypted delivery.

| Build | Transfer gas | Publish root | Withdrawal gas | Through withdrawal | Calls |
|---|---:|---:|---:|---:|---:|
| Rate 5, folded | 12,954,826 | 76,021 | 13,019,050 | 26,049,897 | 3 |
| Rate 8, folded | 11,676,872 | 76,021 | 11,741,638 | 23,494,531 | 3 |
| Rate 5, exact ring | 18,232,280 | 76,021 | 18,292,987 | 36,601,288 | 5 |
| Rate 5, optional rank check | 12,945,917 | 76,021 | 13,015,369 | 26,037,307 | 3 |

A transfer creates a spendable note. The complete payment through recipient withdrawal also pays for publication and the recipient's proof. Publication is the measured `commitRoot()` call: four selector bytes, zero zero bytes, 21,064 intrinsic gas, 21,160 calldata floor and **76,021 actual gas**. It is counted once in each ordinary payment total.

The Osaka transaction cap is 16,777,216 gas. Clearing it makes the folded proof and its vault effect executable as one transaction under that fork. A lower aggregate bill alone would not establish this. The exact-ring control uses two calls per spend: the first records a pending obligation and grants no spending authority; the second verifies the opening and applies the vault effect. Its largest transaction is 12,827,724 gas, although each full spend exceeds 18M. All samples meet the current 20M per-spend target. None meets 8M.

| Folded build | Proof bytes, transfer / withdrawal | Browser proving ms, transfer / withdrawal |
|---|---:|---:|
| Rate 5 | 69,920 / 70,080 | 1,229 / 1,235 |
| Rate 8 | 59,200 / 59,424 | 6,203 / 6,232 |
| Rate 5, rank check | 69,728 / 70,080 | 18,534 / 18,608 |

Rate is log₂ of the inverse code rate. Rate 8 saves about 1.28M gas on the transfer at roughly five times the browser proving time. These are individual local browser observations; multiproof shape and random masks vary. They measure neither network confirmation nor phone performance. The previous same-profile transfers were 14,311,894 and 12,984,841 gas: these samples improve by about 9.5% and 10.1%, respectively, while preserving the historical evidence. The proof protocol's assurance must be assessed separately from those cost comparisons.

## Atomic quote and exits

The funded quote swaps 100 wei ETH for 250 synthetic token units. The first verified leg records approval without debiting either side. The final leg verifies its proof and atomically applies both debits, creates outputs and **publishes the root inside the same transaction**. There is no additional 76,021 publication charge for this path.

| Folded build | Quote, 2 calls | Through both proceeds, 4 calls | Through proceeds and change, 6 calls | Largest transaction |
|---|---:|---:|---:|---:|
| Rate 5 | 26,045,520 | 52,029,215 | 78,010,307 | 13,135,834 |
| Rate 8 | 23,502,966 | 46,938,545 | 70,360,769 | 11,863,906 |

Quote settlement leaves assets in the vault behind the new notes. Reopened browser wallets withdraw both proceeds and then both change notes; the harness checks actual ETH/token balance deltas and empty final reserves. These successful-path totals exclude deployment, funding and reverted control branches. The archive also records the three-call separate-settlement baseline and successful reverse order. Either side can be last.

Controls exercise altered leg ordering, quote expiry and memo, duplicate legs, missing approval, replay, cleanup, and independently spent inputs. A stale or expired combined final transaction reverts at its calldata floor (rate 5: 2,839,260 gas; rate 8: 2,414,700), without partial vault effects. Snapshot-isolated branches check both possible final signers and that spending a staged input cannot partially apply the quote. Each folded standalone payment/exit also rejects 19 invalid calls; exact-ring spends reject 22. These are tested cases, not exhaustive adversarial coverage.

## Setup and proof boundaries

The verifier deploys eleven programs: ring, transcript, Merkle, fold, constraints, PCS, regular wiring, book, ordinary wiring, arithmetic and router. Rate-5 folded setup costs **32,183,769 gas**; rate-8 folded setup costs **32,082,116**; exact-ring setup costs **31,715,167**, across eleven deployments each. Setup is reusable and excluded from spend totals. The largest runtime is the 24,002-byte book, under the 24,576-byte code-size limit. The archive lists every deployment cost and runtime size. RFQ additionally records token creation (411,859 gas), setup and funding costs. These verifier totals do not include vault deployment or background funding; this capture contains no new vault-deployment receipt.

Each program's compilation refinement relates its compiled bytecode's Jaune execution to its structured EvmDsl evaluation, subject to the theorem's successful-compilation, matching-code and empty-initial-stack hypotheses. This establishes a compiler boundary. It does not establish that the generated payment constraints express the intended application, that every arithmetic evaluator equals the mathematical wiring function, or that the complete cryptographic protocol is sound or zero knowledge. The live vault independently checks roots, fresh nullifiers and reserve policy before applying effects.

The [interactive arithmetic theorem](p3-native-soundness.md) bounds false arithmetic acceptance by `137 / |S|` plus a false-opening event, assuming a fixed table, independent uniform challenges and the stated mask/transposition obligations. Fiat–Shamir, WHIR/commitment binding, the folded ring reduction, compiler-to-relation linkage, vault policy, quantum accounting and general zero knowledge require further connection or analysis. Lean provenance and local acceptance do not discharge them.

The optional `--rank-check` builds a local prepublication fixed-challenge masking diagnostic into the wallet. Its roughly 18.6-second proof calls replace the ordinary roughly 1.2-second calls in the recorded rate-5 control. It adds no on-chain protocol and proves no general zero-knowledge property for adaptive transcripts. It is evidence about the tested masking map at the sampled fixed challenges. The exact-ring control avoids the custom six-challenge ring folding reduction at the cost of two transactions and higher aggregate gas.

## Reproduce and check

From the repository root, use the pinned Plonky3 checkout and browser prerequisites in [the browser notes](p3-native-browser.md). The driver targets local Anvil. `--p3-target` reuses prepared dependencies; `--wasm` accepts a matching direct-only wallet instead.

```sh
scripts/check-direct-p3-payment --archive
scripts/check-direct-p3-payment --archive --rfq
scripts/check-direct-p3-payment --archive --target 8000000  # expected exit 1
scripts/check-direct-p3-payment --p3-target "$P3_TARGET"
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --rate 8
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --unfolded
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --rfq
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --rank-check
```

Archive checks recompute wire sums, zero-byte calldata floors, per-transaction cap compliance, publication accounting, setup totals and complete exit totals. Ordinary payment targets apply to each aggregate spend; RFQ targets apply to each successful proof transaction. Archive mode checks both historical payments and these Lean receipts. It verifies recorded accounting and does not rerun proofs or establish security.
