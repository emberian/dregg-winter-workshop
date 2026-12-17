# Paying someone with a promise that can change its backing

[Forelog](dark-coordination-forelog.md) · [Settlement fixture](../../dreggference/evm/test/NoonSeries.sol) · [Wallet exercise](../../dreggference/web/scripts/noon-wallet.mjs) · [Budget model](NoonDelivery.lean) · [Measurements](noon-delivery.json)

[Follow-up on live and advance consent](noon-together.md) compares the original two payments with a single transfer agreed by the recipients.

**Privacy limit.** The wallets encrypt the delivery memos. The [S03 Plonky3 prover](../../dreggference/scripts/p3_native.rs#L2) uses experimental blinding. Proof hiding is unproven. Successful settlement and recovery do not establish zero knowledge or anonymity.

The question was whether a worker could spend a future payment *before* the institution knew who would ultimately supply the backing. On local Osaka Anvil, the worker received three units and paid one onward. After that, the issuer changed how the vault would meet the liability. None of the three holders needed to sign the change, replace a note or produce another proof.

Changing the backing did change what one of the holders had to do. Whoever arrived first could be made responsible for collecting a second payment on behalf of everyone. A limit on that holder's resources turned a nominally solvent replacement into a change in the service.

## One sale and two payments

X is a test wei on Anvil. A capped test token Y starts with 40 units in Alice's account. The issuer deposits 10 X. In a single EVM transaction Alice pays 40 Y and the series contract deposits ten units of a transferable token due at T into the workshop's DreggFiVault. The earlier deadline U precedes T by one simulated hour. The initial sale uses a public posted price. Withholding either funding or buyer approval prevents issuance. Cancellation returns the unsold deposit, and the issuer loses that option once the purchase succeeds.

Alice's fresh browser wallet proves a split into seven for herself and three for a worker. The worker discovers the encrypted delivery from the ledger in a new context and proves a split into two for themselves and one for a stranger. Both use the existing salted S03 delivery circuit. A recipient pays to publish each pending root after the relay has submitted the transfer. This exercises the gap between acceptance and publication. The sender does not have to finish that step.

Each holder then opens a new wallet from its own test seed, scans the pinned ledger history, and proves a full withdrawal of the series asset to its own account. A holder can withdraw the token before T but cannot redeem it for X early. The wallet rejects a pin from before the split. A spent parent cannot be spent again. At maturity, a separate call burns the token for X. The test checks native balances net of transaction fees and tests repeat collection, overdraw, a failed claim under a gas cap and all six redemption orders. A second path waits until maturity even to leave the pool.

## What the issuer can change

The issuer can use 24 of the 40 Y received from Alice to buy a transferable claim on 6 X due at U. The named supplier must actively deposit 6 X and the issuer must have approved payment. An allowance alone provides no backing. If sold, the supplier has 24 Y and the issuer retains 16 Y. The earlier claim belongs to the issuer. There are three ways to proceed.

* **Separate collection.** Retain both escrows. The issuer collects 6 X at or after U. The series has 10 X until its holders collect.
* **Assignment.** Transfer the earlier claim to the series and release 6 X to the issuer immediately. The series now has 4 liquid X and a claim for 6 X. Its first redeemer at T pulls in the 6 X before payment. No keeper needs to appear at U.
* **Extend the lock.** The earlier contract explicitly allows its designated successor to extinguish the acquired claim and move the 6 locked X into the later vault before releasing 6 X to the issuer. Both happen in one transaction. The issuer cannot exercise that early conversion into an arbitrary address. This requires compatible terms at the earlier contract's inception.

The buyer can require direct backing in the original purchase. That immutable choice prevents a later assignment that adds the collection step. The test submits such an assignment with all necessary assets and allowances in place, checks the failed transaction and unchanged coverage, then succeeds with the extension. This protects a specific route through the contracts. It gives no guarantee against future gas repricing.

The test forks one local ledger. It replays byte-identical proof packets on divergent histories, including assignment before either payment and assignment after both. The protected purchase also uses the same contract address, deposit and token commitments on a separate fork. The transfer proof alone cannot tell those purchase policies apart. Recipients who care about the policy need to check the contract, sale state and chain they are accepting.

## One run on 16 December 2026

After the two splits, outstanding claims were 7, 2 and 1 in every history. Locked X counts both escrows once, before U. Each holder was tested as the first redeemer from the same state, with its token already withdrawn.

| History | Locked X | Minimum gas limit for first redemption | First redeemers successful at 55,000 |
|---|---:|---:|---:|
| No supplier | 10 | 48,178 | 3/3 |
| Issuer authorizes, supplier declines | 10 | 48,178 | 3/3 |
| Supplier paid, separate collection | 16 | 48,178 | 3/3 |
| Assigned before the splits | 10 | 66,056 | 0/3 |
| Assigned after the splits | 10 | 66,056 | 0/3 |
| Earlier lock extended | 10 | 48,178 | 3/3 |
| Buyer requires direct backing, lock extended | 10 | 48,178 | 3/3 |

With sufficient gas all 42 combinations of history and redemption order succeeded. All 21 late exits succeeded. Reverting under the cap left the holder's token intact. The limit applies to the final burn alone. It was measured by binary search with `eth_call` on this deterministic fixture with externally owned recipients. The 55,000 test used transactions. Fees after refunds differ from the limit needed to execute.

The issuer paid 63,344 gas for assignment and 70,390 for extending the lock. The first holder paid 51,084 versus 41,177 respectively. Moving the work earlier cost the issuer 7,046 extra gas, saved the first holder 9,907 and saved 2,861 across those two transactions. The 17,878 difference between the minimum limits has a second interpretation. If each of n independent wallets must be ready to go first, each needs that extra headroom although the work occurs once. [NoonDelivery.lean](NoonDelivery.lean) specializes the existing recovery calculus to prove this budget statement for a uniform surcharge and characterize when a change preserves every previously adequate individual budget. It assumes given limits, available backing and a mature claim. It does not verify the contracts or derive EVM gas bounds. A shared sponsor would change the assumption about independent budgets.

The five proofs took 43.481 seconds of measured browser proving in total. The five calls carried 333,140 calldata bytes. Those calls plus the two root publications cost 55,964,943 gas. Deployment, sale, substitution and final burns are extra. The measurement file reports representative receipts by action, with repeated names taking the last receipt. Use the per-history firstGas field for first claims.

## What remains open

* **Resources.** Assignment releases 6 X earlier than separate collection, saving 6 times the time remaining until U in locked unit-time relative to leaving both escrows idle. A fresh supplier contributes 6 X and receives 24 Y. Relative to no supplier, 10 X remain locked either way. An ordinary bilateral assignment can also release collateral. No capital advantage over that baseline is established.
* **Observed disclosures.** Internal transfer statements set public asset and withdrawal to zero. Counterparties know their own transfers. Issuance, purchase policy, reserve changes, gas payers, timing, cash-out amounts, recipients and redemptions are public. The only funded series is obvious. Holders recovered without requesting a previous holder's key or transfer history. This list is a lower bound on disclosures because S03 proof hiding remains unproven.
* **Availability.** The harness controls every synthetic identity, uses separate browser contexts and relies on honest complete Anvil history, a trusted current block pin, root publication, gas and transaction inclusion. It simulates a missing relay after a send by making the recipient publish. It does not test a network partition, durable server restart, an independently operated ledger or power loss. Public exits use distinct gas accounts. A production receiver must also validate the series terms before treating a note as payment.
* **Next comparison.** Keep payment rights, gas caps, late collection and observer access fixed. Compare a direct bilateral assignment with an institution that privately finds a compatible earlier obligation across issuers. Measure the interval of collateral released, whose active consent the search required, and what a failed search disclosed. If bilateral assignment does as well, the proposed clearing institution has yet to earn its place.

## Reproduce

Run `(cd docs && LEAN_NUM_THREADS=2 lake build Noon)` for the budget and meeting theorems alone. `NoonDelivery.refuse_deferred_collection` checks the 55,000 limit against the two measured thresholds. The local browser exercise supplies those measurements separately.

Use the workshop's [combined S03 wallet](p3-native-browser.md), Lean dependencies and vault artifacts, local Chrome, Playwright resolvable from the web project, and Foundry with Osaka Anvil. Set SOLC to the 0.8.30 compiler if it is outside PATH and the default macOS svm location. From the repository root run

```sh
scripts/check-noon-delivery "$DREGGFI_WASM_OUT/dreggfi_vault_mt.wasm"
```

Omit the argument to use a combined build already in the web public directory. All funds, identities and time changes are local. The last JSON line contains all seven histories. Proof size, proving time and gas for proof verification can vary by run.
