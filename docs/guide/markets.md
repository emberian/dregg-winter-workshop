# Markets of claims

**Check the action before you trade.** A market can list a price, a dealer or a hall. A price alone gives you no trading rights. A registered dealer can fill a public bearer order when its own `proofMode` is `l1_proof`. The node still refuses the private claim trades and portfolio operations described below.

## Open a public binary market

Go to **Open a public binary market** on a claims page, or visit `#/markets/new`. A proof network needs an enrolled reporter feed with time left for orders. Check the three reporter accounts and the publication slot. Pick a positive integer cutoff, set price, order close and resolution deadline. **Review market** shows the two accounts that will be created. **Open public market** submits the terms. Share the hall link with a second participant who wants to bid.

Opening creates an empty issuer and a single trading batch. It needs no key or funds and gives the opener no control over either account. The terms are permanent. A holder pays for complete sets at the issuer. The hall matches existing claims and takes up to eight orders. A funded one-time account can place a public bid. A bid can remain unfilled and collecting it takes a separate action.

**What determines the payout.** Two of the three enrolled accounts must sign the same integer in the publication slot. They may report a wrong value. The proof checks their authorization and the ledger observation. It establishes no fact about another chain. Below the cutoff the first claim receives the whole set price. At or above it the second does. If publication is missing or the market is still unresolved when its deadline begins, each claim receives half, with the odd lamport going to the second. Markets on one feed can have different cutoffs and deadlines. Each needs its own resolution.

### Through the gateway

On a [local proof network](localnet.md) configured with `--bearer-feeds`, set `NODE` to the gateway URL including any mount. This example uses the first available enrolled feed and closes orders at publication. Use integers for request amounts, in lamports for `q`. Leave at least one full slot for orders after creation and at least five slots between publication and the deadline.

```sh
snapshot=$(curl -fsS "$NODE/markets" | jq -e '.ok')
terms=$(printf '%s' "$snapshot" | jq -ce '
  (.slot | tonumber) as $slot |
  first(.bearerPartitions[] | select(.participantOpened == false and
    .proofMode == "l1_proof" and .hall.proofMode == "l1_proof" and
    .feed.rule == "two_of_three" and .feed.value == null and
    (.publicationSlot | tonumber) >= $slot + 3)) |
  (.publicationSlot | tonumber) as $time |
  {feed: .feed.address, cut: 250, q: 1000001, closes: $time, deadline: ($time + 50)}')
jq -cn --argjson terms "$terms" '{venue:"open_partition", terms:$terms}' |
  curl -fsS -H 'Content-Type: application/json' -d @- "$NODE/markets/quote" | jq -e '.ok'
```

Check the feed, reporters, timestamps in slots, issuer `address`, `hall` and `failurePrices` in the quote. For this set the failure amounts are 500000 and 500001 lamports. To submit those same terms, run

```sh
jq -cn --argjson terms "$terms" '{act:"open_partition", terms:$terms}' |
  curl -fsS -H 'Content-Type: application/json' -d @- "$NODE/market" | jq -e '.ok'
```

Check `GET /markets` again. Find the exact issuer in `bearerPartitions[].address` and the quoted hall in its `hall.address`. If a reply was lost, check both addresses before trying again. A listing confirms what the node reports. Check the account openings against a settled root for L1 evidence. The network keeps up to 64 bearer partitions, including the enrolled templates. A second opening with identical terms fails.

Use the issuer for `venue_order` mint, merge and redeem actions, and the hall for bids, offers, clearing and collection. Both need the holder’s one-time signature. Use the issuer address when composing markets. The `basisOf` field identifies the template page. It has a separate account and payout rule.

## Read a Base price

Open **WETH/USDC on Base** on a network that lists this feed. The observation is for one Base block. The opening slot and deadline are on Solana². The Ethereum checkpoint is the block hash the account pinned when it opened. Later changes to the network’s checkpoint list leave this account unchanged.

The feed holds no funds and accepts no orders. When the price settles, the page shows USDC per WETH and how the rule divides the total weight across the outcomes. If the deadline passes without settlement, the weights split evenly, subject to integer rounding. You can read the same fields through the [HTTP API](http-api.md#clearing-venues).

## Sets and legs

A market of claims takes money in and pays all of it out. Whoever puts in the price of a set gets one claim on each *leg* of the market. When the market has its number, each leg is paid by a rule fixed at the start, and the legs together are paid exactly what the set cost. So nobody owes the market anything, nobody is asked for more, and nobody is liquidated.

| Market | Its legs |
|---|---|
| Ranges | one for each range of a number; the one that the number is in is paid all |
| Tranches | a value paid out from the bottom up |
| A loan | lenders first, out of the collateral, at the price on the day; the borrower has the rest |
| A forecast | smooth bumps along a scale; those near the number share the set |

## Rules that read chain state

The number of a market is a function of the states of chains, and the function is in the market's key. Whoever can show those states settles the market, and nobody signs for it.

* **What is read.** 256 bits of a state: a block of an account's record in a ledger of this kind, or of what the account commits to; 32 bytes of a Solana account's data; a storage slot of an Ethereum contract. A number is made of these bits: a word, a ratio of two reserves, or the square of the root that a pool keeps.
* **When.** At a window of slots, evenly apart.
* **What is asked.** The last value, the mean, the least, the most, whether a level was ever touched, or how often the value was inside a range.
* **Together.** The median of several such questions; the cell of two of them; or one of them *given* another, with one more leg for when the condition fails.

A receiver checks an opening under a root that it holds because it follows that chain itself: the ledger's settled roots, the bank step of a Solana slot whose receipt it received, or a block under a final head of Ethereum.

What that gives is proved in Lean:

| Theorem | Says |
|---|---|
| `PartitionMarket.settlement` | The outcome is the number that the rule makes of the chains' history, or that nobody showed it in time. The legs are paid what a set cost, and the hoard is what the claims are paid, to the atom |
| `payout_is_of_state` | Two runs settled by people who saw different parts of one history pay every leg the same |
| `anyone_settles` | Whoever knows enough settles the market, and nobody can say another number after |
| `touch_needs_one` | That a level was touched takes one slot, before the window is over. That it was not takes all of them |
| `off_condition_ignores` | When a condition fails, nothing of the other question is asked or waited for |
| `readings_agree`, `accounts_agree`, `words_agree` | One place of one root has one value, for ledgers, Solana and Ethereum, or two of the strings that were hashed on the way have one hash |
| `MarketBridge.beacon_finalized_markets_agree` | Verified Ethereum Beacon light-client receipts (`receipt_to_market_evidence`, `ethStep_to_market_evidence`) bridge directly into `Solana.MarketAccount.Evidence`, so two receivers evaluating any multi-chain rule across `.evm`, `.solana`, and `.ledger` feeds settle on one 256-bit number, or exhibit an explicit collision |

The public binary markets above read a ledger account whose value comes from the named reporters. For those markets the evidence establishes what the reporters published.

## How the ledger evaluates a claim

The local examples below use the price of the network’s concentrated pool. Every node reads that price under the ledger's root after each batch that a market asks for. In the first batch where this is enough, the ledger settles the market by itself. A market whose window did not come about by its deadline pays each leg an even part.

Two of the first markets show what a path can say:

* *Whether SOL falls by a tenth* looks at forty batches, five apart, and ends at the first that is there.
* *Where it ends if SOL rises by 5%* pays by the price at its end if the level was touched before, and its last leg if not.

A price that somebody can move for one batch is a poor number for a large market. The mean over many batches costs more to move, and the median of several pools more again. How much is for whoever opens the market to judge: the rule says which states are read, not that they are fair.

## The legs trade in the market itself

The private claims design has a hall in the same account as its hoard. The public binary hall above has a separate account and a single batch. Orders for a leg, or for legs that are next to each other, meet there in batches of three slots, at one price a leg.

* **Nobody has to sell.** What buyers of different legs pay together makes new sets. A lender and a borrower who never met each pay for their own leg, and the market makes the loan. Whoever sells every leg of a set gets the set's price, and the market takes the set back.
* **The prices are a forecast.** The legs' prices of a batch add up to what a set costs (`PartitionHall.prices_add_up`), so each is the share of a set that people paid for that outcome.
* **What an order holds.** To buy is to pay in the most that it may cost, and to sell is to spend notes of the legs into the order. What it comes to waits in the hall until its owner takes it out: lamports, and notes that say nothing of whose they are.
* **What nobody would have.** A limit of 101 hundredths of a set is at any price: the order pays the whole of a set at most and is filled for certain. When nobody then takes the other legs even for nothing, they are stranded in the market. At the outcome they are burned: the lamports that they would have been paid stay in the account for good. Nobody receives them, whoever opened the market (`PartitionHall.stranded_residual_burned`, `no_founder_sweep_option`).
* **The end.** With the outcome the hall closes. An order that still waits goes back as it came, ten slots after its batch.

The account has at every moment what its notes, its hall's deposits and its stranded legs are paid, and what was burned, to the lamport (`port_is_everybodys`), and every deposit can leave without anybody else (`every_deposit_leaves`).

## Several markets at once

A *program* is what somebody wants to be paid: claims, their sums, differences and multiples, over several markets. It is held as claims alone, over just as many whole sets as its shortest leg needs, so what it can lose is paid in at the start (`Portfolio.held_worth`, `never_below`).

One transaction makes the sets in all of its markets, for one signature. One transaction redeems its claims in all of them, for one payee. The ledger does the whole of a transaction or none of it.

**Cross-market polytope margin netting (proved in Lean, not yet active on Devnet).** `PanZk.Zkvm.PolytopePortfolioVault` extends per-market separable cover to a single collateral vault across markets that read shared `MarketRule` feeds:

* **Joint outcomes with explicit failure rows (`JointAttainable`).** Every market may settle to its rule's value on a shared chain history *or* to `failure` (if nobody supplies evidence before deadline), so long legs hedge short legs only through their failure-row floor while mutually exclusive short legs net directly.
* **Zero liquidation & unilateral holder exit.** Along every valid run, collateral covers every remaining joint outcome with no margin calls or liquidation steps (`polytope_vault_zero_liquidation`), every claim holder can exit alone (`polytope_holder_unilateral_exit`), and multi-strike portfolios strictly beat separable cover (`polytope_strictly_beats_separable_cover` — e.g. four bands over one price require one set instead of four when failure pays sold legs nothing).

### Settle a portfolio in cash

A node with claims markets can hold a single deposit against a signed portfolio. This pays one net claim when **every** market has an outcome. A market that reaches its deadline unproved contributes its actual even payout, including integer rounding. A market still waiting for evidence blocks settlement, even when its coefficients are all zero.

1. Ask `POST /markets/quote` for `venue: "portfolio_margin"` with `markets` (ledger keys in order), `coef` (one signed row per key, one coefficient per leg), `prompt`, `salt` and `destinations`. Use the same inputs for `do: "polytope_cover"`, plus the quoted `posted` and `cert_hex`, the `payer` and the `fee`. The payer authorizes the escrow address and pays the fee in addition to the collateral. The address commits to both recipients through `positionHex`. The Rust client types are `polytope_margin::settlement::{Position, Cover}` in `panzk-zkvm`.
2. Find the escrow's hex address under `polytopeCovers` on `GET /claims`. Ask `POST /markets/quote` for `{"venue":"polytope_settle","escrow_hex":"…"}`. Multiply each final leg payout by its signed coefficient and add across markets. The amount below zero is `liabilityOwed`. The owner gets `posted - liabilityOwed` as `excessCollateralRefund`. Direct L1 gifts to the escrow before settlement go to the owner separately as `extraLamportsReturned`.
3. Check each quoted account credit and its `messageHex` against the expected transaction and next slot using `markets::leg_message`. Each receiving account signs its credit. Use one receipt per entry in `accounts`, in order. A repeated account receives one combined credit. Notes need no signatures. If the slot or nonce changes, get a fresh quote and signatures.
4. Submit `{"act":"claims","of":{"do":"polytope_settle","escrow_hex":"…","receipts":[]}}` to `POST /market`. For account credits, put `{"signer_pubkey_hex":"…","signature_hex":"…"}` in the array for each signer. The zero-fee transaction pays all credits, empties the escrow and marks it settled. A second close fails. The node retains up to 64 covers and replaces only closed records.

**Each side can take its own share.** A credit to an account is signed by that account, so a settlement of both shares needs both signers in one slot. Neither has to wait for the other: add `"only": "claim"` or `"only": "refund"` to the quote and to the act, and the transaction pays that share alone, with the one receipt of its account. The escrow keeps the other share (`lockedLamports`, `paidAlone` under `polytopeCovers`), and the same share is not paid twice. Whoever is owed the rest settles without `only`, with its own receipt, and that closes the escrow; when nothing is left to pay, anybody closes it with no receipt. Lamports that came to the escrow from L1 leave with a refund that leaves no claim behind it, in a settlement of both shares or of the refund after the claim. A refund that goes first is the refund exactly, and such lamports then stay in the closed escrow.

For an account payer and a claimant who wants a note, the funding instructions look like this.

```json
{
  "destinations": {
    "claimant": { "note": { "payment_address_hex": "…" } },
    "refund": { "account": { "signer_pubkey_hex": "…" } }
  }
}
```

Account destinations must already exist. Each positive account credit needs a receipt for the same slot, so choose notes if the recipients cannot sign together. An account refund must identify the funding account. Omitting `destinations` makes an account cover self-held. A note payer must specify a refund payment address because its source account is the shared pool. Funding instructions and settlement amounts are public. The shielded pool publishes a record for each new note so its recipient can find and spend it.

The CLI uses the same quote and submission endpoints. Omit the receipt argument for an all-note settlement.

```sh
solana-squared polytope-settle --network network.toml --escrow "$ESCROW" --quote
solana-squared polytope-settle --network network.toml --escrow "$ESCROW" --receipt "$PUBKEY:$SIGNATURE"
solana-squared polytope-settle --network network.toml --escrow "$ESCROW" --only claim --receipt "$PUBKEY:$SIGNATURE"
```

For a self-held account cover without explicit destinations (including older deposits), `needsOpening` is true. To open it, pass `--legacy position.json` with the original `salt`, `coef` and `prompt` for both commands. The HTTP equivalent is the `legacy` field. Older note deposits without a committed refund address cannot identify the wallet entitled to the refund.

## Dealer quotes and settlement

A dealer has one inventory balance per claim leg and one payout row per state used for pricing. The two counts can differ. A binary market normally has two balances and three rows because failure has its own payout. Check `inventory`, `stateCount`, `subsidy` and `potential` on the dealer under `GET /claims`. A complete set changes the cash backing by one set and leaves the dispersion fee unchanged.

New dealers take 2 to 64 legs. Knot curves use the market's settlement grid, up to 256 prices. A forecast with at most 511 integer price points uses all of them. For loans, the dealer advances directly to each price where a lender's integer payout changes. If the complete grid would exceed 511 price rows, the dealer uses the categorical envelope, one row paying each leg in full. Each of these grids also includes failure. Existing dealers retain their original rows.

Read `proofMode` on the specific venue before submitting an order. `circuit_checked` means the node runs the checks locally. A proof-settled vault needs `l1_proof` for that operation. An account created with an older key keeps that key even when the node has the new books.

A bound ladder sweep changes the cursor and both reserves while keeping every resting lot in place. Posting a lot and tapping one out are separate operations. The LP epoch book accounts for fee and reward growth between changes of depth. A quote for a relay or a compiler improvement by itself authorizes no payment.

## Liquidity rewards and feed tips

A node with markets publishes these views under its mount, such as `/node` or `/play/node`. Check the vault and anchor of each mount to identify the ledger. `GET /markets` lists the Q62 spline samples in `claims[].dealer.nurbsDensity`, reversible depth in `darkLadder.bins`, cash escrows in `polytopeCovers` and public venue summaries in `autopoieticVenues`. An empty venue list means none have opened. A missing list means the node predates the gauge API.

Copy a venue's hex `address` from that list into a read-only `POST /markets/quote` request. For example, to price the redemption of three shares issued in epoch two, send

```json
{"venue":"autopoietic_venue","address":"<venue address>","position":{"epoch":2,"shares":3}}
```

Omit `position` to discover the available cohorts and feeds first. Add `"tip":{"feed":0,"block":123}` to check a particular finalized block. The feed index starts at zero. Amounts in the reply are decimal strings. No wallet, note opening or signature is needed. The node sees any epoch and quantity you enter.

* `venue` describes the committed books at `slot`. `lockedDregg` counts the network bond mint, and `lockedReward` counts the configured reward asset. They can differ. The two Q62 sums track fees and rewards separately. The reward sum in `reward_per_share_x64` is the same value scaled by four.
* The rest of the answer projects the first move at `quoteSlot`, after the epoch change and liquidity payment. A locked position has a value but zero claimable fees and rewards. Redemption also returns its share of base lots, quote reserves and any dealer claims. Ownership is checked when spending.
* Each feed's `claimable` prices proof of its `finalizedTip`. It is null without a newer eligible tip. The `fullRefresh` cap can exceed the payment for the actual advance. Every update needs valid evidence. Liquidity and relayers draw on the same budget, so these independent quotes cannot be added together. The circuit prize is per unit of weight saved. The batch keeper payment is further limited by the trade's fee.
* With `"opening":true`, the reply includes the public venue leg as hex for offline inspection. The standard view omits the circuit bytes.

If the network starts without a funded demo house, `seed-demo` skips the gauge and portfolio cover. Check `GET /markets` for the positions actually present on your network.

## From a program

`GET /markets` has them under `claims`: each with its shape, its legs, what it asks and what it came to. `of` is what the account's key in the ledger is made of, so a client makes that key itself and compares (`Claims::key` in `dreggference/web/wallet-ext/wallet-wasm/src/claims.rs`).

| `POST /markets/quote` | Answers |
|---|---|
| `{"venue": "claims", "address": …, "at": […]}` | what each leg is paid at each of these numbers |
| `{"venue": "claim_hall", "address": …, "basket": [0, 1], "sell": false, "limit": 40, "lots": 2}` | the prices, and how much of this order would be filled, with what is in the market's hall now. `limit` is in hundredths of a set, 101 at most |
| `{"venue": "claim_notes", "address": …}` | every commitment, nullifier and sealed record. A wallet finds its own notes in them |

The request form for `POST /market` is `{"act": "claims", "of": {"do": …}}`. On a network that admits finality markets, `open` accepts only a canonical single-block Base WETH/USDC observation. The node checks for an existing market on the same terms first. Changing the display name alone keeps the same terms.

The table describes the underlying ledger operations. Only `open`, `follow` and `show` can pass the node’s admission check for `act: "claims"`. Public dealer fills use a separate `dealer_fill` action.

| `do` | What it does | What allows it |
|---|---|---|
| `split` | Pays for sets of one market or several, and makes a note of each leg | The payer's signature on its leg, or the spend of a shielded note; and a proof for each market that the notes are what was paid for |
| `pay` | Turns a note into others of the same leg | The note's spend |
| `merge` | Gives whole sets back for what they cost, before or after there is a number | A spend of a note of every leg, and the signature of the account that is paid |
| `redeem` | Gives legs of one market or several for what they are paid | A spend of each note, and that signature |
| `bid` | Pays for an order in the market's hall | The payer's signature on its leg, or the spend of a shielded note |
| `offer` | Puts legs into an order to sell | A spend of a note of each leg |
| `take` | Takes out what an order came to | The signature of the order's key on the transaction, a proof that the notes are those legs, and the signature of the account that has the lamports |
| `polytope_cover` | Locks the verified cash margin for a portfolio | A margin certificate and the payer's signature or note spend |
| `polytope_settle` | Pays the net liability and releases the remaining cash, both or `only` one of them | The final market states and a receipt from each account credited in it |
| `open` | Creates a read-only Base observation account | A future opening slot, canonical terms and a configured Ethereum checkpoint |
| `follow` | Adds a chain header or rollup anchor that a market needs | Evidence under the pinned checkpoint |
| `show` | Supplies the price observation | Account and storage proofs for the specified pool and block |

The types are `claims::Act` and `ClaimsConfig` in `panzk/crates/solana-squared-runtime/src/claims.rs`. A network has 64 markets at once. A finished market can give its place to another once only burned funds remain and all covers referencing it have settled. A market here looks at 64 batches at most.

## What is seen

How many sets there are, how many of which leg are given back or redeemed and where to, and that something was paid. Not whose claims they are, nor what is paid from one holder to another.

An order in a market's hall is seen whole: its legs, its limit, its size, the key that takes out what it comes to, and what that is. Not whose notes a seller spent, nor where the notes go that a buyer takes out. A key made for one order says nothing of the next.
