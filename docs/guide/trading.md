# Trade from a program

A network can begin with these places to trade and with [markets of claims](markets.md). All of them are for test tokens. `GET /network` says `"markets": true` where they are, and `GET /markets` shows them.

| Place | How an order is filled | Request |
|---|---|---|
| The plain pool | At its price, in the next batch | `fission_order` at `/submit` |
| The concentrated pool | Whole, at your least or better, or not at all | `order` at `/market` |
| An order book | The same, against the offers of that one book | `order` at `/market` |
| The hall | Together with every order of its batch, at one price a good | `basket` at `/market` |
| The shielded pool | With the other private orders of its batch, at one price, out of a private note | [`/swap`](#a-private-order) |

An order goes to one venue. A program can compare venues by asking `/markets/quote` for the same input at each.

## Use another quote as a minimum

In the concentrated pool or an order book, enter the amount you want to give and open **Compare public quotes**. The wallet compares full fills for that amount at one slot. It leaves out routes that cannot fill within their price or proof limits. Each estimate includes the trading fee. The same network fee applies separately to either order.

1. Choose **Review** beside the venue you want to trade with. Stay on the current venue if it is already selected.
2. Choose **Use … as minimum** beside a competing quote. Check **You get at least** and the estimated difference. The wallet keeps the higher of your usual minimum and the other venue’s full quote.
3. Choose **Place the order**. The wallet checks both prices again and signs one order. A changed comparison requires a new review. To go back to your usual minimum, choose **Remove comparison**.

For example, a seller quoted 0.31 SOL with a 1% tolerance would ordinarily accept 0.3069 SOL. Using a second quote of 0.309 SOL raises the signed minimum to 0.309 SOL. It reserves no liquidity at either venue. An unfilled order can still cost the network fee.

If either quote comes from the shared book, check its full address, asset number and slot. The wallet opens the offers and balances against the signed state, then recalculates the shared quote for your side and amount before asking for approval. Other venues still show estimates. No quote reserves a fill.

On a shared book, **Activity** shows the difference from the saved quote when the wallet finds the signed fill in a verified batch. Wait for **Settled on Solana**. If you lose the reply, reopen the same wallet and check Activity before placing another order.

While you wait, **3 earlier batches pending** means the first unsettled batch is three places before yours. One proof can settle several batches at once. **Proof in progress** means a prover is working on a job that includes your batch. For a withdrawal, check the destination balance after settlement.

### Try the trade with three wallets

Two makers post four bids on an empty shared book. A seller buys tUSD from the concentrated pool and compares an offer to sell it back with the bids on the book. An order for 75.000001 tUSD needs all four bids, so the wallet declines it. The seller then sells 62.500001 tUSD across three bids using the pool quote as the minimum. The makers reopen their wallets, collect their proceeds and recover the unused part of each bid.

Follow [Build it](localnet.md#build-it) and [The web app](localnet.md#the-web-app) at the same commit. Use `VITE_SOLANA2_NODE=node npm run build` for the finished site. Start the following block at the repository root. It creates a separate local proof network, uses test funds and stops the network when the walk ends. Leave out any background maker so the wallets see only their own offers.

```sh
export SOURCE_COMMIT="$(git rev-parse HEAD)"
export SOLANA_SQUARED_BIN="$PWD/target/release/solana-squared"
export SOLANA_SQUARED_SBF_SO="$PWD/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"
export DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"
cd dreggference/web
npm install --no-save --package-lock=false playwright
npx playwright install chromium
DEMO_ONLY=shared_book DEMO_PATIENCE_MS=2400000 \
  node ../../scripts/browser-network.mjs --no-maker \
  node --test --test-reporter=spec --test-name-pattern='^shared_book:' scripts/demo-journeys.test.mjs
```

Look for the pool minimum, the book payment, four offers, one sale and four collections in the test output. The three wallets withdraw 0.1, 0.062499995 and 0.337162504 SOL to separate addresses. The test checks each payout against the published batch and the destination balance. It reads all three wallet balances and the fees left in the book at the same settled batch.

## What an order is

`provedPool` in `GET /state` is the plain pool, and `GET /markets` has the concentrated pool and the house's book. The batch prover combines the venue proof with a proof of the signed orders. Solana checks the resulting [batch proof](provers.md#when-more-batches-come-than-solana-takes-one-by-one).

- **Whose orders it takes.** Use an account under a one-time key. Sign `orders::Order::said` in `panzk/crates/panzk-orders/src/solana_squared/step/orders.rs` for the account's current nonce, naming the chosen market. Leave `signer_pubkey_hex` empty and put the encoded signature in `signature_hex`. Send `fission_order` to `/submit` for the plain pool. For the concentrated pool or the house book, send `order` to `/market` with the corresponding `venue` and omit `limit`.
- **One device at a time.** An order is signed for the account's current number and no other. Two devices that hold one account could sign two orders with the same one-time key. The ledger takes only one of them, but whoever sees both signatures may be able to forge a third until the ledger has passed that number. So the web wallet signs only under a key that the same device put there. A wallet that you have just restored changes its key twice before its first order, and draws each next key from sixteen. Two devices that do this at the same moment still meet about once in 256 times, so do not order from two at once.
- **How it is filled.** At the pool's price, in the next batch, or not at all where that is less than your `least`. The `fee` is paid either way, and the account's number is used up either way. The answer has `paid`, which is `"0"` for an order that was not filled.
- **How many.** Eight in a batch. The ninth is told to come with the next.
- **Batch limits.** Takers on the concentrated pool or the house book share one proof per venue. The concentrated pool has eight steps and the house book has sixteen. The shared book has its own three-offer limit. Each step reaches the next tick or price level, finishes the order, or does both. Compare the quote’s `proofSteps` with `batchStepLimit` in `/markets`. If the next order would exceed the limit, the node refuses it before spending its nonce. If the order exceeds the limit on its own, reduce the amount. If earlier orders used the room, try the next batch.
- **What is refused.** The concentrated pool and the house's book take orders and no offers or liquidity of others, so what they began with cannot be withdrawn. No order is taken that an Ed25519 key signed. The hall and claims are refused until their settlement is in the batch's proof.

## Who is on the other side

**The house** is a key that the network's operator has. It made the first liquidity, it has the offers of the first book, and it answers every batch of the hall in which somebody else has an order. It gives the test money too. A batch's orders are public before the batch is made, so whoever has that key could trade against orders it has seen. It is for test networks.

**What a trade costs.** The concentrated pool and the books charge `feeParts` in 10,000 on the SOL side, rounded up. That is the SOL you spend when buying or the gross SOL proceeds when selling. A quote has that taken off already. Beside it you pay the network the `fee` that your order names, filled or not. Nobody can take the books' fees out yet.

## The acts

Post JSON to `/market` with an `act`. It answers when the batch is certified. An `order`, a `quote` and a `dark_ladder_sweep` are signed with the account's one-time key.

| `act` | Fields | What is signed |
|---|---|---|
| `fund` | `signer_pubkey_hex`, `signature_hex` | The leg of your account that takes `gives` of the house's purse. Once an account, and good for one slot |
| `order` | `venue`, `owner_key`, `signer_pubkey_hex` (empty), `sell`, `amount`, `least`, `limit`, `fee`, `until`, `once`, `signature_hex` | On the concentrated pool and the house's book, `orders::Order::said` for the account's current nonce. The limit is a price that the venue may not be taken past: lamports for a million units in a book, and the square root of the price in Q64.64 in the pool. On a personal book, the leg of your account in the transaction that `personal::preview` makes, and `limit` is required. There `once` (optional, the account's nonce if left out) tells equal trades apart; other venues refuse it |
| `quote` | `book`, `owner_key`, `signer_pubkey_hex` (empty), `slot`, `ask`, `price`, `qty`, `fee`, `until`, `once`, `signature_hex` | The leg of your account in the transaction that `personal::preview` (`fission_lob/personal.rs`) makes of the offer, in a book of your own. A `qty` of zero takes the offer out. `once` tells equal offers apart as it does trades |
| `basket` | `signer_pubkey_hex`, `batch`, `limit`, `lots`, `sell`, `basket`, `salt_hex`, `fee`, `signatures` | For each of your accounts that pays, in the order of the goods, the leg by which it pays into the hall. A purchase is paid by your account alone, so it has one signature. A sale has one for each good, by the account that holds that good, and the first of them pays the fee too. With `note`, a private note pays for a purchase, and nothing is signed. `basket` is the first and the last good, `limit` a level of the hall's prices |
| `call` | | Nothing. The ledger then goes on until the hall's batch that takes orders now has closed |
| `collect` | `signer_pubkey_hex`, `deposits`, `takes` | For each asset, in an entry of `takes` with `asset`, `leave_hex` and `to_hex`: that the deposits leave the hall and that your account takes them |
| `dark_ladder_sweep` | `owner_key`, `signer_pubkey_hex` (empty), `delta_lots`, `max_quote`, `min_quote`, `salt`, `fee`, `signature_hex` | The leg of your account, by its one-time key. A positive quantity buys and a negative one sells |
| `root_book_settle` | `orders`, `scale`, `search_budget`, `signatures` | Exchange funded cash and goods together at the quoted prices |
| `dealer_fill` | `owner_key`, `market`, `signer_pubkey_hex` (empty), `number`, `kind`, `units`, `cost`, `fee`, `until`, `signature_hex` | The leg of your account, by its one-time key, in the transaction of rights numbered `number` with the bound dealer of the market of claims `market`: positive `units` of the claim `kind` bought for `cost` lamports, negative ones given back for them. Only where the dealer settles by proof; it is carried out when the batch closes |
| `venue_order` | `order`, `signature_hex` | `message_hex` of the answer to `POST /markets/quote` with `{"venue":"venue_order","order":…}`, by your account's one-time key. `order` has `address` (the venue), `owner_key`, `number`, `fee`, `until` and `action`: liquidity shares take `lock`, `burn`, `tick`, `endow`, `trade` and `residual`, a partition and its hall `mint`, `merge`, `redeem`, `bid`, `offer`, `clear` and `take` |
| `open_partition` | `terms` | Quote with `venue` set to `open_partition`. Set `feed` to the enrolled address and supply `cut`, `q`, `closes` and `deadline`. The ledger creates an empty issuer and hall. |
| `margin` | `order`, `signature_hex` | Quote with `venue` set to `margin`. Sign the unchanged account commitment and exact cash move with the one-time key for `owner_key`, valid through `until`. See [Funding a joint position](#funding-a-joint-position). |
| `publish_feed` | `issuer`, `pair`, `value`, `signatures` | For each of the two reporters that `pair` names, its `message_hex` in the answer to `POST /markets/quote` with `{"venue":"publish_feed","issuer":…,"pair":…,"value":…}`. Good for the next slot, before the market's end |
| `resolve_feed` | `issuer`, `number` | Nothing. The partition takes the value that the reporters published |
| `claims` | `of` | See [markets of claims](markets.md) |

`venue`, `book`, `owner_key` and `market` are roots: 32 bytes as four numbers. `sell` gives the token for SOL. `until` is the last slot that an order is good in, and the account's nonce makes it good once.

**Funded batches.** Read `rootBook.schedule` on `GET /markets`. In each channel, list a quantity per marginal price, then concatenate the channels in order. A null endpoint denotes cash. Send `{"venue":"root_book_settle","orders":[...],"scale":100,"search_budget":4096}` to `POST /markets/quote`.

* On a proof network, each order supplies `lots` and `accounts_hex`. List the cash account first, then one account per good in schedule order. Use a different one-time signing key for each account. The quote lists two to eight payment legs. A reserved balance needs a signature even when its net change is zero. For each index `i`, the key for `legs[i].account` signs `messages[i].message_hex` with that entry’s nonce. Put the resulting signature in `signatures[i]`. The list groups cash legs first and then the legs of each good. Two traders exchanging two goods can therefore require six signatures. Each signature covers all the payments and the clearing receipt.
* On a legacy network each order supplies `lots` and `signer_pubkey_hex`. Use one order per signer and 2 to 64 signers. The desk checks the ordinary trading account and the accounts numbered by good. Any missing destination account is created on receipt. Each signer signs the same `message_hex`.

Before signing, review the prices, fills, slot and account changes under `legs`. Recompute `markets::funded::plan(...).quote()` from the same local snapshot and compare the signing bytes. Fund the maximum cash and source goods for each order before the trade. Submit the same fields to `POST /market` with `"act":"root_book_settle"` in place of `venue` and the hex `signatures` in order. A changed slot or account nonce requires a new quote. The desk commits every asset together. A refusal leaves the balances unchanged. Orders in this route are public, including to the node running the packed solver. No one needs to disclose a private note opening.

**Venue shares.** Get the current tick leg from `POST /markets/quote` with `{"venue":"autopoietic_venue","address":"…","opening":true}`. The response includes the encoded `opening` and the projected `quoteSlot`. Use `{"act":"claims","of":...}` on `POST /market`. The `of` object takes `"do":"autopoietic_venue"`, `leg_hex` (the encoded venue leg), `salt`, `payer` and `fee`. Request `{"venue":"bearer_trade","of":...}` for the next slot's account signature. A tick advances the epoch and streams thin-depth rewards. Trades collect the keeper rebate automatically. A finalized relay needs the latest block and its evidence. A circuit improvement paying on the ledger names the finder's signer account created with the zero commitment and number zero. For a direct Solana prize, use `"do":"venue_prize"` and just the leg with the certified finder and `Above` payout.

Use `"do":"shielded_lp"` with the same fields and a `pool` bearer to hold the cohort shares as Pool5 notes. Supply the pool address, new commitment and encoded shield or spend proof. The opening uses the quote's ordered `keys`, including the two bearer balances. The funding account signs for reserves and fees. The share pool proves the matching deposit or withdrawal. Redemption first becomes available in the next epoch.

**The shared book.** On proof networks that support it, open the house book and choose **Start the shared book** to post the first offer. Later makers and takers use **Shared order book**. In `GET /markets`, look for `openSharedBook.address` before the first post and the entry in `books` with `shared: true` and `proofMode: "l1_proof"` afterwards. This account stays open when the last maker collects.

For the first offer, the wallet derives the book address from the installed book rules, asset, fee and minimum deposits. There is no existing balance to check yet. For later orders and collections, the wallet checks all 256 places, including the posting nonces, against the account at the reviewed slot. If the state changes, refresh and review again. Older nodes that omit reserves or posting nonces can show estimates only. Connect to an updated node on the same network to trade or collect. If you used the book only for a competing minimum, **Remove comparison** lets you trade at your other venue’s own minimum.

* To post, send `quote` to `/market` with the shared `book`, the current `nextOrderId` as `slot` (1 for the first post), side `ask`, `price` in lamports per million base units, and `qty` in base units. An ask deposits base. A bid deposits the quote cost rounded up. A new bid must be below all asks, and a new ask above all bids.
* Read `sharedMinimum` for this book. Both sides must satisfy `price × qty ≥ quote × 1,000,000`, and asks need at least `base` units. The defaults are 100,000,000 lamports of order value and 100,000 base units. A lower price increases the minimum quantity. Fills and withdrawals can be smaller.
* To take, quote `{"venue":"book","address":"…","sell":false,"amount":"…"}` at `/markets/quote`. Submit `order` with an explicit price `limit` and `least` output. The book takes the best price first and the oldest offer at a tie. One order can consume up to three offers, including a partial last fill. If the input needs a fourth, reduce the amount and quote again. A changed payout requires a new signature.
* Open **Positions and holdings** and select the numbered offer. Check both amounts under **Returned before fees** and the net **Balance change**. For a partly filled bid, you receive the tokens already bought and the SOL left over. If either amount changes before signing, review the updated offer.
* To collect, use **Cancel and collect** or **Collect proceeds**. Send `quote` with the original `orderId` as `slot` and `qty` and `price` set to zero. The maker receives all proceeds and any unfilled deposit together. A filled order stops trading immediately. Its receipt occupies one of 256 places until collection. A full book still accepts takers and withdrawals.
* Use a one-time account, leave `signer_pubkey_hex` empty, and send the nonce of the signing leg as `once`. The wallet signs the exact two-leg transaction, including the order, payout, fee and last valid slot. For a shared maker the signed receipt has slot zero in its first block and the order ID in its second. The node supplies the Merkle paths for the orders and receipts. Save the order ID even if the list is rearranged.

A reader starting from scratch can reconstruct the shared book from one row of `GET /markets`. For occupied slots, `maker` is a one-based index in `makers`, `orderId` is the stable receipt number and `postingNonce` is the maker’s account nonce when the offer was signed. Read the nonce as an integer from its decimal string. The `reserves` object separates available lamports and tokens from fees and withheld tokens. With a settled account opening for the same address, use `MarketsEnv::open_shared_book` to check the book, including its two roots and balances. If the snapshots disagree, obtain a matching pair before quoting.

A supported private FlowCurve batch can trade its residual against this book when it covers the amount owed in full and pays more than the other available routes. The clearing reports the book address in `sharedBook`. This route is unavailable on custody-only vaults. A frozen vault has no individual shared-order withdrawal in this release.

**A book of your own.** An offer rests in a book until somebody takes it or you take it out. A book has eight places, for offers of its own maker. Your first offer opens yours: ask `/markets/quote` with `{"venue": "own_book", "maker": "<your account>"}` where it will be, and sign a `quote` for that address. When your last offer is out, the book is closed, and the next offer opens another.

On a proof-settled network (`ownBookProofMode: "l1_proof"` in `GET /markets`), every maker `quote` or taker `order` on a personal book is its own two-leg transaction — the listing's bound proof leg (`lob-personal`) and the actor's one-time-signed leg — carrying an optional `once` word (defaulting to the actor's rising account nonce) so equal trades or reposted offers produce distinct transaction digests. Because the `open` (and `venues`) batch room holds 20 transactions and 31 legs with 8 new accounts/registrations, a single batch fits at most **15** personal-book operations (30 of 31 legs; at most **8** opening a new personal book, and fewer when other transactions share the batch). Each personal-book operation leaves one bound claim that the batch prover drains in its own recursive closing proof (one closing per operation, up to 15 closings per batch). An offer left resting in a personal book when a proof-settled vault freezes has no individual escape path until universal bound-program escape (`BoundLegBook` / `EscapeProgram`) is in use; takers are unaffected.

The concentrated pool's liquidity is what the network began with: the proof of its orders has no owner of a range in it, so nobody adds to it or takes it out.

**The hall** takes orders for a few slots and is resolved in the first batch after. Its answer in `GET /markets` has the prices, every order with what it got, and the certificate that no lower prices clear. The web app checks that certificate in the browser (`dreggference/web/src/chain.ts`). An order that you post as a `basket` is public from the moment it is paid for. What yours came to waits in the hall until you `collect` it, for as long as you like.

A batch of the hall takes 256 orders that buy and 256 that sell. When its side is full, an order that holds more (money, or goods) takes the place of the one that holds least. That one is passed over: `ended` in `GET /markets` has it with all it brought, and you `collect` it at once. The halls of the markets of claims work the same way.

**Sell a bundle.** `{"act": "basket", "sell": true, "basket": [0, 2], "lots": 3, "signatures": [a, b, c], …}` offers three bundles of the first three goods. You have each good in an account of its own, whose number is the good's `asset` in `GET /markets`, and each account pays in by a transaction of its own: so there are three signatures. What is not sold comes back when you `collect`.

**An order that nobody can read yet.** An order can be sent sealed in two ways. Where `/network` has `tickets`, use [an envelope under a ticket](#an-order-under-a-ticket): if its batch leaves it out, it stays sealed. Where `/network` has `sealers`, an order of the hall can be encrypted to the whole committee: `submit_blind_order` at `/submit`, made with what `/slot-keys` says. It is opened with its batch of the ledger, so send it in the last slot of the hall's batch, when no order can follow it. `call` brings the ledger there. Everybody sees who sent one, and after the batch what it was. Whoever makes that batch can [leave it out and read it all the same](consensus.md#sealed-orders).

## A private order

Check `flow` in `/network` and the venue's proof mode before submitting. On a proof-settled network the wallet requires `l1_proof`. The custody venue currently reports `circuit_checked` and refuses private swaps. On a supported venue, `POST /swap` takes an order funded by a private note. The committee opens the sum of a batch's orders. [Using Solana²](user-manual.md#what-a-private-order-is) says what happens to it step by step, and who sees what.

| Field | |
|---|---|
| `venueId` | The shielded pool, 32 bytes in hex |
| `until` | The last slot that the order is good in |
| `spend` | The proof that spends your note into the escrow note (`Spend::to_bytes`) |
| `flowCiphertext` | The order, encrypted to `flow.epochKey`: 88,200 bytes (`FlowOrderCiphertext`) |
| `epochKey` | Copy `flow.epochKey` from the pinned network. Use that key and the same ladder for encryption and proof generation |
| `flowAdmit` | Mandatory hex Flow admission proof for this ciphertext, escrow and spend. The node maps it to `flow_admit_hex`. A gated venue's credential presentation is separate |
| `payout`, `change` | The sealed records by which the wallet finds its notes |
| `keeperCap` | Omit for owner collection. This 210-byte opening reveals the side, lots, limit and payout details. Where `of.exit.legs` in `GET /state` is true, `/swap` requires it and producers can read it. Elsewhere use `/swap/keeper` only for explicit delegation. |
| `crowd` | Optional owner-bound crowd rule (`"private"` default = wait for at least 3 non-public orders, `"trade_now"` = owner-signed consent to clear with fewer than 3 non-public orders, or `"public_maker"` = public standing maker not counted toward `K = 3`). Bound cryptographically in `spend`'s binding so no node can alter it. |

* **The prices.** `flow` has `base`, `step` and `size`. Tick `t`, from 0 to 127, is `base + step * t` lamports for a grain of `size` units of the token, and a lot is 256 grains. The escrow holds what all the lots cost at your limit.
* **After sending.** HTTP 202 leaves the order unconfirmed. Keep the signed packet and the wallet's encrypted history. Check Activity for settled notes. A lost response or a missing window entry can still be followed by a payout. The [HTTP reference](http-api.md#following-an-encrypted-order) describes exact receipt matching and read-only polling for direct clients.
* **Waiting.** An included answer with `waits: true` reports the order resting in that batch. By default, committee members wait for at least three non-public orders (`K = 3`, not counting any `public_maker` standing maker) before giving a share of a sum; there is no silent fallback. When the wait runs out, the wallet tells its owner how many orders are in the window and asks whether to wait on, sign a `trade_now` order (warning that the others in the batch may work out their order), or take the note back with `POST /renew`. Watch `window` and `pendingFlowSettles` in `GET /state`. Expiry applies to an uncleared order. If `shut` is set, or the receipt says `waits: false, met: false`, the batch did not spend the note. To offer it again, first make a new note of it with `POST /renew` (**Take back** in the wallet): no note is in [two opened sums](consensus.md#what-a-sum-of-orders-tells), and an order of the old one is refused.
* **Owner collection.** On an owner-capable network a clearing can return `pendingSelfSettle: true` and `escrowCm`. A previously waiting order can also reach this state. Save the terms, destination, nullifiers and expiry locally. Match the escrow commitment to the first spend output and use its certified clearing parameters to prove both records. Send `{escrowCm, moneyRecord, goodsRecord, proof}` to `POST /flow-settle`. Both commitments come back as `money` and `goods`. The claim survives expiry. Collect even after a zero fill to get the escrow back.
* **Frozen vault.** For a recorded pending order use `solana-squared escape --manifest network.json --payer-key payer.json --flow-order file --to "$recipient"` to withdraw the SOL. On a custody vault `--goods` withdraws the token side, if the token is one of Solana's. The [private file](coded-escape.md) stays local. A custody vault uses certified rows from committee seats. A vault checking each leg uses a follower with the matching history (select it with `--from`). The latter can verify a withdrawal from an existing pending record but still requires a keeper for new orders.
* **Unattended collection.** With explicit consent use `POST /swap/keeper` with the same packet plus `keeperCap`. The receiving node saves the opening and removes it before forwarding the order. It submits the same payout proof later. If the node goes away the owner can still collect. For a vault that checks every leg use `POST /swap` with `keeperCap` instead. A successful fill there includes both commitments immediately.
* **What it costs.** The buyer sets aside 5,000 lamports per submitted lot, including when Solana checks every leg. Check `flowBuyLotFee` in `GET /state` before signing. The wallet includes this in the amount you approve. A batch that spends the order collects the fee once, even if the order fills only in part or is refunded. A waiting or rejected order whose note stays unspent pays nothing. Sellers pay no clearing fee. Collecting a pending payout costs no second fee.
* **What a quote means.** `POST /quote` returns a whole number of lots at the nearest ladder tick on your side of the public pool price. A buy budget includes the fee, and a sale must be in whole lots. The actual price and fill depend on the batch. If you change the number of lots, the fee changes too.
* **Where the money goes.** The third output of each spend commits to the fee, including zero for sales. On a venue with a reserve, total buy demand at tick zero determines the fee. When Solana checks each leg, the keeper proves the fee for each group of up to four orders against those commitments. The ledger adds the group totals. That output is consumed when the batch clears. The escrow and change remain separate. In `GET /state`, `cleared.flow.clearingFee` is the part of `settlerFee` paid by orders. The full `settlerFee` goes into `ledgerFees`.
* **What crosses with the pool.** The grains the orders lack of one another trade with whichever eligible venue pays most. The public pool keeps its own `poolFee`. Resting dark ladder liquidity and a self-funding venue can also fill the order at the full batch price or better. A self-funding venue's fee goes to its shares and pots (`cleared.flow.selfFundingVenue`, `venueFee`). What a crossing pays beyond the batch price builds `flowReserve`. Only a public pool crossing can draw from it. The reserve covers at most a hundredth of what is owed and never more than it has. The draw must be worth less than 5,000 lamports even at the ladder's highest tick. An account whose legs Solana checks directly has no reserve. Its crossing must pay in full and `cleared.flow.unclaimed` reports any surplus.
* **One limit.** The ciphertext can hold a step at each price. The capability has one side, one size and one limit, so that is what an order is.

Use a matching node, wallet and prover build. The web wallet uses `submitFlowOrder` and, for a pending payout, `settleFlowOrder`. It derives the quote locally because `POST /quote` discloses the side and amount. The embedded wallet collects automatically on return. The extension user can select **Collect payout**. After collection check the input nullifier and both output commitments in the certified state, then follow `l1_seq` in `GET /status` through the payout batch.

With the pool and Flow enabled, `solana-squared journey` sends two crossing orders. Its `build_flow_order` in `panzk/crates/solana-squared-runtime/src/journey.rs` constructs the spend and admission together. With [Commit-with-Vote](operating.md#when-the-inbox-falls-behind), voters commit to opening material for that exact batch. Quorum evidence allows the aggregate to open without another release round.

## An order under a ticket

Where `/network` has `tickets`, whatever you would post to `/submit` or as an `order`, a `quote` or a `basket` to `/market` can go in an envelope (`SealedGgEnvelope`) that nobody opens before more than two thirds of the committee have signed the inputs of its batch.

1. Make an Ed25519 key for this one envelope. `GET /ggm/ticket?owner=<its public key in hex>` gives a ticket that is used once, each member's key of it, and the members' word that the ticket is your key's (`lease`).
2. Check the digest of its `slab` against `tickets` in `/network`, or of a later slab that its committee signed it (`tickets::told_slab`), and each key against its member's root (`verify_all_ticket_columns`). Check that as many members as open an envelope signed the lease to your key (`tickets::given` does all of this). Without that, seal nothing: the node could have given the ticket to somebody else too, and would read your envelope by having theirs opened. The ticket is good until the slab's epoch ends.
3. Seal the action's JSON as `/submit` takes it and sign the envelope with your key (`Given::seal`). An act for `/market` is `{"kind": "market", "act": {"act": "order", …}}` there. Post `{"kind": "sealed_gg_envelope", "envelope_wire_hex": …}` to `/submit`.

**Offering an opening fee.** The anonymous form above has no fee payer. To pay for opening from a public account, include `payer_pubkey_hex`, a positive `fee` in lamports and `fee_signature_hex` together. Sign the bytes returned by `book::envelope_fee_message` with the payer's Ed25519 key. The message covers the network, exact envelope, amount, account, commitment, nonce and execution slot. A stale or incomplete offer refuses the envelope. An unopened envelope costs nothing. An opened one pays even if the contents fail. The debit happens before the inner action, so use the next nonce if the same account signs that too. This exposes the payer.

The answer comes when the batch is certified. An envelope that the batch left out is never opened, so take another ticket and send again. When no answer came, or one like 502, the envelope may still be opened later: sign the action for the new envelope at the same nonce as the first, so that at most one of the two runs. Read at that moment the account may have moved by the first one already, and a payment signed at its next nonce is paid a second time. When a member's key of the ticket is missing at the sequencer, the envelope is in no batch until that comes, and after a minute you are told; that ticket is still good. A private order goes to `/swap` and not into an envelope. On a network that settles by proof an envelope holds only what such a network takes without one.

## Forced submission on Solana

**Only a vault beside a verifier has this**, and no public network has that vault. Elsewhere nothing but a deposit can be forced.

Use the [vault inbox](operating.md#what-the-four-programs-do) for a forced request. For an encrypted envelope, authenticate the current epoch's Module-LWE key against the vault, encrypt without choosing an inbox position and post `ENQUEUE`. No `/ggm/ticket` reservation is involved. Track the assigned sequence until the consumed prefix passes it. A transaction can need a retry if another append wins the race, even though the encryption positions cannot collide. [Privacy](privacy.md#sealed-orders-and-single-use-ggm-envelopes) covers key erasure and what observers see.

## Limits

| | At once |
|---|---|
| Orders at one venue in a batch | 64 |
| Books with an offer in them | 64 |
| Ranges with liquidity in the concentrated pool, the house's among them | 256 |
| Orders of one side in a batch of a hall | 256 |

Where ranges or orders fill their places, the ones that bring most have them. What is over and not collected takes no place.

## Funding a joint position

### In the wallet

Open **Markets → Portfolio margin** on the same network as the other participant. Each of you needs a public Solana² account. The claimant can copy **Your Solana² account** here and give that address to the payer. Keep wallet recovery codes private.

Under **Plan a two-market payout**, choose two different public issuers. To create one, select **Open a public binary market** and choose an enrolled feed. You can open two markets with different cutoffs and deadlines on the same feed. Enter whole units for each outcome. Negative units pay the claimant, positive units offset that payment, and zero leaves the outcome out. You can compare the scenarios without opening a wallet. **Prompt cover** shows how much you would need if offsets arrived late. Only **At settlement** supports funding.

For example, suppose two markets on the same observation each pay 101 lamports per set. Enter −1 for **below 10** in A and −1 for **at or above 20** in B, with zero elsewhere. Separate reserves total 202 lamports. The two selected outcomes cannot both win, but one market can fail while the other wins. If A wins and B fails, B’s second outcome pays 51 lamports. The joint reserve is therefore 152 lamports. If both markets resolve at 25, the claimant gets 101 and you get 51 back.

**Before funding**, either participant can choose **Share a proposal before funding** under **At settlement**. Enter the payer’s public account for refunds and the claimant’s public account for payments. Select **Review proposal** to inspect the payout, then **Copy proposal link** to send the other person the draft. Anyone can make or read this unsigned link. It creates no escrow, reserves no funds and grants no authority.

Open the link on the same network, even in a fresh browser. Check the full issuer and feed addresses, thresholds, units, publication slots and deadlines. Read the **Failure** rows for either or both deadlines being missed. In the example, both failures pay the claimant 50 + 51 = 101 lamports and refund 51. The payer needs 5,152 lamports including the fee. If an issuer is missing, closed or changed, ask for a new proposal.

You can reopen a proposal after funding closes. **Positions with these terms** lists each matching escrow separately. The browser reconstructs the addresses from the parties, issuers, units and each position’s original terms. A listing alone cannot confirm payment. If no match appears, check Activity or use the direct position link before funding again.

1. **Fund.** Open the named payer’s wallet and revisit the link. Enter the claimant’s address from a separate trusted exchange with them. The address must match the proposal. You can also fund directly in the planner. While both issuers are open, select **Check funding**. Verify both accounts, the escrow, the last valid slot and the total debit including the 5,000 lamport fee. Approve those terms. If the reply is lost, use **Check this position** and check **Activity** before trying again.
2. **Share.** In **Your public positions**, choose **Copy position link** for the escrow you funded. Send that link to the claimant. Anyone can read the position. The link grants no spending authority. Wait for **Settled on Solana** in Activity to confirm your payment.
3. **Collect.** Open the link on the same network or find the escrow under **Your public positions**. In a fresh browser, restore your own wallet, then reopen the link. Check the escrow and both deadlines. Each unresolved issuer uses its own even split at its deadline. Once both outcomes are final, either person can select **Check payment** and approve their positive share. Collection is free. The other person can collect later, even if you close your browser.

After recovery the wallet may change its signing key before making a payment. A key change leaves your account address and balance unchanged. Review the payment again after each change. A zero share needs no signature.

### Through the API

On a recursive venues proof network with `marginShape`, select two different open binary issuer addresses in `GET /markets` under `bearerPartitions`. Each must have a registered proof key. Two cuts on one feed can reduce collateral. Either market can still fail independently and pay the even split.

Send `POST /markets/quote` a body with `venue` set to `margin` and an `order` containing `owner_key` (the four words of the payer address), `until` (the last slot for the signature), and `action`. For funding, use `do` set to `fund`, `markets` (the two issuer hex addresses in order), `coef` (two rows of two signed integers, in leg order), `claimant` (another public account in hex), `salt` (four fresh words), `fee` and `posted`. Start with zero for `posted` to preview, then repeat with the exact positive amount. Check the keys, terms, fee and debit before signing. The payer receives any refund.

Submit `act` set to `margin`, the same `order` and `signature_hex` to `POST /market`. Match the returned `home` to `marginPositions[].address` in `GET /markets`. Open `#/markets/portfolio/<home>` using its hex or base58 address. Wait for settlement. A quote alone does not fund the escrow.

After both issuers resolve or reach their deadlines, either beneficiary can quote and sign a fresh order. Use that beneficiary's `owner_key` and an action containing `do` set to `release`, `escrow_hex` and `only` set to `claim` or `refund`. The first payment proves both issuer payouts. A positive remainder stays locked for the other account, which uses the same release API to collect it without another feed reading. Releases charge no fee. A zero share needs no signature. Only posted collateral is payable. Do not send extra funds directly to an escrow.
