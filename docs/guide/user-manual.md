# Using Solana²

For whoever has money here or thinks about it: a visitor with a tenth of a SOL, a trader, a fund, somebody who provides liquidity or proves. It says how the system fits together, what each way through it shows of you, and what happens at each step. The other pages say how to run and build the parts.

**Check your network first.** Nothing here holds money of value, and nobody outside has audited it.

| Network | What works there |
|---|---|
| Public Devnet, [solsqrd.dregg.pro](https://solsqrd.dregg.pro/) | Public accounts: open one, add SOL from Solana, pay, withdraw. Solana checks a proof of each batch |
| Playground at `/play/node` | Check which ledger the site serves here before you use it |
| [A network of your own](localnet.md#start-it) | Check the programs and wallet installed with the network |

**Check the vault and anchor.** Compare `vault` and `anchor` in `GET /node/network` and `GET /play/node/network` with the manifest you trust. Both paths can serve the same ledger. The page name alone tells you nothing about where your funds will go.

Every network made by the current node settles by proof. In the chosen node's `GET /network` response, expect `settledBy` to be `"proof"` and `l1Proved` to be `true`. Stop if either field is missing or differs. Check `flow` for the private order key, `tickets` for the digest of the first ticket slab and `credentials` for credential support.

## The system on one page

**On Solana** a vault holds the SOL. It keeps the settled state root and an ordered queue of deposits. On public Devnet it is the Rust program `solana_squared_sbf.so`, which checks each batch's proof itself and holds the producers' stakes too. No theorem is about that program. [There are others](architecture.md#two-kinds-of-vault), and what gets out of a stopped vault differs between them.

**Off Solana** a sequencer or a group of producers makes batches. Committee members sign the inputs and release shares for the sealed actions in a locked batch. Provers show that the ledger followed its rules. The vault checks the proof itself or checks a receipt from the verifier beside it. Committee signatures alone cannot settle a batch.

**With you** are your keys, in a browser wallet or the extension. The wallet signs and makes private note spend proofs on your device.

| What the operators do | What that means for you |
|---|---|
| Certify a batch that spends without authorization | The batch still needs a valid proof under the vault's rules |
| Omit a payment or withdrawal from a batch | You may have to wait or submit it again |
| Leave a deposit waiting in the Solana queue | Once the deadline passes, the vault refuses a batch that leaves the deposit waiting. Once the vault freezes, `reclaim` returns a deposit that no batch took |
| Stop producing batches or withhold the data | [Recovery](#g-leave-and-leave-when-everybody-is-gone) depends on the data you kept and the [exit paths your vault supports](architecture.md#what-you-keep-when-everybody-is-gone) |

**You cannot force a withdrawal.** Whoever makes the batches can leave yours out for as long as they go on. Others can prove and settle a batch that the producers have certified, and cannot put anything into one. The queue on Solana takes deposits. Only a vault beside a verifier has a [force window](operating.md#when-the-inbox-falls-behind), and no public network has that vault. Whoever holds the upgrade authority of the programs can change every rule.

**Proved**, of the rules: no asset is made or lost but by what crosses (`supply_gains`), an account changes by its own key, a change of key that it agreed to, or a deposit (`vkAccount_needs_its_key`), and a queue entry is taken in or returned (`taken_or_returned`). [Architecture and trust](architecture.md) has the rest, and what is not proved.

## Choose your way

| Way | For whom | What it hides | Where it works |
|---|---|---|---|
| Public account | Payments that may be seen, first steps | Nothing | Devnet and every other network |
| Private notes with a private order | Trade from a private note | Individual amounts and limits, subject to what the batch sum reveals | A network with `flow` and compatible settlement |
| Private notes through relays | The same, without your IP address | Also who asks, from the node | A network whose manifest names two relays |
| Sealed envelope | Something that must not be front-run | What it is and who sent it, until its place is fixed | A network with `tickets` |
| Order from Ethereum | Whoever has ETH and no SOL | Nothing until the money is in a note | Not deployed anywhere |

**Who can read your private order depends on the vault.** Where the vault checks proofs itself, as on the Devnet network of several producers, every producer is given its side, size and limit, and an order without them is refused: it is private from the public and not from the operator. Where the wallet collects, it sends an encrypted order and keeps the opening on this device. A batch still reveals the combined orders. In a two-order batch either trader can subtract their own to find the other. Giving a keeper the opening lets it read your order and pay you while you are away. [How to choose and collect](#what-a-private-order-is).

### Who sees what

| What you do | Before the batch | While it is made | For good, in published data | At the network layer |
|---|---|---|---|---|
| Pay from a public account | The node: all of it | The same | Accounts, amount, time | The node: your IP address |
| Pay into a private note | The node: all of it | The same | Which account paid, and how much | The same |
| Private order | The page and wallet, and every producer where the vault checks proofs itself; elsewhere a keeper you allow | The committee opens the batch sum | Sum, price, count, public pool trade, commitments and the link between escrow and payout | The node, unless you use relays |
| Take SOL from a note to Solana | The node: address and amount. Not whose note | The same | Address and amount | The node, unless you use relays |
| Sealed envelope | Its length and ticket | Opened after a quorum locks the inputs | What was in it, if it was opened | The node, unless you use relays |
| Envelope that was left out | Its length and ticket | Stays sealed | Nothing | The same |
| Trade at a door with a credential | As a private order, and the attributes that the door asks for | The same | Those attributes. No tag that links two trades | The node, unless you use relays |
| Deposit on Solana | Everybody | Everybody | Your Solana address, the account, the amount | Solana's RPC: your IP address |

[Privacy, path by path](privacy.md) has each of these in full.

## A. Open an account and bring SOL in

**1. Make a wallet.** On the site choose **You** and press **Open an account here**, or open a wallet with a passkey or with your Solana wallet. The browser extension, the Cipherclerk, is built from this repository; no store has it.

| Your wallet is of | If you lose the device | If the network ends |
|---|---|---|
| A recovery code of 72 letters and digits | The code opens it anywhere | Keep the code and settled proof data |
| A passkey | It is there if your passkey manager has it elsewhere. There is no code | **Frozen exit** on the same site takes out your account, its private notes and unclaimed payment links ([how](following.md#leave-from-the-web-wallet)). No command does it by itself, so if the site goes, the way out goes |
| A passkey that can only sign | You need the recovery code, which you see when you make the wallet. This browser stores the wallet, and the passkey does not encrypt it | Keep the recovery code and settled proof data |
| Your Solana wallet | The same Solana wallet makes it again | Keep the recovery code and settled proof data |

So for more than pocket money use a recovery code, and save it before you add anything.

A wallet that you open on a second device changes the account's key before it signs anything else. Do not pay or trade from both devices at the same moment ([why](trading.md)).

**2. Know what signs.** On Devnet your account is under hash-based one-time keys. Each signs one message, and the wallet changes them for you. A quantum computer that breaks Ed25519 does not break them. Your Solana address is an ordinary Ed25519 key all the same.

**3. Add SOL.** A new account asks the faucet for test SOL by itself. To bring SOL from Solana, open **You**, then **Payments** and **Add SOL**, where your Solana wallet signs one deposit. **Move SOL** moves what lies at the wallet’s own Solana address. From a shell:

```sh
solana-squared deposit --manifest network.toml --payer-key solana.json --to <your account> --lamports 5000000
```

The lamports wait in the vault's queue until a batch takes them in. If none does before the vault is frozen, `reclaim` gives them back to the key that paid, or to the address that `--refund-to` names. **Make the account first**, and check the address. What you sent before is yours when you make the account. What you send to a mistyped address is somebody else's or nobody's.

**A [wallet of three devices](http-api.md#a-wallet-of-three-devices)** requires `programCalls` in `GET /network` to be `true`. Its terms fix the three device keys, spending limits and one Solana payee. One or two devices can pay within their limits. All three can pay beyond those limits. You cannot replace a lost device on this wallet. **Withdraw while the network still settles batches.** After the vault is frozen, all three devices together can withdraw all that is left to the wallet's address, if the network's receipt program supports it. Networks deployed before this withdrawal existed do not, and the page tells you before you sign. [How it goes](following.md#leave-with-a-wallet-of-three-devices).

**From Ethereum, without SOL.** You would lock ETH in an escrow with one transaction. A solver makes your deposit on Solana and is paid the ETH, and your wallet moves what arrived into a private note. **This cannot be used.** No escrow is deployed on Ethereum or Base, and no solver runs. The escrow's gate checks a certificate of Solana's validators, and takes the word of one authority for which orders were filled. [Orders from Ethereum](ethereum-orders.md) has the contract and what is proved of it.

## B. Hold SOL in private notes

A note (`DRGPOOL5`) is an amount with an owner, of which the ledger keeps only a commitment. A spend shows a nullifier, and a proof that some unspent note is yours and that the amounts add up. It does not say which note.

1. **Pay in.** The wallet's public account pays lamports into a note of yours. Everybody sees that payment and its amount. The fee is 5,000 lamports.
2. **Wait.** You hide among the notes that are there. A note that is paid in and spent a minute later, for the same amount, hides nothing. Few users hide little.
3. **Be paid.** Under **Receive**, make an address for each payer. One secret makes any number of addresses of 1,584 bytes, and no payer can tell from two of them that they are one person's. That rests on Module-LWE, by an argument on paper.
4. **Take out.** Under **You**, **Notes**, **Send to Solana**, name a Solana address and an amount. Solana shows both. Only SOL leaves this way. Swap a private token to SOL first, and allow for a swap that fills only in part. Let the network or whoever is paid claim it: if your own wallet claims, everybody sees that the note was yours.

**Look for your notes without saying which.** The wallet reads all payments and all nullifiers and finds its own. A client that has kept up asks `GET /pool/buckets?from=0&to=1` for whole epochs of nullifiers, and checks the answer against the account's proof. The node learns when you last asked, and nothing of your notes.

**Hide your address on the internet.** The Devnet network names no relays that you could use, so its operator sees your IP address. On a network whose manifest names two, run this and give the wallet `http://127.0.0.1:18990` as its node:

```sh
solana-squared onion-gateway --network network.toml --bind-addr 127.0.0.1:18990
```

The first relay sees your IP address. The node sees what you ask. Even a small lookup uploads 1 MiB of padded data so it can travel in the same [size bucket](privacy.md#what-the-network-layer-shows) as a send, exit, renewal or a private order with L1 proofs. Replies start at 512 KiB. The vault comes as one answer that is the same for everybody, `GET /v1/oblivious/l1-snapshot`, and calls of Solana go by the node, `POST /solana`. Three limits:

- Your balance on Solana is asked for by name, so the node and its RPC see that Solana address, though not whose IP address it is.
- Whoever watches both relays can match requests by time. If one person runs both, they see who asks.
- Use only a route vouched for in your manifest. Two relays on one operator's machine give no protection against that operator.

## C. Trade

### Which place

| Place | Good for | What others see |
|---|---|---|
| Private order (`POST /swap`) | Size that must not move the market before it is filled | The batch's sum |
| Public pool | A [one-time-key order](trading.md#what-an-order-is) from a program where `GET /state` shows `provedPool` | The order |
| Concentrated pool | A trade that fills in full within your limit and the batch's step budget | The order, the range |
| Order book | A resting offer at your price | The offer |
| Hall | A bundle of goods, all or nothing, at one price a good | The order |
| Markets of claims | Loans, hedges and forecasts that nobody can liquidate | The order. Not who holds a claim |

You can take from the concentrated pool and the house's book, and rest offers in a book of your own where `ownBookProofMode` in `GET /markets` is `l1_proof`. An offer that still rests when the network stops for good [has no way out](architecture.md#what-you-keep-when-everybody-is-gone), so take it back before. Use a program to send a plain pool order. The web wallet does not send one. You cannot own a range, or use the hall and the markets of claims. [Trade from a program](trading.md) has every request, and [Markets of claims](markets.md) the last row.

### What a private order is

Give the amount you want to trade and the least you will accept. The wallet uses the market’s 128 prices to set a limit and a whole number of lots. The quote is the public pool’s price, worked out on this device. Your order trades with the other orders in its batch, at one price for all that is never worse than your limit. The pool takes only what rounding leaves. When few orders want the other side, part or all of what you gave comes back.

**Where `of.exit.legs` in `GET /state` is true, as on the Devnet network of several producers, a keeper is required**: check the box below, and every producer reads your side, size and limit. The batch that clears the order pays it, and there is nothing to collect. A vault beside a verifier refuses private swaps. The steps below are for a network where the wallet collects.

Leave **Let a keeper collect for me** unchecked for owner collection. You can close the wallet after the order is accepted. Keep this browser’s wallet and order history until you have collected, even if you chose to pay someone else. The recovery code alone does not contain the order details.

1. **Your device** spends a note into an escrow note, encrypts the order as a step on the ladder and includes both the spend proof and the Flow admission proof (`flowAdmit`). The ciphertext has 88,200 bytes whatever the size of the order.
2. **The node** receives the ciphertext and proofs. The opening stays in the wallet. A single order waits for another because opening a sum of one would reveal that order.
3. **The committee** signs the batch's inputs. Each partial decryption of the sum has a 4,096-byte payload, 4,210 bytes with signed framing. A quorum is needed to open it. What opens is how much is bought and sold at each price.
4. **One price clears the batch**: the price at which the most is traded. An order with a better limit is filled whole. The orders at the price itself, on the longer side, get equal parts of each lot.
5. **Your wallet collects in a later batch.** The embedded wallet makes a second proof on your device after clearing, automatically if it is open or when you reopen it. With the extension, or to retry, choose **Collect payout** under **Waiting offers**. Look for both notes, one for money and one for goods. One can be zero. Collection costs no second fee. Until you collect, the proceeds remain in escrow. There is no collection deadline while the network runs.

**To stay offline**, check **Let a keeper collect for me** before approving. The receiving node can now read your side, size and limit and may trade on them. It can collect without you. It cannot redirect the payout. If it stops, you can collect a pending payout yourself. Some vaults require a keeper to pay both notes in the clearing batch. On those networks the producers receiving the opening can read the terms too. Decline and use another network if you want owner collection.

If the vault freezes with a payout still pending, the [escape command](coded-escape.md) can withdraw the SOL owed to you. It needs a private order file and the account history. Keep the file on your device. The web wallet has no button for this withdrawal. The recipient and amount become public on Solana. Out of a vault beside a verifier the same command with `--goods` takes the token side, if the token is one of Solana's. No other vault pays that side.

**If the order expires before clearing**, your note remains unspent. You can also spend the note yourself to withdraw a waiting order. If the venue cannot cover the balance after the sum opens, the batch leaves your note alone. Press **Take back** before you offer it again: no note goes into two sums, because [the difference of the two could be somebody else's order](consensus.md#what-a-sum-of-orders-tells). An order that clears with a zero fill is different. Collect it to get the input back, less any clearing fee. A buyer on a network with a reserve pays 5,000 lamports per submitted lot when the order clears.

**Check the result.** A waiting offer is still open. After collection look for the spend and both payout commitments in certified batches, then wait for settlement on Solana.

On a [network you started](localnet.md#start-it), run `solana-squared journey --dir net --payer-key net/keys/payer.key`. Its two crossing orders require the shielded pool and Flow. Check which exercises ran before counting a successful journey as a swap.

### For a large order

- **Count the crowd, not the encryption.** Committee members require at least three non-public orders (`K = 3`, not counting any standing maker whose terms are public) before opening a sum, unless every non-public order in the batch explicitly signed `trade_now`. That hides your order **against the other traders in a batch**, not **against everybody**: somebody who puts in two orders of their own learns the third for the price of two fees, until covers come from the committee's own shared noise (which hides from the operator too). When a quiet batch waits, the wallet tells you how many orders are in the window and asks whether to wait on, trade now though the others in the batch may work out your order, or take it back.
- **The pool takes only what rounding leaves**, less than a lot, and everybody sees that amount and its price. The larger side of a batch is filled in part and the rest comes back, so a large order can need several batches. Look at how much others bring.
- **Set a limit that you mean.** Everybody pays the one price, so a better limit costs nothing if others set it, and is the price if you are the last one needed.
- **Your deposit and your exit are public.** A trade between them that nobody saw is still guessed if the two amounts match. Use other amounts and other times.
- **One order has one limit.** The ciphertext has room for a curve of many steps, and the capability that settles an order has not: it holds one side, one size, one limit. For several prices send several orders, each from its own note.
- **Cover traffic is a construction and no service.** Random orders of liquidity providers can hide a lone trade up to a bound (`PanZk.Pool.AmbientFlowPrivacy`). No node makes them.
- **The Flow key is separate from the inbox epoch key.** It is made once, with the network, and is the same in every epoch. The members can [deal new shares of it](operating.md#reshare-to-the-next-committee) among themselves, and the key stays. (Tickets are new in every epoch.)

## D. Seal an action until its place is fixed

For what somebody could copy or get ahead of: a name that is free, the certificate for a bounty, a payment that others wait for. On a network with `tickets`:

1. Make a signing key for this one envelope and ask `GET /ggm/ticket?owner=<its public key>`. The answer has a ticket that nobody else is given, each member's public key for it, and the members' signatures that the ticket is your key's.
2. Verify the ticket against the first slab digest pinned in your manifest. For a later slab, follow the committee handovers and check the registered keys. Verify the lease signatures for your key, vault, epoch, slab and ticket. On a stake-weighted committee, distinct signers must represent **more than two thirds of the total stake**. On a committee with equal votes, you need at least `N − f` distinct signers, where `N` is the committee size and `f` its fault bound. If only some members supplied keys on a stake-weighted committee, check the quorum's signatures on that set too.
3. Seal the action, sign the envelope with your key, and post it to `/submit` as `sealed_gg_envelope`. The wallet does steps 1 to 3 for you. The header is 1,888 bytes for 4 seats, 2,062 for 27 and 2,432 for 64. Without an optional token, allow another 29 bytes of framing and 16 bytes of authentication plus the contents.
4. Once a quorum locks the batch inputs, members release the keys for the tickets in that batch and delete those keys. The batch then processes the contents.

**Count stake when checking a lease.** Suppose five members hold 30%, 25%, 20%, 15% and 10%. On a full slab, three shares suffice to open the envelope. The three smallest members hold only 45%, so their signatures cannot lease the ticket. The three largest hold 75% and can lease it. The lease rule still uses the full stake table when some members are absent.

**If it is left out, it stays shut**: honest members never release a ticket's key for a batch that does not have it (`excluded_single_use_ticket_stays_sealed`, under the hardness of the lattice problem and fewer corrupt members than it takes to open). Whoever makes the batch can still leave it out. Take a new ticket and send it again.

| What an envelope can hold | |
|---|---|
| A payment, a public order, a request to a market | Runs. A one-time signature is good up to the slot that it names. One under an Ed25519 key is good for one slot, so a payment that comes late is made anew |
| A name with its proof | Runs |
| An improvement of a contract or of an agent's brain | Runs. [`hunt-bounties`](replaceable-verifiers.md#word64-kernel-bounties) finds them and sends them this way |
| A letter to an agent | Read by the node; tested in its library, and no command sends one |
| An order on several markets at once | Refused: no market here clears one |
| A private order | Refused: it is encrypted as it is. Send it to `/swap` |

By default an off-chain slab has 4,096 tickets, and the members make the next one before it is used up. A ticket is good until its epoch ends. When both manifest and node advertise tickets, `solana-squared journey` seals a payment this way, and `exercise_ggm_envelope` in `panzk/crates/solana-squared-runtime/src/journey.rs` is the code to copy. That each seat runs in hardware of another maker, or belongs to another operator, is checked by a library (`DomainCapPolicy`) that no node calls. So ask who the members are.

**Straight to Solana**, on a vault beside a verifier only, which no public network has. For a forced envelope, check the epoch encryption key against the vault's pinned digest, seal to that key and send `ENQUEUE`. You choose no slot index. There is no ticket to reserve and no collision between senders choosing an encryption position. Solana assigns the inbox sequence. Wait for a receipt and track that entry. The vault takes no fee for an entry: you pay Solana's transaction fee and the rent of the entry's record, and the rent goes back to the entry's refund address when somebody closes the record after a batch has taken it. Entries are taken in order, so yours waits for those before it. The committee erases the old key after that epoch's inbox drains. [How the two paths differ](privacy.md#sealed-orders-and-single-use-ggm-envelopes).

## E. Trade where a credential is asked for

A venue can have a door: only adults of one region, say, and only notes that are not in a bad set. You show a proof about a credential, and not the credential.

1. Enrol with the network's issuer. Generated venues accept its credentials. The library supports SD-JWT and ISO 18013-5 driving licences when a venue configures the corresponding issuers.
2. Offer a private order. The wallet says which attributes the door learns, and asks you.
3. Each node that makes or checks the batch checks the proof, and that your note is clean.

**A trade under `UNLINKABLE_TRADE_SCOPE` has a constant zero tag**, so two of your trades cannot be matched by it. A claim at a faucet and a vote do leave one, so that each counts once, and the tags of two scopes cannot be matched without your blinding factor (`unlinkable_across_scopes`). Know these limits:

- The attributes that you show can say a lot by themselves, if few people have them.
- The issuer of a blinded credential cannot compute your tags. The issuer of an SD-JWT or a driving licence can.
- An SD-JWT is as strong as P-256, whatever the proof is. The network's own credential is under ML-DSA-44.
- Solana checks the proof that somebody was let in: a vote, a claim, or a pass for one transaction.

[Credentials](credentials.md) says how to run and how to pass one.

## F. Earn, prove and back a network

| What you do | What you are paid | What you can lose |
|---|---|---|
| Liquidity between two prices, in the concentrated pool | A part of each trade's fee while the price is in your range | The value of the mix, when the price moves. You can take it out at any time while batches settle |
| Offers in a book of your own | Your price | The offer is public, and is taken when it suits the taker |
| Prove batches | 10,000 lamports for the proof that settles one batch, and more for larger ones, if the operator kept what `keygen` writes | Your work, if another's proof came first |
| Stake | No share of fees by default | A proven equivocation can cost the bond |
| Give money to an agent | What its terms say | What its reserve and its cap for each epoch allow it to spend |

**Proving** requires a key and a machine. The operator pays from its own purse. Check the network's rates and [payment rules](provers.md) before you start.

```sh
solana-squared prove --sequencer https://<host>/node --key-file prover.key
```

**Staking** uses a separate validator token account. After unbonding, read the bond's release slot before attempting withdrawal. Do not infer a fixed number of days from network defaults. The CLI refuses outside staking on a producer roster.

**An agent** is an account whose key is its terms, and nobody has a secret of it (`keyless`). It acts on letters by fixed rules or by a small model, within a reserve that it may not touch and a cap for each epoch. Agents run where many producers make the blocks and a committee settles, and [the reference](http-api.md#agents) has the commands. Read the terms first, for they decide what comes back. What an agent has is lost if the vault freezes.

## G. Leave, and leave when everybody is gone

### While batches settle

1. Under **You**, **Payments**, **Withdraw**, or **Notes**, **Send to Solana** for private notes, name a Solana address and an amount. The fee of 5,000 lamports comes on top.
2. The batch is made, and Solana settles it.
3. Keep the exit leaf and Merkle path from the settled batch. Anyone may submit `CLAIM_EXIT` for the recorded recipient. Check the claim bit before retrying. A service can submit it for you only if it has the path. A new account may also need rent. The [vault and trampoline](operating.md#what-the-four-programs-do) handle token payments and call exits.

Take money out of pools, books, halls, markets, contracts and agents back into your account **while the network runs**. For funds left there, check the supported claims below and keep the data each claim needs.

### When no batch comes any more

1. `solana-squared vault --manifest network.toml` says after which slot the vault may be frozen, and which vault it is.
2. After that slot anybody runs `solana-squared wind-out`.
3. **In the web wallet**, press **Frozen exit**: it takes out your account, private notes and unclaimed payment links together, also for a passkey ([step by step](following.md#leave-from-the-web-wallet)).
4. **By command**, `reclaim` takes out a deposit that no batch took, `claim` a settled withdrawal, `escape --address … --to …` an account, `escape --notes` private notes. [What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone) has every kind of thing and its command.

**What does not leave**: what lies in a pool, a book, a hall, a market, a contract or an agent; a [wallet of three devices](following.md#leave-with-a-wallet-of-three-devices) if the network's receipt program is older than that withdrawal, or if a device is lost; and a test token. Take those back while batches settle.

A vault beside a verifier has no step 2: the first `reclaim`, or `escape` of an account, after the time freezes it. `escape --notes` and `--flow-order` need it frozen already. No public network has one.

**Proofs of what you have are not on Solana.** The vault holds one digest. To leave you show your account's record and its path under the last settled one, or for a note its place in the public history. If only the operator kept those, nobody leaves without the operator. So do one of these:

- Save the file that the wallet offers under **If the network stops**. It is good until a later batch settles.
- Run a follower, which keeps every batch, or know somebody who does. For any sum that matters, run your own.

```sh
solana-squared follow --manifest network.toml --url https://<host>/node --dir follower
```

For the public Devnet network, build [the version that it runs](following.md#a-build-for-the-public-devnet-network): a later one makes other keys from your recovery code. [What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone) is the full list.

## Before you bring a large sum

1. **How does it settle?** Check that `GET /network` reports `settledBy` as `proof` and `l1Proved` as `true`. Stop if either field is missing or differs.
2. **Who can upgrade the vault program?** Whoever can is above every rule here.
3. **Who has the committee's keys, and who runs the sequencer and the relays?** On Devnet one operator has all of them.
4. **Can you leave?** Test a small account through the matching escape prover on a network of your own first.
5. **Who keeps the data?** Have a follower of your own that answers `/ready` with 200.
6. **What do you hold there, and in which form?** Check the assets and authorization methods supported by the escape circuit.
7. **What does the sequencer learn?** Every order for which it holds a settlement capability.

By that list no network that runs today is a place for real money.
