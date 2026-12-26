# Using Solana²

For whoever has money here or thinks about it: a visitor with a tenth of a SOL, a trader, a fund, somebody who provides liquidity or proves. It says how the system fits together, what each way through it shows of you, and what happens at each step. The other pages say how to run and build the parts.

**What you can use today.** Nothing here holds money of value, and nobody outside has audited it.

| Network | What works there |
|---|---|
| Public Devnet, [solsqrd.dregg.pro](https://solsqrd.dregg.pro/) | Public accounts: open one, add SOL from Solana, pay, withdraw. Solana checks a proof of each batch |
| The Playground, on the same site | Private notes, the markets, names, the studio. Its Solana is a test process of the operator's, and its committee's word settles a batch |
| [A network of your own](localnet.md#start-it) | All that this page does not call *not built* |

Before you rely on a feature, ask the network: `GET /network` has `flow` if it takes private orders, `tickets` if it takes sealed envelopes, `settledBy`, and `credentials`. What is missing or `null` there, the network does not have.

## The system on one page

**On Solana** there is a vault: an account of a program, with everybody's lamports, one 50-byte digest of the whole ledger, and a queue of entries that people sent on Solana. It pays out only what a settled batch names.

**Off Solana** there are machines that others run. A sequencer puts actions in a batch. A committee signs which batch is next, and opens what was encrypted once more than two thirds of it have signed the batch's inputs. Provers prove that the batch followed the rules. Somebody hands the result to the vault.

**With you** there are your keys, in a browser wallet or the extension. The wallet signs, and makes the proofs that spend private notes, on your device. It checks what a node shows it against the signatures of the committee that it knows.

What the machines in the middle can do to you depends on [how the vault settles](architecture.md#two-kinds-of-vault):

| They could | Vault that settles by a proof | Vault that settles by a quorum |
|---|---|---|
| Spend from your account, or make money from nothing | No: the vault refuses the batch | Yes, if a quorum of the committee agrees to it |
| Leave your payment or withdrawal out | Yes | Yes |
| Keep out for good what you sent to the queue on Solana | No: it is taken in, or you get it back once the vault is frozen | The same |
| Stop | Yes. Then everybody [leaves without them](#g-leave-and-leave-when-everybody-is-gone) | The same |

Two warnings belong beside that table. **While batches settle, nobody can force a withdrawal.** The queue takes deposits, and no withdrawal of an account under a key goes by it. And **whoever can upgrade the vault program can replace all of these rules**: on Devnet that is the operator.

**Proved**, of the rules: no asset is made or lost but by what crosses (`solanaSquared_zero_inflation`), an account changes by its own key, a change of key that it agreed to, or a deposit (`vkAccount_needs_its_key`), and a queue entry is taken in or returned (`taken_or_returned`). [Architecture and trust](architecture.md) has the rest, and what is not proved.

## Choose your way

| Way | For whom | What it hides | Where it works |
|---|---|---|---|
| Public account | Payments that may be seen, first steps | Nothing | Devnet and every other network |
| Private notes with a private order | Trades whose size and side the market must not see | Owner, amounts and limits, from all but the sequencer | A network with `flow` and one sequencer |
| Private notes through relays | The same, without your IP address | Also who asks, from the node | A network whose manifest names two relays |
| Sealed envelope | Something that must not be front-run | What it is and who sent it, until its place is fixed | A network with `tickets` |
| Order from Ethereum | Whoever has ETH and no SOL | Nothing until the money is in a note | Not deployed anywhere |

**There is no way yet that hides an order from everybody.** Encryption keeps a private order from the committee, from the other traders and from the published data. But an order comes with a settlement capability, by which the sequencer pays it, and that has its side, size and limit in the clear. The sequencer refuses an order without one. If the operator of a network must not know your position, do not trade it there today.

### Who sees what

| What you do | Before the batch | While it is made | For good, in published data | At the network layer |
|---|---|---|---|---|
| Pay from a public account | The node: all of it | The same | Accounts, amount, time | The node: your IP address |
| Pay into a private note | The node: all of it | The same | Which account paid, and how much | The same |
| Private order | The sequencer: side, size, limit. Not which note paid | The committee: the sum of all orders in the batch | The sum, the price, how many orders, what the pool traded. No order | The node, unless you use relays |
| Take SOL from a note to Solana | The node: address and amount. Not whose note | The same | Address and amount | The node, unless you use relays |
| Sealed envelope | Its length and ticket | Opened after more than two thirds have signed the inputs | What was in it, if it was opened | The node, unless you use relays |
| Envelope that was left out | Its length and ticket | Stays sealed | Nothing | The same |
| Trade at a door with a credential | As a private order, and the attributes that the door asks for | The same | Those attributes. No tag that links two trades | The node, unless you use relays |
| Deposit on Solana | Everybody | Everybody | Your Solana address, the account, the amount | Solana's RPC: your IP address |

[Privacy, path by path](privacy.md) has each of these in full.

## A. Open an account and bring SOL in

**1. Make a wallet.** On the site press **Open an account here**, or open a wallet with a passkey or with your Solana wallet. The browser extension, the Cipherclerk, is built from this repository; no store has it.

| Your wallet is of | If you lose the device | If the network ends |
|---|---|---|
| A recovery code of 72 digits | The code opens it anywhere | You leave with the code |
| A passkey | It is there if your passkey manager has it elsewhere. There is no code | **No command takes your account out yet** |
| Your Solana wallet | The same Solana wallet makes it again | You leave with the wallet's recovery code, if you saved it |

So for more than pocket money use a recovery code, and save it before you add anything.

**2. Know what signs.** On Devnet your account is under hash-based one-time keys. Each signs one message, and the wallet changes them for you. A quantum computer that breaks Ed25519 does not break them. Your Solana address is an ordinary Ed25519 key all the same.

**3. Add SOL.** Under **Add SOL** your Solana wallet signs one deposit. From a shell:

```sh
solana-squared deposit --manifest network.toml --payer-key solana.json --to <your account> --lamports 5000000
```

The lamports wait in the vault's queue until a batch takes them in. **Make the account first**, and check the address: nobody has the key of an account that a deposit makes.

**Several devices for one account.** A quorum of ML-DSA-65 device keys, with guardians who can replace lost ones, is an account of a network that settles by a quorum (`solana_squared::pq_wallet`). It has no way out of a frozen vault today. The kind that has one, `WalletBook`, is proved in Lean (`mldsa_wallet_escapes_frozen_vault_zero_l1_change`), and the program that proves its moves is not made yet. Until it is, a treasury of devices should not be the only holder of anything here.

**From Ethereum, without SOL.** You would lock ETH in an escrow with one transaction. A solver makes your deposit on Solana and is paid the ETH, and your wallet moves what arrived into a private note. **This cannot be used.** No escrow is deployed on Ethereum or Base, there is no solver, and the escrow's gate has no verifier that knows finality on Solana. [Orders from Ethereum](ethereum-orders.md) has the contract and what is proved of it.

## B. Hold SOL in private notes

A note (`DRGPOOL5`) is an amount with an owner, of which the ledger keeps only a commitment. A spend shows a nullifier, and a proof that some unspent note is yours and that the amounts add up. It does not say which note.

1. **Pay in.** The wallet's public account pays lamports into a note of yours. Everybody sees that payment and its amount. The fee is 5,000 lamports.
2. **Wait.** You hide among the notes that are there. A note that is paid in and spent a minute later, for the same amount, hides nothing. Few users hide little.
3. **Be paid.** Under **Receive**, make an address for each payer. One secret makes any number of addresses of 1,584 bytes, and no payer can tell from two of them that they are one person's. That rests on Module-LWE, by an argument on paper.
4. **Take out.** Under **Send**, name a Solana address and an amount. Solana shows both. Let the network or whoever is paid claim it: if your own wallet claims, everybody sees that the note was yours.

**Look for your notes without saying which.** The wallet reads all payments and all nullifiers and finds its own. A client that has kept up asks `GET /pool/buckets?from=&to=` for whole epochs of nullifiers, and checks the answer against the account's proof. The node learns when you last asked, and nothing of your notes.

**Hide your address on the internet.** On a network whose manifest names two relays, run this and give the wallet `http://127.0.0.1:18990` as its node:

```sh
solana-squared onion-gateway --network network.toml --bind-addr 127.0.0.1:18990
```

The first relay sees your IP address and not the request, and the node sees the request and not your IP address. Requests and answers are filled up to 512 KiB, or to 2, 8 or 32 MiB. The vault comes as one answer that is the same for everybody, `GET /v1/oblivious/l1-snapshot`, and calls of Solana go by the node, `POST /solana`. Three limits:

- Your balance on Solana is asked for by name, so the node and its RPC see that Solana address, though not whose IP address it is.
- Whoever watches both relays can match requests by time. If one person runs both, they see who asks.
- Nobody runs relays for the Devnet network. On one machine they hide nothing.

## C. Trade

### Which place

| Place | Good for | What others see |
|---|---|---|
| Private order (`POST /swap`) | Size that must not move the market before it is filled | The batch's sum |
| Public pool | A small trade at once | The order |
| Concentrated pool | A trade that is filled whole at your limit or not at all; earning fees with a range | The order, the range |
| Order book | A resting offer at your price | The offer |
| Hall | A bundle of goods, all or nothing, at one price a good | The order |
| Markets of claims | Loans, hedges and forecasts that nobody can liquidate | The order. Not who holds a claim |

A vault that settles by a proof takes no orders from public accounts to the concentrated pool, the books, the hall or the markets of claims. [Trade from a program](trading.md) has every request, and [Markets of claims](markets.md) the last row.

### What a private order is

You say what you give and the least you take. The wallet makes of that a side, a number of lots and one limit, on a ladder of 128 prices that `flow` in `/network` describes. Then:

1. **Your device** spends a note into an escrow note, encrypts the order as a step on the ladder, and proves that the escrow is funded. The ciphertext has 16,968 bytes whatever the size of the order.
2. **The sequencer** gets the ciphertext, the proof and the settlement capability. The order waits until there is another: one order's sum would be that order, so no member opens it.
3. **The committee** signs the batch's inputs. After more than two thirds have signed, each member releases one share, of 4 kB, of the sum of all ciphertexts in it. What opens is how much is bought and sold at each price.
4. **One price clears the batch**: the price at which the most is traded. An order with a better limit is filled whole. The orders at the price itself, on the longer side, get equal parts of each lot.
5. **Every order gets two new notes** in the same block, one of money and one of goods, whether it was filled, filled in part, or not at all. So the block does not say who was filled. A proof shows that they are what the price makes of the escrows.

The sequencer cannot take your money with the capability. It has no spend key in it, and the amounts and owners of both notes follow from the order and the price (`keeper_zero_theft_authority`). It can read the order, trade on what it read, or leave it out.

**If your order does not clear**, your note is not spent. If the sum was opened and no price served both sides, offer it anew, for no order goes into two sums. You can take a waiting order back at any time by spending the note yourself.

**What runs.** `solana-squared journey` does all of this against a network, with two orders that cross, and checks both notes and the settlement on Solana. The form that the web wallet on `main` sends is an older one, without the capability, and such a sequencer refuses it. The Playground's private swap is of the older kind: the nodes that make the batch see your offer, and everybody else the totals.

```sh
target/release/solana-squared localnet up --dir net
target/release/solana-squared journey --dir net --payer-key net/keys/payer.key
```

### For a large order

- **Count the crowd, not the encryption.** The sum of two orders less your own is the other one. With two orders in a batch your counterparty knows yours exactly. The published count of orders tells you how many there were.
- **The pool's part is public.** What the orders do not match among themselves goes to the pool, and everybody sees that amount and its price. If you are most of the batch, that is your size. Split over batches, and look at how much others bring.
- **Set a limit that you mean.** Everybody pays the one price, so a better limit costs nothing if others set it, and is the price if you are the last one needed.
- **Your deposit and your exit are public.** A trade between them that nobody saw is still guessed if the two amounts match. Use other amounts and other times.
- **One order has one limit.** The ciphertext has room for a curve of many steps, and the capability that settles an order has not: it holds one side, one size, one limit. For several prices send several orders, each from its own note.
- **Cover traffic is a construction and no service.** Random orders of liquidity providers can hide a lone trade up to a bound (`PanZk.Pool.AmbientFlowPrivacy`). No node makes them.
- **The key for private orders does not change.** It is made once, with the network, and is the same in every epoch. How the members deal a new one is not built. (Tickets are new in every epoch.) A committee of more than ten members has no key for private orders.

## D. Seal an action until its place is fixed

For what somebody could copy or get ahead of: a name that is free, the certificate for a bounty, a payment that others wait for. On a network with `tickets`:

1. Ask `GET /ggm/ticket`. The answer has a ticket that nobody else is given, and each member's public key for it.
2. Check the keys against the digest that `/network` has as `tickets`, and that you know from elsewhere; keys of a later epoch against the signatures of its committee, which the vault's hand-overs lead to. Then a node that shows other keys gets nothing that it could read.
3. Seal the action, and post it to `/submit` as `sealed_gg_envelope`. Beside its contents the envelope has 1,888 bytes for a committee of 4, 2,062 for 27 and 2,432 for 64. It names no sender.
4. More than two thirds of the committee sign the batch's inputs. Then members release their keys of the tickets in it, once, and delete them. The contents run in that same batch.

**If it is left out, it stays shut**: honest members never release a ticket's key for a batch that does not have it (`excluded_single_use_ticket_stays_sealed`, under the hardness of the lattice problem and fewer corrupt members than it takes to open). Whoever makes the batch can still leave it out. Take a new ticket and send it again.

| What an envelope can hold | |
|---|---|
| A payment, a public order, a request to a market | Runs. The signature in it is good for one slot, so a payment that comes late is made anew |
| A name with its proof | Runs |
| A letter to an agent, an improvement of a contract | Read by the node; tested in its library, and no command sends one |
| An order on several markets at once | Refused: no market here clears one |
| A private order | Refused: it is encrypted as it is. Send it to `/swap` |

A slab has 4,096 tickets, and the members make the next one before it is used up. A ticket is good until its epoch ends. `solana-squared journey` seals a payment this way, and `exercise_ggm_envelope` in `panzk/crates/solana-squared-node/src/journey.rs` is the code to copy. That each seat runs in hardware of another maker, or belongs to another operator, is checked by a library (`DomainCapPolicy`) that no node calls. So ask who the members are.

**Straight to Solana.** The vault has an instruction, `SEAL`, that puts an envelope in the vault's log, so that no node could keep it out. For a ticket that does not come from the sequencer the committee would have to commit keys on the vault; they do not, and no command sends the instruction. What you *can* put past the sequencer today is a deposit, and on a network that runs Solana programs a message by [`POST`](solana-programs.md#force-an-action-in).

## E. Trade where a credential is asked for

A venue can have a door: only adults of one region, say, and only notes that are not in a bad set. You show a proof about a credential, and not the credential.

1. Get one. An issuer enrols you for this network, or you bring an SD-JWT or an ISO 18013-5 driving licence that somebody issued for another purpose. Your device keeps it.
2. Offer a private order. The wallet says which attributes the door learns, and asks you.
3. Each node that makes or checks the batch checks the proof, and that your note is clean.

**A trade leaves no tag**, so two of your trades cannot be matched by it. A claim at a faucet and a vote do leave one, so that each counts once, and the tags of two scopes cannot be matched without your blinding factor (`unlinkable_across_scopes`). Know these limits:

- The attributes that you show can say a lot by themselves, if few people have them.
- The issuer of a blinded credential cannot compute your tags. The issuer of an SD-JWT or a driving licence can.
- An SD-JWT is as strong as P-256, whatever the proof is. The network's own credential is under ML-DSA-44.
- Solana does not check the door. It takes the committee's word that somebody was let in.
- The one door that a node opens is before its shielded pool, with `--credentials --gated-pool`. No public network has it.

[Credentials](credentials.md) says how to run and how to pass one.

## F. Earn, prove and back a network

| What you do | What you are paid | What you can lose |
|---|---|---|
| Liquidity between two prices, in the concentrated pool | A part of each trade's fee while the price is in your range | The value of the mix, when the price moves. You can take it out at any time while batches settle |
| Offers in a book of your own | Your price | The offer is public, and is taken when it suits the taker |
| Prove batches | 10,000 lamports for the proof that settles one batch, and more for larger ones, if the operator kept what `keygen` writes | Your work, if another's proof came first |
| Stake | **Nothing.** No node divides the fees | All of it, for two statements that exclude each other, or a promise that Solana settled otherwise |
| Show a staker's fault | A tenth of the stake. The other nine are burnt | A transaction fee |
| Give money to an agent | What its terms say | What its reserve and its cap for an epoch allow it to spend |

**Proving** needs a key and a machine, and nobody's permission on a network that takes provers from everywhere. What others claim to be at holds up nobody. The first good proof is paid, and one prover under many keys earns what it earns under one (`sybil_split_neutrality`). The operator pays from its own purse, and no contract holds it to that. [Provers](provers.md) has the figures of a machine and what a fold needs.

```sh
solana-squared prove --sequencer https://<host>/node --key-file prover.key
```

**Staking** is for whoever makes a network's blocks. In a network of one sequencer a stake decides nothing. In one of many producers a stranger's stake counts in the total and has no key to vote with, so it can stop the network. `stake` has `--behind` to stand behind another staker: you share the fault of whom you stand behind. A stake comes back weeks after you take it out, some 43 days on Devnet. **Do not stake for yield.** [Producers and committee](consensus.md#a-stake-of-your-own) has the reasons.

**An agent** is an account whose key is its terms, and nobody has a secret of it (`keyless`). It acts on letters by fixed rules or by a small model, within a reserve that it may not touch and a cap for each epoch. Agents run where many producers make the blocks and a committee settles, and [the reference](http-api.md#agents) has the commands. Read the terms first, for they decide what comes back. What an agent has is lost if the vault freezes.

## G. Leave, and leave when everybody is gone

### While batches settle

1. Under **Withdraw**, or **Send** for private notes, name a Solana address and an amount.
2. The batch is made, and Solana settles it.
3. Somebody claims. Anybody can, and it goes to the address that the batch names. On a network with a faucet the faucet does it.

```sh
solana-squared claim --manifest network.toml --payer-key solana.json --seq <batch>
```

An address that is new to Solana needs the rent of an account, or it waits until somebody sends it the rest. An exit can also be a call of a Solana program, once, signed by an address that stands for your account; [no command sends one](solana-programs.md#be-called-from-the-ledger).

Take money out of pools, books, halls, markets, contracts and agents back into your account **while the network runs**. A frozen vault pays accounts and notes, and nothing that is in those.

### When no batch comes any more

If nothing settles for the vault's lease and wind time together, 18.6 days on the public network, anybody can freeze it for good. After that each holder takes theirs from Solana, with no node's consent. **Proved**: a frozen vault has the lamports of everybody (`windout_solvent`), and private notes together are paid no more than their account has (`exits_pay_no_more_than_the_notes`).

```sh
solana-squared vault    --manifest network.toml                                      # may_be_frozen_after names the slot
solana-squared wind-out --manifest network.toml --payer-key solana.json
solana-squared escape   --manifest network.toml --payer-key solana.json \
  --address <your account> --to <a Solana address> --recovery-code code.txt --kept solana2-way-out.json
solana-squared escape   --manifest network.toml --payer-key solana.json \
  --notes --recovery-code code.txt --to <a Solana address> --from <a follower>
```

| You have | Do you get it out? |
|---|---|
| A public account, with its recovery code or key file | Yes |
| Private notes of lamports, with the recovery code | Yes, from a vault opened with today's program. A waiting order's note is unspent, so it is among them |
| A deposit that no batch took | Yes: `solana-squared reclaim`, by anybody |
| Notes of a token of the network's own | No. Solana has nothing to pay them with |
| An account that a passkey opens | Not yet: no command makes its keys |
| An account under a quorum of ML-DSA devices | No. `WalletBook` is to change that, and is not made yet |
| Money in a pool, a book, a hall, a market, a contract or an agent | No |

**Proofs of what you have are not on Solana.** The vault holds one digest. To leave you show your account's record and its path under the last settled one, or for a note its place in the public history. If only the operator kept those, nobody leaves without the operator. So do one of these:

- Save the file that the wallet offers under **If the network stops**. It is good until a later batch settles.
- Run a follower, which keeps every batch, or know somebody who does. For any sum that matters, run your own.

```sh
solana-squared follow --manifest network.toml --url https://<host>/node --dir follower
```

For the public Devnet network, build [the version that it runs](following.md#a-build-for-the-public-devnet-network): a later one makes other keys from your recovery code. [What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone) is the full list.

## Before you bring a large sum

1. **How does it settle?** `settledBy` should be `proof`. With `committee`, a quorum of keys can pay itself.
2. **Who can upgrade the vault program?** Whoever can is above every rule here.
3. **Who has the committee's keys, and who runs the sequencer and the relays?** On Devnet one operator has all of them.
4. **Can you leave?** Take a small account through `escape` on a network of your own first.
5. **Who keeps the data?** Have a follower of your own that answers `/ready` with 200.
6. **What do you hold there, and in which form?** An account under a recovery code and notes of lamports leave a frozen vault. Most else does not.
7. **What does the sequencer learn?** Every private order, today.

By that list no network that runs today is a place for real money.
