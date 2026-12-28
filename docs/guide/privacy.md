# Privacy, path by path

Solana² does not have one privacy setting. What a payment shows depends on the kind of account it moves through and on how it reaches the network. Check `GET /network` for `notes`, `flow`, `tickets` and `settledBy` on the network you intend to use, and `of.exit.legs` in `GET /state`. Staging those features does not establish that a public deployment offers them.

**On a Devnet network that one operator runs, this page is about what strangers see.** That operator makes all the producers' keys on one machine. What needs a quorum below, or fewer than a third lying, holds against everybody else and not against the operator, who can open any sealed order, envelope or private order at any time.

## Who sees what

| Path | Everybody sees | Hidden from everybody | Who sees more |
|---|---|---|---|
| Public account | balance, amounts, who paid whom, when | nothing | |
| Shielded pool, `DRGPOOL5` notes and `FlowCurveOrder` swaps | nullifiers, new commitments, batch sum, net public trades, timing and which escrow a later payout settles | spend keys, individual fills and amounts inside the notes | The order form and wallet know the terms. **Where `of.exit.legs` is true, as on a network whose vault checks proofs itself, every producer reads side, size and limit.** Elsewhere only a keeper that you choose does. A trader can subtract known orders from the sum. |
| Sealed order / `SealedGgEnvelope` | who sent it (for open-account slot orders), its size, and the batch or ticket slab | what it asks, until its batch is locked | nobody before a quorum releases shares; single-use `GET /ggm/ticket` envelopes keep excluded orders sealed (`excluded_single_use_ticket_stays_sealed`), also from the node that gave the ticket (`TicketLease.unsealed_envelope_stays_sealed`), whereas legacy batch-wide slot keys open excluded orders with the batch |
| Child ledger with a private leg | that its parent account moved, and by how much; and which of three sizes its batch was padded to. Two batches of a size look the same, whatever ran in them and for how long | its accounts, payments and programs | whoever runs the child. Nobody else has its state, so your money there leaves only while that one helps, of a frozen vault too |
| Pocket in a token launch | its lamports and tokens, each trade, its signing account, and that one wallet has the pockets with the same signing account in that launch | which wallet it is, which note paid for it, and who gets the notes that it closes into | whoever sees equal amounts go in and come out can guess: the amounts are public |
| Handle, `@name` | the digest of the name, that an entry exists | the name in the transaction | anybody who guesses the name can test the guess |
| Generative piece | its picture or an encryption of it, digests, that it was minted or changed hands, when | the seed, the rules, the holder, the traits | the holder: the picture and the traits. A former holder keeps them |
| Request to a node | nothing | | the node: your IP address and what you asked |
| Request to Solana's RPC | nothing | | whoever runs that RPC: your IP address and your wallet's Solana address |

## Public accounts

A batch's data is published, so anybody can run it again. That is what lets a stranger settle, prove, and leave without the operator. It also means that every balance and every payment between public accounts can be read by anybody, for good.

An account under one-time keys shows a new key with each payment. That is against forgery by a quantum computer. It does not hide that the payments are of one account.

## Shielded notes

A shielded account holds `DRGPOOL5` notes. Its balance is public and the split among owners is not. A spend shows two nullifiers and up to three new commitments, with a proof that the inputs exist, are the spender's and add up.

Things to know:

**In a vault that checks proofs itself, a private order is private from the public and not from the producers.** Solana is shown every leg of the notes there, so each order is paid in the batch that clears it, and your wallet has to send its side, size and limit in the clear (`keeperCap`). An order without them is refused. The node that takes it gives it to every producer. They keep it in their logs for a while, and could trade on it. Your wallet asks before it sends them. Collecting by yourself, with nothing sent, is for networks where `of.exit.legs` in `GET /state` is false.

* **What the committee opens.** At `POST /swap` each 88,200-byte `FlowCurveOrder` ciphertext encrypts buy or sell steps on the price ladder. The ciphertexts add homomorphically (`PanZk.Pool.FlowCurve`, `solana_squared::flow_curve`). Members contribute signed `FlowBatchShare` partial decryptions (or zero-leak clearing shares) of the locked sum. Every member enforces the same rule before giving a share: at least **three non-public orders (`K = 3`)**, not counting any standing maker whose terms are public (`public_maker`), unless every non-public order in the batch explicitly bound `trade_now` in its signed spend; and never a one-order sum or an order whose note was in an opened sum before, in the same order or another. [What a sum tells all the same](consensus.md#what-a-sum-of-orders-tells). This is separate from any opening you give a keeper.
* **Who can read a private order.** The page where you enter it knows the terms. The wallet quotes locally, then proves the spend and admission on your device. With owner collection, where the network has it, it sends no opening, and the receiving node, producers and network prover get no plaintext terms from the wallet. This relies on the committee opening only locked sums. A quorum that pools its keys is outside that guarantee. A separate request to `POST /quote` reveals the side and amount to that server.
* **Collecting the notes.** On a network that supports owner collection the batch records the same clearing parameters for every participating escrow, even for a zero fill. The wallet sends a proof for the escrow and two output commitments with encrypted records (`PanZk.Pool.FlowSelfSettle`). Observers can link settlement to the escrow and see when it happened. The public `size` is token units per grain across the market. It does not say how many lots one order requested.
* **Let a keeper collect for me** sends the opening (`keeperCap`) to the receiving node. It can read your side, lots, limit and payout information, trade on what it knows or delay collection. It stores the opening locally in a private file, forwards the encrypted order and can prove both notes while you are away. If `of.exit.legs` in `GET /state` is true, settlement must happen in the clearing batch. That path requires a keeper and producers receiving the forwarded opening can also read it. The wallet requires your consent in both cases.
* **Frozen withdrawals.** On a network where owners collect, if the vault still records an uncollected order, the [escape command](coded-escape.md) can prove a claim to its SOL. The local order file contains keys and plaintext terms. The transaction reveals the recipient and amount on Solana.
* **What a sum hides — and what `K = 3` does not hide.** Requiring at least three non-public orders (not counting the standing maker, whose terms are public and bound as `public_maker` in its spend) ends the two-order subtraction leak and the lone-trader-against-public-maker leak. It hides an order **against the other traders in a batch**, not **against everybody**: somebody who puts in two orders of their own learns the third, for the price of two fees, until covers come from the committee's own shared noise, which hides from the operator too. There is no silent fallback: when a quiet batch waits, the wallet tells you how many orders are in the window and asks whether to wait on, trade now though the others in the batch may work out your order (binding `trade_now` into the signed order so no node decides it), or take it back (`POST /renew`). Liquidity providers adding independent random cover curves would hide an individual trade up to the cover bound (`PanZk.Pool.AmbientFlowPrivacy`, `advantage`, `coverers_apart`; a symmetric buy/sell cover leaks the net order: `mirrored_reveals`); no node adds any.
* **A swap still shows the batch aggregate.** Everybody sees the aggregate demand/supply curve opened for the batch, the number of ciphertexts in it, and any net trade against the public pool.
* **A waiting order leaves its input note unspent.** Frozen recovery still needs the settled history, an authorized escape proof and a backed asset. A network-only test token has no corresponding Solana reserve. See [how to leave](user-manual.md#when-no-batch-comes-any-more).
* **An exit names its address and amount** on Solana. Solana pays it when somebody asks, and shows who asked beside it. If your own wallet asks, everybody sees that the note was yours. Let whoever is paid ask, or the network where it does.
* **A note begins in the open.** Everybody sees which public account paid for a note and how much is in it, or that the faucet made it. What is hidden is when it is spent, and where that goes.
* **Few users hide little.** The set you hide in is the notes of the account.
* **What the proof itself hides.** Fix the verifier’s coins and two valid ways to prove the same public statement. Lean pairs the prover’s random masks one to one. With uniform masks, every observable result in the model has exactly the same probability either way. This includes a retry if the public checks fail. When they pass, the model covers the coprocessor messages, claim-batch sum-checks, opened stage-0 fibers, early rounds and folds, and later openings. It does not guarantee that a given draw will pass.
  [The Lean proofs](../../dsig-v2/lean/Dsig/Crypto/UniformShippedInstances.lean) build contexts for the wallet’s `Pool5Spend` and `FlowAdmission` plans at `Everyday80` and `Standard128` over `GF(2^320)`. For the recursive spend (`Spending::prove_machine`, `Common128` over `GF(2^192)`), Lean checks the two-row bank layout and proves the finite-mask result given a matching context. Connecting the three-word prover to that context remains open. Its 45 draws and required binary pad rank of 192 leave at least 1,024 free bits per data row after the rank check, compared with 704 to 4,928 on the wallet plans (`UniformMachineSpend`, `UniformBankRow`).
  **What remains assumed.** The Rust circuits, claims, queries, rank calculations and encoding must match the model. In particular the proofs assume a relation between the witness and the coprocessor claims, and admission needs a matching layout across its segments. Rust tests check plan and rank decisions (`shipped_plan_maps_and_checks_match_lean_bridge`) and compare paired transcripts on a small circuit (`shipped_for_slab_128_bank_row_two_witness_exact_transcript_equality`). These checks do not establish the assumptions for every wallet proof. The stage-0 Merkle root, siblings, canopy and the nonce derived after the root remain outside the equality result. Privacy of the authentication data relies on the random-oracle model for TurboSHAKE256 or Keccak-256. Non-interactive Fiat–Shamir challenges rely on the programmable random-oracle heuristic.

### Nullifiers that a light wallet can keep up with

Spent nullifiers live in one global dynamic-depth sorted-gap Merkle tree (`PanZk.Pool.GlobalNullifiers`, `PanZk.Pool.SortedGapNft`). It starts at depth 16 (`65,536` leaves) and doubles in `O(1)` whenever `next == 2^depth`, up to depth 40 (`~1.1e12` leaves). A validator keeps only `(depth, root, next)` (66 bytes). Every spend carries one sorted-gap insertion witness against the current global root — the same depth and shape for a note spent after ten minutes or after ten years — so a spend does not say how old its note is, quiet periods add zero catchup bytes, and a note can be spent at most once (`GlobalNullifiers.trace_unique_spends`, `stepBatch_sound_or_collision`).

A wallet makes its own openings locally from whole epochs. `GET /pool/buckets?from=0&to=1` returns every nullifier spent in the requested epochs, 32 bytes each, so the wallet reveals only when it last synced and never which notes it owns. It inserts those nullifiers into its own sorted-gap tree and accepts the answer only when `(depth, root, next)` matches the account's certified commitment (`global_nullifiers::GlobalSync`). For a frozen-vault exit, computing the two gap openings from that local tree reveals nothing before you submit the exit on Solana; asking an untrusted mirror for openings of specific nullifiers would reveal which note you are about to exit. The node still sees your network address: ask [through relays](operating.md#hide-who-asks) to hide it.

**Existing accounts:** the key tag changed from `solana-squared.vk.shielded/v4` (epoch ladder) to `solana-squared.vk.shielded/v5` (global dynamic-depth tree, `[16, 40]`). Because the account key is committed into its address and ledger state, an existing `v4` shielded account cannot migrate in place; networks started before this change need the older release, also to leave a frozen vault.

The wallet of the web app reads every note's record and every nullifier from `GET /state`, and looks through them itself. The node does not learn which are yours by that. The first look of a page has about 3.3 KB for each note there is. The looks after it ask for what came since, by how many of each the page has: that says when it last looked, and nothing of your notes.

### Many addresses, one secret

`LatticeDiversifiedKey` gives a wallet any number of payment addresses under one Module-LWE secret. An address is 1,584 bytes: a 16-byte index, a 1,536-byte key and the 32-byte owner root of the notes that are paid to it. The wallet scans with one secret and finds which address a payment was for. It rejects a ciphertext that is no honest payment to one of its own addresses (`decaps_sound`, `decaps_rejects_foreign`).

That two addresses of one wallet cannot be linked rests on Module-LWE and is an argument on paper, not a theorem here.

## Sealed orders and single-use GGM envelopes

**Choose the route before encrypting.** Off-chain submissions reserve a ticket. Forced L1 submissions to the new vault use an epoch public key. Neither is the Flow key that encrypts the aggregate order curve.

* **Position-free L1 envelopes, on a vault beside a verifier.** No public network has one. Check the Module-LWE epoch key against the digest in the vault and submit its envelope by `ENQUEUE`. There is no user-chosen slot index, so the collision rate for concurrent senders choosing an encryption slot is 0%. The inbox still serializes appends. Retry an append conflict after checking the record and the current epoch. Solana sees the fee payer, timing, length and any attached deposit. An old epoch's decryption key must be retained until its queued entries drain, then erased. A shared epoch key does not give the per-ticket exclusion guarantee below.


* **Single-use GGM ticket envelopes (`SealedGgEnvelope`, `GET /ggm/ticket`, `slot_encrypt::ggm_envelope`).** Each committee member derives per-ticket keys from a puncturable 64-bit GGM tree over a common public matrix (headers are 1,888 bytes for 4 seats, 2,062 for 27, and 2,432 for 64). Add the message length, 29 framing bytes and 16 authentication bytes without an optional token. Slabs roll over. Verify successor roots against committee signatures. After more than two thirds of the committee seal the batch's inputs, honest members release and immediately puncture keys **only for tickets included in the locked batch**, and puncture excluded tickets without releasing them. An order left out of the batch therefore stays sealed (`excluded_single_use_ticket_stays_sealed`), and the scheme works down to small committees (`N >= 4`) without the 256-batch epoch limit.
  * **A ticket has one owner.** A member's key of a ticket opens every envelope under it, so a node that gave one ticket to two senders, or one whose keys were out, could read the first envelope by having another opened. The sender therefore asks for a ticket under a key that it makes for that ticket alone. Each member signs that the ticket is that key's, for one key a ticket, with the owner in its log before the signature leaves, and for no ticket whose keys it gave out. As many signatures as open an envelope are a lease. The sender seals only under a ticket whose lease to its own key it has checked, and signs the envelope; the envelope carries both, and members read no batch that has an envelope without them. With fewer than a third of the members lying, two keys cannot both hold a lease of one ticket (`TicketLease.one_owner`), so the keys of a ticket leave for its owner's envelope alone (`opened_holds_the_owners_envelope`). The owner's part adds 100 bytes and 68 for each signature.
  * **Who reads it first, with many producers.** Nobody, before producers with more than two thirds of the stake have locked the block that has it. Then every producer can ([how](consensus.md#private-orders-and-envelopes)).
* **Legacy batch-wide slot encryption (`submit_blind_order`, `GET /slot-keys`).** An order is encrypted to a round of the whole committee. The members release the keys of a batch once a quorum has locked it, so whoever orders the batch fixed its order without reading it.

Of the second kind:

* An order that its batch left out is opened by that batch's keys all the same.
* With fewer than 85 members, one honest member's key may by chance fit an order that was sealed to a failed round. At four members that is about one in 90,000 a failed round. `/status` says so under `sealed_across_rounds`.
* The sender's identity and fees are in the clear, since somebody has to pay for an order that does not open.
* **Whoever makes the batch can leave such an order out and read it afterwards.** Prefer an envelope under a ticket.
* A vault beside a verifier takes no such orders. One that checks proofs itself does.

The old signature-only networks also supported sealed bundle hall orders. The following describes that older format. The hall's batch gathers orders over several slots, so the wallet sends a sealed one in the last of them: when it opens, no other order can come into its batch. One that opens earlier is not run.

* All sealed orders of a hall have one length and ask for the same work, so neither says whether it buys or sells, or how much.
* Everybody sees that your account sent one. After the batch everybody sees what it was.
* The wallet pins a digest of whom orders are sealed to (`sealers` in `/network`). It seals nothing for a node that names others.
* A sealed order is paid from the open account. A private note pays for an unsealed one.
* The page shows no estimate for one, since the node that answered would read the order.

## Names

The directory has a name under an index that a committee evaluates blind: the browser sends the seats a blinded name and gets shares of the index back, and fewer seats than the threshold together cannot compute it. A batch shows the index, the encrypted record, its owner's key and, for a leased name, the account that paid. It does not show the name. Paying a lease from an account that people know ties that account to the name for whoever looks the name up.

A global name can still be guessed, one ticket for each guess. The front gives out [so many an address and so many in all](http-api.md#testing-the-v2-directory-and-custody). A scoped name has a salt that prevents this.

A look-up asks for its rows by private information retrieval, in one query of the same size for a name that is there and one that is not. That hides the name under an assumption: that samples of ring LWE look random. No theorem here has it. The app's Names page lists each request it made. The node learns that somebody at your address looked, and when.

**A payment to a name is a private note.** Everybody sees that some notes were renewed, and not who paid, whom, or how much. Three things are left to see. A payer whose private balance is too small first moves the difference in from the open account, and everybody sees that amount and that account just before. The node that takes the payment sees an address on the network that sent it. And a payer and a payee know of each other's payment: the payee has the amount, and not the payer's name.

### Names under a name

The owner of a name decides who has a name under it, without a vote and without the network: `@org` puts `team` into its own record, whoever has that puts `alice` into theirs, and `@org/team/alice/pay` is then where Alice is paid. Each such entry says which principal's record it leads to and what it lets through: payments, addresses, agents, custody, further names. A path has no more than each entry on it lets through (`DirectoryTree.path_within_every_mount`), and taking an entry out ends every path through it, also those that somebody further down made (`ends_everything_under`). Whoever was reached that way keeps their own record, and their own name for it.

* The browser takes the directory's sealed snapshot, checks it against the account under the last certified header, and goes down a path by itself. The node learns that somebody looked. It does not learn the names, nor how many there were. For the key of the handle at the front the directory's committee answers one blinded question.
* **Whoever can look a name up can see the names under it.** Its record is sealed under a key that the name makes. Under a secret name (`secret:…`) only those who have the secret can look.
* A name under yours is another person's record. It can say something else tomorrow. The wallet reads the whole path again before each payment.

### A receipt of a look-up

Every look-up can leave a receipt, which the page keeps with the payment that was made by it and shows under *Name receipts* in the explorer. Somebody who has it and the header of the batch it is of can check it with no node:

```sh
curl -s https://<host>/node/light/batch/<number> | jq -r .ok.header_hex > header
cargo run --release -p oblivious-naming --bin check-name-receipt -- header alice.receipt
```

**What it proves**, for whoever has the header of batch N from Solana: in the ledger's state after batch N the directory had this name with this record, or had nobody by it. For a path it shows each record on the way and what the path allowed at its end. For a handle it has the committee's answers and what blinded them, so the name and not only its key is checked. For a secret name it shows the key and the owner, and neither the name nor what the record says.

**What it does not prove.** Not that the name is so now, or was so after any other batch. Not who the owner is as a person. Not that batch N settled: the program prints the state that the vault on Solana has while N is its last batch, and the transaction that settled N names it. The explorer asks Solana for that transaction. A receipt of a batch that has not settled yet is a statement of the producers and no more.

A receipt has the name in it, and for a handle the blinding of that look-up. Hand it only to those who may know that you looked.

### Where the name leads now

In the explorer, open **Name receipts**. Choose **Check** beside a saved receipt or select a **Receipt file**. The browser asks for the old batch and checks the file locally. Opening it makes no new name lookup.

For a public handle or owner path, choose **Look up now** to check the same path and slot against a fresh directory snapshot. The node can see when you look. The browser ignores saved contacts for this comparison. It never follows a site named in the file, queries a secret name, saves a contact or sends a payment.

Read both batch numbers and their settlement status. For example, if the owner of `@org` removes `team`, an old receipt for `@org/team/alice/pay` can still check even though the new path stops at `team`. An agent can keep its address and lose permission to act. Confirm any change with the person before using the name again. A failed lookup leaves the current destination unknown.

## Credentials

A presentation reveals the requested attributes. The generated pool uses a zero trade tag. A faucet claim or a vote has a tag specific to its scope. Tags of one credential in two scopes cannot be matched by a venue. The issuer of a blinded credential cannot match them either, since it has only a hash of the blinding factor. The issuer of an SD-JWT or a driving licence can: it wrote the salt that the tag is made of. See [Credentials](credentials.md).

## What the network layer shows

Without further steps, a node sees your IP address beside your request, and Solana's RPC sees it beside your wallet's Solana address. `solana-squared onion-gateway` on your machine hides both, on a network that [names two relays](operating.md#hide-who-asks). With no independent route, assume the operator sees your IP address. Relays that listen on the operator's own machine are left out of the public manifest, as those of the staging script are: such a network has none for you, and its operator sees your IP address.

| | Your IP address | What you ask |
|---|---|---|
| The first relay | yes | no |
| The second relay | no | no: it sees which node is asked |
| The node | no | yes |
| Solana's RPC | no: it sees the node's | the balances, blockhashes and transactions that the node asks for |

* **Two seats vouch for the relays.** The manifest names both, each with the signature of another member of the committee, and the node's own key with the operator's. The gateway takes no way on which one key vouches for two of the three, or on which two of them are on one host (`onion::OnionRoute::of`). It cannot see whether two seats are one person. If they are, that person can put your address beside your request's time and size.
* **Padding hides length within a bucket.** Lookups, sends, shielded exits, renewals and a private order with both L1 proofs share the first request bucket, which is 1 MiB on both Everyday80 and Standard128. The gateway packs long hexadecimal strings in a large `/swap` request into bytes inside the sealed message. The gateway sends a digest of the browser’s public epoch key. The node checks that digest against its manifest and restores the original JSON. Larger requests grow by a factor of four (4 MiB, 16 MiB). Nonstandard JSON encodings and extra fields can put an order in a larger bucket. Replies start at 512 KiB and grow to 2, 8 or 32 MiB. At the limit, a request uses 16 MiB plus 128 KiB and a reply uses 64 MiB plus 128 KiB. A relay can see which bucket each uses.
* **Times say more.** A look is answered at once, and a trade when its batch is certified. So the first relay can tell that you probably traded, though not what. Somebody who watches both relays can match requests by time.
* **A browser cannot do it alone.** The gateway is a program on your machine, and the page is pointed at its address.

### Solana, asked by the node

A wallet behind a gateway asks no server but the gateway. When the gateway does not answer, the wallet waits and does not go around it.

* **The vault and the payouts are one answer for everybody**, `GET /v1/oblivious/l1-snapshot`: the vault's account, whole, and the records of what its last 99 batches pay. The wallet looks for its own in it, so it names neither its address nor the batch that pays it. For a payout older than that it has to ask Solana, by the node, for the records of the batch.
* **The wallet checks the vault it is shown.** The account has the state that Solana settled last and the trail of all batches up to there. With it comes that batch's header, which has both, and which a quorum of the committee that your wallet pinned has signed (`light::settled`). A node can still show an old vault, or show a certified batch as settled before it is. Then Solana refuses the transaction that you make by it. It can also leave out the record of a payout, and your wallet then takes that for paid: ask again without the gateway, or another node.
* **Your own balance on Solana is asked for by name.** The node makes the call, so it and the RPC see that Solana address, and neither sees your address on the internet. The same goes for a transaction that you send there.
