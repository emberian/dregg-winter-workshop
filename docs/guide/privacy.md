# Privacy, path by path

Solana² does not have one privacy setting. What a payment shows depends on the kind of account it moves through and on how it reaches the network. Check `GET /network` for `notes`, `flow`, `tickets` and `settledBy` on the network you intend to use. Staging those features does not establish that a public deployment offers them.

## Who sees what

| Path | Everybody sees | Hidden from everybody | Who sees more |
|---|---|---|---|
| Public account | balance, amounts, who paid whom, when | nothing | |
| Shielded pool, `DRGPOOL5` notes & `FlowCurveOrder` swaps | that the pool moved, when, the nullifiers and new commitments, what went to or from the public pool, and the batch's aggregate clearing curve | the owner, note amounts, which note was spent, and individual `FlowCurveOrder` step-deltas | no node ever decrypts an individual flow order (only the batch sum opens via `FlowBatchShare` partial decryptions); the sequencer, which settles the orders, is given each one's side, size and limit (`KeeperFillCap`), and refuses an order without them |
| Sealed order / `SealedGgEnvelope` | who sent it (for open-account slot orders), its size, and the batch or ticket slab | what it asks, until its batch is locked | nobody before a quorum releases shares; single-use `GET /ggm/ticket` envelopes keep excluded orders sealed (`excluded_single_use_ticket_stays_sealed`), also from the node that gave the ticket (`TicketLease.unsealed_envelope_stays_sealed`), whereas legacy batch-wide slot keys open excluded orders with the batch |
| Child ledger with a private leg | that its parent account moved, and by how much; and which of three sizes its batch was padded to. Two batches of a size look the same, whatever ran in them and for how long | its accounts, payments and programs | whoever runs the child. Nobody else has its state, so your money there leaves only while that one helps, of a frozen vault too |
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

* **Private swaps open only as a batch sum (`FlowCurveOrder` at `POST /swap`).** Each order encrypts its multi-tick buy/sell step-deltas under Hint-MLWE over `R_q = Z_q[X]/(X^256 + 1)` using the 122-bit 2-prime NTT CRT (`PanZk.Pool.FlowCurve`, `solana_squared::flow_curve`). The 88,200-byte ciphertexts add homomorphically. Members contribute signed `FlowBatchShare` partial decryptions of the sum, 4,096 bytes of payload or 4,210 framed (`batchNoise_roundDelta`, `roundDelta_exact_of_noise_lt_half`), yielding only `AggregateExcessDemand`. **No member of the committee decrypts an individual flow order.** The sequencer has no need to: it is given the order's terms to settle it by (below). A member learns the sum alone, and a single order waits until another joins (a member refuses to open a one-order sum or replay an order across two sums). Up to `2f` colluding seats learn nothing beyond their shares (`flow_2f_collusion_view_hiding_bijection`).
* **Settlement keepers and ambient cover flow.** Paying each cleared order mints two uniform notes (money and goods, whether filled, partially filled, or refunded; `PanZk.Pool.FlowKeeperSettle`, `uniform_two_note_batch_timing_hiding`). Whoever settles an order needs its escrow opening (`KeeperFillCap`), which carries no spend key and cannot redirect funds (`keeper_zero_theft_authority`), and which has the order's side, size and limit in the clear. On the keeper path, including the proof-network demo, this is the sequencer. The separate `flowAdmit` proves admission of the encrypted order. It does not hide terms from anyone given the capability. It has the opening in its log while the order waits, so that the order is still there after a restart. In a network of many producers any of them may make the next batch, so the node that takes an order passes the opening to all of them, and each producer can read it. That an owner settles its own order, and nobody reads it, is not built. With two orders in a batch, each trader has the other's by subtraction. In a quiet batch, liquidity providers adding independent random cover curves would hide an individual trade up to the cover bound (`PanZk.Pool.AmbientFlowPrivacy`, `advantage`, `coverers_apart`; a symmetric buy/sell cover leaks the net order: `mirrored_reveals`); no node adds any.
* **A swap still shows the batch aggregate.** Everybody sees the aggregate demand/supply curve opened for the batch, the number of ciphertexts in it, and any net trade against the public pool.
* **A waiting order leaves its input note unspent.** Frozen recovery still needs the settled history, an authorized escape proof and a backed asset. A network-only test token has no corresponding Solana reserve. See [how to leave](user-manual.md#when-no-batch-comes-any-more).
* **An exit names its address and amount** on Solana. Solana pays it when somebody asks, and shows who asked beside it. If your own wallet asks, everybody sees that the note was yours. Let whoever is paid ask, or the network where it does.
* **A note begins in the open.** Everybody sees which public account paid for a note and how much is in it, or that the faucet made it. What is hidden is when it is spent, and where that goes.
* **Few users hide little.** The set you hide in is the notes of the account.
* **That the proof tells nothing more is argued, and proved only of a model.** Lean proves that a masked opening shows the same for any two witnesses, for a model of the opening under conditions on its masks. That the prover you run is that model is not proved; it checks the conditions each time it makes a proof.

### Nullifiers that a light wallet can keep up with

A spend is routed into one block of each level of a ladder of epochs. When a block's last epoch ends, a validator keeps only the root of its tree. That a note was not spent is shown by one opening for each block between the account's first epoch and now, the same blocks for every spend of an epoch, so a spend does not say how old its note is. An account younger than `2^m` epochs needs at most `2m` openings, for `m` up to the ladder's 8 levels (`RoutedNullifiers.cover_length_le`), and one more for each 256 epochs of its age after that (`cover_length_any`), and a note is spent once (`RoutedNullifiersStep.history_unique_spends`).

A wallet can make those openings itself. `GET /pool/buckets?from=0&to=1` has every nullifier of the epochs it asks for, 32 bytes each, and all it says of itself is when it last asked. It rebuilds the blocks and takes the answer only when they give the state that the account's proof has (`routed_nullifiers::ObliviousSync`). The node still sees your address: ask [through relays](operating.md#hide-who-asks) to hide it.

The wallet of the web app reads every note's record and every nullifier from `GET /state`, and looks through them itself. The node does not learn which are yours by that. The first look of a page has about 3.3 KB for each note there is. The looks after it ask for what came since, by how many of each the page has: that says when it last looked, and nothing of your notes.

### Many addresses, one secret

`LatticeDiversifiedKey` gives a wallet any number of payment addresses under one Module-LWE secret. An address is 1,584 bytes: a 16-byte index, a 1,536-byte key and the 32-byte owner root of the notes that are paid to it. The wallet scans with one secret and finds which address a payment was for. It rejects a ciphertext that is no honest payment to one of its own addresses (`decaps_sound`, `decaps_rejects_foreign`).

That two addresses of one wallet cannot be linked rests on Module-LWE and is an argument on paper, not a theorem here.

## Sealed orders and single-use GGM envelopes

**Choose the route before encrypting.** Off-chain submissions reserve a ticket. Forced L1 submissions to the new vault use an epoch public key. Neither is the Flow key that encrypts the aggregate order curve.

* **Position-free L1 envelopes.** Check the Module-LWE epoch key against the digest in the vault and submit its envelope by `ENQUEUE`. There is no user-chosen slot index, so the collision rate for concurrent senders choosing an encryption slot is 0%. The inbox still serializes appends. Retry an append conflict after checking the record and the current epoch. Solana sees the fee payer, timing, length and any attached deposit. An old epoch's decryption key must be retained until its queued entries drain, then erased. A shared epoch key does not give the per-ticket exclusion guarantee below.


* **Single-use GGM ticket envelopes (`SealedGgEnvelope`, `GET /ggm/ticket`, `slot_encrypt::ggm_envelope`).** Each committee member derives per-ticket keys from a puncturable 64-bit GGM tree over a common public matrix (headers are 1,888 bytes for 4 seats, 2,062 for 27, and 2,432 for 64). Add the message length, 29 framing bytes and 16 authentication bytes without an optional token. Slabs roll over. Verify successor roots against committee signatures. After more than two thirds of the committee seal the batch's inputs, honest members release and immediately puncture keys **only for tickets included in the locked batch**, and puncture excluded tickets without releasing them. An order left out of the batch therefore stays sealed (`excluded_single_use_ticket_stays_sealed`), and the scheme works down to small committees (`N >= 4`) without the 256-batch epoch limit.
  * **A ticket has one owner.** A member's key of a ticket opens every envelope under it, so a node that gave one ticket to two senders, or one whose keys were out, could read the first envelope by having another opened. The sender therefore asks for a ticket under a key that it makes for that ticket alone. Each member signs that the ticket is that key's, for one key a ticket, with the owner in its log before the signature leaves, and for no ticket whose keys it gave out. As many signatures as open an envelope are a lease. The sender seals only under a ticket whose lease to its own key it has checked, and signs the envelope; the envelope carries both, and members read no batch that has an envelope without them. With fewer than a third of the members lying, two keys cannot both hold a lease of one ticket (`TicketLease.one_owner`), so the keys of a ticket leave for its owner's envelope alone (`opened_holds_the_owners_envelope`). The owner's part adds 100 bytes and 68 for each signature.
  * **Who reads it first, with many producers.** The seats open an envelope for the producer that won the slot, before its block is out ([how](consensus.md#private-orders-and-envelopes)). That producer can read it and then hold its block back. The envelope is lost then, its sender is told, and what it held is no secret any more. A sealed order (below) opens after the lock and does not have this weakness.
* **Legacy batch-wide slot encryption (`submit_blind_order`, `GET /slot-keys`).** An order is encrypted to a round of the whole committee. The members release the keys of a batch once a quorum has locked it, so whoever orders the batch fixed its order without reading it.

Of the second kind:

* An order that its batch left out is opened by that batch's keys all the same.
* With fewer than 85 members, one honest member's key may by chance fit an order that was sealed to a failed round. At four members that is about one in 90,000 a failed round. `/status` says so under `sealed_across_rounds`.
* The sender's identity and fees are in the clear, since somebody has to pay for an order that does not open.
* A network that settles by proof takes no legacy slot-encrypted orders.

An order in the bundle hall can be sealed too. The hall's batch gathers orders over several slots, so the wallet sends a sealed one in the last of them: when it opens, no other order can come into its batch. One that opens earlier is not run.

* All sealed orders of a hall have one length and ask for the same work, so neither says whether it buys or sells, or how much.
* Everybody sees that your account sent one. After the batch everybody sees what it was.
* The wallet pins a digest of whom orders are sealed to (`sealers` in `/network`). It seals nothing for a node that names others.
* A sealed order is paid from the open account. A private note pays for an unsealed one.
* The page shows no estimate for one, since the node that answered would read the order.

## Handles

A handle is registered under `name_key`, a digest of the name, by one proof that the hidden name is well formed (`ObliviousNaming.obliviousNameCircuit_sound`). No later step shows the name.

A global handle can still be guessed: the key is a public function of the name, so anybody can test a list of guesses (`globalHandle_dictionary_test`). A scoped name has a salt that prevents this. A client can look a name up by taking the whole directory, or by private information retrieval, so the directory does not learn which name was asked for. That second way hides the name under an assumption: that samples of ring LWE look random. No theorem here has it. The web app does the first while the directory is small and the second after that; its Names page lists each request it made. The node still learns that somebody at your address looked, and when. A node that gives wrong rows for some names and watches who comes back could learn whether it was one of those, so the app asks such a node nothing more in private.

## Credentials

A presentation reveals the requested attributes. The generated pool uses a zero trade tag. A faucet claim or a vote has a tag specific to its scope. Tags of one credential in two scopes cannot be matched by a venue. The issuer of a blinded credential cannot match them either, since it has only a hash of the blinding factor. The issuer of an SD-JWT or a driving licence can: it wrote the salt that the tag is made of. See [Credentials](credentials.md).

## What the network layer shows

Without further steps, a node sees your IP address beside your request, and Solana's RPC sees it beside your wallet's Solana address. `solana-squared onion-gateway` on your machine hides both, on a network that [names two relays](operating.md#hide-who-asks). With no independent route, assume the operator sees your IP address. The staging relays share a host and can be omitted from the public manifest.

| | Your IP address | What you ask |
|---|---|---|
| The first relay | yes | no |
| The second relay | no | no: it sees which node is asked |
| The node | no | yes |
| Solana's RPC | no: it sees the node's | the balances, blockhashes and transactions that the node asks for |

* **Two seats vouch for the relays.** The manifest names both, each with the signature of another member of the committee, and the node's own key with the operator's. The gateway takes no way on which one key vouches for two of the three, or on which two of them are on one host (`onion::OnionRoute::of`). It cannot see whether two seats are one person. If they are, that person can put your address beside your request's time and size.
* **Padding hides length within a bucket.** A lookup and a private order with both proofs share the first request bucket, which is 2 MiB. Larger requests go to 8 MiB. Replies start at 512 KiB and grow to 2, 8 or 32 MiB. At the limit, a request uses 16 MiB plus 128 KiB and a reply uses 64 MiB plus 128 KiB. A relay can see which bucket each uses.
* **Times say more.** A look is answered at once, and a trade when its batch is certified. So the first relay can tell that you probably traded, though not what. Somebody who watches both relays can match requests by time.
* **A browser cannot do it alone.** The gateway is a program on your machine, and the page is pointed at its address.

### Solana, asked by the node

A wallet behind a gateway asks no server but the gateway. When the gateway does not answer, the wallet waits and does not go around it.

* **The vault and the payouts are one answer for everybody**, `GET /v1/oblivious/l1-snapshot`: the vault's account, whole, and the records of what its last 99 batches pay. The wallet looks for its own in it, so it names neither its address nor the batch that pays it. For a payout older than that it has to ask Solana, by the node, for the records of the batch.
* **The wallet checks the vault it is shown.** The account has the state that Solana settled last and the trail of all batches up to there. With it comes that batch's header, which has both, and which a quorum of the committee that your wallet pinned has signed (`light::settled`). A node can still show an old vault, or show a certified batch as settled before it is. Then Solana refuses the transaction that you make by it. It can also leave out the record of a payout, and your wallet then takes that for paid: ask again without the gateway, or another node.
* **Your own balance on Solana is asked for by name.** The node makes the call, so it and the RPC see that Solana address, and neither sees your address on the internet. The same goes for a transaction that you send there.
