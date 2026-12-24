# Privacy, path by path

Solana² does not have one privacy setting. What a payment shows depends on the kind of account it moves through and on how it reaches the network. The public Devnet network, as it runs today (24 December 2026), has public accounts only.

## Who sees what

| Path | Everybody sees | Hidden from everybody | Who sees more |
|---|---|---|---|
| Public account | balance, amounts, who paid whom, when | nothing | |
| Shielded pool, `DRGPOOL5` notes | that the pool moved, when, the nullifiers and new commitments, what went to or from the public pool | the owner, the amount of a note, which note was spent | whoever makes or checks a batch of offers sees the offers, and what each was paid |
| Sealed order | who sent it, its fees, its size, the round it is for | what it asks, until its batch is locked | nobody before `t` members release their keys |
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

* **A swap shows its net amount.** Offers cross with each other at one price, and the rest goes to the public pool as one order. A single offer in a batch is therefore visible in the pool's reserves.
* **Every node that makes or checks batches learns the offers**: how much, which way, the limit and the salts. The sequencer has an offer when it comes, and the committee's members with its batch. With many producers all of them have it at once. They keep it on their disks with the batch, also one that was never filled. None can take from it (`ShieldedPublicLiquidity.every_owner_is_paid`).
* **An exit names its address and amount** on Solana. Solana pays it when somebody asks, and shows who asked beside it. If your own wallet asks, everybody sees that the note was yours. Let whoever is paid ask, or the network where it does.
* **A note begins in the open.** Everybody sees which public account paid for a note and how much is in it, or that the faucet made it. What is hidden is when it is spent, and where that goes.
* **Few users hide little.** The set you hide in is the notes of the account.
* **That the proof tells nothing more is argued, and proved only of a model.** Lean proves that a masked opening shows the same for any two witnesses, for a model of the opening under conditions on its masks. That the prover you run is that model is not proved; it checks the conditions each time it makes a proof.

### Nullifiers that a light wallet can keep up with

A spend is routed into one block of each level of a ladder of epochs. When a block's last epoch ends, a validator keeps only the root of its tree. That a note was not spent is shown by one opening for each block between the account's first epoch and now, the same blocks for every spend of an epoch, so a spend does not say how old its note is. An account younger than `2^m` epochs needs at most `2m` openings, for `m` up to the ladder's 8 levels (`RoutedNullifiers.cover_length_le`), and one more for each 256 epochs of its age after that (`cover_length_any`), and a note is spent once (`RoutedNullifiersStep.history_unique_spends`).

A wallet can make those openings itself. `GET /pool/buckets?from=&to=` has every nullifier of the epochs it asks for, 32 bytes each, and all it says of itself is when it last asked. It rebuilds the blocks and takes the answer only when they give the state that the account's proof has (`routed_nullifiers::ObliviousSync`). The node still sees your address: ask [through relays](operating.md#hide-who-asks) to hide it.

The wallet of the web app reads every note's record and every nullifier from `GET /state`, and looks through them itself. The node does not learn which are yours by that. The first look of a page has about 3.3 KB for each note there is. The looks after it ask for what came since, by how many of each the page has: that says when it last looked, and nothing of your notes.

### Many addresses, one secret

`LatticeDiversifiedKey` gives a wallet any number of payment addresses under one Module-LWE secret. An address is 1,584 bytes: a 16-byte index, a 1,536-byte key and the 32-byte owner root of the notes that are paid to it. The wallet scans with one secret and finds which address a payment was for. It rejects a ciphertext that is no honest payment to one of its own addresses (`decaps_sound`, `decaps_rejects_foreign`).

That two addresses of one wallet cannot be linked rests on Module-LWE and is an argument on paper, not a theorem here.

## Sealed orders

The order is encrypted to a round of the whole committee. The members release the keys of a batch once a quorum has locked it, so whoever orders the batch fixed its order without reading it.

* An order that its batch left out is opened by that batch's keys all the same.
* With fewer than 85 members, one honest member's key may by chance fit an order that was sealed to a failed round. At four members that is about one in 90,000 a failed round. `/status` says so under `sealed_across_rounds`.
* The sender's identity and fees are in the clear, since somebody has to pay for an order that does not open.
* A network that settles by proof takes no sealed orders.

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

A presentation shows the attributes that the venue asks to see, a tag for the venue's scope, and nothing else of the credential. Tags of one credential in two scopes cannot be matched by a venue. The issuer of a blinded credential cannot match them either, since it has only a hash of the blinding factor. The issuer of an SD-JWT or a driving licence can: it wrote the salt that the tag is made of. See [Credentials](credentials.md).

## What the network layer shows

Without further steps, a node sees your IP address beside your request. `onion-gateway` sends requests through two relays: the first knows you and not the request, the second knows the node and not you. Somebody who watches both can match requests by time. Nobody runs such relays for the Devnet network, so its operator sees your IP address.

The relays carry requests to a node and nothing else. The wallet asks Solana's RPC itself: for the balance of its own Solana address and the state of the vault, about once a batch while its page is open. So `api.devnet.solana.com` sees your IP address beside your wallet's Solana address, with a gateway or without one. A VPN or Tor hides the IP address from it.
