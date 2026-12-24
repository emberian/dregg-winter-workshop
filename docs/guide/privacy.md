# Privacy, path by path

Solana² does not have one privacy setting. What a payment shows depends on the kind of account it moves through and on how it reaches the network. A network settled by proof, as the public Devnet one is, has public accounts only.

## Who sees what

| Path | Everybody sees | Hidden from everybody | Who sees more |
|---|---|---|---|
| Public account | balance, amounts, who paid whom, when | nothing | |
| Shielded pool, `DRGPOOL5` notes | that the pool moved, when, the nullifiers and new commitments, what went to or from the public pool | the owner, the amount of a note, which note was spent | whoever clears a batch of offers sees the offers |
| Sealed order | who sent it, its fees, its size, the round it is for | what it asks, until its batch is locked | nobody before `t` members release their keys |
| Child ledger with a private leg | that its parent account moved, and by how much | its accounts and payments | whoever runs the child |
| Handle, `@name` | the digest of the name, that an entry exists | the name in the transaction | anybody who guesses the name can test the guess |
| Generative piece | its picture or an encryption of it, digests, that it was minted or changed hands, when | the seed, the rules, the holder, the traits | the holder: the picture and the traits. A former holder keeps them |
| Request to a node | nothing | | the node: your address and what you asked |

## Public accounts

A batch's data is published, so anybody can run it again. That is what lets a stranger settle, prove, and leave without the operator. It also means that every balance and every payment between public accounts can be read by anybody, for good.

An account under one-time keys shows a new key with each payment. That is against forgery by a quantum computer. It does not hide that the payments are of one account.

## Shielded notes

A shielded account holds `DRGPOOL5` notes. Its balance is public and the split among owners is not. A spend shows two nullifiers and up to three new commitments, with a proof that the inputs exist, are the spender's and add up.

Things to know:

* **A swap shows its net amount.** Offers cross with each other at one price, and the rest goes to the public pool as one order. A single offer in a batch is therefore visible in the pool's reserves.
* **The clearer learns the offers** and cannot take from them (`ShieldedPublicLiquidity.every_owner_is_paid`).
* **An exit names its address and amount** on Solana.
* **Few users hide little.** The set you hide in is the notes of the account.
* **That the proof tells nothing more is argued, and proved only of a model.** Lean proves that a masked opening shows the same for any two witnesses, for a model of the opening under conditions on its masks. That the prover you run is that model is not proved; it checks the conditions each time it makes a proof.

### Nullifiers that a light wallet can keep up with

A spend is routed into one block of each level of a ladder of epochs. When a block's last epoch ends, a validator keeps only the root of its tree. A wallet shows that a note was not spent by one opening for each block between the note's birth and a recent horizon. A note younger than `2^m` epochs needs at most `2m` openings, for `m` up to the ladder's 8 levels (`RoutedNullifiers.cover_length_le`), and one more for each 256 epochs of its age after that (`cover_length_any`), and a note is spent once (`RoutedNullifiersStep.history_unique_spends`).

A node answers with those openings at `POST /light/routed-nullifier`. The request names the nullifier key, so ask your own node, or [through relays](operating.md#hide-who-asks).

### Many addresses, one secret

`LatticeDiversifiedKey` gives a wallet any number of payment addresses under one Module-LWE secret. An address is 1,584 bytes: a 16-byte index, a 1,536-byte key and the 32-byte owner root of the notes that are paid to it. The wallet scans with one secret and finds which address a payment was for. It rejects a ciphertext that is no honest payment to one of its own addresses (`decaps_sound`, `decaps_rejects_foreign`).

That two addresses of one wallet cannot be linked rests on Module-LWE and is an argument on paper, not a theorem here.

## Sealed orders

The order is encrypted to a round of the whole committee. The members release the keys of a batch once a quorum has locked it, so whoever orders the batch fixed its order without reading it.

* An order that its batch left out is opened by that batch's keys all the same.
* With fewer than 85 members, one honest member's key may by chance fit an order that was sealed to a failed round. At four members that is about one in 90,000 a failed round. `/status` says so under `sealed_across_rounds`.
* The sender's identity and fees are in the clear, since somebody has to pay for an order that does not open.
* A network that settles by proof takes no sealed orders.

## Handles

A handle is registered under `name_key`, a digest of the name, by one proof that the hidden name is well formed (`ObliviousNaming.obliviousNameCircuit_sound`). No later step shows the name.

A global handle can still be guessed: the key is a public function of the name, so anybody can test a list of guesses (`globalHandle_dictionary_test`). A scoped name has a salt that prevents this. A client can look a name up by taking the whole directory, or by private information retrieval, so the directory does not learn which name was asked for. That second way hides the name under an assumption: that samples of ring LWE look random. No theorem here has it. The web app does the first while the directory is small and the second after that; its Names page lists each request it made. The node still learns that somebody at your address looked, and when. A node that gives wrong rows for some names and watches who comes back could learn whether it was one of those, so the app asks such a node nothing more in private.

## Credentials

A presentation shows the attributes that the venue asks to see, a tag for the venue's scope, and nothing else of the credential. Tags of one credential in two scopes cannot be matched by a venue. The issuer can match them, since it knows the blinding factor. See [Credentials](credentials.md).

## What the network layer shows

Without further steps, a node sees your IP address beside your request. `onion-gateway` sends requests through two relays: the first knows you and not the request, the second knows the node and not you. Somebody who watches both can match requests by time. Nobody runs such relays for the Devnet network, so its operator sees your address.
