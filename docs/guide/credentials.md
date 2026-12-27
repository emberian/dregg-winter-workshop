# Credentials

Let somebody in because of who they are, without learning who they are: over 18, a resident, a member, or simply one person once.

There are two kinds. Both give the same two outputs, so a venue handles them alike.

| | Standard credentials | Blinded credentials |
|---|---|---|
| Issued by | an issuer that does nothing new: an SD-JWT (RFC 9901) or an ISO 18013-5 mobile driving licence, signed with ES256 | an issuer that enrols people in a tree for this purpose and signs its root with ML-DSA-44 |
| Lean | `PanZk/Passkey/StandardVc`, `StandardVcSound`, `StandardVcMeaning`, `StandardVcOnce`, `StandardVcPresentation` | `PanZk/Authmesh/UniformBlindVcSlabEmit` |
| Rust | `panzk-vm/src/standard_vc.rs` | `panzk-vm/src/uniform_blind_vc.rs` |
| Shows | chosen claims, ranges of numbers and dates, and the issuer's form, which says how long a field may be and not how long it is | chosen ones of six attributes, a range of the first, a delegated capability |

An SD-JWT is signed with ES256, so a presentation of one is as strong as P-256 against forgery by the issuer's key, whatever the proof is.

## The two outputs

**A scope tag.** `vcScopeNullifier` is a hash of the schema, the credential's blinding factor and a scope that the venue names: a faucet's day or a poll. The pool's trade scope is a separate case below. One credential has one tag a scope, from whatever address it comes. Two scopes' tags of one credential cannot be matched without the blinding factor (`CredentialGate.unlinkable_across_scopes`). In a blinded credential nobody but its holder has that. The leaf that the issuer signs has a hash of it.

A venue keeps a book of the tags it has seen and takes each once. So a scope sees no more acts than there are credentials: those that an issuer enrolled in its tree, and those that a standard issuer signed (`door_sybil_bound`).

**A bus port.** `DRGLINK/BUS/v1` is a salted commitment that another proof can name. A spend of a shielded note can carry the port in its memo, and then the owner of that note is who presented the credential. The venue learns that they are one, and not which note (`gated_trade_sound`).

## Present an SD-JWT or a driving licence

1. **Profile.** How the issuer writes this type of credential: its literal bytes and a cell for each value. A value whose length would say something, such as a name, gets a cell that is wide enough for any (`text_up_to`). You make the profile from the issuer's published metadata or a sample. It is data, and one circuit serves every issuer.
2. **Request.** Which claims to open, the ranges that numbers must lie in, the validity window, the scope, and a fresh challenge.
3. **Present.** The holder's device proves that the issuer signed a text that fits the profile, that the opened claims are in it, and that the holder's key signed the challenge. That key can be in a phone's secure element or a passkey, as the credential has it.
4. **Verify.** `standard_vc::verify(profile, request, tier, presentation)` gives the tag, the port and the opened values.

```sh
cargo test --release -p panzk-zkvm --test standard_vc
```

Know these limits:

* **The tag is per credential, not per person.** An issuer that hands out ten copies of one licence with different salts and keys has given ten tags. Ask for one copy, or have an issuer that promises it.
* **The blinding factor is the issuer's salt and the holder's key,** so the holder cannot choose a second tag. The issuer can compute the tag.
* **A value wider than its cell, or a document of another form, is refused** on the holder's device. A profile is for the credentials that one issuer writes in one way.
* **An mDL's security object has a public length.** It holds digests, a key and dates, whose lengths the standard fixes, and none of the person's values.

What you can rely on: the signed text is read as JSON or CBOR with the profile's members and the holder's values in the cells, and no value can end its string or add a member (`json_meaning`, `item_meaning`). Two credentials that both show what you ask give the same statement but for the two outputs, however long their hidden values are (`lengths_hidden`).

## Present a post-quantum credential

A blinded credential is one leaf of an issuer's tree of up to 1,024. A presentation proves the path, shows the attributes that a public mask picks, and folds up to two steps of delegation without showing how many there were. Everything it rests on is TurboSHAKE256 and ML-DSA.

ML-DSA-65 is available elsewhere as a key of an account: a quorum of devices under `solana_squared::pq_wallet`. Such an account settles in a vault that goes by a quorum, and [has no way out of a frozen vault](architecture.md#what-you-keep-when-everybody-is-gone).

## Put a door on a venue

`solana_squared::credentials` in `panzk-zkvm` has what a receiver checks. A `CredentialPolicy` names the issuer and schema, the attributes that must be shown and their values, and bounds on the first. A `Venue` is that policy with the kinds of credential it takes: its own issuer's, and a `StandardPolicy` each for an SD-JWT and an mDL. `admit` checks a presentation of any of them and keeps the same two outputs (`CredentialGate.door_sound`), and `admit_spend` also checks that the note being spent is in the venue's clean set and outside its bad one.

**A trade has no per-credential tag.** The generated pool uses `UNLINKABLE_TRADE_SCOPE`. Its scope and tag are both 32 zero bytes. Shown attributes can still identify a trader. Generated venues use the network's issuer unless the operator configures additional credential policies.

## What Solana checks for a poll or a faucet

Look up `account` in `GET /credentials`. In `GET /state`, find the `venueProofs` entry for `credentials` at that address. When its `proofMode` is `l1_proof`, the door has its own ledger account. Solana checks the proof of the batch that changes it. The demo uses blinded credentials for this door.

* **The issuer updates the list.** Its signing account authorizes the old and new tree roots, epochs and faucet scopes together. Within an epoch the faucet scope stays the same. An update leaves every spent tag, vote and claim in place.
* **The holder votes or claims.** The wallet proves membership under the current root and epoch. The door checks the issuer, schema, scope, exact disclosure policy, capability and expiry. The demo checks that the holder is a person and that the hidden age is between 18 and 150 inclusive. A tag can be spent once in its scope. If the list changes before the proof arrives, the wallet needs a fresh path and proof.
* **The proof binds the result.** A vote increments the chosen option. A claim increments the count and commits the day, recipient and tag to the claims log. The faucet reads the claim from a node and sends the payment separately.

* **A pass lets one transaction in.** Put a leg of the door's account (`AcrossProof::Pass`) into a transaction of several legs. Somebody whom the door's policy lets in has then approved that transaction, until a slot that they chose. The account stays as it was, and a pass has no tag, so nobody can match two passes of one person by one. The digest of a transaction covers its salt, its exits and its accounts, and not the amounts of its legs: whoever approves one relies on the other legs' own signatures and proofs for those.

A program of yours can ask for a pass without any setting of the network. It opens its transaction and requires the door's account among the accounts. A vote, a claim and the issuer's word are of a fixed list of accounts, so beside your program's account that leg can only be a pass (`accompanied_only_by_pass`).

The three programs are `credential_word`, `credential_leg` and `credential_pass`. Their entry theorems are `word_sound`, `act_sound`, `verified_action` and `pass_sound` in `PanZk.Zkvm.SolanaSquaredCredentialLegSound`. The ledger step checks the issuer account signature. The proof of membership uses the holder's secret and the door's public capability.

No network has a door before its shielded pool yet: `gated_pool` in a manifest is refused, because no proof of a batch says whom such a door let in. The committee signs whole snapshots, including the list of leaves and the lookup from claim tags to recipients. The proof commits to the list root and the claims log root. A reader using those lookups relies on the snapshot or can replay the published entries.

## Run a network with credentials

On your machine, with an issuer that enrols whoever asks under whatever they say, a faucet that pays each credential once a day, and a poll:

```sh
solana-squared localnet up --dir net --credentials
```

`GET /credentials` then says what the doors ask, and the web app has a Credentials page in its menu. It works the same with many producers (`--profile samasika`).

For a network that others join, `solana-squared keygen --credentials` writes the same files:

* `[genesis_credentials]` in `network.toml`, which every node reads: the issuer's public key and `[genesis_credentials.poll]`. A network has it from its beginning. A node with another table makes other batches than the rest.
* `[credentials]` in the TOML file of the first node that makes batches: `issuer_key_file`, `dir` for the issuer's journal, and `faucet`, the URL of the process that pays claims. Start that one as in [A faucet](operating.md#a-faucet), at that address. Without `faucet` no claim is paid, and the poll works.

To put your own issuer in, make its key with `solana-squared credentials issuer-key --file issuer.key`. It prints what `issuer_pubkey_hex` is.

```sh
solana-squared credentials revoke   --config <sequencer.toml> --slot <place in the issuer's list>
solana-squared credentials mark-bad --config <sequencer.toml> --place <place of the note>
```

The issuer signs an update for the next batch. Once a revocation takes effect, the old root no longer works.

Know these limits:

* The issuer's list has room for 1,024 people for as long as `dir` is kept. A revoked one keeps the place.
* The issuer's day is the scope of a claim. If the node with the issuer is away at midnight UTC, the old day goes on until it is back.
* A batch takes up to sixteen names, claims and votes together. A proof-bound door takes at most one vote, faucet claim or pass in that batch. Its proof needs the first closing of the original batch.
* A proof-bound door retains 65,536 spent tags across all scopes. At that limit it refuses further votes and claims. A new day does not free space.
* An exit or a renewal needs no admission. The notes that it makes without one are not clean, and cannot be traded there.
* A merge of up to eight notes needs none either, and the note it makes without one is not clean. With an admission that shows every merged note in the clean set and outside the bad one, two notes to a proof, the note it makes is clean (Lean `gated_merge_innocent`). The wallet merges only clean notes when it shows its credential.

## Whom you trust

* **The issuer** decides who is enrolled and how often, and says which day it is. It knows every credential's attributes. Of the blinding factor it is given a hash, so neither it nor a venue can tell whose a tag is (`CredentialGate.unlinkable_by_issuer`). That holds on a network of ours too, where the issuer is a part of the first producer's node. Where few people have the attributes that a venue asks to see, those say a lot by themselves.
* **Whoever publishes the clean and the bad set** decides which deposits are innocent. Here the ledger's rules make the clean one, and the issuer the bad one.
* **The faucet** can fail to pay what the ledger says it owes. The ledger takes one claim a day from a credential, so there is no second one to pay.
* **The venue** learns the shown attributes, plus a scope tag for a claim or vote.
