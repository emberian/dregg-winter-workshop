# Credentials

Let somebody in because of who they are, without learning who they are: over 18, a resident, a member, or simply one person once.

There are two kinds. Both give the same two outputs, so a venue handles them alike.

| | Standard credentials | Blinded credentials |
|---|---|---|
| Issued by | an issuer that does nothing new: an SD-JWT (RFC 9901) or an ISO 18013-5 mobile driving licence, signed with ES256 | an issuer that enrols people in a tree for this purpose and signs its root with ML-DSA-44 |
| Lean | `PanZk/Passkey/StandardVc`, `StandardVcSound`, `StandardVcMeaning`, `StandardVcOnce`, `StandardVcPresentation` | `PanZk/Authmesh/UniformBlindVcSlabEmit` |
| Rust | `panzk-zkvm/src/standard_vc.rs` | `panzk-zkvm/src/uniform_blind_vc.rs` |
| Shows | chosen claims, ranges of numbers and dates, and the issuer's form, which says how long a field may be and not how long it is | chosen ones of six attributes, a range of the first, a delegated capability |

An SD-JWT is signed with ES256, so a presentation of one is as strong as P-256 against forgery by the issuer's key, whatever the proof is.

## The two outputs

**A scope tag.** `vcScopeNullifier` is a hash of the schema, the credential's blinding factor and a scope that the venue names: a faucet's day, a poll, a day at a pool's door. One credential has one tag a scope, from whatever address it comes. Two scopes' tags of one credential cannot be matched without the blinding factor (`CredentialGate.unlinkable_across_scopes`).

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

**A day at a door is one scope.** All the trades that one credential makes in a day come with one tag. The note stays hidden, and whoever sees the admissions sees which trades are one person's (`door_scope`).

**Know who checks. In a pool behind a door, the sequencer checks admissions before it takes an offer into a batch. The batch's own proof does not say that it did. The committee and Solana do not check it again.

## Run an issuer and its doors

No public network has credentials. A network of your own with one sequencer can: the sequencer is then an issuer that enrols whoever asks, under whatever they say, and keeps the doors of a faucet, a poll and, if you like, of the shielded pool. A network with many producers refuses to start with it, because the book of used tags is one sequencer's.

1. Make the issuer's key: `solana-squared credentials issuer-key --file <dir>/keys/issuer.key`.
2. Start the [faucet](operating.md) if claims are to be paid.
3. Add this to the sequencer's TOML file and start the sequencer again:

```toml
[credentials]
issuer_key_file = "<dir>/keys/issuer.key"
dir = "<dir>/credentials"           # its journal, and your commands
faucet = "http://127.0.0.1:18991"   # leave it out, and no claim is paid
gated_pool = true                   # the shielded pool takes a trade only with an admission
region = 756                        # whose adults may trade there

[credentials.poll]
id = 1                              # another question takes another id
question = "Which should this network add next?"
options = ["A second pool", "Another token"]
```

`GET /credentials` says what the doors ask, and the web app has a Credentials page in its menu.

```sh
solana-squared credentials revoke   --config <sequencer.toml> --slot <place in the issuer's tree>
solana-squared credentials mark-bad --config <sequencer.toml> --place <place of the note>
```

The issuer's tree has room for 1,024 people for as long as `dir` is kept: a revoked one keeps the place, and a new day frees none. The pool's clean set has room for 4,096 notes, and the owner of a later one cannot trade there.

## Whom you trust

* **On a network of ours the issuer and the venues are one process.** The sequencer that has `[credentials]` enrols people, checks for the faucet, counts the poll and keeps the pool's door. It is given each blinding factor at enrolment. So its operator can tell whose any tag is, and a vote is not secret from whoever counts it.
* **The issuer** decides who is enrolled and how often. It knows every credential's attributes and blinding factor, so it can recognize its own holders' tags at any venue.
* **Whoever publishes the clean and the bad set** decides which deposits are innocent.
* **The venue** learns the shown attributes and the tag.
