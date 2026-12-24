# Credentials

Let somebody in because of who they are, without learning who they are: over 18, a resident, a member, or simply one person once.

There are two kinds. Both give the same two outputs, so a venue handles them alike.

| | Standard credentials | Blinded credentials |
|---|---|---|
| Issued by | an issuer that does nothing new: an SD-JWT (RFC 9901) or an ISO 18013-5 mobile driving licence, signed with ES256 | an issuer that enrols people in a tree for this purpose and signs its root with ML-DSA-44 |
| Lean | `PanZk/Passkey/StandardVc`, `StandardVcSound`, `StandardVcPresentation` | `PanZk/Authmesh/UniformBlindVcSlabEmit` |
| Rust | `panzk-zkvm/src/standard_vc.rs` | `panzk-zkvm/src/uniform_blind_vc.rs` |
| Shows | chosen claims, ranges of numbers and dates, the lengths of the hidden fields | chosen ones of six attributes, a range of the first, a delegated capability |

An SD-JWT is signed with ES256, so a presentation of one is as strong as P-256 against forgery by the issuer's key, whatever the proof is.

## The two outputs

**A scope tag.** `vcScopeNullifier` is a hash of the schema, the credential's blinding factor and a scope that the venue names: a faucet's day, a poll, an agent's window. One credential has one tag a scope, from whatever address it comes. Two scopes' tags of one credential cannot be matched without the blinding factor (`CredentialGate.unlinkable_across_scopes`).

A venue keeps a book of the tags it has seen and takes each once. So a scope sees no more acts than the issuer enrolled credentials (`sybil_bound_by_enrolled_humans`).

**A bus port.** `DRGLINK/BUS/v1` is a salted commitment that another proof can name. A spend of a shielded note can carry the port in its memo, and then the owner of that note is who presented the credential. The venue learns that they are one, and not which note (`gated_trade_sound`).

## Present an SD-JWT or a driving licence

1. **Profile.** How the issuer writes this type of credential: its literal bytes and its holes. You make it from the issuer's published metadata or a sample. It is data, and one circuit serves every issuer.
2. **Request.** Which claims to open, the ranges that numbers must lie in, the validity window, the scope, and a fresh challenge.
3. **Present.** The holder's device proves that the issuer signed a text that fits the profile, that the opened claims are in it, and that the holder's key signed the challenge. That key can be in a phone's secure element or a passkey, as the credential has it.
4. **Verify.** `standard_vc::verify(profile, request, tier, presentation)` gives the tag, the port and the opened values.

```sh
cargo test --release -p panzk-zkvm --test standard_vc
```

Know these limits:

* **The tag is per credential, not per person.** An issuer that hands out ten copies of one licence with different salts and keys has given ten tags. Ask for one copy, or have an issuer that promises it.
* **The blinding factor is the issuer's salt and the holder's key,** so the holder cannot choose a second tag. The issuer can compute the tag.
* What the text *means* as JSON or CBOR is not stated in Lean. The proof says that the signed bytes agree with the profile at every literal byte.

## Present a post-quantum credential

A blinded credential is one leaf of an issuer's tree of up to 1,024 an era. A presentation proves the path, shows the attributes that a public mask picks, and folds up to two steps of delegation without showing how many there were. Everything it rests on is TurboSHAKE256 and ML-DSA.

ML-DSA-65 is available elsewhere as a key of an account: a quorum of devices under `solana_squared::pq_wallet`. Such an account settles in a vault that goes by a quorum, and [has no way out of a frozen vault](architecture.md#what-you-keep-when-everybody-is-gone).

## Put a door on a venue

`solana_squared::credentials` in `panzk-zkvm` has what a receiver checks. A `CredentialPolicy` names the issuer and schema, the attributes that must be shown and their values, and bounds on the first. `admit` checks a presentation against it, and `admit_spend` also checks that the note being spent is in the venue's clean set and outside its bad one.

**Know who checks.** In a pool behind a door, the sequencer checks admissions before it takes an offer into a batch. The batch's own proof does not say that it did. The committee and Solana do not check it again.

## Whom you trust

* **The issuer** decides who is enrolled and how often. It knows every credential's attributes and blinding factor, so it can recognize its own holders' tags at any venue.
* **Whoever publishes the clean and the bad set** decides which deposits are innocent.
* **The venue** learns the shown attributes and the tag.
