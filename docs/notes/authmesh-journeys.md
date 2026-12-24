# Authmesh through a participant's eyes

> The site and the daemon of this page were retired on 2026-12-22. It is kept as a record, and its links lead to the last revision that had each file. What names and capabilities do today is in [Solana²'s documentation](../guide/README.md).

15 December 2026. A payment to a name, an encrypted delivery to a role and an authorized action exercise different parts of Authmesh. The test that matters is whether a new recipient can find their payment, claim it and exercise only the authority they were given after the original sender leaves.

## What a user can reach

| Action | Working path | What remains open |
| --- | --- | --- |
| Look up a person | The [browser Lab](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/lab.ts#L454) calls the [daemon's naming lab](../../dreggference/crates/dreggference-node/src/protocol_lab/naming.rs#L679). The daemon constructs a real EpochPIR client and mirror. | The browser sends the name and mode to the daemon. The daemon can see them. Move query generation, verification and decryption inside the wallet before promising privacy from that daemon. Keep private names and salts out of the Lab. |
| Send to a recipient who has never enrolled | The [Cipherclerk bridge](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/cipherclerk.ts#L145) exposes cohort metadata, deposit, claim and graduation. The [daemon](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5598) accepts a gate condition. The claimant requests blinded shares, then submits a JoinSplit through the same claim endpoint with `action=sweep_and_graduate`. | These are artifact-level operations. The Lab console expects wallet-built inputs. The daemon [creates the escrow secret](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5750) and [loads all seats](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L610) of its Standard128 two-of-three cohort. Independent seat operation and sender-side custody remain separate work. |
| Send again | The [graduated record](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5651) lets a subsequent send for the same gate use direct DRGDISC2 delivery. [Reload](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L7136) rebuilds the directory. | The original sweep targets Layerless Spine. Check the [recipient's actual tree](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/settlement.ts#L24), updated opening and supported spend route. A successful lookup cannot establish a spendable L1 balance. |
| Share a result with several roles | [DRGRABE1](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L2395) supports role envelopes. The [prefix scope](../../panzk/crates/panzk-zkvm/src/prefix_umem.rs#L208) and [passkey implementation](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L2114) define matching policy IDs. | Reading a copy conveys no general right to act for the sender. Test role rotation separately from revoking a future operation. Plaintext already learned cannot be recalled. |
| Choose an inference operator | [dregg-id](../../identity/crates/dregg-id/src/node.rs#L407) supplies epoch membership against a pinned root. [Worker discovery](../../dreggference/crates/dreggference-node/src/worker_discovery.rs#L440) separately checks adverts against operator, bond and model records. | A person's naming record, a service endpoint and the payee's Pool5 owner root serve distinct purposes. Require an independently accepted quote binding the actual operator, job, price and payee. |

## Contacts a wallet user can try

Open Send, paste a receiving descriptor and choose **Review and pin**. Compare the owner fingerprint and directory ID over an independent channel. A changed descriptor blocks the pinned send. Remove a pin explicitly before replacing it. These local browser names last until lock or reload. A local alias conveys no global registration.

An agent with access to [Cipherclerk](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/API.md) can call `requestSelectedContact()`. Each call asks for consent to share the current public descriptor, owner root and pool scope. A change of selection, session or pool during review invalidates approval. Pass the approved object to the worker as [buyer_contact](paid-inference-cli.md#prepare-a-claim-after-disconnect) when it identifies the funded refund owner. The method does not export the address book or sign a send. Isolate callers that should have only this capability from the rest of the page.

## Resolving pinned names from the SDK

[Chapter 9](../manual/ch09-naming-and-pq-authmesh.typ#L25) describes four delivery regimes. The [SDK resolver](../../dreggference/crates/oblivious-naming/src/lib.rs) already combines three. The SDK and the new watcher integration exercise it. The browser send form still uses a wallet descriptor directly. The role envelope is a separate choice.

* Choose a [name scope](../../dreggference/crates/oblivious-naming/src/lib.rs) independently of the delivery method. A scoped secret uses a private salt. Publicly guessable handles remain guessable even when their syntax was proved privately.
* A verified hit checks local [petname pins and sequence](../../dreggference/crates/oblivious-naming/src/lib.rs) before sealing a direct envelope. Persist that book across wallet restarts. Require explicit confirmation for an owner change.
* A verified gap for an eligible web domain can select a committee slot assigned to its DNS-origin gate. A failed lookup or timeout supplies no such proof.
* With an explicit offline context the resolver can build a DRGBLE1 escrow for a note key. Track who retains the ciphertext, receipt and directory state needed for that path.

## Where authority begins

[Bushel's Lean model](../../panzk/lean/PanZk/Bushel/Authmesh.lean#L6) gives grants a target scope, operation mask, budget interval, expiry and caveats. Its guarantees assume a host authenticated the caller, target and issuers. [BushelHost](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2826) constructs the call context. The [folded authenticators](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs) use a pinned root scope and current registry root. The hidden hops encode no third-party caveats. A host can require evidence independently of the route taken by the delegate.

A seat of a [committee slot](../../dsig-v2/crates/dsig-dark-coord/src/gate_slot.rs) checks the root, region, operation subset, era bound, discharges and a tag over the slot and the claimant's ephemeral key root. A separate predicate verifier can be installed. This path alone cannot establish that a particular Bushel consumed a discharge or still permits an action.

## A privately delegated API call

Suppose an agent can settle up to 500 units on tab 1. The deployment also requires a quote from an approved API for each delegated settlement. Which participant knows which facts?

* The credential issuer knows the issued attributes. The holder proves membership, a range predicate and a chain of attenuations. The host sees the root, caller, selected attributes and effective grant. Intermediate holders and hop count stay hidden.
* The [API verifier](stapled-api.md) checks the pinned request template and response field. In this fixture the mint is public and the three bytes for the side are private. The notary signs the transcript commitment and a token naming the holder, scope, action digest, expiry and one-shot nonce.
* The holder signs the call including the token. The action digest excludes the evidence, so the notary can bind the token to the exact operation before the holder builds the presentation. The host checks both and consumes the nonce on acceptance.

Register the oracle under its authenticated terms, then call [require_delegated_oracle](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2789) with an independently expected digest. Registration tells the host how to verify a condition. Requiring it makes it mandatory on all delegated signed calls for that exact root and object. Multiple requirements accumulate. The owner's direct calls remain separate. The [check](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L3133) is shared by a clear delegation chain, a local slot and a private folded proof. No additional proof circuit is needed.

Two local [Everyday80 runs](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs#L433) used 129,424 and 130,352 bytes for the combined credential and two-hop grant proof. The request used 215,608 bytes and the response 217,848 in both. The three proof payloads totaled 562,880 and 563,808 bytes, excluding signatures, wire records, attestation and framing. The host settled 350 once. It rejected absent and unbound evidence, a freshly proved 351 with the 350 authorization, and a new action with the consumed nonce. The quote is a condition on the settlement. The fixture does not derive 350 from the price or prove the source of the private request bytes.

[Lean](../../panzk/lean/PanZk/Bushel/DelegatedOracle.lean) starts with a verified context. Adding requirements attenuates its grant. Once their action-bound tokens are present, every operation retains its original acting principal, even under amplification. Successful consumption spends a matching key for each requirement. This models the authority decision. The cryptographic checks and Rust implementation are separate obligations.

The test uses a local tab and local notary seats. The [restart experiment](authmesh-restart.md#a-cold-verifier-for-a-folded-call) sends the full signed call and a checkpoint to a fresh embedded host. It rebuilds public oracle policy before checking the saved state. The standard [daemon](../../panzk/crates/panzk-zkvm/src/spined.rs) still admits chain and slot calls. Its genesis, journal and authenticator need folded-call integration.

From the workshop root, run the private call and the clear-chain and slot controls together.

```sh
(cd panzk/lean && lake env lean -j1 PanZk/Bushel/DelegatedOracle.lean)
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- everyday80_folded_delegation a_pqtlsn_oracle_caveat --test-threads=1 --nocapture
```

## A named watcher

The [strict recipient API](../../dreggference/crates/dreggference-sdk/src/named_recipient.rs) returns a checked wallet descriptor for an existing local contact. Supply the exact local name, verified directory scope, pinned discovery key ID, guardian root and trusted era. It refuses a missing record, an expired lease and an unconfirmed change of owner. The issuer must authenticate the directory snapshot separately. A successful lookup advances the contact's minimum record sequence and epoch.

Use [PetnameBook::snapshot](../../dreggference/crates/oblivious-naming/src/persistence.rs) to serialize the book privately. Persist the new bytes before advancing their independently protected digest. Restoring both bytes and digest from the same stale backup cannot establish freshness. The snapshot does not include separate delivery-key pins. Retain those with the wallet's trusted configuration.

The [joined test](../../dreggference/crates/dreggference-sdk/tests/market_delivery.rs) registers a scoped secret name and uses Everyday80 EpochPIR. After an owner mismatch, explicit confirmation of the replacement allows a fresh lookup. The updated book survives serialization. The previous custodian cannot open the new ticket. The replacement retrieves the watch over loopback, checks the separately retained digest and observes three earned ticks. The controller accepts a matching authenticated recommendation once.

[DelegatedWatch](../../dreggference/crates/dreggference-sdk/src/delegated_watch.rs) distinguishes observation and requesting collection. Configure a unique target for each lease, bind the host and holder, and supply trusted clocks for grant era and pool slot. [Separate controls](../../dreggference/crates/dreggference-sdk/tests/delegated_watch.rs) exercise revocation, re-granting the same slot, a different host, a read-only watcher, expiry, changed earnings and an already consumed channel. No payment word or spend authority travels with the observation.

## Still open

These tests use a local mirror, an authenticated fixture keyring and independently supplied identity pins. Integrate persistent grant restoration and real operator authentication with the live wallet. [Checkpoint and restore](../../dreggference/crates/dreggference-sdk/src/delegated_watch.rs#L153) can retain a pending recommendation under the controller's own recovery key. Persist the encrypted checkpoint and advance its separately protected pin before sending the attempt outside the controller. Recovery checks the current capability, holder and watch. The [restart test](../../dreggference/crates/dreggference-sdk/tests/delegated_watch.rs#L147) exercises both sides of scheduling. A scheduled attempt says nothing about host acceptance. Reobserve the leaf and spent status and reconcile the [submission journal](solana-payword-rpc.md) before retrying or reporting a payout. An owner rotation cannot erase material that the previous holder already received.

## Local evidence

Sixteen additional checks passed from existing compiled test executables in this workspace. These observations predate the combined build. The named watcher above was checked separately with the rebuilt libraries. No live transactions were submitted.

| Crate and test filter | Passed |
| --- | ---: |
| oblivious-naming · [tests](../../dreggference/crates/oblivious-naming/src/lib.rs) | 6 |
| panzk-zkvm · [bushel_cap_fold::tests](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs#L373) | 4 |
| panzk-zkvm · [third-party caveat](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L7675) and [target-bound discharge](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L7986) | 2 |
| panzk-passkey · [role KEM](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L3195) and the one-time seat key tree | 2 |
| dsig-dark-coord · [gate_slot::tests](../../dsig-v2/crates/dsig-dark-coord/src/gate_slot.rs) | 4 |

## Receiving a grant, exercising it and recovering the answer

The [role delivery test](../../dreggference/crates/dreggference-sdk/tests/mesh_release.rs)
gives an auditor and a payee access to the same owner-authorized grant.
The auditor reads the encrypted envelope. Two seats out of three release
the payee's copy. Only the designated holder can sign the operation.
Bushel enforces the 500-unit ceiling and expiry even while the release
anchor still verifies. This SDK fixture uses Standard128 seat keys, a claim
tagged for one slot and one key root, a local keyring and a test floor.
It exercises a different delivery path from the private folded proof.

A third permission matters after execution. In the [lost reply design](lost-reply.md),
a recipient may have permission to fetch an encrypted answer without
permission to order new work. The holder's current read rights, the
worker's earned payment and the completed action have distinct lifetimes.

[DelegatedChoice.lean](DelegatedChoice.lean) asks who retains an unresolved
choice. A wallet authorizing an arbitrary subset of 128 providers must
retain 128 policy bits across every set of participants promised to
survive. Two halves and their XOR let any two of three resolvers recover
the policy with 64 bits each. This assumes correct, same-version shares
and known departures. It provides availability only. A deployment still
needs privacy, version agreement and a single authoritative spend decision.

A returning wallet also needs a consistent view during discovery. Run
`node docs/notes/participant-absence.mjs` for the offline
[page reader experiment](participant-absence.mjs) with a synthetic daemon
and stub decryptor. Moving only the Spine tip and tree on request two or
five prevents all eight attempts from completing. A simulated pinned view
finishes in five requests and retains the earlier spent marker.
