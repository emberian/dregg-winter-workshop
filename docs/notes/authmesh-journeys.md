# Authmesh through a participant's eyes

15 December 2026. A payment to a name, an encrypted delivery to a role and an authorized action exercise different parts of Authmesh. The test that matters is whether a new recipient can find their payment, claim it and exercise only the authority they were given after the original sender leaves.

## What a user can reach

| Action | Working path | What remains open |
| --- | --- | --- |
| Look up a person | The [browser Lab](../../dreggference/web/src/lab.ts#L454) calls the [daemon's naming lab](../../dreggference/crates/dreggference-node/src/protocol_lab/naming.rs#L679). The daemon constructs a real EpochPIR client and mirror. | The browser sends the name and mode to the daemon. The daemon can see them. Move query generation, verification and decryption inside the wallet before promising privacy from that daemon. Keep private names and salts out of the Lab. |
| Send to a recipient who has never enrolled | The [Cipherclerk bridge](../../dreggference/web/src/cipherclerk.ts#L145) exposes cohort metadata, deposit, claim and graduation. The [daemon](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5598) accepts a gate condition. The claimant requests blinded shares, then submits a JoinSplit through the same claim endpoint with `action=sweep_and_graduate`. | These are artifact-level operations. The Lab console expects wallet-built inputs. The daemon [creates the escrow secret](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5750) and [loads all seats](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L610) of its Standard128 two-of-three cohort. Independent seat operation and sender-side custody remain separate work. |
| Send again | The [graduated record](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5651) lets a subsequent send for the same gate use direct DRGDISC2 delivery. [Reload](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L7136) rebuilds the directory. | The original sweep targets Layerless Spine. Check the [recipient's actual tree](../../dreggference/web/src/settlement.ts#L24), updated opening and supported spend route. A successful lookup cannot establish a spendable L1 balance. |
| Share a result with several roles | [DRGRABE1](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L2395) supports role envelopes. The [prefix scope](../../panzk/crates/panzk-zkvm/src/prefix_umem.rs#L208) and [passkey implementation](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L2114) define matching policy IDs. | Reading a copy conveys no general right to act for the sender. Test role rotation separately from revoking a future operation. Plaintext already learned cannot be recalled. |
| Choose an inference operator | [dregg-id](../../identity/crates/dregg-id/src/node.rs#L407) supplies epoch membership against a pinned root. [Worker discovery](../../dreggference/crates/dreggference-node/src/worker_discovery.rs#L440) separately checks adverts against operator, bond and model records. | A person's naming record, a service endpoint and the payee's Pool5 owner root serve distinct purposes. Require an independently accepted quote binding the actual operator, job, price and payee. |

## A wallet feature hiding in the SDK

[Chapter 9](../manual/ch09-naming-and-pq-authmesh.typ#L25) describes four delivery regimes. The [SDK resolver](../../dreggference/crates/dreggference-sdk/src/oblivious_naming.rs#L3927) already combines three. The SDK and the new watcher integration exercise it. The browser send form still uses a wallet descriptor directly. The role envelope is a separate choice.

* Choose a [name scope](../../dreggference/crates/dreggference-sdk/src/oblivious_naming.rs#L1645) independently of the delivery method. A scoped secret uses a private salt. Publicly guessable handles remain guessable even when their syntax was proved privately.
* A verified hit checks local [petname pins and sequence](../../dreggference/crates/dreggference-sdk/src/oblivious_naming.rs#L3764) before sealing a direct envelope. Persist that book across wallet restarts. Require explicit confirmation for an owner change.
* A verified gap for an eligible web domain can select DNS-origin WIBE under a supplied policy. A failed lookup or timeout supplies no such proof. The GitHub route in the daemon test uses a separately specified gate.
* With an explicit offline context the resolver can build a DRGBLE1 escrow for a note key. Track who retains the ciphertext, receipt and directory state needed for that path.

## Where authority begins

[Bushel's Lean model](../../panzk/lean/PanZk/Bushel/Authmesh.lean#L6) gives grants a target scope, operation mask, budget interval, expiry and caveats. Its guarantees assume a host authenticated the caller, target and issuers. [BushelHost](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2795) constructs the call context. The [QSAG folded authenticator](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs#L1) uses a pinned root scope and current registry root. Its folded grant carries no third-party caveat. Exercise the explicitly caveated grant path for one-shot discharges.

The [WIBE policy check](../../dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs#L908) checks the root, region, operation subset, upper era bound, claimed fresh discharges and a digest bound to the ephemeral key root and proof bytes. The [anchor check](../../dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs#L744) uses an exact digest or a signature from a pinned key. A separate predicate verifier can be installed. The daemon cohort setup shown above uses the default parameters. This path alone cannot establish that a particular Bushel consumed a discharge or still permits an action. The [daemon fixture](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L8019) transports an example string as `auth_grant_b64`.

## A named watcher

The [watcher test](../../dreggference/crates/dreggference-sdk/tests/market_delivery.rs) registered a scoped secret name, finalized a directory epoch and used Everyday80 EpochPIR with an independently supplied local root. The petname book refused an owner mismatch. After explicit confirmation of the replacement identity, the resolver sealed the 80-byte Dragon’s Breath ticket to the current record. The prior custodian could not open the new ticket. The replacement picked up the encrypted watch state and checked the separately retained digest, lease and ledger before reporting three earned ticks.

This ran with a local mirror and two loopback replicas. Out-of-band confirmation is an input to the test. It neither proves authority to rotate a real registry entry nor revokes access to old material. The watcher can schedule collection without a payment secret.

## Still open

Send a watcher handoff to a named custodian. Give them a Lair grant scoped to inspect one lease and request reconciliation. Use [private pickup](market-delivery.md) for the encrypted handoff and keep the expected digest independently. Restart the wallet, rotate the directory owner, revoke the old grant and replay the old notification. A valid historical delivery should remain intelligible. Only the current holder may resume the pending operation. Require no signer key in the courier, no authority to release a token, and no duplicate host effect. Keep a failed directory query distinct from a proven miss.

## Local evidence

Sixteen additional checks passed from existing compiled test executables in this workspace. These observations predate the combined build. The named watcher above was checked separately with the rebuilt libraries. No live transactions were submitted.

| Crate and test filter | Passed |
| --- | ---: |
| dreggference-sdk · [oblivious_naming::tests](../../dreggference/crates/dreggference-sdk/src/oblivious_naming.rs#L4133) | 6 |
| panzk-zkvm · [bushel_cap_fold::tests](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs#L373) | 4 |
| panzk-zkvm · [third-party caveat](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L7675) and [target-bound discharge](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L7986) | 2 |
| panzk-passkey · [role KEM](../../panzk/crates/panzk-passkey/src/prf_custody.rs#L3195) and WIBE ephemeral tree | 2 |
| dsig-dark-coord · [Standard128 WIBE gate conditions](../../dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs#L5544) | 1 |
| dreggfi-devnetd · [deposit, claim, sweep, graduation, direct send and role opening](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L7981) with chain submission disabled | 1 |
