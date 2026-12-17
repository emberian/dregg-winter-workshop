# May the library play this interview?

I maintain an oral history editor. A narrator hears an exact cut and approves it for a particular library. The editor can fix a splice offline. If the audio changes, both people must approve the new cut. Until release commits, either may withdraw. Afterwards the library may already have a copy.

I'd keep the editor in its existing browser tab. Give me a library for **one shared decision**. I like how the [SDK finish gate](../../../dreggference/crates/dreggference-sdk/src/personal/finish.rs) restricts a deputy to an approved outbound action. I want that for recordings, without a wallet. The editor can disappear between approval and delivery.

## The API I'd try first

Proposed TypeScript, with a node-owned confirmation screen that plays the sealed bytes and displays the pinned recipient. Each participant confirms independently. The editor never receives the narrator's signing key.

```ts
const cut = await desk.seal(renderedAudio)
const offer = await collection.propose({
  item: interview, edition: cut, recipient: library.key,
  required: [narrator.key, editor.key],
})
await offer.invite()
// In each participant's separate session
await desk.review(offer).approve()
// At the editor, once both approvals arrive
await offer.release()
// After a crash, recover the original decision and the current draft separately
const receipt = await collection.decision(offer.id)
const current = await collection.current(interview)
```

The collection pins the two roles. An offer commits to its collection, interview, exact bytes, library key, roles and fresh revision. Replacing a draft, withdrawing consent and releasing all compete for the same current offer. Returning to identical audio creates a fresh revision. Retrying a lost response reopens the original decision. Show separate states for release authorized, package delivered and library acknowledged. A later takedown request cannot erase an earlier disclosure.

## The missing adapter

Start with one trusted custodian holding encrypted drafts and controlling key release. Its checker authenticates signatures, then uses [the observer's local publication transaction](../../../panzk/research/public_agent/publication.py#L124) to advance the head and record a delivery instruction together. Keep secrets outside that public archive. A replacement dispatcher reads the committed instruction and delivers the same sealed package to a library that deduplicates by decision. [Activity tables](../../../activities/Core.lean) could drive retries. [CapTP revocation](../../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1227) can retire access to drafts. Neither supplies the race decision. Independent database copies can disagree.

## Give this to a stranger

The [local decision experiment](decision.py) exercised all six orders of
release, withdrawal and replacement plus a concurrent race. A dispatcher
consulted the original decision after the draft had reopened at the same
digest. Only release triggered the library inbox. Sending its opaque
reference twice caused one advance and one retry. This uses trusted
SQLite stores and assumes prior approval. It has no audio, key release,
signature checks or network. A conflict can mean the offer has already
closed. Ask for its receipt before reporting an outcome.

Ship a standalone package and two example invitations. Ask another developer to build a library inbox without editing the node. Race withdrawal against release, interrupt immediately after commit and retire the editor. Require no decryption key delivered if withdrawal won, or one readable edition despite duplicate delivery if release won. Repeat with an edit reverted byte for byte and replay the first approvals. Require fresh consent. If success needs an operator to inspect a database, the API failed.
