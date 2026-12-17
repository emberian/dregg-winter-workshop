# Installing a trusted application

This private pilot runs Python modules installed by the ordering host. See
[the complete run](../docs/notes/community-press.md) and the [independent
ticket application](test_predictions.py). A new developer supplies a
module or class with a pure `decide(state, command, signers)` function
and registers it by name in the installation passed to `Node`. No kernel
edit is needed. Pin the same registry at readers.

```python
from community_press import delta
from community_press.kernel import Node, key_id

node = Node(path, {"delta": delta})
node.create("press", key_id(editor), list(map(key_id, council)), {key_id(editor): 5})
cmd = delta.play(1, key_id(musician), "east", [0, 15, 60, 120])
proposal = node.preview("delta", cmd, [key_id(editor), key_id(musician)])
signed = node.prepare("delta", cmd, [editor, musician])
receipt = node.submit(signed)
assert node.submit(signed) == node.receipt(receipt["revision"])
```

Here the editor, musician and three councillors hold distinct Ed25519
private keys and `path` names a fresh SQLite file. The helper can sign with
co-located keys. For separate signers, [joint review](interview.py) combines
signatures over byte-identical actions. A different application can advance
the head during review. Repeat review against the new head in that case.

## State and permissions

* Canonical data consists of text-keyed dictionaries, lists, strings,
  integers, booleans and null. `canonical` uses compact sorted ASCII JSON.
  `digest` is SHA-256 of those bytes. Key IDs are lowercase raw public key hex.
* The action includes installation-bound prior head, name, revision,
  epoch, app and command. The head commits to prior decisions, signer sets,
  resulting state and receipts. The installation digest includes kernel and
  directly registered Python source files. It detects drift. The host is
  trusted to load them and pin dependencies. Migration needs the old code.
* `state` contains name, editor, council, epoch, balances, apps, installation,
  head and revision. The last committed revision starts at zero. Mutate only
  your entry under `state["apps"]`. Check all authority against `signers`,
  a frozen set of key IDs. Raise `ValueError` on refusal.
* Return a dictionary result, a list of durable effect descriptions and a
  list of transfers. Each transfer is `[payer, recipient, positive_integer]`.
  **Application code authorizes debits.** The kernel checks sequential
  solvency and commits the entire transition or none of it. A dishonest
  installed application could spend another principal's balance. This
  pilot has no sandbox. Keep secrets, clocks, I/O and randomness out of
  decisions. An application's dispatcher must verify commitment and make
  delivery idempotent at its destination.
* `preview` operates on a disposable copy. `preview_step` advances the
  caller's detached snapshot for multi-step rehearsals. Neither signs or
  dispatches anything. Quotes and previews do not lock balances.

## Recovery

Resubmit the exact saved envelope after an uncertain reply. A conflicting
decision at its revision fails. A fresh signature on a new head can buy
again unless the application implements its own once-only rule. A receipt
records intended delivery, and the receiving inbox separately confirms it.

Two councillors may rotate the editor. Council replacement also requires
the entire incoming council to sign. Both advance the epoch. The old
printer mandate remains payable and the old revocable deputy grant expires.

`node.replay(expected_head)` checks the local store. `Node.verify_packet(apps,
node.packet(), expected_head)` derives state and receipts independently from
genesis and the signed actions. Protect the packet as private role history.
Obtain the expected head independently. A stale authentic prefix can still
pass when paired with its own stale pin. Independent copies can fork.
