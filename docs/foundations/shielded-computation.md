# What would a shielded note have to prove to pay for computation?

A client wants to fund a private job, go offline and let a worker collect
when the right encrypted answer is available. Three things have to survive
independently. The worker needs evidence of the work. The client needs a way
to recover the answer. Both need an unambiguous rule for who can take the
money and when. A signature on an output root alone addresses none of these
completely.

## Follow the value before generalizing

* [Solana Pool5](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs)
  spends two inputs into two outputs with an explicit relayer fee and
  recipient binding. The [note](../../dreggference/crates/dreggference-wire/src/pool5.rs)
  holds an asset, 64-bit value, owner root, application tag and salt.
  The standard spend admits only ordinary real inputs. A typed output has
  to come back through a rule that knows what its tag means.
* [Ethereum's spendPrivate statement](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs)
  has two inputs and three outputs. Output zero permits a tag, the second
  is ordinary change, and the third pays a relayer privately. A public exit
  exposes its asset, amount and recipient. Two real notes share a hidden
  asset. The spend binds the pool, root, nullifiers, new commitments and memo
  hash. [JSPQ](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
  is a native proof of this relation. The Ethereum vault still needs its
  complete verifier. The [second JoinSplit pool](../../dreggference/lean/Dreggference/Evm/DreggFiVaultJoinSplit.lean)
  has a distinct statement and hash format.
* [Shielded PayWord](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
  binds a chain, price, maximum ticks, expiry and both owners. A positive
  cumulative claim and a timeout refund consume the same note. The public
  mode and expiry leak information. Payee collection after expiry can race
  refund. Set a service cutoff early enough for collection and specify the
  ordering domain and grace period. The [Lean result](../../panzk/lean/PanZk/Pool/Pool5PayWordSlabEmit.lean)
  about the shared nullifier assumes trace binding. The public inference
  [tab and dispute path](../../dreggference/docs/SECURITY_MODEL.md) uses a
  different protocol.
* [Partial fills](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs)
  already have a remainder, cancel branch and a route to a pinned external
  predicate. [SemVM's cell port](../../panzk/crates/panzk-zkvm/src/pool5_cell_port.rs)
  checks authorization, memory and conservation but accepts raw witnesses
  at its host boundary. A verified receipt could let a policy authorize a
  transition without passing note secrets to a general-purpose host.
  [QSAG allowances](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/lean/Qsag/Cred/TabAllowance.lean) describe
  disjoint budgets and protected grace under a funded registry assumption.
  Do not count a page, an allowance and a note as three sources of funds.

## Four independent design parameters

### What does a note lock?

Ethereum's 143-byte note exceeds the Keccak-256 single-block payload
limit of 135 bytes. Reducing the 128-bit balance or 24-byte salt is
unnecessary. The [lock experiment](../../dreggference/crates/dreggference-wire/examples/lock_note.rs)
uses a new domain, asset, full value, one 32-byte lock and the salt.
A standard lock is the existing owner root. In the PayWord construction,
the note owner already binds the channel key, which itself binds the
application tag and channel secret. The terms remain in the spending
witness. A generic condition may need a new inner hash.

For two inputs and three outputs this saves five full Keccak permutations
in the outer note hashes. Require the proper lock domain at every spend.
An issuer can accept an opaque lock supplied by the recipient. The recipient
must validate it, and an escrow that promises a particular policy must prove
that lock at creation. Deferred checks alone cannot guarantee spendability.
Select one commitment definition for deposit, spend and withdrawal.
Regenerate the circuit and verifier together before enabling this design.

### How much of the tree must be hidden?

For a depth-16 quaternary tree, let h be the number of private lower
levels. A block contains 4^h consecutive leaves. Authenticate a prefix
of block roots by completing the deterministic empty suffix publicly.
Inside the proof select the block, check the local path and derive the
nullifier using the **absolute** position j·4^h + i. A relative-position
nullifier would change on changing h. Bind the count to the same
authenticated historical root and require the position below that count.

A canonical prefix covering every occupied block discloses occupancy.
It need not identify either input's block. A smaller selected window
discloses membership in that window. A one-note pool still has one
possible payer. A full-depth route must remain available when the prefix
no longer fits, with the same nullifier set. No minimum batch is needed.

[CHP1](../../dreggference/crates/dreggference-wire/src/cohort.rs) is the
more restrictive control. It fixes denomination, exposes the cohort,
charges fees separately and needs a recipient who checks their invoice.
The private prefix selector above would retain amounts, fee and change.
It needs an actual circuit, including selector range, dummy handling,
arithmetic bounds, link to root history and hiding budget.

The [native frontier experiment](../../dreggference/crates/dreggference-wire/examples/note_frontier.rs)
checks membership against the actual quaternary hash, including partial last
blocks and the last 32-bit leaf index. At 257 leaves h = 3 requires five
subtree roots, or 160 B. An empty suffix is known. A partial subtree's
occupancy cannot be inferred from its opaque digest. The
[vault](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean)
emits count and root together, but its knownRoots mapping currently retains
only a timestamp. A future version could pack count and timestamp together
in one storage word with version-aware reads. Preserve historical semantics.

The [cost model](../../dreggference/scripts/note_frontier.py) uses the
emitted Quarter trace and charges selector words, estimated projection
constraints, mask banks and the public roots. For a 64-root limit the
current note at h = 8 covers 4,194,304 positions. A one-block lock at h = 10
covers 67,108,864. Both fit the smaller modeled opening schedule, saving
around 2,508 B with one root and 492 B at 64. Pushing h to 11 leaves
only one word of headroom and at 64 roots costs an extra 228 B. These
estimates exclude a new circuit and changes to vault calldata framing.
Do not select the route solely by depth. Screen the actual layout and
charge the cost of the public upper tree.

### How long can a streaming channel stay open?

[The current shielded channel](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
allocates 333 witness words per serial hash and defaults to 16 steps.
[Segmented PayWord](../../dreggference/crates/dreggference-wire/examples/segmented_payword.rs)
commits to the tips of 4^d independently derived chains of length S. Bind
the terms, scope, fresh nonce, d and S before deriving the seeds. Keep
the master seed private to the payer. A cumulative claim for tick T uses

    j = floor((T − 1) / S)      i = 1 + ((T − 1) mod S).

The worker presents a preimage i hashes from tip j and a quaternary
membership path to that tip. For example, with S = 4 the fifth tick
opens the first preimage of the second chain. Its location authorizes
payment for five ticks. No evidence for the first four is required.
The payer must release vouchers in the intended cumulative order. The
worker needs to keep the newest valid voucher and its path until collection.
Check T × price against the deposit with bounded arithmetic. Collection
and timeout consume the same nullifier. This is one final close.

| Capacity | S | d | Chain and path hashes in a masked close | Setup hashes incl. seeds | Uncached path | Sequential sibling data per tick |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,048,576 | 4 | 9 | 13 | 1,398,101 | 864 B | ~32 B |
| 1,048,576 | 16 | 8 | 24 | 1,135,957 | 768 B | ~8 B |

The first tree ran at full size with boundary vouchers. A smaller tree
checked every tick. The second row and sequential cache traffic are
arithmetic estimates. The cache assumes continuous ordered delivery.
The cost excludes preimage delivery, other hashes, note membership and
settlement. The remaining circuit needs to conceal j and i, constrain
the selected path and price, authenticate time, and enforce payout locks.
Give the worker enough time to collect before payer refund becomes
available. A missed deadline is a service risk even with perfect proof
soundness.

### When is the append position known?

The original [web transfer](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts)
predicted the next leaf when sealing discovery envelopes. An unrelated
append could invalidate both memos even while the input root was valid.
The [EVM memo](../../dreggference/crates/dreggference-sdk/src/uniform_memo.rs)
already supports sealing before placement. Its fixed three envelopes cost
6,386 B independently of the proof.

For ordinary JoinSplits the devnet wallet and relay now support
[v3 discovery](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/API.md#post-v1relayjoinsplit).
The [shared codec](../../dreggference/crates/dreggference-wire/src/pool5_discovery.rs)
binds scope, destination tree, output slot and ordered commitments.
The spend binds the ciphertext pair hash. After placement, open both
paths against the supplied root and derive the nullifier at the real
index. Both frames together cost 4,272 B, up 20 B. Single-output deposits and proceeds
use the individual discovery primitive. Transfers always use the pair.

This change separates discovery from placement. A transfer from L1 to
Spine can survive a competing Spine append if the input tests still pass.
An append that changes an input association root can require fresh
evidence. The relay (`dreggfi-devnetd.rs` at revision `30062aeaf`)
keeps the input and spent checks in force. The web wallet relies on the
daemon for the snapshot. Membership alone cannot establish finality,
and the Spine mirror cannot enforce the spent set on Solana.

## Which promise triggers payment?

1. **Client acceptance.** Verify the secret projection before decryption
   and release a tick only on acceptance. A channel amortizes payment across
   many jobs. Withholding the tick remains possible. The worker can bound
   exposure by stopping before the next job.
2. **Publicly checkable completion.** Reserve funds in one pending note.
   Pin a policy verifier and an expiry. Derive a salted effect digest over
   pool scope, consuming nullifier, unique job nonce, model and parameter
   epoch, authorized input and key commitments, output ciphertext root,
   terms, payout locks and delivery rule. The computation proof and the
   spend prove equality to that same digest. The policy handles admissible
   results and recovery. The pool handles one-time consumption, conservation
   and authorized successors. Use a common nullifier for completion and
   timeout. Reuse of work across distinct jobs needs explicit terms.

A proof that a ciphertext exists does not deliver it. A policy could require
a client acknowledgment, an availability guarantee through a recovery
deadline, or publication and an authenticated retrieval path. Each gives the
worker a different collection guarantee. A public deterministic job ID
can also link the private spend back to the service.

The [Solana trade link](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs)
and [PanZK link](../../panzk/crates/panzk-zkvm/src/lib.rs) use related
domain labels with different payloads, rounds and digest widths. Specify
one versioned statement and test vectors or prove an explicit translation.
Truncating one digest does not establish equality. The
[CoReceipt policy](../../panzk/crates/panzk-zkvm/src/co_receipt.rs) and
[staged payout](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs)
are useful components. The composition above is a proposal.

## Reproduce the note experiments

```sh
cargo run --offline --locked --profile test -j2 -p dreggference-wire --example lock_note
cargo run --offline --locked --profile test -j2 -p dreggference-wire --example note_frontier
cargo run --offline --locked --profile test -j2 -p dreggference-wire --example segmented_payword -- --full
python3 dreggference/scripts/note_frontier.py
```
