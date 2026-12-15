# Which parts of a proof can change?

A consumer can keep a theorem's interface fixed while a contributor
changes its proof. Installing new executable code makes a second demand.
The new code has to satisfy the consumer's policy for an upgrade from
the particular implementation in use.

[ProofBody.lean](../../panzk/lean/PanZk/Zkvm/ProofBody.lean) separates
those decisions and checks an example of each. Its unit of evidence is
a Lean derivation with explicit premises. It makes no claim about whether
a serialized receipt establishes that derivation.

## Changing the derivation

The receiver fixes the meanings of claims and roots, the permitted roots
and the exact requested export. Each export contains a name, version and
claim. One plan can contain multiple versions side by side. A version
has no implied authority over an older one. The same name and version
cannot be defined twice.

A body proves its export conditional on two lists, external assumptions
and imported exports. A row connects its imports to earlier rows with
offset zero denoting the most recently checked export. The checker starts
empty, compares the full ordered list of resolved exports against the
body's imports and checks permission for every external assumption.
Only then does it add the new export. Shared premises can appear at
multiple uses. Even unused rows are checked.

* `links` proves that every import is already present and has a different
  key from the new export. Checking rows in sequence precludes cycles.
* `sound` derives the requested claim if every permitted external assumption
  holds. The proof applies this condition at every row, so a downstream
  consumer cannot hide an unapproved root behind a previously named lemma.
* `replace` proves equality of the entire checker result for **any** suffix
  after substituting a locally checked body with the same export. The
  replacement can have different imports and assumptions. Changing the
  receiver's policy or reorganizing earlier rows requires rechecking.

The concrete receiver allows one root, the original escrow's floor
theorem, discharged by `UpgradeFloor.floor_self`. Both plans first
establish equality of the two step functions using `batch_agrees`.

| Export | Transport plan | Direct plan |
|---|---|---|
| Floor v1 | Permitted original theorem | Same |
| Equality v1 | Equality on every state and operation | Same |
| Floor v2 | Transport Floor v1 across Equality v1 | Independent `floor_upgraded` proof |
| Upgrade v1 | Floor v2 and Equality v1 | Same imports in the same order |

`swapped` checks this substitution for all later callers. `no_roots`
removes the original premise and checks the shorter direct plan under
a receiver allowing zero assumptions. Other tests reject importing
the wrong version, swapping sources, assuming Floor v2 directly, a
circular identity proof and redefining a name at the same version.

## Changing the implementation

The escrow uses the [UpgradeFloor interpreter](../../panzk/lean/PanZk/ZkLean/UpgradeFloor.lean).
For these deterministic steps the preservation test requires identical
resulting tabs on every state and operation. The floor also requires
refinement and progress. `screen` independently checks the open ratchet
flag and minimum drop from [AuthPolicy](../../panzk/lean/PanZk/Bushel/Meta.lean)
using the receiver's measure. Its requested claim fixes **both** designs.
`screen_sound` gives a strict decrease, the new floor and preservation.
`screen_history` extends preservation to any finite sequence of calls.

The example counts constructed `Tab` values in a live `spendN k` source
evaluation. `meter_exact` relates an instrumented evaluation to the
interpreter result and count for every budget and batch size. The
iterative branch constructs a starting tab and one per spend. Batched
subtraction and refusal each construct one tab. This metric excludes
natural-number computation. In particular `subSat` still recurses on k.
It predicts neither compiled allocations nor proof size or speed.

With a required drop of eight, changing iteration to batching passes
at k = 8 and fails at k = 7. A third design refuses all batch operations
while still expiring and spending one unit correctly. It meets the floor
and the k = 8 resource test. It leaves a balance of two untouched on a
request to spend two, where the original spends both. `loses_feature`
proves rejection for **every** proof plan.

## Integration boundary

Lean checks the conditional derivations themselves. The Boolean check
links already typed bodies. A new Lean producer must also audit its
axioms. Connecting [repository artifacts](proof-repository.md) or a
[recursive guest](guest-induction.md) requires binding the full
interpretation, imports, permitted assumptions and exact claims to a
sound checker. The numeric names in this example are local to one plan.
They provide no authentication, global uniqueness or freshness.

This screen neither installs code nor consumes effects. The
[Lair ratchet](../../panzk/crates/panzk-zkvm/src/lair.rs) still needs
the authoritative current class, authenticated call, actual table and
layout, certificate and measured cost. [Pending handlers](live-agent-upgrade.md)
and one-use settlement remain host obligations. The example supplies
no correspondence between an escrow design and a deployed method table.

## Recheck

From `panzk/lean` with warm dependencies, the following checks just this
module, including the standard-axiom assertions.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/../../dsig-v2/lean/.lake/build/lib/lean" \
  lean -j2 PanZk/Zkvm/ProofBody.lean
```

## What happens when the payout cannot be signed?

The host now [stages the bounty](../../panzk/crates/panzk-zkvm/src/lair.rs)
and uses the [Bushel precommit hook](../../panzk/crates/panzk-zkvm/src/bushel_host.rs)
to check the accepted measure and sign at the last fallible point. An
ordinary refusal enters the journal and never asks for a signature.
A signing error aborts before installing the class or consuming rights.
The funded regression snapshots the class sequence, host journal,
Pool5 cell, balance commitments, nullifier, ledger journal and latch.
An offline signer left all unchanged. The identical retry with an
available signer installed the cheaper method and paid once. This is
in-memory error atomicity. Crash recovery and durable commit across
processes are separate questions.
