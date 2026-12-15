# Restarting a Bushel with delegated approvals

An approver's signature answers one question. The deployment decides which
calls need that approver, and the host records which approvals have already
been spent. A restart needs all three facts before the first replayed call.

The [private node handoff](personal-log.md) now covers a fixed PQTLSN
deployment. The ordinary genesis path below remains available for
non-folded calls.

## What survives today

The
[private API call](authmesh-journeys.md#a-privately-delegated-api-call)
uses an embedded host. The [daemon](../../panzk/crates/panzk-zkvm/src/spined.rs)
has a different authenticator and persistence path.

| State | Where it comes from on restart |
| --- | --- |
| Principal keys and deployment | `SpinedGenesis::build_host` enrolls the ML-DSA-44 public keys. `LayerlessSpineHost::new` assigns the chain ID as the Bushel signing domain. |
| Oracle declarations | [Registration](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2677) verifies a host-bound tag and retains the terms. The host discards the registration tag. The [V3 snapshot](../../panzk/crates/panzk-zkvm/src/bushel_host/snapshot.rs) carries their digest. A fresh deployment supplies the declarations and signatures. The daemon genesis has no declarations yet. |
| Mandatory conditions | [require_delegated_oracle](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2789) checks the expected terms digest and accumulates conditions per root and exact object. A registered oracle alone puts no duty on a delegate to present evidence. A grant can carry its own caveats separately. |
| Spent approvals | [The Bushel snapshot](../../panzk/crates/panzk-zkvm/src/bushel_host/snapshot.rs#L792) stores an 8-byte count and two little-endian `u64` values per key, `(verifier, discharge_nonce)`. Restore replaces the set and rejects duplicates. Approval IDs span all caveats of a verifier. |

[Spined replays requests](../../panzk/crates/panzk-zkvm/src/spined.rs#L1731),
including refusals. The Bushel acceptance receipt omits discharge keys.
Reconstructing the spent set from the receipt log alone is therefore
insufficient. A changed policy can change an earlier verdict while leaving
the journal's request bytes identical.

## Minimal design for a fixed deployment

1. **Keep the signed declarations with the deployment.** Retain the typed
   [session and PQ TLS terms](../../panzk/crates/panzk-zkvm/src/zktls_oracle.rs),
   including committee, request constraints, response path, expected value
   and profile. Preserve public template placeholders and slot IDs. For
   [Bonsai](../../panzk/crates/panzk-zkvm/src/zkml_oracle.rs), retain the
   public matrix and optional nonlinear graph needed by `validate_spec`.
   Save each registration tag and the deployment's list of required
   `(root, bushel, instance, verifier, caveat_id, expected_terms)` tuples.
   The ordinary registration and requirement APIs should rebuild a fresh
   base. Never infer the required list from presented calls.
2. **Bind policy to state.** The embedded host's `oracle_policy_digest`
   hashes three counted, sorted registries in session, PQTLSN and Bonsai
   order. Each entry contains the verifier ID, caveat ID and terms digest.
   A fourth table groups sorted required pairs by root and object.
   `export_checkpoint` adds a 50-byte policy digest and an agent-table
   flag to snapshots with a nonempty policy. The same snapshot separately
   binds the host ID, profile and PCS mode. V1 and V2 represent empty
   policy only. Keep an independently authenticated 50-byte digest of
   the complete checkpoint for `restore_checkpoint` and use a fresh base
   with the current authority roots. A retained digest cannot replace
   the deployment material.
3. **Generalizing beyond the fixed handoff.** Bind the policy commitment into genesis.
   An optional tagged extension must coexist with the existing optional
   `WIVC0001` suffix. Keep old empty-policy encodings stable. Compare the
   genesis frame tag to a trusted deployment pin covering the chain ID,
   principal keys, policy and proof configuration. At creation and every
   open, install the declarations after the Bushel adopts the chain ID and
   check the resulting policy commitment before consulting a snapshot or
   replaying any request. A missing or inconsistent deployment must stop
   opening even when the snapshot has been removed.
4. **Use the configured base on both paths.** The [decoder](../../panzk/crates/panzk-zkvm/src/bushel_host/snapshot.rs#L620)
   already clones the base. Check the snapshot's policy commitment against
   that base in both directions, including the empty case. An incompatible
   snapshot can be discarded for full replay under the already checked
   configuration. Keep the existing spent set and restore it before the
   journal tail. A policy change during service would require an ordered,
   authenticated change record or a new deployment.

### Freshness is a separate decision

The [companion file](../../panzk/crates/panzk-zkvm/src/spined/snapshot.rs)
checks its checksum and the journal tag at its zero-based frame index.
Those checks detect accidental damage. To protect acknowledged approvals
against rollback, retain a trusted latest frame count and tag outside the
restore set. Advance them after journal sync and before acknowledging a
mutation. Check that the recovered journal contains that prefix before
truncating any torn tail. The matching index is `count - 1`, including
genesis. For untrusted storage, independently authenticate the snapshot
bytes at their frame or replay from trusted genesis. The journal tag covers
requests, so it cannot authenticate a separately supplied spent set.

## Executable control

The [standalone check](authmesh-restart.rs) uses the public `Spined` API
in process with three synthetic ML-DSA-44 principals. The owner delegates
one operation on the genesis meta object. A signed approval for caveat 42
spends nonce 7. After checkpoint and reopen, a newly signed action at
sequence 1 for caveat 43 receives `DischargeReplayed` for nonce 7 and
succeeds with nonce 8.

Opening with a checkpoint interval of three distinguishes the paths. The
two-request tail leaves the first checkpoint untouched. Removing that
checkpoint forces replay of all three requests and writes a new one. Both
paths agreed on the log, journal head and spent keys. The first request
used 7,519 bytes, the final journal 27,084 bytes and the two snapshots
1,986 and 2,223 bytes. These sizes include the rest of the host and log.

From the workshop root, use compatible prebuilt libraries for the same
toolchain. The following selects the most recently modified pair.

```sh
deps=target/debug/deps
out=$(mktemp -d)
rustc --edition=2024 docs/notes/authmesh-restart.rs -L dependency="$deps" \
  --extern panzk_zkvm="$(ls -t "$deps"/libpanzk_zkvm-*.rlib | head -1)" \
  --extern qsag_cred="$(ls -t "$deps"/libqsag_cred-*.rlib | head -1)" \
  -o "$out/check"
DSIG_THREADS=1 "$out/check"
```

This exercises a grant with an ordinary signed discharge. The daemon wire
can carry session and PQ TLS transcripts on chain or slot calls. The
ordinary genesis uses the original keyring. The [delegated node](personal-log.md)
uses opcode 21 and a distinct pinned genesis, with full journal replay.
Neither path here carries a Bonsai receipt.

## A cold verifier for a folded call

The [Everyday80 regression](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs)
runs two embedded checks in [child processes](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold/tests/cold.rs).
Each receives public deployment material, a checkpoint, a
[folded call](../../panzk/crates/panzk-zkvm/src/uniform_blind_vc/wire.rs)
and the test harness's expected digests and verdict. The harness plays the
trusted deployment and checkpoint source. It supplies four public keys,
the credential and grant roots, committee pins and a signed registration.
The child rebuilds the quote policy from fixed public terms. It never
enrolls the hidden intermediary or receives a credential opening.

The first process checks settlement at 350 and the second checks a new
action using the same spent approval. Both compare the resulting checkpoint
digest with uninterrupted execution, including the refusal. A separate
control changes the current grant registry and requires the old presentation
to fail before consumption. Restore also checks for omitted declarations,
missing requirements, a different object, different signed terms, an
empty-policy checkpoint and a stale checkpoint under the latest pin.

The test uses local notaries and a test floor checker. Checkpoint bytes
contain private application state. Keep them on the trusted recovery path.
The public API does not implement a durable head store, a clock service or
coordination between simultaneous writers.

In one run the credential and delegation proof used 130,176 bytes, the
request 215,608 and the response 217,848. The full signed call used
593,056 bytes, including 29,424 bytes beyond those three proof payloads.
The deployment fixture supplied 7,952 bytes in addition to the terms and
verification code compiled into the child. The initial snapshot used
1,451 bytes, growing to 1,618 after settlement and 1,703 after the refusal.
Those sizes include the log retained by this host. They exclude the external
checkpoint pins and do not establish constant storage over a long history.
