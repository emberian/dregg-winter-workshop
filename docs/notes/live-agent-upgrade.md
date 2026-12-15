# A replacement owes something to the calls already in flight

A class can satisfy its floor and still omit the method a sleeping caller
needs. The [host](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs)
takes a reservation signed by both the agent owner and class controller.
The signed message includes the original form digest and the entire method
entry. It can name a future handler. A proposed upgrade or optimizing
ratchet must cover every unexpired reservation exactly once by selector,
with the same circuit and flags. Conflicting reservations can postpone an
upgrade until delivery or expiry. Ordinary calls carry no such obligation.

Use `agent_call_status` to inspect the handler, parked output digest, expiry,
freeze state, cumulative debit and grant headroom. `missing_agent_handler`
identifies a specific instance, form and descriptor blocking a proposed
table. Neither query authorizes an effect. The result of a tool call can
be checked and parked before its handler is installed. The host verifies
the retained evidence again on restore and delivery. The authorized effect
remains the write and optional membrane action described by the original
form. This checks method availability. Executing replacement code over an
arbitrarily typed captured frame would require a separate semantics.

## Three processes

The [restart test](../../panzk/crates/panzk-zkvm/src/agent_continuation/live_tests.rs)
uses Everyday80, the registered Catena kernel, real membrane proofs and
a fixture floor. Every process exits before the next starts. The new host
gets its own local authentication and floor configuration. It recovers
the pending calls, registry, authority state and log from the checkpoint.

| Process | State at exit | Checkpoint bytes |
|---|---|---:|
| Suspend | Two different one-cell views, one proved response parked | 201,554 |
| Upgrade | Handler installed, first response delivered, 120 spent | 78,928 |
| Finish | Both writes present, 210 spent, both identifiers consumed | 2,043 |

A debit of 450 fits the original grant of 500 but exceeds the 380 still
available. The refused delivery leaves the entire checkpoint unchanged.
On a separate branch, dropping the grant and restoring again also prevents
the debit. The successful branch spends 90. An older call cannot overwrite
a changed cell. These sizes measure host state, including proof bodies,
the log and the set of completed calls. The latter two can grow with history.

The [floor test](../../panzk/crates/panzk-zkvm/tests/zklean_floor_upgrade.rs)
uses Standard128 Uniform and real zkLean certificates in one process.
One reservation needs the old circuit and another needs the replacement.
The host refused the signed upgrade while the former was live and accepted
the identical call after expiry. The parked proof then supplied the second
result. One run produced a 1,152,576-byte proof in 35.91 seconds. The full
1,152,764-byte certificate decoded and verified in 38.47 ms.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- agent_continuation:: agent_snapshot_reopens --test-threads=1 --nocapture
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --test zklean_floor_upgrade -- zklean_floor_gates_bushel_upgrades --test-threads=1 --nocapture
```

## Exactly once in which history?

[LiveUpgrade.lean](../../panzk/lean/PanZk/Bushel/LiveUpgrade.lean) proves
one-shot delivery along a modeled history and preservation across faithful
restart. It assumes authentication, hashing, a floor checker and disjoint
cell storage laws. A local checkpoint requires authenticity and freshness.
Copying an earlier image creates a branch. Choosing the authoritative
branch for a paid effect still belongs to Lair policy and the consuming
Anchorcall. A Powercall result alone cannot settle it.

The codec preserves the distinction between an open and a blinded view
of the same root. Durable registrations currently cover pinned Catena
and LoRA plus supported Twist page layouts. Unsupported registries fail
checkpointing. This exercise uses the host checkpoint layer directly.
Daemon submission and journal replay of new suspension and parking
operations remain separate work. No joint hiding claim follows from
storing several individual proofs together or from the transparent
[recursive transition](general-induction.md).
