# Which runtime decisions must survive a change of representation?

A pending call should remain representable immediately after successful suspension on the same registered host. Later authority must be checked anew at delivery. A proof offered for deferred verification should describe the same components as the direct verifier, even when their arithmetic decisions are postponed.

## An automation worth building

Use a shared inventory of obligations to generate differential tests for every transition that carries them across a boundary. Keep the oracles independent. A shared implementation error can otherwise pass both paths. For a fixed host profile, configuration and registry, test these laws.

1. After accepting a pending call, serialize it, recover in a fresh process and compare the next allowed and refused actions to an uninterrupted host. Compare outputs, debits, pending identifiers and replay status. Compare again after identical sibling writes, grant changes and time advances on both branches. Each comparison needs its own fresh fixture.
2. For one typed cell identity, admit each supported kind first and then try every candidate second. Require a second incompatible admission to leave the original occupant unchanged. Repeat across a checkpoint.
3. For each registered proof component, run the same shape through direct, advice and deferred paths. Compare shape acceptance before evaluating a deferred arithmetic obligation. Compare final verification only after discharging every retained obligation. Repeating an arithmetic check earlier would defeat the purpose of deferral.

The [pilot](review-host.py) emits 40 source-derived test specifications. Run `python3 docs/notes/review-host.py`. It reads Rust functions and looks for direct predicate spellings. It generated four cell occupancy cases, two suspension policy cases and 34 component shape variants across two deferred APIs. A missing direct spelling may be enforced elsewhere. This is a test planner, with no claim that those Rust executions succeeded or failed. The production version should derive variants from a typed schema and use independent executions as its oracle.

## Where to try it

* **Admission and persistence.** [check_suspend](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs#L357) compares the proof profile for a bounded form. [AgentTable::valid_for](../../panzk/crates/panzk-zkvm/src/bushel_host/agent/snapshot.rs#L15) also compares the PCS mode before both serialization and restoration. Start from an otherwise valid, freshly signed bounded suspension with a matching profile and different mode. Check whether the host admits a form it cannot save. Reuse an immutable policy check. Preserve the intentional distinction between a live check and an archived expiry.
* **Namespace.** [cell_occupied](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L2530) lists four cell kinds. [hold_peer_cohort](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L6156) directly checks only tabs and cohorts. Start with a registered class instance and run the cohort fixture on its target, then reverse the admission order.
* **Shape.** [verify_transparent](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L4230) has explicit count and presence checks. [verify_binpcs_deferred](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L5533) includes separate advice checks and several zipped sequences. A shortened iteration by itself does not establish final acceptance. Check returned status and accumulator state, then the end result, before assigning a verdict.

One review claim failed on a cross-language check. The accelerator test invokes [the C dispatcher](../../panzk/crates/panzk-zkvm/src/zolean/bridge.c#L67) with kind 3. The exported [Lean control](../../panzk/lean/PanZk/Native/Words.lean#L52) calls `hashSpec` directly. Only the neighboring `ts12` has the Rust extern. The direct control is worth preserving.
