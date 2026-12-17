# A funded userspace upgrade under three independent Lair policies

The [local rehearsal](../../scripts/check-funded-upgrade) moves class 5
from an iterative spend to saturating batch subtraction. A contributor
outside the controller offers the same ordered replacement table to
three hosts. Each receiver chooses its own evidence rules, resolves the
old and new table digests locally, and authenticates a call under its
own host ID. Only A has a funded reward.

| Receiver | Required change evidence | Certificate frame | Result |
|---|---|---:|---|
| A | Reflected zkLean floor | 1,150,848 B | Waited for an old reservation to expire, installed and paid once |
| B | Reflected zkLean floor and independent zkHOL table | 2,107,180 B | Refused A's signature, then the locally signed Lean-only proposal. Accepted both proofs |
| C | zkHOL table plus locally approved interpretation and batch induction | 956,336 B | Installed in a fresh process without the replacement zkLean certificate |

Three separate producer processes wrote padded Standard128 certificates
using the [registered floor checkers](../../panzk/crates/panzk-zkvm/src/floor_checker.rs).
Common registration is the original zkLean certificate (1,147,340 B).
The replacement Lean certificate took 33.02 s to produce and occupied
1,150,844 B. The HOL certificate took 69.41 s and occupied 956,332 B.
The original certificate took 30.32 s. Frames add a four-byte length.
These local measurements exclude signed call framing, table transport,
storage and host-specific policy distribution. Every receiver has
local public definitions. In particular, C still has the Lean genesis,
public replacement statement and a locally selected mathematical bridge.
The runner copies only genesis and HOL evidence into its input directory.

## What the receiver must know

The [demo policy](../../panzk/crates/panzk-zkvm/src/lair/tests/upgrade_policy.rs)
fixes the exact method selectors, flags and two admitted code vectors.
All three policies trust the corresponding finite-history preservation
result for this ordered pair. A floor proof alone admits some changes
that lose behavior. C uses the [bridge](upgrade-bridge.md) for four
observable cases plus a separate live-batch equality result.
It rejects absent evidence, another floor, modified HOL method flags
and a different replacement table. B rejects the frame accepted by C.
The HOL observations alone cannot authorize arbitrary batch code.

Each host opens a tab before the change. Existing state and controller
survive. On the local model of the installed method, spending 8 from
13 gives 5 on both versions. The policy's measure counts source-level
Tab constructions for this operation, dropping from 9 to 1. It excludes
natural-number arithmetic and is not a runtime speed measurement.
The [Lean bridge](../../panzk/lean/PanZk/Zkvm/UpgradeBridge.lean)
checks the dispatch model. Its connection to the Rust table encoding,
interpreter and certificate semantics is a manual correspondence.

## What actually commits

1. A registers two requests that reserve different implementations of
   the same selector. The [live test](../../panzk/crates/panzk-zkvm/src/lair/tests/upgrade_live.rs)
   checks a 45,868-byte Catena proof and parks its reply under the future
   request. The same proof fails under the other request. Early delivery
   is refused.
2. The first funded submission fails because it would drop a live
   handler. The old obligation still blocks through era 1. At era 2 it
   expires. The identical signed submission succeeds, advances the class
   sequence and produces one ledger receipt and one signed latch entry.
3. The verified answer performs its exact reserved write once. Delivery
   does not execute the spend method and causes no payment. Its replay
   and a second attempt to park it both fail.
4. The reward mints a 25-unit Pool5 note to the local contributor
   fixture. The contributor consumes it in a second signed cell turn
   with a distinct signing key. Neither the reward nor that spend can
   be replayed. Supply remains 25. B and C never acquire A's payout.

This exercises actual host logic with local keys, MAC-authenticated
proposals, a fixture deposit anchor and a prearranged recipient. It
does not discover an arbitrary contributor's payout identity or persist
a distributed commit. A and B are distinct in-memory hosts and C runs
in a second process. No network settlement, external funds or remote
execution are involved. [Planning across authorities](authority-plans.md)
and [preserving a parked computation](live-image-cut.md) address separate
questions about reusing these results.

## Reproduce

Use a warm workspace, the full zkVM feature set and the workshop build
lock. The run above used scoped rustc builds against warm Cargo artifacts.

```sh
export DSIG_THREADS=2
D=$(mktemp -d /tmp/lair-upgrade.XXXXXXXX)
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --example upgrade_producer
cargo test --offline --locked -j2 -p panzk-zkvm --lib --no-run \
  --message-format=json >"$D/tests.jsonl"
TEST_BINARY=$(jq -er 'select(.target.name == "panzk_zkvm" and .profile.test and .executable) | .executable' "$D/tests.jsonl")
scripts/check-funded-upgrade "$TEST_BINARY" --producer target/debug/examples/upgrade_producer
```

Reuse the printed certificate directory with `--certs DIR` in place
of `--producer PATH`. Every run creates new hosts and rechecks the evidence.

## After the publisher exits

The [publication control](../../panzk/crates/panzk-zkvm/examples/upgrade_publication.rs)
signs an ordered set of three [repository](proof-repository.md) DA manifest
IDs with an ephemeral ML-DSA-44 key. The slots mean registration, replacement
zkLean and supporting zkHOL. The receiver keeps a 32-byte SHA-256 pin over
the public key and the three IDs separately from the store. The Rust
`rehearse` role removes its temporary publisher directory before launching
each policy check in a fresh process.
Neither the publisher nor the certificate producer takes part in recovery.

| Receiver policy | Locally retained files, including signed release | Recovered certificate bytes |
|---|---:|---:|
| Both proofs, groups 0 and 2 for all three slots | 5,247,602 B | 3,254,516 B |
| Local batch bridge, groups 1 and 3 for registration and HOL only | 3,150,152 B | 2,103,672 B |

These sizes exclude the pin and filesystem overhead. The padded DA groups
cost more than the original certificates. Independent recovery is the
benefit. C lacks even the DA manifest for the replacement Lean proof. Its
registration and HOL receipts match B's byte for byte. Removing one of B's
HOL groups blocks B while A's policy can still verify 2,298,184 bytes of
registration and replacement Lean evidence. Restoring that group lets B
proceed. The funded and local bridge tests then run on the recovered files.

The signature authenticates the publication. It grants no installation
rights. The control changes a signature, tries a different pin and gives
the bridge a correctly signed, separately pinned release containing the
registration certificate in the HOL slot. All three fail before handoff.
The last case reaches the receiver's actual floor checker. Its policy
still relies on the local bridge and preservation assumptions above.
This exercises local retention and fresh processes. It assumes trusted
pin selection and establishes neither remote availability nor freshness.

```sh
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --example upgrade_publication
scripts/check-funded-upgrade "$TEST_BINARY" --certs "$CERTS" \
  --publication target/debug/examples/upgrade_publication
```

## Reboot at each boundary

[The restart control](../../scripts/check-funded-recovery) launches the
[native recovery test](../../panzk/crates/panzk-zkvm/src/lair/tests/funded_upgrade/native_recovery.rs).
Each fresh worker starts with the terms of the bounty and follows the
AnchorPortal's published decisions. The [Lair archive](../../panzk/crates/panzk-zkvm/src/lair/continuation/archive.rs)
stores each complete body durably before publishing its address. The first
worker takes the original and new certificates, the second only the new
one. Delivery, onward spend and the final audit need no certificate files.
Each restore authenticates the host, Pool5 ledger and signed latch together.

| Cut after | Canonical image bytes | Pool5 portion | Embedded parked proof |
|---|---:|---:|---:|
| Parking and refused installation | 48,705 | 76 | 45,868 B |
| Successful installation and award | 51,035 | 266 | 45,868 B |
| Delivery | 4,983 | 266 | None |
| Contributor spend | 5,173 | 456 | None |

The award worker exits after publication and before acknowledgement.
The portal recognizes an exact replay and refuses a conflicting successor.
Withholding the paid body leaves the earlier unpaid image intact. A fresh
worker stops before delivery until the exact paid body is restored. A
genuine earlier ledger paired with the genuine paid latch also fails.
The final audit finds one award, one onward spend and no pending calls.

The [Pool5 codec](../../panzk/crates/panzk-zkvm/src/pool5_cell_port/snapshot.rs)
replays committed public turns relative to an independently trusted funded
prefix. It supports fixed ML-DSA cell authorities and no subsequent external
deposits. A signed latch chain also needs its current tip. The host checks
its deployment domain, local admission policy, class sequence and exact
bounty. The [tests](../../panzk/crates/panzk-zkvm/src/lair/tests/settlement.rs)
check that failed signatures leave ordinary Pool5 settlement and Anchorcall
effects retryable. Bountied ratchets reuse prepared turns without cloning
the whole ledger.

This local test assumes the portal's trusted publication directory remains
intact. It does not cover other active vat state, distributed commit or
rollback of the trusted directory.
Publishing external effects before the checkpoint becomes durable would
require an additional protocol. The fixture reconstructs signing keys and
the funded prefix locally. It does not provide a key custody system.

```sh
scripts/check-funded-recovery "$TEST_BINARY" "$CERTS"
scripts/check-funded-upgrade "$TEST_BINARY" --certs "$CERTS" \
  --publication target/debug/examples/upgrade_publication --restart
```

The combined command feeds the recovered certificates into a **separate**
fresh restart test after the A/B/C exercise. The two runs have independent
fixture ledgers. To exercise the recovered parked reply, add
`--powercall target/debug/examples/powercall_evidence` as described in
[Powercall evidence](powercall-evidence.md#reproduce).

On 16 December the combined replay, including Powercall, passed using
the retained Standard128 fixtures above and a fresh Rust test executable.
The Powercall replay reproduced the 2,072-byte delivered host from the
three archive images. A stale controller was refused. A separate run
through `check-funded-recovery` and the signed latch prefix test passed.
The launchers refuse an older test binary that reports zero matching
tests even if its exit status is successful.
