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
TEST_BINARY=$(python3 -c 'import json,sys
print(next(x["executable"] for x in map(json.loads,sys.stdin)
    if x.get("executable") and x["target"]["name"]=="panzk_zkvm" and x["profile"]["test"]))' <"$D/tests.jsonl")
scripts/check-funded-upgrade "$TEST_BINARY" --producer target/debug/examples/upgrade_producer
```

Reuse the printed certificate directory with `--certs DIR` in place
of `--producer PATH`. Every run creates new hosts and rechecks the evidence.
