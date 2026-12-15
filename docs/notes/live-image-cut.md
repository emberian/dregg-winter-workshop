# Five continuations of a parked counter

Two forks of a counter held **identical updates**. After revocation the
Live Image ML kernel let one update through and refused the other. A
[receiver written in Res](live-image-cut.res) caught the first one. The
difference between the forks was a keypress that the counter ignored.

## Run it

From the workshop, point the [driver](live-image-cut.py) at a Live Image ML
checkout with a locally built `res/build/ressim`. Omit the path for
`~/dev/live-image-ml`. Add `--trace` for every Res command and answer.

```sh
python3 docs/notes/live-image-cut.py ~/dev/live-image-ml
```

```text
live | cut = 11 | ["mismatch", "deliver", "duplicate"] | deliveries 1
revoked | cut = 11 | ["revoked"] | deliveries 0
```

I ran the existing arm64 simulator alongside checkout
`30353fd292c4859453001c778094d74ac063c992`. It runs the listener, keeper,
counter and outbox from `res/programs/{system.res,residents.res,store.res}`
and the workshop receiver. Python sends console commands and checks the
transcript. The receiver makes its decisions inside the image.

## What stayed put

In each session the first press brought the counter to one. We upgraded
the keeper to return `By 2`, then pressed through a restricted View.
The counter lacked a case for that reply. Request 7 parked at `event#1`.
The listener saved the counter's history length, bound the receiver to
the request and expected update, and ran the simulator's snapshot,
decode, equality check and restore.

Each sibling opens the same journal prefix with `fork_at`. Adding the
constructor alone fails in every fork. The driver compares the pending
entry and the exposed strand (frame text, handler and captured variables)
with the original after that refusal. Installing an arm resumes the parked
reply and empties that fork's pending list. The original still has the
same strand and count at the end. The forks replay the prefix, so this
demonstrates preservation of work at the application level without
claiming a reduction in machine steps.

| Session and arm | Counter | Kernel releases | Receiver and outbox |
|---|---:|---:|---|
| Live, `n + 1` | 2 | 1 | Wrong update, key still free |
| Live, `n + m` | 3 | 1 | Print once, consume request 7 |
| Live, `m + n`, after snapshot restore | 3 | 1 | Same held frame, duplicate key |
| Revoked, `n + m` | 3 | 1 | Original View no longer live |
| Revoked, `n + m` plus `Key 0` before install | 3 | 0 | Nothing reaches receiver |

The revoked session starts with a fresh empty outbox. Both forks finish
computing before the origin revokes the View. The simulator restores all
six vats before enactment. In `res/hol/resKernelScript.sml`, `go_live`
starts a fresh use list. `note_use` records inherited facets used in the
branch. The original press predates that list. Only the ignored key adds
the View's facet and epoch to `Ctl.used`. The origin's `kern` checks that
list at admission. Even the refused fork has an empty `Ctl.held` afterward.
The origin's parked strand remains a recovery point.

## What a consumer can rely on

* The [proof body](proof-body.md) substitution rule requires an unchanged
  export. Here every arm type-checks, including the one that adds one.
  Equality of the other two updates is an observation on one input.
* As in the [proof repository](proof-repository.md), two realizations
  can serve the same request. The single outbox outside all counter forks
  keys on the original request. Giving each fork its own outbox would
  lose that shared decision.
* The receiver imposes a stricter policy than the kernel. The original
  View must still be live at the same epoch. That is a separate question
  from the validity of a [parked result](live-agent-upgrade.md).

This receiver trusts the listener to select one origin, the unique View
tagged 41, the request and the expected text. One counter, one bound
request and one outbox scope the integer ID. A surface message carries
text alone. It cannot establish provenance or authenticate the computation.
The facet query and outbox call are separate turns under a fixed schedule.
A concurrent revocation could intervene. A paid version would need an
authenticated request and result, a current authority check atomic with
consumption, and a decision on which history survives rollback. Copying
the outbox copies its history too.

The experiment uses the Res simulator and its in-process image codec.
It relies on the local binary and the host. It checks no HOL theorem,
build provenance, durable restart or PanZk proof, and moves no funds.
