# Who keeps DreggFi moving?

15 December 2026 · [Wallet and workbench](../../dreggference/web/README.md) · [Host inventory](fi-ops-host.md) · [Settlement](fi-ops-settlement.md) · [Inference](fi-ops-market.md)

The inventories give the baseline. The changes below followed that
inspection. They did not replace the public frontend, the deployed daemon
binary, any live pool or a chain program.

## First checks

From the workshop root run `scripts/fi-roles --hosts --devnet`.
With no options the script only reads three public endpoints. `--hosts`
adds SSH queries of named units. `--devnet` checks finalized pool and key
accounts using [the preflight](../../scripts/fi-pool-preflight.mjs) and
requires the web dependencies. Any failing selected check returns nonzero.
An OK for a unit means systemd considers it active. It cannot attest to a
completed payment, future throughput or the presence of a willing solver.

| Service | Supervision | What actually worked |
|---|---|---|
| Workhorse gateway | `dreggfi-demo-gateway.service` | Routed the existing site, Devnet requests and model reports. |
| Workhorse protocol lab | `dreggfi-lab.service` | Ten catalog entries. Market selection, projection checks and tab accounting executed via the public UI. |
| hbox wallet relay | User `dreggfi-relay.service` | Existing process continued serving Devnet. The guard waited on its Linux process descriptor without opening another ledger. |
| persvati model reporter | User `dreggfi-model.service` | The public digest matched the expected file. No active paid-client report at inspection. |

The workhorse lab listens only on loopback port 47923 with a dynamic
user and bounded resources. [Gateway routing](../../dreggference/web/ops/gateway.py)
sends only the catalog and three `/v1/lab/{market,projection,tab}/run`
paths to it. Other stateful routes still use hbox. Only that routing
change was applied to the running gateway. The previous gateway script
is preserved in the operator directory as `gateway.before-lab.py`.
The lab uses disposable identities and sample inputs. It cannot sign
transactions or register production workers.

The current lab binary used the node, SDK and `protocol_lab_serve`
example from `6f777f763` with warm dependencies on persvati. Its SHA-256
is `17d64a2108944d937c404ac14c75b572b2904f0d59fb714a98e6fc905a3a0c69`.
For a replacement build the locked workspace example, check all ten
routes on an isolated loopback port, and install the tested binary to
`/opt/dreggfi-ops/protocol_lab_serve`. The [lab unit](../../dreggference/web/ops/dreggfi-lab.service)
runs independently of the wallet. If it stops, the three actions are
unavailable. Keep the failure visible.

## hbox handoff

The [guard](../../dreggference/web/ops/relay_guard.py) and
[unit](../../dreggference/web/ops/dreggfi-relay.service) are for the
existing Devnet installation only. The user unit reads `RELAY_SHA256`
and the allowed origin and tier from `~/.config/dreggfi-ops/relay.env`.
It requires the existing named installation and a matching executable.
It waits for the previous process to exit, rechecks the files and
listener, then executes the pinned binary in serve mode. It never stops
a process for a slow response. The original process remains in its
original session until that first handoff. The guard does not adopt
other binaries or enforce exclusivity against manual launches.

On hbox, check `systemctl --user status dreggfi-relay` and
`python3 ~/.local/lib/dreggfi-ops/relay_guard.py --check APPROVED_SHA256`.
Check the deployment log and public slot separately. For maintenance,
stop the guard **first** and check for the original process. Do not launch
a second relay against the same state. A changed binary requires explicit
review and a new pin. Never initialize a missing or damaged ledger as
part of a restart. The wait and takeover logic was exercised with a
disposable process and stubbed exec. No fault was injected into the live
signer. Application-level idempotence remains the daemon's responsibility.

## What still needs an operator

At finalized Devnet slot 533536667, only the fill route had both the
expected pool pin and matching frozen registration. Private spend lacked
a matching frozen registration. Direct JoinSplit and PayWord had
incompatible pool pins as well. A match still leaves solver liquidity,
inclusion and successful delivery to check. Keep existing recovery
material and outstanding obligations intact when provisioning a compatible
pool.

* **Payments.** Require an independent stage owner, a funded replacement
  relayer and a publisher that finishes when no later transaction arrives.
  Test by taking the original operator offline mid-upload and reconciling
  actual balances, fees and rent after one exit.
* **Inference.** A model file and a client heartbeat do not supply a
  registered, bonded worker. Test an authentic funded request through a
  cold claimant and an independent expiry caller under compatible keys.
  Keep the short-lived lab projection separate from this route.
* **Interchain.** Require a live reservation reader, solver, native
  checkpoint verifier, evidence archive and independent refund claimant.
  Existing local experiments cannot guarantee those roles for the public.
* **Availability.** One instance makes a role reachable. Independent
  progress after losing that instance also needs durable inputs, a known
  current head and a replacement authorized to act. No liveness claim
  follows from the service count alone.
