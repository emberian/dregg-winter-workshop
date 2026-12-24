# Can I finish my purchase after everyone else leaves?

Market proposal · 15 December 2026 · local work only

**First deliverable.** An operator starts a worker. A buyer discovers it, inspects an offer, and spends recovered auction change on one verified token. Both can quit. From a clean directory each wallet can report what happened, show its evidence and complete its remaining action. The test conductor may schedule failures and observe public output. It holds no participant keys and supplies no verdict.

The question for every control is what independently checked fact changes when someone uses it. The reverse question for every protocol is who can invoke it, how they learn the result, and what survives a restart. A library can be the right interface for a developer. An operator needs a command, a wallet user needs an action, and a delegated agent needs a bounded capability.

## Trace the missing connections

These are proposed actions. See the [current command inventory](inference-protocol-paths.md) and [native wallet instructions](paid-inference-cli.md) for what runs today.

| Participant action | Existing implementation | Missing connection and first refusal test |
| --- | --- | --- |
| Operator publishes availability, buyer compares offers | [VerifiedWorker and signed adverts](../../dreggference/crates/dreggference-node/src/worker_discovery.rs), [signed offers and Plan](../../dreggference/crates/dreggference-sdk/src/provider_market.rs) | Derive the receipt key pin from the verified advert. Require explicit full-pass capability and a signed payee binding. A layer advert or a cheaper quote from a different key must never authorize a purchase. |
| Buyer spends auction change | [Example funding](../../dreggference/crates/dreggference-sdk/examples/service_network/escrow.rs), [native request](../../dreggference/crates/dreggference-node/src/bin/paid-inference.rs), [bank observer](../../dreggference/crates/dreggference-node/src/inference_funding.rs) | Extract the spend builder from test ownership. A wallet must reopen the actual auction output, prove the spend and check emitted leaves. Reject a same-value replacement note. |
| Agent requests one token under a cap | [Lair policy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs), [paid client](../../dreggference/crates/dreggference-node/src/paid_service/client.rs) | Route a named grant to a particular operation, reserve before dispatch and persist the pending Powercall. A revoked or reused slot cannot authorize a delayed result. |
| Worker serves and migrates a generation | [PaidWorker](../../dreggference/crates/dreggference-node/src/paid_service/worker.rs), [handoff](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/handoff.rs) | Give the worker a separately administered endpoint. Require proof of possession of the selected key bound to this lease and challenge. Refuse a valid answer for another lease. |
| Worker collects, buyer recovers, watcher takes over | [ServiceWatch](../../dreggference/crates/dreggference-sdk/src/service_watch.rs), [wallet recovery](../../dreggference/crates/dreggference-node/src/bin/paid-inference/recovery.rs), [sponsor](solana-payword-rpc.md) | Replace the watcher's in-memory pool dependency with checked observations. Reconcile one persisted job after an ambiguous reply. A missing tick file is insufficient evidence of idle service. |
| Recipient sees spendable funds, auditor checks a bill | [Audit replay](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit.rs), [private deliveries](../../dreggference/crates/dreggference-node/src/paid_service/job.rs), [public status](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/inference_status.rs) | Deliver ciphertexts independently of the submitter. Require a wallet scan and subsequent spend. Give an authorized auditor separately authenticated expectations. A correct total assigned to the wrong leases must fail. |

## First integration experiment

Start with a failure that the current composition cannot resolve. Kill the buyer after durable payment authorization and before the worker receives the frame. Restart without the original controller's memory. Today a new native invocation creates a fresh reservation. A library resume method alone cannot reconstruct the controller's authority.

1. Record a private purchase reference in the wallet before funding. Bind the accepted signed request, model plan, disclosure and sampling policy, scope, asset, selected keys, exact payees, caps, deadline and proof profiles. Keep the funding note and controller records private. Avoid a global public tracking identifier.
2. Use one verified operator and one lease first. Read the auction output through wallet discovery after the auction process exits. Prove that its nullifier is the funding spend's input and that the change belongs to the buyer. Use the [three-output private spend](../../dreggference/crates/dreggference-wire/src/coreceipt_flash.rs#L1226). The [program](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs#L922) inserts every nonzero commitment. Its separate two-output JoinSplit would force a different funding plan. Exercise the exact proof, verifier key, append order and wallet paths on local SBF before scaling to two leases plus change.
3. Keep policy in Lair. Persist the pending Powercall, membrane generation, previous paid head and request commitment. Commit the local replay decision and recoverable outgoing frame together before delivery. Make receipt of the same frame idempotent. Use Anchorcalls for ordered host effects. A local disk write cannot make a network send atomic.
4. Restart from wallet records and authenticated host observations. Reconcile the same call and replay the same payment, or expose the unresolved evidence and stop advancing. Never infer cancellation from silence. Record verification, authorization, worker acknowledgement, host consumption and owned output discovery separately.
5. Repeat the crash after each durable transition, including an accepted host spend with a lost reply. Check both orders at expiry. The escrow can pay an earned tick after expiry or refund the buyer, once in total. New work ends at expiry. Report any worker loss separately from the buyer's local authorization.

**Arithmetic control.** On the local zero-fee test path, recover 140 quote, reserve 10, retain 130, pay 2 and recover 8. The buyer can spend 138 and the worker 2. A separate no-service run returns 140. Account for fees and temporary sponsor funding independently on a host that charges them. Keep the seller's 110 and buyer's ten goods outside the service budget.

## How to split the work

Start three parallel investigations against the same recorded purchase. Each deputy owns a participant action through its caller, persistence, failure test and measured result. Market owns the composed run and resolves disagreements at the boundaries. Coordinate shared SDK, host and browser edits before starting.

| Proposed work | Independent first result | Join condition |
| --- | --- | --- |
| Operator and buyer | Discover, quote and verify an endpoint across two processes. Print a redacted human summary and structured output from the same checked terms. | The key that signed the award answers the funded challenge. |
| Wallet and host, with Solana | Spend the recovered auction note into the exact channel on local SBF. Reopen from saved files and deliver outputs to fresh recipients. | The native observer admits that same leaf. No substitute deposit or manually asserted balance. |
| Lair and recovery | Implement the crash experiment against the current meter. Connect resume to pending authority and a durable outgoing frame. | Either participant can restart independently. Replaying the same accepted call produces no extra debit. |

Then branch from the joined purchase.

* **Concurrency and failover.** Two sibling callers share one parent limit. Include pending reservations. Cancel one wait while the other continues. Replace the operator after token two with the old worker offline. Preserve global model state while resetting only the new lease's billable count. Reuse the [paid resumption cases](../foundations/paid-resumption.md). Compare uninterrupted output under the same sampling inputs.
* **Watcher, sponsor and recipient.** Transfer the watch to another process without payment authority. Submit through the local host, lose the reply and recover both balances. Repeat with a stale bank, an unreadable memo and an expired discovery hint. Show which participant must still retain which bytes.
* **Human and agent interfaces.** Wallet actions should answer “what can I spend, what is reserved, what can I do next?” An agent can inspect and resume only its own grant. Public browser status remains read-only. Review every visible promise against an independently changed record and remove controls with no usable path.
* **Privacy and recourse.** Keep whole-token clear-prompt replay and confidential matrix service separately selectable. Trace a paid encrypted query through retained evidence to a local court outcome, including an honest defense. Require separate evidence for confidential whole-token generation. Onion transport alone cannot hide a prompt from its worker.
* **Proof and performance.** Ask proof and settlement to consume a real accepted call and its effects. Compare direct replay and any proposed receipt on the same inputs, after the producer exits. Reject a receipt that leaves uncheckable child obligations. Keep the working direct verifier available.

## Evidence before expansion

Run deterministic small fault tests first. Then repeat the joined purchase on the pinned registered 2B with the actual native commands and independent process directories. Record which parts used loopback RPC, LiteSVM, real model bytes and real host instructions. The final composition must use the same purchase across these boundaries. A set of separately passing examples cannot establish it.

Measure cold and warm time to first verified token, sustained time per token, peak resident memory per role, proof and transport bytes, retained bytes, restart work, wall time to spendable outputs, host packets, fees and stranded balances. Record the sample count, model, execution plan, hardware, concurrency and proof tier. Use Everyday80 by default and repeat the funding and recovery controls with Standard128. Preserve the model's existing proof parameters. Reject a faster run that changes quantization, sampling semantics or the paid result.

**Decision after the first run.** If funding cannot consume the recovered note, resolve that host boundary first. If a restart needs the original controller, resolve persistence before adding providers. If both work, expose the two-provider purchase to a wallet user and a delegated agent. Only then generalize the shared parts to a second service, such as a funded order that clears or expires.
