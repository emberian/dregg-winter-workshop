# Four-step local service demo

15 December 2026 · [Choose a route](market-map.html) · [Read a local bill](../../dreggference/web/market.html) · [Compare model guarantees](market-guarantees.md)

**For a native purchase, start with the [Rust market node](market-node.md#what-runs-in-the-workshop).** Its buyer checks signed offers and authorizes a reservation against recovered funds. The following older SDK example uses a Python launcher for budget approval, bill reconciliation and result publication. The four-step numbers use a synthetic model and fixture wallets. Running this example does not demonstrate a full DreggOS application.

**The local buyer recovers 140 quote units from an auction, reserves 20 and pays eight.** Two workers each earn four for two verified steps. The buyer keeps 120 outside the leases and recovers 12 unused units, finishing with 132. The two workers withdraw independently. A separate encrypted computation paid eight to **one** worker for a different unit of work.

## Reproduce the older SDK example

From the workshop root, preview the four-layer synthetic job. The preview requires no model download, wallet or RPC.

```sh
python3 -B scripts/buy-verified-service.py --synthetic --budget 20
```

To execute on Unix, use a trusted warm `service_network` example. The default is `target/debug/examples/service_network` or the corresponding path under `CARGO_TARGET_DIR`. Pass `--executable PATH` for a different location. Keep outputs in a private directory outside the checkout.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
run=$(mktemp -d)
python3 -B scripts/buy-verified-service.py --synthetic --budget 20 --approve \
  --bill "$run/bill.json" --result "$run/tokens.json" --order-pin "$run/order.pin"
node scripts/service-receipt.mjs "$run/bill.json" \
  --budget 20 --tier Everyday80 --model synthetic --max-unit-price 2
```

The budget checks the full reservation. Eight alone cannot fund this job. The [buyer](../../scripts/buy-verified-service.py) checks the order reference, bill and result before publishing the private token IDs and then the bill. The staged Everyday80 run returned four private IDs and the buyer reopened with 132. Keep the controller reference separately. A pin or result alone can survive an interrupted write. The command above compares bill terms and arithmetic. For an identity check use the separately retained reference in the local viewer. The unsigned bill cannot establish proof validity or finality.

Everyday80 is the default Pool5 tier. Select `--tier Standard128` for the stronger settlement control and use that tier when reading the bill. The model's inference settings stay fixed. With pinned registered weights, replace `--synthetic` by `--registered-local GGUF`. The serving worker sees the prompt. The four-step measurements here use synthetic weights.

## Where authority changes hands

* **Before funding**, three local [operator processes](../../dreggference/crates/dreggference-sdk/examples/service_network/operator.rs) each generate their own ML-DSA signing key. The buyer gets public pins over inherited private pipes and checks signed offers. The buyer’s [Lair grant](../../dreggference/crates/dreggference-sdk/examples/service_network/grant.rs) authorized the 20-unit reservation once. Replaced and expired grants were refused. The two selected operators accepted the proposed channel commitments before funding and confirmed activation before serving. These keys belong to the operators. The launcher still supplies the roster, fixture payment wallets and clock. The same local environment runs the serving workers. A signed reservation does not establish an independently administered remote model endpoint.
* **During service**, [Lair policy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) governs requests and callbacks. The client checks the model response before releasing a cumulative voucher. The donor retires after two steps. The successor inherits the generation with zero earned ticks. One late donor proof earns nothing. The successor can resend a saved reply after loss and collect exactly once.
* **After service**, a fresh auditor checks the response archive against independent callback and payout expectations. The [replica tool](../../scripts/replicate-service-archive.py) can resume a partial synthetic archive copy using a separately authenticated digest. Copy integrity alone cannot establish correct inference or payment. The [disruption report](market-disruption.md) describes local trust and recovery limits.

## One worker actually took eight out

In the [funded encrypted decode](compute-log.md), the buyer kept prefill, token selection and the vocabulary head local. The worker answered 96 encrypted trunk projections. Each consecutive group of 24 checked projections earned two quote units. This paid four ticks on one D12 lease. A successful local head was not required to earn an already checked group. The buyer retained 132.

On hbox the receiver reopened the worker's encrypted receipt and produced a **267,496-byte exit proof**. The local vault fell from **250 to 242**. Retrying confirmed the same withdrawal. Claim replay, withdrawal replay and redirect failed. The [independent ledger checker](../../scripts/check-earned-exit.py) also examined a separate exit capture with a 267,344-byte spend proof. It matched the pinned channel, endpoints and public spend inputs and observed vault balances 250 → 250 → 242. The claim allocated notes. Withdrawal debited the vault. This second checker treats proof bodies as opaque.

With a private ledger export and separate trusted authority directory, check the eight-unit accounting offline.

```sh
python3 -B scripts/check-earned-exit.py "$ledger" --authority "$authority" \
  --tier Everyday80 --due 8 --require-spend --self-test
```

The authority directory needs the original `pin.bin` and terminal `end.bin`. This is a local fixture. Neither withdrawal is a public transfer and the two captures are not additive.

## What to reserve, schedule and price

| Decision | What the exercise established |
|---|---|
| Reserve capacity | The [shared broker](../../dreggference/crates/dreggference-sdk/examples/shared_service.rs) handled five signed intents and two single-slot providers. B held six for three ticks and C held six for two. The all-in forecasts were ten and nine. A waited, D missed collection margin and E exceeded its limit. **12 reserved, 19 forecast, zero paid.** Both unused holds expired. |
| Compare providers | The [guarantee checker](market-guarantees.md) distinguishes sampled registered replay from greedy encrypted continuation. The former permits later replay but exposes the prompt. The latter keeps activations encrypted with buyer-side checks. A matching model digest alone cannot substitute one contract for the other. |
| Schedule ready replies | The [two-core probe](market-verify-batch.md) replayed eight independent synthetic replies. With one inner thread each, four pairs took 1.789 s versus 3.433 s sequentially. With two inner threads each, pairing took 2.816 s versus 2.557 s sequentially. These are medians of complete runs. Keep each challenge, verification and payment separate. These replay times justify neither delaying a lone buyer nor parallelizing dependent tokens. |
| Price the whole service | A separate [matched profile](market-profit.md) recorded 5,073,110 response bytes generated, 6,048,006 sent and 4,098,214 accepted. The discarded donor proof and cached retry each added 974,896 sent bytes. The illustrative CPU and two-hop model costs $0.001224 per step including both sides. No exchange rate for fixture quote is implied. |

Run the broker with a warm example, or inspect the guarantee and price scenarios without starting a worker.

```sh
"${CARGO_TARGET_DIR:-target}/debug/examples/shared_service" --synthetic
python3 -B docs/notes/market-guarantees.py --prefix 48 2 1 1
python3 -B docs/notes/market-profit.py --check-note
```

The prefix example has two issued ticks, one durable and one acknowledged. Closing immediately pays two. Redelivering the second voucher before closure can raise payment to four. A local counter cannot substitute for the worker's retained claim.

## Profile a new run

On Linux the [profiler](../../scripts/measure-market.py) makes another purchase. It saves a matching bill and process measurements in new private files. Use these together. The price calculation checks the purchase identity, role measurements and response byte totals.

```sh
profile=$(mktemp -d)
python3 -B scripts/measure-market.py --exe "${CARGO_TARGET_DIR:-target}/debug/examples/service_network" \
  --output "$profile/perf.json" --bill "$profile/bill.json"
python3 -B docs/notes/market-profit.py --perf "$profile/perf.json" \
  --bill "$profile/bill.json" --require-sends --json
```

The profiler samples processes, so a short-lived worker can escape attribution. The calculator counts the process tree's total CPU once and shows the residual separately. The relay topology, utilization and unit rates are assumptions. The receipt and profile stay on the local machine.

## What was exercised

The local purchase ran under both auction tiers with separate operator signers, three worker processes, two controller instances and two fresh audits. The buyer wrapper also saved a private result whose four token IDs matched the audit and retained controller digest. The offline viewer and terminal reader accepted the corresponding bill and refused a different budget or purchase reference. The bill remains an unsigned summary.

The final exit control additionally sends the withdrawal proof, pinned predecessor and candidate terminal ledger to the worker process. The worker verifies the actual proof and exact transition before acknowledging the candidate. Publication follows acknowledgement. Repeating the command reconstructs and verifies the same terminal pin without debiting again. These are fixture identities and a local ordered ledger. Independent long-lived key custody and external finality are outside this result.

Independent fresh readers and eighteen Kimi/GLM packets examined the first implementation. Follow-up reviews covered result delivery, accounting, withdrawal verification and source changes. Their findings led to single-pass signed offer verification, a purchase reference covering tier and activated reservations, explicit result delivery, a proof check in the receiving wallet and retained evidence before the payment frame is released. A recorded callback can leave an unissued payment on storage failure. The caller must reopen and reconcile.

Open boundaries remain:

* The process signing a quote and activation is separate from the process serving inference. The local runner provides the worker opening. A real provider needs an authenticated session linking execution to the accepted operator.
* The local grant revokes before invoking the wallet. The in-memory funding closure still needs a durable, idempotent outcome for use against a remote wallet.
* The exit example intentionally runs negative proof controls and may leave a staging file after abrupt interruption. Repeated interruption requires cleanup of the caller's own abandoned staging records. This is not yet an operational withdrawal daemon.
* Profiles use synthetic workloads and sampled per-role CPU. Pair scheduling and illustrative dollar prices do not establish registered-model profitability.

## Validation in this wave

The final integrated node suite passed 30 scoped tests, covering exact proof replay, the registered-cache path, discovery and packed evidence. The example suite passed 18 tests, including delegated grant use, activation, independent purchase pins and private results. SDK market and ledger tests passed 22 cases. Courier tests passed two cases. The independent exit tests passed two cases including rejection of a fabricated spent marker.

Both buyer profiles completed with four verified steps. The last Everyday80 wrapper run published matching bill, independent pin and private result. Receiver verification and exact retry accepted the real encrypted claim for eight units from a separately retained ledger. The browser imported the actual bill offline at multiple widths. Node and Python consumers checked accounting and rejected mismatches. Sixteen example and twenty-two SDK tests also passed before the final result integration. These are local functional checks with warm Rust dependencies. Benchmarks remain qualified by their own notes.


## Follow-up: reusable purchases

The current accounting and native purchase work is documented in [market-native.md](market-native.md), with the source audit and outstanding deployment gates in [market-toy-audit.md](market-toy-audit.md). The v2 bill reader supports variable leases and fees. The new registered runtime caller accepts different prompts and economic terms, authenticates its serving actor, and recovers approved or funded buyer state. It now spends recovered auction quote on a D12 ledger. Cold collection, worker withdrawal and buyer reconciliation are separate commands that can run after the buyer leaves. Inference alone produces a projection. The multi-process service_network scenario above remains a fixed regression with actual local settlement.
