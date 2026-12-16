# What must a verified step earn?

**Under one illustrative rate card, the two providers together need $0.00067022 per verified step to cover timed response work and outgoing bytes. The whole supply side needs $0.00162974.** At a hypothetical price of $0.001, the response work looks profitable while a four-step purchase loses $0.002519 overall on the supply side. Both findings depend on the costs assigned below.

[Run the calculator](market-profit.py) · [Purchase and recovery evidence](market-disruption.md) · [Service implementation](../../dreggference/crates/dreggference-sdk/examples/service_network.rs)

## The bill and the cost of fulfilling it

The local buyer recovered 140 **quote units**, reserved 10 per worker and retained 120 change. The two workers each earned four for two verified steps. Twelve unused units returned, leaving the buyer 132. No spendable dollar value or exchange rate is assigned to those units. Neither the initial reserve nor the seller's separate 110 proceeds are a fee. Replays create no new revenue.

The calculator asks what an operator selling the complete service would need to charge in a hypothetical dollar market. It assumes that sale covers both providers, the operator, an auditor and a relay. The buyer still runs its own checks. The fixture pays both workers directly and does not split the proceeds with these other roles. A real business would need separate agreements. Cost per verified step always divides by four, even though two audit runs together replay six steps.

## Assumptions and attribution

All prices are scenarios. Assume $0.36 per reserved two-thread host hour with 60% of provisioned time occupied by these purchases, $0.05 per decimal GB of outbound traffic, $0.02 per decimal GB per 30 days, and seven days of retention. Fees default to zero. Supply compute cost is occupied seconds times the hourly rate divided by 3,600 and the utilization fraction.

The [disruption checker](../../scripts/check-service-recovery.py) timed two complete synthetic-model purchases on hbox, one per auction tier. The accounting below partitions elapsed time on **one host**. Each wall second is charged once. The Everyday80 sample took 36.091682 seconds.

| Account | Basis in this sample | USD per purchase |
|---|---|---:|
| Two providers | 14.855973 s across four timed worker responses, plus 4,097,509 bytes sent to relay | 0.002681 |
| Buyer | 1.656662 s to verify, pay and observe, plus 0.005084 s to restore and scan across both cuts | 0.000277 |
| Auditor | 2.484993 s estimated for two independent replays covering two and four steps | 0.000414 |
| Operator | Remaining 17.088972 s including startup, auction, settlement, control exercises and unattributed work | 0.002848 |
| Relay | 11,132,515 outbound bytes and one retained response archive of 4,097,509 bytes | 0.000576 |

The worker timer spans the request for a response. Buyer verification includes payment handling. The two recovery scans do not verify all proofs. For the auditor, the default proxy multiplies the buyer's verify-and-pay time by 6/4. Change that estimate with `--audit-factor`. The proxy comes out of operator time, so changing this allocation cannot change the total at a common rate. This model cannot identify individual worker profit, CPU saturation or the cost of running only the happy path.

The remote topology is also hypothetical. These older wall-time reports price only accepted response bytes. The matched launch profile below captures unpaid sends as well. A relay gets one copy from the workers, sends one to the buyer, and sends independent copies of the idle prefix and the full archive to separate audit readers. Add one copy each of the funding and two exit proofs. Only the full archive is retained. A local shared directory would have different costs. Excluded bytes include claim proofs, request envelopes, pins, model downloads and unobserved retries. Relay compute has no separate timer. Unmeasured remote overhead, capital costs, deployment, taxes and outside settlement charges require explicit allowances.

## Break-even sensitivity

| Scenario | Provider work per step | Supply per step | Supply plus buyer per step | Supply margin per four steps at $0.001 each |
|---|---:|---:|---:|---:|
| Everyday80 single | $0.00067022 | $0.00162974 | $0.00169898 | −$0.00251895 |
| Everyday80 pooled | $0.00067022 | $0.00159328 | $0.00166252 | −$0.00237311 |
| Everyday80 local traffic and storage free | $0.00061900 | $0.00143458 | $0.00150382 | −$0.00173832 |
| Everyday80 one extra full relay delivery | $0.00067022 | $0.00168096 | $0.00175019 | −$0.00272382 |
| Standard128 single | $0.00065709 | $0.00211244 | $0.00218055 | −$0.00444976 |

**Cold and warm.** The single case keeps the observed startup and restart work. OS caches were uncontrolled. The pooled case assumes one second of operator work could be shared by eight otherwise identical purchases. That removes 0.875 host seconds per purchase. It leaves proofs, independent verification, both audits, payments and exits intact. This is a sensitivity test, not an observed speedup. The two tiers change the auction and settlement setting. A timing difference from one run per tier cannot establish a model speed difference. The separate registered 2B restart in the [disruption notes](market-disruption.md) has a different workload and no matching four-step paid run here.

**Utilization alone cannot reach the default price.** For Everyday80 single, noncompute costs leave $0.003219 of the proposed $0.004 revenue. Dividing supply compute cost at full occupancy by that remainder gives 106.95% required utilization. At $0.002 per step, the requirement falls to 47.69% and the modeled margin at 60% is $0.001481 per purchase. A flat $0.001 settlement charge would reduce that margin to $0.000481. In JSON, a null utilization means the price leaves no positive compute budget.

The provider columns include only worker-side response work and transport. The supply columns include the providers. The combined column includes buyer verification and **excludes internal transfers**. At an assumed retail price the buyer's own outlay is four prices plus buyer compute. The JSON field `implied_supply_break_even_usd_per_quote` divides supply cost by eight. It answers what each earned unit would have to cover in a pooled contract. It is not a market quote. For a binding tender use the SDK's [whole-unit pricing](../../dreggference/crates/dreggference-sdk/src/provider_market/pricing.rs) in the actual asset. That function prices one lease and rounds traffic in MiB. It cannot accept a decimal GB dollar rate directly.

## Reproduce without a build

Run from the checkout. The calculator embeds only the aggregate inputs from the two disruption reports. It checks cost identities and refusal controls on every invocation. The optional report check compares the captured file hashes and rederives the inputs from the original JSON.

```sh
python3 -B docs/notes/market-profit.py --check-note
python3 -B docs/notes/market-profit.py --tier Standard128 --json
python3 -B docs/notes/market-profit.py --egress-gb 0 --gb-month 0
python3 -B docs/notes/market-profit.py --replays 1
python3 -B docs/notes/market-profit.py --price 0.002 --fees 0.001
```

The price is per verified step. Fees cover one complete purchase. Each extra replay sends the complete archive once from relay storage without another worker proof or payment. On the original hbox wave, add `--reports disruption/final` to check both captures.

## Alternative process accounting

With a matching [process profile](../../scripts/measure-market.py) and [local bill](../../scripts/buy-verified-service.py), add `--perf launch/final/perf.json --bill launch/final/bill.json --json`. A separate controller reference can be supplied with `--order-pin`. Without a profile the calculator requires that reference for a bill and checks only synthetic fixture terms. Pairing requires the same purchase ID, tier, model and verified step count. These files are private local summaries. They do not authenticate each other. No identifier is emitted.

The CPU row prices a **separate purchase** at $0.18 per occupied core-hour before utilization. It uses child-tree CPU once. Worker, auditor, operator and controller CPU estimates come from process sampling, which misses short children and process tails. Unknown processes and unsampled CPU remain a separate supply expense. Controller work mixes buyer checks with coordination and settlement. The default puts it all on the supply side. Use `--buyer-controller-share` between 0 and 1 to shift the indicated fraction to the buyer. Both extremes appear in the report. Neither assumes a measured split. Historical profiles price accepted traffic only. The new profile also records the workers’ sends. It excludes funding and exit traffic whose sizes are absent in the profile. Do not add the CPU row to a host row.


### Matched launch purchase with worker traffic

The final Everyday80 profile matched its four-step local bill. The earlier capture predates worker send counters and could misclassify a controller as unknown during process startup. The following numbers all come from the new capture.

| Role | Processes seen | Sampled CPU seconds | Compute USD at default utilization |
|---|---:|---:|---:|
| Worker | 3 | 24.200 | 0.00201667 |
| Controller | 2 | 16.420 | 0.00136833 |
| Operator | 3 | 2.740 | 0.00022833 |
| Auditor | 2 | 4.010 | 0.00033417 |
| Unassigned residual | — | 0.138357 | 0.00001153 |

No sampled child was labeled unknown. The four named groups sum to 47.370 core-seconds. Child-tree accounting reports **47.508357 core-seconds** over 47.044 elapsed seconds. That leaves 138.357 ms, about 0.29% of CPU, outside the named samples. The calculator keeps this remainder visible and charges it once. It cannot resolve work hidden between samples, attribute model preparation separately, or separate discarded proof CPU from paid proof CPU.

Under the modeled two-hop delivery policy, the provider group costs $0.00231907 including egress. Relay delivery and retention cost $0.00063385. Adding the other roles and the unassigned remainder gives $0.00489528 per purchase, or **$0.00122382 per step**. Putting all controller work on the buyer reduces the supply threshold to **$0.00088174** per step. The combined cost stays unchanged. At $0.001 per step and 60% utilization the buyer would need to absorb 65.43% of controller cost for the operator to break even. Which operations can move to the buyer remains unmeasured.

### Distinguishing generation, transport and payment

In the new [worker trace](../../dreggference/crates/dreggference-sdk/examples/service_network.rs), A generated three responses and earned two ticks. The late answer was discarded. B generated two responses, sent its first twice from the same saved bytes and earned two ticks. The profiler records four lengths in `DREGG_COST_V2`, accepted and sent for each worker. A's accepted count in bytes must match the idle audit. The sum of accepted bytes must match the completed audit.

| Quantity | Calculation | Response bytes |
|---|---|---:|
| Generated once per fresh response | A sent + B accepted | 5,073,110 |
| Sent across the worker boundary | A sent + B sent | 6,048,006 |
| Retained for payment audit | A accepted + B accepted | 4,098,214 |
| Unpaid fresh response | 3,123,138 sent by A − 2,148,242 accepted | 974,896 |
| Cached resend | 2,924,868 sent by B − 1,949,972 accepted | 974,896 |

These are response body lengths before framing. The calculator assumes the relay forwards all attempted bodies, including the discarded answer and the lost first reply. It then supplies each audit independently, stores only accepted bodies, and separately prices any additional archive deliveries. The incremental transport cost versus pricing only accepted responses is twice the unpaid bytes times the egress rate. The relay sends 6,048,006 bytes downstream plus 2,148,242 and 4,098,214 bytes for the two audit reads. Ignoring unpaid sends would underprice total delivery by $0.00019498 per purchase. An earlier network drop could reduce that modeled second hop. Provider CPU already includes time spent on the late work. No bytes-to-CPU multiplier is applied.

The two illustrative per-tick rates in the diagnostic use one fixed quote unit per lease, one per started MiB sent and zero marginal compute. The buyer calculator reproduced two quote units per tick for both workers. They do not change the signed two-unit price or enter the dollar calculation.

For the hbox capture run

```sh
python3 -B docs/notes/market-profit.py --perf launch/final/perf.json --bill launch/final/bill.json --require-sends --json
```

The calculator accepts synthetic and registered CPU profiles with matching bills. A registered profile only emits CPU accounting for that purchase. It never borrows synthetic proof lengths or host timings. The registered profile interface was checked with a schema fixture. No registered four-step CPU measurement is claimed here.
