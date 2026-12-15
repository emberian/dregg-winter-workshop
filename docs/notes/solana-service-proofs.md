# Who pays when the last signer changes?

The [service market](solana-service-market.md) pays the distribution
signer. In a signed LiteSVM fork the original operator paid 140,000
lamports for 28 accepted cranks. A rival submitted only the last packet.
The rival's net gain was 288,920 after one signature and 2,926,080 locked
in durable accounts. The first operator's late submission failed and cost
another 5,000. The user settled once, the line got its rent back, and
the first operator lost **145,000**. The [Lean counterexample](../../dreggference/lean/Dreggference/RowService/Adversary.lean)
predicts all three amounts together with [Handoff](../../dreggference/lean/Dreggference/RowService/Handoff.lean).

A forecast that approves this bid can be perfectly accurate on average
and still lose arbitrarily much on a selected sequence of jobs. A single
bit revealing a loss distinguishes this trace from an ideal service
promising unconditional nonloss. Changing the size of the final prize
cannot pay someone who receives none of it.

## Bounded cost at every stopping point

Before sending a packet, reserve its maximum nonrecoverable cost over all
outcomes. Include priority bids, charged failures, capital at risk and
any durable state payment without an atomic offset. A submitted packet of
unknown outcome keeps its hold. Count an advance only after an authorized,
irrevocable payment exclusively assigned to that attempt.

    committed = charged costs + outstanding worst-case charge + protected margin
    committed ≤ irrevocable receipts + authorized risk

[Adversary.adaptive_safety](../../dreggference/lean/Dreggference/RowService/Adversary.lean)
preserves this inequality after every step, including stopping immediately
after admission. A zero-risk operator needs an advance covering the
shortfall. If that operator has already earned a positive protected margin,
its worst covered net cash stays strictly positive. An idle environment can
always prevent new earnings. The underwriter must be willing to pay even
on a lost attempt. Paid admission itself can be abused unless authorization
and costs are checked independently. A fee payable only on success does
not constitute an advance.

[Portfolio.global_cap](../../dreggference/lean/Dreggference/RowService/Portfolio.lean)
bounds the aggregate across a finite set of distinct actors chosen after
the trace, at an arbitrary stopping index. The bound is one global payment
budget plus one global risk allowance. Giving every new identity a positive
risk quota breaks that global bound. Do not replenish risk by restarting a
process or renaming an actor.

The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs)
has three independent controls.

* **Request.choose** returns the first cheapest eligible bid from an
  authenticated book. The wallet supplies cost forecasts and relative
  outcome weights. The [selector proof](../../dreggference/lean/Dreggference/RowService/Quotes.lean)
  covers a strict deadline, budget, liquidity, sweep incentive and
  participation for each role. A 10 win, 9 race, 1 expiry example selects
  3.5M lamports. Moving one win to the rival selects 3.6M. At the example
  costs the winning fraction for the original offer needs to reach
  145,000 / 293,919, about 49.3%. These are hypothetical frequencies.
  First-price bids admit strategic price increases.
* **RiskAccount** admits only against cash and an explicit drawdown cap.
  In the signed race the fee-only budget of 145,000 permits 29 charges
  and refuses the 30th. The test assumes 5,000 per packet and a successful
  atomic reimbursement of final state costs. Production use needs durable
  admission before dispatch, authoritative fee limits, global serialization
  of grants, and authenticated final outcomes. This in-memory component
  alone cannot enforce these properties across restarts.
* **ReadyQueue** bounds local dispatch turns for already admitted jobs.
  A rejected offer or an empty risk account can force refusal. A scheduler
  must still give an explicit refusal or a handoff opportunity.

## What kind of progress?

The [sponsor wind-down proof](solana-exit-refinement.md) bounds one
specific exit in processed turns and gross fees, including paid stale
requests. It also gives a Veil counterexample to removing the latch.

Following [van Glabbeek and Höfner](https://arxiv.org/abs/1810.07414)
and [van Glabbeek's transition-based justness](https://arxiv.org/abs/1909.00286),
choose the task, non-blocking actions and directed interference relation
before asserting progress. The [Lean projections](../../dreggference/lean/Dreggference/RowService/Fairness.lean)
take one particular enabled transition or task at a time. The task here
is reclaiming a specific expired lease. An obligation to make progress
somewhere in a queue is insufficient.

| Assumption | Consequence or counterexample |
|---|---|
| Progress | Unrelated work can run forever. |
| Justness | A non-blocking enabled transition must eventually encounter an interfering step. A rival sharing the component may do this forever. |
| Justness with decreasing interference | Each interfering step closes the target or decreases a natural rank. Persistent local availability gives eventual completion. |
| Weak fairness for this task | Continuous enablement until firing gives eventual service. A task enabled only intermittently can starve. |
| Strong fairness for this task | Recurrent enablement suffices. Arbitrarily long finite delays are still allowed. |
| Bounded response | A numerical completion window follows only with quantitative premises. |

[Reserve.Runs.expired](../../dreggference/lean/Dreggference/RowService/Reserve.lean)
shows that no new lease can be drawn on the expired line. The number
open cannot grow. The theorem `Fairness.line_drains` uses that number
as rank. It requires each interfering step to consume a lease while
something remains to close. Idle transfers, failed retries and unrelated
writes can violate that premise if they count as interference. Sharing a
writable account alone does not prove a particular concurrency relation.
A stronger design isolates recovery from other writers and allocates a
dedicated keeper turn to each known stage. Recall of recovered liquidity
is separate. A willing fee payer, discovery and inclusion remain external.

[Rotation.bounded_wait](../../dreggference/lean/Dreggference/RowService/Rotation.lean)
proves that a queued job gets the head within one rotation, even if arrivals
change after each turn. This is a constructive local guarantee. Queue
capacity must be bounded and blocked IO must yield. A turn is a decision,
not a landed transaction. If a full rotation takes at most C slots and the
successful submission then lands within L, reserve at least
`packets × (C + L) + 1` slots through an exclusive deadline. Include
unsuccessful retries and external handoffs in the budget.

[Liveness.handoff_iff](../../dreggference/lean/Dreggference/RowService/Liveness.lean)
also gives a tight condition for two operators. With 21 uploads at five
slots each, a 20-slot handoff and 29 packets at ten slots each, the
required horizon is **416 slots**. With a uniform ten-slot bound on all
50 packets, 500 slots fails at equality and 501 suffices. These are
examples under stated delay bounds. A slot deadline guarantees neither
inclusion nor the continued validity of a root. If the clock crosses
expiry with at most S skipped slots and cleanup is served within D slots
of observing it, `keeper_liveness` gives closure by expiry + S + D.

## Pay progress without promising the same money twice

The proposed schedule pays 10,000 per accepted progress step and an
additional 2,930,000 on step 29. One authenticated receipt can span many
steps. The difference of cumulative prices gives the same total as
per-step claims. Only the interval starting at the current cursor is
admissible. Cumulative redemption rejects replay. An early operator
doing 28 steps nets 140,000 in the example and the final one nets 8,920.
The full gross amount still fits the 3,220,000 distribution share. This
changes how the closing share would be paid, so **the old eligibility
test must be rerun against the new costs and rewards**.

The exact maximum unfinished liability is 280,000 per job. The 25,000
writer bond already covers a 15,000 sweep reward and a 10,000 reserve
penalty. Keep it and the rent principal separate. On success reimburse
earlier draws from the service fee before paying out the remainder.
[Underwriting.exact_requirement](../../dreggference/lean/Dreggference/RowService/Underwriting.lean)
computes the smallest initial balance for a specified event order by
backward recursion. For 19 successes per maximum loss, 14,737 extra per
success covers the loss in aggregate. One early loss can still double
the starting balance required from 280,000 to 560,000. For n simultaneous
admissions without intervening releases the bound is n × 280,000.
This is a model for a separately funded progress guarantee. The SBF
program still pays its distribution signer.

## Simulation boundary and verification

[Environment](../../dreggference/lean/Dreggference/RowService/Environment.lean)
checks equality of finite interactive views for a single staged public
projection, pointwise in an external tape. It exposes the route,
nullifiers, amount, deadline, progress, ledger and admission result.
A status-only simulator cannot hide even the choice between the two
illustrative prices from a public payout observer. A compulsory immediate
split is distinguishable because the program permits a bare spend and
a later sweep. A one-slot delay can invalidate guaranteed delivery.

[Simulation.interleaved](../../dreggference/lean/Dreggference/RowService/Simulation.lean)
allows an arbitrary adaptive context to select jobs, ask for work,
withdraw or inspect, and decide what to do next from replies. The ideal
book uses outstanding balances, the concrete book uses cumulative
entitlements and prior withdrawals. A simulator reconstructs replies
from requests, approval decisions and actual payouts. For separate job
ledgers with authenticated receipts and backing, the entire final context
state agrees at every finite horizon.

These are exact models of selected interfaces. They fall short of
[universal composition](https://eprint.iacr.org/2000/067). In particular
they do not simulate real proof bytes, adaptive corruption, authorization
keys, shared escrow contention, network metadata, reorgs or validator
behavior. The reserve, cost and public-payment projections do not yet
form one cryptographic realization theorem. The [joint lemmas](../../dreggference/lean/Dreggference/RowService.lean)
connect the quote to the slot check, actual fee balance and lease accounting.

Run `scripts/check-solana-service` for direct Lean kernel checking,
the standard-axiom audit and executable comparisons against the Rust
functions used by the SDK and verifier. The [fee proof](../../dreggference/lean/Dreggference/RowService/Fees.lean)
covers all UInt64 totals and UInt16 rate pairs in its machine model.
Differential testing is finite and does not verify the Rust compiler or
SBF runtime. Run `scripts/check-solana-rows --paid` for the signed Chrome
fixture and competing close on local LiteSVM. Prices and outcomes use
test keys, local schedules and hypothetical offer inputs.
