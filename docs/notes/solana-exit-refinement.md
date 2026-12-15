# A sponsor can wind down a Solana rent line in N + 1 processed turns

The [previous reserve proof](../../dreggference/lean/Dreggference/RowService/Reserve.lean)
constructs one successful cleanup path. It leaves open whether a sponsor
can force recovery when another actor responds to every decision. The
[exit proof](../../dreggference/lean/Dreggference/RowService/Exit.lean)
gives a strategy and quantifies over those responses. The object being
recovered is the sponsor's rent principal. A user's private note or
interchain payment has its own availability and exit conditions.

## The game

Take a confirmed, complete snapshot of one expired line. Freeze the
principal target at this snapshot. Cumulative recalls already credited
to the sponsor count toward it. Let N be the number of active stages.
At each turn, read the line and select one active key. If there is none,
request recall. Any finite sequence of legal reserve actions can occur
between the observation and execution. Repeat on a fresh snapshot.
No other signer has to cooperate.

* The deadline excludes new allocations and settlements on that line.
  Competitors can fund it, make donations, sweep and recall. Time can
  advance arbitrarily.
* If the number of stages has fallen, the rank decreased even when a
  stale request fails. If it stayed constant, the same keys remain.
  A gift can change a balance but cannot invalidate a selected key.
* A close therefore decreases the rank, or a competing close has
  already decreased it. A recall after the last stage recovers the
  target, or an earlier recall has already done so.

`Exit.turn` and `Exit.must_recall` prove the bound by induction. The
sponsor can stop at its frozen target. Later deposits cannot move the
goalposts. To include all locked penalties, use `Exit.capital` at the
snapshot. This stronger target accounts for earlier gifts and for the
10,000 reserved from each active writer bond after the sweeper's cut.

## What the bound buys

Let f be an upper bound on the sponsor's gross fee per processed turn,
including a stale attempt. Reserve (N + 1) × f **before** starting.
`Exit.net_exit` gives at least the following excess over cumulative
principal, excluding every keeper bounty the sponsor might collect.

    10,000 × N − f × (N + 1) lamports

At 5,000 per turn and N ≥ 1, `Exit.base_fee_surplus` gives
5,000 × (N − 1). This does not cover earlier funding transactions,
availability costs, opportunity costs or the time value of waiting.
With an idle line and no leases there is no penalty to pay the recall fee.

[SDK helpers](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
compute the gross budget with checked arithmetic and construct a turn
from the authenticated stage header. Use a complete post-expiry scan,
serialize this operator's outgoing decisions and reconcile before the
next read. An incomplete scan, inaccessible payer or unbounded retries
can break the claimed bound. A dropped request is different from a
processed stale one.

## Reference checks

In the [signed test](../../dreggference/crates/dreggference-sdk/tests/row_stage.rs)
a sponsor funds 3 SOL and a writer leaves two partial uploads.
The sponsor pays for three attempts in every branch. A rival can win
neither, either or both of the two sweeps. After each close the writer
tries to reopen the stage and SBF rejects it. Here are the sponsor's
balance increases relative to its post-funding balance.

| Sweeps won by rival | Gross sponsor fees | Net lamports returned |
|---|---:|---:|
| Neither | 15,000 | 3,000,035,000 |
| First only | 15,000 | 3,000,020,000 |
| Second only | 15,000 | 3,000,020,000 |
| Both | 15,000 | 3,000,005,000 |

This is local LiteSVM evidence for four schedules. The last branch
attains the theorem's lower bound. The inputs are partial stages and
do not authorize a spend. No clock or validator guarantee is inferred.

[Veil](../../veil/CommonsMind/RowExit.lean) independently explores
a finite two-stage system with one unit per principal and a monitor on
the third sponsor turn. Its 30 reachable states satisfy both safety
checks. Removing the deadline latch keeps principal conserved yet admits
the trace `sweep, sweep, reopen, sweep`. The recall is missing when
the monitor expires. The negative control is checked with
`#guard_msgs`. This is an interpreted finite check on a coarser model.
The Lean argument handles arbitrary N and includes stale requests.

Run from the repo root with the local build prerequisites installed.

```sh
scripts/check-solana-service
scripts/check-solana-exit
DSIG_THREADS=2 cargo test --locked -j2 -p dreggference-sdk --test row_stage -- --ignored --exact sponsor_exit_turns --nocapture
```

For the signed test set `DSIG_SOLANA_SBF_SO` to the row-verifier build
used by [the row tests](solana-rows.md). The Veil check uses a built
Veil tree via `VEIL_ROOT` or the workshop dependency cache. The local
run used verse-lab/veil 4eaf93e9 on Lean 4.35.0, a different checkout
from the workshop manifest pin 00a1f980. The direct kernel checks run
under the Dreggference toolchain, Lean 4.37.0-rc2.

## How this differs from an unconditional liveness claim

A numerical bound on *all* transitions cannot follow from justness.
[Fairness.no_finite_bound](../../dreggference/lean/Dreggference/RowService/Fairness.lean)
exhibits arbitrarily delayed service even under strong fairness.
The sponsor-turn abstraction assumes access to decision opportunities.
A bound in slots needs quantitative scheduler and bank assumptions.
[The broader analysis](solana-service-proofs.md) distinguishes these.

`Exit.ready` checks the backward direction for one selected action.
A projected attempt requires accounts, sufficient fee balance, CU
and byte headroom. `Exit.one_short` witnesses a refusal missing from
the unmetered version. `Exit.project` transports the strategy under
explicit guard bounds. This does not discharge them on all deployed
programs. Equivalence of completed payment traces cannot supply a
missing guard, and preserving enabled actions alone cannot rule out
internal divergence.

[Footprint.diamond](../../dreggference/lean/Dreggference/RowService/Footprint.lean)
requires read-local enabledness, read-local effects, a frame law and
both directions of write/access disjointness. The `row_diamond` tactic
discharges the set obligations for a concrete pair of disjoint closes.
Closures sharing a reserve do not satisfy those hypotheses. The exit
game instead accounts for interference directly. System inputs, clock,
fees and CPI effects must be represented or proven irrelevant before
transporting a balance-level diamond to instruction semantics.

The public ledger model is still conditional on authentication, correct
PDA binding, adequate balance ranges, a committed bank and processor
behavior. It is neither an ELF refinement proof nor universal composition
for the surrounding cryptographic protocol.
