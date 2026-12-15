# Recheck the assumptions behind a number

A measured receipt, a derived bound, a protocol obligation and an unimplemented route answer different questions. Keep enough structure to identify which one is changing. A reviewer who loses the units, the branch or the arithmetic domain can turn a correct bound into a confident bug report.

## What the pilot found

Run `python3 -B docs/notes/review-claims.py` from the workshop. Add `--strict` for a nonzero exit on discrepancies. The [checker](review-claims.py) needs only Python 3.10 or newer and the checkout. It re-evaluates written claims. It runs no chain, prover, browser or Lean process.

On December 15 the checker found one discrepancy in 20 accounting and arithmetic checks. The remaining 4,096 checks enumerate the knots of a single softmax construction. The [cost report](verification-costs.md) originally quoted 543,287 gas to deploy CostBatch. Its [receipt table](verification-costs.json) lists 543,299. This establishes a 12-gas discrepancy. The older number may describe a different run. The report now links to the measured row and quotes 543,299.

The follow-up adds 13 checks. The excluded Unique80 fixture reconstructs
the calldata locally. Its modeled execution is derived from the scoped Forge
total less intrinsic gas. The unsuccessful capped call supplies no gas receipt.
The Quarter check compares a seeded call with the largest of three observed
samples. The q32 check prices two distinct registrations with aligned banks.

Ten further checks replay the [DirectP3Lab price table](workshop-floors.md#directp3lab-payments).
They compare each whole payment, including root publication, with the recorded
gas, calldata bytes, call count and browser proving time. The rate comparison
subtracts unrounded individual captures.

Several other review reports resolve by recovering the original conditions.

* [Osaka floor](p3-binary-whir.md). A 49,475-byte all-nonzero call reaches the 2M floor. At 16 gas per byte plus 21,000 base, ordinary intrinsic costs 812,600. There is still 1,187,400 for execution because the receipt charges the maximum of the two calculations.
* [Batch effects](../foundations/ethereum-settlement-critique.md). The third column counts the whole batch with 512 bytes per transfer. Counting the transfer column as column one, every one of the seven headroom figures agrees. Use column names so a reader cannot mistake the per-item cost for the total.
* [Keccak segments](../papers/keccak-bridge/main.typ). Six instance bits and one segment bit give 14 coefficients in Compact. Quarter has two segment bits, giving 16. The [implementation](../../dsig-v2/crates/dsig-keccak-gkr/src/proof.rs) uses both shapes. Their direct counts are 626 and 342.
* [Private shifts](softmax-buckets.md). For grid spacing h = 1/16, every knot k in bin J obeys k ≤ 2(J+1) − h. Adding h and two ticks still leaves the claimed 1/1024 margin. Replacing the discrete grid by a continuous interval loses exactly the fact that makes this work.
* [Norm batching](../foundations/norm-batch.md). The numeric counterexample actually exceeds the target at factor 30. A proposed 233 B² cutoff preserves the stated ratio under the 27.37 bound. Completeness at the changed cutoff remains a separate proof obligation.

## How to automate the next cycle

Register each publishable number under a stable workload, proof profile, model or program digest, run ID, evidence kind, audience, unit and aggregation rule. Store accepted, rejected and modeled results separately. Render report tables and quoted values from those records. A dimension-aware formula evaluator should reject subtracting gas per transfer from gas per batch. When pricing a protocol, require a consumer action and distinguish approval, delivery, consumption and independent exit. Keep a waiting worker's voucher collectible even if its agent stops waiting.

At each new measurement, rerun the affected formula checks and a boundary control. For each protocol claim, link the executable test and the proof statement supplying its assumptions. For example, restoration of [parked evidence](live-agent-upgrade.md) in a direct host can coexist with an unfinished daemon submission route. Each route should have its own evidence status. This makes the scope of a result visible even when the arithmetic is flawless.
