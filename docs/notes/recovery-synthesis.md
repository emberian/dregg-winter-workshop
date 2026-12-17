# Compile a recovery decision in Lean

The [native executable](../../consensus/compiler/Main.lean) calls
`RecoveryRights.compile`. [Exit.lean](../../consensus/compiler/Exit.lean)
proves that the minimum, including a funding transaction, is necessary
and sufficient for this single-purse model. The [departure reader](../../consensus/compiler/Departure.lean)
applies it to individual stages and a two-job snapshot. A positive paired
forecast requires a funded cleanup path and a separate funded payment
path, with both covered by the same initial purse. It assumes the host
knows which stage is complete.

## Reproduce the decision

Use a private Linux checkout with Lean 4.37.0-rc2. From the workshop root
on hbox, run

```sh
export SWARM_MEM_MAX=4G
(cd consensus && swarm-build lake build)
out=consensus/.lake/build/bin
"$out/recovery" pay 1 10 85 36 2 2078120
"$out/recovery" ideas
"$out/departure" check consensus/recovery/paired.json
swarm-build "$out/regression" "$out/recovery" "$out/dispatch"
```

The recovery arguments are mode, observed completeness (0 or 1),
current slot, exclusive payment deadline, remaining transaction bound,
latency bound and available allowance. Modes `pay`, `sweep`, `reserve`,
`guarantee` and `best` demand payment, cleanup, conditional recovery
across both upload outcomes, payment in both outcomes, or a feasible
choice. A contract must specify which outcomes it promises before the
operator reserves money. Broader programs use the Lean types directly.

These two requests should exit with status 1.

```sh
"$out/recovery" pay 1 11 85 36 2 2078120
"$out/recovery" guarantee 0 10 85 36 2 5000000
```

At slot 10, payment by slot 84 needs 2,078,120 lamports. At slot 11,
turn 37 finishes at 85, missing the strict deadline. Guaranteeing payment
for an incomplete upload fails even with 5,000,000 lamports. Cleanup
cannot supply the missing payment capability.

[Regression.lean](../../consensus/compiler/Regression.lean) checks
102,400 two-role cases against a forward interpreter, replays failure
trees and checks 29 operator handoffs. Its exit grid calls the executable
on 256 combinations of mode, completeness, time, deadline, turns and
latency. All 103 positive cases also require refusal one lamport below
the computed threshold. The previous Python comparison is historical.
The present gate runs Lean's regression binary and the Rust host tests.

## What the compiler establishes

* [Explain](../../consensus/compiler/Explain.lean) returns a failure tree
  and checks it against the plan. For a failed choice it needs both
  branches. For failure of a universal obligation one bad outcome suffices.
* [Disclosure](../../consensus/compiler/Disclosure.lean) and
  [Message](../../consensus/compiler/Message.lean) find a cheapest
  sufficient set of observations in a finite catalog. Histories producing
  the same observation must have a common safe action. Safe sets {A,B},
  {B,C}, {A,C} intersect pairwise but have no common choice.
* [Coordination](../../consensus/compiler/Coordination.lean) proves a
  conditional adjacent-swap law that preserves labeled replies. Equal
  final stores alone can hide a refusal or an intervening read.
* [Portfolio](../../consensus/compiler/Portfolio.lean) prices the worst
  simultaneous obligations over allowed scenarios and checks distinct
  jobs and consumed rights. Cleanup plus payment costs 2,979,000 spendable
  lamports in this profile. Two payments cost 4,156,240. An observed
  partial upload does not justify excluding two complete uploads from
  an earlier guarantee.
* [Dispatch](../../consensus/compiler/Dispatch.lean) checks cash and
  serialized packet capacity together. It reports the smallest uniform
  deadline extension under its ready-job model. It cannot move a signed
  deadline or guarantee inclusion.

The [axiom audit](../../consensus/compiler/Audit.lean) records the
principal compiler results. The tested proofs use the standard Lean
axioms. These theorems assume the abstract inputs and timing model.
They do not authenticate balances, keys or clocks, and they do not
verify the native compiler, network service or file effects.

## Signed integration

The [Rust wallet fixture](../../dreggference/crates/dreggference-node/tests/paired_departure.rs)
reads the live stages and allowance. It calls the compiled `departure paired`
command, checks the amounts against SDK liquidity and the payment deadline,
then asks the [reservation book](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/rescue.rs)
to bind the pair. The host must still confirm the exact funding wires and
the terminal actions before retiring either assignment. Run
`scripts/check-consensus-wave wallet` with the
[private validator and browser prerequisites](recovery-compiler.md#run-the-wallet).

The earlier Agave 4.5.0 run used a Python controller. It lost sponsors
and writers, refused two worst-case reservations, recovered after a lost
funding acknowledgment and reopened both browser wallets. The native
fixture interrupts two distinct child processes under a surviving
supervisor. See the [handoff comparison](consensus-wave.md) for those
boundaries.

The unresolved question is how to maintain coverage as facts change.
A surviving signature cannot replace absent evidence or buy inclusion.
A replacement's ability to test provider menus can also disclose owner
preferences through refusals. A live decision needs the exact pending
request, the current reservation, the authorized observations and a
way to recheck each dependency before committing an effect.
