# Choosing evidence for several requests

The [planner](../../panzk/crates/panzk-zkvm/examples/evidence_plans.rs)
prices the union of the receipts a single consumer needs. The cheapest
plan can change when another request arrives, even when that request
could be answered with a receipt already on hand.

Consider the [Qrom148 example](fp-pcs.md). A consumer explicitly accepts
either two ordered sequents or a HOL selector equality for the bounds
2026 and 2033. These remain distinct goals in the catalog. Suppose the
consumer then needs the separate 2026 receipt too.

| Consumer request | Joint selector route | Separate proofs |
|---|---:|---:|
| Either representation | 607,784 B | 1,106,400 B |
| Also supply the 2026 receipt | 1,161,192 B | 1,106,400 B |
| Only the sealed leaves remain | Unavailable | 1,106,400 B |

A greedy choice for the first request would cost **54,792 extra bytes**
in the second row. The shared producer must have access to both
derivations. Access to the two receipts alone cannot supply it. The
1,887,320-byte experimental parent has its own opening-check goal and
registration. It cannot satisfy any of these requests. Its producer
needs both sealed leaves and the recipient only receives the parent.

## Checking a plan on real files

The Everyday80 request is a single ordered HOL formula under the pinned
prime library. The executable can check the selected plan with the
existing [linker](math-linker.md) and [diamond](hol-diamond.md). The
library directory uses the [repository fixture](proof-repository.md)
names `prime-2026.zolean`, `bundle-search.zolean`, `shared-eight.zolean`
and `linked-2026-2033.zolean` (the link for selector 7). The diamond
directory holds `left.zolean`, `right.zolean` and `join.zolean` for
indices 0 and 7. Missing files disable the corresponding alternatives.

From the workshop root, set P and D to those two directories and supply
independently trusted local checker binaries.

```sh
export DSIG_THREADS=2
work=$(mktemp -d)
src=panzk/crates/panzk-zkvm/examples/evidence_plans.rs
rustc --edition=2024 -Ccodegen-units=2 --test "$src" -o "$work/tests"
"$work/tests" --test-threads=2
rustc --edition=2024 -Ccodegen-units=2 "$src" -o "$work/plans"
for policy in public sealed diamond; do
  "$work/plans" --verify-pair "$policy" "$P" "$D" \
    target/debug/examples/hol_linker target/debug/examples/hol_diamond
done
```

| Policy | First accepted route in the local run | Complete bytes |
|---|---|---:|
| public | Single, eight, public selector and pair recipe | 992,832 |
| sealed | Single, eight, conditional link | 1,491,048 |
| diamond | Eight, two conditional projections and conditional join | 1,985,808 |

Public permits all three routes. Sealed excludes the public recipe.
Diamond requires both projections. Each policy tries admissible routes
in ascending file-size order. With the single receipt substituted for
the smaller eight, the diamond checker rejected rank 0. Retrying with
the 543,704-byte eight succeeded at 1,987,384 bytes. Corrupting the join
as well caused overall failure. File sizes only guide search. Acceptance
depends on executing the caller's checker successfully on the full plan.
Use stable local files. The example neither snapshots mutable paths nor
authenticates the binaries. Totals count successful receipt payloads.
Retries, prior acquisition, DA coding and [delivery](proof-delivery.md)
have additional costs.

## Exploring alternatives offline

```sh
"$work/plans"                     # all byte comparisons
"$work/plans" extra               # request both outputs
"$work/plans" fresh --serial 1 0
"$work/plans" fresh --serial 10000 0
"$work/plans" fresh --serial 10000 30
"$work/plans" stock --serial 1 0
"$work/plans" diamond --max-bytes 1985807   # expected refusal
```

Offline scenarios reuse [single](math-certificates.md) and
[batch](math-sharing.md) observations. They do no cryptographic work.
The serial objective charges production once, then verification and
transfer at the given nanoseconds per byte for each check. Existing
receipts have zero remaining production cost. Unmeasured terms exclude
a plan from the corresponding ranking. For example, no individual
verification times were reported for the two Qrom148 leaves.
Serial costs exclude setup and search. Timing differences can be noise.
The three fresh runs above respectively select shared equality transport,
repeated-prefix transitivity and shared transitivity. The stock run
selects the existing 542,128-byte receipt.

The [search](../../panzk/crates/panzk-zkvm/examples/evidence_plans/planner.rs)
branches on one admitted producer per missing output. It tracks pending
ancestors separately from completed ranks. All consumers of an output
reuse its completed rank. Replaying the schedule checks ordered imports
including multiplicity, reachability, capabilities, requested roots and
accounting. Enumeration is exponential and intended for small catalogs.

Only reusable mathematical facts fit this model. A rule author owns the
exact output identity, all ordered premises, the inference and its
capability requirements. Separate policy, theory, public class, audience
or artifact requirements need distinct keys wherever they matter.
A [lossless join](stapled-api.md) across private histories requires
independent justification. Matching labels cannot establish a common
witness. The planner supplies no such rule, no private search guarantee
and no semantics for consuming rights or paying rewards.

[Transport pricing](receipt-pricing.md) changes this result again.
The separate and bundled alternatives in the second row each deliver
two objects of the same respective coded size class. Under that pickup
model the 54,792 B advantage disappears. The planner here prices raw
bytes unless the caller supplies other costs.
