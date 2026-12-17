# Positional calls inside recursive opening guests

[GuestRoutes.specialize](../../panzk/lean/PanZk/Zkvm/GuestRoutes.lean)
rewrites a closed SemVM book before [relocation](../../panzk/lean/PanZk/Zkvm/FpPcsLink.lean).
Each selected call keeps the same guard, arguments, carries, return id,
fuel and status. Its link now authenticates the callee's complete record
at row zero. The normal execution check rejects a second enabled call
that tries to start another chain at that row.

## When is the head at row zero?

The pass requires a unique non-adjacent incoming site for the target and
at most one invocation of that site's owner. The latter condition follows
the owner's callers back to entry, counting existing positional calls too.
If a region can extend its own chain, calls made inside the region can
repeat. A unique outgoing site on such a chain still needs a pointer.

The compiler recognizes one useful exception. In the single-claim PCS
the claims loop receives literal arguments `(0, 1)`. Its first adjacent
call requires `(arg0 + 1) < arg1`, which is false. The whole loop therefore
runs once when enabled, so its call to the weight-sum chain can bind row
zero. The guard analysis uses 64-bit addition and unsigned comparison.
For `(2^64 − 1, 1)` the sum wraps to zero and the compiler keeps the
pointer. It also keeps the pointer for `(0, 2)` and unknown guards.

The pass leaves the whole book unchanged for unresolved call targets,
inconsistent region numbering or carry widths, cross-region adjacent
calls, and books with keyed or unkeyed reads of another execution record.
A public transcript table read (`tread`) is independent of execution
records. Reapplying the pass introduces no additional links.

## Scope of the proof

`binding_bound` proves that every pair in `GuestRoutes.bindings` has at
most one owner invocation and at most one target chain start, given
`CallBounds`. These trace premises bound starts by the external entry
and incoming call sites, and require a possible first adjacent step
whenever invocations outnumber starts. Connecting those premises to
the concrete interpreter and proving preservation through relocation
remain separate obligations.

The [FP emitter](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) gives each
opening a disjoint range. It relies on the [child planner](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean)
to enter that range at most once on successful runs. In sequential mode
the entry checks one child for step one and two otherwise. The first
child of a later step is the predecessor. The HOL pair selects by child
index even when both widths coincide. The upgrade checks step one.
Parallel mode disables these openings. The planner itself may execute
more than once, so a single call site in its source alone cannot justify
a positional link. A future linker that reuses an opening for multiple
children must revisit this contract.

## Compiled calls

The following counts come from SVB6 call effects and their corresponding
port lists, before replicating lanes. Each comparison uses the same
address relocation pass on both sides. The external wrapper is excluded.

| Guest | Pointer sites | Row-zero sites | Adjacent sites | Distinct pointer widths |
|---|---:|---:|---:|---:|
| HOL pair, two q27 openings | 53 → 17 | 3 → 39 | 44 | 14 → 8 |
| Upgrade, one q31 opening | 35 → 15 | 3 → 23 | 30 | 14 → 8 |

All internal calls of these relocated PCS programs now use positional
links. The two claims calls from regions 24 and 43 bind regions 25 and
44 at width 126. In the upgrade, region 26 binds region 27 at width 146.
Widths 8, 9, 14, 15, 19, 33, 34 and 40 remain dynamic elsewhere in both
books. The links still authenticate every record word. Count savings
alone do not predict the size of a receipt.

## Reproduction

Use the [recursive guest emitter](fp-pcs.md) with and without
`--positional` and register the corresponding book for each run.

```sh
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --positional --hol-pair "$D/pair-pos" "$W/grammar.txt"
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --positional --upgrade "$D/upgrade-pos" "$W/grammar.txt"
```

The Lean module also checks the graph and guard fixtures at elaboration.

```sh
cd panzk/lean
DSIG_THREADS=2 LEAN_NUM_THREADS=2 lake env lean -j2 PanZk/Zkvm/GuestRoutes.lean
```

## Factoring the relocation itself

The [relocator](../../panzk/lean/PanZk/Zkvm/FpPcsLink.lean) walks word
uses backwards, starting with the region return value marked local.
A sum or difference used only as a cell address can take its left
operand in absolute coordinates. Thus B + (x + k) becomes (B + x) + k.
The forward pass caches the conversion of x so a run of reads shares
one addition of B. If x is also returned or passed to another region,
its original local representation remains available. A shift or a
conditional choice also preserves local operands. The compiler keeps
guards, read order and the number of reads. The two BitVec equalities
include overflow. Four executable guards cover a stride, a mixed return,
an intervening trap and multiple reads of the same pointer. A refinement
proof for the entire transformation remains open.

## Complete receipts

The same sealed inputs were used in each column of this experiment.
Each generated parent was verified cold. The program digest changes
when either lowering changes, so register each book independently.
The first row of each group is the previous compiler. Factored addresses
are enabled for new relocated openings. The optional positional pass runs
before relocation.

| Book and lowering | Tiled data words | Masks before ClaimBatch | Complete parent B | Outside opening B |
|---|---:|---:|---:|---:|
| HOL pair, previous | 17,709,723 | 30,715 | 1,887,320 | 1,266,848 |
| HOL pair, factored addresses | 16,578,533 | 30,611 | 1,886,184 | 1,262,688 |
| HOL pair, plus positional | 16,578,496 | 30,165 | 1,869,032 | 1,246,096 |
| Reflected upgrade, previous | 13,843,984 | 20,536 | 1,485,824 | 861,000 |
| Reflected upgrade, factored addresses | 12,820,386 | 20,522 | 1,491,424 | 860,440 |
| Reflected upgrade, plus positional | 12,820,366 | 20,323 | 1,477,608 | 853,096 |

A first positional version missed the wide claims calls. The two
parents with that pass had 30,740 and 20,650 masks respectively. Moving
the last sites at a width allowed an entire pointer family to disappear.
Removing many sites without eliminating a family can increase total
cost. The opening varies with proof randomness, so compare the fixed
portion too. These observations motivate costing call groups together.

## Successor cost

The 13,973,605-byte combined registration emitted with
`--positional --inline DIR 20 190 28/187 31/186 32/186` produced
1,096,192 / 1,735,616 / 1,858,136 / 1,866,920 byte receipts.
Four separate processes reopened them and the default book refused
the last one. Step four used 32,097,197 words and 28,871 masks.
The [conditional capacity check](guest-capacity.md) prices the larger
merged-path classes at 32,322,477 words and 28,884 masks. For comparison,
the old candidate cost 33,169,142 words and 29,335 masks. Placement
still needs q32. The [ordinal checker](guest-ordinals.md) also tested
this registration independently.
