# Typed judgments in the Lean Slab emitter

The [flattener](../../panzk/lean/PanZk/ZkLean/SlabWitness.lean) writes one table row for each
judgment and local context of a typed certificate. Conversion carries its type,
`Γ ⊢ a ≡ b : A`, so each step of a computation is accompanied by the typing of what it
starts from. That costs rows:

| Export | Facts, untyped conversion | Facts, typed conversion | Slots |
|---|---:|---:|---:|
| floor_self | 4,090 | 9,462 | 16,384 |
| floor_upgraded | 4,925 | 12,015 | 16,384 |
| bad_weak_refined | 4,965 | 12,068 | 16,384 |
| vkrefine isqrt | 53,417 | 83,831 | 131,072 |
| vkrefine debit, 64 steps | 39,507 | 65,109 | 131,072 |

The untyped column is not a target. Untyped conversion derives `False`
([TypedConvTeeth](../../panzk/lean/PanZk/ZkLean/TypedConvTeeth.lean)).

## What keeps the count down

* After `a ≡ b : A` the elaborator remembers `b : A` (`HasType.ofDefEq`), so the next step of a
  reduction does not infer the type of the reduct again.
* A certificate is shared in memory and each node is visited once.
* Theorems an exported proof uses are bound by applied `λ`s, only those it uses, and in
  dependency groups. A `λ` variable cannot be unfolded.
* A closed term whose typing recurs under several binders is bound by a `let` outside them.
  `Flat.repeats` finds the ones that cost the most rows. No kernel rule is needed: `zetaFVar`
  and `ofDefEq` type the value in every context below.

`flatten` evaluates every row program on the finished tables (`Flat.replay`) and fails on a wrong
row. The public files of all exports are the ones untyped conversion had.

## What would bring it down further

Simulated on the current tables, private rows only; neither row exists.

| Change | isqrt | debit, 64 steps |
|---|---:|---:|
| today | 83,613 | 64,891 |
| substitution rows check unchanged children themselves | 67,517 | 53,232 |
| a closed term typed once in the empty context, used in any | 68,226 | 51,767 |
| both | 53,173 | 40,850 |

The first changes four row kinds and the matching book rule. The second is weakening. Its row
is sound only if every class 0 and class 1 row is read as holding in every context that extends
its own by fresh variables, which restates the soundness proof of each kind.

## Replay

From `panzk/lean`, `lake build PanZkTests` checks SpineReuse with the other
certificate tests, and `lake exe zklean-upgrade-emit --check ../crates/panzk-zkvm/artifacts`
regenerates the exports.
[SpineReuse](../../panzk/lean/tests/SpineReuse.lean)
checks the three exports and replays the selected Slab fact and goal
programs on their actual private rows, including padding. It rejects a
cyclic goal premise and a broken conversion ending at the right goal.
Running `ZkLeanUpgradeEmit.lean` also checks `statementOk`, rejects four
forged upgrades and writes the circuits, programs and witnesses; with
`--check` it requires the shipped witnesses, public words and interfaces
to be byte-identical to the export.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --features full --test zklean_floor_upgrade zklean_upgrade_gate_trace_satisfies_pinned_circuit -- --exact
```
