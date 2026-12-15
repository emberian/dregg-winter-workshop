# What do both UpgradeFloor proofs establish?

For every initial budget the two proofs agree on four results. A receiver can ask for both proofs as independent evidence for those results. **The HOL table alone cannot justify installing a batch method.**

| Initial tab | spend | expire |
|---|---|---|
| live, b | live, max(b − 1, 0) | expired, b |
| expired, b | expired, b | expired, b |

[UpgradeBridge.lean](../../panzk/lean/PanZk/Zkvm/UpgradeBridge.lean) calls this property `Cells`. It gives two exact decompositions for the [UpgradeFloor interpreter](../../panzk/lean/PanZk/ZkLean/UpgradeFloor.lean).

* `floor_iff` proves that `FloorStatement c` is equivalent to `Cells c ∧ BatchSafe c` for **every** code. A live batch may either return the reference result or leave the tab unchanged.
* `same_iff` proves that preserving every outcome of the original iterative escrow is equivalent to `Cells (code d) ∧ BatchExact (code d)` for every [proof-body design](proof-body.md). A live batch must agree with iterating a single spend, even on overdraft.

Expired batches require no extra premise. The interpreter shares one expired handler across all operations, always with argument zero. On live tabs the progress obligation forces both single-call results except spend at zero, where refusal and the reference coincide.

## The bridge and its limits

`Hol.equation` transcribes the two Scott-encoded terms from [upgrade_gate_dag](../../panzk/crates/panzk-zkvm/src/floor_hol.rs). The two tuples reduce to the same term for arbitrary interpretations of all five constants. `cells_iff` recovers each coordinate by applying the tuple to a projection. `bind_step` identifies the proposed step's observations with those of the actual Lean constructor term under the natural-number and tab interpretation. `from_lean` independently derives the same observations from the full floor.

The negative results separate three questions.

1. Can the equation establish batch equality for arbitrary symbols? `Hol.batch_unconstrained` gives an interpretation where the equation holds and the batch results differ.
2. Can the four cells identify the installed code? `bind_step` works with **any** batch opcode. `cells_insufficient` sets it to close, which violates the floor on a live request for one unit.
3. Is the full floor enough for an optimization? `floor_insufficient` uses an implementation that refuses every batch. It satisfies both the table and the floor and loses a previously available operation.

The regression inputs also differ. The HOL regression spends only in the expired spend case among the expired calls. Lean's bad code spends on expired expire as well. `different_regressions` distinguishes them at budget one. Each violates the intended table.

## The receiving Lairs

`viaTable` combines the interpreted equation with the existing induction proof `batch_agrees`. `interchangeable` proves that substituting this equality body leaves every later linker result unchanged. `linked` checks the new floor, equality and upgrade under a policy allowing zero external assumptions.

The [demo policy](../../panzk/crates/panzk-zkvm/src/lair/tests/upgrade_policy.rs) pins two code vectors in constructor order, `[2,1,4,0]` for iteration and `[2,1,3,0]` for batching. Both use ordered method triples `[(0,false,false), (1,true,false), (2,false,true)]`. `Demo.lookup_exact` checks those preimages, including flags, after resolving the receiver's table and code. `Demo.installed_history` applies the existing ratchet screen to the ordered pair and proves identical resulting tabs for any finite continuation. Receivers can still have different evidence requirements.

`Demo.eval_exact` and `Demo.run_preserved` check a natural-number model of the demo's dispatch, including invalid selectors, expired calls, zero and saturating overdrafts. `Demo.ranges` proves that the resulting balance and constructor count fit the Rust widths for all 64-bit inputs. `Demo.batch_eval` links the count to the screen's meter. At budget 13 and batch size 8 both return a live balance of 5. The counts are 9 and 1. These count source-level tab constructions. The bound says nothing about practical execution time for a large iterative request.

This dispatch is specific to the demo. The separate [zolean helper](../../panzk/crates/panzk-zkvm/src/zolean.rs) treats Settle as terminal, zeroes the balance on Close and refuses overdrafts. In the demo the tag called Settle encodes a single spend, expiry keeps the budget and batch spends saturate.

Lean checks the denotations and derivations above. The Rust DAG builder and demo dispatch are transcribed by hand. Receipt soundness, decoding, digest binding, lookup against the installed table, authorization and settlement remain separate obligations. The HOL certificate is additional evidence for the four cases. The [funded rehearsal](funded-upgrade.md) pins the ordered preservation theorem. Two receivers require the replacement Lean certificate. A third requires the HOL evidence and independently approves the batch argument for this exact pair.

## Recheck

From `panzk/lean` with warm dependencies, this checks both local modules in a private output directory.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
out=$(mktemp -d)
mkdir -p "$out/PanZk/Zkvm"
for dep in "$PWD"/.lake/build/lib/lean/PanZk/*; do
  test -e "$out/PanZk/$(basename "$dep")" || ln -s "$dep" "$out/PanZk/"
done
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:$PWD/../../dsig-v2/lean/.lake/build/lib/lean"
lean -j2 -o "$out/PanZk/Zkvm/ProofBody.olean" PanZk/Zkvm/ProofBody.lean &&
  lean -j2 -o "$out/PanZk/Zkvm/UpgradeBridge.olean" PanZk/Zkvm/UpgradeBridge.lean
```
