# Can the producer build something the checker can use?

The direct test for refinement should come before a costly prover run. A faster producer may agree with a reference implementation on millions of rows while both build artifacts outside the range of a proved checker. Record whose obligation each condition is, then exercise the handoff.

## An executable example

Run [the generator](review-lean.py) from the workshop checkout with the toolchain pinned in `panzk/lean/lean-toolchain`.

```sh
work=$(mktemp -d)
python3 docs/notes/review-lean.py > "$work/Control.lean"
cd panzk/lean
lean -j2 --run "$work/Control.lean"
lean -j2 --run "$work/Control.lean" --strict
```

The script reads the two [R_6 variable guards](../../panzk/lean/PanZk/ZkLean/SemVmBook.lean#L1451) and cross-checks them with [ValidLeafIndex](../../panzk/lean/PanZk/ZkLean/SemVmBookLeafBounds.lean#L39). It generates two Lean theorems equating each index bound to exact successor representation at the corresponding width over natural numbers. It also joins the actual [certExprs](../../panzk/lean/PanZk/Native/Exprs.lean) implementation to the pure Lean definitions of its word and hash helpers. This runs without the C ABI or a rebuild of the proof book.

On hbox with Lean 4.37.0-rc2, both theorems checked. Ten rows entered the producer. The four in-range inputs had the expected summaries. All six outside the necessary bound still produced 64-byte rows. Strict mode exited 1 as expected on the reviewed source. It should pass once this producer enforces the bounds.

| Variable | Last admitted index | Packed successor | First excluded index | Packed successor today |
| --- | ---: | ---: | ---: | ---: |
| Bound | 65,534 | 65,535 | 65,535 | 0 |
| Free | 4,294,967,294 | 4,294,967,295 | 4,294,967,295 | 0 |

The [Rust encoder](../../panzk/crates/panzk-zkvm/src/zolean.rs#L1594) likewise wraps and masks. Its [parity fixture](../../panzk/crates/panzk-zkvm/src/zolean/native.rs#L197) includes both types at the maximum 64-bit value. Equality between these implementations cannot establish admissibility. The existing R_6 theorem requires the stricter bound under the stated query assumptions. This result concerns wasted producer work. It supplies no evidence that an invalid theorem was accepted. No native ABI, circuit proof or runtime cost was measured here.

## Automate the boundary

For each emitted book, have Lean export a small table of checked preconditions keyed by the book digest, operation, input field, width, comparison and inclusivity. Derive each entry from its named lemma. The pilot reads source patterns as a temporary check. A production test needs a checked export to survive syntax changes. Generate test rows at zero, the last accepted value, first excluded value, its successor and the machine maximum. Compare the pure encoder, native ABI, Rust encoder and actual region evaluator. Record independent outcomes for admissibility, packing, execution and cost. Require successful checked preparation to imply the region's necessary preconditions. If unrestricted encoders are needed for fixtures, expose them separately from checked preparation.

Keep ownership explicit. [JoinSplit emission](../../panzk/lean/PanZk/Authmesh/Pool5JoinSplitAndPoiSlabEmit.lean#L1701) can check the theorem's depth hypothesis before generating bytes. Its lowering target separately constrains reference count and stride. [PayWord settlement](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs#L1353) uses the consuming host's clock and account binding. Generate the refund time tests against that host. Pushing those conditions into a theorem about a timeless circuit would change the interface and miss the place where the decision is made.
