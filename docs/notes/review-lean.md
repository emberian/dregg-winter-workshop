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

On hbox with Lean 4.37.0-rc2 both width theorems checked. Before the guard, all six excluded indices produced 64-byte rows. After the guard, all six returned empty buffers, including in the middle of a three-row batch. All four in-range controls retained their exact summaries. The surrounding literals still carry full-width words.

| Variable | Last admitted index | Packed successor | First excluded index | Old packed successor |
| --- | ---: | ---: | ---: | ---: |
| Bound | 65,534 | 65,535 | 65,535 | 0 |
| Free | 4,294,967,294 | 4,294,967,295 | 4,294,967,295 | 0 |

The [Rust preparation step](../../panzk/crates/panzk-zkvm/src/zolean.rs) now checks each variable before calling the unrestricted node encoder. Its [native parity fixture](../../panzk/crates/panzk-zkvm/src/zolean/native.rs) compares rejection in a batch as well as accepted values. The [R_6 regression](../../panzk/crates/panzk-zkvm/src/zolean_tests.rs) deliberately bypasses preparation for malformed rows so a producer rejection cannot mask a checker regression. An isolated probe against the warm Rust book observed traps for all eight malformed inputs. Successful witnesses go through the normal root entry because R_6 itself returns a pair of pointers and the root expects a digest pointer. The producer mismatch concerned wasted work. There was no evidence of acceptance by the book.

## Verified public words and host inputs

The same generator checks the executable host gates and their generic theorems about transport of a verified statement. The wrappers in the full modules instantiate these theorems with the actual circuit satisfaction predicates. Both wrappers checked against the warm imported circuit modules with only the standard Lean axioms.

* [PayWord](../../panzk/lean/PanZk/Authmesh/Pool5PayWordSlabEmit.lean) compares all 26 words, including the expected binding. The same refund fails one slot early and passes at and after expiry. Changing the binding fails and a late tick claim passes. The [consuming program](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs#L1353) supplies the clock, recomputes the binding from accounts, scope and memo, checks receipt authority and consumes the nullifier. The theorem assumes the host supplied those inputs correctly. It does not prove the implementation of account hashing, receipt verification or nullifier storage.
* [JoinSplit and PoI](../../panzk/lean/PanZk/Authmesh/Pool5JoinSplitAndPoiSlabEmit.lean) use the scope and ordered links from a verified JoinSplit and the verifier's chosen roots and mode. The gate requires both 18-word PoI statements to match that policy and schema v1. The standalone PoI relation remains generic. Swapping the links or changing any one of the 36 words failed the gate. All four file writers check the proved depth range before constructing a circuit. The depth check passed 0, 12, 16 and 31 and rejected 32, 33 and 2^64.
* Run `python3 docs/notes/review-lean-emitter.py` for a filesystem-only publication test. It substitutes local tools for compilation and linking. Compile failure, link failure, termination during linking and success preserved unrelated cache files and work directories. On success an open reader kept the previous executable while a new reader saw the replacement.

## Measure the right costs

The [Keccak chunk layout](../../panzk/lean/PanZk/Authmesh/KeccakChunkBank.lean) would charge 304 rows per PoI slot using power-of-two sub-banks. At depths 12 and 16 there are 27 and 35 slots. The bank alone would use 8,208 and 10,640 of 16,384 rows, leaving 8,176 and 5,744 for other rows and alignment. Trial stride 336 has odd part 21. Each standard chunk uses at most 100 references. This estimate does not establish successful SLIR lowering. Existing PoI still emits a 325-reference block. Check the full layout and public words before adopting a different key.

The [shared checker](../../panzk/lean/PanZk/ZkLean/SharedCert.lean) retains a list prefix. Across a successful batch of n steps with p retained slots, the left arguments to append have total length np + n(n−1)/2. This counts traversal lengths in the source program. Measure elapsed time and allocations on compiled code for two advances with 5k, 10k and 20k slots, with and without a retained copy. The [spine cut](../../panzk/lean/PanZk/ZkLean/SpineCut.lean) costs one node in the certificate but a successful check calls the typing checker on the head and every argument. Record accepted and rejected visits per pool index and goal before choosing a cache. None of these counts is a latency measurement.

## Automate the boundary

For each emitted book, have Lean export a small table of checked preconditions keyed by the book digest, operation, input field, width, comparison and inclusivity. Derive each entry from its named lemma. The pilot reads source patterns as a temporary check. A production test needs a checked export to survive syntax changes. Generate test rows at zero, the last accepted value, first excluded value, its successor and the machine maximum. Compare the pure encoder, native ABI, Rust encoder and actual region evaluator. Record independent outcomes for admissibility, packing, execution and cost. Require successful checked preparation to imply the region's necessary preconditions. If unrestricted encoders are needed for fixtures, expose them separately from checked preparation.
