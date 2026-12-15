# Packing recursive word transitions

The batch segment has 4,096 words. Let `d` be the least integer in 0..6
such that both the circuit's word count fits `64 × 2^d` and its AND row
count fits `32 × 2^d`. This leaves `64 / 2^d` physical SIMD lanes. The
registration selects a nonempty prefix of those lanes. Padding repeats a
satisfying lane, and only the selected prefix has state links.

The key compiler, parent transcript, genesis dummy, state links, sumcheck
slots and both native proof directions use that same geometry. The batch
outer sumcheck still has 17 rounds. The extra `d` inner rounds use free
space in the existing quadratic block. The claim point always has 18
coordinates, split as `12+d` inner and `6-d` lane coordinates. The physical
counter in SSP1 charges 64 units per proof block for every key. Logical
steps are the registered prefix length times the number of blocks.

## The second constraint is verifier cost

For this experiment each row advances a four-register permutation with
one AND, two rotates and XORs. The [128-row circuit](../../panzk/lean/PanZk/Zkvm/TransitionExamples.lean)
is composed by aliasing each copy's outputs with the next copy's inputs.
All rows of all lanes contribute 2,048 nonlinear updates per block.

| Rows | Lane words | Lanes | Link rules | Mul2 | Dot2 | Dot2Pair | Eq2 | Xor7 | Fma2 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 128 | 256 | 16 | 175 | 15,705 | 4,439 | 1,363 | 287 | 640 | 3,453 |
| 256 | 512 | 8 | 175 | 16,712 | 4,646 | 1,369 | 287 | 640 | 3,891 |
| 512 | 1,024 | 4 | 175 | 14,749 | 4,247 | 1,393 | 291 | 640 | 2,963 |
| 1,024 | 2,048 | 2 | 175 | 14,451 | 4,233 | 1,368 | 293 | 634 | 2,844 |
| 2,048 | 4,096 | 1 | 174 | 14,742 | 4,251 | 1,403 | 292 | 640 | 2,960 |
| Available | | | 256 | 17,354 | 4,864 | 1,536 | 384 | 640 | 5,068 |

These are actual post-compilation counts from `Transition::capacity()`.
Every case used 9 of 256 link triples, 206 of 224 constants and 83 of
279 assertions. Mul2 and Fma2 count operations (two per physical lane).
The other operation banks count lanes. A full bank can spill into another.
Actual registration reports the first exhaustion after spill and reuse.

The original dense equality tables exhausted the VM at 512, 1,024 and
2,048 rows. For these widths the compiler now groups terms by side, bit
shift and signed column-minus-row displacement. A consecutive run costs
one `eq_shifted_range` call on the row and column points. The row point
gets one high zero coordinate to match the width of the column index.
The side factor and bit shift multiply the sum of those ranges. Equal
successive constant triples use a range sum over the row point. Irregular
wiring can still exhaust the VM. The differential unit test covers
disjoint runs, duplicate terms, signed offsets and a high column.

## Receipts for the same endpoint

Two local two-thread runs measured complete SSP1 bytes including canopies.
Each used the registered key for both its base and recursive proof. The
endpoint after each block agreed across the packings. The keys differ
because the registered step semantics differ.

| Application | Logical steps | Full receipts | Prove seconds | Verify ms |
|---|---:|---:|---:|---:|
| 128 rows × 16 lanes | 16, 32 | 527,560 / 525,256 | 64.26 / 41.22 | 20.39 / 20.34 |
| 2,048 rows × 1 lane | 1, 2 | 524,040 / 524,120 | 49.48 / 92.20 | 23.18 / 38.77 |

The proof timings include concurrent work and opening lengths vary.
The larger geometry gives flexibility to compile a longer circuit in a
single lane. The full parent verifier still accounts for most resources.

On the fixed-point book with SHA-256
`a7d107aa86a92b565128c80bf19798e4949737557e4f1fcce123a4ccde455db9`,
a diagnostic extracted each flat WPRG and registered its word rows
alone with one lane and placeholder port maps 0..3 → 4..7. Twelve of
thirteen fit. The 451-row group loop used 17,291 of 17,354 Mul2 operations.
The 1,294-row child plan exhausted Xor7 and Fma2. This prices only gates.
The actual SemVM relation also needs calls, memory and hash effects,
field constraints and public statement wiring.

## Reproduction

Use the shared build lock and run from the workshop root. The first
command measures all five key geometries. The two ignored tests generate
and verify two complete proofs apiece. Each can instead use its documented
environment variable to verify saved receipts.

```sh
export DSIG_THREADS=2
cargo test --offline --locked -j2 -p dsig-sheetpan --test transition_capacity -- --nocapture --test-threads=1
cargo test --offline --locked -j2 -p dsig-sheetpan --lib wide_wiring_matches_direct_terminal_query
cargo test --offline --locked -j2 -p dsig-sheetpan --test permutation -- --ignored --nocapture --test-threads=1
cargo test --offline --locked -j2 -p dsig-sheetpan --test transition_capacity -- --ignored --nocapture --test-threads=1
```

The recorded runs used isolated optimized rustc builds against warm
artifacts, with two codegen units and two proving workers.
