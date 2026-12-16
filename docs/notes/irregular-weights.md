# Compiling irregular word wiring

The one-lane word key in [the region census](../../panzk/crates/panzk-zkvm/examples/endpoint_census.rs)
now fits 24/24 zkLean and 12/12 zkHOL regions, up from 15/24 and 8/12.
The 185-row ChaCha block fits too. These are registrations of the word
equations and ports. The keys alone do not bind Arena reads, calls or
other effect replies.

## What changed

[The compiler](../../dsig-v2/crates/dsig-sheetpan/src/circuit_vm.rs)
tries the existing dense or shifted-run schedule first. When an arithmetic
bank fills, it retries the complete verifier with a fresh builder and the
same geometry. If both fail the caller sees the first failure. This can
cost a second compilation at registration time. The proof executes one
fixed program, with no witness-dependent choice of wiring.

For a row index i and word index w, XOR the weights of **all** terms
on that edge. A term contributes its side factor times its shift's
bilinear evaluation on the bit coordinates. The resulting coefficient c
is a VM expression, so matching uses shared instruction outputs and
never compares field values at a sampled point.

For fixed c, group rows I with the same sorted set W of word indices.
Their contribution is

    c · (Σ_{i∈I} eq(r,i)) · (Σ_{w∈W} eq(ρ,w)).

The compiler contracts the low bit of both indices inside 2×2 blocks
for sets of up to four words. Larger sets retain their full indices.
Lexicographic traversal lets an extension reuse a previous prefix sum.
This matters for HOL memo, with 37,166 terms in 1,292 rows. A growing
selector can extend the previous sum by one word each time. The constant
part separately collects nonadjacent rows with the same coefficient.

For 32-bit rotations a single circular correlation computes every
displacement. Insert the five index bits from high to low. Each old
displacement d becomes 2d for equal bits and 2d ± 1 for unequal bits,
taken modulo the new table length. For a rotate followed by a one-bit
left shift, subtract one from the displacement and XOR away the
destination-zero term. Source and destination lane factors stay outside.

## Checks

The combined compiler and [VM](../../dsig-v2/crates/dsig-sheetpan/src/vm.rs)
probe on 15 December 2026 measured the following full parent programs.
Mul2 and Fma2 count operations, the other columns count lanes.

| Region | Mul2 | Dot2 | Dot2Pair | Eq2 | Xor7 | Fma2 |
|---|---:|---:|---:|---:|---:|---:|
| Capacity | 17,354 | 4,864 | 1,536 | 384 | 640 | 5,068 |
| hol_memo | 16,883 | 4,863 | 1,393 | 287 | 640 | 4,689 |
| check_bind_iota | 17,014 | 4,862 | 1,374 | 287 | 640 | 4,764 |
| chacha_block | 15,658 | 4,863 | 1,408 | 287 | 640 | 4,094 |

The unit test `irregular_wiring_matches_direct_terminal_query` compares
the executed VM slot with a term-by-term sum at three extension-field
points. It covers mixed sides, duplicate terms, nested sets, all 32
rotation offsets and the wraparound from a shifted zero rotation. A
separate local probe forced this lowering on all 38 unpadded regions in
the three books, using 11 row bits and 12 word bits. All three points
per region matched direct evaluation with `ShiftOp::src_bit`.

Reproduce the registration check with the built census example from
[the proof log](proof-log.md).

```sh
DSIG_THREADS=2 target/debug/examples/endpoint_census \
  panzk/crates/panzk-zkvm/artifacts/zolean/{zklean,zkhol}_semvm.sembook \
  panzk/crates/panzk-zkvm/artifacts/sem_vm/chacha20_block.sembook
```
