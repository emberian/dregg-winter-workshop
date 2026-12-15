# Public PanZK arithmetic through the shared Plonky3 opening

The [extractor](../../dreggference/scripts/p3_panzk.py) starts with the proof lane's verified 1,887,320-byte two-goal zkHOL parent. The ordered goals from [fp_hol.rs](../../panzk/crates/panzk-zkvm/src/fp_hol.rs) are independently pinned to the same registered theory. The cold verifier checked both goals in order, the frontier and the SemVM proof. Its negative controls refuse reversed goals, a duplicated first goal and a changed theory. One cold run took 495 ms.

The experiment targets the **host public-matrix decider** in [check_public_claims](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs). The guest book supplies the [fixed-point verifier](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean) and [opening programs](../../panzk/lean/PanZk/Zkvm/FpPcs.lean). The products below come from evaluating public claims after the guest has run. Checking them alone cannot establish a theorem, a correct guest execution, a source commitment or a valid payment.

## Where the products come from

The [registry reader](../../dreggference/scripts/p3_panzk.rs) takes the actual flat matrix constants and digests of the twelve registered HOL leaf regions from a warm library. Point dimensions come from those systems. The [receipt codec](../../panzk/crates/panzk-zkvm/src/fixed_point_wire.rs) omits dimensions. The extractor recomputes both matrix identifiers from each region's digest using the original TurboSHAKE256 domain and checks the leaf identifier, budget, two steps, 22 sorted unique matrix records, source counts and proof length.

Eleven regions contribute a pair of folded claims, wiring and constants. Each claim has two sources. All eleven constant claims were evaluated independently by the extractor. For each point split off six bit coordinates, the row coordinates and two side coordinates. Construct the three equality tables. For each nonzero constant word in A, B or C, XOR the bit weights at its set positions, multiply by the side and row weights and sum. The resulting GF320 value must agree with the recorded claim. This follows [WordSystemConstOracle](../../dsig-v2/crates/dsig-slab/src/carried_public.rs) and [compute_const_sum_sides](../../dsig-v2/crates/dsig-slab/src/word_ops.rs) on a flat system. Separately changing a coordinate or target of the first constant claim failed this check.

The proof harness currently accommodates 8,192 products. We take nine complete checks in region order, leaving the two largest checks, hol_memo and hol_step, out of the opening. There is no claim for region 11 in this run.

| HOL region | Point length | Product triples |
|---|---:|---:|
| 0 hol_root | 17 | 1,603 |
| 1 merkle_climb | 14 | 260 |
| 2 merkle_open | 14 | 230 |
| 3 hol_build_tree | 16 | 922 |
| 4 hol_node | 17 | 1,736 |
| 5 hol_sort | 15 | 360 |
| 8 hol_eq_parts | 16 | 787 |
| 9 hol_env_entry | 16 | 677 |
| 10 hol_env_sort | 14 | 274 |
| **Total** | | **6,849** |

These are algebraic operations in the reference schedule. Multiplication by one occurs 2,401 times, including the flat block scale and equality expansion. The remaining 4,448 products have two nonunit operands. Neither count measures the instructions an optimizing compiler must execute.

## What can be checked again

* `rows.bin` contains 821,880 bytes. Each row contains A, B, A×B as three consecutive groups of five little-endian u64 limbs. The [wrapper](../../dreggference/scripts/p3_wrapper.rs) rechecks all products and uses sixteen limbs per row including one zero for alignment.
* `packet.bin` contains 6,896 bytes. It starts with `PANHOL01`, SHA-256 of the receipt, SHA-256 of the wrapper book and the original 288-byte receipt header. A little-endian u32 selected count precedes nine records. Each contains three little-endian u32 values for region ID, point length and product count, then the original matrix ID, source count, evaluation point and value. Re-extraction produced identical bytes.
* The GF320 rows entered the same product sumcheck used for wallet traces. One export used thirteen rounds, 936 bytes of messages and 360 bytes of terminal values. The Plonky3 Keccak64 WHIR opening was 68,842 bytes with a separate 33-byte commitment. Its **opening-only** data floor was 2,768,920 gas. The transcript absorbs the packet hash. Establishing that the committed operands were derived from the public packet, the registered book and the verified receipt still needs the host checks or another proof.

The measured parent SHA-256 was `76659ab727c99f072a77e735a67b0b6b9f9794f4860ce616521e25fcc33f3496`. The registered wrapper book SHA-256 was `3e57492f4fce767f9e4abc26fa72c9a8b18f4dd9b88418f4fa73df823ebb094c`.

## Local reproduction

Supply the proof lane's cold directory with `pair.fp` and `fp_with_leaf.sembook`, its matching warm test verifier and the library containing the registered HOL leaf. The example paths are local to the measured workshop. The only compilation here is a small reader linked against the existing library.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
work=$(mktemp -d)
hol=/tmp/dww-guest.wfehhcuC/hol
python3 -B dreggference/scripts/p3_panzk.py \
  --cold "$hol/recursive-guest-vjyip_v5/cold" --verifier "$hol/run" \
  --rlib target/debug/deps/libpanzk_zkvm-fe614aa241fb3ea6.rlib --out "$work/input"
P3_KERNEL=/tmp/dww-p3-evm/product-kernel P3_EXPORT="$work/panzk" \
  P3_PRODUCT_ROWS="$work/input/rows.bin" P3_PACKET="$work/input/packet.bin" \
  python3 -B dreggference/scripts/p3_wrapper.py
```
