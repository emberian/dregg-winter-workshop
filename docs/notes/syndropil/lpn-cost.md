# Does dense LPN save buyer CPU time?

**Keep direct batched preparation for this CPU.** The [d = 512 proposal](mask-preparation.md) reduces algebraic operations to 30.75% of direct preparation. On real public weights, the measured LPN implementation took **1.67–1.86×** as long as batched direct preparation across ten paired trials. The sparse part alone cost about as much as the complete batched direct path. There is no amortization point for the extra hint setup at these rates.

## What ran

The [benchmark](../../../scripts/epoch27/lpn_cost.rs) reads actual PTQ1_0 weights in two separate runs, covering projections 0–15 and 240–255. Each run holds one four-layer period in RAM, including both weight layouts for the comparison. Each period contains the five shapes in their exact full-trunk proportions. Each trial makes five passes in order with 5, 1, 1, 1 and 1 fresh rows. Multiply the measured period by 16 for the **projected 256-matrix times** below. Each median is over five trials per period, with ratios paired within each trial.

| Period | Direct batched, s | Direct stock, s | LPN, s | LPN / batched | LPN mask, s | hH, s | eW, s |
|---|---:|---:|---:|---:|---:|---:|---:|
| First | 3.769 | 4.589 | 6.739 | 1.734 | 1.115 | 1.506 | 3.987 |
| Last | 3.144 | 3.741 | 5.346 | 1.717 | 0.967 | 1.170 | 3.210 |

* Both direct totals include fresh OS seeds and [stock expansion](../../../scripts/epoch27/stock.rs). The [batched scan](../../../scripts/epoch27/scan_fast.rs) shares the prefill read across rows. The original single-row stock kernel runs immediately after it on the same pads, so it can benefit from warm weights. Both must agree exactly.
* The LPN mask includes fresh OS seeds, XOF, exact-weight sampling without replacement, sorting and hA + e. The two dense multiplies reuse each 256-column tile across the prefill rows. Sparse eW reads selected rows from local 64-column tiles of two trit planes with shared group scales, interleaves groups of four selected rows and uses AVX-512 VNNI. The support-dependent accesses must remain private. This benchmark supplies no side-channel protection.
* Direct and LPN change order across projections and trials. After both timings, every LPN correction must equal the packed direct product on the LPN pad. All 1,440 rows matched. The independent [probe check](../../../scripts/epoch27/stock.rs) accepted all 16,384 setup rows and rejected one changed hint per matrix, 32 in total.
* The Rust [three-custodian path](../../../hfhss/crates/dark-pouw/src/lpn_mask.rs) has an assertion in `LpnCustodian::offline` requiring t < 2,048. Its d = 512 profile needs t = 3,321 at k = 17,408. This separate one-buyer experiment shares the profile and generator. Its digit accumulators fit signed 32 bits even at dense support since 17,408 × 255 × 127 < 2³⁰.

Public H generation by batched scan projects to 131.65 / 154.20 s once and four-probe validation to 3.52 / 4.18 s per buyer, first / last period. Those figures exclude reading and packing W, building probes, expanding A, retiling and transporting H. H adds 7.99 GB to the 6.27 GB packed W and 58.72 MB expanded A. The full tables were never written to disk.

The host was shared and timings varied. The paired ratios are more informative than absolute seconds. The sample cycles through fewer weights than the full model and the two arms have different cache behavior. No remote scan, transcript, networking or nonlinear computation was timed. A buyer could overlap hH and eW with a provider reply, or prepare rows offline with either method. These results concern total buyer preparation time in isolation from the provider. They do not measure interactive latency or rule out a faster gather kernel.

## Reproduce

Use the release libraries from [build](../../../scripts/epoch27/build), the driver index and matching 27B GGUF. The run used rustc 1.99.1 on a Ryzen AI 9 HX PRO 370 on persvati with five logical CPUs. Run from the repository root with `MODEL`, `INDEX` and private `OUT` paths set.

```sh
export SWARM_MEM_MAX=8G
lib=${CARGO_TARGET_DIR:-target}/release
swarm-build taskset -c 0-4 rustc +1.99.1 --edition=2021 -O \
  -C target-cpu=native -C overflow-checks=yes -L dependency="$lib/deps" \
  --extern dark_pouw="$lib/libdark_pouw.rlib" \
  --extern bonsai_model="$lib/libbonsai_model.rlib" \
  scripts/epoch27/lpn_cost.rs -o "$OUT/lpn_cost"
for base in 0 240; do
  swarm-build taskset -c 0-4 "$OUT/lpn_cost" "$MODEL" "$INDEX" "$base"
done
```

Each `setup` line ends in measured build and check seconds for one matrix. Each `trunk_seconds` line gives projected seconds for direct coins, batched scan, stock scan, LPN mask, hH and eW, in order. Sum within each trial before taking the median.
