# Recovering empty-side weights only when a live row needs them

15 December 2026. The [isolated Rust probe](prefix-weight-factor.rs) reconstructs the first stage of the binary prefix opening using the existing field and bit-map kernels. For four real openings it matched every first-stage message and challenge. On a larger arithmetic control with one of 64 rows active, generating weights late took 5.75 ms against 36.41 ms for dense weights. Eight scattered rows and 64 claims reversed the result. Keep both schedules available for evaluation. Production code is unchanged.

## The obligation

The [prover](../../dsig-v2/crates/dsig-binfield/src/pcs_prefix.rs#L900) builds every weight row up front, then [folds them all](../../dsig-v2/crates/dsig-binfield/src/pcs_prefix.rs#L1233). Empty data subtrees contribute no message until they meet a live subtree. At that merge the quadratic coefficient includes

    ⟨P₀ + P₁, W₀ + W₁⟩.

All additions here are XOR. Even when P₁ vanishes, W₁ is required. Retain every live data row, including every uniform hiding row. Derive the active pattern from public layout only. A zero-valued live row still counts as live.

## An exact recurrence

Take one evaluation claim. Absorb its combining coefficient ηⁱ, its column monomial and the equality factors on the unconsumed high row bits into a field element u. The [binary map φ](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L1506) takes binary basis vector j to αʲ. Define T₀ = φ. Suppose k low row bits have already been folded and Tₖ is binary-linear. At the next bit the children have weights Tₖ((1 + zₖ)u) and Tₖ(zₖu). On the actual challenge rₖ the parent has weight

    (1 + rₖ) Tₖ((1 + zₖ)u) + rₖ Tₖ(zₖu)
    = (1 + rₖ) Tₖ(u) + Tₖ(zₖu)
    = Tₖ₊₁(u).

Multiplication by a fixed field element is binary-linear, so this closes by induction. There is no division. Nothing pulls a field scalar through φ. Claim points can differ because each claim keeps its own map. Their contributions combine by XOR. The update needs the previous map on 320 inputs zₖ eⱼ, obtained by multiplying the seed successively by X within each limb and Y between limbs. [WordBitMap](../../dsig-v2/crates/dsig-binfield/src/poly.rs#L41) evaluates eight inputs at a time.

Keep the sparse word claim outside φ. For a missing subtree at level k, select terms whose row index shifted right k bits matches the subtree. Scale each by the equality factor on its low k bits at the previous challenges. Take the existing [column Möbius transpose](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L1774) on the resulting terms. This is valid because that transpose uses only sums, and it also handles duplicates and terms on empty rows. The probe scans a short list. Large lists should be indexed by row range and costed for the union of their active column bits.

Before each round build missing siblings of live subtrees. For raw leaves use the original φ on the combined claims. For later missing siblings, advance the maps through the already sampled challenges and apply each map to its own column expansion. Fold the resulting live pairs ordinarily. Two empty children stay absent. With Aₖ₊₁ live parents at a level, this loop retains at most 3 Aₖ₊₁ weight rows across inputs and outputs. Scratch space, the per-claim maps and the data rows are additional.

## Checks

The harness uses the warm library's `commit_prefix`, `open_prefix_with_words`, `commit_prefix_hiding`, `open_prefix_hiding` and `verify_prefix_with_words`. It reconstructs the statement and lane transcript, compares η and α, then compares every (c₀,c₂) and rₖ with the existing opening. All 21 rounds across four fixtures matched.

* Qrom128 transparent 32 × 512 with 1 and 7 live rows, three evaluation claims and a word claim with repeated indices and an index on a dead row.
* Classical128 hiding 32 × 512 with 10 data rows, 16 uniform rows and one evaluation.
* Classical128 hiding 64 × 1,024 with one data row, 16 uniform rows and one evaluation. This explicit six-bit initial fold checks that at least one deferred internal sibling was regenerated. The uniform rows count as live in both hiding controls. Deterministic public fixture randomness exercises the shape and rank check only. It gives no privacy.

The dense control and late implementation also agree on the complete final data and weight vectors. Replacing the messages with those computed by naively dropping empty-side weights made the native verifier refuse all four openings. A separate check expands the recurrence explicitly with zero, one and generic field coordinates. The native prover still constructs the full proof. Production integration should substitute the late loop and compare the complete serialized proof, verifier state and peak memory through all later stages.

## Measurements

Intel Core i9-12900 on hbox. Both schedules use the same single-thread outer loop, SIMD building blocks, extension-valued data and four word terms. The comparison includes weight generation, map construction, sumcheck messages, transcript and folds. It excludes setup of the input coefficients and monomial tables, commitment, hashing of leaves and subsequent stages. The shipping code parallelizes rows and starts with base-field data. These are paired implementation controls, not whole-prover timings.

| 64 rows × 8,192 columns, two claims | Dense ms | Late ms | Late peak weight rows | Late weight payload MiB |
|---|---:|---:|---:|---:|
| 1 live | 36.413 | 5.749 | 3 | 0.9375 |
| 8 contiguous | 37.640 | 8.746 | 12 | 3.75 |
| 8 every eighth row | 43.380 | 27.241 | 24 | 7.50 |
| 36 contiguous | 45.310 | 31.797 | 54 | 16.875 |
| 45 contiguous | 47.591 | 39.381 | 69 | 21.5625 |
| 64 live | 52.084 | 52.282 | 96 | 30 |

Medians of three timed runs after a warm-up, alternating order. Dense peak weight payload was 30 MiB throughout. The claim-count sweep at the same width and eight scattered rows took 67.774 versus 62.416 ms for eight claims, 158.738 versus 192.662 ms for 32 claims, and 268.926 versus 353.373 ms for 64 claims, dense first. With one live row even 64 claims improved from 270.804 to 104.909 ms. The late map incurs one application per claim for each regenerated internal sibling. Dense leaves combine claims before applying φ once. Choose using the number of such siblings, column width, map footprint and claim count. For wide batches compare caching the smaller empty subtrees with regenerating the larger ones.

Fresh-process peak resident memory from Linux `/usr/bin/time`, one run per mode with 64 rows of 65,536 columns, two claims, contiguous live rows and no retained reference. The final field scalar matched in each pair.

| Live rows | Dense KiB | Late KiB |
|---:|---:|---:|
| 1 | 256,080 | 20,948 |
| 8 | 281,932 | 66,828 |
| 36 | 389,380 | 282,120 |
| 45 | 425,032 | 358,936 |
| 64 | 497,040 | 497,092 |

## Reproduce

Set `BINFIELD` to a matching warm `libdsig_binfield-*.rlib`. The measured artifact was `libdsig_binfield-b34e7cd74839be74.rlib`, Rust 1.99.1. The hbox source copies for pcs, pcs_prefix, ext and poly matched the workshop by SHA-256.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
out=$(mktemp -d)
rustc +1.99.1 --edition 2021 -C codegen-units=1 -C opt-level=3 \
  -L "dependency=$(dirname "$BINFIELD")" --extern "dsig_binfield=$BINFIELD" \
  docs/notes/prefix-weight-factor.rs -o "$out/probe"
"$out/probe"
"$out/probe" --sweep
for n in 1 8 36 45 64; do
  for mode in dense late; do
    /usr/bin/time -f '%M KiB' "$out/probe" --rss "$mode" "$n"
  done
done
```
