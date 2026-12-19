# Sharing WHIR verification work inside one EVM call

On local Osaka Anvil the [Lean verifier](../../dreggference/lean/Dreggference/Evm/WhirKeccakVerifier.lean) saved **5.6–8.6% of receipt gas** on nine unchanged WHIR proofs. This prices an opening. The caller still has to check that the opened claims and commitment prove what its application needs. The fixture named “vault” exercises the opening alone here.

The fixed fee scenario used elsewhere in the workshop values the n16 Johnson128 hiding improvement at $0.22 per call and Qrom128 at $0.65. Both names identify fixture schedules. Their security assumptions and intended uses differ. No new proof profile or protocol is introduced.

| Opening | Proof B | Calldata B | Previous gas | New gas | Saved |
|---|---:|---:|---:|---:|---:|
| n16 Johnson106 | 37,208 | 37,348 | 2,249,696 | 2,123,615 | 5.60% |
| n16 Johnson128 | 47,448 | 47,588 | 2,784,887 | 2,616,214 | 6.06% |
| n16 Johnson106 hiding | 45,756 | 45,892 | 2,544,453 | 2,388,564 | 6.13% |
| n16 Johnson128 hiding | 57,260 | 57,412 | 3,136,076 | 2,926,112 | 6.70% |
| n16 Johnson106 hiding, vault fixture | 45,756 | 45,892 | 2,545,107 | 2,389,218 | 6.13% |
| n16 Qrom128 | 126,748 | 126,884 | 7,096,854 | 6,484,924 | 8.62% |
| n16 Unique80 | 222,496 | 222,628 | 14,924,843 | 13,635,111 | 8.64% |
| n20 Johnson106 | 64,560 | 64,708 | 3,598,112 | 3,310,472 | 7.99% |
| n20 Johnson128 | 80,944 | 81,092 | 4,424,642 | 4,047,723 | 8.52% |

Both verifier variants fit the code-size limit, at 23,716 and 24,031 runtime bytes. Both have peak stack depth 21. The table excludes deployment. Very large calldata can encounter transaction relay limits outside Anvil.

## What the representation buys

Each later fold level multiplies by the same extension-field challenge in every queried fiber. Prepare its 5-by-5 multiplication matrix once. Column j is the challenge multiplied by X^j modulo X^5 − X − 5. Pack two rows into each 256-bit word except the last row. Each fiber node then uses three five-term integer dot products instead of a new 25-product convolution. Each output lane stays below 21(p−1)² < 2^128, the same bound as the unpacked product.

A second reuse appears at the final shift check. Each term starts at a round boundary. A block of k challenges uses the polynomial

    B(Y) = product over i=0..k−1 of ((1−r_i) + (2r_i−1) Y^(2^i)).

Form it once after all rounds. Each coefficient a produces two children a−ar and ar−(a−ar) at the next variable, using one extension product. The resulting four or eight coefficients fit the existing packed base-point evaluator. For each term the evaluator returns B(y) and advances the point to y^(2^k), sharing the coefficients across all terms while preserving their individual points. The old round-zero tensor and query buffers are available for this table after the checks on the last opening.

The same emitter also checks four canonical limbs at once, uses a zero sentinel outside the live Merkle index prefix, unrolls the first fold dot by four and generates the compact power tables from window bases. The gas changes include all of these edits. Compiler refinement proves the relationship between the structured program and Jaune execution. Equivalence of the optimized polynomial evaluation to the mathematical verifier is supported by the identities and differential tests here. [`WhirTerminalSplit`](../../dreggference/lean/Dreggference/Evm/WhirTerminalSplit.lean) proves in Lean that models of the shared shift evaluation and of one factor per challenge give the same accumulator and point. That the emitted code computes these models is not proved. For the eight profiles in `Kat.profiles` a probe program runs the verifier's statements for the final sum on fixed terms of its own, out-of-domain and shift terms but no claim terms, and returns the sum after each term; a `#guard` compares these sums with the models. There is no additional end-to-end soundness theorem.

## Reproduce

`lake exe emit-evm-probes OUT` in `dreggference/lean` emits the standalone kernels as `WhirProbe` and `WhirShiftProbe`; the verifiers come from `emit-dreggfi-evm`. The Osaka driver deployed the existing artifact and the fresh candidate separately on loopback Osaka. It checked both verifier return values and opening digests on the same public fixtures, and checked 146 altered inputs against the candidate. It compared 378 prepared products, 63 boundary loads and 64 combinations of shift blocks against independent reference calculations. The previous measurements above used the original artifacts from the cost catalog.

The Lean proof and the comparison on fixed inputs need no Anvil:

```sh
cd dreggference/lean && lake build Dreggference.Evm.WhirTerminalSplit
```

The literature search used the [WHIR paper](https://eprint.iacr.org/2024/1586) and [hash-based PCS survey](https://eprint.iacr.org/2026/1367), both already in paperbin. The optimizations here are specific to this deployment's prime, tower and round schedule. [Batching openings across multiple claims](shared-openings.md) is a separate lever.
