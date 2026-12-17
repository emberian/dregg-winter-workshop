# One OuterLab proof for a batch of Ring71 openings

For one prover holding all 64 witnesses, **52,052 bytes** buys a proof
with the same per-row projection checks as the [sequential
experiment](lattice-cross-terms.md). Of its predecessor's 121,056 JL
bytes, 102,528 were three 534-byte ring elements per row. The projections
themselves took 18,528. OuterLab already has three ring elements for
its first JL check and a hook for extra linear functionals.

The [Rust example](../../dsig-v2/crates/dsig-lattice-pcs/examples/norm_batch.rs)
uses the same random lanes, 16-ring witnesses, Ajtai commitments and
Standard128 sizing as the sequential fixture. It changes the OuterLab plan,
CRS and transcript. Reproduce from the workspace root with

```sh
DSIG_THREADS=3 cargo run --offline --locked --profile test -j2 -p dsig-lattice-pcs --example norm_batch
```

| Proof body | K = 16 | K = 64 | K = 64 prove / decode and verify |
| --- | ---: | ---: | ---: |
| Sequential MPF1 | 49,178 B | 166,793 B | 35.09 / 7.27 ms |
| Concatenated, one 256-row projection per witness | 19,664 B | 52,052 B | 105.91 / 44.05 ms |
| Concatenated, two independent projections per witness | 23,850 B | 68,425 B | 129.74 / 44.79 ms |
| Concatenated, aggregate bound only | 15,574 B | 35,494 B | 83.56 / 42.18 ms |

At K = 64 the one-projection body is a four-byte length, 16,507 bytes of
Golomb-Rice projections and 35,541 bytes of OuterLab. Statements, public
commitments and setup are external. Timings are single native runs on a
shared machine except for the earlier sequential medians. The larger
witness makes this a bandwidth tradeoff. The aggregate-only row allows
one witness to consume the entire squared norm budget K B².

## What can share randomness

Concatenate the witnesses. Bind the ordered statements and CRS, then
commit the entire vector with `commit_round0` before sampling projections.
Share a ternary matrix Π across witnesses. Check each 256-entry block of
each message pᵢ against 256 B² in integers. After absorbing all messages
and OuterLab's own projection, add to each ordinary trace equation via
`ExtraTrace` the scalar check

    Σᵢ rᵢ ⟨β, Π wᵢ − pᵢ⟩ = 0.

Use independent fresh r and β for each of the three copies. Computing
Πᵀβ once per copy suffices. For fixed lifts and messages, a nonzero
error matrix E has Eβ = 0 with probability at most 1/p over the base
field. Otherwise a random r hits any specified scalar with probability
1/p, including the offset from the ordinary trace. The three checks
therefore cost at most (2/p)³ in interactive error. A common row weight
would miss opposite errors. The example regenerates proofs after adding
+1 and −1 to the same projection coordinate in two rows, and separately
to two right sides. Both fail, as do truncation and commitment changes.

After absorbing the trace carriers, independently weight every Ajtai
equation, every public lane and all three carrier equations over
GF(p⁷⁰). One false fixed ring equation survives with probability at most
p⁻⁷⁰. Feed the resulting linear claim to `prove_after_round0_jl`. This
removes the entire outer sequence of mixed terms.

## Norm and security limits

[PikkuFold, Theorem 2 and Table 1](https://eprint.iacr.org/2026/1809)
certifies a squared lower-tail factor **27.37** for 256 rows, with
threshold θ ≤ p/126. Thus the check at 256 B² supports θ =
16 B / √27.37 for a fixed centered witness, with failure at most 2⁻¹²⁸.
Choose one offending row before sampling Π. All rows must pass, so sharing
Π needs no union over rows for this event. Two independent blocks square
this term. The paper's 128-bit upper-tail factor is 343.2, so the same
theorem does not guarantee that completeness error at the 256 cutoff.

**Why the constant matters.** The existing `jl_proven_sq` uses 30. For
B² = 17,920 the vector (391, 7, 0, …) has squared norm 152,930, above
⌈256 B² / 30⌉ = 152,918. Let N count nonzero entries in the first column
of an ideal iid projection and Z be the inner product of the first two
columns. N is Binomial(256, ½). Conditional on N = n, Z + n is
Binomial(2n, ½) since a ternary entry is the average of two signs.
The squared image norm is at most 391² N + 7² · 256 + 2 · 391 · 7 Z.
Both (N = 29, Z ≤ 0) and (N = 30, Z ≤ −3) pass. Together they have
probability at least

    [C(256,29)/2 + C(256,30) Σⱼ₌₀²⁷ C(60,j)/2⁶⁰] / 2²⁵⁶
      > 1.087 · 2⁻¹²⁸.

This rules out that one-block tail bound at factor 30. To keep the
256/30 extraction ratio using the cited theorem, a cutoff of 233 B²
works since 233/27.37 < 256/30. Recheck completeness under that cutoff,
or resize the OuterLab lift and rank budgets for 256/27.37. Measurements
retain the original 256 B² threshold and planner. The example measures
a non-hiding proof and checks algebra on fixed lifts. Knowledge extraction,
Fiat–Shamir security and a complete parameter analysis remain open.

## An honest row at the boundary

**Neither 256 B² nor 233 B² gives a uniform 128-bit completeness
bound for this projection check in the ideal iid ternary model.** Take
one row with all 16 × 70 coefficients equal to 4. Its squared norm is
exactly B² = 17,920 and each coefficient lies in the example's allowed
range. A single projected block rejects this fixed row with probability
greater than 2⁻¹⁰⁷ at 256 B² and greater than 2⁻⁸⁴ at 233 B². Checking
more blocks and requiring all of them to pass cannot decrease rejection.
These are lower bounds for a particular input. They do not estimate
average rejection under the example's random witness generator or the
behavior of a concrete hash.

[NormBatchBound.lean](../../dsig-v2/lean/Dsig/Crypto/NormBatchBound.lean)
evaluates these bounds exactly with `#guard` (from `dsig-v2/lean` run
`lake env lean Dsig/Crypto/NormBatchBound.lean`). It also reproduces the
factor-30 counterexample above. The rejection calculation uses no samples.

One projected coordinate equals 4X where X has law Binomial(2240, ½)
minus 1120. Restrict to |X| ≤ 168 in every coordinate and let
J = ⌊X² / 64⌋. For S the sum of the 256 J values, the projected norm
squared is at least 1024 S. Thus S > L = ⌊cutoff × 17,920 / 1024⌋
suffices to reject.

On this restricted support use the auxiliary law Q(x) = P(x)tᴶ / Z,
where P is the original probability and Z sums the retained terms.
Under independent Q draws compute the exact mean μ and variance v of S.
For L < μ < U, two one-sided Chebyshev bounds give

    Q(L < S < U) ≥ 1 − v / (v + (μ−L)²) − v / (v + (U−μ)²).

On that event P/Q for the entire block is Z²⁵⁶ / tˢ ≥ Z²⁵⁶ / tᵁ.
Using (t,L,U) = (32/31,4480,5393) and (35/34,4077,4937) respectively
gives the strict bounds above by integer cross multiplication.

A candidate replacement must budget honest rejection separately from
extraction. If the protocol permits retrying, specify how commitments
and challenges are refreshed and how multiple attempts enter the
security analysis. This calculation changes no verifier parameters.
