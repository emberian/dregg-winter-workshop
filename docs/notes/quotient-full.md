# Full-width Quarter quotient on the original domain

The original 58 points fit a single GF320 quotient check in **4,423,561
gas** including unpacking tower words. The [direct loop](tower-wire.md)
cost 18,722,541 gas after coefficient preparation. The two benchmarks
start with different memory layouts and end with different outputs.
The loop computes all values, while the quotient checks supplied values
and needs **10,744 extra bytes** before framing against a proof omitting
those values. This includes 2,320 bytes for the 58 claimed values, 7,960
for 199 quotient coefficients and 464 for 58 untrusted GF64 weights.

Run these commands from the workshop root.

```sh
python3 -B dreggference/scripts/native_basis.py
python3 -B dreggference/scripts/quotient_full.py
```

The first cross-checks all 58 folded leaves and the low MLE against the
Quarter fixture. The [second](../../dreggference/scripts/quotient_full.py)
checks all nine coordinates per query and the Python quotient identity,
then runs a temporary offline Forge project with solc 0.8.30, via IR,
10,000 optimizer runs and Cancun. All six tests passed. The correct
fixture succeeds, and single changes to a claim, the degree-256
coefficient, the highest quotient coefficient or a weight fail. With
zero coefficients, claims and quotient, the main equation holds for
every weight. The sixth test accepts the correct weights and rejects a
changed weight in that case.

| Stage in the first successful call | Gas |
|---|---:|
| Spread 2,699 packed big-endian tower u64s from memory | 897,832 |
| Evaluate Y including all eight coordinate updates | 1,326,733 |
| Evaluate Q with 198 Horner steps | 976,047 |
| Check the interpolation and weight equations | 1,222,949 |
| **Arithmetic excluding spread** | **3,525,729** |
| **Total of timed stages** | **4,423,561** |

Each extension element uses five GF64 limbs. The kernel stores the low,
high and XOR planes of the [tower representation](tower-wire.md) and
reuses the degree-five product from the low MLE. Both original GF64
coordinates and all five limbs of each claim survive the basis change.
There is no projection. The [quotient recurrence](quotient-hint.md)
shares V times the supplied weight between the two equations, using
four full products and one GF64 scaling per point. The verifier compares
both independent planes of R against Y and of A against one.

For distinct derived points, bind all inputs including Q and weights
before sampling a uniform GF320 point z. A wrong weight gives a nonzero
weight residual of degree at most 57. With correct weights a wrong claim
gives a nonzero main residual of degree at most 256, witnessed at its
query point. Requiring both checks at the same z bounds conditional
arithmetic error by 256/2^320. The harness uses a fixed test point.

The timers exclude basis transport, transaction data, proof parsing,
transcript binding, deriving and validating distinct points and
normalizers, authentication, fiber folding and the separate low MLE.
The script supplies computed claims and the original domain constants.
Integration would need to bind claims to the opening and handle repeated
indices before computing weights. No production verifier or wire format
changes here.
