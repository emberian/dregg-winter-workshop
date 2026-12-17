# What to do with private column scales

[Hidden scale experiment](../../../scripts/epoch27/private_scales.py) · [27B numerical bounds](scale-absorption.md) · [Logarithmic opening](log-opening.md) · [Proof of a rounded decision](consumer-bridge.md)

## Which observer is allowed to see what?

| Model and client | Where the scale belongs |
|---|---|
| Public checkpoint, private input | The buyer can derive the scale from the public model and cache it. In the [BSGS path](window.md) the buyer decrypts checked integer dots, applies both scales and runs the nonlinearities locally. |
| Private checkpoint, provider sees input | Keep scales, pre-rounding dots and intermediate outputs in the proof witness. The verifier receives the agreed decision. Authenticate the numerical conversion and release. |
| Private checkpoint and private input, client entitled to intermediate features | Specify those features explicitly as outputs. Even encrypted delivery reveals their values to the decrypting client. |
| Both private, client entitled only to the answer | Keep rescaling **and its consumers** inside the protected computation. A hidden-scale proof alone cannot hide intermediate reads that the protocol intentionally releases. See [one costed split](confidential-input.md). |

A column maximum describes magnitudes. It does not determine all the signs, zero positions or individual weights. For a closed model, publishing such statistics changes the observation contract even without unique reconstruction. Quantifying the effect on a learned model would require specifying a distribution over possible models and the other allowed observations. We did not measure that effect.

A hiding commitment can bind a private scale at registration. Fresh randomizers are needed in the subsequent proof transcripts. Committing to an unrelated random seed supplies no relation to the model. The verifier needs a proof connecting the pinned row, the scale and the actual operation. Publishing the scale elsewhere defeats any hiding guarantee for that value.

## Move the multiplication to registration

Suppose scores use a common fixed denominator and a private positive scale s per row. In the [Ristretto experiment](weight-openings.md) write

    C = ⟨G,w⟩ + bH          S = sU + rH
    E = ⟨G,sw⟩ + b′H       E = sC + (b′−sb)H.

C and S must be independently enrolled. E is a commitment to the **effective row** with a fresh independent blind. The provider proves knowledge of the same s in S and E. For fresh uniform a,d,f announce A = aU + dH and B = aC + fH. After a common challenge c binding every ordered row and announcement, respond with

    z = a + cs,   u = d + cr,   v = f + c(b′−sb).

The verifier checks zU + uH = A + cS and zC + vH = B + cE. Two accepting replies to distinct challenges on the same announcements yield the common s and both openings by subtraction. A separate aggregate range argument checks both s−1 and 255−s as unsigned 32-bit integers, fixing 1 ≤ s ≤ 255. This uses the [standard hiding commitment distinction](https://crypto.stanford.edu/cs355/20sp/lec3.pdf) between a value and its randomized encoding. A complete argument for the composed hash challenges and adaptive use remains open.

Later inputs can use E directly. No per-request scale multiplication or scale opening is necessary in this arithmetic. The client checks a [hidden logarithmic evaluation](log-opening.md) against the ordered effective commitments. The [range consumer](consumer-bridge.md) proves the first maximum after flooring by 256 on those same hidden values. We assume that original signed trits and input bounds were established independently. The consumer also checks the signed score range. All three commitments and row order belong to the release binding.

## Control and limits

Run `python3 -B scripts/epoch27/private_scales.py` with the consumer's Rust helper and libsodium. This example uses a public input and three synthetic trit rows at two widths. Raw dots (300,200,100) would choose 0. Scales (1,3,7) give products (300,600,700) whose maximum is 2. Flooring the products by 256 gives (1,2,2), so the correct first maximum is 1. The numerical values here are public test fixtures. The verifier code uses commitments and proofs. Reordering scale, row or effective commitments and changing the decision failed. Each repeated evaluation used fresh points.

| Input width | One-time link proof | Per-request proof | Median prove | Median verify |
|---:|---:|---:|---:|---:|
| 8 | 1,280 B | 1,216 B | 39 ms | 13 ms |
| 5,120 | 1,280 B | 1,856 B | 1.395 s | 0.512 s |

Three repetitions per width on an M2 Max including subprocess startup. Timings exclude initial build. The totals exclude the public statement and commitments. Registration of the three rows at width 5,120 including the link check took 1.118 s. The code is a variable-time research control.

This proves a small integer decision relation. The [public Bonsai scale audit](scale-absorption.md) checks a different numerical contract. Its original binary64 rounding order matters. One common integer denominator exceeded the centered 61-bit range on 239 actual projections. Retain the scale representation and rounding correction privately where needed. The current encrypted dot budget does not permit simply multiplying the encrypted model coefficients by those fixed-point scales.
