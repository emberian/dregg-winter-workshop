# Opening a committed frequency signal

[Run the check](../../../scripts/epoch27/syndropil/moment_opening.py) with
`python3 -B scripts/epoch27/syndropil/moment_opening.py`. It uses the
[measured cache experiment](frequency-live.md), the [sparse decoder](../trajectory-locator.md)
and the [logarithmic opening](log-opening.md). It assumes an independent
party has already fixed a commitment to 1,024 canonical M31 values in a
known order and bound it to the job. It does not prove how the values
were computed. A provider free to register an all-zero vector could
certify that vector just as easily.

The recorded one-layer case has exactly 30,720 differing words across
six rows of width 5,120. Hence each count is exactly 5,120. The positions
are 602 through 607 under the index t + 16ℓ. For the dense control only
the binary row indicators are known. Both clean histories use zeros.
We did not recover or substitute the original random projection amplitudes.

## Two different claims

* **Open the measurements.** Send twelve integer inner products, each
  nine bytes, using canonical M31 representatives. Once they are fixed,
  draw a fresh 32-byte verifier nonce, derive a field point and request
  the corresponding extra evaluation. Bind all thirteen lifts into
  one random linear combination over the Ristretto scalar field. Each
  integer inner product is at most 1,024 × (2³¹−2)², so the lift fits
  without wrap. Check the claimed scalar against the committed endpoint
  of the logarithmic opening. Checking the opening alone would miss an
  unrelated claimed scalar. Decode in M31, and compare both the extra
  value and the integer lifts to the sparse explanation. For a fixed
  different vector the field polynomial has at most 1,023 roots, conditional
  on a uniform independent point. Hashing a nonce and the grouped
  cryptographic proof have their own assumptions.
* **Open the entire sparse vector.** Send twelve four-byte moments.
  The verifier decodes a candidate and subtracts its commitment from
  the original. Prove knowledge of the remaining blinding scalar with
  a Schnorr equation. This is a direct commitment opening to the entire
  decoded vector under the binding assumption. It cannot authenticate
  a summary of a dense signal. If every value will be revealed anyway,
  an explicit sparse list is a simpler comparator. Six pairs of two-byte
  indices and four-byte values plus the same proof would take 100 bytes.

Both routes disclose the recovered locations and values. The first also
discloses unreduced lifts. Neither is a private-weight proof. The 19-entry
control shares all 12 reduced moments with the six-entry example. Both
checks rejected the alternative explanation. The clean histories decoded
to empty. The dense control and the four-location budget did not produce
a sparse answer.

| Local test, median of nine warm trials | Communication | Prover | Verifier |
|---|---:|---:|---:|
| Thirteen lifts and grouped opening | 108 + 32 + 905 B | 118.32 ms¹ | 83.92 ms |
| Exact sparse opening | 112 B | 2.05 ms | 3.12 ms |

¹ The first timing includes the local exchange through the reply, including
nonce generation. The common 32-byte commitment took 16.37 ms to construct.
Neither time includes remote communication or computing the residuals.
The earlier 27B local replay cost about four seconds. Authentication of
the link from that computation to the commitment is the outstanding step.
