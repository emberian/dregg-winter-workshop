# What answer does the consumer actually need?

## Spend a funded pot without materializing change

The [SemVM payment book](semvm-cuts.md) takes 100 through 82 to 58.
Suppose Alice signs a single atomic distribution. Its releases are 17 and
23 plus two unit fees. Bob never receives, relies on or can independently
redeem the intermediate 82.

We can verify all the arithmetic of that sequence with one equality over
nonnegative integers. For every split into payments already made and
payments still to come,

    funded = sum(paid) + sum(pending) + change
    funded − sum(paid) = sum(pending) + change.

Thus even the intermediate balances that the verifier never sees are
between zero and the original funded amount. The [Lean proof](../../dsig-v2/lean/Dsig/Spine/PrivateDisbursement.lean)
shows equivalence to the stepwise debit semantics, including the check
before every subtraction. It also checks counterexamples for wraparound
and borrowing against future funding.

Inside such an interval, represent the owner's temporary change by wires.
At its boundary authenticate every consumed note and nullifier, enforce
the asset and authority, and create recoverable commitments for every
surviving output. Range-check the releases, fees and final change. Sum
without wraparound, e.g. nine u128 terms require up to 132 bits.
A merge at entry can require a wider pot than one note. A new credit,
different lock, separately signed instruction depending on an intermediate
balance, or independent exit right requires its own check. A value equality
alone cannot show that two merged notes were distinct.

**Next implementation.** Compare an atomic distribution with eight
ordinary sequential spends from one owner. Price the seven internal change
notes, all final recipient envelopes, public state writes, proving and
recovery. Use the same authorization and final effects. Keep a separate
benchmark for recipients who can spend before the sequence completes.
The Lean result covers arithmetic only. It does not change the vault.

## Move one multiplication to the recipient

For two fixed 128 × 16 ternary matrices U and V and a client-held input x,
suppose the result is a single score.

    (Ux)ᵀ(Vx) = xᵀ(UᵀV)x

Precompute A = UᵀV once. Its entries lie in [−128,128], outside the ternary
format. Write A as six balanced ternary digit planes. Stack their 96 rows
into one padded PTQ1 tile. The encrypted worker applies that tile. The
client verifies the direct sketch, decrypts, recombines the planes by
Horner's rule and takes the last dot product locally. No encrypted
multiplication is needed for this delivery contract.

[Encrypted example](../../dreggference/crates/dreggference-node/examples/quadratic_projection.rs)
using the insecure 128-wide test ring, integer scales, and two separate
sessions for the two strategies, each with one shared key upload.

| Path | Query and reply bytes | Key upload | Total | Score |
| --- | ---: | ---: | ---: | ---: |
| Two layer calls | 3,792 | 7,424 | 11,216 | −2,222 |
| Precomposed layer | 1,896 | 7,424 | 9,320 | −2,222 |

The test compares every returned component to plaintext arithmetic.
It omits model delivery, sketch preparation, signatures, framing and
payment. This is a comparison with two calls to the current API. A
shared-query implementation could do better on the baseline. If the
client knows a 16 × 16 A, local arithmetic is the obvious cheaper control.
For an outsourced service the client must trust or check A's derivation,
and may learn Ax. A public receipt for just the scalar needs to bind x
and the final dot product. An encrypted downstream layer may need a
different design. Reconsider the packing as soon as six times the input
width exceeds the saved output width.

## Change which products the code must carry

The [Cartesian screen](../../dreggference/scripts/hyperbolic_screen.py)
compares downward closed monomial sets of dimension 16,384 evaluated on
2,048 × 4,096 distinct grid coordinates at rate 1/512. Choose the 16,384
largest footprints (2048−i)(4096−j) for a hyperbolic set. For each
shape, take the Minkowski sum of its exponents to model the linear span
of all coordinatewise products. All exponents here stay below their axis
sizes. For a leading x degree i with leading coefficient of degree j in y,
at least 4096−j horizontal lines have at least 2048−i nonzero values.
A product vanishing on i columns and j rows attains the minimum because
the support is downward closed.

| Shape | Distance | Product dimension | Product distance |
| --- | ---: | ---: | ---: |
| 128 × 128 rectangle | 90.8905% | 65,025 | 82.1656% |
| Hyperbolic | 93.8495% | 65,088 | 87.7072% |
| Univariate Reed–Solomon reference | 99.8047% | 32,767 | 99.6094% |

These are exact code distances rounded for display. They say nothing by
themselves about proximity error, number of authenticated queries or
hiding. The hyperbolic shape wins against this rectangle but nearly
doubles its bounding box in each direction. It needs a reason to use the
grid, such as reusing a tensor already served by the network. Compare
authenticated bytes and encoding time at the same error before considering
a replacement for the payment PCS.

## Reproduce

```sh
(cd dsig-v2/lean && lake env lean -j2 -DwarningAsError=true Dsig/Spine/PrivateDisbursement.lean)
DSIG_THREADS=2 cargo run --offline --locked -j2 --profile test -p dreggference-node --example quadratic_projection
python3 -B dreggference/scripts/hyperbolic_screen.py
```
