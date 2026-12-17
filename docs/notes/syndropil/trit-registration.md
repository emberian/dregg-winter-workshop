# Certifying signed trits at private registration

Run [trit_registration.py](../../../scripts/epoch27/syndropil/trit_registration.py)
with `python3 -B scripts/epoch27/syndropil/trit_registration.py --large`.
It uses the same libsodium, offline Cargo and nightly setup as the
[readout comparison](private-readout-fold.md). Without the flag it runs
small enrollment, readout and rejection tests.

The [scale link](private-scales.md) assumes bounded raw weights. A provider
can instead certify those bounds once when enrolling the release.
For each entry Wᵢⱼ commit two bits b⁺ᵢⱼ,b⁻ᵢⱼ in a single vector, with

    Wᵢⱼ = b⁺ᵢⱼ − b⁻ᵢⱼ.

Both 0−0 and 1−1 denote zero. There is no need for a disjointness test.
The only other possible differences are 1 and −1. This is a statement about
the scalar-field entries of the registered operator, independent of how its
creator obtained them.

## What the receiver checks

1. Fix an ordered release digest over width, row count and the raw, scale
   and effective commitments. Recompute it from the received points and
   compare it to the selected release. Commit the complete bit vector,
   including the second vector used by the [bit argument](private-readout-fold.md#checking-the-bits-and-equality-together),
   before deriving any projection.
2. Hash the release and bit commitment under a separate trit domain.
   Draw independent vectors α for rows and r for columns. The
   [standalone hidden opening](log-opening.md) of the pinned raw rows
   checks one E for αᵀWr. Demand that this scalar equals the dot product of
   the bits with interleaved coefficients (+αᵢrⱼ,−αᵢrⱼ). Unused power-of-two
   slots get zero coefficients. The bit and equality checks bind the
   complete opening packet before the next challenges. For any fixed
   nonzero discrepancy matrix, the two independent uniform projections
   miss with probability at most 2/P. This estimate covers that step alone.
3. Check the proof that every effective commitment represents the same
   raw row times its committed scale in [1,255]. Both proofs name the
   same ordered raw rows. Cache the effective pin only for a release
   passing both checks. The readout verifier derives the public inputs
   from the prompt and prior IDs and checks the input and width bounds.
   With 5,120 columns, 5,120·511·255 = 667,161,600 < 2³¹.

A relying application still has to identify the release it wants.
Any provider can register a different valid trit model. This check
certifies the numerical domain without requiring an outside party to
inspect the private weights. It does not establish training provenance,
trit quantization from a source file, or a particular model's quality.
The adaptive Fiat–Shamir, joint hiding and variable-time caveats of the
underlying proof experiments apply here as well.

## Cost

For n rows of width d the new proof adds
32(13 + 2⌈log₂ d⌉ + 2⌈log₂(2nd)⌉) bytes once per release. Verification
uses twice the padded bit count in vector generator terms, in addition to
the raw-row evaluation. Both issuer and verifier do linear group work
in the number of coefficients. No full-model preprocessing measurement
is implied.

One local run on the comparison's three synthetic trit rows gave the
following results. The trit time excludes the initial commitments and
scale proof. Joint verification includes the trit and scale checks.
Sizes exclude the release points and digest.

| Width | Trit proof B | Scale proof B | Trit prove s | Joint verify s | Draws | Readout B |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 992 | 1,280 | 0.0344 | 0.0228 | 8 | 1,248 |
| 5,120 | 2,208 | 1,280 | 16.7404 | 5.8506 | 64 | 2,080 |

The larger enrollment costs **3,488 proof bytes once**, followed by
2,080 bytes for the 64-position readout. The regenerated decisions had
counts 22, 24 and 18 and matched a separate integer reference at every
position. The test builds two complete transcripts for a row with an
entry 2. One substitutes a legitimate bit pair for 1, the other represents
2 exactly with a non-bit. Both fail. A transcript using 1−1 for zero
passes. Changing width, root, row order or effective order, or truncating
either proof, also fails.
