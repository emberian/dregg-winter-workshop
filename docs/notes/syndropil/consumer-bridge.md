# A private rounded winner from the same commitments

Run `python3 -B scripts/epoch27/consumer_bridge.py` with libsodium, Cargo
nightly and the [helper's](../../../scripts/epoch27/consumer_bridge.rs)
cached crates. The [Python driver](../../../scripts/epoch27/consumer_bridge.py)
uses [logarithmic openings](log-opening.md) to authenticate an ordered list
of signed dot products. The verifier learns the index of the first maximum
**after** flooring each score divided by 256. The scores, rounded values
and remainder stay in the prover. The public input x is shared by every
row. The provider sees x and the weights.

In the fixture the first three scores are −257, −256 and −1. The floors are
−2, −1 and −1. The correct index is 1, while taking the raw maximum gives 2.
The checks use synthetic eight-entry rows with entries bounded by 127.
A trusted release must authenticate the rows and bound the true integer
dots so that the signed lift is unique. A modular equation alone cannot
distinguish a physical dot d from d + P.

## What the decision verifier checks

Pin a request, ordered single-row releases and canonical public input x.
The combined `verify` checks the opening packet against them before using
its first n points Eᵢ. They commit to the scores in the same Ristretto
bases U and H as the range proof. The decision prover sends one extra
blinded quotient commitment Q and an aggregated 32-bit range proof.
The verifier derives every range commitment by point arithmetic. The
transcript binds the request context, complete opening packet, winner
index w and Q.

Let tᵢ = dᵢ + 2³¹ and q be the quotient in Q. The shift preserves floor
ordering because 256 divides it. Place every one of the following values
in [0,2³² − 1].

* Every tᵢ and q.
* r = t_w − 256q and 255 − r.
* 256q − 1 − tᵢ for each earlier i.
* 256q + 255 − tᵢ for each later i.

There are 2n + 2 entries, padded with public zeros to a power of two.
The ranges keep all these affine equalities far below the modulus in
absolute value. They force q to be the floor, exclude earlier ties and allow
later ties. The range statements on every shifted Eᵢ require the prover to
know openings of the very points used by the weight check, conditional on
the range argument's knowledge property and commitment binding. The joined
verifier can therefore request the shorter opening packet. The script also
runs the seven-row case with a standalone opening proof.

Omitting the quotient range breaks this calculation. The control sets
q = (2³¹ − 1) / 256 **in the field** and declares index 2. Its remainder
becomes zero. A real range proof for the other constraints passes the weak
check. The full verifier rejects. The test also pairs valid proofs under
changed scores, tries a changed score under the original transcript, and
checks job replay, row order, winner, truncation, invalid point and prover
rejection of a noncanonical scalar input. Rejecting d + P at that API
does not discharge the trusted integer bound.

## Cost of crossing

M2 Max medians after one warmup. The two 7-row runs used three and five
measured trials respectively. The 127-row run used three. Times include
the Rust subprocess and range generator construction on every invocation,
excluding the initial offline build. Bytes count both proofs including
the quotient point. They exclude the public index, request, x and release.

| Rows and opening | Opening B | Decision B | Total B | Open prove/verify ms | Decision prove/verify ms |
|---|---:|---:|---:|---:|---:|
| 7 standalone | 608 | 896 | 1,504 | 3.04 / 2.44 | 67.66 / 16.28 |
| 7 joined | 512 | 896 | 1,408 | 2.93 / 2.29 | 66.68 / 16.52 |
| 127 joined | 4,352 | 1,152 | 5,504 | 15.71 / 18.39 | 957.55 / 178.33 |

The 127-row clear reference took 0.115 ms and registration took 54.7 ms.
The decision proof dominates latency at this width. The construction
stays in one prime field. It does not implement a Slab conversion, hidden
input, full network, sampling law or release ceremony. The replay tests
exercise concrete transcript checks. No composition or zero-knowledge
theorem for the joined Fiat–Shamir protocols follows.
