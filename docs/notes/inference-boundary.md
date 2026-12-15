# Which part of an encrypted inference can be seeded?

[The stream session](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs#L3105-L3155)
already derives the public polynomials a from the CRS. Each
[uploaded row](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs#L2621-L2648)
sends only b, packed at 58 bits per residue. In the implementation's notation

    b_l = −a_l s + e_l + z^l τ₅(s).

Replacing b by a public seed would require a new scheme explaining how
the client-specific term and noise arise. A labeled-HE system could be
a separate service if the client performs the label-dependent finish.
It would need a new claim for a public, independently verifiable answer.
The [quadratic projection](../foundations/statement-experiments.md)
already demonstrates a client-side finish using the existing worker.

For [the public projection benchmark](../foundations/proof-design-map.md),
holding the correction HK fixed gives a 91,420 gas receipt. Supplying raw
K, context, input and response costs a modeled 9,540,230 calldata floor.
A verifier needs to bind K once per token and H once per layer. Test a
freshly challenged projection across both axes under those commitments.
Require agreement with the full 32,768-term check, then price authentication,
range and modular arithmetic separately. Include the cost of deriving H
from the published model and of establishing authorization of K.

The [Ring71 norm benchmark](../foundations/norm-batch.md) does not establish
that relation. The 7.27 ms verification was for 166,793 bytes. The 52,052 B
version took 44.05 ms. Neither is a receipt for StreamReinsPIRe. Use the
measured 128 × 16 fixture with a full correction as the integration test
before choosing a new commitment for encrypted inference.
