# Reusing a private matrix in Slab

[Executable](../../../scripts/epoch27/syndropil/registration.rs) · [Related column design](proof-systems.md#a-private-release-with-fresh-hidden-openings) · [Prime-field alternative](weight-openings.md)

A provider can keep encoded matrix columns private and prove a check on a sampled column inside Slab. **The verifier receives an authenticated list of salted hashes once.** Each new proof hashes only a freshly folded row and sampled columns inside the circuit. Forming the row still takes a dense pass over the weights. This tests a binary-field linear map. An integer matrix multiply needs additional arithmetic.

## Registration and request

Let W have h rows of n words in GF(2⁶⁴), with n a power of two. Use [ZODA's lch_encode_gf64](../../../dsig-v2/crates/dsig-binfield/src/zoda.rs) as the linear Reed–Solomon encoder E of length 4n. Apply it to each row, giving private columns cⱼ of height h. The provider keeps W, these columns and independent secret salts. Publish one digest per column, binding its index, salt and words in order. The entire ordered list can be cached under one authenticated digest. A Merkle variant would need paths.

For a specific release, a trusted publisher must recompute the list from the intended canonical matrix and authenticate it together with the graph, layout, padding, field, encoder, quantization, scale derivation, ranges and decision rules. Alternatively require a one-time proof of these computations from an independently pinned, hiding model commitment. Include derived operators such as a prescaled head and its exact relation to the source. Verify the registration before serving. A server-picked list lets the server choose the operator. A list of correctly hashed but arbitrary columns also voids the distance argument. The fixture trusts its own registration and fixes the format in code.

1. Fix the statement and the trace commitments that determine the evaluation query L,R. Compute u = LᵀW. Send a fresh salted hash of u. The fixture uses two fixed public vectors and claims the low bit of u·R.
2. Draw uniform column indices **after** binding the release, job, query, claim and u commitment. For an inference receipt, bind the full prior transcript including state, ordered inputs and outputs, decoding rule and all row commitments before sampling. The fixture hashes a fixed-width serialization into a BinTranscript and draws one four-bit index.
3. Prove knowledge in fresh Slab ZK of the preimages of the row hash and each selected column hash, enforcing E(u)ⱼ = Lᵀcⱼ. The circuit implements the public linear maps by applying each map to every single-bit basis input. SHA-256 consumes the very wires used in these maps. The same u wires drive the final output check. The verifier reconstructs the circuit and pins from public data. It receives no opening, column, evaluation or salt in clear beyond the stated output bit.

For fixed wrong u, linearity makes the difference the encoding of a nonzero row, which vanishes at most n−1 times. With q independent uniform samples with replacement the miss probability is at most ((n−1)/(4n))^q. For n=4 and q=1 that is 3/16. A malicious prover can try many salts offline until the hash picks a matching coordinate. **Do not rely on the fixture for soundness.** Even the q=64 bound below 2⁻¹²⁸ is per fixed attempt in the interactive experiment. Additional terms include grinding, earlier reduction errors, commitment binding and proof soundness. No Fiat–Shamir composition or adaptive multi-proof privacy theorem is claimed.

## What the code checks

Run from the repository root with the local crates and nightly Cargo.

```sh
DSIG_THREADS=2 CARGO_BUILD_JOBS=2 cargo +nightly -Zscript run --release --offline \
    --manifest-path scripts/epoch27/syndropil/registration.rs
```

The two jobs repeat the same query on one random 4 × 4 matrix. Only the provider and its operator see the matrix. Each job uses a fresh nonce, row salt and Slab coins. The private column salts persist. Reusing a column inside fresh proofs avoids publishing a stream of encoded symbols. Repeated answers themselves can leak the matrix. There is no input confidentiality, hidden release identity or protection against observable side channels.

The public release takes 512 bytes. The provider's matrix is 128 bytes, encoded columns 512 bytes and column salts 256 bytes before framing. Each request binds a 32-byte job, 64 bytes of query, the answer bit and a fresh 32-byte row digest. Fiat–Shamir adds no network round. The proof circuit hashes two 55-byte messages with distinct role indices. This tiny case saves no hash blocks against hashing the 128-byte matrix directly plus a salt and tag. The controls flip the job, an unselected registered digest and the output bit, and truncate the proof. A separate circuit check adds one to every folded coordinate, testing the equality even apart from the hashes.

One two-thread run set up the book in 1.09 ms. The jobs sampled columns 4 and 13. Both proofs verified and all control assertions passed. Timings are individual observations, including the first SHA circuit parse on the first job. The clear measurement covers a single bilinear evaluation, which is too short for a reliable throughput comparison.

| Job | Clear | Through witness build | Rows | Proof bytes | Prove | Verify including circuit rebuild |
|---|---:|---:|---:|---:|---:|---:|
| First | 208 ns | 15.35 ms | 46,657 | 76,408 | 61.78 ms | 15.57 ms |
| Second | 500 ns | 2.62 ms | 46,657 | 76,296 | 51.89 ms | 15.41 ms |

## Scale and interfaces

For h × n base words the encoded store is 32hn bytes. The online proof hashes 8hq column bytes and 8n folded bytes before framing. One example packing the [256 operators](weight-openings.md) as an opaque 65,536 × 65,536 word array fits 24,326,963,200 i8 coefficients with padding. It takes 128 GiB encoded, 8 MiB of public hashes and 4 MiB of column salts, with 32 MiB of column payload at q=64 and 512 KiB of folded payload. These are logical sizes for **one packed-word query**. They exclude circuit expansion, the trace, extra operators and arithmetic. Regenerating columns trades storage for another encoding pass. LCH extension to GF(2³²⁰) is available as lch_encode_ext. A folded extension row then occupies five times as many bytes.

* [Slab hidden arithmetic](../../../dsig-v2/crates/dsig-slab/src/hidden.rs) masks messages within a fresh proof. [PanZK XOR-AND](../../../panzk/crates/panzk-xorand/src/zk.rs) supplies the hidden circuit used here. For a hidden sumcheck consumer, constrain the full u·R against its terminal factor in the same proof, or require both proofs to open the same freshly salted scalar commitment. A shared transcript label alone gives no equality. The [blinded port](../../../dsig-v2/crates/dsig-slab/src/blinded_port.rs) can fit five limbs, but its supplied descriptors implement particular legs.
* A packed-word query does not recover arbitrary bit-plane evaluations by casting. Multiplication in characteristic two loses integer carries. For odd-field inference, use the same column check in that field or prove a conversion. [Slab Ext5Claim](../../../dsig-v2/crates/dsig-slab/src/ext5.rs) carries an explicit evaluation. [PIOP preprocessed columns](../../../dsig-v2/crates/dsig-piop/src/verifier.rs) are verifier-evaluable, and [blinded committed columns](../../../dsig-v2/crates/dsig-piop/src/zk.rs) check masking rank for a bounded set of points in one run. Neither API provides a reusable hidden inference factor.
* [Diamond §§1,5](https://eprint.iacr.org/2025/1015.pdf) distinguishes masking the initial evaluations, hiding the subsequent folds and extending to tiny-field commitments. The experiment keeps all sampled values inside fresh proofs. It uses only the ZODA encoder, never a transparent ZODA opening.

A meaningful next comparison would fix an integer dot and a rounded decision, authenticate the same bounded inputs in both branches, and measure direct hashing against enough private column checks to cover the full grinding budget. Include the cost of turning the final scalar into that decision and reject a valid proof paired with a different consumer's scalar. The present check establishes no 27B timing or full-network decision.
