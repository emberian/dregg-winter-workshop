# Deposit description

**Title.** Proof-Authenticated Optimizing DAOs: Immutable specification floors, witness-computable upgrades, and self-funding cost ratchets
**Author.** Ember Arlynx (ORCID 0009-0002-3750-9516)
**Date.** 26 December 2026
**Licence.** CC BY 4.0

## Abstract

A contract that holds assets either keeps its verifier fixed, and with it its proving cost, or lets a key or a vote replace it. We present a contract whose verifier any party may replace by submitting a proof, and which pays from an escrow for the cost removed. Two natural admission conditions fail: refinement of a safety specification admits a verifier that accepts nothing, and equivalence of the accepted public relations admits a verifier whose witness only its author can compute, under no computational assumption. Admission therefore also requires liveness and a public, bounded program computing the holder's next witness. Any sequence of replacements then preserves the specification and the holder's exit, decreases a natural-number cost and hence terminates, and pays at most the reward rate times the cost removed, to the party named in the proved statement. Proofs are Lean 4 terms, checked in a circuit against an environment and a goal that the receiver hashes. All ten results are machine-checked in Lean 4. In a Rust implementation, an eight-part upgrade certificate of 7.52 MB is verified in 530 ms, and a holder who was offline during the upgrade migrates and withdraws in one 147 kB proof verified in 10.6 ms.

**DOI.** https://doi.org/10.5281/zenodo.25664476
