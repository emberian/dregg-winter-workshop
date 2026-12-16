# Can two bounds and one final norm certify a hidden trajectory?

[Runnable circuit and controls](../../panzk/crates/panzk-voleith/examples/sealed_decision/lossless.rs) · [Shared release circuit](../../panzk/crates/panzk-voleith/examples/sealed_decision.rs) · [Earlier trajectory](trajectory-sealed.md)

Yes for this signed Walsh machine. A PanZK VOLE receipt checks 32 steps against one salted release hash. Each successor is an unsigned private witness. Two inequalities per coordinate and one endpoint norm equality force every witness to be exact. On this XOR-AND backend, implementing the absolute value directly is cheaper by 1,596 rows and 7,904 proof bytes.

## Statement and invariant

The public input consists of four three-bit amplitudes, a 32-byte job ID and an authenticated SHA-256 release pin. The only public inference outputs are 32 two-bit winning indices. The release uses the [original tagged encoding](sealed-decision.md) and a fresh 16-byte salt. This graph requires all 128 trits to be signs, and uses four per step in order. The same wires supply the hash and the sign choices. Model identity requires the pin **and** the verifier's choice of graph.

Write Hᵢⱼ = (−1) raised to the parity of the bitwise AND of i and j, with zero-based indices. Step t applies the four private signs Dₜ and computes s = H Dₜ x. For each coordinate the graph requires an even sᵢ and checks both 2yᵢ + sᵢ ≥ 0 and 2yᵢ − sᵢ ≥ 0. The claimant supplies y as four private four-bit integers. The graph computes the lowest index attaining the maximum of y, exposes that index, and rotates y left by that many places to obtain the next x. The final y must have the initial squared norm.

Since HᵀH = 4I, the vector z = s/2 has the squared norm of x. Each summand yᵢ² − zᵢ² is nonnegative. Rotations preserve the sum of squares, so these differences telescope across the entire run to zero. Every difference vanishes, forcing yᵢ = |zᵢ|. No absolute-value branch for z is needed in this graph. Sign application and winner-controlled routing still require private operations.

For honest inputs with even total, every signed Walsh sum is even. The coordinates of z sum to twice the first signed input. Absolute value preserves parity and rotation preserves the total. Thus every honest step has an exact integer half. Initial squared norm is at most 196, so honest amplitudes are at most 14. For **arbitrary** four-bit witnesses, the signed Walsh intermediates lie in [−60,60] and both slacks in [−60,90]. Signed widths seven and eight suffice respectively. Squares are at most 225 and the sum at most 900, fitting ten unsigned bits. These bounds hold before using the endpoint equality.

## What breaks when a check disappears

The proof run starts at (1,3,5,7), with squared norm 84. Every honest final state has a strictly smaller coordinate than its maximum because 84 cannot equal four times an integer square. The controls each change the last winner and issue a genuine proof for the weakened graph.

* Without endpoint equality, raise one losing final amplitude to 15. Both one-sided bounds continue to hold.
* Without the inequalities, exchange the winning coordinate with a strictly smaller one. This preserves the exact endpoint norm.

The complete verifier rejects both receipts. More importantly, giving the same altered witnesses and changed answers to the complete prover yields `VoleError::Witness` in both cases. Thus the controls exercise the constraint failure independently of a change in the circuit digest. Changed start, release pin, job and final winner also fail verification. The two correct graphs agree with a separate integer matrix implementation on 64 cases covering all 16 repeated sign patterns, zeros, ties, maximum initial norm and asymmetric starts. Both reject an odd initial total and a zero trit.

## Cost for all 32 decisions

One measured run on Apple M2 Max, rustc 1.99.1, two workers, `Params::qrom_f()`. Times are illustrative single samples. Rows, committed bits and proof lengths depend on the graph and profile. The proof timer covers issuance and serialization after witness and shape preparation. Verification includes shape construction and decoding. Bytes exclude the public statement.

| Circuit | Rows | Committed bits | Proof bytes | Prove ms | Verify ms |
|---|---:|---:|---:|---:|---:|
| Bounds and endpoint | 30,620 | 30,471 | 143,099 | 158.58 | 149.79 |
| Direct absolute value | 29,024 | 28,679 | 135,195 | 144.76 | 145.69 |
| Endpoint omitted | 30,176 | 30,087 | 141,771 | 150.48 | 148.19 |
| Bounds omitted | 28,572 | 28,679 | 135,195 | 140.16 | 138.91 |

The 128 pairs of inequalities cost 2,048 rows and the endpoint comparison costs 444. The direct graph computes each magnitude by conditional two's-complement negation and checks its width, costing 896 rows for those 128 coordinates. Both include sign application, the Walsh transform, the parity check, routing, argmax and registration. The bounds graph also needs 512 private successor input bits. The algebraic implication survives this cost comparison. A performance advantage would require a cheaper way to certify nonnegativity relative to conditional negation.

This is a tiny integer machine. The provider sees the start and can compute the hidden trajectory. Only the proof interface withholds states and signs from the verifier. Public decisions can leak information about them. This experiment does not establish adaptive privacy, constant-time execution, replay prevention, or a cost model for a transformer.

## Reproduce from the repository root

```sh
CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=8 \
  cargo build --offline --locked -j2 --release -p panzk-voleith --example sealed_decision
DSIG_THREADS=2 RAYON_NUM_THREADS=2 target/release/examples/sealed_decision --lossless
```

Omit `--lossless` to run the original decision and trajectory checks.
