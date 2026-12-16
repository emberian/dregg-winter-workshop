# Gluing executions to a model

16 December 2026. The goal is a running state, built alongside inference, that ends in a small checkable claim. The linear part already admits small running equations. To turn that into a public proof, their inputs must be bound to the model, intermediate activations and token draw. Local consistency alone allows many other coherent models.

A useful dictionary from this research round follows.

| Idea | Established construction | What it establishes |
|---|---|---|
| Forward and backward views meet | [Cecioni's common-solution theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5F4516D6B9989BB6563A4B267CC7D615/S0305004100030401a.pdf/generalized_inverse_for_matrices.pdf#page=4) | A common linear map exists if both views are feasible and their corner agrees |
| Carry a small invariant through linear compute | Algorithm-based fault tolerance, Freivalds sketches | Detects discrepancies under an error model or independent random checks |
| Authenticate fountain combinations | Homomorphic hashes and MACs for network coding | A received linear combination belongs to an authenticated source subspace |
| Compress accumulated correctness | Folding schemes and incremental verifiable computation | Reduces pending proof obligations to another proof obligation |
| Force local discrepancies to reveal global ones | Locally testable codes and PCPs of proximity | Bounds distance from the encoded relation |
| Compare overlapping charts | Sheaf codes and agreement tests | Local restrictions and global extensions, subject to topology and anchors |

The [network-coding hash](https://www.scs.stanford.edu/~mfreed/docs/authcodes-ndss04.pdf) and [homomorphic MAC](https://crypto.stanford.edu/~dabo/papers/hommac.pdf) are particularly direct matches. Take source packets (W[i,:],e_i). Their span consists of pairs (y,x) with y=xW. Authenticating membership in that graph subspace gives the linear relation. It still needs to be the pair that the inference actually used. [Nova](https://github.com/microsoft/Nova) is a concrete example of the accumulated-proof approach, with computation and commitment costs beyond the model's own arithmetic.

## Measurements on the complete 27B fixture

The standalone programs use the same pinned GGUF, 256 trunk matrices and five-draw prompt as [the earlier work](bonsai-signals.md). All live runs reproduced the reference transcript. Commands reuse [epoch27/build](../../scripts/epoch27/build) and the trusted index. They are arithmetic experiments within one process. No role isolation, hardware attestation or transferable proof is claimed.

* [random_pilot](../../scripts/epoch27/random_pilot.rs) shares one verifier-secret M31 random vector by prefix across matrices. Wb takes 8,650,752 bytes and the probe vector 139,264. Checking every one of 2,304 rows took 35.55 ms, versus 1.481 s of scans and 4.249 s of generation. Preparing a new secret vector took 4.78 s, excluding 13.34 s decode and pack. The trit change failed. A two-coordinate error chosen after disclosure of the probe passed. A fresh independent check rejected it. Under ideal randomness a fixed wrong trace escapes with probability at most 1/(2³¹−1). Reusing the same probe across rows does not multiply soundness. Prior work already uses these checks, including [Slalom](https://arxiv.org/abs/1806.03287) and our own private StreamReinsPIRe sketches.
* [rolling](../../scripts/epoch27/rolling.rs) retains A=Σcᵢxᵢ and B=Σcᵢyᵢ per matrix, picking nonzero coefficients after observing each row. At close it checks AW=B. All 2,304 rows reduced to 256 equations with 24,248,320 coefficient bytes, 72.9 ms of updates and a 206.4 ms closing scan. Generation took 4.472 s, including closure. The effect of changing the final row was rejected. This assumes the observer actually sees each fixed x,y. An untrusted provider sending zero accumulators establishes nothing. Public state also reveals linear information about the activations. It is the running-state control, with size independent of token count.
* [glue](../../scripts/epoch27/glue.rs) measured the rank of the nine actual inputs to each matrix. All 256 had rank nine. Consequently those nine forward observations alone impose no cross-row linear dependency. Adding two fixed backward probes still leaves 24,287,547,904 degrees of freedom over M31 across all matrices. This counts field matrices, before the ternary restriction. The search found no input coordinate inactive in all nine positions and no pair equal up to sign. No explicit alternate model preserving the full observed trace was constructed.

## Moving the private table off the checker

The [masked probe](../../scripts/epoch27/masked_pilot.rs) implements a designated-verifier linear authenticator related to [Agrawal and Boneh, Section 3](https://crypto.stanford.edu/~dabo/papers/hommac.pdf#page=5). Start with an authenticated public model and a private setup key. Derive a hidden vector b and matrix-specific pads r. Publish t = Wb + r for each matrix. The provider computes τ = x·t and the verifier checks τ = y·b + x·r. If y=xW the terms agree. With independent uniform masks the public table is independent of b. For a fixed nonzero error y−xW, a guessed tag must predict a uniform field element. A single lane gives about 31 bits for one fixed attempt under ideal randomness. The implementation derives the streams from a seed. It has no multi-query security reduction. Independent lanes and a lifetime query budget are needed for stronger assurance.

The full 27B trial used 8,650,752 bytes of public helpers per verifier setup. Preparing them took 4.65 s alongside 13.11 s loading and packing. Across 2,304 rows the CPU spent 7.74 ms computing 9,216 bytes of tags, versus 1.742 s of projection scans. Verification took 310 ms regenerating coefficients from a 32-byte seed, or 134 ms with a 139,264-byte temporary cache. Both paths ran together for measurement. The 4.984 s generation time includes them both and the controls. These are separate component timings on a shared host. After adding a truncated-probe rejection control a second full run gave 8.38 ms for tags, 335 ms for verification from the seed and 149 ms with the cache. The reference digest matched in both trials.

The three-trit change, a stale tag on a different input, a wrong matrix and a wrong key all failed. Reusing the same b and r for a changed release exposes (W′−W)b through the difference of public tables. A translated tag for an incorrect output passed the old verifier. An independent setup blocked that control. Each release needs new independent setup randomness. Tags remain reusable for identical x and the same matrix, so authentication of a fresh job is separate.

**9 KiB is the additional tag traffic.** The checker must independently obtain x and y, verify all intervening transitions and bind the readout. The [previous clear replay](inference-configurations.md) moved 140,378,112 bytes of projection outputs alone. This experiment measures the linear checks locally. It does not protect prompts, hide weights from the enrolling verifier, eliminate the data path or produce a public proof.

## A fixed-checkpoint capacity bound

[zero_capacity](../../scripts/epoch27/zero_capacity.rs) counted independently editable zero trits with nonzero scale and exact-lift slack. [BonsaiCapacity](../../hfhss/lean/Hfhss/BonsaiCapacity.lean) proves the pigeonhole argument in Lean with standard axioms only.

For z such trits, 2^z subsets map to p^t channel outputs. If 2^z > p^t, two subsets collide. Their difference is a legal trit edit preserving every fixed channel for all inputs. On the strongest actual row z=12,032. At least 389 fixed M31 channels are necessary to exclude all those edits. They might still be insufficient. This is an existence bound, including probes chosen specifically for the pinned checkpoint. It does not give an efficient collision finder and it does not bound computationally binding hashes.

A second count allows all eligible zero trits to vary together. For r forward observations and two backward columns the joint view has rn+2k elements. The scan found 7,968,364,988 eligible zeros across the trunk, with no removals needed for lift slack. Every matrix meets 31(rn+2k)<z at r=9, in fact through 53–177 rows depending on shape. The Lean theorem `joint_views` specializes the linear forms to XΔ and ΔB and proves the existence of a nonzero legal modular edit preserving both. The scanned disjoint coordinates and integer bounds are external inputs to that theorem. The alternate can depend on X and B. It need not match a separately pinned digest. This is consistent with verification by independent late randomness.

## Geometry changes the testing problem

Reed–Solomon codes meet the Singleton distance bound. That does not optimize local testability. Any assignment to k evaluation points extends to a polynomial of degree below k, so those points alone cannot expose inconsistency in a dimension-k RS code. [Good locally testable codes](https://arxiv.org/abs/2207.11929) deliberately organize many overlapping local constraints. [Sheaf-code constructions](https://arxiv.org/abs/2403.19388) and [agreement on covers](https://arxiv.org/abs/2308.09582) provide precise local-to-global language. Their codeword tests still require an anchor to the intended computation.

The independent [geometry.py](../../scripts/epoch27/geometry.py) experiment constructs two 24-vertex triangular surfaces, verifies every vertex link is a cycle, and exhaustively computes the smallest cut splitting the vertices equally. It then computes the kernel of all triangle parity checks and its quotient by vertex gradients over F₂.

| Toy surface | Edges | Triangles | Minimum balanced cut | Locally invisible global bits |
|---|---:|---:|---:|---:|
| 6×4 triangular torus | 72 | 48 | 16/72 | 2 |
| Degree-seven triangular surface | 84 | 56 | 30/84 | 6 |

The curved example exposes a half-and-half labeling more often to a random edge, yet admits more edge assignments that pass all triangles without a global vertex labeling. Six independent four-edge loop checks close that second gap. The program checks every nonzero quotient class against the added loops. These finite graph calculations establish no neural inference security or capacity bound. Even after all loops pass, vertex labels remain unfixed until anchored. This is a concrete reason to separate consistency from identity.

## Hiding and malicious providers

[hidden_linear.py](../../scripts/epoch27/hidden_linear.py) is an executable Ristretto255 control. Independently hashed generators and uniform scalar blinders give row commitments Cᵢ=rᵢH+ΣWᵢⱼGⱼ. For clear x,y the verifier derives D=ΣxᵢCᵢ−ΣyⱼGⱼ and checks knowledge of its opening on H using a 64-byte Schnorr transcript. Altered job, output and release controls fail. Accepting a provider-chosen replacement commitment admits its model. A zero input permits a valid proof without running the model. Arithmetic validity does not establish physical execution.

[hidden_ports.py](../../scripts/epoch27/hidden_ports.py) also commits to x and y and links their openings to the same linear equation. A product-group representation proof uses one coefficient for each hidden value across all three equations. A binary folding of its response, inspired by [compressed sigma protocols](https://publications.tno.nl/publication/34640933/SskB2x/attema-2023-compressed.pdf#page=97), yielded an 896-byte transcript on a 3×5 matrix. Honest checks passed, altered job, output commitment, weight commitment, response and round count failed. It is a small algebraic demonstration with no range checks, nonlinear linkage, post-quantum security or proved composed zero-knowledge theorem. No 27B group benchmark was run. The prover work and initial commitments still scale with the witness.

For closed-weight inference the desired game is adaptive knowledge soundness against a malicious provider, plus zero knowledge against a curious verifier making repeated chosen-input requests. An enrolled, authenticated release pins the public claim. An extractable job argument must tie the trace to that release. Otherwise computational binding alone does not imply that an existential claim has no other opening. Signature security supplies attribution and job binding separately. A commitment alone proves neither use nor provenance.

A private hardware checker must protect its key independently of the accelerator under test. LWE encryption may conceal probes, but correctness then needs an authenticated evaluation protocol. Merely adding noise or encrypting an unauthenticated tag does not force faithful evaluation. The library's current hiding WHIR mode explicitly excludes repeated openings of the same blinded commitment and malicious-verifier composition.

## Reproduce the controls

Run python3 -B on scripts/epoch27/geometry.py, hidden_linear.py and hidden_ports.py. The latter two use libsodium with Ristretto support. The examples are variable-time research code. Use the Linux resource wrapper and scripts/epoch27/build for the Rust programs. With the trusted index generated in a fresh directory, zero_capacity takes the GGUF path directly. Run the other helpers with the epoch driver, as for syndrome.

```sh
"$bin/driver" "$model" index >index
"$bin/zero_capacity" "$model"
for helper in glue random_pilot masked_pilot rolling
do
    "$bin/driver" "$model" france 5 "$bin/$helper"
done
```

The remaining public-proof obligation is to enforce the *same* hidden openings at both ends of every nonlinear, recurrent and sampling transition. A verifier needs to authenticate the ordered commitments and prove a valid release, including dimensions, quantization and arithmetic bounds. Our current [WHIR implementation](../../dsig-v2/crates/dsig-whir/src/zk.rs#L66) explicitly excludes multiple openings of one blinded commitment. The [PIOP implementation](../../dsig-v2/crates/dsig-piop/src/zk.rs) records its open composition obligations. No transferable 27B claim follows from these experiments.
