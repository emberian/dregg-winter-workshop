# Exact public argmax without a score list

[Experiment](../../scripts/epoch27/argmax_proof.py) · [Earlier grouped exclusions](head-certificate.md) · [Portable scoring](cox-decision.md)

A public proof can exclude all rivals without transmitting scores, coarse energies, or a list of groups to refine. Move the comparison into the integer domain, then prove a range statement on a vector commitment computed by the verifier. The price in this version is millions of group operations. The proof is non-hiding and uses a discrete-log assumption.

## Invert the deployed comparison

Fix the authenticated signed ten-bit input x and its binary32 scale s. The public output matrix W has 248,320 rows of 5,120 signed integers with magnitude at most 127 and one nonnegative binary32 scale aⱼ per row. Bound every dot by M = 511 × 127 × 5,120 = 332,272,640. Compute fⱼ(v) by multiplying v by s in binary64, multiplying by aⱼ in binary64 and finally casting to binary32. Require finite scores throughout the allowed interval and finite nonnegative scales.

Recompute the claimed winner c from its authenticated row to get the threshold t = f_c(W_c x). Independently binary search each scale for the largest integer Tⱼ in [−M,M] with fⱼ(Tⱼ) below t, allowing equality only for j ≥ c. Use −M−1 if none. This monotone search includes scaling plateaus and zero scales. At unit scales, for example, 2²⁴ and 2²⁴+1 round to the same float. A rival with smaller ID must finish at or below 2²⁴−1 in that example.

    dⱼ = Tⱼ − Wⱼ x

The winner is correct exactly when all dⱼ are nonnegative. Each valid slack fits 30 bits. We use 32 slots for a power-of-two sumcheck. Negative slacks are at least −2M−1, so cannot equal an unsigned 32-bit integer modulo the Ristretto scalar field.

## Bind the inequalities to one release

For independent public group points Gⱼ, the registration process publishes one column commitment Cₖ = Σⱼ Wⱼₖ Gⱼ. This takes 163,840 bytes at 5,120 columns, in addition to scales and an authenticated row directory. Enrollment must guarantee the directory, scales and columns describe the same quantized matrix. The verifier computes the group commitment to d directly.

    D = Σⱼ Tⱼ Gⱼ − Σₖ xₖ Cₖ

The candidate row enters through its independent membership check. The verifier never fetches other weight rows. In the batch experiment the same public factors serve many inputs. Use fresh multilinear weights α on jobs and form D(α) by weighting both the thresholds and x across jobs before those two group operations. Reading all scales and deriving all ceilings is still linear per input.

The [Catgrad experiment](../../scripts/epoch27/catgrad_cut.py) supplies the folding convention. The inner-product argument is related to [Bulletproofs](https://web.stanford.edu/~buenz/pubs/bulletproofs.pdf). This is a research composition with no zero-knowledge claim.

1. Commit to bits Z[i,j,b] with another family of independent group generators. Zero-pad job and row axes. Bind the ordered public inputs, candidates, release and bit commitment in the transcript.
2. Sumcheck Σ E(ρ,z) Z(z)(Z(z)−1) = 0 over Boolean z. E is multilinear equality. Each round sends three field elements for a cubic. At the final point r = (rᵢ,rⱼ,rᵦ), send u claiming Z(r) and v claiming d(rᵢ,rⱼ).
3. After both claims are fixed, draw γ. Prove a single inner product against the bits with coefficient E(r,(i,j,b)) + γ E((rᵢ,rⱼ),(i,j)) 2ᵇ and target u + γv. This binds the terminal sumcheck value and the reconstructed slack evaluation.
4. Set α = E(rᵢ,·). Prove a second inner product on the verifier-derived D(α), at row coefficients E(rⱼ,·) and target v. All scores remain implicit. A batched result ties every claim to the same registered W.

For a fixed bit table and public statements, let m be the total number of index bits including the five bit-position axes. A nonzero Booleanity error survives the initial random evaluation with probability at most m/(p−1). The cubic sumcheck adds 3m/(p−1). A nonzero discrepancy between the reconstructed integer table and true slacks survives its random job and row evaluation with probability at most (m−5)/(p−1). The final linear batching adds 1/(p−1). These bounds assume independent uniform nonzero coins and binding, sound vector openings. Reusing the terminal point is legitimate because both tables are determined before the coins. The bound excludes commitment failures, enrollment, transcript grinding, hash-to-field bias and knowledge extraction for the Fiat–Shamir implementation. The code is a control rather than a proof of that composition.

## What ran

The **actual 27B arithmetic** test used coffee, garden and ice, 24 draws each. It recomputed every integer dot from the pinned matrix and matched all 17,879,040 reference logit words bit for bit. Honest slacks ranged from 0 to 57,111,662. Substituting the exact runner-up gave exactly one negative slack on every draw. The rescoring and both threshold searches together took 3.894 s in one local two-core trial after loading. These are head checks with supplied activations. The proof would still require an authenticated prefix, final normalization, rotation and quantization.

The **cryptographic control** used five rows, width four and three simultaneous jobs. A 1,952-byte proof verified. A separate width-261 example has two dots differing by one but equal binary32 scores. Only the lower ID verified, even though its raw integer dot was smaller. Freshly constructed proofs for a wrong winner failed both when wrapping negatives to 32 bits and when satisfying the reconstruction with nonbinary digits. The latter is the failure mode of checking only the linear combination. Modified proofs, a noncanonical scalar and the wrong candidate row also failed. A deliberately inconsistent registration accepted a wrong winner when its columns came from an edited model and its row directory from the original. The true release rejected the same proof.

| Case | Proof bytes | Bit generators | Encoded bit basis |
|---|---:|---:|---:|
| Five rows, three jobs | 1,952 | 1,024 | 32 KiB |
| 27B head, one draw | 4,992 | 8,388,608 | 256 MiB |
| 27B head, 72 draws | 6,112 | 1,073,741,824 | 32 GiB |

The last two rows are sizes only. For n row-index bits the transcript uses 32(5 + 5m + 2n) bytes including the commitment and both openings. Candidate IDs, authenticated inputs, release data and row availability are additional. The explicit generator arrays can be streamed at the cost of generating the points. The current verifier still folds a basis linear in the padded bit count. Even one full draw would be impractical in this Python implementation. Preparing the column commitments also visits 1,271,398,400 weights.

Run the toy with Python 3.10+ and libsodium. For the arithmetic control emit Rust in a private directory alongside the matching `refine_head.rs` and `teacher.rs`. Compile like [head_certificate.rs](head-certificate.md) and supply the private 72-row capture.

```sh
python3 -B scripts/epoch27/argmax_proof.py
python3 -B scripts/epoch27/argmax_proof.py --emit-control > "$private/check.rs"
```
