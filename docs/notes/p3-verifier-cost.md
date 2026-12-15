# Compress the two Keccak column views before binary WHIR

The [Plonky3 binary Keccak harness](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/examples/prove_hash_binary.rs) commits to bits, but sends a field element for every column in **two** row views. Its single WHIR opening hides a substantial fixed cost. A [host experiment](../../dreggference/scripts/p3_verifier_cost.py) checks one alternative terminal calculation over the same two fields. The state relation can use 156 elements instead of 3,250. This is a protocol proposal. No new Plonky3 proof, Lean verifier or vault authorization was produced by this experiment.

## What travels

The pinned [cubic harness](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/src/binary/cubic.rs) uses GF64 values in the same polynomial basis as JSP2, a cubic challenge extension with Y³ = Y + 1, a binary Merkle tree and, in the Keccak run, Keccak-256 hashes. Its 2,048-row run covered 81 random permutation inputs with 181,418 serialized bytes at Johnson, 112 bits per term, log inverse rate 3, folding factor 4. The instance has empty public inputs. It cannot by itself bind a payment, a hash input, or a hash result. The 112-bit parameter is distinct from workshop QROM accounting.

The [AIR](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/keccak-air/src/binary/air.rs) has 25 flags and 1,600 state bits. The default next-column selector reads all 1,625 columns. [BooleanTraceCommitmentProof.values](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/boolean_trace.rs) holds 3,250 evaluations in the cubic field. The transcript binds them **before** sampling the column point. At 24 bytes per element that is 78,000 bytes. The Postcard wire uses three variable-length integers per element. Its length cannot be obtained by subtracting 78,000 from the measured total.

The verifier needs two column-vector evaluations, then checks the bit ring switch, its single surviving opening, query folds, Merkle multiproofs, sumchecks and final polynomial. The [WHIR verifier](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/whir/src/pcs/verifier/mod.rs) authenticates entire rows before folding them. At 144 positions and width 16 this run needs 2,304 queried field elements and a direct binary interpolation schedule takes 2,160 merges. Only the initial queried rows have base-field entries. Duplicate sibling removal is already present. The reported 92,852-byte PCS shape bound excludes the full column vector, parts of the STARK and serializer framing.

The [original Keccak slab verifier](../../dreggference/lean/Dreggference/Evm/KeccakSlabVerifier.lean) uses a separate protocol. The [GF192 compiler](../../dreggference/lean/Dreggference/Evm/RowBinary.lean) uses an isomorphic internal tower and needs basis conversion. Neither can consume this wire unchanged.

## One smaller terminal

At the final row point let A and N be the current and repeat-last successor state readings. Each is a vector of 25 lanes, each lane a six-variable multilinear over bit positions. Let B be the linear θ, ρ, π image of A. The 1,600 round constraints are the last constraints, ordered by lane i then bit z. Their Horner weights are

    α^(64·(24−i)) × α^(63−z).

Keep all 50 flag values. Check the original flag constraints and handle the round constants by the first lane's weighted sum. The last two steps below use a changed layout with lanes first and flags as the first 25 entries of a padded 26th lane. Six more lanes are zero. A single 2,048-slot block still takes 11 column variables.

1. Sumcheck over z on the bit weight times the weighted sum of χ(B) + N, multiplied by the current non-output gate. The six univariates have degree at most three. Keep the gate inside so it need never be inverted. At the resulting point t the bit weight is the product of six terms tₖ + (1+tₖ)α^(2^k). Send 25 B readings and the weighted N sum. No division by α.
2. After fixing those 26 values, batch under powers of a new challenge. Pull the linear B claims back to the original lanes. Sumcheck their combined linear form in A and N over z, six rounds of degree two. At point u send just the 25 A and 25 N evaluations. The terminal weights require every cyclic-shift correlation of eq(t) against eq(u). The [existing binary shift recurrence](../../dreggference/scripts/row_program.py) computes all 64 with five carry products and 124 mixing products. The test checks every shift by enumeration.
3. Draw a fresh five-coordinate lane point after those 50 terminal evaluations. Include the flag lane evaluated at u, using the flags sent before either sumcheck. Demand the two resulting readings from the **same committed table** at the same lifted column and row point. Preserve successor semantics, bind all messages before each draw, and check padded slots. This needs a new opening schedule. Treating the two values as trusted answers would remove the binding.

| Message | GF192 elements |
|---|---:|
| Current and successor flags | 50 |
| Six cubic messages, with the value at one implied | 18 |
| Intermediate lanes and weighted next state | 26 |
| Six quadratic messages | 12 |
| Both final lane vectors | 50 |
| **Total before ring switch and WHIR** | **156** |

At fixed width this slice falls from 78,000 to **3,744 bytes**. At 40 gas per nonzero byte the isolated contribution to the calldata floor drops by up to 2,970,240 gas at equal nonzero density. The floor is compared to execution plus intrinsic, never added on top. The complete new wire still owes the initial commitment, AIR row reduction, ring-switch tensors, WHIR query values and authentication, proof framing and all payment-specific checks. No whole-proof savings are measured here.

An implementation can evaluate the cubic endpoint with 25 χ products, 25 lane weights and one gate and one bit weighting. This compares with 1,600 χ products alone for the uncompressed endpoint. The following schedule accounts for the other work as well.

| Computation | Products |
|---|---:|
| Six squarings and 23 lane powers | 29 |
| 50 flag folds, 25 first-row gates, exclusivity, 7 nonzero iota positions with at most 5 products per weight, 7 constant terms and one lane multiplier | 119 |
| Six cubic and six quadratic Lagrange interpolations, counting one fixed inverse per term | 150 |
| Bit weight and χ endpoint | 63 |
| 24 batching powers plus a 26-term dot | 50 |
| Correlations and pullback weights | 205 |
| 50-term terminal dot | 50 |
| Equality tables of lengths 64 and 32, two 25-term flag projections and two 26-term lane sums | 196 |

This accounting uses one rolling flag accumulator and leaves its contribution to the state block scaled by α^1600. Multiplying α^1536 by α^64 and applying the result to the flag accumulator costs two more products. The full bound including this join is **864**. The product count excludes bit-commitment verification, wire and field conversions, row selector construction, and native hashes. It is an arithmetic schedule, not a gas prediction.

The experiment computes valid messages directly from synthetic extension-field readings. It checks each interpolation identity, both final readings, and a changed lane. It does not implement Fiat–Shamir, sampled codewords or actual AIR integration.

These messages expose linear and nonlinear projections of the state. There is no hiding argument. Use public verifier traces for a first integration. For wallet witnesses one needs simulated openings and masks across **all** extra disclosures. The new reductions also need fresh error accounting and a proof that the column layout and transcript enforce the intended statement. Direct code for an authenticated proof remains a separate task.

Run from the workshop root without any Plonky3 build.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/p3_verifier_cost.py
```
