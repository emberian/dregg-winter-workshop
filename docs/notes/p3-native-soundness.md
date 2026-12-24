# One trace for both direct payment sumchecks

[NativePaymentSound.lean](../../dreggference/lean/Dreggference/Evm/NativePaymentSound.lean)
proves an **interactive algebraic bound** for the [direct payment](direct-p3-payment.md).
Fix the program, public statement and one table of shares before any draws.
Suppose even one of the 2²² equations has nonzero residual on the resulting logical table.
For any adaptive prover and 69 independent uniform draws from a nonempty finite
set S in a characteristic-two integral domain, the model gives

```text
Pr[arithmetic accepts and opening verifies]
  ≤ 137 / |S| + Pr[opening verifies a value different from Z̃(v)].
```

The compiler obligations below are hypotheses. The opening term is unpriced.
For the full 192-bit field the first summand alone would be 137 / 2¹⁹².
This gives no security level for the browser proof, Fiat–Shamir transcript or vault.

## Where the 137 comes from

| Draws | Failure being counted | Numerator |
|---|---|---:|
| 22 coordinates r | A nonzero residual table has zero multilinear extension at r | 22 |
| 22 coordinates u | A false claim reaches the correct masked gate endpoint | 5 + 21 × 3 |
| γ and η | A false four-component endpoint gives the right projection | 2 |
| 23 coordinates v | A false wiring sum reaches the correct authenticated product | 1 + 22 × 2 |
| **69** | **Combined arithmetic** | **137** |

The [gate prover](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_native_gate.rs) sends a constant
and coefficients of degree two and above. In characteristic two, the running
sum plus the high coefficients gives the missing linear coefficient.
`expand_sum` and `sc_exact` connect that representation to the existing
[adaptive sumcheck proof](../../dsig-v2/lean/Dsig/Piop/TwistSumcheck.lean).
Each packet may depend on all previous draws and messages. Each packet must
be fixed before its own draw.

The gate polynomial at x evaluates the three multilinear readings A, B, C
with a separate multiple of x₀² + x₀ added to each. The product residual
is weighted by the equality polynomial for r. A fourth term M starts at
zero and updates by M ← M xᵢ + mᵢ(xᵢ), with each mᵢ encoded as a packet
whose sum claim is zero. `blind_sum` proves that summing over the remaining
Boolean suffix returns the incoming M. The three other masks vanish on the cube.
`gate_sum` therefore recovers the **original** residual extension.
`dtarget` and `dcube` derive the degree bounds even away from the cube.

The verifier infers m from the last gate claim and the three sent readings.
`infer_terminal` shows that a wrong last claim forces some component to be
wrong. All four components are fixed when γ and η are drawn. The projection is
a + γ(b + γc) + ηm. If m is correct, only the quadratic in γ can hide an
error. If m differs, every γ leaves at most one η that can hide it.
`projection` uses the worse of these cases. Adding both costs would overcount.

The [wiring prover](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_native_wire.rs) folds the
share selector first. The model renumbers physical bits so Z(2i) and Z(2i+1)
are the two shares of logical bit i. Both get the same weight W(i).
`wiring_sum` proves the two-share sum equals the logical dot product.
`dup_valid` and `wiring_degree` justify the linear first round and quadratic
remaining rounds. The [EVM arithmetic](../../dreggference/lean/Dreggference/Evm/P3NativeAir.lean)
delays the public constant K until the end. `postpone` proves the correction is
K times the product of the challenges. The last comparison is against
the product of the extended duplicated weights and **that same** Z̃(v).

`native_sound` counts accepting tapes assuming an exact opening.
`native_or_pcs` permits any proposed opening after all draws, with any
verification outcome, and charges every verified wrong opening separately.
The finite counts require no independence between those failure events.

## What remains to connect

* `Laws.masks` requires the fixed mask slots to supply packets within the
  degree schedule. `Laws.transpose` requires that for every u, γ and η,
  the genuine masked projection plus K equals the dot product of the
  compiler's W and the logical table. A compiler proof must cover every
  legal trace and public input, including all mask slots. These are the two
  algebraic interface obligations. No generated evaluator has been proved
  equivalent to those functions here.
* A commitment theorem must provide one fixed bit table before r and bound
  the false-opening event at the adaptively chosen point. Physical ordering,
  the actual Poly192 arithmetic, WHIR, Merkle authentication and the optional
  folded ring check all need their own linkage or analysis.
* The transcript must bind the program, statement, root and messages in order.
  This count does not analyze Keccak, challenge sampling, grinding or quantum
  queries. The experiment permits every first gate challenge. The EVM's
  additional rejection at zero and one only removes tapes under the same
  sampling law. Resampling would need separate accounting.
* The premise is a nonzero gate residual. Equivalence between the encoded
  equations and the intended payment, bitness, compilation to bytecode, live
  vault policy and zero knowledge are outside that premise. The
  [hiding experiment](p3-native-hiding.md) addresses a different question.

## Scoped check

With the existing dsig Lean artifacts warm, run from the repository root.

```sh
cd dreggference/lean
DSIG_THREADS=2 LEAN_NUM_THREADS=1 LEAN_PATH=../../dsig-v2/lean/.lake/build/lib/lean \
  lean -j1 Dreggference/Evm/NativePaymentSound.lean
```

The axiom check on `native_or_pcs` prints only `propext`, `Classical.choice`
and `Quot.sound`.
