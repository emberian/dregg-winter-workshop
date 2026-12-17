# When can a buyer keep the same private probes?

**A buyer can keep one secret table across arbitrarily many correct requests if the first rejection retires it.** For any finite horizon the probability of accepting even one false equation is at most `p⁻ᵗ` in the ideal field model. Here `t` independent uniform right vectors are sampled **once**. Correct requests can be adaptive. No intermediate projection crosses the verifier boundary.

[ProbeLifetime.lean](../../../hfhss/lean/Hfhss/ProbeLifetime.lean) counts the winning tuples directly. The [previous adaptive theorem](../../../hfhss/lean/Hfhss/BonsaiComposition.lean) instead redraws the tuple on every attempt and permits disclosure of past tuples.

| Protocol with a single tuple | Probability of any false acceptance through Q requests |
|---|---|
| Retire on the first rejection, even a refusal on a correct request | ≤ 1/pᵗ |
| Continue after rejection, disclose only the verdict, always accept true equations | ≤ B/pᵗ ≤ Q/pᵗ |
| Return partial projected vectors on success | Can reach 1 on the second request |

## Which attempts cost soundness?

Fix the provider's tape, inputs and all other randomness independently of the probes. Simulate the conversation using exact correctness as the verdict. Write down the B false claims on this one path. For the real run to win, the first accepted false claim must be on the list. Until that moment all verdicts agree, or a refusal on a true claim ends the run. Each listed claim is fixed independently of the probes, so add its single-claim error bound. No step assumes uniformity **conditioned on** a rejection. This is the coupling in `Session.coupled` and the count in `Session.lifetime`.

With retirement the list has length at most one. A long history of successful correct jobs costs nothing extra. In the retry model a provider cannot see the probes, but can use the verdicts. Charge every request if B is unknown. For five probes over M31, p = 2³¹−1, `m31_budget` proves the largest counts giving bounds of 2⁻¹²⁸ and 2⁻¹⁴⁸ are 134,217,727 and 127 respectively. Separate retired lifetimes also add to the budget. These numbers cover only ideal field checks.

## What a Bonsai buyer would keep

For a fixed public matrix W, cache W r for each secret r. Given committed X and Y, compare Y r with X(W r) for **every** row. `matrix_retire` and `matrix_retries` prove both bounds for this check. Using the same r across matrices is allowed when testing each equality separately. Opposite discrepancies can cancel if summed unchecked.

The [27B trunk pilot](../bonsai-gluing.md) checked 2,304 rows across 256 matrices and nine positions. Its single M31 vector cost 4.78 s to prepare after packing and 35.55 ms to check. The private W r tables occupied 8,650,752 bytes. For [the 248,320-way head](../cox-decision.md), a shared tuple can use its full width there and the appropriate prefixes for the trunk. At four bytes per field element, five lanes require

    5 × (8,650,752 + 4 × 5,120 + 4 × 248,320) = 48,322,560 bytes

for trunk tables, head tables and probes. This is a storage estimate. The one-vector timing excluded the head and does not measure the five-lane protocol.

`whole_retire` applies the retirement result to [BonsaiComposition.whole](../../../hfhss/lean/Hfhss/BonsaiComposition.lean). Each request must fix the entire candidate answer, states, projection replies and coarse head before any probe-dependent reaction. Acceptance requires all local links, certified head openings, every projection check and the high-part check. The resulting 1/p⁵ bound covers a wrong answer, boundary state, field product or bounded coarse readout. It assumes a causal network, an exact reference run and the specified local arithmetic. Integer lifts, the parser, binding, setup authenticity, entropy and implementation agreement remain separate. In particular [M31 alone does not rule out all integer aliases](streaming-proofs.md).

## Where to draw the interface

Keep r, W r, X(W r), Y r, per-probe diagnostics and any probe-dependent timing private. A successful payload determined entirely by the fixed request and the verdict fits the model. In `partial_feedback`, W is the 157-dimensional identity. An honest first product passes and discloses just the final 156 coordinates of each of five W r vectors. Two distinct binary rows on those coordinates have identical five projections because 2¹⁵⁶ > p⁵. Their padded difference is a wrong answer for a zero input that passes all five checks. The theorem constructs an answer function of the partial view alone, without asserting an efficient search time.

Serialize decisions under one table. Retire it before any further verdict after a failure, including across workers, restarts and concurrent jobs. A restored pre-failure snapshot or independent copies serving after rejection invalidate the one-attempt accounting. A fresh table is needed when the observation contract fails. This private check gives no transferable public proof, prompt privacy or assurance of physical execution. The [public masked-helper variant](../bonsai-gluing.md#moving-the-private-table-off-the-checker) needs a separate argument about its published data and submitted tags.

Run the theorem and standard-axiom checks from the repository root with `cd hfhss/lean && lake build Hfhss.ProbeLifetime`.
