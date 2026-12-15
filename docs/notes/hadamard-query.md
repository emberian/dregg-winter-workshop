# Moving a Walsh query to its input

[Lean proof](../../dsig-v2/lean/Dsig/Category/HadamardQuery.lean) · [existing Sylvester transform](../../dsig-v2/lean/Dsig/Category/HypergraphOptic.lean#L790)

Suppose a proof needs the multilinear extension of the unnormalised Walsh transform of g at point r. In each bit the query has weights (1−r, r). Moving them through the two-by-two butterfly gives (1, 1−2r). The same operation on each bit produces one product query on g. No intermediate butterfly values or additional sumcheck rounds are needed for this transformation.

For an ordinary multilinear opening, set

    b_i = 1 − 2 r_i
    c_i = 1 + b_i
    t_i = b_i / c_i

When each c_i is invertible, the requested value is

    MLE(Hg, r) = (∏ c_i) MLE(g, t).

Theorem `pull` proves the arbitrary product query identity over the workshop's commutative ring interface. Theorem `virtual` specializes to multilinear evaluation without division. Theorem `pull_mle` proves normalization over a field with nonzero denominators. For example, a query at r = 1 on a two-vector asks for the difference, with weights (1,−1). Those cannot be normalized to sum to one. Use a product query or handle exceptional points in the protocol. In characteristic two the unnormalised Walsh transform itself degenerates. This use targets prime-field arithmetic.

For a block transform change only the within-block coordinates. Account for a known normalization factor separately. Arbitrary input signs belong to the preceding relation unless they also factor by bit. A verifier still needs evidence for the input claim. This lemma neither handles floating-point intermediate rounding nor establishes the nonlinear graph. It removes the seven proposed rounds for a 128-wide exact field transform when its consumer accepts the resulting query. The current replay verifier does not run those seven rounds.

## When can a verifier postpone a claim?

A fixed parent and a fixed program need only determine the *queried output*. Multiple legal auxiliary witnesses for one output are fine. Two maxima can attain the same value. A later proof must bind the queried evaluation to the same parent and the same program. Include the cost of this proof, its opening and its error. The transformed point is derived, so an argument requiring an independent fresh point needs its own justification.

For a 4,096-wide matrix, the proposed interactive 25/p error term alone is about 56.3 bits at p = 2⁶¹ − 2⁵⁴ + 1. A commitment to the output must also be linked to the initial projected claim. A full random vector probe and a multilinear output point have different degree bounds.

Run from dsig-v2/lean with `lake env lean Dsig/Category/HadamardQuery.lean`.
