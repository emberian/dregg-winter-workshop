# The binary SDG2 inner sumcheck

[BinaryInner.lean](BinaryInner.lean) proves the interactive reduction in
[transition/pair.rs](../../dsig-v2/crates/dsig-sheetpan/src/transition/pair.rs).
For a fixed joint table and any false input among the six linear obligations,
**at most 59 / 2³²⁰** of the independent uniform challenge tapes let this
verifier accept with a true output claim. An accepting run outside that event
passes a false claim to the PCS. The statement concerns one fixed table.

## Six inputs, one output

`Frame` starts after both `verify_prefix` calls and the shared coprocessor
reductions. Each child contributes a weight table and a target. The four
boundary evaluations are already in joint coordinates. All six inputs
and the joint table M are fixed before the first mixing challenge.

Write M₀(u) = M(u,0) and M₁(u) = M(u,1). The last bit selects the view.
`Frame.Holds` requires the two inner products ⟨W₀,M₀⟩ = x and ⟨W₁,M₁⟩ = y,
and M̃(zⱼ) = vⱼ for every boundary claim. For five independent coefficients
m, c₀, …, c₃ the verifier uses

    target = x + m y + Σⱼ cⱼ vⱼ
    W̃(u,s) = (1+s) W̃₀(u) + (m s) W̃₁(u) + Σⱼ cⱼ eq(zⱼ,(u,s)).

`selector_restriction` restricts the table MLE to a child. `place_inner`
and `Frame.fusion` show that the sum of W times M on the joint cube
equals the mixed true values. Each child weight is zero on the other half.
`Frame.terminal_binary` proves the displayed weight formula at an arbitrary
field point, including non-Boolean s. The final check multiplies this
weight by the prover's value e. The sole outgoing claim is M̃(u,s) = e.

## Counting accepting tapes

* `mix_bound` charges one field root. Fix all coefficients except the
  last one with differing true and claimed values. At most one setting
  can cancel the error. The proof uses the two-term case of
  `Dsig.Spine.batch_bad_challenges_le`. If only x is wrong, no setting works.
* `Frame.quadratic` proves individual degree at most two for W̃ times M̃.
  Each [compressed round](../../dsig-v2/crates/dsig-sheetpan/src/structured.rs)
  sends (a,b) before its coin r. From incoming claim t the verifier computes
  a + r(t + b + br). In characteristic two its values at zero and one
  sum to t. `Frame.accepts_true` matches this replay with the library
  sumcheck verifier when the outgoing claim is true. `Frame.complete`
  constructs an honest strategy for every valid input.
* `Frame.sound` combines the mixing count with the degree-two sumcheck
  bound for every remaining coefficient vector. Each round strategy can
  depend on the five coefficients and all previous rounds' coins. The
  final value can depend on the entire tape. `binary_inner_sound` specializes
  to 28 local coordinates plus one selector in BinExt320. Of the 34 draws,
  five contribute a combined 1 / 2³²⁰ error and 29 contribute at most
  58 / 2³²⁰.

The proof assumes the child weight functions are the MLEs of the supplied
tables. It leaves the prefix reductions, the [shared coordinate mapping](../../dsig-v2/crates/dsig-sheetpan/src/transition/axis.rs),
the PCS, and the Fiat–Shamir transcript to their own analyses. It does
not verify Rust execution or establish a recursive wrap. See
[wrap shapes](wrap-shapes.md) for the surrounding protocol.

Run `scripts/check-transition-sheetpan` with the warm Lean dependencies
to check the module and its `#assert_std_axioms` declarations.
