# Which shared rounds can one bank mask?

The [shared Arena experiment](../../dsig-v2/crates/dsig-slab/src/pointer_link/shared.rs)
combines segment dot products after the host finals. Shorter segments enter
at their first suffix round with a fresh mix, including zero-variable groups
at termination. This note analyzes a **candidate polynomial mask** at fixed
coins. The experiment itself uses the slab's padded channel.

## Replace the separable sum

Over characteristic two, summing a constant over a Boolean coordinate
gives zero. With two or more coordinates remaining after the current one,
every term of a sum of univariates vanishes in the suffix sum. Even with
$d+1$ free coefficients per variable and $N \ge 2$, degree-$d$ separable
masks have round rank only $d+1$. The penultimate message is a constant
determined by the endpoints of the last polynomial. The last polynomial
itself can be arbitrary. Earlier messages are zero.

Use the [suffix-weighted bank](separable-masks.md) in elimination order.
Write $D=\sum_i d_i$ with every $d_i\ge1$ and take $D$ independent
uniform field elements. Define

$$
h_i(X) = a_{i,0} + \sum_{k=2}^{d_i} a_{i,k}(X^k + X), \qquad
G(z) = \sum_i h_i(z_i)\prod_{j>i} z_j.
$$

Every $h_i$ has zero endpoint sum, so the mask preserves the cube sum.
The round mask is $P_i(X)=h_i(X)+A_i X$, with $A_0=0$ and
$A_{i+1}=P_i(r_i)$. Earlier terms contribute the carry, later terms vanish.
The empty suffix product is one. This works through a shared reduction
because our translations preserve each inserted target. Mixing at the
insertion boundary remains necessary.

At known incoming claim, a degree-$d_i$ round has $d_i$ free coordinates.
Send evaluations at node zero and $d_i-1$ further distinct nodes other than
one, reconstructing the node-one value from the endpoint sum. Each round's
diagonal block is invertible by interpolation. The whole bank maps
bijectively to the $D$ free messages, including when some challenge is
zero or one. The last constant coefficient enters $G(r)$ with weight one,
so conditioning on the endpoint leaves **exactly $D-1$** free directions.
Sending the polynomial coefficients themselves would eliminate every one
of the bank's hiding directions. Only a bound evaluation may be disclosed,
and any extra opening observations need their own accounting.

## Exact conditional statement for a linear terminal check

Fix the public history, weights, insertion targets, coins and table layouts.
Let $y_j$ denote each separately disclosed terminal value. Suppose $H$
independent pad directions preserve every earlier disclosed constraint and
every insertion target, and the map from those directions to the $H$ values
is surjective. Also suppose the terminal identity is

$$
  C_{\rm final}(\text{messages})=\sum_j w_j y_j + G(r),
$$

where the left side is obtained by the endpoint recurrence including the
last insertions. For any two witnesses with this same public history,
translate pads first to match all $y_j$. Translate the independent bank
next to match all free round coordinates. The endpoint identity forces
the two $G(r)$ values to agree as well. In this linear model the joint
rank including the endpoint is $D+H$, and the endpoint is redundant.
Conditioning on its value leaves rank $D+H-1$. This is a uniform law on
the compatible affine space. The proof does not assert independent
uniformity of the endpoint, terminals and every transmitted word.

For an inactive all-ones row on $m$ suffix variables its terminal
coefficient is the product of the last $m$ challenges. One zero can
erase many such directions. A shared pad can have rank one across many
queries. More generally, let $B$ map all candidate pad changes to earlier
constraints and $T$ map them to terminal changes. The required rank is

$$
   \operatorname{rank}\!\binom{B}{T} - \operatorname{rank}(B) = H.
$$

Count over the actual randomness field. If pads are base words and
terminals have extension degree five, expand each terminal to five base
coordinates before checking. A zero enable bit alone does not ensure
that an altered row preserves the constraints. Test the actual weight
at the inactive row, repeated target-table references, earlier checks and
the later joint opening. A zero-variable group has no spare Boolean row
at its current size. The claimed 570-word layout for 22 hosts with three
terminals each assumes all these conditions and no additional padding.
No such layout or composed simulation has been established here.

## Executable check

[SharedRoundAlgebra.lean](../../dsig-v2/lean/Dsig/Crypto/SharedRoundAlgebra.lean)
enumerates the actual suffix cubes over GF(16), interpolates messages with
the one endpoint omitted and checks each direction against the final
equation (`#guard`; from `dsig-v2/lean` run
`lake env lean Dsig/Crypto/SharedRoundAlgebra.lean`). The three
hosts have lengths four, three and two and weights proportional to
$1+z_{\rm last}$. Their independent all-ones pads preserve each dot product.

| Four rounds, challenges 2,3,4,5 | Separable | Weighted bank | Bank given endpoint | Joint with three terminals and endpoint |
|---|---:|---:|---:|---:|
| Degree 2 | 3 | 8 | 7 | 11 |
| Degree 3 | 4 | 12 | 11 | 15 |

For cubics, replacing the first challenge by zero gives rank 14. Replacing
the last by zero gives 12. Tying all three pads together gives 13 at the
original coins. These regressions separate the algebraic mask from the
missing physical rank argument. The real shared segment messages are
quadratic. A cubic toy model does not price the separate host row proofs.
