# Line degree of the recursive cycle

**Degree 80 suffices** for the compact envelope below. The largest term has
degree at most 79, including the choice between base and step. This is an
algebraic bound on the lifted evaluator on arbitrary lines over
$E=\mathrm{GF}(2^{320})$. It also applies when neither endpoint could
have been produced by a transcript.

The implementation paths below are relative to
[`dsig-sheetpan/src`](../../dsig-v2/crates/dsig-sheetpan/src).

## What the line contains

In `transition/prefix/cycle.rs`, `Maps::at` evaluates two registered
polynomials. For a key $k$, write $(a_k,w_k)$ for the static correction
and weight returned by `Query::evaluate_at`. The scalar tested at the end is

$$
H_k=w_k+b a_k,\qquad
H=H_{\rm base}+u(H_{\rm base}+H_{\rm step}).
$$

The selector $u$, batching challenge $b$, query coordinates and extra
binary powers are each affine in the line variable. The claimed answer
$s$ travels separately. The fresh selector is a bit. At a folded point
both keys are evaluated even when the selector lies outside the Boolean
cube. A branch on that value would change the polynomial.

The lifted call uses empty pins, empty prior claims, four skipped scales,
no supplied link value, no finals, and zero FFT answers. The dynamic pin
**weight** remains. The dynamic pin **target** belongs to `pin_gate` and
does not occur in $a_k$. In particular, charging an arbitrary vector of
child pins to the line would describe a different protocol.

## Registration conditions

Use both keys after `uniform::Shape::apply`, including its spec validation.
The normalized dimensions matter even when a padding row contributes zero.

* The table has 27 bit coordinates. Every local segment width, including
  each cross-segment address, matches the layout. The largest outer width
  is at most 31.
* There are $N\le128$ word and extension regions in total. Number them
  from zero, words first. Take $(r,l,p)$ from `spec.link_dims()`,
  including its minima. Require $R=r+l+p\le43$ for the uniform bound.
* Both transcript and squeeze schedules validate and each `lift_width()`
  is at most 16. The radix-4 FFT has 13 final address coordinates and 10
  coefficient coordinates. BShout and ring Frobenius are absent.
* The normalized query schedule and three tap indices agree across both
  registrations. Require exact consumption of the query, with at most
  `TAPS` slots, and bind unused fresh slots to zero. The fresh power
  constraints bind 7 extra alpha coordinates and 15 each for transcript
  and squeeze. The first coordinate of each ladder is its query tap.

## Per-key calculation

Write $h(j)$ for the popcount of $j$. The scale for index $j$
is the product of the alpha coordinates selected by its set bits. The last
scale is $N+8\le136$, so all indices fit eight bits and $h(j)\le7$.
The table bounds contributions to $H_k$, including the factor $b$
where needed. Take the maximum over rows and keys, then add **one** for
the selector.

| Contribution | Alpha index $j$ | Degree before selector |
| --- | --- | --- |
| Word or extension algebra, including cross terms | $4+i$ | $h(j)+29+\mathrm{outer\_vars}_i$ |
| Extension tail | $4+i$ | $h(j)+24+\mathrm{segment\_vars}_i$ |
| Static links and dynamic pin weight | $N+4$ | $h(j)+28+R$ |
| FFT codeword, coefficients | $N+5,N+6$ | $h(j)+27$ |
| Transcript, including public target | $N+7$ | $h(j)+27+\mathrm{lift\_width}_{tr}$ |
| Squeeze | $N+8$ | $h(j)+27+\mathrm{lift\_width}_{sq}$ |

Thus the bounds **including** selection are 68, 59, 79, 35, 51 and 51
respectively. The wider envelope $R\le53$ gives 89 for links, so keep
the degree and registration guard in sync. At $N=36$ the link scale has index 40 with
only two set bits. Its bound drops to $31+R$, at most 74 even when
$R=43$. With the other conditions unchanged, any budget $D\ge68$
only needs the link test $29+h(N+4)+R\le D$ on each key. Recompute
after changing the quotient length since
that can itself change the registered shape.

## Why these degrees hold off the fresh locus

**Address equalities.** An equality to a fixed index uses at most one
linear factor per coordinate. Equality between two variable points in
characteristic two has one factor $1+x_i+y_i$ per pair. This identity
holds for arbitrary field inputs. A restricted sum of address pairs can
instead cost both sets of coordinates. The carry recurrence in
`structured::eq_shifted_range` consumes each bit pair exactly once per
path. Zero padding adds no degree. `eval_strided_word_sum` peels off a
disjoint low address prefix. Skipping a zero accumulator or scale only
omits a zero summand.

**Regions.** In `structured.rs` the algebraic weights are sums over
registered terms. Each uses one row selector, a lane pairing, a bit map
and a word or slot address. The segment selector completes the 27 table
coordinates. The word outer width already includes its six bit
coordinates. The largest algebraic scalar is gamma squared. A cross
term uses the destination segment's coordinates and only one gamma.
Public constant sums omit the table coordinates, so the additional
factor $b$ fits within this same bound.

The Frobenius indices select **fixed basis constants** in
`dsig-slab/src/binext_mul.rs` and `structured::tilde_beta_gf64`. The
argument coordinates still enter as products of affine factors.
Applying Frobenius to an interpolated challenge instead would invalidate
this count. For an extension tail of width $m=9+\text{slots}+\text{lanes}$,
the low six paired bits cost six degrees in total. The other paired axes
can cost both sets, including the packed-slot exception and partial lane
ranges. With the segment selector and gamma cubed the cost is
$(27-m)+6+2(m-6)+3=24+m$.

**Links.** In `unified.rs`, `link_weight` costs at most $R+21$ for
the three link axes and high address, plus one for the triple coefficient.
The grouped fixed-address path factors disjoint address bits and sums the
same entries. The low equality contributes six degrees in total. Dynamic
positions use only the rule axis, 21 high bits, six basis bits and one
coefficient. These are separate summands. The FFT similarly pairs its
address axes with `eq_eval` and uses the remaining bits for segment,
subsegment and basis factors.

**Stream offsets.** In `transcript_tape/lifted.rs` an offset selects a
squarefree product of binary powers. Products are indexed by the entire
offset. Splitting a sum across a carry and multiplying the two monomials
would only be justified on fresh power ladders. The duplex rate does
split $16p+w$ for $0\le w<16$, where the bit sets are disjoint.
The special word uses eta times the monomial for $16p$, leaving four
unused low bits. For any nonempty duplex tape its width is at least four.
Consequently even eta fits the stated width. The rate uses five address
bits, the taps use the remaining high bits, and the basis uses six low
bits. The public target needs at most the ladder width plus one for $b$.
Squeeze source and destination terms each use a whole offset and a single
address. No fresh-power identity is used in these estimates.

## Consequence for the fold

For an affine input line $L(T)$ and affine answer $S(T)$, the
discrepancy $H(L(T))+S(T)+T(T+1)Q(T)$ has degree at most $D$ if
$Q$ has at most $D-1$ coefficients. At $D=80$,
`line_poly::prove` needs 81 distinct subfield samples and the gate binds
79 coefficients. The only interpolation inverses are differences of
distinct fixed nodes. A false endpoint leaves the discrepancy nonzero at
zero or one, regardless of the quotient. With the claims and quotient
fixed before an independent uniform challenge in $E$, the probability
of a zero at that challenge is at most $D/|E|$. This is a one-merge
polynomial argument. Transcript soundness, recursive composition and
joint hiding require separate arguments.

For a regression check, sample two full-width field vectors with independent
ladder entries and non-Boolean selectors. Set both answers by `Maps::at`,
interpolate, then check the fold equation at held-out extension-field
points. Also compare the lifted and ordinary evaluators on fresh ladders
with the pin target accounted for separately. Agreement only on fresh
endpoints cannot detect a faulty carry factorization.
