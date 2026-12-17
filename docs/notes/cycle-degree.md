# Line degree of the recursive cycle

**Degree 80 suffices for a chain and 81 for a tree**, within the envelope
below. A chain has a leaf key and a Step key over a 27- or 28-variable
table; a tree has a leaf, a Step, a Join and a fourth key (kind 3) over a
28-variable table.
The largest term, including the choice among the keys, has degree at most
79 for a 27-variable chain, 80 for a 28-variable chain and 81 for a tree.
These are the values of `Form::degree` in `transition/prefix/cycle.rs`,
and 81 is what `PanZk.Zkvm.CycleSound.budget` charges every round. This is
an algebraic bound on the lifted evaluator on arbitrary lines over
$E=\mathrm{GF}(2^{320})$. It also applies when neither endpoint could
have been produced by a transcript. Two of its three parts are Lean
theorems in `panzk/lean/PanZk/Zkvm/CycleDegree.lean`: the selectors add
exactly two degrees to the keys' own maps (`blend_bounded`,
`maps_bounded`), and every row of the table below is at most 79 inside the
registration envelope (`row_le`, `tableMax_le`), so `tree_degree` gives
`CycleSound.adaptive` its `Bounded 81`/`Bounded 80` premises from
`KeyDegree` of the four keys. `KeyDegree`, that one key's
`Query::evaluate_at` along a line stays within its rows, is the part still
argued here by hand ("Why these degrees hold off the fresh locus"): no
Lean model of the lifted evaluator exists.

The implementation paths below are relative to
[`dsig-sheetpan/src`](../../dsig-v2/crates/dsig-sheetpan/src).

## What the line contains

In `transition/prefix/cycle.rs`, `Maps::at` evaluates the registered
polynomial of every key: two in a chain, four in a tree. For a key $k$,
write $(a_k,w_k)$ for the static correction and weight returned by
`Query::evaluate_at`. The scalar tested at the end is

$$
H_k=w_k+b a_k,\qquad
H_{\rm chain}=H_{\rm base}+u(H_{\rm base}+H_{\rm step}),\qquad
H_{\rm high}=H_{\rm join}+u(H_{\rm join}+H_{\rm shared}),\qquad
H_{\rm tree}=H_{\rm chain}+v(H_{\rm chain}+H_{\rm high}).
$$

The selectors $u$ and $v$, the batching challenge $b$, the query
coordinates and the extra binary powers are each affine in the line
variable. The claimed answer $s$ travels separately. A fresh selector is
a bit: in a tree $u$ and $v$ are the low and high bit of the child's kind
(0 a leaf, 1 a Step, 2 a Join, 3 the fourth key), and each is bound to a
selector word of the Lean gate (`CycleCounter.slotRows4`). At a folded
point every key is evaluated even when a selector lies outside the Boolean
cube. A branch on that value would change the polynomial. A tree's terms
carry two selector factors where a chain's carry one, which is the one
degree a tree adds. $H_{\rm tree}$ is `CycleSound.blend`, the bilinear form
over the four maps.

The lifted call uses empty pins, empty prior claims, four skipped scales,
no supplied link value, no finals, and zero FFT answers. The dynamic pin
**weight** remains. The dynamic pin **target** belongs to `pin_gate` and
does not occur in $a_k$. In particular, charging an arbitrary vector of
child pins to the line would describe a different protocol.

## Registration conditions

Use both keys after `uniform::Shape::apply`, including its spec validation.
The normalized dimensions matter even when a padding row contributes zero.

* The table has $n$ bit coordinates, 27 or 28. Every local segment width,
  including each cross-segment address, matches the layout. The largest
  outer width is at most 31. `Maps::check` refuses a key outside these
  conditions at registration.
* There are $N\le128$ word and extension regions in total. Number them
  from zero, words first. Take $(r,l,p)$ from `spec.link_dims()`,
  including its minima. Require $R=r+l+p\le43$ for the uniform bound.
* Both transcript and squeeze schedules validate and each `lift_width()`
  is at most 16. The radix-4 FFT has 13 final address coordinates and 10
  coefficient coordinates, and in a tree one block coordinate over the two
  children's final codewords. BShout and ring Frobenius are absent.
* The normalized query schedule and three tap indices agree across every
  key of the registration. Require exact consumption of the query, with at most
  `TAPS` slots, and bind unused fresh slots to zero. The fresh power
  constraints bind 7 extra alpha coordinates and 15 each for transcript
  and squeeze. The first coordinate of each ladder is its query tap.

## Per-key calculation

Write $h(j)$ for the popcount of $j$. The scale for index $j$
is the product of the alpha coordinates selected by its set bits. The last
scale is $N+8\le136$, so all indices fit eight bits and $h(j)\le7$.
The table bounds contributions to $H_k$, including the factor $b$
where needed, over a table of $n$ bit coordinates. Take the maximum over
rows and keys, then add **one** for the selector of a chain and **two**
for the selectors of a tree.

| Contribution | Alpha index $j$ | Degree before selectors |
| --- | --- | --- |
| Word or extension algebra, including cross terms | $4+i$ | $h(j)+n+2+\mathrm{outer\_vars}_i$ |
| Extension tail | $4+i$ | $h(j)+n-3+\mathrm{segment\_vars}_i$ |
| Static links and dynamic pin weight | $N+4$ | $h(j)+n+1+R$ |
| FFT codeword, coefficients | $N+5,N+6$ | $h(j)+n$, and one more with a block coordinate |
| Transcript, including public target | $N+7$ | $h(j)+n+\mathrm{lift\_width}_{tr}$ |
| Squeeze | $N+8$ | $h(j)+n+\mathrm{lift\_width}_{sq}$ |

For a 27-variable chain the bounds **including** selection are 68, 59, 79,
35, 51 and 51 respectively. A 28-variable chain adds one to each (the
tail, whose segment may also be one wider, adds two): the link row gives
80. A tree adds one more for its second selector: 81. The link row is the
largest in every case and it is the only one near the registered degree.
The wider envelope $R\le53$ gives 89 for links of a 27-variable chain, so
keep the degree and registration guard in sync. The tree registered for
the payment shards (`panzk-zkvm` test `cycle_merge`) has $N=75$ and
$R=11+13+8=32$: its link scale has index 79 with five set bits, so its
own link bound is $5+29+32+2=68$. At $N=36$ the link scale has index 40 with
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
and a word or slot address. The segment selector completes the $n$ table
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
$(n-m)+6+2(m-6)+3=n-3+m$.

**Links.** In `unified.rs`, `link_weight` costs at most $R+n-6$ for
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
$Q$ has at most $D-1$ coefficients. At the registered degree $D$ (80 for
a chain, 81 for a tree), `line_poly::prove` needs $D+1$ distinct subfield
samples, each one evaluation of every key, and the gate binds $D-1$
coefficients. A Step folds once. A Join folds three times: each child's
carried claim with the fresh claim of its verification, then the two
results (`CycleSound.Fork`). The only interpolation inverses are differences of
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
