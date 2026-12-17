# Certifying a whole answer from the comparisons that matter

**Eight shared signs force one 64-token answer. Fourteen force the
other.** This holds on the two published [Bonsai 27B reranker
runs](bonsai-engine.md), including the original solver's refusal rule.
Fix those leading signs to the corresponding test release. Every setting
of the remaining 120 or 114 signs produces the same decisions. The
argument uses the public features of the actual prefixes. It does not
predict which signs will matter on another prompt.

The [executable](../../../scripts/epoch27/syndropil/observable_budget.py)
also solves the inverse problem. For each **fixed answer**, it derives a
small Boolean predicate on all 128 signs. The literal 15-step decision
rule uses 11 and 206 binary branch nodes. This could remove thousands
of private numerical comparisons from the [proof](adapter-proof.md).
Public 27B replay and a proof linking the signs to the enrolled release
are still required. These are exact predicate sizes, with no new proof
timing.

The [stock model experiment](#stock-heads-share-a-budget-across-time)
below keeps the ordinary greedy head. It has a different conclusion.
Exact measurements on both sides of a time interval can make the
middle cheaper to certify, provided a bound on the changes in score
error is available.

## A scalar at the boundary of the ring

The existing rule takes a sorted list of 128 quantized public scores u,
with u₀ = 127. Its exact equilibrium x satisfies

    xᵢ = max(0, 256uᵢ + dᵢ x_{i+1}) / 2       indices modulo 128

where each sign dᵢ belongs to a rank and is reused on every draw. The
map contracts the maximum norm by at least a factor two. Put H = 32,512.
All coordinates lie in [0,H]. Also max x ≥ H/3, since 2x₀ ≥ H − max x.
Make a public backward pass with U₁₂₈ = H and

    Uᵢ = max(0, 128uᵢ + ceil(U_{i+1}/2)).

These bounds cover the fixed point and every floored iterate from zero
by induction. Starting the pass with zero would erase the real
connection from rank 127 to rank 0.

Fix the first k−1 signs. The first k coordinates now depend on a **single
scalar** z = d_{k−1} x_k in [−U_k,U_k]. Compute these coordinates twice,
at the two endpoints. Multiplying by 2ᵏ first keeps every division exact.
For i < j < k, xᵢ is a monotone function F of xⱼ with Lipschitz constant
at most 2⁻⁽ʲ⁻ⁱ⁾. Consequently F(t)−t decreases strictly in t. And xⱼ is
monotone in z. Thus **both extrema of every pairwise difference occur at
the two endpoints**, even across a change of active rectifier. The two
endpoints need not be realizable by any sign suffix. Safe enclosures suffice.

* Force a claimed winner c < k if it wins strictly at both endpoints
  among retained ranks and every omitted cap is below either H/3 or
  the smaller endpoint value of c.
* Reject if 3U_c < H, if both endpoint values of c are below H/3,
  or if a single retained rival ties or beats c at both endpoints.
  Endpoint comparisons require c < k.
* Otherwise branch on the next sign. Keep the same branch for every
  unresolved draw. A failed bound alone never excludes a sign string.

The two endpoint vectors share their incoming scalar. Comparing the
smaller endpoint of c with the larger endpoint of each rival loses
that correlation. For the actual signs, summing the first sufficient
prefix length over the 64 draws costs **119 → 105** for v1 and
**184 → 177** for v2 by retaining it. The largest lengths stay 8 and
14. Those counts measure signs used per row, with repetitions. The
farthest dependency of the actual answers occurs on zero-based draws
29 and 48.

## One predicate for all 64 decisions

Reconstruct every input from the claimed tokens, starting from the real
prompt and initial state. The reranker starts fresh on each draw. It
writes only the chosen ID back to the public model. An accepted sign
string therefore induces the very histories used to build its feature
rows, by induction. If a sign string fails, its first disagreement or
refusal suffices. No suffix after that disagreement is used as a valid
counterfactual execution. A hidden state crossing the cut would change
this argument, as the [cache substitution](../trajectory.md#one-wrong-state-five-more-right-tokens)
shows.

Start with the empty sign prefix. Remove already forced rows from further
work on that branch. Stop on one impossible row or when all are forced.
The resulting leaves partition **all 2¹²⁸** strings. Every branch closed
on these releases. A depth limit in the program causes an unresolved
case to fail the test. On other answers branch count can be exponential.

| Strict equilibrium predicate | v1 | v2 |
|---|---:|---:|
| Sign branch nodes | 15 | 22 |
| Row tests including internal branches | 287 | 295 |
| Lengths of accepted prefixes | 8, 9, 11, 12, 13 | 13, 14, 15, 18 |
| Fraction of all sign strings accepted | 55/8,192 | 57/262,144 |

This is both a compression result and a disclosure boundary. The public
answer alone rules out every sign string outside that fraction. The
predicate is derived from public rows and choices. Exposing which
accepting path the registered model takes could disclose additional
information.

## Keep the solver's refusal rule

The [existing generator](../../../scripts/epoch27/trajectory_adapter.rs)
takes 15 simultaneous updates from zero, flooring each half. It requires
a strict gap greater than 2R where R is the largest absolute integer
residual r = 2y − G(y), and G is the numerator in the fixed-point map.
Passing implies the exact equilibrium winner by contraction. The
converse can fail.

Here is a uniform shortcut for the finite calculation. The maximum
step size is at most H/2 on the first step. Each next step is bounded
by the ceiling of half the previous bound. Thus step 15 changes each
entry by at most one. Since 2y₁₅ − G(y₁₄) is −1 or 0 coordinatewise
and G is nonexpansive, every residual belongs to [−2,1]. A floored
interval pass therefore needs only a gap greater than four, or a
direct check such as a forced vector with zero residual.

Five pairs of a row and an accepted prefix remained. Enumerate only signs
whose coordinate **and** successor can both be nonzero, keeping earlier
signs fixed. The code uses the same 15 updates and the actual R. This
includes d₁₂₇ when needed. All other rows in that prefix already pass.

| Seed | Draw, zero-based | Prefix signs | Accepted completions / tested |
|---|---:|---:|---:|
| v1 | 29 | 11 | 16 / 16 |
| v1 | 29 | 12 | 0 / 8 |
| v1 | 29 | 13 | 0 / 4 |
| v2 | 43 | 15 | 16 / 16 |
| v2 | 48 | 18 | 17,098 / 65,536 |

In the last case all completions have the same strict equilibrium
winner. The finite predicate distinguishes them. Dropping a refusal
because the idealized solution looks correct would change the service.

Merge identical branches and skip signs with identical children. In
increasing rank order the finite predicates have **11** and **206**
nonterminal nodes. Their accepted fractions are 13/2,048 and
1,843,557/8,589,934,592. Both archived test releases pass. Flipping
their first sign fails. Replacing the last v2 ID 369 by the actual
rank-one candidate 9149 fails against the same public features.

A binary branch with hidden bit d and child results a,b costs at most
one multiplication, a + d(b−a), given constrained bits and public
wiring. Evaluate **all** nodes with the registered signs, then require
the root. Only a client who independently reconstructs the predicate
can trust this substitution. Bind the full answer, feature replay,
release, prompt and job. Keep all 128 signs bound even when a given
answer uses fewer. The result covers the answer or the specified
generator, as selected above. It does not prove possession of a
particular iterative trace. Predicate construction and replay are
public work, including the 65,536-case enumeration. For a short proof
on a new answer one can cap branching and retain the existing residual
relation for undecided regions if that is the agreed contract.

## Stock heads share a budget across time

Consider a proposed trajectory and a reference evaluated on the same
claimed prefixes. At draw t let eₜ be the difference of **post-rounding**
score vectors, after removing the common mean. Shifting before a
floating-point cast can change ties. Assume e₀ = 0 as a bookkeeping
origin and suppose one can certify

    Σₜ ‖eₜ − eₜ₋₁‖² ≤ E.

If eₐ = e_b = 0 at two verified anchors, an interior draw needs a
positive proposed margin mₜ satisfying

    mₜ² > 2E (t−a)(b−t)/(b−a).

Without a right anchor replace the fraction by t−a. Indeed the energy
on the two subintervals is at least
‖eₜ‖² (1/(t−a) + 1/(b−t)) by Cauchy. The squared norm of a pairwise
contrast is two. The bound is sharp for a linear rise then linear fall
along the deciding pair. No union penalty applies when every decision
uses the same deterministic bound. Equal IDs never reset e. Two errors
both equal to (−1,1) preserve a gap of three and reverse a later gap of
one despite zero second increment.

If the anchors instead reveal nonzero errors, interpolate their vectors
linearly and subtract that interpolation before applying the test.
Recenter the proposed scores accordingly. The residual energy budget can
deduct ‖e_b−eₐ‖²/(b−a) for each disjoint anchored segment by telescoping
the cross term. Neither a matching token nor a known winning score gives
these vector anchors.

For [72 portable decisions](../epoch27-teacher-exact.json), use the
recorded clean gaps as proposed margins and try a common hypothetical E
per 24-token trajectory. Each paid anchor is assumed to establish zero
centered discrepancy. The table counts the **minimum** number of such
anchors for the stated test. Forward-only anchors the first failure.
With two-sided checking, first attempt the whole unanchored suffix,
then take the farthest feasible next anchor. Moving the left anchor
forward only decreases the factor at later times, so the farthest
feasible step can replace any shorter first step without increasing
the remaining count. The program also checks every possible split by
dynamic programming.

| E per answer | Forward only | With future anchors |
|---:|---:|---:|
| 1/64 | 6 | 6 |
| 1/16 | 10 | 8 |
| 1/4 | 15 | 13 |
| 1 | 21 | 17 |
| 4 | 30 | 29 |
| 16 | 43 | 36 |

These counts price **conditional evidence**. The cost of producing it
remains unknown. A future anchor helps delayed verification of a proposed
block. Online generation still has to pick the next ID. The reference
must follow all claimed IDs with its own authentic KV and recurrent
state. No bound of this cost on stock trunk errors is known. Establishing
the discrepancy energy by recomputing every reference score would
already decide the answer. In particular, the [synthetic lossless
inequality](../global-minimum.md) cannot be assumed for this trunk.

As a falsifier, the separate [native comparison](../epoch27-vulkan-varied.json)
has two disagreements over 288 teacher-forced draws. The rival gained
about 0.07916641 logits relative to the winner at coffee draw 20 and
0.04007148 at garden draw 2, one-based. With only the initial anchor,
these observed pair changes imply E of at least about 0.00015668 and
0.00040143 respectively, by the forward bound. Common-mode cancellation
cannot remove either change. Later teacher-forced agreement does not
repair the divergence.

## Reproduction

Run `python3 -B scripts/epoch27/syndropil/observable_budget.py` with
NumPy. The [numerical fixture](../../../scripts/epoch27/syndropil/observable_budget.json)
contains each adapter's chosen ID, rank and 128 public feature bytes as
signed integers. The stock entries contain chosen ID and the printed
ten-decimal gap scaled by 10¹⁰. The test subtracts one unit before using
a margin, checks every greedy ID and reproduces all [menu threshold
counts](../../../scripts/epoch27/decision_menu.json) for draws with a
challenger. Neither a copied feature file nor this numerical fixture
authenticates a live model run.

To compare the reduction directly, append
`--compare BUYER_V1 BUYER_V2 STATIC_CSV ORACLE_CSV` using the two
[pinned replay files](bonsai-engine.md#reproduction) and the [entropy
experiment](../entropy-head.md) outputs from `entropy_head.rs` with
and without cluster files. This checks the two full SHA-256 pins and
agreement of the greedy results in all five arms before comparing the
reduced bytes. The archived files passed this check on the Mac.
