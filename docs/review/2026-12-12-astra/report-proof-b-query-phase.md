# Query phase of the affine opening

Outside prover B, base `a774fe46`, local branch `astra-proof-pb`. This is the Mathlib side of item 3.
The targets are the three clauses in `Batch.lean` and the query and list terms of
`accounting.rs`. The model uses [CWYZ26](https://arxiv.org/pdf/2611.15128) §1.1, Definition 3.1,
Lemma 3.2 and Theorem 4.10. Section 5 folds rows on a common domain. Here each step halves
the domain, so pulling back one lost point costs two positions immediately.

## Obstruction to the literal main-tree hypothesis

There is a quantifier mismatch at `Batch.lean:1279` and `BinPcsVerify.lean`'s `baseFoldOf`.
This observation is a source argument, **unchecked** in the main tree.

* Take the first classical row of `BinPcsShipped.lean`, bitVars 13, folds [1], finalVars 6,
  128 fibers, c = 786433. Commit the all-zero word. Its list consists of zero alone since a
  degree ≤ 128 polynomial vanishing at 191 points is zero. Its canonical final is 65 zeros
  on every challenge, as in `BinPcsVerifySound.constMember`.
* Fix the opening with all 256 base symbols zero, no extension symbols and no siblings.
  Use the actual root of this tree. Take every index 0 through 127 once and repeat index
  zero until there are 463 queries. Sorting and deduplication leave exactly the 128 leaves.
  The full frontier pairs adjacent siblings seven times to give the root. There are no later
  stages, and every folded symbol is zero for every coin pair.
* Even with `pf.final` set to the canonical list, the hypothesis quantifies independently
  over **every** `finalOf`. Choose the constant empty list. `finalCodeword` reads coefficients
  with `getD` default zero. Every layer therefore yields zero, so `queryPhase` accepts this
  different list for every fold coin. No opening differs from the committed leaf.
* With collision flag false, (a) and (c) force every pair bad since 128/128 exceeds
  786433/1048576. Clause (b) forbids that by `row13_level1` and `row13_bound_lt`.
  The challenge space is nonempty. The same opening with the canonical final genuinely
  satisfies the true-fold alternative.

The running `verify` does check `shapeBad` before using `pf.final`. This example concerns the
auxiliary proposition. An adapter can take `baseFoldOf && decide (fin.length = 2^f + 1)`
in a new statement beside the old one and use that check at the call site. No verifier change
is needed. Polynomial equality must also imply equality of **canonical** encodings.

## Extraction argument

The first source checkpoint is `DsigProximity/QueryPhase.lean`. The statements below are
unchecked at this checkpoint. The final check log below supersedes this status.

* `size`, `halve`, `child_injective`, `project_child` express the dyadic index arithmetic.
  Projection divides by 2^i. Each child index determines its parent and low bit.
* `combine_eq_foldPair`, `join_degree`, `join_eval`, `children_agree`, `join_fold` recover the
  exact verifier expression from the even and odd words. For level i+1 of degree d and
  witnesses A,B, form Q = A(q(X)) + X B(q(X)), where q has degree at most two. Its degree is
  at most max(2d, 1+2(d−1)) = 2d. On a shared agreement point both children match the earlier
  word. Folding the code of Q gives the candidate everywhere by the polynomial identity.
* `mem_reached`, `good_size`, `reached_many` use the projections of all passing symbol paths.
  Every good first fiber contributes its full width at level zero. Projection can merge at
  most two positions per step. The reached set at level i therefore has size at least
  ceil(c n_i / 2^20) whenever a c / 2^20 fraction of the fibers pass.
* `pullback` applies nonexceptionality to a candidate missing at most L_(i+1) reached
  coordinates. At the earlier level, each miss projects either to an old miss or to one
  of the at most one unexplained points *inside* the affine agreement set. Thus there are
  at most 2(L_(i+1)+1) = L_i misses. This retains the same trajectories through resets.
* `extract_at` iterates this argument down to the list threshold. `extract` starts at the
  final encoding with no misses. `list_exists` uses `card_le_listBound` on arbitrary finite
  subfamilies, excluding an infinite list by taking l+1 elements. The resulting list is
  complete and fixed before the coins.

For a concrete check take row 13, an eight-dimensional binary subspace of GF(2^320)
containing 1, pairs (x,x+1) and next coordinate q(X)=X²+X. The q images of distinct pairs
are distinct, since q(u)=q(v) forces u+v in {0,1}. With W zero, P zero every trajectory passes
and extraction yields zero. With P=1 none passes, and a nonzero Q on the zero word cannot
reach 191 agreements. A single lost pair costs up to two child positions. At row 24 the
loss at the start is 1022 after nine folds, including six inside the first stage. These
checks exercise domains, merging, the degree limit and the list threshold.

## Challenge and sample counting

At the second checkpoint `QueryCount.lean` is unchecked. `proximity_spec` splits one successful
accounting call into the list and MCA numerators, with the same rejection of invalid levels.
`count_pairs` bounds a union of slices. `adaptive_count` exchanges one coordinate of a sequence
with an independent pair. This involution injects the exceptional sequences times the whole
pair space into sequences with a marked bad pair. Prefix causality is enough for stability
under the exchange. `bad_count` inducts over the actual option-valued fold, adding the per-level
counts. `small_spec` caps the set of good fibers (empty when too large). `repeated` counts
functions from Fin t into that set. This counts the original iid tuple even if the verifier
deduplicates it before opening.

For a two-symbol test of the exchange let the sole marked symbol at coordinate 1 equal
coordinate 0. Exactly two of the four strings pass. Marking the current symbol instead
would pass four and violates stability. In row 13 a fixed set of 96 out of 128 fibers
satisfies the cap and 97 does not. Two draws from the former set pass on 9216 ordered
tuples including 96 repeats. Row 13's one level has an MCA numerator below the pair
space, excluding the whole space as bad. A zero word gives an empty exceptional set
because every eligible candidate agreeing on enough points equals zero.


## Interfaces and local coverage

Third checkpoint, `QuerySoundness.lean`, unchecked here. Exact Lean types are the declarations
`FoldLink` in QueryPhase and `MerkleBinding`, `Rebuild`, `Virtual`, `Valid` in QuerySoundness.
In particular these are hypotheses of theorems and have no global instances.

* For item 2, given `D : Domain s F`, the input `link : FoldLink D` asks for injectivity on
  levels 0..k, a degree ≤ 2 map on each level taking the two children to the parent, and
  a difference of one in the two child coordinates. We also use `charTwo : ∀ x : F, x+x=0`.
  These hypotheses let us **derive** the inverse fold on witnesses. They allow cosets.
* For item 1, the exact field `Valid.binding` is
  `∀ R q, O.accept R q → MerkleBinding O.tree (O.words R) (O.view R q) (O.audit R q)`.
  At each authenticated level this yields agreement of every seen symbol with its committed
  word, or a pair of distinct compared inputs hashing to the same N-byte digest. For the
  extractor, populate `compared` only from this proof and its reference trees. Restricting it
  to the comparison trace is the concrete adapter's responsibility.
* The remaining trace assumptions in `Valid` describe timing, input and final word types,
  and local verifier operations. Inside a stage the virtual word is the fold of the preceding
  word, and every seen virtual value was computed using its two seen children. At a reset,
  only reached entries must be checked against the preceding computation. The final read is
  from the supplied codeword. Words can reset adaptively at roots before the next challenge,
  and opening values and collision evidence may depend on the entire query tuple.
* `read_pair`, `matches_seen`, `samples_pass` prove that in the absence of such evidence
  the sampled fibers pass. The induction at a root uses binding, at an internal position the
  two checked children, and at the final level the direct read. `cover` applies extraction
  if too many fibers pass. `clauses` fixes the complete list before quantifying over
  strategies and bounds the resulting bad coins and good fibers.

Vacuity checks use the row 13 zero tree above with every read seen, equal to its committed
zero, and the compared relation empty or diagonal. Mark the root at 0. The honest execution
can accept every tuple and has no collision. Changing the final word to constant 1 rules
out accepting even a single nonempty tuple under these trace assumptions. An unequal opening
with the same digest must produce an actual compared unequal pair. Marking all positions seen
on the longer row 24, with zero reads and virtual folds, also exercises internal levels.


## Counting the error

Fourth checkpoint, `QueryError` and `QueryAccounting`, unchecked here. All bounds clear the
denominators. `AtMost S p` means |S| p.den ≤ |Ω| p.num. For these rates the denominators
are products of positive powers of two.

* `add_events`, `scaled_union`, `slices`, `first_event`, `list_union` give the elementary
  union and product counts. They do not require disjointness. Two disjoint singletons
  attain 2/4 on a four-element space, excluding a third element. Two slices each allowing
  one of two outcomes attain 2/4 even when the allowed outcome depends on the first draw.
* `passing_bound` counts one credited value among 2^g and t independent query positions.
  `query_error` charges the bad challenges once, including **all** their continuations.
  On every other sequence, outside the list and without an extracted collision, each query
  lies in the capped set. The probability is bounded by e/2^640 + (c/2^20)^t / 2^g.
  The denominator counts all transcripts, including the ones with a collision.
* `interactive_error` adds |L|(K−1+319+2w)/2^320 when the matching event for each member
  has the corresponding per-member bound. H may carry all other independent coins.
  The per-member premise is the separate task addressed by the batch, ring-switch and
  sum-check argument of Batch.lean. No per-member premise enters the outside-list result.
* `level_count` instantiates the existing theorem on the two computed words at every level.
  `query_sound` and `opening_sound` apply these counts and the complete Johnson list. The
  latter uses its actual size, bounded by l. At g=0 this gives the interactive sum in
  `binPcsSoundnessError`. Positive g is an independent sampling model only. This proves
  nothing about grinding in a random oracle or the Fiat–Shamir transformation.

In row 13 at K=1, g=0 the zero-word example permits a matching event supported on one
fixed batching coin (take H to be the field), satisfying the per-member premise. The full
space would contradict the sum, which is below one even using the list cap. For a nonempty
outside-list example make a single child in the zero word nonzero and use final 1.
A suitable choice of the fold coin sends that pair to 1 while all the other pairs fold
to zero. Repeating the exceptional *position* 463 times passes every check, the list is
still just zero (128+1 < 191), and the received words cannot make a nonzero degree ≤ 64
candidate reach 97 agreements. The acceptance probability is positive and far below the
query term. An independent g-bit condition cuts just that sampling count by 2^g.


## Checked part of the obstruction

`QueryCanonical.lean` compiled with Lean v4.36.0, `-j4 -DautoImplicit=false`. Exact output:

```
'DsigProximity.Query.padded_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.canonical_eq' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.no_full_cover' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.row13_strict' does not depend on any axioms
```

* `padded_eq` proves equality for *any* remaining deterministic layers after the copied
  initialization. Use length 128, n=65, the actual bit reversal and identity layers to see
  that even the untransformed arrays coincide. A nonzero first coefficient read at index 0
  would make these arrays unequal.
* `canonical_eq` says equal defaulted reads and equal lengths force equal messages. Two
  length-65 zero lists satisfy it. It excludes a difference at the high coefficient.
* `no_full_cover` proves that the three numerical and coverage clauses specialized to a
  wrong final cannot coexist for a full query set on every coin. This is a contradiction
  lemma. Its arithmetic premises have a joint instance at row 13. With every good bit true
  and bad bit false only the cap fails. With every bad bit true only the bad count fails.
  Equivalently, keeping both bounds, there must be at least one coin on which coverage fails.
* `row13_strict` checks the strict inequalities and query count at the actual numeral in
  `Thm4_10.row13_level1`. In particular the bad bound cannot pay for every challenge.

These statements check the two endpoints of the source argument. They do not formalize
the intervening execution of the concrete Merkle and verifier code.

## Checked index arithmetic

I moved the index arithmetic into `QueryIndices.lean`, imported by `QueryPhase`.
`loss_step` proves L_i=2(L_(i+1)+1) for every actual fold. `meets_threshold` proves the
ceiling subtraction directly over naturals, including saturation. At row 13, 193 reached
points, 2 misses and 191 agreements meet the bound, excluding 190. The projection of
positions 4 and 5 to their common parent 2 illustrates both merging and recoverability of
the low bit. `row24_loss` checks the earlier numerical example including 32768 initial
fibers. A linear loss 2k would give 18 instead of the required 1022.

```
'DsigProximity.Query.Shape.size' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.halve' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.child_injective' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.project_child' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.loss_step' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.meets_threshold' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Shape.row24_loss' does not depend on any axioms
```

## Checked backward induction independent of Mathlib

`QueryIteration.lean` is a second, list-based statement of the core argument, checked with
the kernel library alone. `Iteration.Chain.step` is the exact local consequence needed from
the affine theorem. Given a candidate of degree ≤ d with threshold agreement on the folded
word, it gives a degree ≤ 2d parent folding to the candidate globally. Outside a list E of
length ≤ 1, both children agree whenever the candidate agreed with the fold. This premise
is local to one step. It mentions neither a starting list nor a bound on query acceptance.
`Support` records distinct reached positions, initial density, their parent relation and the
edge equality only on reached positions.

* `child_mem` and `children_length` cover both children with a list of exactly twice the
  length. This holds with duplicates.
* `wide_at` proves that the initial density survives every projection. `enough_of_cover`
  filters the reached positions outside a charged list and proves the threshold.
* `backward` carries a list B covering all misses. Cover the earlier misses by the two
  children of every entry in B ++ E. The result may charge duplicates and still fits.
  `recover` starts from the supplied code with B empty. It gives a single list-eligible
  candidate and equality on the **whole** final word, including positions never queried.

Vacuity check for these statements even with a nonempty exceptional position: take row 13,
one candidate of degree zero, constant-zero code, word differing only on the first pair,
and fold constant zero. The final word is zero, every position is reached, and the step
premise holds with E = [0]. Exactly two children can miss and the starting candidate
agrees on 254 positions. A putative step that also loses a second differing pair fails
the one-position premise. At the threshold, retaining only 97 parents (194 children)
still leaves at least 192 agreements after losing a pair, ruling out fewer than 191.
The zero-code example does not need the fold to be constant as a function if the
selected coin kills the one discrepancy.

```
'DsigProximity.Query.Iteration.child_mem' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Iteration.children_length' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Iteration.wide_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Iteration.enough_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Iteration.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Iteration.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Checked counts on lists

`QueryTuples.lean` uses ordered tuples and List.countP as in the main statement. The
following counts are independent of polynomial and digest types.

* `tuples_length`, `count_all` give |Y|^t and |good|^t with repeats counted. For Y=[0,1]
  and t=2, the only tuple passing the test for zero at both coordinates is [0,0].
* `sum_marked` sums a common bound with an additional allowance only at marked entries.
  For two entries and just the first marked, u=1 and v=2 allow [3,1] at scale one,
  and rule out a total of 5. `adaptive` counts tests on prefixes by induction over a
  list of per-level budgets. With binary coins and caps [0,1] marking only second coins
  equal to the first, it gives equality and excludes three bad strings.
* `union_count`, `member_union` charge a union once per member including overlaps.
  Distinct one-element events in a space of four attain 2/4 for two members and
  coincident events cost only 1/4 in reality.
* `query_mass` sums accepted tuples over challenges. Denote the challenge-pair count by
  den and the sum of the per-step numerators by e. Multiply the numerator of the observed
  probability by den · (2^20)^t. The upper bound is the total number of draws times
  e · (2^20)^t + c^t · den. Only marked challenges escape the sample test. For two
  equiprobable challenges, one marked, two fibers, c=2^19, t=2, five of eight draws can
  pass. Six would exceed the bound.

```
'DsigProximity.Query.Ordered.tuples_length' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.count_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.sum_marked' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.adaptive' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.union_count' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.member_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.query_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Checked composition

`QueryBound.lean` integrates the two checked arguments. The revised split between
`Iteration.Data` and `Iteration.Lifts` lets the received words and folds be defined on bad
sequences too. `Ordered.Inputs` requires only the following facts.

1. One cap per fold and a prefix-dependent pair test respecting each cap.
2. A local `Lifts` witness at each level of an unmarked sequence.
3. A final word encoding a polynomial of the right degree and a fixed list containing
   every close candidate at the start.
4. On accepted samples, either collision evidence for that transcript or equality on
   each reached edge. The more detailed `Rebuild` and `MerkleBinding` interface above
   explains how to obtain the latter from reads.

`pack_project`, `expand_nodup`, `expand_length` count each fiber's disjoint full block.
`mem_reach`, `initial_density` express the reached positions as projections and give the
base density. `find_member` constructs the support and applies recovery. `cap_count` and
`cap_cover` truncate without losing any live off-list tuples. `reduction` therefore bounds
the off-list, collision-free probability by the sum of the MCA term and the query term.
`experiment_length` and `joint_length` count the sample space with any outer list of
independent coins. `charge` adds the per-member charges to the residual once.
`opening` gives the full interactive sum using exactly those counts.

The zero and one-perturbed-symbol examples above exercise both outcomes of recovery.
At row 13 the two positions 2q and 2q+1 repack to q and the 128 blocks are disjoint.
Every matching zero execution allows truncation to the empty set. For the perturbed
word and final 1, the passing fiber has both of its paths and cannot be truncated when
a live tuple repeats that fiber. On a binary pair alphabet, two fiber options and
t=2, the experiment has size eight and with two outer choices the joint space has
size sixteen. The same counting argument with all 2^640 pairs gives the shipped
denominator. For the full sum the matching event supported on one field challenge
above can be charged to the single list member, while a probability-one event
would exceed the bound.

The six iteration checks were rerun after the refactor with identical output.

```
'DsigProximity.Query.Ordered.pack_project' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.expand_nodup' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.expand_length' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.mem_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.initial_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.find_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.cap_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.cap_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.Query.Ordered.experiment_length' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.joint_length' depends on axioms: [propext, Quot.sound]
'DsigProximity.Query.Ordered.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
```
