# Proof A · merged openings and the affine fold

Base `a774fe46`. Local branch `astra-proof-pa`. The new modules belong to
`dsig-v2/lean-proximity/DsigProximity`. This report concerns items 1 and 2 only.
The existing verifier and the hypothesis in `Batch.lean` stay unchanged.

## Initial obligations (unchecked at entry)

* In `BinPcsVerify.lean:427–465` the positive-height branch checks the last index
  and takes the first digest after the climb. A proof for an arbitrary opened
  leaf must show strict order survives partner merges, that every reached index
  stays on the right level and that the last level contains only one node.
  A collision must identify actual distinct inputs from that computation and
  the comparison tree. A global absence-of-collisions premise is unusable.
* In `BinPcsVerify.lean:365–424` the normalized coordinate changes after every
  step. In [CWYZ26 §§1.1, 3–5](https://arxiv.org/pdf/2611.15128) the relevant
  polynomial identity has witness degrees at most d and d−1. The degree-d
  coefficient created by multiplying the odd part by the variable must survive.
  The row-folding theorem in §5 uses another combiner and a fixed domain.
* The code uses a finite array of twiddle lists. At the last FFT layer
  the recursive evaluation is constant, so the proof must avoid assuming
  an additional available normalization there. I will check this boundary
  and the zero-height Merkle branch separately.

## 1. MergedOpening.lean · checked with Lean 4.36.0

The copies follow `BinPcsVerify.lean:427–465`, the heap layout and sibling order of
`dsig-field/src/merkle.rs::root_from_opening_n` and the two hash calls of
`dsig-binfield/src/pcs.rs:2489–2494`. I used the xor identity in the queue proof
(`SemVmQueryPhase.lean` §6). Here the accepting run itself gives the bounds
and order. The digest type is a vector of N bytes, including N = 48 and 50.
The unused fallback of `headD` is width-correct.

* `climb_spec` proves that strictly ordered input gives strictly ordered output,
  every output has an input child and every child reaches its parent with
  precisely the sibling computed by `sibling`. For a merge, order and xor force
  the left child to be even. Otherwise the next parent is strictly larger.
* `opening_path` gives the in-range index, exact path length and returned root
  for each member. The last-index guard bounds every leaf by order. Divide the
  shifted index by two at each level. Its parity matches the unshifted index
  until the top, where order and the interval [1,2) force the reached item to
  be the head. Height zero uses the verifier's singleton check.
* `treePath_length` and `tree_path` give the corresponding length and root of
  the committed subtree, starting at any level. `scan_collision` compares two
  equal-length paths from distinct digests to the same root. At their first
  meeting the incoming pairs differ in the component selected by the index.
* `tree_binding` gives equality with the committed fiber or a certificate
  indexed by that fiber and opening. `fiber_binding` gives an existential
  result of the executable `extract`, two distinct byte inputs with equal
  output under the same tag. Positive fixed symbol widths make flattening
  injective. Both children have the same fixed digest width, so their ordered
  concatenation is injective too. The function parameter is the N-byte
  sponge, with tags 0x1A and 0x1B. The proof starts at serialized symbols
  (8 and 40 bytes in `hashLeafGf` and `hashLeafExt`). The theorem applies to
  any sponge. It makes no assertion about finding a collision in TurboSHAKE.

**Vacuity checks.** `honest_and_changed` opens indices 0,1,3 of a four-leaf
tree. The sole supplied sibling belongs to 3. Replaying 1 uses a merged
sibling at both levels. The honest opening returns no witness, even with a
deliberately constant internal hash. Changing 1 to 7 still opens that root,
and the exact output is (0x1B, [0,7], [0,1]). Missing and extra siblings both
fail. `leaf_tooth` forces the other branch at height zero, with [0,5] and [0].
These are also instances for the path and scan statements. Unequal-length
paths or arbitrary unrelated collisions cannot satisfy the stated replay
equalities.

```text
'DsigProximity.MergedOpening.climb_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.opening_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.treePath_length' depends on axioms: [propext]
'DsigProximity.MergedOpening.tree_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.scan_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.tree_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.fiber_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.honest_and_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.leaf_tooth' depends on axioms: [propext, Quot.sound]
```

## 2a. AffineArrays.lean · checked with Lean 4.36.0

The index proofs factor the computing verifier into two recursions, with
twiddle values as parameters. `BinPcsVerifyEval.lean:529–551` justifies
expressing scalar multiplication in the extension and transporting sums
and products. Compare `pcs.rs:2510–2537,2578–2595`.

* `rev_lt` and `rev_children` show that the copied bit reversal fits
  and that the two consecutive child blocks select bit-reversed offsets
  differing by exactly 2^s. E.g. the 3-bit reversals of 2 and 3 are 2 and 6.
* `finalCodeword_code` proves every in-range array read equals the recursive
  butterfly code. At layer s the block b represents coefficients at
  rev(b,s) + 2^s j. This holds for any list with the verifier's zero
  default, including a final high coefficient. Positive log inverse rate
  ensures the layers fit. With fv = 1, rate = 1 and [0,0,1], the top
  coefficient enters the even half. Dropping it changes the pair with
  next coordinate 1.
* `foldFiber_word` proves the copied array loop agrees with iterated
  whole-word folding if the given consecutive block agrees, with no
  constraints on the rest of the word. For q = 1 and k = 2 its first two
  pairs are 2 and 3, followed by pair 1. At k = 0 the single value is
  returned. Both cases exclude an implementation that always starts at
  global pair 0. These statements include no algebra assumptions.

```text
'DsigProximity.AffineFold.rev_lt' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.rev_children' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.finalCodeword_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.foldFiber_word' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Domain and polynomial argument · unchecked at this checkpoint

The next three modules are included here while the dependency cache is
being fetched. The checked status and axiom outputs will be appended below.

* With initial binary sums injective, divide the tail by the leading
  vector, then apply S(x) = x²+x. Equal images would imply equal arguments
  or arguments differing by one. Reinserting a zero or one bit contradicts
  initial injectivity unless the remaining bits coincide. This proves
  injectivity by induction and justifies every required inverse.
* The coordinates at the next level are Y = S(X)/a, where a is the next
  leading unnormalized vector. Hence X² = X + aY. For p = e(Y)+Xo(Y),
  Xp = aYo(Y)+X(e(Y)+o(Y)). Apply this recursively to the odd stream.
  Each trailing zero in the output index takes one scale factor, then
  an odd index adds the two source terms. At the top only a single term
  survives, the former last low coefficient times the scale product.
* A fold at (α,β) sends e(Y)+Xo(Y) to e(Y)+(α+βY)o(Y). At input degree
  at most 2d the respective bounds d and d−1 make the output degree at
  most d. Both members of a pair have the same Y and differ by 1 in X.
  Their sum recovers o(Y). Inducting over the number of folds gives the
  full fiber statement and comparison with the zero-padded final array.
  This does not derive a distance bound for arbitrary received words.

## 1b. Whole-opening extraction · checked

`opening_binding` compares the entire list of indexed claims with W. It
proves either all payloads match and `extractOpening` returns none, or the
function returns a tagged pair of unequal bytestrings hashing equally. It
uses `find?` to locate a mismatch and needs no supplied dishonest index.
`supplied_tooth` leaves 0 and 1 intact and changes 3 to 8, so the first
meeting has the supplied sibling on the left. It yields [2,8] and [2,3]
and the unchanged proof yields none.

```text
'DsigProximity.MergedOpening.opening_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.supplied_tooth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2b. AffineBinary.lean · checked

`binary_bits` reconstructs an index below 2^d from the images of 1,2,4,…
under any zero-preserving map taking xor to addition. The inductive step
shifts the encoder left and restores the low bit with xor.
`binary_independent` infers independence from injectivity on that range.
`word_basis` specializes to the exact power-of-two reduction in
`GF2_64.ofNat` and xor in `GF2_64.add_val` (BinField/GF2_64.lean:39–49),
for d ≤ w and any injective additive representation of w-bit words.
This removes the need for a per-row inverse computation on the Mathlib side.

For w = 2, the four words 00,01,10,11 encode 0,1,v,v+1 over
F₂[v]/(v²+v+1). In particular the sum at index 3 must be v+1 and
cannot equal the sum at index 1. The cap is essential since the image
of bit 2 in two bits is zero.

```text
'DsigProximity.AffineFold.word_basis' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.binary_bits' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.binary_independent' depends on axioms: [propext, Quot.sound]
```

## 1c. MerkleBytes.lean · checked

This closes the serialization boundary left in §1. `le_roundtrip` proves
the copied `leNat` decodes the first d little-endian bytes of a value below
256^d. The head is n mod 256 and the remaining list encodes n div 256.
`gf_inj` and `gf_fiber_inj` give injectivity for a 64-bit word and a whole
fiber. `ext_inj` and `ext_fiber_inj` use the same argument with five limbs
and a fixed 40-byte boundary. `gf_binding` and `ext_binding` state the
per-index result directly for lists of words or lists of five-limb elements,
respectively. The witness still consists of the tagged inputs to the sponge.

**Vacuity checks.** At height zero any word list opens its own hashed leaf
with no siblings. For the constant sponge, changing the first word from
0 to 2 or the last of five limbs from 0 to 2^56 preserves that root and
forces two different serialized inputs at tag 0x1A. `byte_order` evaluates
0x0100000000000002 and checks that moving the bit of weight 2^56 between limb 4 and limb 0 changes the last byte.
For the bound in `le_roundtrip`, d = 1 and n = 255 succeeds. At 256 one
byte would lose the high digit.

```text
'DsigProximity.MergedOpening.Wire.byte_order' depends on axioms: [propext]
'DsigProximity.MergedOpening.Wire.le_roundtrip' depends on axioms: [propext, Quot.sound]
'DsigProximity.MergedOpening.Wire.gf_inj' depends on axioms: [propext, Quot.sound]
'DsigProximity.MergedOpening.Wire.gf_fiber_inj' depends on axioms: [propext, Quot.sound]
'DsigProximity.MergedOpening.Wire.ext_inj' depends on axioms: [propext, Quot.sound]
'DsigProximity.MergedOpening.Wire.ext_fiber_inj' depends on axioms: [propext, Quot.sound]
'DsigProximity.MergedOpening.Wire.gf_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.MergedOpening.Wire.ext_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2c. AffineDomain.lean · checked

* `twiddle_bits` identifies the copied zipIdx loop with a binary sum in
  the normalized tail. `point_bits` reads a whole coordinate as the
  current shifted binary sum divided by the current leading vector.
  `zero_offset` specializes it to `BinPcsVerify.twiddle` exactly.
* `independent_advance` and `raw_independent` prove the induction in the
  argument above, and `lead_ne` gives the nonzero denominators.
  `point_injective` is injectivity on the actual index range at every
  stored row. No injectivity is asserted for out-of-range labels.
* `table_valid` proves the requested identity for every index, including
  both parities. Its scale at s is the head of the next unnormalized
  basis. It uses only the initial basis hypothesis and a row count no
  larger than the initial dimension. The offset recurrence agrees with
  `pcs.rs::Subspaces::on_coset`.

**Vacuity checks.** For the two-vector example above the first row is
0,1,v,v+1. The second is 0,1, since v²+v=1. The two distinct points
v,v+1 must both map to 1. A map sending either to 0 is excluded.
Translating by v instead sends the first pair to v,v+1. The arguments
are independent of the offset, including offsets outside the span.
For [1,1] the initial indices 1 and 2 coincide and the next head is 0,
illustrating why the hypothesis cannot simply be dropped.

```text
'DsigProximity.AffineFold.zero_offset' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.twiddle_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.point_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.independent_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.raw_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.lead_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.point_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2d. AffinePolynomial.lean · checked

The checked results below supersede the earlier unchecked checkpoint.
In the following, d = 2^m. The use of m+1 levels for d+1 slots is deliberate.

* `even_interleave`, `odd_interleave` recover the two streams.
  `timesY_zero`, `timesY_gather` and `timesY_high` give all three cases
  of `pcs.rs::times_y_ext` and the carry. At x = 2^r(2j+1), r < m, the
  output is the product of the first r scales times c[x−1]+c[x+2^r−1].
  At x=d only the scaled c[d−1] contributes. For the odd-stream gather
  substitute c[j] = original[2j+1].
* `timesY_bound` takes support below d to support at most d. `fold_bound`
  takes support at most 2d to at most d. `fold_high` gives precisely the
  old high slot plus β times the next scale product times c[2d−1].
  Thus an existing high term participates in the next fold.
* `eval_join` expands the two-stream composition in the polynomial ring.
  `join_degree` takes degree bounds d,d−1 to 2d for d positive.
  `novel_degree` bounds ordinary polynomial degree by any support bound.
  `timesY_poly` proves equality with multiplication by X as polynomials.
  `fold_polynomial` proves the degree bounds d,d−1,d and the polynomial
  identity e+(α+βX)o. The only nonzero scales needed here are the m
  subsequent ones used by the coefficient recurrence.

**Vacuity checks.** Over F₄ with a=1, p=X has low slots [0,1].
Multiplication returns [0,1,1] since X²=X+Y. At v this is v+1, unequal
to v. For a longer example let m=2, both scales 1, and c[3]=1 with all
other slots zero. Entry 2 reads c[1]+c[3]=1, the high slot 4 is 1 and
entry zero vanishes. This gives a nonzero even gather and carry. With
c[4]=c[3]=1, α=0, β=1 the one-fold high slot cancels to 0. In the
degree statements e=Y^d and o=Y^(d−1) attain the respective bounds,
and the lift has degree exactly 2d when its quotient scale is nonzero.

```text
'DsigProximity.AffineFold.even_interleave' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.odd_interleave' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.timesY_high' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.timesY_gather' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.timesY_zero' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.timesY_bound' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.fold_bound' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.fold_high' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.eval_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.join_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.novel_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.timesY_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.fold_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2e. AffineFoldLink.lean · checked

* `code_eval` and `finalCodeword_eval` complete statement (a). In the
  last stored row the two remaining subpolynomials are constants.
  This is why there is no extra nonzero-scale assumption at the bottom.
* `lift_pair` recovers the two values and a degree-2d bound for any
  witness pair of degrees at most d,d−1. `pair_algebra` recovers the
  affine combination from these values. `foldPair_eval` is (b). It
  requires agreement at the queried pair only.
* `iter_bound` preserves the high-inclusive bound after k folds.
  `iterWord_eval` gives the full evaluation word, and `foldFiber_eval`
  gives (c) for any block with the right length and local values.
  `fiber_final` combines (a)–(c) with the computed table, the global
  pair indices and a sent list of **exactly** 2^m+1 coefficients, at
  log inverse rate r>0 and dimension s+k+m+r. It works for any coset.
* `line_injective` and `line_bound` need only two unequal pairs. If
  their sums agree then equality of the folds forces identical pairs.
  Otherwise two agreeing challenges with a common β must have equal α.
  Thus there are at most |F| agreeing challenges. This is a cardinality
  bound on a single pair, with no independence or transcript claim.

**Vacuity checks.** The next section gives the two-point local check and
the final comparison. For the line bound take x=0, y=1 and pairs (0,0)
and (0,1). Agreement occurs exactly at α=β in characteristic two, reaching
the bound. Taking (1,1) as the second pair gives zero agreements. For
`lift_pair`, e=0 and o=1 produce the two distinct points themselves.

```text
'DsigProximity.AffineFold.code_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.finalCodeword_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.lift_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.pair_algebra' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.foldPair_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.iter_bound' depends on axioms: [propext, Quot.sound]
'DsigProximity.AffineFold.iterWord_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.foldFiber_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.fiber_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.line_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.line_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2f. AffineChecks.lean · checked examples

The file constructs F₄ by explicit addition, multiplication and inverse
tables and proves the field laws and characteristic. `basis` verifies
binary independence. `coordinates` gives a valid two-row table and
the nontrivial twiddle v, next point 1 and scale 1. `tooth` evaluates
P=X at [0,1,v,v+1] and folds the second fiber at (0,1). Both the pair
and the array loop give 1, matching the folded coefficients [0,1].
Changing the right value to v gives v, while dropping the high slot
changes the reference evaluation to 0. `high_tooth` independently
checks the X² computation in §2d at v. The computations use kernel
reduction, including the final array reads.

```text
'DsigProximity.AffineFold.Checks.basis' does not depend on any axioms
'DsigProximity.AffineFold.Checks.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Checks.tooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Checks.high_tooth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2g. AffineVanishing.lean · checked against copied ArkLib formulas

`Ark.product_step` splits the defining product over binary sums in half.
Toggling bit s translates the second half by β_s. `Ark.proportional`
identifies that product W_s with a common nonzero multiple of the
unnormalized offset transform at level s. The multiplier starts at 1
and becomes W_s(β_s)² on passing to s+1. Cancelling it proves
`Ark.normalized_eq` and `Ark.quotient_eq` for the explicit product
and quotient formulas of BinaryBasefold.Algebra at 3470fb83.

`Ark.point_eq` identifies Dsig position i at step s with ArkLib's
`domainPoint` at coordinates k≥s given by bit k−s of i, plus
W_s(offset)/W_s(β_s). `Ark.twiddle_eq` specializes this to the
zero-offset even positions 2j. These are identities with named copies,
so no ArkLib protocol or scalar folding theorem is an assumption.

**Vacuity checks.** For β=[1,v] as in §2f, W₀(X)=X, W₁(X)=X(X+1),
W₁(v)=1. The level-zero quotient must send v to 1. Reversing bits
would give twiddle(0,1)=1 instead of v. A nontrivial normalization is
visible for β=[v,1], still independent. The first twiddle is v+1 and
W₁(1)=1+v, while the quotient coefficient v²/(1+v) is 1. This checks
the cancellation of the common factor even when it is not 1.

```text
'DsigProximity.AffineFold.Ark.twiddle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Ark.product_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Ark.proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Ark.normalized_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Ark.quotient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.Ark.point_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 1d. RebuiltFiber.lean · checked

The earlier Merkle proof starts with the leaves. This additional lemma
covers the omitted inner symbols before they become leaves. The copies
of `dedupSorted`, `chunks`, `fill` and one step of `rebuildGo` are from
`BinPcsVerify.lean:72–83,497–526`.

* `sorted_zip` passes strict order of the previous query indices to the
  index/fold list of equal length. `verifier_leaves` gives the exact
  equality between the verifier's separate hash then zip and hashing
  the indexed blocks reconstructed here.
* `fill_length` counts the produced symbols. `fill_hit` says that an
  ordered position list containing i uses its known value there. The
  proof keeps it through every preceding dropWhile. `rebuilt_hit`
  follows it through right shift, deduplication and chunking, giving the
  block at i div 2^k and slot i mod 2^k. This holds for any default and
  sent list. The verifier independently checks the sent length.
* `rebuilt_binding` states that for each such previous fold, acceptance
  of the current Merkle check against the root of W implies either that
  W has that exact symbol at that slot or that the opening and W yield
  the stated sponge collision. W is the commitment in block form.

**Vacuity checks.** `two_blocks` rebuilds [10,7,12,9] and [14,15,8,17]
from known positions 1,3,6 and five sent symbols. The two hits in the
first block must not consume sent data. For the typed instance take
these numbers in limb zero, use the two blocks as W, open both leaves
at height one with no siblings, and the honest branch applies. Changing
the committed entry at position 3 while retaining the opening with a
constant sponge forces a collision on the new block's serialization.
The result is local to one stage and a sorted list of previous folds.

```text
'DsigProximity.RebuiltFiber.fill_length' depends on axioms: [propext]
'DsigProximity.RebuiltFiber.fill_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.RebuiltFiber.rebuilt_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.RebuiltFiber.rebuilt_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.RebuiltFiber.sorted_zip' depends on axioms: [propext, Quot.sound]
'DsigProximity.RebuiltFiber.verifier_leaves' depends on axioms: [propext, Quot.sound]
'DsigProximity.RebuiltFiber.two_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2h. AffineUnique.lean · checked

`Batch.lean` compares lists, while the proximity witnesses are ordinary
polynomials. There are two steps to using the fold link in that direction.

* `join_unique` recovers e and o from their lift at any nonzero scale.
  If two odd parts differ, an equality of lifts would equate a polynomial
  of even degree with a nonzero polynomial of odd degree. Composition with
  the quadratic is injective. `novel_unique` applies this recursively to
  recover all 2^n input slots at depth n. In the last split the two parts
  are constants, so no last scale is needed.
* `exists_unique_coeffs` gives every degree ≤ d polynomial over a finite
  field a unique coefficient function supported on [0,d], for d < 2^n.
  The map from those d+1 slots to the d+1 ordinary coefficients is an
  injective endomorphism of a finite set and hence onto.
  `fold_lift` shows that if such a representation denotes a lifted pair,
  its computed fold is precisely that pair's given affine combination.
  `final_unique` converts polynomial equality to equality of the sent
  lists when both lengths are 2^m+1.

**Vacuity checks.** At scale 1, e(Y)=Y and o(Y)=1 lift to X² in
characteristic two. Its unique low-to-high list at m=1 is [0,1,1],
as the computation in §2f also tests. The one-step fold at (0,1)
is zero, ruling out an output of Y alone. If the first scale were
zero, the quotient would be zero and [0,0,1] would represent zero
along with [0,0,0]. Without the length check appending a zero would
preserve the polynomial while changing the list.

```text
'DsigProximity.AffineFold.exists_unique_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.fold_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.join_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.novel_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DsigProximity.AffineFold.final_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Final checks and scope

All eleven modules above passed Lean 4.36.0. The early unchecked
entries record work in progress. Every one of the 80 printed statements
also passed a combined `#assert_std_axioms` run over the compiled modules.
I used the command implementation from `Dsig/Tactics/StdAxioms.lean`
in a temporary 4.36 driver, excluding its self-tests. The distinct axiom
names were `propext`, `Classical.choice` and `Quot.sound`.
The printed lines in this report came directly from the per-file logs.

For a selective recheck under `dsig-v2/lean-proximity`, use the pinned
Mathlib cache (fc4f59e5), set `LEAN_NUM_THREADS=4`, put a fresh output
directory and the dependency library directories on `LEAN_PATH`, and
create `DsigProximity` under the output directory. I ran
`lean -j4 -DautoImplicit=false -o <out>/DsigProximity/<module>.olean DsigProximity/<module>.lean`.
One valid order is MergedOpening, MerkleBytes, RebuiltFiber, AffineArrays,
AffineBinary, AffineDomain, AffineVanishing, AffinePolynomial,
AffineFoldLink, AffineChecks, AffineUnique. I used an isolated cache
extraction for the proof runs while the shared cache fetch was running.
I built only these proof modules.

**Use in the reduction.** Apply `opening_binding` against an actual
comparison word W. Keep the returned collision alternative scoped to
this opening and this W. `rebuilt_binding` handles one inner transition.
For each level use `point_injective` on the index range, `lift_pair`
on the two witness polynomials, then `exists_unique_coeffs` and
`fold_lift` to recover the computed coefficient fold. At the bottom
`finalCodeword_eval` and `final_unique` connect the polynomial and
list formulations. The degree parameter after j folds is 2^(w−j), as
in `accounting.rs::FoldShape::level`.

**Boundaries.** The proof checks named Mathlib-side copies. Matching
the implementations in Lean and Rust was a source comparison. The
field theorems use a characteristic-two field and an independent
initial binary basis. `word_basis` gives the latter for an injective
xor-preserving word embedding that preserves zero. Bridging the actual
Dsig field and the 4.37 verifier remains open. The Merkle theorem
assumes fixed-width digests and uses the merged opening layout. It
does not analyze a second encoding, prove that an arbitrary root has
a known preimage tree, or estimate hash collision probability. I did
not prove the induction through the list-decoding thresholds, the
accounting error bound, or `CWYZ26_AffineBaseFoldSound`. No existing
verifier, specification, build target or hypothesis changed.
