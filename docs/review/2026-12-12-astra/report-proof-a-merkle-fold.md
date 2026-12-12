# Proof A · merged openings and the affine fold

Base `117398aa`. Local branch `astra-proof-pa`. The new modules belong to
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

