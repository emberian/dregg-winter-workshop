# What survives a secret change of coordinates?

**Use signed permutations to compile equivalent programs.** The
[integer experiment](../../../scripts/epoch27/syndropil/basis_change.py)
finds over 2¹⁵⁵⁰⁸ equivalent wirings of one 64-layer program and gives
them a common normal form. A provider with any one wiring can evaluate
the same function on arbitrary starts. Even a fresh uniformly random
change of basis discloses exactly which orbit the data inhabit.

## What remains visible

Write a signed permutation as S = DP with P a permutation and D diagonal
with entries ±1. Then S⁻¹ = Sᵀ. These are **all** Euclidean linear
isometries of the full integer lattice onto itself, since each integral
unit column has a single ±1. The same holds on a common fixed-point
grid. A general real orthogonal rotation need not preserve that grid.

* One vector discloses its sorted absolute values, hence sparsity and
  every ℓᵖ norm. This list is complete for the full group. Match equal
  magnitudes, then choose signs. Uniform sampling makes each element
  of the orbit equally likely because all fibers have the same size.
  There is genuine ambiguity **within** an orbit. Distinct orbits have
  disjoint support. Restricting the group can only refine this partition.
* Reuse one basis for a block of column vectors X. The entire time Gram
  matrix XᵀX survives. A complete invariant is the multiset of channel
  histories, identifying each row r with −r. A single sign must serve
  every position of that row. Fresh independent bases lose that
  cross-time guarantee, and require re-encoding each shared operator
  or explicitly converting its inputs.
* A layer W′ = TWSᵀ preserves rank, singular values, absolute entry
  histogram and the pattern of zeros up to row and column permutations.
  W′ᵀW′ = S WᵀW Sᵀ. With named input coordinates this Gram matrix is
  unchanged. With named output rows the analogous WWᵀ is unchanged.
  For binary ±1 weights every rectangle product survives up to
  relabeling since each sign appears twice. For a uniform m×n binary
  matrix, at most 2^(m+n−1) m! n! candidates fit a disclosed image
  since negating both sign sets changes nothing. Thus at least
  (m−1)(n−1) − log₂(m! n!) bits of mutual information remain when
  this bound is positive. This counting argument assumes uniform
  independent entries, with no such assumption about a trained model.

Two small controls hold even the clear result fixed. The vectors
(5,0) and (4,3) both have squared norm 25 and score 15 under (3,1).
Their signed orbits have sizes 4 and 8 with empty intersection. The
two matrices with rows (1,1) and (1,±1) both send (1,0) to (1,1).
Every weight has magnitude one. The rectangle products are opposite,
and the two matrix orbits each have size 8 with empty intersection.
No recovery of an original coordinate system is required for these
statements.

## Which operations can keep the same kernel?

For column input x′ = Sx, use W′ = TWSᵀ and b′ = Tb to obtain
W′x′ + b′ = T(Wx + b). Across a nonlinearity f require f(Tz) = U f(z),
where U is the next input basis. This is the
[intertwiner condition of Godfrey et al., §3.1](https://arxiv.org/html/2205.14258v4).
The following claims concern exact arithmetic.

| Operation | Allowed change |
|---|---|
| Shared pointwise scalar | Every permutation. Keeping arbitrary signs on both sides requires and suffices that f be odd, by testing one flipped coordinate. Tanh, cubing and symmetric clipping qualify. ReLU, sigmoid, GELU and SiLU fail. |
| Absolute value or square | Drop the signs. For T = DP use U = P. |
| Descending pair sort | Relabel whole pairs. Swapping inputs within a pair leaves outputs fixed. Negating both inputs negates and reverses the sorted pair. |
| Residual sum and RMS normalization | Use the same basis on both summands. Permute RMS gains without flipping their signs, and transform any additive bias as a vector. Mean centering generally fails for independent sign flips. |
| SwiGLU | Permute the gate by P and the other factor by DP. Their product transforms by DP. For a bilinear gate the two factors' signs multiply. |
| Attention | Shared orthogonal changes on queries and keys preserve their dot products. Fixed rotary maps require compatible bases across positions, e.g. a common sign on both axes of a rotary plane. Transport the cache too. Softmax permutes with its inputs and fails for sign flips. |

Restore named logits before sampling. A permutation preserves the
probability law after relabeling, while ties and a fixed random draw
can depend on enumeration order. Matching an argmax alone cannot fix
the distribution or the continuing state.

The [Bonsai engine](../../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
uses signed block Hadamard rotations, partial RoPE, sequential floating
point dot products and gated branches. The [packed path](../../../scripts/epoch27/trajectory_replay.packed.rs)
shares scales over groups of 128. Permuting across scale groups, changing
reduction order or negating the most negative signed machine integer
can break exactness. Even binary64 left sums of (2⁵⁴, −2⁵⁴, 1) and
(2⁵⁴, 1, −2⁵⁴) give 1 and 0. An actual compiler would need a
bit-for-bit [replay](../trajectory-replay.md) including cache, logits
and draws. No transformed 27B execution is claimed here.

## A normal form for the integer feedback machine

Run `python3 -B scripts/epoch27/syndropil/basis_change.py`. It imports
the [original fixture](../../../scripts/epoch27/lossless_signal.py).
Each four-vector z of signed inputs maps to |Hz/2| for even total
and |z| otherwise, with H the four-point Walsh matrix.

For a signed input change DP the odd unit vectors force the output
permutation to be P. Signs preserve parity. On the even branch the
necessary and sufficient condition is

    H D P = D′ P H     for some diagonal sign matrix D′.

Indeed each pair eᵢ + eⱼ has even sum. The absolute row sum on that
pair determines whether the corresponding two ±1 coefficients agree.
All pairs therefore fix each row up to overall sign. Conversely the
outer absolute value removes D′. The script tests this matrix condition
on all 384 candidates and independently checks the kernel on the
81 ternary inputs. Exactly **16** changes qualify. For example, flipping
only the first input takes (1,1,1,1) from output (2,0,0,0) to (1,1,1,1).

Choose one allowed change per tile and permute whole tiles. Absorb the
inverse output permutation of the preceding layer into each layer's
source indices. Keep the last output order fixed so every decision,
token-controlled rotation and recurrent boundary stays in the original
basis. Only two common-sign choices per final tile remain. This gives

    (32! × 16³²)⁶³ × 2³²   distinct programs, log₂ count ≈ 15,508.79.

At the first differing layer distinct choices yield different signed
wiring because the layer input wiring is bijective. For a deterministic
representative, process layers forward. Choose the lexicographically
least allowed signed wiring in each tile and sort tiles by that code
where their order is free. This works because allowed changes close
under composition and inversion, so equivalent tiles have the same
choices. Distinct source indices prevent ties. Absorbing the induced
permutation in the next layer lets the argument repeat. This covers
the specified subgroup, without deciding general functional equivalence.

The original and a sampled reparameterization compiled to identical
wiring. Compared with the original, both the sampled and normalized
programs changed all 4,032 ordered interior vectors. In each run all
4,096 post-layer vectors matched under the prescribed permutations.
All 64 greedy decisions and their feedback states matched exactly,
with final energy 10,723. This is an exact synthetic integer trajectory.

## What the verifier buys

One can register the normalized program directly. If the registration
already binds specific source bytes, changing the release requires an
authenticated link to them. A claim about the original trace also needs
the actual coordinate correspondence. Commit to the release, graph,
request, initial and continuing state, decoding and stopping policy,
and linked trace before random checks. Bind every carried wire and use
the actual earlier claims. Merely matching magnitudes or energy permits
the [wrong-winner swap](../signal-machine.md). For the
[block projection check](../trajectory.md), changing the output basis
right-multiplies the row residual matrix by an invertible transpose.
The rank and uniform-probe miss probability are identical. Time folding
[commutes with that fixed basis](../trajectory-frequency.md) as well.

Compilation is offline. Both programs use the same 4,096 layer passes,
one byte per signed source index (8,192 bytes of wiring), and can use
two 128-byte amplitude buffers plus tile scratch since √10,723 < 104.
The 64 output IDs pack into 32 bytes. Continuing requires the last
128-byte state and last ID. Retaining every post-layer state would
cost 524,288 bytes. These are logical sizes excluding Python objects.
Full clear replay repeats the passes and requires model and input
access. Timing just the original fixture's `permutation`, `execute` and
`race` loops for 64 draws gave 63.2 ms original, 62.4 ms sampled and
58.6 ms normalized (six interleaved runs each, medians, CPython 3.15.2
on Apple M2 Max, excluding compilation and comparisons). These small
differences do not establish a speedup. The control is local, with no
protocol rounds or proof. Private proof bytes, timing and peak memory
are unmeasured.

The release owner knows the original. The provider and an operator
with access to its memory see an executable equivalent, intermediate
values and, in this fixture, the clear start. Even a client transforming
its input exposes the orbit above. A separate
[hidden proof](../lossless-proof.md) can limit what a receipt verifier
sees to the statement and specified outputs under its own assumptions.
It certifies a relation, without establishing machine behavior or hiding
values from the party computing them. Protecting either input or model
from that party requires a separate confidentiality mechanism or an
explicitly narrower disclosure contract.
