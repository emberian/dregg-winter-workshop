# What 94 buys in full-ring packing

For one sign of one full output block at degree 4096, **94 is a possible
switch depth**. The blocked Horner schedule still has **2047 nontrivial
switches**. An alternative schedule with 94 distinct rotation keys gives
depth two at that same work. These are counts of the public digit
decompositions and associated key products, independent of how the
products are fused or prestaged.

Use the notation of [the worker's exact map](stream-equations.md#3-the-workers-exact-map).
Write $T=\tau_5$, $u=\tau_\sigma s$ and suppress the sign on $U$.
We want $\sum_{k=0}^{m-1} T^k(U_k u)$ with $m=n/2$. A pair $(A,C)$
has phase $C+A u$. Switching a rotated pair by stride $h$ gives

$$
D=\operatorname{digits}(T^h A),\qquad
S_h(A,C)=\left(\sum_l D_l a_{h,l},\ T^h C + \sum_l D_l K_{h,l}\right),
\qquad K_{h,l}=-a_{h,l}u+e_{h,l}+z^l T^h u.
$$

Its phase is $T^h(C+A u)+\sum_lD_l e_{h,l}$. A leaf is $(U_k,0)$.
[Engine::chain_with_team](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
seeds the accumulator with the last leaf and zeroes that digit plane.
Thus 2048 indexed planes include one initialization. The implementation
unrolls the $C$ contribution separately.

## Grouping the leaves

$$
\sum_{g=0}^{63} T^{32g}\left(\sum_{b=0}^{31} T^b(U_{32g+b}u)\right).
$$

All 64 inner sums have their own masks. Pre-rotating them yields
$T^b(U_{32g+b}) T^b(u)$, with a different multiplier for each $(g,b)$.
Switching those products requires a decomposition for each nonidentity
baby rotation **in each row**. Summing over $g$ first would lose which
giant rotation to apply. The same issue appears in the recursive version
where the digit input includes that row's running accumulator.

| Schedule per sign | Switch work | Switch depth | Distinct strides |
|---|---:|---:|---:|
| Existing serial Horner | 2047 | 2047 | 1 |
| Independent inner Horner folds, outer Horner | $64\cdot31+63=2047$ | 94 | 2 |
| Direct rotations within each row and across rows | $64\cdot31+63=2047$ | 2 | 94 |
| Pair neighboring subtrees, doubling stride each level | $1024+512+\cdots+1=2047$ | 11 | 11 |

The blocked folds use keys for strides 1 and 32. Direct rotations use
1 through 31 and 32 through 2016 by 32. The tree uses powers of two
through 1024. These counts assume one dedicated gadget key per distinct
stride and free parallelism, omitting reductions, transforms within one
switch and memory traffic from depth. Both signs together double work.
Conjugating key material as in the current path can share a stride's key
between signs. Replacing a stride-32 switch with 32 serial unit switches
would erase the blocked fold's depth gain.

The tree is a useful latency experiment if the extra keys are affordable.
The two-key version is a smaller first experiment. Both change the masks,
digit map, adjoint and error realization. They require matching client and
worker changes and a fresh error analysis. Neither is a drop-in acceleration
of the current transcript.

## When sharing actually saves work

A genuinely repeated leaf $U_k=V$ allows the doubling recurrence
$P_0=(V,0)$, $P_{j+1}=P_j+S_{2^j}(P_j)$, giving the desired phase up to
switch errors in 11 switches. This occurs for a single live output at
index zero. Reuse also repeats the earlier errors. General packed columns
have $X^{i5^{-k}}$ factors in $U_k$ and do not give that common leaf.

One can switch $(1,0)$ once per baby power and multiply the resulting pair
by $T^b(U_{32g+b})$ in every row. This really can reduce switch work to
94, but it multiplies each shared switch error by a full field mask.
For $n=32$, width four, $F_0=1$ and all other $F_i=0$, every mask is
$1/32$ in the field. A single unit error in one shared baby and zero
other errors contributes $4/32$ after the giant sum, centered at
$-(q-1)/8=-36{,}028{,}796{,}716{,}974{,}080$. The noise-free identity
alone cannot justify the replacement.

The separate subring implementation in `BsgsSubringEngine::compile_layer`
uses an intermediate secret and switches even identity terms. Its
`d1` array has one decomposition per $(p,r)$ and `d2` one per $p$.
At $8\times4$ this is 32 + 4 decompositions for 8 + 4 keys. Its
subgroup and output layout differ from the full-ring calculation above.

## Three centered base-524288 digits

With $q=288230373735792641$ and $z=2^{19}$, three digits in
$[-z/2,z/2-1]$ give only $z^3=144115188075855872<q$ possible tuples.
Even including both half endpoints would be insufficient. Rust's
`decompose` and the inline chain loop retain the entire final carry.
At $+(q-1)/2$ the digits are $(0,-2304,524288)$ and at the negative
endpoint they are $(0,2304,-524288)$. Reconstruction works with that
carry, but the advertised 19-bit bound fails. Even a signed 20-bit
two's-complement field cannot hold the positive endpoint. Truncating
the carry changes the residue. The current eight base-256 digits are
unchanged.

[PackingSchedule.lean](../../hfhss/lean/Hfhss/PackingSchedule.lean)
checks with `#guard` that all four schedules sum every leaf exactly once
at its own rotation for every length 1 to 65, counts work, depth and keys
at degree 4096, and checks the two digit endpoints and the shared-error
example. From `hfhss/lean` run `lake env lean Hfhss/PackingSchedule.lean`.
