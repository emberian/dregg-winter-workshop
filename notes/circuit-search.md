# circuit-search: smaller multiplication circuits, checked by the Lean kernel

Lane `circuit-search`, 2026-11-30. Each circuit below is either the multiplication or it is not.
No security assumption is involved. A Lean check decides it, and Rust KATs tie the shipped code
to the data that was checked.

## 1. `Phi_71` (`crates/dsig-lattice-pcs/src/ring71.rs`): 256 slots down to 144

**What existed.** The idea triage said ring71 multiplies by schoolbook convolution. That was
stale: `Ring71Ntt` was a length-256 cyclic NTT, and every protocol product was 256 pointwise
multiply-accumulates. A sum of products of reduced elements has degree at most 138, so 256 slots
is 1.84 times what is needed. Multiplication in `F_{p^70}` has bilinear complexity
`2 * 70 - 1 = 139`, so no evaluation circuit has fewer than 139 slots.

**The search space.** An evaluation domain whose vanishing polynomial has degree at least 139.
`p61 - 1 = 2^54 * 127`, so the NTT-friendly factors are `X^(2^k) - c` (cosets of two-power
subgroups) and lengths `127 * 2^k`. The candidates:

| modulus | slots | transforms |
|---|---|---|
| `X^256 - 1` (the old one) | 256 | one 256-NTT |
| `X^254 - c` | 254 | length `2 * 127`: needs a prime-length 127 transform |
| `(X^128 - 1)(X^16 - C)` | **144** | a 128-NTT and a 16-point coset NTT |
| `(X^128 - 1)(X^8 - C)(X^4 - D)` | 140 | three transforms, a three-way CRT |
| `(X^128 - 1)(X^8 - C)(X^2 - D)(X - E)` | 139 | four pieces, the floor |

144 is within 3.6% of the floor and needs only one two-way CRT. The two smaller rows save 3% of
the pointwise work and add a third and a fourth transform per element.

**The circuit.** `C = w_128`, coset `w_2048 <w_16>`. The factors are coprime because a common
root would force `C^8 = 1`, and `C^8 = w_16`. Since `X^128 = C^8 mod (X^16 - C)`, the
reconstruction is `h = r1 + (X^128 - 1)(r2 - r1 mod (X^16 - C)) / (C^8 - 1)`.

**Proof.** `Dsig.BinField.BilinearEval.circ_eq_mul` is generic. Let `pc` be a list of points
`x_s` and columns `col_s` in `K m`. If the Bool check `sum_s x_s^d col_s = X^d` holds for all
`d < N`, then `sum_s a(x_s) b(x_s) col_s = a * b` for every `a, b` whose product has at most
`N` coefficients. The points need no properties at all. `Dsig.Crypto.Ring71Crt.crt71_mul`
instantiates this for `K m71` (`circ_eq_mul_of_chunks`, `d < 140`). The kernel check is 35
declarations of four degrees each. On hbox the file takes 10 min wall time at 2.27 GB peak RSS,
12-21 s per chunk. One declaration for every degree was killed at 20 GB, because the kernel does
not share the nested loop state. Each chunk starts from `x_s^(4k)` by GMP `Nat.pow` and from
`X^(4k)` by `K.mulX`. The data is generated from the Rust maps, and
`ring71::tests::crt_certificate_is_the_lean_data` checks it byte for byte: `crt_forward` on every
basis element `X^i` gives `x_s^i`, and `crt_reduce` on every unit vector gives `col_s`. Both maps
are `F_p`-linear, so these basis values determine them. The linearity of the Rust code is not
proved; it holds by construction (NTTs, scalings and sums). The check rejects three mutations: a column
coefficient off by one, a point off by one, and the 128 slots without the coset. Each fails
chunk 0.

**Measured** (bb2, `-C target-cpu=native`, parent commit against the switch):

| | 256 slots | 144 slots |
|---|---|---|
| dot product, 2425 terms (hbox) | 1709 us | 692 us (2.47x) |
| forward transform (hbox) | 8.7 us | 6.4 us |
| reduction (hbox) | 14.6 us | 8.2 us |
| LaBRADOR prove, n0 = 2425 (median of 6) | ~157 ms | ~86 ms |
| LaBRADOR prove, n0 = 6444 (median of 3) | ~333 ms | ~220 ms |
| LaBRADOR verify, n0 = 2425 | ~54 ms | ~35 ms |
| LaBRADOR verify, n0 = 6444 | ~120 ms | ~73 ms |

The proofs are byte-identical: the transcript after `prove` and the final-witness hash match at
n0 = 300 and 2425. The transcript absorbs only coefficient forms.

## 2. Five-term products (Ext5 over p61, and the GF(2^64)^5 tower)

`ext5.rs` and `dsig-binfield/src/ext.rs` both use a 15-product Karatsuba. The search is
`scripts/karatsuba5_search.py`, over symmetric products `(u . a)(u . b)` with `u` in
`{0, +-1}^5`. A set of products spans the nine output forms exactly when every `u` is isotropic
for a pencil of symmetric matrices with zero anti-diagonal sums. A formula with `r` products is
therefore an `(r - 9)`-dimensional subspace of a 6-dimensional dual. Formulas with integer
coefficients are valid in every characteristic, including the binary tower.

Results (hbox): no formula with 11 products. With 12 products there are 15 subspaces. For each,
every 12-subset of its isotropic vectors was tried (none hit the cap), and every basis needs
non-integer coefficients (`1/6`, `1/2`). So over `{0, +-1}` symmetric products there is no
12-product integral formula with independent products. A dependent set of 12 that spans the
targets contains an independent subset of at most 11 that spans them too, and the rank-10 and
rank-11 runs found no such span, so dependent sets add nothing. Asymmetric products `(u . a)(v . b)`
with `u != v` are outside the search: symmetrizing them introduces halves. Fractions are useless over GF(2), and over F_p the divisions cost more
multiplications than the three products saved. Rank 13 is running.

## 3. Measured slack: the Phi_71 LaBRADOR fold bound

`lab.rs` bounds a fold of three base-2^15 digit vectors by
`FINAL_MAX_ABS71 = (1 + 136 + 136^2) 2^14` (`2^28.2`). The `c^2` term does not need
`(2 ||c||_1)^2`. Multiplication by `c^2` reduced mod `Phi_71` is `reduce_cyclic` of a cyclic
product by `c^2 mod (X^71 - 1)`, whose `l1` norm is at most `||c||_1^2 = 68^2`. So its row `l1`
norm is at most `2 * 68^2 = 9248`. A hill climb over weight-34 challenges in `{+-1, +-2}` (4 seeds
on hbox) reaches **9248** exactly (seed 3), so this bound is attained:
`[0, -2, 0, 0, -2, 2, 0, 0, 2, -2, 0, 0, -2, 2, 0, -2, 2, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 2, -2, 0,
2, -2, 0, 0, -2, 2, 0, 0, 2, -2, 0, 0, -2, 0, 0, 0, 2, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 2, 0, 0, 2,
-2, 0, 0, -2, 2, 0, 0, 2, -2]`.

The tighter bound is `(1 + 136 + 9248) 2^14` (`2^27.2`), against `2^28.2`: one bit. On the
challenge above, the `c` and `c^2` maxima fall on different rows, and the joint row is 9383
(review, Grok), so this is a sound upper bound and is within 2 of attained.

**It moves the decomposition base.** (The first version of this note said it moves no parameter;
review, Grok P1, showed that was wrong.) `DIGIT_BITS` sets both the output base and the input
digit bound `2^(DIGIT_BITS - 1)`. With base-2^14 digits the fold of three digit vectors is
bounded by

* the current analytical bound: `(1 + 136 + 136^2) 2^13 = 152,641,536 > balanced_coverage(14, 2) =
  134,209,535`, so two limbs do not cover it;
* the tight bound: `(1 + 136 + 9248) 2^13 = 76,881,920 <= 134,209,535`, so two limbs do.

So the tight bound makes `DIGIT_BITS = 14`, `LIMBS = 2` admissible. Measured effect: the final
witness at n0 = 2425 is 107 x 70 = 7490 coefficients, and `final_width` drops from 30 to 28 bits,
about 1.9 KB of the 146 KiB proof. The witness norms per round halve, which may also bear on the
commitment rank. Not yet done: the bound as a Lean certificate, the prover's input witness
fitting `2^13` (`lab::commit` requires every input coefficient within `2^(DIGIT_BITS - 1)`), and
measuring the change in `bench_lab_rings`. `lab.rs` and the `Phi_71` parameters belong to the
lattice lane, so this went to the coordinator as a proposal.
