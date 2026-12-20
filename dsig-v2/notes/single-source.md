# One implementation per primitive

Where each shared primitive lives, and every remaining second implementation with the reason it
is a specialization rather than a copy. A new copy of any of these is a review finding.

## Sumcheck: `dsig_field::sumcheck`

Generic over `dsig_field::Field` (`Fp`, `Ext5`, `GF2_64`, `BinExt`). Round messages are
`[p(node_0), p(node_2), ..., p(node_d)]`; `p(node_1)` is derived from the claim.

| Piece | Function |
| --- | --- |
| round message of `sum f(T(x))`, pointwise `f` | `multivariate_message` |
| round message of `sum prod_i T_i(x)` | `product_message` |
| round message when the caller evaluates `f` along a whole line (batched gates) | `line_round_evals` |
| degree-2 product in coefficient form `[c0, c2]` (WHIR, BitZ) | `quadratic_message`, `quadratic_step` |
| fold every table | `bind` |
| verifier step | `reduce_round`, `verifier_round`, `verify_rounds` |
| drivers over any transport | `prove_multivariate_with`, `prove_product_with` (a `send` closure) |
| drivers over a `Transcript` | `prove_multivariate`, `prove_product` |

`Field::INTEGER_NODES` (true for `Fp`, `Ext5`) lets the kernels walk `lo + X (hi - lo)` across
the nodes by addition; binary fields take the multiplication path, through `Field::mul_node`
(for `BinExt` a `GF(2^64)` scalar product). Both paths are tested
against brute-force round polynomials (`dsig-field`, `dsig-binfield`).

Users: dsig-hypergraph (optic, Shout, Catena, ternary Bonsai, row-SIS), dsig-piop (zerocheck,
LogUp GKR layers, HVZK masked sumcheck), dsig-ring-switch (coupled sumcheck, BitZ), dsig-whir,
dsig-dark-coord (WHIR stage, round steps), dsig-lattice-pcs (opening sumcheck from round 1).

Specializations that stay, and why:

- `dsig-lattice-pcs` opening sumcheck, round 0: reads the base-field witness with `Fp x Ext5`
  products and lifts only the folded half to `Ext5`. No generic kernel does this.
- `dsig-hypergraph::row_sis::prove_eq_shifted_product` (also used by ternary Bonsai): the same
  transcript as `prove_product(eq, w + s_0, ...)` but streams round 0 off a base-field closure,
  so the shifted copies of `w` are never materialized.
- `dsig-dark-coord` Spartan rounds: in the replicated three-party mode a round message is a sum
  of cross-share products (`l_i (r_i + r_j) + l_j r_i`), computed share-locally. The round step
  and the Libra term are the shared ones.
- `dsig-keccak-gkr` layers (2026-12-11, `keccak-gkr.md`): sixteen instances to an RMFE pack, the
  product polynomial summed by weight-byte digit groups, the first four pack rounds from the
  summand on `{0, 1, inf}^4` in the power basis of `s`, then a table of field elements; the
  position rounds are cubic with the weights as a factor. The old protocol's first lane round
  (`FirstLaneRound`) now lives in `dsig-vulkan/src/cpu.rs` as the CPU reference of the GPU
  kernel that ports it; the prover no longer runs it.
- `dsig-twist/src/sumcheck.rs`: round steps, binding and round encoding come from the engine.
  Its `dense_round` stepped binary nodes with the `GF(2^64)` scalar product; the engine now does
  the same through `Field::mul_node`, so `dense_round` is `multivariate_message` and the Twist
  lane has been asked to replace it (**open** until that lands).

## Libra masking: `dsig_field::libra`

`LibraMask` (per-round univariates), `mask_sum`, `LibraRounds` (prefix and suffix terms,
`mask_message`, `bind`), `unmask`; `RoundMask` and the masked product sumcheck; `LimbMaskBank`
(width-`ell` power masks packed as five base-field limb columns) and
`limb_mask_opening_point`. Every mask is the multilinear extension of `2^ell` cells at
`(y, y^2, ..., y^(2^(ell-1)))`. Users: dsig-hypergraph, dsig-piop HVZK, dsig-ring-switch,
dsig-dark-coord (its share-wise `QuadCellMask`).

## Keccak: `dsig_field::keccak`

The scalar permutation and its constants, and `keccak::bitsliced` (64 instances per
`[u64; 1600]` block: maps, `linear`, `chi_inputs`, `round`, `pack`, `unpack`), used by
dsig-keccak-gkr, the dsig-vulkan CPU reference and the dsig-agg threshold signer.

- The lane-interleaved four-way permutation (`keccak_p_x4`, `hash_node_x4`) was deleted: it
  was slower than four scalar calls on aarch64 and on x86-64 (ddecb72).
- The GLSL permutation in `dsig-vulkan/shaders/include/keccak.glsl`: a GPU kernel cannot call
  Rust; it is checked against the CPU by `dsig-vulkan/tests/differential.rs` where a device is
  present.
- `dsig-keccak-gkr/src/layers.rs` `ChiGate` wiring: the GKR circuit's own algebra over the
  shared bit maps, not a permutation implementation.

## The base field and `Ext5`: `dsig_field::fp`, `dsig_field::ext5`

One `Fp` and one `Ext5`. `dsig-certs` uses them under its Lean-mirror names `P61`, `Fp61`.
`Dsig.Piop.BitVecReducer` proves `reduce122` (for `x < 2^122`), `reduce128` (for every
`u128`), the RTL reducer and the hfhss reducer equal to `x % p61`. The GLSL port in
`dsig-vulkan/shaders/include/fp61.glsl` is not covered by those proofs; the ring-NTT and OuterLab71
kernels that use it are checked against the CPU where a device is present.
