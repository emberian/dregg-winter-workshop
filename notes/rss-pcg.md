# Matrix-triple PCGs for secret-weight products with two of three custodians corrupt

Lane `rss-pcg`. Code: `crates/dark-nonlin/src/matpcg.rs` (the PCG), `crates/dark-nonlin/src/bin/bench_matpcg.rs`
(seed size, expansion time, per-primitive costs), `crates/dark-pouw/src/bin/pcg_weights_3proc.rs` (the product on
three custodian processes, with its deviation suite). Source: Bombar, Couteau, Melissaris, Modi, "Pseudorandom
Correlation Generators for Matrix Triples", ePrint 2026/2298, Section 4 (twisted QA-SD).

## Why

The secret-weight product of `notes/rss-weights.md` keeps every weight as 2-of-3 replicated shares, so it is
secure only while at most one custodian is corrupt: two custodians together hold all three shares. With two of
three corrupt the weights have to be 3-of-3 additive shares, and a product `X W^T` with both operands secret
then needs correlated randomness. The repo's correlations (the CNF Ring-LPN PCG of `silent_pcg.rs`, the pairwise
MAC keys of `mpc.rs`) are honest-majority too. A matrix-triple PCG gives that randomness from short seeds.

## Study design

What the experiment tests, and how it differs from the idea as proposed (an idea note proposed the paper's
triples for the dark matmul, opening `X - A` and `W - B` per product).

1. **The paper's correlation, as proposed: independent triples `(A_l, B_l, A_l B_l)`.** Each triple brings its
   own `B`, so a Beaver product against a weight opens `W - B` per triple. Online traffic per batch of `T` tokens
   is `|W|_pad (1 + T/b)` elements for block size `b`: at `T = 48` about `100x` the RSS product's traffic for
   every `b` (Bonsai 27B layer: `|W| ~ 3.9e8`). No measurement can move this; the cell is closed by the formula.
   Scope of that conclusion: fresh-`B` Beaver products against a reused weight at decode-sized batches. It says
   nothing about the PCG.
2. **Variant built here (the strongest one found, agreed with Grok as the decisive experiment): the weight
   layout.** The same twisted algebra, with the slot bits split into a batch slot `r`, an inner slice `i` and a
   column block `j`. Left samples (activation masks) live in the subalgebra of the subgroup trivial on `j`,
   right samples (weight masks) in the one trivial on `r`; characters of `H` restrict, so slot `(r, i, j)` holds
   `A_{r,i} B_{i,j}`. One Gen gives the Beaver correlation of a whole product `X W^T` for one batch. The right
   samples are fixed per weight, so `E = W - B` is opened once (setup, `|W|`), and online only `D = X - A` is
   opened (`T k` elements per product, sent to two peers).
3. **What would refute the variant** (the gate): per-custodian expansion wall time above `10x` the RSS product
   (two `gemm2_nt` share products) at the same shape on the same box, at `T = 48` and at a prefill batch; or seed
   and streamed working memory above one additive weight share; or online bytes above `3x` the RSS product's.

## Construction and security model

Parties: three custodians; Gen is a **trusted dealer** (the paper's distributed generation, its Section 6.3, is
not built). Corruption: up to two custodians. The PCG output is an unauthenticated correlation, secure against a
semi-honest coalition of two given an honest dealer.

- Algebra: `G = (Z_2^m)^2 x Z_2^e`, Weyl cocycle `(-1)^<j(g), i(g')>`, `Psi : A -> M_n(Fp61)^N` by two
  Walsh-Hadamard transforms. Tested multiplicative against the dense twisted product, and not multiplicative
  without the cocycle.
- Samples: `x_L = sum_b a_b e_{L,b}`, `x_R = sum_b e_{R,b} a'_b` (`a_0 = a'_0 = 1`), regular weight-`t` noise.
- Three parties: party `p` holds `x_L^p`, `x_R^p`; each ordered pair `(i, j)` gets the `c^2` sparse products
  `e_{L,b}^i e_{R,g}^j` shared by point functions; `C_p = A_p B_p +` its halves, summed per `(b, g)` before `Psi`
  and the public products (`c^2` dense products per party per triple).
- Point functions: one public cuckoo batch code per parameter set (`3 t^2 / 2` buckets, three per index), one
  vector-DPF key per bucket, about `4.5 |G|` leaf words per product. A dealer whose cuckoo walk fails returns
  `PlacementFailed` and Gen is rerun; the failure probability at load `2/3` and `t^2 >= 4096` items is the
  standard three-hash estimate, not measured here beyond the unit tests.
- Who learns what: a coalition of two sees its sparse vectors, its key halves for the pairs it is in, and its
  outputs. In each pair with the honest custodian its key half is a DPF key, pseudorandom and independent of the
  honest custodian's noise; the honest custodian's `x_L`, `x_R` are pseudorandom under twisted QA-SD
  (paper Theorem 4.5, per pair containing the honest party).
- Weight layout: a restricted sample is the paper's twisted QA-SD over the subgroup
  `(Z_2^m)^2 x Z_2^{e_r} x Z_2^{e_i}` (left) or `(Z_2^m)^2 x Z_2^{e_i} x Z_2^{e_j}` (right): uniform `a` and
  regular noise in that subgroup's algebra; the inclusion into `A` is an algebra homomorphism. The paper allows any
  `H` of exponent dividing `q - 1`, so this is its assumption at a smaller group, not a new one. Its concrete
  estimates (Table 1: `(c, t) = (2, 64)` at 143 bits, `(2, 128)` at 272) are for `|G| = 2^30` and
  `q = 2^64 - 2^32 + 1`; they have **not** been rerun at these subgroups or at `p61`.
- Reuse hazards (from the design review): the right samples are a compact equivalent of the weight mask, so a
  new weight version needs new right samples (two versions on one `B` open `W - W'`); an `A` must never be
  opened twice (an aborted batch burns its triples).

## The product on three processes (`pcg_weights_3proc`)

Parties: three custodians, the client (input owner, model owner, output receiver) and a trusted dealer (the
client here). Up to two custodians actively corrupt; security with abort. `Fp61` SPDZ MACs: custodian `p` holds
`Delta_p`; the dealer authenticates `W` (setup), `A = sum A_p` (per batch, from the left samples) and one vector
triple of length `k'`; the input owner authenticates `X`.

| step | traffic per custodian | who learns what |
|---|---|---|
| setup: `W_p`, MACs, right samples; `E_p = W_p - B_p` to both peers | `2 |W|` sent, once | `E = W - B`: uniform (honest `B_h` pseudorandom) |
| offline: key, MACs of `A`, vector triple; expand; `M_p` | key bytes received | nothing new |
| online: `D_p = X_p - A_p` to both peers | `2 T k'` | `D = X - A`: uniform (honest `A_h` pseudorandom), opened once per `(r, i)` |
| `Y_p = D W_p + M_p` to the client | `T n'` | client: `Y` |
| client draws `s, r`; open `u - alpha`, `v - beta` | `4 k'` | uniform (triple masks) |
| coin reveal, committed batched MAC check over `D` and the triple openings | `O(1)` | accept / abort |
| `z`, MAC share to the client; client checks `MAC(z)` and `s^T Y r = z` | `O(1)` | client: accept / abort |

Why each check is there (each row of `--suite` runs the deviation against the real checks, which must abort, and
against a checker without the one check that matters, which must show the gap):

| deviation | caught by | without that check |
|---|---|---|
| `d_share`: shifts its share of `D` | MAC check | abort depends on `W`: a zero input column of `W` completes with a correct `Y`, a nonzero one aborts |
| `eps_share`: shifts its share of `u - alpha` | MAC check | same: `z` moves by `delta (W r)_0` |
| `e_share`: shifts its share of `E` at setup | Freivalds (error `A delta_E`, `A` pseudorandom) | completes with a wrong `Y` |
| `y_share`: shifts its output share | Freivalds | completes with a wrong `Y` |
| `w_copy`: wrong weight copy in `D W_p` | Freivalds | completes with a wrong `Y` |

`E` is not MAC-checked on purpose: its error reaches `Y` only as `A delta_E`, independent of `X` and `W`.

## Measured

Pending (i9_12900, single thread, `target-cpu=native`): `bench_matpcg` in the weight layout at `X` of `T x 4096`,
`W^T` of `4096 x 8192` (`T` = 48, 64, 128), the RSS product at the same shapes, and `pcg_weights_3proc` at
`T` = 48, 64.

First i9_12900 run (independent triples, before the row-major sparse-dense fix and the partitioned scatter):
`n = 128`, `N = 256`, `(c, t) = (2, 64)`: 75 ms per triple per party against 2.7 ms for the clear `128 x 128`
product on the same core (ratio 28); point-function evaluation 56 % of it (about 35 ns per leaf word with the
unpartitioned scatter), the column-strided sparse-dense step 23 %, dense products 16 %, `Psi` 5 %. Seed
84 KB per party per triple at `N = 256`, 24 KB at `N = 1024` (keys per product are fixed at `3 t^2 / 2`, so seed
per triple falls as `1/N`).

## Review rounds

- Devin (79d1085..b7d089f): the vector DPF packed control bits in a `u32` (wrong leaves at 17+ levels; fixed by
  another lane in 41f1117, covered here by a 2^21 test); layout and scatter memory (fixed in f54453e); unchecked
  shapes in `validate`; traffic per batch in the bench.
- Grok (at f54453e): f54453e had dropped the bucket-size bound (restored in 6be05e0); doc fixes on `a, a'`, the
  leaf-word count and the subgroup hardness; `A_h` is pseudorandom only within the left subalgebra, so `D` is
  opened once per `(r, i)`.

## Open

- Distributed Gen (paper Section 6.3): with a trusted dealer the dealer sees every mask and the MAC key.
- The paper's estimator at `p61` and at `|G_L|`, `|G_R|` (the hardness is that of the subgroup instance).
- Cuckoo placement failure: Gen reruns on failure, so the noise is conditioned on placeability; the statistical
  distance is the failure probability, which is not bounded here beyond the three-hash literature estimate.
- `Layout` keeps `3 |G|` `u32` memberships (12 bytes per element of `G`, beside 8 per dense share).
- One batch slot per run in `pcg_weights_3proc` (`T <= b`); several `(r)` slots per Gen, and more than one weight
  per run, are not wired.
