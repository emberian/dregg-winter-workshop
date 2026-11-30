# Outer wrap: an Akita/LaBRADOR opening for the wired Keccak aggregate

Status of `crates/dsig-compress` and of the lattice layer it sits on. Every number below is
measured by `cargo run --release -p dsig-compress --example bench_wrap` on an 8-performance-core
laptop unless it says otherwise.

## What is built

The leanXMSS aggregate (`dsig-agg::leanxmss`) is a batched `Keccak-GKR`, a wiring sumcheck, and one
`BinPcs` opening of the committed `Input || Output` bit table. The opening is most of the proof.
`dsig-compress` keeps the statement, the hints, the GKR and the wiring, and replaces the table's
commitment and opening:

| step | module | what it does | bytes (2^8 permutations) |
|---|---|---|---|
| commit | `dsig-lattice-pcs::commit_bits_packed` | the table as an Akita bit column, additions only | 5.7 KiB root |
| batch | `dsig-compress::batch` | two GKR boundary claims and the wiring claim over GF(2^320) become one claim, by a degree-2 sumcheck | 1.6 KiB |
| bridge | `dsig-compress::bridge` | the claim crosses to Fp61: integer counts, a parity check in GF(2^320), one linear form | 10.6 KiB |
| open | `dsig-lattice-pcs::prove_open_linear` | the linear form opened on the commitment, with the boolean zerocheck | 174.1 KiB |

One Fiat-Shamir sponge runs through all of it. `leanxmss::prove_aggregate_wrapped` /
`verify_aggregate_wrapped` are the aggregate over this wrap; `WrappedAggregate::to_bytes` is the
shipped encoding, and the sizes below are lengths of real encodings that decode and verify.

### The parity bridge

A lattice commitment lives over Fp61 and the claim to discharge is `b~(r) = value` over GF(2^320).
With the index split as `x = u + 2^l1 v`, `b~(r) = sum_v beta_v S_v` where
`S_v = sum_u b(u, v) alpha_u`, and bit `t` of `S_v` is the parity of the integer
`c[v][t] = #{u : b(u, v) = 1, bit t of alpha_u = 1}`. The prover sends the `320 * 2^l2` counts. The
verifier reads `S_v` off the parities, checks `sum_v beta_v S_v = value`, and weights the integer
equation `(v, t)` by `eta^(320 v + t)`: one linear form `sum_x b(x) W(x) = C` on the committed
bits, which the opening proves together with booleanity.

There is no auxiliary commitment and no second opening. The existing HVZK ring switch
(`dsig-ring-switch::prove_ring_switch`) commits the parities and base-8 quotient digits in a second
WHIR oracle, of about the size of the table's own opening at the default split, to keep them
private. Here they are public, because the wrap is not zero knowledge anyway (below).

## Measurements

Proof bytes, KiB. "Outer" is everything that replaces the `BinPcs` commitment and opening.

| permutations (signatures) | BinPcs, QROM target | BinPcs, classical target | wrap total | wrap outer | of which lattice opening |
|---|---|---|---|---|---|
| 2^8 (1) | 324.5 | 273.3 | 252.1 | 192.1 | 174.1 |
| 2^9 (2) | 396.1 | 334.7 | 263.0 | 201.1 | 182.5 |
| 2^10 (5) | 483.5 | 403.6 | 286.9 | 223.1 | 203.7 |

The inner transcript is 60.0 / 61.9 / 63.8 KiB of GKR plus the wiring and hints in every column.

On the 32-core build box (single thread; the sizes are deterministic and match the laptop):

| permutations | BinPcs, QROM | BinPcs, classical | wrap total | lattice opening |
|---|---|---|---|---|
| 2^12 (22 signatures) | 662.8 | 540.1 | 309.4 | 221.1 |
| 2^14 (88 signatures) | 875.3 | 693.7 | not reached | |

At 2^12 permutations the wrap is under half the QROM BinPcs proof; the lattice opening has grown
from 174 to 221 KiB over a 16x larger table. The run did not reach the 2^14 wrap: the connection
dropped after 3.5 hours. Its times are not usable. The build box binary ran without
`target-cpu=native`, so `clmul_u64` took the software path (`dsig-binfield` selects PCLMULQDQ only
under `cfg(target_feature)`, a footgun another lane has reported): the BinPcs verifier took 382 ms
there against 8.6 ms on the laptop, and single-thread proving took 28 minutes at 2^14.

Where the lattice opening's bytes go at 2^8 permutations (174.1 KiB):

| part | KiB |
|---|---|
| 16 LaBRADOR block commitments (4 initial, 4 per recursing round) | 91.5 |
| 72 Laurent cross terms (3 lanes, 6 per round, 4 rounds) | 34.3 |
| final LaBRADOR witness | 34.7 |
| tier evaluations | 6.9 |
| 9 eval rings | 4.3 |
| opening sumcheck | 2.4 |

One rank-12 commitment over `R_p61` is 5.72 KiB and one ring element 0.48 KiB; a LaBRADOR round
that halves the witness costs 32.2 KiB.

Times, milliseconds, on the laptop (12 cores, 8 performance). The load during these runs was
not recorded. The machine is shared with other lanes' builds and provers: its load average was
177 to 221 when this paragraph was written, so the figures are from a contended machine and are
upper bounds, not a measurement of the code alone. A rerun on the otherwise idle build box with
`-C target-cpu=native` is requested; its results replace these when they come back.


| permutations | threads | prove (wrap) | prove (BinPcs) | verify (wrap) | verify (BinPcs) |
|---|---|---|---|---|---|
| 2^8 | 1 | 1301 | | 37.6 | |
| 2^8 | 2 | 714 | 196 | 27.3 | 8.6 |
| 2^8 | 8 | 466 | 175 | 20.4 | 8.7 |
| 2^10 | 2 | 2981 | 637 | 54.9 | 9.6 |
| 2^10 | 8 | 1377 | 333 | 38.9 | 9.8 |

Verifier stages at 2^8 permutations, 8 threads: GKR 3.3, batch < 0.1, bridge parity 0.1, bridge
weight 3.4, lattice opening 13.6. Parameter setup (expanding the public matrices from the seed)
is 66 to 120 ms and is not in the verify column; a verifier must have it cached.

Not sending the folded tier commitments has a price in the argument: they used to be absorbed
before the next challenge, which fixed the folded vectors unconditionally; now the folded vectors
are fixed only as short preimages under `A1` and `A2`, that is, under Module-SIS at the norms of
finding 2 below. The fold extraction already needed that assumption, but it now carries more.

What changed the numbers during this work: not shipping the six folded tier commitments
(-34.3 KiB, 165 -> 93 batched ring equations), and building the verifier's three lanes in
parallel (lattice opening 28.7 -> 18.7 ms at 2 threads).

## Against the targets

**Under 64 KiB shipped: missed, 232 to 287 KiB** (232 with the 12-layer GKR at one signature).
Two independent reasons.

1. The inner `Keccak-GKR` transcript is 31 to 33 KiB with the 12-layer GKR and 60 to 64 KiB with
   the 24-layer one. The wrap replaces a polynomial commitment; it does not verify the GKR inside
   another proof, and the next section explains why a recursion over the GKR alone would not pay.
2. The lattice opening is 174 to 213 KiB. Its floor in the present design is set by the ring: a
   rank-12 commitment over a 61-bit, degree-64 ring is 5.7 KiB, each halving round sends four of
   them, and the fully split ring forces three parallel lanes wherever a challenge must be both
   short and sound (below).

**Verifier at most 15 ms: missed, 20.4 ms at 8 threads and 27.3 ms at 2 for one signature.** The
lattice opening is 13.6 ms of it at 8 threads and scales with the LaBRADOR witness (6444 rings at
2^8 permutations); the bridge's weight evaluation is `2^l1` field operations and grows with the
table (3.4 ms at 2^8 permutations, 14.3 ms at 2^10). `WrapParams::with_bridge_l2` trades it against
count bytes, which double per unit of `l2`.

**Against the Held-Right WHIR schedule estimate (about 195 to 309 KiB).** We do not have that
report in this repository and compare against the two figures as given. The wrap's lattice opening
(174 to 204 KiB for 2^20 to 2^22 bits) sits at the low end of that range and the whole wrapped
aggregate (252 to 287 KiB) inside it: no clear win at these sizes. The lattice opening grows
slowly with the table (the LaBRADOR witness is `O(N^(1/3))` and a round is a fixed 32 KiB), so
the gap to a hash-based opening widens with size: against `BinPcs` it is 90 KiB at 2^20 bits and
216 KiB at 2^22. It loses on verifier time at every size measured, and on soundness level today
(next section), so the comparison is not like for like.

## Soundness of the composition

The shipped proof is accepted only if all of the following hold; each line gives the error and
where it is established.

| stage | error per attempt | status |
|---|---|---|
| Keccak-GKR and wiring: true claims on the table imply every signature verifies | theirs | `dsig-keccak-gkr`, `dsig-agg::wiring`; assumed here |
| batching `K_b = 3` claims by powers of `gamma` | `(K_b - 1) / 2^320` | Lean: `Dsig.Spine.batch_bad_challenges_le`, used in `wrap_two_stage_sound` |
| degree-2 sumcheck to one point | `2n / 2^320` | not proved for this instance; a hypothesis (`link`) of `wrap_two_stage_sound` |
| bridge: false counts versus the linear form | `(320 * 2^l2 - 1) / abs(Ext5)` | Lean: `bridge_bad_challenges_le`, `bridge_sound` for any integral domain, instantiated at Ext5, the field `eta` is drawn from (`bridge_bad_challenges_le_ext5`; `Dsig.Piop.Ext5Field` proves `X^5 - X - 5` irreducible over Fp61) |
| bridge: true counts give the true GF(2^320) value | 0 | Lean: `bridge_parities`, `xorComb_coord`, `count_eq_of_mod_eq` |
| opening sumcheck, boolean zerocheck, tier folds | `O(n) / abs(Ext5)`, `3 * 2^-144` challenge space | not proved in Lean |
| LaBRADOR commit-and-fold | see finding 1 | not proved in Lean |
| binding of the lattice commitments | Module-SIS at the norms of finding 2 | assumption; Lean has the two-transcript algebra only |

`Dsig.Crypto.OuterWrap.wrap_two_stage_sound` composes the two proved stages with the union bound
`two_stage_bad_le`. The bridge's rows and the prover's counts depend on `gamma` and on the history
between the two challenges (the sumcheck point); if the relation fails, the fraction of triples
`(gamma, history, eta)` that let both stages pass is at most `(K_b - 1) / |S1| + (K - 1) / |S2|`.
`wrap_end_to_end_sound` puts the lattice layer into the statement: it takes as an explicit
hypothesis an extractor that yields a bit table fixed before the challenges, of which every
accepted triple outside an error set of size `eOpen` makes the linear form true, adds `eOpen` to
the bound, and concludes about the extracted table. `wrap_end_to_end_sound_shipped` is that
theorem at `gamma` in GF(2^320) and `eta` in Ext5, the implementation's fields, whose domain
instances are both constructed. The extractor itself (knowledge soundness and binding of the
lattice layer) is a hypothesis, not a theorem.

### Finding 1: one fold challenge per LaBRADOR round over a fully split ring

`R_p61 = Fp61[X] / (X^64 + 1)` is `Fp61^64`. Every ring identity is 64 independent identities,
and a prover can make a sent ring element wrong in one slot only (an element supported on one
NTT slot still has a nonzero constant coefficient, so this is enough to change an evaluation
claim). A LaBRADOR round checks each lane identity at one short challenge `x`; in the wrong slot
that is a degree-6 polynomial in `x`'s slot value, which is close to uniform on `Fp61`. The round
turns a false statement into a true one with probability `6 / p61 = 2^-58.4`, as the header of
`labrador.rs` already says, and a 4 to 5 round proof has error about `2^-56`. The check is
Fiat-Shamir, so this is the work of a grinding attack. The Akita tiers above it run three fold
lanes for a `2^-144` challenge space, and the three linear lanes give `2^-160` for the row
batching; the system's soundness is the `2^-56` link.

### Finding 2: the folded tiers' norms are outside what rank 12 supports

`SIS_RANK = 12` is sized in `params.rs` for the final LaBRADOR check (`beta_inf = 2^24.1`,
`beta_2 <= 2^32.2`, root-Hermite factor 1.0038; rank 12 at 128 bits tolerates about
`beta_2 = 2^34.8`). The same Ajtai rank binds the folded tier vectors, and those are much longer.
A folded leaf `w` is in the witness as `kw` balanced base-`2^11` digits and nothing bounds it
beyond the digit count, so any `w` up to the digits' coverage is accepted:

| column | shape at 2^20 | honest bound | accepted up to | `log2 beta_2` | root-Hermite |
|---|---|---|---|---|---|
| Bit | `kw = 4`, 128 rings | `2^33` | `2^43` | about 49.5 | 1.0091 |
| GeneralFp | `kw = 5`, 192 rings | `2^45` | `2^54` | about 60 | 1.013 |

against a modulus of `2^61`. By the formula the crate uses, a factor of 1.013 is the reach of
LLL and small-block BKZ, and 1.009 is far below a 128-bit claim. The same applies, less severely,
to the folded tier-1 vector `z1` under `A1`. Nobody has run the attack; the parameters say it
should be assumed to work for GeneralFp columns.

### What would fix both

* **A ring that is a field.** An earlier version of this note proposed `Fp61[X] / (X^64 - g)`.
  That ring is a field, but it is the wrong one: `X^64 = g` with `g` a full-size element of
  `Fp61` means a product of two short elements is not short (every wrapped coefficient is
  multiplied by `g`), which breaks every norm bound the protocol relies on. The concrete proposal
  is the prime cyclotomic `Phi_71`, in the next section.
* **Smaller fold challenges, more lanes.** With coefficients in `[-8, 8]` and eight lanes the
  folded leaf of a bit column stays near `2^17` and fits rank 12; the witness grows about 40%.
  This addresses finding 2 for bit columns only.
* **Higher rank on `A1` / `A2`.** Rank 25 for bit columns at the present norms. The tier
  commitments are no longer sent, but they are in the witness, which grows in proportion.

## The 64 KiB target: where the floor is

The checkpointed GKR (`WrapParams::checkpointed`, 12 layers over twice the instances) halves the
inner transcript at the cost of a committed table twice as large:

| permutations | 24-layer wrap | 12-layer wrap | GKR | lattice opening |
|---|---|---|---|---|
| 2^8 | 252.1 | 232.2 KiB | 60.0 -> 31.1 | 174.1 -> 182.5 |
| 2^9 | 263.0 | 253.8 | 61.9 -> 32.0 | 182.5 -> 202.5 |
| 2^10 | 286.9 | 265.8 | 63.8 -> 32.9 | 203.7 -> 212.8 |

After that the opening is 80% of the proof, and the two remaining levers named in the brief do
not move it.

**Recursion over the GKR transcript: no evidence that it pays at these sizes.** Measured with
`--example gkr_verifier_ops` (operation counters, one thread), the 12-layer verifier at 2^8
permutations performs 132,338 `GF(2^320)` multiplications (1,985,130 carryless 64-bit products)
and 1,125 `Keccak-p[1600, 12]` permutations of transcript hashing, to check a 31.8 KB transcript;
the 24-layer verifier performs twice that. A recursion that commits the verifier's witness has to
commit at least the multiplication operands: `2.6 * 10^5` elements of 320 bits, `8.5 * 10^7` bits, 81 times the
2^20-bit table the wrap opens today and above the largest `AkitaShape` (2^26 bits). A recursion
that commits nothing, a GKR over the verifier's own circuit, avoids that, but the circuit is deep
(its sumcheck rounds run one after another, each depending on the previous challenge), and a
GKR's transcript grows with depth; we have not sized it. Arithmetizing over Fp61 instead costs
thousands of constraints per `GF(2^64)` product. Either way the recursion replaces 31 KiB of
transcript by something we have no evidence is smaller. It becomes worth building only when the outer opening is small and grows slowly with the table, which is
the next point.

**A hiding layer for the guardrail turn does not reach 64 KiB either.** The turn proof is 97.6%
WHIR openings (1,373 of 1,407 KiB, measured). One opening of its four oracles stacked would be
about 210 to 240 KiB at today's opening size. Hiding needs a masked opening sumcheck, masked tier
evaluations, and a final LaBRADOR witness that is flooded or rejection-sampled; flooding raises
the final norm by roughly `2^40` and the rank with it. That is a redesign of the opening, which
is on hold, and it would buy a factor of six on the turn, not a 64 KiB proof.

**The floor is the opening.** The model in the next section puts one Akita / LaBRADOR opening over
the 61-bit modulus at about 126 KiB even with a field ring and outer commitments. That is a model
of this protocol's shape, and an upper estimate of it, not a lower bound on every lattice opening;
what makes 64 KiB out of reach in this shape is that every ring element is 534 bytes and each
round sends tens of them. A proof under 64 KiB therefore needs an outer layer over a
smaller modulus that proves the verifier of the Fp61 statement, which is a recursion; and that
recursion, unlike one over the GKR transcript, removes the opening rather than adding to it. The
order that follows: decide the ring (next section), then the small-modulus outer layer, then
recursion of the inner verifier into it. None of these is started.

## Proposal: the cyclotomic ring `Phi_71`, a field modulo p61

Not implemented. The question this answers is whether one ring change removes findings 1 and 2,
and what it does to size. Numbers come from `notes/compress/splitting.py`, `notes/compress/ring_params.py` and `notes/compress/size_model.py` (they use the
same root-Hermite criterion as `params.rs`, `delta_0 = 2^((log2 beta_2)^2 / (4 kappa n log2 q))`,
with `delta_0 <= 1.0045` taken as 128 bits).

### Which ring

A cyclotomic ring keeps products of short elements short; the question is how `Phi_m` splits
modulo `p61 = 127 * 2^54 + 1`. `X^64 + 1` (`m = 128`) splits into 64 linear factors, which is the
root of finding 1. Measured splitting of nearby cyclotomics:

| `m` | degree | factors mod p61 |
|---|---|---|
| 128 (today) | 64 | 64 of degree 1 |
| 192, 160 | 64 | 32 of degree 2 |
| 67 | 66 | 11 of degree 6 |
| 59 | 58 | 2 of degree 29 |
| 53 | 52 | irreducible |
| **71** | **70** | **irreducible** |
| 79, 83 | 78, 82 | irreducible |

`Phi_71` is irreducible modulo p61 (p61 has order 70 modulo 71), so `R_q = Fp61[X] / Phi_71(X)`
is the field with `p61^70` elements. `Phi_53` is also a field but too small for the challenge sets
below: with every one of its 52 coefficients nonzero in `{+-1, +-2}` there are `4^52 = 2^104`.

* **Products.** In the power basis `1, X, ..., X^69`, compute modulo `X^71 - 1` (a cyclic
  convolution) and subtract `h_70 * Phi_71`. So `||a b||_inf <= 2 ||a||_1 ||b||_inf`: expansion
  factor 2, against 1 for `X^64 + 1`. A product has 139 coefficients before reduction, so it needs
  a length-256 cyclic NTT over Fp61: about five times the butterflies of today's length-64
  negacyclic transform. Matrix-vector products can stay in the length-256 evaluation domain and
  reduce once per output.
* **Data layout.** Coefficients 0 to 63 carry column values, 64 to 69 are zero, so tables keep
  their power-of-two layout (9% of the ring unused).
* **Evaluation map.** The `Z[X^16]` subring trick goes. The trace form of `Q(zeta_71)` is
  `Tr(X^i X^-j) = 71 [i = j] - 1`, so `<a, b> = (Tr(a sigma(b)) + (sum a)(sum b)) / 71` with
  `sigma : X -> X^-1`: inner products with public vectors stay linear functionals of products,
  which is what the tier checks and the eval rings need. This is the one part of the protocol that
  has to be re-derived, not re-parameterized.

### Challenges and fold error

In a field, a nonzero polynomial of degree `d` has at most `d` roots, so a check at one challenge
drawn from a set `C` of distinct ring elements errs with probability at most `d / |C|`, with no
assumption on how the challenge is distributed across slots. Challenges with exactly `w` nonzero
coefficients in `{+-1, +-2}` (`|C| = C(70, w) 4^w`, `||c||_1 <= 2 w`):

| use | degree of the check | `w` | `log2 abs(C)` | error per check |
|---|---|---|---|---|
| Akita tier folds | 1 | 32 | 130.2 | `2^-130.2` |
| LaBRADOR fold, arity 3 | 4 | 34 | 134.56 | `2^-132.56` |

One lane everywhere: the three tier fold lanes, the three LaBRADOR linear lanes and the per-slot
weakness all go. Today the LaBRADOR link is `2^-58.4` per round.

### Norm margins

At the 2^20-bit table (bit column, `d0 = 32`, `d0 d1 = 128`). As finding 2 explains, nothing
bounds a folded tier vector beyond its digits, so the bound Module-SIS has to bind is the coverage
of the digits, not the honest norm. With tier digits in base `2^12` (balanced, in `[-2047, 2048]`,
inside the LaBRADOR input bound), two digits cover the honest bounds `2^21` (leaf) and `2^22`
(`z1`) and accept up to `2^23`:

| vector | honest `l_inf` | accepted `l_inf` | `l_2` | rank needed | today: rank needed |
|---|---|---|---|---|---|
| folded leaf `w` (under `A2`), 2 digits | `2^21.0` | `2^23.0` | `2^30.1` | 9 | 26 |
| folded `z1` (under `A1`), 2 digits | `2^22.0` | `2^23.0` | `2^30.4` | 9 | 17 |
| LaBRADOR final, arity 3, two base-`2^15` digits | | `2^28.2` | `2^35.4` | 12 | 10 |

Today's base-`2^11` digits would need three per vector here and accept `2^32`, rank 15; the digit
base matters as much as the challenges. The LaBRADOR final norm is checked directly, so its row
is the bound itself.

Finding 2 goes away: the tiers need rank 9, below today's 12, because the challenges are short
instead of `Subring4` elements with coefficients up to 2048. The LaBRADOR final witness gets wider: the expansion factor and `w = 34` give
`||x u||_inf <= 136 ||u||_inf`, compounded over the powers of `x` in a fold. An earlier version
of this note paired arity 4 with two base-`2^13` digits, which does not close: a fold grows by up
to `1 + 136 + 136^2 + 136^3 > 2^21`, more than two such digits hold. The parameters must make the
digits cover the fold of the digits. Arity 2 does, but a two-digit witness then does not shrink;
arity 4 needs three base-`2^11` digits (rank 14, shrink 3/4) or two base-`2^22` digits (rank 23).
The working choice, implemented in `lab.rs`, is arity 3 with two balanced base-`2^15` digits:
growth `1 + 136 + 136^2 = 18633 < 2^14.2`, final witness below `2^28.2`, rank 12, shrink `2/3` a
round, and a degree-4 fold identity.

### Size

Modelled for the LaBRADOR part of a 2^20-bit opening (the same model reproduces today's 91.5 KiB
of commitments and 34.3 KiB of cross terms exactly):

| design | LaBRADOR witness | rounds | sent | final witness | total |
|---|---|---|---|---|---|
| today (`X^64 + 1`, rank 12, 3 lanes) | 6444 rings | 4 | 125.8 | 41.0 | 166.8 KiB |
| `Phi_71`, rank 9 tiers, rank 12 LaBRADOR, arity 3, 1 lane | 2425 rings | 4 | 83.4 | 61.5 | 144.9 KiB |
| `X^64 + 1`, and outer commitments instead of block commitments | | 5 | 71.5 | 47.9 | 119.4 KiB |
| `Phi_71`, and outer commitments (arity 3) | | 6 | 50.0 | 75.6 | 125.7 KiB |

The ring change fixes soundness and saves 22 KiB; the outer commitment helps either ring, by
less than the earlier arity-4 rows suggested. Neither gets the opening under 64 KiB: with one
outer commitment per round in place of three block commitments, the digits of the inner
commitments that join each round's witness keep it from shrinking below about 216 rings (the
fixed point of `bw = (2 bw + 2 * 3 * 12 * 3) / 3`), and the optimum stops at 295 rings at 30 bits
per coefficient. The model prices every final coefficient at the widest bound, so its figures are
upper estimates; a finer model would lower the last row, though not by the 62 KiB that separate
it from 64. A ring element over a 61-bit modulus is
534 bytes; the floor of any design here is set by that number. Under 64 KiB for the whole proof
needs an outer layer over a smaller modulus, which proves the verifier of the Fp61 statement
rather than opening it (recursion), not a re-parameterization of this one.

### Implementation status (approved, in progress)

Built next to the shipped ring, not used by any opening yet:

* `crates/dsig-lattice-pcs/src/ring71.rs`: the ring, its length-256 evaluation domain, inverses,
  the challenge sampler and the wire codec.
* `crates/dsig-lattice-pcs/src/lab.rs`: the LaBRADOR commit-and-fold over a ring trait, with the
  `Ring71` instance (arity 3, two base-`2^15` digits, rank 12, one lane). `Ring71` admits only
  evaluations of reduced elements: an earlier version accepted any 256-slot vector, which can
  multiply to zero against a challenge while hashing as a nonzero element (found in review; fixed
  by construction, with a tooth).
* `lean/Dsig/Crypto/Phi71Chal.lean`: the challenge sets as lists, their size `C(70, w) 4^w`
  proved, and their elements pairwise distinct in the ring. `Phi71Field.lean` (irreducibility by
  35 Ben-Or certificates, and the two fold-error statements) is being checked on the build box.
* A tooth for the shipped ring: two valid fold challenges whose difference is a zero divisor.

Not built: the Akita tiers over `Phi_71` (the trace-form evaluation map), the outer commitments,
and a flag selecting the ring in `dsig-compress`. The default is unchanged.

The LaBRADOR part alone, measured on the build box (`--example bench_lab_rings`, native, load
average 8 to 10 during the run, random relations of the stated witness lengths):

| ring | witness | rounds | proof | prove (1 / 8 threads) | verify (1 / 8 threads) |
|---|---|---|---|---|---|
| `X^64 + 1` (shipped) | 6444 | 4 | 160.5 KiB | 65 / 81 ms | 20.0 / 26.5 ms |
| `Phi_71` | 2425 | 6 | 146.2 KiB | 218 / 143 ms | 85.3 / 50.1 ms |
| `X^64 + 1` | 2425 | 2 | 115.2 KiB | 20 / 20 ms | 5.5 / 13.5 ms |
| `Phi_71` | 6444 | 8 | 192.9 KiB | 529 / 355 ms | 230.8 / 123.3 ms |

At the witness each design needs, `Phi_71`'s LaBRADOR part is 9% smaller and its verifier about
four times slower on one thread (each product costs a length-256 transform against a length-64
one, and the witness shrinks by `2/3` a round instead of `1/2`). At equal witness lengths it is
larger and slower: the size gain comes only from the tiers' single lane, which is not built yet,
and the soundness gain (one slot, `2^-132` a round instead of `2^-58.4`) is the reason for the
change. Before the reduction was batched (one per output instead of one per product) the
single-thread verifier took 587 ms.

### Cost of the change

`ring64.rs` (arithmetic, NTT, wire format), `challenge.rs` (new sets, no monomial cofactors), the
tier evaluation map in `sumcheck.rs` and `fold_rel.rs`, `params.rs`, and the Lean extraction in
`Dsig.Crypto.AkitaLatticePcs`, whose monomial-difference cofactor becomes `c - c'` as the slack.
The two-transcript extraction is simpler in a field: every nonzero difference is invertible.

## What is not done

* **The guardrail turn is not wrapped.** It is an HVZK PIOP over HVZK WHIR. Akita and LaBRADOR as
  implemented are binding and not hiding: an opening reveals tier evaluations and a folded
  witness. Swapping the WHIR opening for a lattice opening would publish functions of the private
  state. A hiding outer layer (masking the first fold with rejection sampling or flooding, and
  blinding the tier evaluations) is not built.

  What it would buy is measured (`--example guardrail_split`). A turn proof is 1406.6 KiB:

  | part | KiB |
  |---|---|
  | WHIR opening, table 0 | 304.1 |
  | WHIR opening, table 1 | 465.5 |
  | WHIR opening, Libra masks | 294.7 |
  | WHIR opening, inverse columns | 308.7 |
  | WHIR commitments | 0.3 |
  | PIOP transcript (sumchecks, evaluations, framing) | 33.2 |

  97.6% of it is four separate openings. One hiding lattice opening of the four oracles stacked,
  at today's 174 to 204 KiB, would make the turn about 210 to 240 KiB, six times smaller; under
  64 KiB needs that opening under 30 KiB, which is the same ring redesign as above.
* **The bridge is not private.** It sends counts in the clear. The private bridges
  (`prove_ring_switch` over HVZK WHIR, and the BitZ bridge) were not connected to the lattice
  commitment, for the same reason: with a non-hiding commitment there is nothing left to keep
  private. The aggregate needs no privacy (its hints are public), which is why it was the target.
* **No recursion.** The inner GKR and wiring transcripts are shipped, not verified inside the
  outer proof.
* **The outer extractor is a hypothesis, not a theorem** (`extractor` in
  `wrap_end_to_end_sound`), and the sumcheck between batching and bridge is a hypothesis of the
  composition theorem (`link`).
* **Tables above 2^26 bits** (88 signatures) are outside `AkitaShape`.

## Hot loops as byte-decomposed int8 GEMMs

A design note, not an implementation: nothing below is built or measured.

Every commitment in this layer is `A s` with `A` uniform over Fp61 and `s` short, and the natural
integer form avoids the NTT altogether. Write the rank-12 matrix over the ring as its
coefficient-domain expansion `A_exp`, a `768 x 64 m` integer matrix in which each ring entry is
its `64 x 64` negacyclic rotation block. Then committing `S` witness vectors at once is the plain
product `Y = A_exp S_mat`, with `S_mat` of shape `64 m x S`.

* **Decomposition.** `A_exp` is public: precompute its 8 byte planes `A_j` (61 bits in balanced
  base-256 digits). A witness digit is 11 to 13 bits: two balanced int8 planes `S_k`. Then
  `Y = sum_{j,k} 2^(8j + 7k) (A_j S_k)`, sixteen int8 GEMMs.
* **Accumulators.** A product of two balanced bytes is below `2^14`, so an int32 accumulator
  (4-way int8 dot products, which is the packed dot product of RDNA2 and the MXU's native
  operation) is exact for `2^17` terms. A LaBRADOR block is at most a few thousand rings, so
  columns are processed in tiles of 2048 coefficients-by-64 and tile sums recombined.
* **Recombination.** `768 x S` outputs, each a sum of sixteen shifted int32 values reduced modulo
  p61: negligible next to the GEMMs.
* **Bit columns** need one plane: the leaf commitment is `A_exp B` with `B` a 0/1 matrix, eight
  int8 GEMMs, and replaces the per-bit additions of 12 x 64 field elements.
* **The NTT as a GEMM.** A forward NTT of a batch of short rings is `V X` with `V` the fixed
  `64 x 64` matrix of root powers: the same sixteen plane products. For full-width inputs both
  operands have eight planes, sixty-four products, and it is better left to the CPU; so are the
  verifier's lane accumulations, which multiply two full-width values per slot.
* **Folds.** `z = sum_b x^b u_b` multiplies short digits by powers of a short challenge. `x` has
  sixteen coefficients `+-1` (additions only); `x^2` and `x^3` have coefficients up to `2^12`, two
  planes, four GEMMs.

The schoolbook rotation block costs 64 multiply-accumulates per coefficient where the NTT costs
about 6 butterflies of 61-bit arithmetic; on hardware whose unit is an int8 dot product the first
is the cheaper one, and it is the shape `dsig-vulkan` would take for these loops.
