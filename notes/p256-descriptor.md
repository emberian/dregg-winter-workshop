# P-256 ECDSA descriptor: byte limbs, range pulls, Solinas fold, short scalars

Follows `notes/probe-p256.md`, whose build plan this implements. Baseline is `p256_ecdsa`
(13-bit limbs committed as bits, pinned at `aa6b697`).

## Variant A: `p256_ecdsa_a`

Built, pinned and proved.

* **Generator.** `Dsig.Emit.P256.p256EcdsaCfgA` (`lean/Dsig/Emit/P256/Ecdsa.lean`): 32 byte
  limbs; `ec`'s numbers and carry digits are range-checked by one LogUp pull per column into
  a 256-row table `rng`; the four product slots fold their high coefficients by the Solinas
  matrix of `p = t^32 - t^28 + t^24 + t^12 - 1` (`P256/Fold.lean`, `solinasCols`), so each
  `ec` quotient is 3 limbs; carry groups of 4 limbs, carries of 24 bits (3 byte digits) in the
  product slots and 16 in the linear ones. `fin` and `key` (two rows each) keep bit columns.
  The configuration knobs default to today's layout, which re-emits byte-identical.
* **Key.** `ec` holds `Q` in committed limbs tied to row `0` of `key` by the pull `ec_key`
  (`keyPull`), not in public limbs on all 512 rows: the key is public on `key` row `0` only,
  which is also the layout a committed key needs.
* **Carry width.** Rounding a carry up to whole byte digits keeps `slotFits` at `g = 4`, so no
  top limb needs a shifted pull: `Slot.cdig` makes a carry `cb / cdig` digits of base
  `2^cdig`, and `slot_sound` needs only each digit in `[0, 2^cdig)`.
* **Fold.** `PX.fold` is a fixed nonnegative matrix applied to a coefficient list, bounded by
  its largest row sum (7 for the positive part, 4 for the negative). `fold_cg`: given the
  closed check `foldOk` (column `k` of `pos - neg` has value `B^k mod p`, evaluated by the
  kernel), the two folds of any coefficient list no longer than the matrix differ by a value
  congruent to the list's. `modSlot` states each product slot as the folded identity;
  `modSlot_cg` turns it into the congruence mod `p` that `ec_add` consumes.
* **Proof.** `p256EcdsaA_sound` (`lean/Dsig/Emit/P256EcdsaASound.lean`) has the conclusion of
  `p256Ecdsa_sound`: the extracted `(sigR, sigS)` verify under FIPS 186-5. It is the generic
  `ECfg.ecdsa_sound`, now covering both layouts, with the configuration's closed side
  conditions discharged by the kernel. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
  Built on a Linux workstation (the file needs more than a 3 GB memory cap).
* **Rust.** `EcdsaCircuit::get_a()` with `LAYOUT_A`; the quotients come from limb polynomials
  folded by `solinas_cols`, a transcription of `solinasCols` that the slot gates check.
* **Tests** (`crates/dsig-realcrypto/tests/p256_ecdsa_a.rs`, all passing): the extracted
  signature is RFC 6979 A.2.5's; the honest proof verifies; `lam_l0 = 300` on a row where no
  gate reads `lam`, and a carry digit of `s1` raised by 256 with the next lowered by 1, keep
  every gate satisfied and are rejected by the verifier (not by the zerocheck); a folded
  quotient off by one fails the `ec` zerocheck; `qx_l0` changed on a doubling row (no gate
  reads it) is refused by the `ec_key` pull.

### Where the cells are (`examples/p256_cells.rs`)

| descriptor | committed cells | hiding batch | hiding psi | bus terms |
| --- | --- | --- | --- | --- |
| `p256_ecdsa` | 1,882,444 | 7,529,776 (2^23) | 51,320 | 8 |
| `p256_ecdsa_a` | 341,980 | 1,367,920 (2^21) | 4,198,520 (2^23) | 548 |

In hiding mode (`prove_zk`) every bus term commits a blinded Ext5 inverse per row, 20 cells
per row. A's 270 range pulls are 275 terms on `ec` (512 rows) and 270 on `rng` (256 rows), so
psi is 75% of A's committed field elements: 5.57M against today's 7.58M, 1.36x, not the 5.5x
of the descriptor's own cells. In non-hiding mode there is no psi.

Levers, not built yet:

* a pull with many source terms against one multiplicity (variant C, in progress) removes
  the 270 `rng` terms, 1.38M psi cells;
* one committed inverse for `k` lookups of one row (denominator `prod_i (alpha - x_i)`, a
  degree `k + 1` check) divides the `ec` side's 2.82M by `k`. That is a change to the hiding
  mode's psi layout in `crates/dsig-piop/src/zk.rs` and its Lean model.

### Timing and bytes

Byte counts are deterministic. Times below were taken on a loaded workstation (correctness
runs) and are not quiet timings; dedicated quiet-server numbers (three runs, `target-cpu=native`,
`examples/p256_bench.rs`) are **pending**.

| hiding mode, `prove_zk` | proof | prove (loaded) | verify (loaded) |
| --- | --- | --- | --- |
| `p256_ecdsa` | 1,413,917 B | 63 s, 100 s | 0.22 s |
| `p256_ecdsa_a` | 1,910,085 B | 90 s, 226 s | 0.33 s |

### With the shared range pull and grouped inverses

`p256_ecdsa_a_shared` (`p256EcdsaAShared_sound`, pinned at `edfef3a`) makes `ec`'s 270
range-checked columns the source terms of one pull against one multiplicity column. The
hiding mode now commits one blinded inverse per group of up to 4 bus terms of a table, the size
chosen per descriptor so that psi and the batch share one WHIR opening when they can
(`dsig_piop::zk::psi_group_size`, `00e145e`). One run each on a Linux workstation, back to back (bytes
exact, times rough):

| | committed cells | psi cells (k) | hiding proof | prove | non-hiding PIOP |
| --- | --- | --- | --- | --- | --- |
| `p256_ecdsa` | 1,882,444 | 20,560 (4) | 1,394,143 B | 22.1 s | 441,228 B |
| `p256_ecdsa_a` | 374,750 | 1,054,800 (4) | 1,463,780 B | 15.5 s | 1,086,424 B |
| `p256_ecdsa_a_shared` | 305,886 | 1,418,320 (2) | 1,446,960 B | 14.0 s | 731,344 B |

The A variants prove in about two thirds of the time and stay 4 to 5% larger in hiding mode,
the difference being the WHIR opening (1.00 MB against 0.70 + 0.22 MB). The non-hiding column
is before the term-folded GKR, which takes `p256_ecdsa_a` to 376,224 B.

### In the passkey (panzk, non-hiding `prove_deferring`)

`panzk-passkey`'s `ecdsa` tests pass on A (all 8, with the prove tests; the adapter patch
switches the descriptor, the widths and the deferred columns, `ec` having none). Fixed
statement:

| | spine table | proof | ECDSA part | ECDSA PIOP | bit evaluations | bridges |
| --- | --- | --- | --- | --- | --- | --- |
| `p256_ecdsa` | 2^24 bits | 3,362,046 B | 2,737,828 | 445,162 | 1,427,040 | 865,626 |
| `p256_ecdsa_a` | 2^23 bits | 4,186,144 B | 3,656,446 | 1,092,736 | 1,497,760 | 1,065,950 |

The table halves and the proof grows 24.5%. The PIOP part is the bus terms: the LogUp GKR
(`crates/dsig-piop/src/logup.rs`) runs one tree per table but sends 4 Ext5 per *term* at every
layer.

**Term-folded GKR** (prototype, not landed): one tree per table over (term, row), leaves
term-major and padded with `0/1`, so every layer sends one fraction whatever the number of
terms; the verifier forms the leaf claim `Σ_t eq(r_t, t) leaf_t` from the column evaluations
it already has; buses are separated by `alpha - gamma (b + 1)` and one global balance replaces
per-bus balance. Non-hiding PIOP bytes (ideal oracle, so no openings):

| | bus terms | today | folded |
| --- | --- | --- | --- |
| `p256_ecdsa` | 8 | 441,228 B | 439,668 B |
| `p256_ecdsa_a` | 550 | 1,086,424 B | 376,224 B |

It lands with the Lean PIOP model and `piop_sound` (the global balance argument) and the
differential KAT; the passkey switch waits for it and for the shared-multiplicity pull.

## Variant B: 128-step ladders need the group law

The specification `ecdsaVerify` (`P256/Spec.lean`) is computational: a 256-step Shamir ladder
over `Curve.pointAdd`. Today's circuit follows exactly that addition chain, so its proof never
uses the group law. Any ladder of 128 steps computes a different chain, and equating it with
the specification needs associativity and commutativity of `Curve.pointAdd`, which the repo
does not have.

* **Antipa et al.** (`v R - w Q - a0 G - a1 2^128 G = O`, `v u2 ≡ w`, `v u1 ≡ a0 + 2^128 a1`)
  needs more: cancelling `v` in `v R = v (u1 G + u2 Q) + n Y` needs `n P = O` for every curve
  point, i.e. `#E(F_p) = n` (cofactor 1), which rests on Hasse's bound.
* **B'** (public table): `Q` is public in `p256_ecdsa`, so the verifier computes `2^128 Q` and
  the 16 subset sums of `{G, 2^128 G, Q, 2^128 Q}` itself and supplies them as a public table.
  Four 128-bit scalars (the halves of `u1`, `u2`), 256 `ec` rows, no `fin` congruences, no
  witness `R`, no signs, no table rows to constrain; it needs the group law but not the
  group order.
* **Which wins where.** B' needs `Q` public. With the key committed (the zero-knowledge
  passkey), `2^128 Q` costs 128 more doubling rows in circuit, and Antipa's 256 + 16 rows win.

Not built yet: both need a formal Weierstrass group law (Mathlib has
`WeierstrassCurve.Affine.Point`'s `AddCommGroup`; transporting `Curve.pointAdd` to it means
adding Mathlib to the Lean project, a repo-wide decision), and Antipa also needs
`#E(F_p) = n`.

## Open

* quiet-box timing of A against today's descriptor;
* variant C (shared-multiplicity pull) and A over it;
* the hiding-mode lever above;
* B' and Antipa: generator, Rust, measurement; soundness blocked on the group law (and, for
  Antipa, the group order);
* the passkey switch to A (panzk), and hardware costing of the hot loops.
