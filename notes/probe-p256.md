# Probe: P-256 by short scalars and polynomial identities

Source: an outside model's proposal (§4 of "boundary politeness", 2026-11-29). In brief:

1. *3-D lattice short scalars.* Reduce `{(k1, k2, k3) : k1 + k2 u1 + k3 u2 ≡ 0 (mod n)}`, take
   a vector with `‖k‖∞ ≤ n^(1/3) < 2^86`, and prove `k1 R + k2 G + k3 Q = O` with an 86-step
   Straus–Shamir loop instead of 256 steps.
2. *Solinas identity at a random point.* Write field elements in base `t = 2^32`, where
   `p(t) = t^8 - t^7 + t^6 + t^3 - 1`. Check `A B - Q p - C = (t - 2^32) K` at one random
   `α` per step, with every coefficient bound discharged by a batched byte-lookup range check.
3. Claimed result: about 36 KiB per proof and under 10 ms of prover time.

Baseline is the pinned `p256_ecdsa` descriptor at `aa6b697`. Its `ec` table has 512 rows of
3,652 committed columns. Of those columns, 307 hold values and 3,345 hold bits: 13 flags,
2,144 bits of numbers and 1,188 carry bits. The `fin` and `key` tables have 2 rows each, and
the total is 1,882,444 committed cells. I proved it on a quiet 24-core workstation (load 8 to 11,
`target-cpu=native`, `p256_ecdsa_circuit ecdsa_honest_rfc6979_proves`, three runs). The prove
times were 10.59, 10.82 and 11.11 s, the witness took 0.42 s, verify took 0.12 s, and the
proof was 1,413,917 bytes.

## Verdicts

| part | verdict | why |
| --- | --- | --- |
| 86-bit 3-D lattice | **kill** | wrong relation: the point equation fails on every signature (0/1,000) |
| 128-bit 4-point (Antipa et al.) | **promote** | 512 → 256 `ec` rows: 1.86× fewer cells with bits, 1.16× with today's pulls, 1.7× with shared ones (modelled) |
| identity at a random `α` | **kill** | commits the same cells as the carry chain; needs a post-commit challenge |
| range checks by lookup instead of bit columns | **promote** | the bit columns are 92% of the row |
| Solinas folding of the quotient | **promote with today's IR** | halves the pulls, and each pull costs a `2^W`-row multiplicity column today |
| all three, today's IR (W = 8) | **promote** | 1,882,444 → 259,700 cells (7.2×, modelled) |
| shared-multiplicity pull (IR change) | **needs the IR change** | 144,244 (Solinas, W = 8) or 147,828 (plain, W = 13) cells, 13×; the two are within the model's error |
| "36 KiB, < 10 ms" | **kill** | the proof is mostly WHIR openings, which these changes shrink but do not remove |

Prover time and proof bytes of every variant are **not measured**; see below.

### 1. The 86-bit lattice is the wrong lattice

`k1 R + k2 G + k3 Q = O` with `R = u1 G + u2 Q` and an unknown `log_G Q` holds only if two
congruences hold: `k2 ≡ -k1 u1` and `k3 ≡ -k1 u2 (mod n)`. That lattice has determinant `n²`,
so its shortest vector is about `n^(2/3) ≈ 2^171`. The proposal's single congruence
`k1 + k2 u1 + k3 u2 ≡ 0` defines a lattice of determinant `n`, and its short vectors are not
solutions of the point equation.

Falsifier: `scripts/p256_short_scalars.py 1000 7`, with exact P-256 arithmetic and 1,000 random
keys and signatures (seed 7, on the same workstation). The shortest vector is taken in the sup norm among
small combinations of an LLL-reduced basis.

| relation | max scalar bits | `k1 R + k2 G + k3 Q = O` |
| --- | --- | --- |
| proposal, `k1 + k2 u1 + k3 u2 ≡ 0` | 86 | **0 / 1,000** |
| correct 3-D, both congruences | 171 | 1,000 / 1,000 |
| Antipa, `v u2 ≡ w`, `v R = w Q + a0 G + a1 (2^128 G)` | 128 | 1,000 / 1,000 |

The idea survives once it is corrected to what Antipa, Brown, Gallant, Lambert, Struik and
Vanstone published ("Accelerated verification of ECDSA signatures", SAC 2005). Reduce the
2-D lattice `{(v, w) : v u2 ≡ w (mod n)}`. By Minkowski's theorem it always has a vector with
`|v|, |w| ≤ √n < 2^128`. Then `v R - w Q - a0 G - a1 G' = O`, where
`a0 + 2^128 a1 = v u1 mod n` and `G' = 2^128 G` is a constant. Since `0 < |v| < n` and `n` is
prime, `R = u1 G + u2 Q`. That gives four scalars of at most 128 bits, so 128 doublings.

Splitting further does not pay. Splitting `R`'s or `Q`'s coefficient into 86-bit parts needs
`2^86 R` or `2^86 Q`, and each costs 86 doubling rows of a witness point. Only `G`'s parts are
free constants.

The circuit must also:

* witness `y_R` and check that `R` is on the curve (`x_R` is the existing `xc`);
* bound `|v|, |w|, a0, a1 < 2^128`. The bus already builds each scalar from 128 committed bits,
  as `ua`, `ub` are built today, so this comes from the row count rather than from a range check;
* check `v ≠ 0` as an integer. Then `v ≢ 0 (mod n)` follows from `|v| < 2^128 < n`;
* check both congruences mod `n` in `fin`;
* handle the signs of `v` and `w` by negating `y`. Each sign is one committed bit, used both in
  the `fin` congruence `v u2 ≡ w` and to choose `±R`, `±Q` in the table;
* constrain the 16-row table: each entry is a group-law row adding two earlier entries, as row
  `0` computes `G + Q` today. It is not a free witness.

The group law in each row already enforces every exceptional case (flags `fa` to `fe`), so the
proposal's hash-to-curve offset point is not needed.

### 2. The identity at a random point saves nothing

The slot gadget already checks `A B - q p - C = 0` over `ℤ` with signed carries `t_k`, in groups
of `g` limbs (base `B^g`; `g = 3` today). Writing that as `D(t) = (t - B^g) K(t)` over the grouped
coefficients is the same equation: `K`'s coefficients are the carries with their signs flipped.
Checking it at a random `α` replaces about 13 gates by one gate. Gates are not committed. `K` still has to be committed and range-checked, so the
committed cells do not change.

There are two further problems:

* The check needs a verifier challenge after the commitment, so the descriptor would need a
  second phase.
* `t = 2^32` limbs give product coefficients of about `2^67`, above the 61-bit field. Then a
  field identity no longer implies the integer identity. A middle coefficient
  `L (2^W - 1)²` fits for every `W ≤ 28` and fails from `W = 29`.

### 3. The real gain: range checks by lookup

Of the 3,652 columns in a row, 3,345 are bits, and those bits exist only to bound the limbs. A
limb can instead be bounded by a LogUp-GKR pull into a range table of `2^W` rows. The pull
commits no helper column. However, an `EmitLogUpPull` is one lookup per source row, balanced
against its own multiplicity column in the target table (`logupPullSat`). The linmem bus
allows only 0/1 multiplicities, so it cannot absorb repeated values either. Today, then, every
range-checked limb column adds `2^W` committed cells. The existing range construct,
`EmitBeforeBound` (Datalog's `rank_range` and `lt*`), is built the same way: one multiplicity
column per bound. A check `x < 2^W` is `lower = 0, upper = x + 1`. That is what made W = 13
lose: 282 pulls × 8,192 rows is 2.3M cells. A pull has one source table, so the 16-row Antipa
table pays for its own pulls as well. A pull with many source terms sharing one multiplicity is natural
in LogUp-GKR, which batches every fraction anyway, but neither the IR nor its Lean semantics
has one.

`scripts/p256_cell_model.py` counts columns with the emitter's own formulas:
* the bound is `PX.bd` of the largest slot, `s1`'s right side, `(4L + Lq)(B-1)² + 2(B-1)`;
* the coefficient count is the length of `offP`, `L + Lq`;
* `g` is the largest value that `Gadgets.slotFits` admits, with `off = 2^(cb-1)`.

From these alone it reproduces the pinned row: `g = 3`, 13 carries of 21 bits, 6 linear carries
of 8 bits, 3,652 columns and 1,882,444 cells. The `fin` and `key` tables are counted at today's
bit cost in every variant. For other widths `L = ⌈260 / W⌉`. Only the W = 13 row is checked
against an emitted descriptor; the others are the same formulas at other parameters.

| variant | `ec` rows × cols | cells, IR today | cells, shared multiplicity | pulls per row |
| --- | --- | --- | --- | --- |
| today (bits, W = 13) | 512 × 3,652 | 1,882,444 (1.0×) | — | 0 |
| Antipa, bits | 256 × 3,656 (+16-row table) | 1,014,388 (1.9×) | — | 0 |
| lookups, W = 8 | 512 × 674 | 469,836 (4.0×) | 357,964 (5.3×) | 438 |
| lookups, W = 13 | 512 × 436 | 2,545,996 (0.7×) | 244,044 (7.7×) | 282 |
| lookups + Antipa, W = 6 | 256 × 828 | 312,500 (6.0×) | 245,236 (7.7×) | 526 |
| lookups + Antipa, W = 13 | 256 × 440 | 4,759,924 (0.4×) | 147,828 (12.7×) | 282 |
| Solinas + lookups, W = 8 | 512 × 452 | 301,900 (6.2×) | 244,300 (7.7×) | 226 |
| Solinas + lookups + Antipa, W = 4 | 256 × 846 | 263,636 (7.1×) | 250,084 (7.5×) | 424 |
| **Solinas + lookups + Antipa, W = 8** | 256 × 456 | **259,700 (7.2×)** | **144,244 (13.1×)** | 226 |
| Solinas + lookups + Antipa, W = 16 | 256 × 288 | 20,283,380 | 163,828 (11.5×) | 154 |

The script prints the full scan, W = 4 to 16. The model computes the Solinas fold matrix of
`p(t)` exactly. The rows have absolute sums of 5 to 9, and the model uses the maximum, 9. It
doubles that bound
for the constant offset that makes negative entries nonnegative, which widens the carries.
The quotient width comes from that bound: 5, 3 and 2 limbs at W = 4, 8 and 16, against `L + 1`
without folding. The limbs must divide 32, so W is 4, 8 or 16. With today's IR Solinas wins (260k cells against 313k for the best plain layout with Antipa),
because it has about half the pulls of plain lookups at the same W (226 against 438 at W = 8),
and each pull pays for a multiplicity column. Under today's IR the Antipa table costs almost as
much as it saves: 301,900 → 259,700 at W = 8. Committing that 16-row table's limbs as bits
instead of pulls would make it cheaper; the script does not count that option. With a shared multiplicity, Solinas at W = 8 and plain lookups
at W = 13 (which are not aligned with `p`) come within 3% of each other, which is inside the
model's error.

### Prover time and bytes: not measured

Prove time does not scale with committed cells across our own circuits. On the same box, SHA-256
(39,680 cells) takes 0.64 s, AES-128-GCM (455,728 cells) takes 5.48 s, and P-256
(1,882,444 cells) takes 10.8 s. The P-256 table is mostly booleanity gates on bit columns.
A projected time for a 145k to 260k-cell variant from these points is therefore not a measurement,
and I do not give one.

The proof has one WHIR batch block per committed column (`31d5eb5`), so cutting the columns
from 3,652 to 456 should shrink it too. That is also not measured. In the passkey, P-256's
adapter costs 2.29 MB: every committed column is evaluated as bits of the spine table and then
bridged, so that cost scales with the column count. The panzk design note (b9ba9b6) proposes
bridging only the interface columns. The two changes are independent.

## Build plan

What would change the verdict is the built descriptor measured against `aa6b697` on the same
box: committed cells, rows, prove time and proof bytes.

1. **Range lookups with Solinas limbs, today's IR (W = 8).**
   * Add a `rng` table of 256 rows to `ecdsaDescriptor`, as Datalog does, with one pull and one
     multiplicity column per range-checked limb column.
   * Replace `packGates` and the bit columns of `lam inv x3 y3` and of the quotients with those
     pulls.
   * Use byte limbs aligned with `p`, and fold each product's high coefficients by the fixed
     matrix of `p(t)`, so each quotient is 3 limbs.
   * Commit the carries as byte limbs. The top limb is pulled shifted (by `2^(8·k - cb)`), so
     the carry keeps exactly the `cb` bits that `slotFits` was computed for. Three full bytes
     for a 21-bit carry would break `slotFits` (4.3× `p61` at W = 8).
   * Soundness: `Gadgets.slot_sound` takes `PX.Ok` (every limb in `[0, B - 1]`) and carries
     made of bit columns (`carryE`, hypothesis `hc`). It has to be restated with carries made of
     range-pulled limbs. Its arithmetic needs only `|t_k| ≤ 2^(cb-1)`, which exact-width limbs
     give. The fold is a fixed linear map on the `toPoly` coefficients. Its integer correctness (`t^k ≡ fold(t^k) mod p` for every `k`) is a
     closed check, decidable by `rfl` on a Bool checker. `p256Ecdsa_sound` keeps its statement.
   * Rust: `p256_ecdsa_circuit.rs` assigns limbs and multiplicities instead of bits.
2. **Antipa short scalars.** Set `K = 128` and `logRows = 8`. Add a 16-row table of the sums
   of `{±R, ±Q, G, G'}`, pulled by a 4-bit index (as `ec_gq` is pulled today). Add to `fin`:
   `v u2 ≡ w`, `v u1 ≡ a0 + 2^128 a1 (mod n)`, `v ≠ 0`, and `R` on the curve. The soundness
   proof changes where `R = u1 G + u2 Q` is derived. It now goes through
   `v R = v u1 G + w Q` and the invertibility of `v` mod the prime `n`. The theorem still names
   the extracted `(r, s)`, and `(v, w, a0, a1, y_R)` are auxiliary.
3. **Shared-multiplicity pulls (IR, `dsig-piop`, Lean `logupPullSat` and `piop_sound`).**
   * Let one pull carry a list of `(selector, tuple)` source terms against one multiplicity.
   * The prover and verifier already batch every fraction in one LogUp-GKR, so the protocol
     change is the term list.
   * This takes the P-256 tables from 260k to about 145k cells, and every other descriptor
     that range-checks gets the same discount.
4. **Open, not started:**
   * prove time and proof bytes of any variant;
   * whether a range table shared across passkey coprocessors changes the best W;
   * whether the 1.9× of step 2 survives once the 16-row table and the new `fin` slots are
     emitted.
