# Four table reads per recursive bank slot

The q32 [positional predecessor](registered-ordinals.md) has 28,871
coefficients including ClaimBatch. The [current guest](../../panzk/lean/PanZk/Zkvm/FpPcs.lean)
reads twelve equality factors per coefficient. A different split needs four.
It uses the existing 256-column reserved pad. The address rule can be
compiled once per book. The table values depend on the child opening point
and must be checked afresh once per opening.

## Derivation

Let f be the first fold width, w the number of word variables, B = 256
and P = 2^(w−f−8) − 1. A row has P available blocks of B words after
its pad. Number the available blocks j consecutively across rows. Its
row is floor(j/P), and its physical column block is 1 + j mod P.
The code index places row bits first, then the eight low column bits,
then the upper column bits. Split the authenticated point r accordingly.
Write eq for the binary multilinear equality weight, least significant bit first.

    H[j] = eq(r[:f], floor(j/P)) · eq(r[f+8:], 1 + (j mod P))
    E[d] = eq(r[f:f+8], d)
    L[d,b] = Σ Y^l E[(d+l) mod B]   over l=0,…,4 with floor((d+l)/B) = b

For slot i let t = 5i, d = t mod B. Its entire weight is

    L[d,0] H[floor(t/B)] + L[d,1] H[floor((t+4)/B)].

Each limb lies in the block of the first or last word. Distributing the
two products recovers its original Y power and all w equality factors.
When there is no crossing L[d,1] vanishes, and the last address stays
inside the allocated table even at the final slot. When a slot crosses
a row, the next H already includes the new row and skips its pad.
No inverses, extra random checks or assumptions on nonzero challenges
are needed. This identity holds separately for each slot, including
those carrying a zero coefficient.

## Differential and operation counts

The [standalone Rust probe](guest-bank-tiles.rs) read the four public
schedule files, summing max(1, sends + 3 products) and adding twice
the width. At each resulting length it compared **every slot** at a
synthetic GF320 point against a limb-by-limb code-index walk. Boolean
points selecting individual words on both sides of boundaries also
passed. The q20 counter covers eight actual row splits. The final row
prices the [candidate ceiling](guest-capacity.md).

| Width | Slots | H entries | Split slots | Table reads in slot loop, old → new | Field multiplications with setup, old → new |
|---|---:|---:|---:|---:|---:|
| q20 | 563 | 11 | 8 | 3,941 → 2,252 | 4,607 → 12,456 |
| q28 | 15,901 | 311 | 248 | 143,109 → 63,604 | 116,939 → 47,420 |
| q31 | 27,620 | 540 | 432 | 331,440 → 110,480 | 279,400 → 75,684 |
| q32 | 28,852 | 564 | 451 | 346,224 → 115,408 | 291,848 → 79,120 |
| q32 | 28,871 | 564 | 451 | 346,452 → 115,484 | 292,038 → 79,158 |
| q32 | 32,768 | 640 | 512 | 393,216 → 131,072 | 331,008 → 88,320 |

These are source operation counts for deriving weights. Each read is
one three-cell field value. The current q32 loop takes 5 + 3 + 2 + 2
reads and uses three selection products and seven table products.
Its setup takes 128 × 26 products. Charge the proposed guest two products
per slot, w−8 per H entry and 256 × (5 × 8 + 4) for L. That last allowance
recomputes all five E values per low key directly and routes four terms
with carry bits. Y shifts are linear. The Rust implementation caches E.
Both counts exclude the common multiply by the coefficient, the hash,
address arithmetic and all SemVM lane rounding. Keep the existing q20
lowering under this model.

## Checked identity and emitted q32 book

In [FpBankTiles.lean](../../panzk/lean/PanZk/Zkvm/FpBankTiles.lean),
`physical` derives the two addresses and low index from a physical row
with a 256-column prefix. `bounds` excludes reserved columns and rows
beyond capacity. `lookup_bounds` covers a partial last block. `slot_eq`
proves the weighted five-limb sum over GF320 agrees with the four-read
expression for arbitrary low and high weight functions. All four theorems
passed the standard-axiom check, as did `q32_row_zero` for the particular
ceiling. The proof covers the arithmetic on natural indices. Equivalence
of the generated SemVM operations to that arithmetic remains open.

The standalone SVB6 book is 76,902 bytes. The Lean compiler reports
these per-row costs before relocation or replication.

| Region | Active rows at 28,871 slots | Body words | Arena ports | Field slots | Field products |
|---|---:|---:|---:|---:|---:|
| Entry | 1 | 46 | 2 | 0 | 0 |
| Low | 256 | 177 | 30 | 98 | 44 |
| High | 640 | 212 | 57 | 48 | 18 |
| Slot | 28,871 | 150 | 20 | 11 | 3 |

The slot has twelve table cell reads, three coefficient cell reads,
three conditional final-value reads and two conditional allocation ports.
Its three products include the multiplication by the coefficient. The
two setup regions always verify all 640 H entries and both L values at
all 256 addresses. That costs 22,784 products even for a short input.
At 28,871 slots this fixed implementation uses **80,526** weight products
before coefficient multiplication. The earlier 79,158 estimate uses
only 564 H entries. Replicating 640 active rows can take 1,024 lanes
in the proving layout. None of these counts predict a receipt size.

On hbox the emitted guest executed with 1, 52, 28,871 and 32,768 synthetic
coefficients at a deterministic GF320 point. These cover the minimum,
the first slot split across two blocks, the predecessor length and the
ceiling. The weighted sum, output digest and activation counts matched
the Rust reference in every case. All 32 trap checks passed. This used
Rust 1.99.1 and the warm debug library
`libpanzk_zkvm-06f97cc211c44c82.rlib`. This run exercised native SemVM
execution only. It generated no proof or successor plan.

## Integration boundary

For a 32,768-slot q32 ceiling, verifying 512 L and 640 H values costs
6,912 Arena words at six words each, up from 3,072. Derive the bounds
from the registered route and checked count. For larger valid counts,
use a longer H walk or retain the original path. The table checks must
use the same authenticated r as the final sumcheck, and every entry
read by the slot loop needs an enforced check. For these q32 counts the
row is always zero. A general H walk can increment the column block and
carry into the row at P, with no dynamic division.

The entry accepts counts 1 through 32,768 in argument one. It takes
the 26 coordinates, expected sum and initial digest from a synthetic
Arena. The slot loop hashes the five words in order and returns the
digest pointer. Integration must source the coordinates from the bound
opening transcript, match the count to the registered child, derive
the initial digest from the statement and bank header and use the same
sum in the terminal equation. The book alone cannot derive the
coefficients, authenticate a host prefix or establish self-recursion.
The successor descriptor, mask count and placement of the combined
guest must be recomputed when the registration changes.

## Reproduction

From the repository root, with a matching warm library, run

```sh
D=target/debug/deps
F=$(ls -t "$D"/libdsig_binfield-*.rlib | head -1)
O=$(mktemp -d)
rustc --edition 2021 -Copt-level=2 -Ccodegen-units=1 -Ldependency="$D" \
  --extern dsig_binfield="$F" docs/notes/guest-bank-tiles.rs -o "$O/diff"
"$O/diff"
```

Optionally pass the four paths to the [registration schedules](registered-ordinals.md)
in step order to check the fixture lengths against fresh exports.

To check the Lean theorems and emit the standalone book into the same
absolute temporary directory, run

```sh
(cd panzk/lean && lake env lean -j1 --run PanZk/Zkvm/FpBankTiles.lean "$O/check.sembook")
```

The optional execution differential requires mutually compatible warm
libraries. Set F, P and K to the matching dsig_binfield, panzk_zkvm and
dsig_field rlib paths under D. It compares the direct sum, TurboSHAKE
chain and activation counts on synthetic input. Its trap controls change
a challenge, one value in each of the three tables, the expected sum
and a coefficient at the first split (the sole coefficient at size one).
Two further controls test the count
bounds.

```sh
rustc --edition 2021 -Copt-level=1 -Ccodegen-units=1 -Ldependency="$D" \
  --cfg semvm --extern dsig_binfield="$F" --extern panzk_zkvm="$P" \
  --extern dsig_field="$K" docs/notes/guest-bank-tiles.rs -o "$O/guest"
DSIG_THREADS=1 TILES_BOOK="$O/check.sembook" "$O/guest"
```
