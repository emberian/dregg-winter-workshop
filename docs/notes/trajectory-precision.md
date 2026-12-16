# How many independent errors does one missing bit produce?

On the [64-draw 27B replay](trajectory-replay.md), dropping the low
bit of **every** group scale produced full time rank at 255 of 256
trunk projections over M31. Dropping the same bit in **one output
column** produced rank one at every projection, even after 64 draws.

[Probe](../../scripts/epoch27/trajectory_precision.rs) ·
[Counts](trajectory-precision.json) · [Per-matrix data](trajectory-precision.csv)

| Changed output columns | First draw | 4 draws | 16 draws | 64 draws |
|---|---:|---:|---:|---:|
| First 1 | 1 | 1 | 1 | 1 |
| First 4 | 1 | 4 | 4 | 4 |
| First 16 | 1 | 4 | 16 | 16 |
| All | 1 | 4 | 16 | 64 at 255 matrices, 48 at matrix 0 |

Each cell gives the exact rank for all 256 projections unless a split
is shown. Matrix 0 sees only 48 distinct input IDs among the 64 rows,
including the last prompt token. Before that first mixer, repeated IDs
give identical normalized, rotated inputs. The repeated error rows
matched exactly. Their 48 distinct rows reached rank 48. Matrix 1,
after the mixer, already reached 64.

## The substitution

For each trunk projection take the original 10-bit signed activation
integers A and ColMaxNorm7 weights W. Replace a 128-trit group's integer
scale q with 2 floor(q/2), keeping its real column multiplier. This
leaves 64 possible scale values in 0 through 126. The defect
E = A(W − W′) before float rescaling uses the same trits with scale
q mod 2. The sparse controls keep only the first c columns of E,
equivalent to changing just those columns of W. The probe measures
each substitution on the trusted inputs. Only the nominal result
advances the model. Every original greedy decision was checked.
Nothing here estimates the output quality of a full lower-precision run.

Across the 256 matrices 96,962,593 of 190,054,400 group scales changed
(51.02%). This changed 249,545,834 of 249,561,088 integer outputs
(99.994%). Maximum absolute error was 380,842. The integer error
bound 17,408 × 511 is below 2²⁴, so unit-scale output in the packed
kernel represents every error exactly. Each nonzero activation row was
checked to have integer absolute maximum 511 before being passed back
to the same quantizer. Zero rows stay zero.

Two full passes gave identical per-projection data. The second pass
also decoded the first and last output columns of every projection
directly from the GGUF, computed the original and reduced dots
separately with scalar integer arithmetic and subtracted. All 32,768
differences matched the packed error computation.

Column elimination over p = 2³¹ − 1 keeps the first nonzero row of
each basis vector as its pivot. Restricting to the first d rows zeros
vectors whose pivots are later and preserves independence of the rest.
The probe stops reading columns for rank only when all 64 pivots exist.

For a fixed E and one uniform field vector u on the output columns,
Pr[E u = 0] is p raised to minus rank(E), by rank-nullity. This explains
why an extra time row can help a repeated column challenge. The first
column alone always has rank at most one, even with many nonzero errors
over time. A challenge shared across matrices, adaptive errors or a different test law
require their own analysis. The [Z-transform experiment](trajectory-frequency.md)
counts exactly which points hide these errors after a time fold.
These local measurements do not bind a
remote provider to an execution.

## Reproduction

Use the [replay build instructions](trajectory-replay.md#reproduction),
replacing the source with `scripts/epoch27/trajectory_precision.rs`.
Pass only the GGUF path and pipe the 256-byte public answer on stdin.

```bash
swarm-build taskset -c 0-5 "$private/check" "$model" < "$private/good" > "$private/errors.csv"
tail -n +2 docs/notes/trajectory-precision.csv | cmp - "$private/errors.csv"
```

CSV index 4ℓ+j means layer ℓ, with j in order for mixer input, mixer
output, FFN gate/up and FFN down. Counts and norms cover dense errors.
Rank suffixes give affected column count c and decision prefix length t.
