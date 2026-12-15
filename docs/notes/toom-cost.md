# Nine-point Toom in the GF320 terminal fold

Reusing each challenge transform for a full round saves **98,348 gas**
inside the tower fold compared with the original five diagonals and ten
pairs. SWAR still wins for a single evaluation on the original wire.

Run `python3 -B dreggference/scripts/toom_cost.py` from the repository root
with Forge and solc 0.8.30 installed. The [generator](../../dreggference/scripts/toom_cost.py)
uses the [same harness](evm-convolution.md) for all rows, with Cancun,
via IR and 10,000 optimizer runs. The Rust fixture and dense and sparse
checks against the Lean runtime passed in each temporary project.

| Schedule | 255 butterflies including round setup | With wire conversions |
|---|---:|---:|
| Pairs | 1,222,467 | 2,085,483 |
| Pairs with challenge sums cached | 1,363,177 | 2,230,549 |
| Toom | 3,448,617 | 4,312,014 |
| Toom with challenge evaluations cached | 1,124,119 | 1,991,237 |
| SWAR, including tables | | 1,472,631 |

These are compiler-specific measurements. Both cached variants reuse
the input conversion table's memory during the fold. The pairs variant
stores five challenge coefficients and ten sums for each of three
products. Toom stores nine evaluations per product. The uncached Toom
code keeps both transforms live before computing the products.

## Exact transform

Keep GF32 and the quadratic tower as in [the baseline](evm-convolution.md).
Let w = 0x54fd1265 and v = 0x22b98da6, so w²+w = 1 and v²+v = w.
Use the four pairs (x,x+1) for x in {0,w,v,v+w}, plus infinity.
Write z = Y²+Y and q = z²+z = Y⁴+Y. Then z takes the values
0,1,w,w+1 respectively and q takes 0,0,1,1.

Express each degree-four input as a + bY + cz + dYz + eq by XORs.
Two multiplications by w obtain the upper pair of intercepts and slopes
from c,d. Three more multiplications by the nonzero x values evaluate
the four pairs. Infinity returns e. For interpolation, XOR each pair to
recover its slope, then add x times the slope to its first value to
recover the intercept. Repeat for z, then q. This costs five constant
products. If h is the product at infinity, add h(q²+q) to the recovered
degree-seven polynomial. This restores its leading coefficient and
vanishes at all eight finite points. Reduce using Y⁵ = Y²+1, which gives
Yq = 1, zq = Y+1, Yzq = z and q² = Y³+1.

The resulting nine variable products require another 5+5+5 constant
MULMODs for a standalone product. With reuse, three products per
butterfly plus five quadratic reduction multiplications cost
3 × (9+5+5) + 5 = 62 MULMODs, plus 15 per round. That totals 15,930
against 12,750 for pairs. The gas benefit in this build therefore cannot
be attributed to fewer MULMODs. The experiment changes only the
arithmetic schedule, preserving the wire format and all challenge values.
