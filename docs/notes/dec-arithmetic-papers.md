# December arithmetic papers against workshop costs

**First experiment to run.** Compare an exact short-coordinate check against the per-row projections in [norm-batch](../foundations/norm-batch.md). This tests a useful idea shared by two papers. It leaves recursive verification, historical membership and authorization as separate work.

I read the December mirror copy of [CALLA, 2026/3211](https://eprint.iacr.org/2026/3211.pdf), including §§3, 5–7. For [Yang, 2026/3335](https://eprint.iacr.org/2026/3335) and [Rosenbaum, 2026/3158](https://eprint.iacr.org/2026/3158) I could check the authors' ePrint abstracts only. The local mirror lacked those PDFs and both retrievals failed. The calculations below are independent of proofs in those two papers.

## Exact integer norms over Ring71 coefficients

Yang studies two servers with additive shares. A directed score recovers the squared distance in range and charges more than the whole budget to an oversized coordinate. The abstract describes one joint product per coordinate plus logarithmic slack work in that setting. [Our benchmark](../../dsig-v2/crates/dsig-lattice-pcs/examples/norm_batch.rs) has one prover holding the entire vector. A direct transfer would need to authenticate the maps from shares to grid coordinates and corrections. Counting a joint product as one Ring71 proof operation skips this work.

There is a simpler exact relation to beat on this workload. For each of 64 rows, the input is 16 rings of 70 power coefficients, with squared budget 16 × 70 × 16 = 17,920. The [base field](../../dsig-v2/crates/dsig-field/src/fp.rs) has modulus p = 2⁶¹ − 2⁵⁴ + 1. Work on individual power-basis coefficients of the committed vector. Squaring an element in the ring mixes its coordinates.

1. Prove that each committed coefficient x equals u − 256 in the field, with u an unsigned nine-bit value. Every valid centered coefficient fits because 133² ≤ 17,920 < 134². A representative in [−256,255] is unique modulo p.
2. Enforce an independent 15-bit unsigned slack s per row and the equation ∑ x² + s = 17,920 in the base field. Even at the largest allowed values the integer left side is at most 1,120 × 256² + 32,767 = 73,433,087 < p. Hence equality is exact in the integers. Conversely every valid row can choose its difference as slack.
3. Bind the coefficient decomposition to the same witness used by the original commitments. Preserve all 64 row equations, or batch them with fresh independently chosen coefficients after fixing the witness and slack, with an explicit error budget. One global sum lets rows trade their allowances.

The scalar binary decomposition would require 646,080 witness bits including slack, plus 71,680 coefficient squares and the linkage checks. An alternative small-table test uses three octal digits per coefficient and five per slack, totaling 215,360 digit memberships. The direct binary count is 80,760 bytes **if sent raw**. Neither count predicts actual proof length. The current concatenated experiment spends 16,507 bytes on the projection payload within a 52,052-byte body. A proposed replacement must count new commitments, carry or linkage work, masking and the cost of checking quadratics. The current linear ExtraTrace hook alone does not enforce this relation.

The existing JL check has a different acceptance gap, and OuterLab still needs its own extraction bounds. An exact input check does not change the [85 and 78 multiplication ceilings](ring71-metric.md). The fixture samples only [−4,4]. Making this a lookup table instead would force a stronger relation, excluding e.g. a valid row with a single coefficient 133. Include that row, 134, and a field representative outside the short interval in any comparison.

## PanZK already has the two-word gate count

The [adder builder](../../panzk/crates/panzk-xorand/src/lib.rs) emits 32 rows for a two-word wrapping sum. Bit zero is purely linear. The other 31 rows each have one product. Rosenbaum's abstract gives ∑ᵢ (k − ⌈k/2ⁱ⌉), for i = 1 through n − 1, for independent n-bit words with zero added constant. This gives 31 products for two 32-bit inputs and 61 for three. It does not give a whole-hash lower bound, especially where intermediate operands are correlated or constants.

In [BLAKE3](../../panzk/crates/panzk-xorand/src/blake3.rs), each of 56 G calls has two three-input sums implemented by pairs of add32 calls, and two two-input sums. For the three-input sites form z = a XOR b XOR c and w = ((a XOR c) AND (b XOR c)) XOR c. Then a+b+c = z+2w. Keep z₀ directly, compute only the low 31 majority bits of w and add them to z shifted right over 31 bits. This takes 31 + 30 products. Removing the linear bit-zero rows everywhere and fusing those 112 sites gives the following model, holding output pins fixed.

| Circuit | Existing rows | Candidate rows | Candidate wires incl. 896 inputs |
|---|---:|---:|---:|
| BLAKE3 | 11,264 | 112 × 61 + 112 × 31 + 512 = 10,816 | 11,712 |
| [ChaCha20](https://github.com/emberian/dregg-winter-workshop/blob/d4e9847ea/panzk/crates/panzk-xorand/src/chacha20.rs) | 11,264 | 336 × 31 + 512 = 10,928 | 11,824 |

Both still require a 2¹⁴ segment. Only 112 of the 448 saved BLAKE3 rows are nonlinear. Check the sparse linear-form lengths, digest regeneration and a real padding threshold before spending time on a port. I exhaustively checked the identity for widths two through six with the following code.

```python
from itertools import product
for n in range(2, 7):
    m = 1 << n
    for a, b, c in product(range(m), repeat=3):
        z = a ^ b ^ c
        w = ((a ^ c) & (b ^ c)) ^ c
        assert (z & 1) + 2 * (((z >> 1) + w) % (m >> 1)) == (a + b + c) % m
```

## What CALLA's payment size includes

[CALLA](https://eprint.iacr.org/2026/3211.pdf) §3 p. 4 assigns authorization, double-spend protection and delivery of openings to the ledger and wallets. Section 7 notes that the transaction graph remains visible. Section 6 pp. 10–12 counts the proof and every entry commitment. The recipients' delivery channel is outside those measurements.

| One input, two outputs | Total | Per commitment | Approx. additional output | Verify |
|---|---:|---:|---:|---:|
| Confidential amounts (CT) | 13.9 KB | 167 B | 0.7 KB | 3.3 ms |
| Hidden assets too (CA) | 16.3 KB | 241 B | 1.0 KB | 4.0 ms |

These are the authors' measurements on an M3 Pro. Table 2 gives 33.7 and 46.3 KB at 32 outputs. The 0.7 KB marginal cost belongs to the single-asset mode. Figure 6 and its discussion compare CT against their own plain LNP22 variant. At two outputs the size improvement was 8%, growing to 43% at 32. They report 10–31× verification speedups. Theorem 5.11 states a random-oracle guarantee. A quantum random-oracle analysis remains necessary before assigning a Dregg profile.

For a fair [22,000-byte exercise](../foundations/recursive-proof-budget.md), isolate conservation on an already authorized list of UTXOs. Measure opening consistency, integer amount ranges and per-asset balance. Then charge separately for hidden spend membership, lock authorization, nullifiers, recipient delivery, and recursive linkage. CALLA's small digit tables and weighted asset balance (§5, Algorithm 3) are promising for the first measurement. If the input amounts and identifiers are committed earlier, the post-challenge weights must stay tied to those identifiers. Benchmarking only the final weighted sum would discard exactly the consistency work that costs us in recursion.
