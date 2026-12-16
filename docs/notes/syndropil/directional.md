# When one rival needs a closer look

[Experiment](../../../scripts/epoch27/syndropil/directional.py) · [Integer results](directional.json) · [Energy and rounding baseline](../global-minimum.md#3-a-precision-experiment)

Four decisions remained unresolved on the width-128, 64-layer synthetic Walsh and GroupSort fixture at eight fractional bits. A backward calculation for just four rivals resolved them all. It traversed 51 layers in total. At two fractional bits the same idea bought one more decision at the cost of 7,745 backward layer visits.

## One direction, two kinds of information

Let x be the true predecessor and y its rounded candidate. Each prefix of the existing computation gives a certified B ≥ 2‖x−y‖². Use the smaller of twice the energy excess and the prefix depth times the cumulative number of odd pairs. The second bound requires that the pre-round pair really was sorted with the prescribed outward half-step. Here we compute the rounded execution directly. No cryptographic proof of these prefix bounds is included.

For a candidate winner w, the score relative to rival j is certified if (y_w−y_j)² > B with a positive lead. Otherwise start a backward upper bound on the rival's score minus the winner's with g = e_j − e_w. At any layer the quantity to upper-bound has the form g·x + h, up to a positive common denominator.

Order a pair of true mixer outputs a,b by the **candidate** ordering. The candidate may have chosen the other order. After genuine sorting the weighted output is exactly

    g₀a + g₁b + (g₀−g₁)[b−a]₊.

The doubled signed difference d = 2(b−a) lies in [−s−R, −s+R], where s ≥ 0 is the doubled candidate pre-sort gap and R = ceil(2√B). This follows from Cauchy and orthogonal mixing. When s ≥ R the branch is settled. An exact linear pullback suffices. Otherwise choose any slope k between zero and g₀−g₁ when the latter is positive. Then

    (g₀−g₁)[d]₊ ≤ k d + max(k(s+R), (g₀−g₁−k)(R−s)).

The bound holds at both endpoints and the left side is convex. For g₀ ≤ g₁ use zero as the upper bound on that term. The script rounds a secant slope to an integer and recomputes the required intercept at both ends. Add half the intercept to h, replace the two coefficients with g₀−k and g₁+k, undo the candidate ordering and apply the transpose of the signed Walsh mixer. Doubling the common denominator keeps every operation integral.

At any earlier layer, stop if g·y+h is negative enough that 2(g·y+h)² > B‖g‖². Otherwise keep going. The initial input is exact. There is no requirement that the candidate and truth take the same path. This is a specialized instance of [linear bound propagation](https://arxiv.org/abs/1811.00866). It uses a local radius for each branch and a readout direction chosen after seeing the decision.

## Results

Run `python3 -B scripts/epoch27/syndropil/directional.py`. The reference preserves every dyadic bit over 64 layers. It is used only to check the bounds and the final classifications. All uncertain rivals must be excluded. The experiment stops at the first unresolved rival per example.

| Bits | Same ID / 128 | Energy | Rounding-aware | With backward check | Backward layer visits |
|---:|---:|---:|---:|---:|---:|
| 0 | 127 | 0 | 0 | 0 | 8,192 |
| 1 | 126 | 0 | 0 | 0 | 8,192 |
| 2 | 128 | 0 | 6 | 7 | 7,745 |
| 3 | 128 | 0 | 36 | 37 | 5,826 |
| 4 | 128 | 0 | 78 | 82 | 3,049 |
| 5 | 128 | 0 | 103 | 117 | 1,289 |
| 6 | 128 | 0 | 113 | 126 | 647 |
| 8 | 128 | 16 | 124 | 128 | 51 |

A useful application is a bound on a low-precision execution of a specified real model. Coverage depends on how many comparisons straddle their order boundary in the uncertainty region. Retaining or reconstructing the certified prefix radii, gaps and orderings incurs work, and revealing the refinement pattern can disclose hidden margins. The fixture has 128 final coordinates. Costs for a large vocabulary and for a hidden proof require separate measurements.
