# When three adaptive energy checks multiply

[Lean theorem](../../hfhss/lean/Hfhss/EnergyGame.lean) · [Sharp tiny game](../../scripts/epoch27/energy_game.py) · [Protocol](energy-fold.md)

For one false fixed energy table, the probability that all three independent lanes end with the correct terminal scalars is bounded by

    (1 − (1 − 2/p)^45)^3  <  2^−163     at p = 2^61 − 1.

This is an algebraic per-attempt bound, conditional on the verifier's inputs and challenge schedule. The prover may adapt every message in every lane to the **complete prior transcript**, including all other lanes. No independence of prover strategies is assumed.

## Error process

Zero-extend the 72 × 7,760 discrepancy table to 128 × 8,192 entries. Index groups in the low 13 bits and rows in the next seven. Reveal the twenty tensor coins as twenty mathematical steps before any message. Specializing one bit maps adjacent pairs to u+r²v. When the current table is nonzero, at least one pair yields a nonzero polynomial with at most two roots. Even if other coefficients vanish, the next table is nonzero outside these roots. After twenty steps the only possible nonzero coordinate is zero.

For each of the 25 remaining steps, write e for the claimed scalar minus its true squared norm. Let c,d be the sent cross and odd-squared terms minus their correct values. The next discrepancy is

    (e − d) + 2c r + d r².

When e ≠ 0 the constant and quadratic coefficients cannot both vanish. Hence each still-false lane can be repaired at at most two fresh points. Defining c,d as discrepancies lets the strategy know all true terms. That only helps a malicious prover.

## Why multiplying the lanes is valid here

For a single lane with n rounds remaining assign potential pⁿ when already repaired, and pⁿ−(p−2)ⁿ while false. This is an upper bound on the number of accepting suffixes. At n = 0 it is exactly the acceptance indicator. Summing the potential over all p possible next coins gives at most today's potential, since at least p−2 choices keep a false lane false.

At a node in the three-lane transcript tree, the prover first fixes all six message words. Each lane's next discrepancy then depends only on that lane's new challenge. The sum of products of its three successor potentials factors into the product of their sums. Induction handles even fully coupled future strategies. At the root all lanes are false, giving at most (p⁴⁵−(p−2)⁴⁵)³ accepting tapes out of p¹³⁵.

The Lean proof covers this error process, tensor support and terminal scalar acceptance, using the polynomial root lemma from BonsaiQuadratic. It assumes a field with a list of p distinct possible challenges. It does not verify Rust, the primality of this particular modulus, the setup or the linkage to the model. Integer range checks must ensure a false table induces a nonzero field discrepancy. Claimed energies and the model, ordering and inputs must be fixed before any challenges. The verifier's private image and sums cannot leak future points. Aborts count as failures, and retries need fresh independent setup and a new attempt budget. A truthful energy table still requires exact decision checks.

## Tightness and controls

The executable uses two tensor bits and two scalar rounds over F₇. The initial difference (1,−1,−1,1) preserves the public total. Each tensor step can repair it at r = ±1. In later rounds select u = 2 or 3 from another lane's previous error, set c = 0 and d = e/(1−u²). This gives exactly two repair points ±u while false, and keeps a repaired lane correct. Dynamic counts over every challenge tape attain the bound. The test concerns the error game, without requiring the discrepancy to arise on a particular model.

| Challenge rule | All-lane acceptance in the tiny game |
|---|---:|
| Independent fresh lanes | (1776/2401)³ |
| Same coin in every lane | 1776/2401 |
| Last challenge public before its message | 1 |

The last control exhausts all pairs of message words for every nonzero error and every point. Knowing even one final point *in each lane* before that lane's last message permits exact correction regardless of previous errors.

```sh
(cd hfhss/lean && lake build Hfhss.EnergyGame)
python3 -B scripts/epoch27/energy_game.py
```
