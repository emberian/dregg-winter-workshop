# Can a neural network accumulate its own evidence?

**Try designing the computation so every locally admissible error changes a common quantity in the same direction.** A single final check can then enforce a whole history of choices. The local admissibility condition is the crucial extra ingredient. A provider can report a plausible total for free.

[Lean theorem](../../hfhss/lean/Hfhss/LosslessTrace.lean) · [Integer machine](../../scripts/epoch27/lossless_signal.py) · [Results](lossless-signal.json) · [32-step hidden proof and ablations](lossless-proof.md) · [Ordinary Bonsai experiments](trajectory.md)

## A machine where cancellation is impossible

Think of a vector of waves circulating through a lossless filter bank. The recurrent state and all visible outputs share one energy budget. Each operator mixes coordinates by an isometry U, then takes absolute values. The output token is a read-only observation, and determines a permutation for the next step. Every coordinate remains in circulation. There is no external reset, clipping, rounding or unaccounted drain.

For signed mixer output z, let the provider supply a proposed nonnegative amplitude y. Check only the two one-sided inequalities

    y ≥ z                    y ≥ −z.

These allow y to be too big. But the energy increment is

    y² − z² = (y − z)(y + z) ≥ 0.

Every exact mixer contributes zero. With the wires shared correctly, every internal energy term cancels in the sum. Across arbitrary depth and time,

    ‖state_end‖² − ‖state_start‖² = Σ_g (y_g − z_g)(y_g + z_g).

Equality of the endpoints forces every summand to vanish. Each y must be exactly |z|. Conversely every exact trajectory passes. This holds even when future operators depend on earlier decisions, provided every chosen operator preserves energy and the choice itself is checked. No stochastic independence or random fault model is needed. The checker can skip every internal square and every decision about which side of the absolute-value kink is active. It must still check the inequalities and the actual connections.

An alternative representation is to carry nonnegative amplitudes p and n with z = p − n, y = p + n. Then the increment is 4pn. One final equality enforces every complementarity condition pn = 0. For a public fixed linear mixer the internal equalities in this representation are linear. Proving nonnegativity and integer bounds still has a cost. The two inequalities can also cost more than a direct sign bit and select in a Boolean circuit.

This is a construction about *exactness of a relaxation*. The [Lean result](../../hfhss/lean/Hfhss/LosslessTrace.lean) proves both directions for a list of gates with explicit energy continuity, and the isometry and parity facts for a four-way mixer. It includes an explicit link from a mixer to a gate. The program has to establish the continuity premise by wiring. Checking a provider's list of energy numbers would establish nothing about the model.

## Making it a finite machine

The [control](../../scripts/epoch27/lossless_signal.py) uses 128 unsigned amplitudes, 64 mixing layers and 64 successive greedy decisions among 16 IDs. Every layer has a fixed signed permutation. The previous public ID rotates the inputs of the first layer. The largest of the first 16 amplitudes wins, with lower ID winning ties. The checker compares the actual carried amplitudes against the winner. There is no separate list of scores to trust.

A four-coordinate integer tile with even sum admits an exact normalized Walsh transform H₄/2. For odd sum we use the identity. The verifier constrains the branch using exact parity and checks affine upper and lower bounds. For inputs with magnitude at most B, every Walsh numerator has magnitude at most 4B. That gives the inactive branch its explicit bound. Our B is the integer square root of initial energy. Honest computations never exceed it. Signs and permutations are fixed on the public experiment. Private, learned choices must be bound and verified too.

Rounding the odd case would invalidate the construction. For the input (1,0,0,0), rounding four halves down erases one unit of energy. An oversized output can replace it. Lean checks this counterexample. Even parity survives a fixed grouping after absolute values. Changing groups requires checking parity anew.

Run `python3 -B scripts/epoch27/lossless_signal.py`. The control enumerated every tile in [−4,4]⁴. Among 195,857 same-energy unsigned candidate outputs it admitted exactly one for each of 6,561 inputs. Of 3,281 active Walsh tiles, 1,776 changed the multiset of magnitudes.

| 524,288 scalar updates | Local checks | End energy, initial 10,723 | Third ID |
|---|---|---:|---:|
| Exact trajectory | Pass | 10,723 | 11 |
| Increase one amplitude by one, continue honestly | Pass | 10,734 | 8 |
| Exchange two output amplitudes, continue honestly | Fail at that layer | 10,723 | 14 |

All three executions use their own actual decisions as feedback. The first modified trace would pass without the final energy check. The second would pass with only that check. The honest run used 65,442 Walsh tiles out of 131,072 and had 64 distinct states entering the successive draws. Fixed norm permits cycling and restricts expressivity. This is a synthetic network with no training or language-quality result.

## Where the evidence comes from

There are three distinct tasks.

1. **The machine chooses a cheap relation.** Losslessness plus the one-sided local bounds gives a global equality. For an open system add the energies of all emitted or discarded ports on the left and of all injected ports on the right. Leaving one out can hide a defect. The point of feeding token IDs back as permutations is to avoid extra ports altogether. No known lossless reparameterization of stock Bonsai with these costs is assumed.
2. **An authenticated calculation checks the relation.** One possible mechanism is the [QuickSilver check already used inside PanZK](../../panzk/crates/panzk-voleith/src/lib.rs). Over an appropriate field represent each wire by a line Lₓ(u) = aₓ + ux, using correlated randomness. For a multiplication wire z = xy, the coefficient of u² in LₓLᵧ − uL_z is xy − z. Correct constraints leave only the two lower coefficients. Bind the wires, weight rows by fresh random coefficients, and bind the masked response before the evaluation challenge. A false fixed combination with nonzero leading term cannot be represented by a line except at at most two points. The verifier needs independently established evaluations of the *same wires*. Public input, output, weight pin, selector and connection constraints are part of that calculation. The two masked coefficients are only the final algebra check. Correlation generation, wire commitments, openings, challenge order and hiding all cost something. PanZK implements a binary-field version over Boolean circuits. It cannot interpret integer order directly.
3. **The observable statement binds a request and answer.** A verifier must pin the transition program, model release, starting context, decoding and stopping policy. Every state output must feed the next input. Every branch must follow the actual public token. Keep the hidden ports, accumulator and intermediate failure locations inside the proof. A proof can establish the answer follows from that computation. It cannot distinguish two physical executions that give the same claimed and provable answer.

The complementary approach is to make the network itself operate by [convolution across both channels and time](causal-convolution.md). Energy uses positivity to prevent cancellation. Polynomial identities use bounded degree and a challenge unavailable when the trace is chosen. An architectural crossover would use a lossless linear filter with private taps, delay registers counted in the budget, and rectifying feedback. A transfer identity has to include initial and final contents of every delay. A cropped convolution loses energy unless the cropped ports are accounted for. It cannot be inserted as an isometry by assumption.

## What to optimize

The next performance comparison should count **private witness bandwidth per recurrent update**, including reconstruction and the range proof. Even a constant-sized energy register can sit on top of a proof with a linear-size trace. The useful test is whether a representation with native unsigned wires, cheap linear checks and only endpoint squares beats a direct authenticated rectifier after paying for all those wires. The learning test is whether a trained lossless block recovers task accuracy at fixed width, including long contexts and trajectories that revisit states. If useful mixers shed energy, measure the cost of explicitly retaining the missing ports.

[GroupSort and norm-constrained networks](https://proceedings.mlr.press/v97/anil19a) provide a learning precedent. [Energy propagation in scattering networks](https://arxiv.org/abs/1704.03636) studies how signals move through convolutions and nonlinearities. The verification criterion and finite experiments above stand on the stated assumptions. We make no claim of priority.
