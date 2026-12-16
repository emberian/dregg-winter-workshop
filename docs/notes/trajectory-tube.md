# How far can the final Bonsai input move?

[Experiment](../../scripts/epoch27/trajectory_tube.rs) · [Teacher sequences](epoch27-teacher-exact.json) · [Rounded head arithmetic](band-head.md) · [Trajectory contracts](trajectory-quotients.md)

At **62 of 72** recorded prefixes the greedy decision survives *every*
legal change of at most one integer unit per coordinate of the final
5,120-vector, with the activation scale fixed. **None of the three
24-draw sequences** survives that test at every prefix. If at most 19
coordinates move by one unit, all 72 decisions survive. Twenty suffice
to change one.

These are exact local radii around the original head inputs on the
portable CPU 27B trajectories. Each prefix uses the recorded earlier
IDs, starting with the last prompt position. The teacher generated 24
greedy IDs without EOS stopping. The probe changes only the argument
of the terminal head. It never feeds a changed ID back into the trunk.

## What a variable budget could buy

For a draw with integer head input x, let the box contain all integer z
with |zᵢ − xᵢ| ≤ r and −511 ≤ zᵢ ≤ 511. The winner c is the smallest ID
attaining the largest binary32 score at x. Each table entry counts draws
out of 72 where c wins throughout the box. The last three columns also
require c to survive **any one** exact nonnegative post-readout boost
up to B logits, in multiples of 2⁻⁴³, with no further rounding.

| Radius r | Independent row bounds, B=0 | Pairwise, B=0 | B=1 | B=4 | B=8 |
|---:|---:|---:|---:|---:|---:|
| 0 | 72 | 72 | 59 | 40 | 29 |
| 1 | 59 | 62 | 53 | 40 | 24 |
| 2 | 50 | 57 | 50 | 35 | 17 |
| 4 | 40 | 48 | 40 | 30 | 11 |
| 8 | 18 | 33 | 28 | 15 | 4 |
| 16 | 0 | 11 | 6 | 2 | 0 |
| 32 | 0 | 0 | 0 | 0 | 0 |

Suppose a checker could progressively shrink a certified box around the
same center. At B=0 the first successful radii in a 16 → 8 → 4 → 2 → 1 → 0
schedule would account for 11, 22, 15, 9, 5 and 10 draws respectively.
An all-or-nothing policy for each 24-draw block would take all three
blocks to zero. The counts favor **per-draw refinement** if the state
can be carried correctly while refining individual decisions.

This is a retrospective calculation. The center here already came from
the full trunk. A useful fast path would return a proposed center and ID
and establish a bound on the *true* head input relative to that proposal,
including the exact scale or a certified range for it. Run the margin
test around that proposal and refine or replay on failure. The
[coarse head experiment](cox-decision.md) tests one way to do this
once the trunk output is fixed. A [residual bound](equilibrium-gap.md)
can provide a region for a differently designed model. No bound from
reduced trunk work to these boxes has been established for stock Bonsai.
Changing the maximum activation may itself change the scale and many
integer coordinates.

## Finding the radius and a counterexample just outside it

Use the [common integer score](band-head.md#keeping-the-checkpoints-arithmetic).
For row j, write pⱼ = Aⱼ wⱼ, where wⱼ includes the seven-bit group scales
and Aⱼ 2⁻³⁸ is the positive column scale. Put vⱼ(z) = pⱼ · z and
α = s 2⁻³⁸ for the captured input scale s. The runtime score F(v) is αv
rounded to binary64 and then binary32. The implementation multiplies v
by the integer significand of s before converting to binary64. Both
this expression and a separate VNNI dot with the original scale order
reproduced all **17,879,040** captured logits bit for bit.

For a rival j, the minimum raw gap (p_c − pⱼ) · z occurs at

    zᵢ = clamp(xᵢ + r sign(pⱼᵢ − p_cᵢ), −511, 511).

With equal coefficients the code leaves that coordinate alone. Bounding
the two rows independently would subtract r(‖p_c‖₁ + ‖pⱼ‖₁) from the
center gap. This cheaper bound screens most pairs. The corner calculation
retains cancellation between the rows and accounts for clipping.

Rounding can move the worst **rounded** gap away from this corner.
For |v| ≤ M = 511 × 127 × 5,120 × (2²⁶ − 1), the two nearest-even
roundings together cost at most αM/2²³ per score. The code checks
normal finite values at the nonzero magnitude extremes. A sufficient
integer lower bound on the raw gap is therefore

    floor(B / α) + ceil(M / 2²²) + 1.

Search for the largest radius proved safe by these inequalities,
checking the center directly when necessary. At the next radius
evaluate the *actual rounded pair* at a losing candidate corner. The
rival wins the comparison if F(v_c) − F(vⱼ) < B, or on equality if
j < c. One such pair suffices to dislodge c. A failed bound alone
would leave the radius unresolved. Every draw and budget resolved here,
including direct losses at the center. The smallest greedy lead was
0.0085258484 logits. At its unit corner that pair's gap was −0.8584938049.

For the ten draws with greedy radius zero, sort each rival's legal unit
moves by how much they decrease the raw gap. The first k give the worst
raw decrease with at most k moves. If c < j, a nonnegative raw gap
suffices by monotonicity. Otherwise bound rounding using the sum of the
two absolute center ticks plus both row norms, divided by 2²³. The
resulting lower bounds on the necessary support matched concrete rounded
losses in all ten cases. The minimum edit counts in increasing order were

    20, 113, 408, 504, 889, 1002, 1116, 1457, 1474, 2420.

## A different question about boosts

At B=1, 4 and 8 respectively, 13, 32 and 43 draws already admit a
challenger at the center. These correspond to radius −1 in the program
for the requirement that c always win. A client asking for the same
[menu of responses](../../scripts/epoch27/decision_menu.py) can accept
different winners at different boosts. That menu always agrees with
itself at radius zero. On **each** of those center failures the program
also found a legal one-coordinate unit edit preserving the greedy ID
but changing the answer to the same allowed boost. It rescanned all
248,320 rows before and after, at zero and at the distinguishing boost.
Thus for this sample the menu has radius zero on those draws. All
positive-radius counts in the table apply to menu preservation too.

## Cost, privacy and the next test

A single pinned Persvati core took 6.77 s wall time and 7,573,908 KiB
peak RSS for the executable including model load, unpacking and controls.
The dense pass over the expanded 1,271,398,400-byte head, including row
norms, tick storage and bit checks for all 72 centers, took 2.020 s.
The additional greedy search took 0.354 s and selected 17,546 pairs for
corner work, some at multiple radii. The B=1, 4 and 8 searches took
0.275, 0.155 and 0.099 s. Search timers exclude sparse and menu controls.
The executable reads a 72,254,016-byte local capture and holds
143,032,320 bytes of integer score ticks besides the logits. The capture
remains private on disk. The probe emits aggregate results only. These
are single-run offline times excluding the trunk.

The local checker and host have clear access to weights, inputs and
scores. There are no protocol messages, challenges or proof bytes.
A private implementation would have to bind the model, request,
prefixes, centers, scales and error evidence before any audit challenge.
It would have to authenticate the exclusions and protect the margins,
refinement pattern and inputs as required. Its proof cost is unknown.

The next test is to generate certified boxes *without* the exact head
inputs, measure refinement and replay costs on the actual proposed
centers, and compare connected sequences to [full replay](trajectory-replay.md).
Check each step against the preceding accepted IDs and the same carried
state. Equal greedy decisions alone allow [wrong cache handoffs](trajectory.md#one-wrong-state-five-more-right-tokens).
These boxes give no guarantee of equal sampling probabilities, an exact
arithmetic trace, or the provider's physical execution history.

## Reproduction

Use the [private capture procedure](cox-decision.md#reproduction), the
pinned teacher GGUF and node library, and a Linux AVX512 VNNI host.
Use the same dependency paths as the [band check](band-head.md#reproduce).
The menu control checks the recorded winner sequence against the teacher.
Keep the capture on the host.

```sh
umask 077
export SWARM_MEM_MAX=11G RAYON_NUM_THREADS=1
swarm-build taskset -c 12 rustc +1.99.1 -O -C strip=debuginfo \
  -C target-cpu=native -C overflow-checks=yes --edition=2021 \
  -L dependency="$deps" -L dependency="$release_deps" \
  --extern dsig_field="$field" --extern dreggference_node="$node" \
  scripts/epoch27/trajectory_tube.rs -o "$private/tube"
swarm-build taskset -c 12 /usr/bin/time -v "$private/tube" "$model" <"$capture"
swarm-build taskset -c 12 python3 -B scripts/epoch27/decision_menu.py <"$capture"
```
