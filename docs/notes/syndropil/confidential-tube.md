# How many bits of a private projection does the client need?

For a client holding the public 27B weights, keep the exact trunk and
greedy selection on the same arithmetic contract. If outsourcing the head
is useful, a **26-bit masked field** suffices for a six-bit coarse pass.
On [72 recorded decisions](../epoch27-refine.json), at most **19 local
exact dots** per decision then suffice. The provider can run one fixed
scan without learning the contenders. The client must have the exact
hidden input and scale.

[Runnable calculation and small controls](../../../scripts/epoch27/syndropil/confidential_tube.py) ·
[One-provider masking](mask-preparation.md) · [Decision tube](../trajectory-tube.md)

## A bound the client can compute before asking

For signed ten-bit x write x = 16h + r by floor division. The client
knows h and the discarded r exactly. Let w be one public signed byte
row, v = w·h and E = Σ(2rᵢ − 15)². The exact dot satisfies both

    d ≤ 16v + 15 Σ max(wᵢ,0)
    d ≤ 16v + floor((15 Σ wᵢ + isqrt(E Σ wᵢ²)) / 2).

The [first bound](../cox-decision.md) maximizes a linear functional on
the residual box. The second uses the actual energy around its midpoint
and Cauchy applied in the direction w. Take the smaller and intersect
with 511‖w‖₁. The three row statistics can be prepared once. The client
computes one E per draw and can defer the square root until the box
alone fails to exclude a rival. No energy, low digit or margin has to
cross the network. The same proof works with radix D and D−1 replacing
16 and 15.

Apply the pinned monotone portable score conversion **after** bounding
the integer dot, preserving the exact scales, binary64 order and final
binary32 cast. Order by (score, −ID). Evaluate exact rows locally in
descending upper order until no remaining key can beat the current
best. Equivalently take a [fixed top K](../private-winner.md) and check
the first omitted bound. On failure continue privately, up to all rows.
The winner must be opened and so must each other row whose upper key
beats its actual key. Every such row precedes every excluded row.
This explains why counts recorded with the true threshold apply in
generation even when the initial coarse winner is wrong.

## One private scan

Use the [buyer](../../../scripts/epoch27/buyer.rs) split with a changed
prime and packed wire format. The buyer generates independent uniform
one-use pads a and trusted Wa locally. Burn a slot before transmitting
q = h + a. For z = Wq require exact length and canonical field residues.
Check bᵀz = (Wᵀb)ᵀq for independent secret uniform b **before** unmasking
z − Wa. Five probes at p = 67,108,859 give p⁻⁵ < 2⁻¹²⁹ for the first
false reply under [retirement on rejection](probe-lifetime.md).
Use six at 24 bits for the same target. Authenticate the weights,
metadata and probe images at setup. A one-word fault can invalidate
any bound. The numerical radius never excuses an unchecked response.

For six bits, |v| ≤ 32 × 127 × 5,120 = 20,807,680 < p/2. The centered
lift is unique. All arithmetic past this point is local and wide.
The provider sees fresh uniform queries under ideal pads, public
dimensions and schedule. Keep access to weights, timing of refinement,
fallback and stops private. Pad the external schedule including the next
request. Reuse of a exposes a difference. The check provides designated
integrity only. This is a variant of the additive-pad scan and would
require changing its implementation. [Stream](../epoch27.md) retains
its own ciphertext modulus, checks, noise analysis and slot ledger.

| High bits | Prime | Packed query + reply B/draw | Exact dots over 72, box alone | Peak | Draws resolved at K=19 |
|---:|---:|---:|---:|---:|---:|
| 8 | 268,435,399 | 887,040 | 84 | 3 | 72 |
| 6 | 67,108,859 | 823,680 | 193 | 19 | 72 |
| 4 | 16,777,213 | 760,320 | 1,607,121 | 216,191 | 5 |

These are derived from the deterministic arms of the public fixture,
5,120 inputs and 248,320 outputs. The six-bit totals by sequence are
61, 49 and 83. The energy intersection can only lower these counts.
The raw activations remain private on the measurement host. Running
`python3 -B scripts/epoch27/syndropil/confidential_tube.py` reads the
published summaries and separately exercises masking, malformed replies,
ties and both bounds on 2,601 synthetic two-coordinate cases. There were
284 coarse errors and 56 tied maxima. All refined decisions matched,
with 4,028 exact rows for the box and 3,524 for the intersection.
The incremental saving on 27B is unknown.

The full ten-bit masked head needs 30 bits by the same uniform bound,
950,400 packed bytes per draw. Standard M31 takes 982,080. At six bits the one-use pad plus correction
still costs 823,680 packed bytes per draw and its creation still needs
a dense client scan. Five reusable probe/image pairs take 5,068,800 B
as u32. The worker still multiplies **26-bit masked** inputs, one dense
pass per draw. There is one round trip and no extra proof payload.
Widths omit framing, authentication, packing and schedule padding.
The [local packed head](fast-head.md) avoids all this traffic and is the
baseline to beat. There is no measured private speedup.

## What carries across layers?

A second use of a small field concerns **exact** trunk projections.
The [France measurement](scale-absorption.md) bounds all 35,094,528
observed |d| by 81,757,823. Hence the 28-bit prime above lifts all of them
exactly. At the 27-bit prime 134,217,689 the positive extremum would lift
to −52,459,866, with signs reversed for a negative extremum. At least
one alias is certain. Nine positions at 28 bits would use 190,955,520 B
against 211,415,040 packed M31 or 218,234,880 u32, excluding headers.

For new inputs the public column bound is 697,866,057. To try 28 bits,
first check the masked equation at that prime. After unmasking, check
the proposed centered integer vector against x and W with independent
M31 probes before using it. Any lift error is detectable in principle
since 697,866,057 + 134,217,699 < 2³¹−1. On a wider check failure
recompute that projection locally, hiding the delay. Budget the second
check separately. Honest wraps can cause failures, so use the
[retry bound](probe-lifetime.md) for five independent M31 probes
reused with no probe leakage. Fix the ideal transcript that locally
repairs every alias. Until the first missed alias the executions agree.
Over at most 2,304 row checks the extra failure probability is at most
2,304/(2³¹−1)⁵, below 2⁻¹⁴³. The wider setup and local
fallback may outweigh the wire saving. Neither path was run on a worker.

The [variational energy argument](../global-minimum.md) needs an overlap
or stability inequality along the actual state transition. No such
depth-free inequality has been established for this stock recurrent
trunk. [Backward directions](directional.md) help when the uncertainty
set is already certified. Even a unit box around the original final
head input at fixed scale protects only 62/72 draws and zero entire
24-draw blocks. Here the discarded digits give a certified region
directly, and exact local refinement closes the rest. Greedy selection
does not recover omitted logits, a logit digest, a sampling law or a
correct recurrent cache. Preserve exact state and feed back the accepted
ID at each step.
