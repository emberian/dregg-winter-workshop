# Can the pad image pay for the return trip?

**The buyer can reconstruct a full masked reply from a fixed shorter message.** The simplest guaranteed saving for this checkpoint is 8,404,992 bytes per nine positions against the 32-bit pipe. Larger cuts depend on output tails or on keeping a local fallback. A 10-bit activation does not imply a 10-bit answer.

[Executable](../../../scripts/epoch27/syndropil/return_bandwidth.py) · [Buyer masks](mask-preparation.md) · [Worker](../../../scripts/epoch27/buyer.rs) · [Exact trajectory](../epoch27.md)

Keep the pretrained 27B graph, integer weights W and activation quantizer. The single untrusted provider sees public weights and q = x + r, with fresh one-time pads. The buyer knows x and the private correction c = rW. The answer z = qW equals c + y in the masking ring, for the *integer* y = xW. The buyer restores the exact integer before ordinary scaling. Neither [head-margin tolerance](../trajectory-tube.md) nor approximate nonlinearities enter.

| Fixed format | Up, bytes | Down, bytes | Sufficient for honest decoding without fallback |
|---|---:|---:|---|
| Current u32 payload | 77,856,768 | 140,378,112 | Measured checkpoint bound |
| M31 packed by input width | 75,423,744 | 131,973,120 | Same bound |
| M31, 20 bits and moments | 75,423,744 | 87,881,976 | ≤1 wrong nearest lift per 1,024 outputs |
| M31, 22 bits and moments | 75,423,744 | 96,655,608 | Same condition |
| Signed Hadamard, 24 bits | 70,557,696 | 105,283,584 | All signed transform coordinates in range |
| Signed Hadamard, 26 bits | 75,423,744 | 114,057,216 | Same condition |

Nine rows across 256 projections, 19,464,192 query and 35,094,528 response coordinates. Excludes framing, setup, private repair, checks and head. The [1,280 sequential calls](semisymbolic.md#what-survives-on-the-27b-graph) remain. All rows of every matrix split evenly into 1,024-wide blocks. Pack moments contiguously across blocks, allowing a final byte pad per message if required. The table gives total payload bits divided by eight before message padding. Byte-aligning each moment-bearing reply adds 680 bytes across the job. These are shape calculations, with synthetic arithmetic tests only.

## Retain M31 and its worker

Send the bottom b bits of each canonical z in [0,p), p = 2³¹−1. Lift to the nearest matching canonical value on the circle about c. Consecutive candidates are spaced 2ᵇ apart, with a wrap gap at least 2ᵇ−1. Therefore |y| ≤ 2ᵇ⁻¹−1 suffices. Ordinary subtraction of truncated words fails at the seam because p is odd. The first two input widths 5,120 and 6,144 have |y| ≤ 511 × 127 × 6,144 = 398,727,168, so use 30 bits. Keep all 31 bits for width 17,408 using the [measured maximum bound](../epoch27.md#r1-and-optional-suppliers) 697,866,057. Per-column public norms can sharpen this schedule.

For b ≥ 15 let hᵢ = floor(zᵢ/2ᵇ). Send two extra 17-bit words per block, Σ hᵢ and Σ i hᵢ modulo 65,537. Subtract the corresponding sums for the nearest guesses. For a single error the differences are e and ie. Divide to get i and add e to the guessed high digit modulo 65,537. Every high digit fits. Enforce canonical values, recompute the wire encoding and use the ordinary **independent secret** check zρ = q(Wρ) on the reconstructed vector. The worker adds only two running sums per block. The buyer needs no additional weight sketch. The same decoder works with any trusted method for obtaining c over M31.

The sums locate errors, never certify them. With c = 0 and three low words zero, high digits (1,0,1) and (0,2,0) give identical moments. The harness demonstrates a silent misrepair before the private check. A single false field result passes t independent probes with probability p⁻ᵗ. For continued use after local repair, charge each false candidate under the [retry bound](probe-lifetime.md), e.g. ≤ 2,304/p⁵ across one five-probe job. Prevent intermediate probe feedback. This is a private probabilistic check of an exact answer.

## Rotate without paying for the extra digits

Consider a different mask ring M = 2ᵐ with fresh uniform private pads and locally computed images. This changes the mask arithmetic and stock. The M31 LPN assumption does not transfer. Let n = 1,024, H the unnormalized Sylvester Hadamard matrix, and D fresh unbiased diagonal signs independent of the current clear row. The worker could send HDz mod M. The buyer subtracts HDc, centers modulo M, then applies DH/n. This recovers y exactly whenever HDy lies in [−M/2,M/2) coordinatewise.

The trick is to encode HDz for **m−5 bits per coordinate**. For the two-coordinate butterfly H₂ let U(a,b) = (a,a−b). Then U² = I and U H₂(a,b) = (a+b,2b). Tensor ten times. Apply the butterfly (a,b) ↦ (a+b,b) along each axis of Dz and send coordinate i modulo 2 raised to m−popcount(i). The buyer subtracts the matching encoding of c, shifts each difference left by popcount(i), and applies U along every axis. That recovers HDy modulo M. The average omitted count is five. This saves exactly the redundant factors of two, with integer additions throughout. The code constructs both transforms and an explicit collision at the half-modulus boundary.

As in [Mayekar, Suresh and Tyagi, §3](https://prathamesh220.github.io/1523.pdf#page=5), random signs before rotation spread outliers. For fixed y each transformed coordinate has tail at M/2 at most 2 exp(−M²/(8‖y‖₂²)), by multiplying cosh bounds for the independent signs. Write b = m−5 and N = 35,094,528. If every block has RMS at most

    2^(b−1) / sqrt(2 ln(2 N × 2^128))

then the probability of any out-of-range transform in the job is ≤ 2⁻¹²⁸. This gives 573,998 at b = 24 or 2,295,992 at b = 26. These are sufficient conditions, **unmeasured** on this trajectory. Derive signs from independent buyer coins, with a computational assumption for short public seeds. Never allow the worker to select signs or condition the inputs on future signs. The tail estimate concerns honest decoding, separately from malicious soundness.

Check each recovered integer against the measured bound, then use private M31 probes on yρ = x(Wρ), independent of the mask ring. The bound ensures two legal distinct signed outputs cannot coincide modulo p. Reconstruct z = c+y mod M and check its encoding. Applying the M31 probe argument directly to a power-of-two ring would be unsound.

## Costs, privacy and a deciding measurement

For either experimental format, repair a failed decode or check from trusted local W and x before continuing. Never request extra bits based on the secret distance to c. Even an honest overflow can signal a large activation, and a malicious reply can induce selective failures. Hide repair, retries, timings and cache activity from the provider. A fixed outward schedule allowing full local recomputation may remove any latency gain. A buyer without weights or a guaranteed bound cannot promise completion on overflow. In the worst case the buyer does all the work. A worker can also withhold service.

Fresh local stock still costs 218,942,668,800 multiply-adds for nine rows, and 140,451,840 bytes with u32 correction storage and 32-byte seeds. The fallback needs the weights locally or another private source. No compression here removes mask preparation, proves physical execution or applies automatically to the noisy [58-bit operator](../epoch27.md). If a decoder knows only c and the bound |y| ≤ B, even one coordinate with fixed c has 2B+1 distinguishable answers when 2B < p. The worst measured bound therefore requires 31 bits in that scalar interval model. A buyer who knows x and W can recompute y with zero return traffic, so the scalar bound does not cover arbitrary protocols.

Run `python3 -B scripts/epoch27/syndropil/return_bandwidth.py`. It checks small Mersenne seams exhaustively, sparse repairs, a two-error collision, masked 32 × 1,024 products, a modified packet and a transform boundary collision. The next useful experiment is to instrument the existing buyer on the pinned portable transcript. Privately count wrong nearest lifts per block, transformed peaks, local repairs and exact integer mismatches for each fixed format. Time the schedule including padding and compare against the current packed scan. I would test the 22-bit M31 variant first because it preserves the masks and worker product.
