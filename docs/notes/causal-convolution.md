# A causal convolution whose spill certifies the crop

What if the model actually *uses* the cross terms that appear when we multiply
two packed token histories? The experiment below makes those terms the nonlinear
part of the recurrence. A block of any length then satisfies three polynomial
identities. The identities specify what a future proof must bind. The
[coefficient test](../../scripts/epoch27/causal_convolution.py) checks them in
the clear.

## Execution

Use X for channels and U for token time. Each state Sₜ and the fixed filter W
have n coefficients in X over a field. Start from a specified S₀. At step t
form

    Zₜ = W Sₜ + Σⱼ₌₀…ₜ Sⱼ Sₜ₋ⱼ
    Sₜ₊₁ = coefficients k through k+n−1 of Zₜ, renumbered from zero.

These are ordinary polynomial products without cyclic wrap. For example, the
nonlinear signal at t=3 is 2 S₀ S₃ + 2 S₁ S₂. Every term is available before
emitting S₄. The first channel of the new state is the public symbol. This
small generator has no argmax, quantization or claim to language quality.

## One block

Pack states 0 through T−1 into S = Σₜ Sₜ Uᵗ, and states 1 through T into
Y = Σₜ Sₜ₊₁ Uᵗ. Let O contain the T claimed symbols in time order. Check

    S + U^T S_T  =  S₀ + U Y
    W S + S²     =  L + X^k Y + X^(k+n) H + U^T F
    Y            =  O + X J

The first line identifies each output state with the next input. The second
places the low and high discarded channels in L and H. F contains the entire
product tail starting at time T. J holds the other output channels. Use the
same S and Y in every occurrence.

Each entry below is a **strict upper bound** on the corresponding degree.
All exponents are nonnegative. A zero width forces the polynomial to vanish.

| Signal | X | U |
|---|---:|---:|
| W, S₀, S_T | n | 1 |
| S, Y | n | T |
| L | k | T |
| H | n−1−k | T |
| F | 2n−1 | T−1 |
| O | 1 | T |
| J | n−1 | T |

Under these bounds the four regions on the right of the product identity
are disjoint. Taking the middle coefficients at time t forces the recurrence.
Induction fixes the entire trajectory from W and S₀. Conversely, an honest
trajectory determines each sideband by slicing the product. This argument
uses polynomial equality coefficient by coefficient. A check at a single
known point would lose that guarantee.

## Continuing a stream

At a split after m inputs write S = A + U^m B, with B indexed from local
time zero. Expand the product and discard the first m time columns. In local
coordinates what remains is

    tail_m(A²) + W B + 2 A B + U^m B².

Here tail_m drops the first m columns and shifts the rest down by m. The
old tail supplies products within the old prefix. Interactions with the
new suffix require A as well. Even the suffix square has an extra delay.
Restarting with only the endpoint and old tail changes the machine. An
incremental proof would have to bind the same prefix in the mixed term.

## Reproduce

Run `python3 -B scripts/epoch27/causal_convolution.py` from the repository
root. It uses a direct scalar recurrence and a separate sparse polynomial
checker. Over F₁₀₁ with n=5, k=2, T=6, W=[3,1,2,7,4] and S₀=[2,3,7,6,2],
the symbols are **65, 25, 13, 78, 81, 15**. The final state is [15,68,18,81,94].

* All 3,000 nonzero single-coordinate edits of states 1 through 6 failed
  even when the output, endpoint and sidebands were recomputed. Changing a
  claimed symbol alone also failed.
* Increasing the last symbol and its state coordinate from 15 to 16 passed
  when L could absorb −X²U⁵. That one coefficient violates the strict X bound.
* At all five internal splits the mixed term restored the reference suffix.
  Omitting it changed the suffix at every split.

## Cost and privacy

When a full product streams out, its channel and time indices determine
which accumulator should receive each coefficient. A crop-only implementation
would have to compute the missing sidebands and flush the future tail. Direct
convolution costs O(n²T²) field work and uses O(nT) history. This test
materializes the polynomials. The constant count of identities says nothing
by itself about receipt size or extra live memory.

A private service still needs a hiding registration for W, a binding link to
each use, authenticated degree bounds, a proof of these identities and
fresh hiding across queries. Raw states, sidebands and unmasked evaluations
can disclose information about the filter. Even the authorized symbols may
identify a small model. The experiment supplies no cryptographic protection
and measures no proof overhead.
