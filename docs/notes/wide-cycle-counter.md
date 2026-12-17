# A nonwrapping 320-bit recursion counter

`cycle_key_wide.rs` adds a fixed 64-word counter segment to SC5W. The
existing 32-bit SCW1 registration and wire format are unchanged. SC5W
consumes the same projected 12-payment ancestor and proves four public
payments per successor. Its base and recurring Step keys registered at
27 address bits, 3,167 public words, 156 local query fields, 1,628 tape
calls and 38 structured regions. The link dimensions were (12,13,8).

The first seven words hold the proposed Step key digest. The next seven
hold the digest selected by the predecessor count. Five old limbs and
five new limbs follow, little-endian. Five one-bit carry-out words,
a reduction of the five old limbs, a Boolean selector and its sign mask
complete the segment. Only the seven Step digest words and five new
counter words are public in SC5W.

For each limb, let `delta = old XOR new`. The gate fixes its low bit
to the preceding carry, beginning with one. It checks

    old AND delta = (delta >> 1) XOR (carry_out << 63).

It also makes every carry-out Boolean and forces the fifth carry-out
to zero. These are the complete bit recurrences for an exact increment
without overflow. The OR reduction selects Base exactly when every old
limb is zero. Its mask chooses the corresponding 50-byte key digest,
including the two-byte final word. A fixed registration does not depend
on the counter value or digest assignment.

## Recursive integration

The base constrains and publishes five zero new limbs. Each Step links
all five old limbs to the authenticated child statement and publishes
all five constrained new limbs. The predecessor count determines the
Base/Step digest and the line-fold selector. The public continuation
port grows by four words, or 32 bytes, relative to SCW1. The receiver
reads all five limbs from its selected receipt and uses the same public
vector when checking the terminal polynomial. A distinct `SC5W` tag
prevents mixing with SCW1.

The current payment digest packs old digest, one count, eight amounts
and three new balance words before TurboShake12 padding. Five count
limbs do not fit that one-block schedule. SC5W omits count from the
rolling digest because the counter is separately constrained and
inherited. It uses a distinct padded message length and links every
operation and balance word into its Keccak row. The existing SCW1
digest remains unchanged.

On the real payment fixture, independent issuers produced a base and
two successors without first deciding their predecessors. Cold receivers
checked the latest receipt first, then the base and first successor.
They accepted balances `[999633,351,16]`, `[999518,461,21]`, and
`[999375,598,27]`. Raw receipts measured 322,912, 322,864 and 326,656
bytes. A changed initial balance or original history failed the inner
final equation. A zero mandatory payment and detached history failed
the outer final equation. Reordered operations with the same balances
passed only under their own request digest. Wrong low and high counter
limbs, statement words and packet mutations were refused.

The fixed Keccak, lookup and unified sections retained their SCW1
lengths of 49,776, 6,984 and 16,440 bytes. Only the header/public
part grew by 32 bytes. The same 87 draws and merged opening schedule
therefore give a sharp raw ceiling of 334,656 bytes for this registered
graph, 32 more than SCW1. The new Rust example reserves a canonical
334,664-byte length-prefixed frame. A fresh receiver accepted the base
and both successors in that frame, checking the latest first. It
refused changes to the count, original tip, ordered request and proof.
These sizes do not apply to another graph or opening profile without
a new calculation.

The constrained counter represents at most `2^320−1` successors.
That covers any feasible polynomial-length run under the usual
asymptotic security model, while preserving an exact well-founded
measure for recursive soundness. It is still a finite bound. A phase
bit plus a rolling hash would not replace it. Such a local relation can
admit a proof cycle with no Base ancestor, which is not a hash collision.
The Lean gate theorem checks the exact 320-bit recurrence and selection.
It does not prove that this Rust lowering implements the theorem or
establish Fiat–Shamir security. The latest proof still needs its
registered terminal polynomial check. Joint hiding is unproved.
