# Fresh private padding for one Pool5 exit

16 December 2026 · Local circuit experiment

**The existing browser's randomized second input fits in 2²¹ witness
bits.** The [earlier 480-round layout](pool5-exit-gap.md) made the dummy
deterministic so the receiver could compute its note commitment. We can
move those two permutations back into the circuit, preserve the ordinary
statement byte for byte and keep the same padded dimensions.

[Executable differential](../../dreggference/scripts/pool5_exit_private.py)
· [Original gate expansion](../../dreggference/scripts/p3_native_trace.py)
· [Wasm input credentials](../../panzk/crates/panzk-passkey-wasm/src/pool5.rs)
· [Payment builder](../../dreggference/web/src/evm-wallet-spend.ts)

## Reuse the private owner

The wallet supplies both inputs from the same unlocked credential.
`fill_evm_credentials` assigns both the same spending key and guardian
policy. Compute the owner's two TurboSHAKE calls once. The real note
still proves its full positive ETH amount, standard application tag,
depth-16 path, leaf index and scoped nullifier. Its amount equals the
entire public payout. The dummy has zero amount, index, asset and
application tag. Commit the shared owner and a fresh private 24-byte
salt using both ordinary Keccak blocks. Compute the dummy's full
TurboSHAKE nullifier with the same key, its own commitment, index
zero and the same pool scope. S03 does not require dummy membership.

Changing just the dummy salt leaves the public request identical except
for the second nullifier. Both the public spend digest and the proof
transcript must bind the new request. There is no special public
commitment to recompute or extra salt field. The proposed profile still
reveals that this is a one-note full withdrawal. No proof of hiding,
liveness or indistinguishability follows from fitting the private input.

## Put two permutations into empty lanes

A 32-word stride uses only lanes 0 through 24 for a Keccak state. Keep
all [previous addresses](../../dreggference/scripts/pool5_exit_gap.py) for
the real note, owner, path and two burns. Within the unused lanes 25
through 29, the following expression locates lane 5y + x of dummy
commitment block p and round r, with x,y in 0..4, p in 0..1 and r
in 0..23. Store the terminal state with r = 31.

```
32 × (128 × (1 + floor(y/2)) + 4r + 2 × (y mod 2) + p) + 25 + x
```

This placement avoids both the path temporaries and the mask bank.
Witness and gate addresses are separate spaces. The 1,200 additional
χ gate words use the source addresses. Block two consumes all 25
outputs of block one with the remaining padded message XORed in.
Fifty ordinary equations constrain both initial states. The shared key
and second commitment enter the twelve existing dummy burn transitions.

| Quantity | Public dummy | Fresh private dummy |
|---|---:|---:|
| Keccak rounds including short calls | 480 | 528 |
| Ordinary rows including path padding | 674 | 724 |
| Witness words in use | 12,753 | 14,006 |
| Reserved mask words | 260 | 260 |
| Padded words per share | 16,384 | 16,384 |
| Derived public projections | 26 | 20 |
| Ordinary receiver products | 718 | 788 |
| Ordinary receiver tape bytes | 6,400 | 6,876 |

In the private version 528 × 25 + 724 = 13,924 gate positions fit
within 16,384. The packed two-share witness is exactly 262,144 bytes.
The new receiver also pays for a sparse linear correction. Its arithmetic
DAG contains 297 operations including **175 additional field products**
given the shared inputs below. The ordinary product count excludes this
correction. The combined increase is 245 products relative to the
480-round design under that reuse assumption. The original 1,080-round
S03 schedule still provides the fully general two-note route.

## Receiver computation

For a gate point u and witness point v, both with 20 little-endian bit
coordinates, the two ports contribute the equality 1 + u₁₁ + v₁₁ over
the binary field. Round weights come from bits 13..17 of both points,
exactly the existing four-column rectangle. The lane selector factors
into a weight for 25 + x at bits 6..10 and a weight for 2 + y at bits
12, 18, 19. This outer product lets the verifier form the χ coefficients
once per x. The old and new lane sums reuse the same 64 shift
correlations and the full-round constant projections.

The emitted extra kernel starts with registers 0 and 1, then u, v,
γ, five gate and five witness weights for lanes 25..29, 64 shift
correlations and four common terms. Those terms are the same-round
and successor sums without port factors, the sum of the 24 gate round
weights and their round-constant projection. The last successor targets
31. Each triple adds a register by XOR (opcode 0) or multiplication
(opcode 1). Add the resulting offset and linear corrections to the
480-round regular receiver. Keep the ordinary tape separate.

## Reproduce and inspect

```sh
out=$(mktemp -d)
DSIG_THREADS=2 python3 -B dreggference/scripts/pool5_exit_private.py --emit "$out/plan.json"
```

The optional public descriptor contains the 528 physical source and
destination maps with constants, ordinary affine rows with symbolic
public markers, the compiled ordinary tape, and the extra register
DAG. Use a lossless u64 reader for JSON. The 216,031 bytes are static
compiler data, never per-payment calldata. The descriptor carries no
witnesses and is identical across the ten synthetic cases. Pin any
future verifier to its own generated schedule. Never accept a plan
from the payment sender.

The differential checked both salts for five cases including index
2³²−1 and payout 2¹²⁸−1 against the 65,536 original S03 gate rows and
the smaller candidate. It randomized unused words, formed two XOR
shares and replayed every allocated gate from the serialized plan.
All live positions were distinct from the 260 masks. Changed salt,
credential, intermediate-state and commitment controls failed.
Recomputing both hashes with a different salt while retaining the
prior burn also failed. At two Poly192 points the ordinary tape and
the sparse register DAG agreed with direct contractions. The latter
used all 1,200 extra χ rows and recovered rotations independently by
evaluating the reference linear layer on basis vectors.

**Boundary.** No new proof, deployment, paid transaction or gas
estimate. A full implementation must check a new pinned profile,
authenticate the entire 352-byte statement including payout address,
enforce the three empty outputs and empty memo, and check both burns,
historical root and liability in the ordinary vault. Preserve the
salted-opening and disclosure controls. Test a restored wallet and
a funded ordinary exit on alternate snapshots, using the exact same
real nullifier in either order. The saved witness dimension alone
does not establish a cheaper exit.
