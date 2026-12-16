# A sharp merged-opening ceiling for the 32-call payment

[MergedFrame.lean](MergedFrame.lean) checks a **535,520-byte** frame
budget for the [archived payment profile](technique-transfer.md#the-frame-ceiling).
That saves 81,440 bytes of reservation against 616,960. The archived
proof itself is 525,240 bytes before its eight-byte length prefix.

## Counting the emitted digests

For a pruned [BinPCS tree](../../dsig-v2/lean/Dsig/Spine/BinPcsPaths.lean)
let aᵢ count the active subtrees at depth i. The root has depth zero.
`active_cut` identifies this number with the length of the opening
verifier's cut. `level` proves that exactly 2aᵢ − aᵢ₊₁ siblings are
sent at depth i + 1. Summing gives

    siblings + q = a₀ + Σ (aᵢ for 0 ≤ i < h) ≤ 2ᵏ + (h − k) q

for any split depth k ≤ h and q distinct leaves. `sharp` proves
attainment for k = ceil(log₂ q) by recursively distributing the leaves
as evenly as possible. This counts the library's actual `honestSibs`
list. `payment_replay` checks that both such lists reconstruct their
respective roots with `rootFromOpening`.

## Why repeated draws fit

`Schedule` allows any order and multiplicity among 116 draws. Stage
zero opens their distinct indices. Stage one opens the distinct indices
after shifting right four bits. `trunc_indices` proves that the latter
set is exactly the base tree's active depth-15 prefixes. Hence
1 ≤ q₁ ≤ q₀ ≤ 116 and q₀ ≤ 16q₁.

Keeping k = 7 in the inequality gives bounds of 128 + 11q₀ and
128 + 7q₁ siblings. Both hold even if fewer than 65 indices survive.
`payment_bound` prices the [merged encoding](../../dsig-v2/crates/dsig-binfield/src/pcs.rs)
using the two actual sibling counts s₀ and s₁.

    8 + 294008 + 512 q₀ + 40 (16 q₁ − q₀) + 48 (s₀ + s₁)

`payment_sharp` constructs one schedule attaining 1,404 and 940 siblings
together. This is a worst case over possible draw lists. It makes no
claim that a specific Fiat–Shamir transcript realizes that list.

The byte model takes the fixed parts, widths and one elided extension
symbol per base result from the profile. Run
`python3 docs/notes/merged-frame-budget.py` to check the pinned capture
and fixed remainder. The Lean proof covers opening counts and budget
arithmetic. Rust serialization, hash security, and frame selection by
the receiver remain separate. Canopy-path openings use a different rule.
