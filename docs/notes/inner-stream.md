# SDG2 binary inner sumcheck memory

15 December 2026 · [Binary join and transcript](wrap-shapes.md) · [Prover](../../dsig-v2/crates/dsig-sheetpan/src/transition/inner_stream.rs)

The binary prover can eliminate four coordinates while holding one
child's dense weights at a time. At 29 joint variables that cuts the
largest simultaneous weight buffers from **20 GiB to 10.625 GiB**.
The cost is generating the left prefix twice. The verifier, proof format
and transcript schedule stay the same.

## How to obtain the same four messages

Split the little-endian table index into a high address h and a low
four-bit address. Write M for the committed bits and W for the current
weights. Form the 16 by 16 matrix

    A[j,i] = Σ_h M[h,j] W[h,i].

Each set bit selects one row to XOR with the contiguous block of 16
weights. Because h includes the view selector, the two children
contribute independently. Save the left matrix, discard its weights,
generate the right prefix and run the usual boundary absorption and
mixing. Combine the two matrices as A₀ + m A₁. Each boundary (z,v)
with coefficient c contributes an outer product

    ΔA[j,i] = (Σ_h M[h,j] eq(z_high,h)) c eq(z_low,i).

All four boundaries enter even if the selector coordinate is neither zero
nor one. The implementation first sums 64 bit positions separately using
one equality per word and then contracts the two coordinates that select a
16-bit block in a word.

In each diagonal two-by-two block with entries (a,b) over (c,d), the
contributions to the constant and quadratic coefficients are a and
a+b+c+d. Sum those contributions over the diagonal blocks, absorb the
usual pair and draw r. Contract **every** two-by-two block, including
those off the diagonal, to

    a + r (b+c + r (a+b+c+d)).

This is the product of the two affine folds summed over h in
characteristic two. It maintains the same matrix invariant for the next
round. After four challenges, save the scaled folded right weights,
rebuild the left prefix on a clone of its initial transcript, check its
proof matches, and fold the left weights at the same challenges.
Concatenate left then right. Each boundary's remaining weight is its
high equality scaled by c times the low equality at the four challenges.
The existing dense sumcheck finishes from that state.

## Allocation and evidence

Each field element occupies 40 bytes. One full child has 2²⁸ entries
(10 GiB) and its folded sibling has 2²⁴ (640 MiB). While projecting
a boundary the high equality table takes 320 MiB, with no saved sibling
yet. The final joint weights fit within the replayed left allocation.
These counts cover the algorithm's weight buffers. Process RSS also
depends on the allocator, the outer proof, the witness and the PCS.

The differential test
`unified::inner_stream::tests::joint_matches_dense_transcript` compares
every round, point, table value and next transcript challenge with the
dense prover at 7, 9, 13 and 18 variables. It uses deterministic
synthetic prefixes, empty and full words, and lifted, fully Boolean,
right-only and unrestricted boundary points.

A separate scaled run at 22 joint variables used two threads, optimized
warm Rust dependencies and separate processes under `/usr/bin/time -l`.
A deterministic generator filled both child weight tables. The final
value and next challenge agreed. Dense peak RSS was 199,688,192 bytes
and streaming peak RSS was 115,408,896 bytes. One run took 113 ms and
127 ms respectively. This measures only the inner algorithm with
synthetic prefix work. Full proof time depends especially on replay.

## Reducing replay cost

Split `UnifiedStepCo::prove_prefix` after generating the outer proof and
the optional lookup, ring and FFT obligations. Cache their small outputs,
the outer point and a transcript snapshot taken before the inner batching
challenge. Replaying only the weight expansion would avoid repeating
those proofs. Check the same dense differential and byte equality on
sealed inputs when changing that boundary.
