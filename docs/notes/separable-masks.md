# How many masks does a depth-16 Quarter spend need?

**A 420-word bank covers 84 extension scalars. The current rounds alone
send 524.** The verifier already reconstructs one coefficient per round.
The [JoinSplit prover](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
calls `run_hidden` on words, wiring and Keccak, then opens a hidden
claim batch. The [slab](../../dsig-v2/crates/dsig-slab/src/zk.rs) calls
`Char2Mask::random` four times with synthetic degree lists [98], [39],
[398], [39]. It uses the coefficients as arrays of independent pads.
These are neither the degrees of the round polynomials nor four calls
to the polynomial masking protocol.

## Where the 578 slots go

Each [hidden send](../../dsig-v2/crates/dsig-slab/src/hidden.rs) costs
one slot in E = GF(2³²⁰). Each hidden product costs three more for the
product pad, auxiliary pad and random scalar. Each slot occupies five
words in K = GF(2⁶⁴). Pairs and triples below count **rounds**.

| Channel | Pairs | Triples | Other padded sends | Products | E slots |
|---|---:|---:|---:|---:|---:|
| [WordAndCo](../../dsig-v2/crates/dsig-slab/src/word_ops.rs) | 19 | 18 | 4 | 1 | 99 |
| [Wiring](../../dsig-v2/crates/dsig-slab/src/wiring.rs) | 19 | 0 | 2 | 0 | 40 |
| [Quarter Keccak](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs) | 78 | 66 | 27 | 6 | 399 |
| [Claim batch](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs) | 20 | 0 | 0 | 0 | 40 |
| Total | 136 | 84 | 33 | 7 | 578 |

There are 2,195 ordinary rows, hence 6 + 12 outer variables. The
logical word stride is 6 + 13 bits. The [six GKR layers](../../dsig-v2/crates/dsig-keccak-gkr/src/proof.rs)
each use eight pack pairs (six instance bits and two segment bits),
eleven position triples and three final values. Add eleven input pairs,
eight boundary values, nineteen gather pairs and one gather value.
The [pack rounds](../../dsig-v2/crates/dsig-keccak-gkr/src/layer.rs)
factor out equality and send two free coefficients. The final batch
value is public. The five later row-opening pairs have no bank slots.

## A mask that survives the suffix sum

In characteristic two a monomial missing any summed variable cancels.
For a constant plus a sum of univariates, **every** term disappears
while at least two suffix variables remain. With one left, only a
constant survives. The [existing regression](../../dsig-v2/crates/dsig-binfield/src/zk_sumcheck.rs)
checks this and that module supplies a product-weighted alternative.

For ordinary Boolean sumcheck one can also get exactly dᵢ fresh
scalars per degree-dᵢ round. In elimination order, take independent
uniform coefficients and define

    hᵢ(X) = aᵢ₀ + Σ_{k=2..dᵢ} aᵢₖ (Xᵏ + X)
    g(X)  = Σᵢ hᵢ(Xᵢ) ∏_{j>i} Xⱼ .

Each hᵢ has zero endpoint sum, so g has zero cube sum. Starting with
A = 0, the round mask is hᵢ(X) + AX. Earlier terms contribute AX,
later ones sum to zero. Set A to that polynomial evaluated at rᵢ.
This works even with zero challenges. The last A is g(r), a linear
form on the committed coefficients. A polynomial protocol would need
to bind that form in the terminal check and account for what it reveals.
The current direct pads already hide the free coordinates, including
the differently weighted pack rounds. This identity alone provides no
joint simulation for the [opening and earlier batch](../foundations/row-argument.md).

## What amortization can buy

Fix public coins and a clear message stream. Requiring each transmitted
round vector to be uniform conditional on preceding vectors gives
|E|^(2·136 + 3·84) possible round streams. A deterministic mask generator
fed only b random K words has at most |K|^b outputs. Thus b ≥ 2,620,
even with arbitrary sharing across rounds. The 33 other sends and
seven product checks currently add 270 words. This bound concerns
fresh uniform round masks. It allows other strategies such as a smaller
simulatable distribution specialized to valid traces, additional randomness
elsewhere, or computational hiding with a proof binding the expansion.

The [trace](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs)
uses 860 ordinary words including the shared zero, 42 × 117 full-port
words and 6 × 67 short-port words. The [allocator](../../dsig-v2/crates/dsig-slab/src/layout.rs)
places the bank first and rounds its reservation up to 64 words.
The [degree-455 layout](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs)
accounts for every word as follows.

    24 × 384 payload = 6,176 trace + 2,890 bank + 54 alignment + 96 slack
    32 × 512 total   = 9,216 payload + 24 × 72 pads + 8 × 456 uniform + 32 × 56 zeros

Changing bank occupancy saves **zero bytes** in the existing fixed
projection. With an ideal repack keeping the same 24 data rows, 72 pads,
64-word bank alignment and query schedule, the width is at least
72 + ceil((6176 + 64 ceil(b/64))/24). Each removed coordinate saves
40 bytes in the projection. These are ceilings before placement, rank
and security checks.

| Bank words b | Minimum width | Maximum saving vs 456 |
|---:|---:|---:|
| 2,890 today | 452 | 160 B |
| 2,620 with free nonround slots | 439 | 680 B |
| 420 hypothetical | 348 | 4,320 B |
| 0 hypothetical | 330 | 5,040 B |

Run [the calculation](../../dreggference/scripts/separable_masks.py)
with `python3 -B dreggference/scripts/separable_masks.py`. It reads the
JSP2 header, checks the counts and tests both mask identities on formal
monomials for all four-round quadratic and cubic degree patterns.
