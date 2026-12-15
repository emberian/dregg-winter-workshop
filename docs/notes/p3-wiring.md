# Which wallet products belong to which wires?

On the public transfer capture the [original product test](p3-wrapper.md) verifies an all-zero product table just as well as the actual table. The new [joint check](../../dreggference/scripts/p3_wiring.rs) accepts the wallet table and refuses the zero table. **Both tables have valid WHIR openings.** The distinguishing equation constrains where the operands came from.

| Transfer subject | Bad A words | Bad B words | Bad target words | WHIR opening | Joint equation |
|---|---:|---:|---:|---:|---|
| Browser | 0 | 0 | 0 | 68,306 B | Pass |
| All products zero | 2,802 | 2,158 | 578 | 38,261 B | Fail |

Each table regenerated its existing commitment. Both openings verified after a postcard round trip with a new challenger. The nonzero opening had 183 zero bytes, hence a **2,747,750 gas** calldata floor by itself. That excludes the commitment, 1,296 scalar bytes, application inputs, other proof obligations and all EVM execution. The harness is a native test. It does not authorize a payment.

## Turn the wiring into one more term of the product sumcheck

Expand each XOR in the [compiler](../../dreggference/scripts/p3_wiring.py) as the symmetric difference of the two source sets. Start with symbols for the 371 public input words and 571 masked sends. Each product creates a fresh C symbol. Its two operand expressions may use only the sources and already defined results. Include the final 571 products in the send dot. The first output is the corrected residual and the next 578 are the bank coefficients. Require the unused operand rows to be zero. The columns are five GF64 coefficients per GF320 word.

The resulting binary matrices A, B and D describe the two operand sources and the targets as linear forms in the public words U and committed C. There are 16,963 equations, 41,470 references and 116,866 bytes in the simple u16 length-and-index encoding. The largest source expression has 588 terms.

Bind program, supplied words, expected outputs, packet and original product commitment before drawing the following independent challenges in the interactive version.

- β projects the five limbs onto powers zero through four. Write P for this projection.
- τ selects the three sets of wire errors with weights 1, τ and τ².
- η separates the product equation from the combined wire equation.
- ρ has 13 coordinates and evaluates the error array by the usual multilinear equality weights e.

Let M = A + τ B + τ² D with D padded by zero rows. Compute (u,w) = eᵀ M for the public and C columns respectively. Let T be the expected output words and R the five coefficients of the original quintic product residual. The initial claim is

    η (u · P(U) + τ² e · P(T))
      = Σᵢ eᵢ [P(Rᵢ) + η(P(Aᵢ actual) + τ P(Bᵢ actual))] + η Σᵢ wᵢ P(Cᵢ).

Everything adds in characteristic two. The new terms have individual degree at most two. The original product term is cubic. This leaves the same 13 rounds, 39 supplied field elements, 15 endpoint values and one [weighted bit commitment](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/commitment.rs) opening. The terminal also needs w evaluated at the sumcheck point t. The host computes that scalar from all 8,192 weights. It does not accept the scalar as advice.

The true public inputs, expected outputs and circuit are supplied by the fixture. Binding a supplied string does not prove that the string came from a legitimate transcript. A complete verifier must derive or authenticate them against the same statement, original Keccak preimages, source offsets and descriptors, then enforce the lanes, scalar, projection, tree, final opening and vault checks. This experiment uses the same 104-bit opening parameter as the product test. The combined random oracle and hiding arguments remain open.

## Price the matrix before claiming succinct verification

The C submatrix has 34,877 references and binary rank 4,537. The public submatrix has 6,593 references and rank 909. The combined C matrix at τ = 1 has rank 4,271 by exact binary elimination. A nonzero 4,271-square minor there gives a nonzero polynomial minor of degree at most 8,542. Except at its roots, a literal separation of w(t) into a sum of functions of ρ times functions of t needs at least 4,271 terms. Evaluating the putative separation at Boolean points gives the matrix rank bound. It says nothing about the complexity of structured recurrences. Even ordinary equality has full rank and an inexpensive recurrence.

A candidate cut is to commit the fixed C matrix as four 8,192 × 8,192 bit planes, one each for A, B, D and zero. The dense table costs **32 MiB per verifying key** before encoding. One weighted claim evaluates w(t). Give the six packed bit coordinates to the side index j and the last four column bits k. Use low weight

    weight[4k+j] = eq(last four coordinates of t, k) × [1,τ,τ²,0][j]

and high point ρ followed by the first nine coordinates of t. This works even for τ = 1. That fixed polynomial needs its own authenticated opening or a justified joint opening with the dynamic table. The public source contraction remains due. No such preprocessed proof was measured here.

## Replay

Use the original public transfer export plus the [wallet and zero product fixtures](p3-wrapper.md). The zero fixture uses the same packet with 7,636 all-zero triples. Set P3 to the directory containing the warm native-target Plonky3 artifacts.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 RUSTUP_TOOLCHAIN=nightly
python3 -B dreggference/scripts/p3_wiring.py \
    --rlib "$P3"/target/release/deps/libp3_binary_field-*.rlib \
    --original /tmp/dww-row-transfer --wallet /tmp/dww-p3-evm/wallet \
    --zero /tmp/dww-p3-evm/zero
```
