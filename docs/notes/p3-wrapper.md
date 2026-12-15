# One Plonky3 opening for the JSP2 product table

A public relay can check all the GF320 multiplications in the current bank and send dot with one Plonky3 binary WHIR opening. It uses the existing proof bytes and no note secrets. **The product table by itself gives no payment authority.** In particular, a table of all zeros also satisfies every product constraint.

The [driver](../../dreggference/scripts/p3_wrapper.py) takes public exports of real browser proofs. The [Rust check](../../dreggference/scripts/p3_wrapper.rs) links the existing Plonky3 release libraries. On transfer, withdrawal and the Standard128 input control, the host replayed 264 paired Keccak challenges, checked all 2,890 addressed bank entries, recomputed the residual including 571 sends, and matched the bank's two digest pairs. This covers 1,704 prefix and 2,096 bank permutations on each input. The host checks use the exported preimages. The outer proof only checks the products.

## Keep the original field

The [Poly64 basis](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-field/src/poly64.rs) uses the JSP2 base polynomial. Each operand is five Poly64 limbs. Multiplication forms the nine convolution terms and reduces modulo Y⁵+Y²+1. The three-limb Poly192 field supplies challenges. There is no embedding of GF320 into GF192.

Commit rows of 15 words (five each for A, B and C) and a zero padding word. After commitment project the five residuals of A × B + C onto powers zero through four of a challenge. Require the sum of that expression times the multilinear equality weights of a fresh row point to be zero. The row polynomial has individual degree at most three. Each round sends three coefficients, with the fourth determined by the previous sum. After 13 rounds only 15 Poly192 endpoint values remain.

Absorb those endpoints, append an implicit zero, and fold them at four fresh coordinates to one value. The [weighted WHIR opening](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/commitment.rs) reads that one point on the table. Low-bit weights are the 64 polynomial basis elements, so an opened bit vector recombines into exactly its original field word. The code checks a separate dense evaluation, serializes and deserializes the PCS proof, verifies it with a fresh challenger and refuses a changed opening value. Each of 39 scalar message and 15 terminal mutations was refused separately by the sumcheck verifier.

## Measured bytes

The original bank has 7,719 products. Adding 571 sends pushes the trace past 8,192. The exact [word](../../dreggference/scripts/row_word_opt.py) and [pointer](../../dreggference/scripts/row_pointer_opt.py) reductions bring it to 7,636 products including sends. That consumes 916,320 bytes before padding and exactly 1 MiB after padding. The 13 cubic messages take 936 bytes, endpoints take 360 and the serialized commitment takes 33.

| Public input | WHIR proof bytes | Zero bytes | Calldata floor for proof alone |
|---|---:|---:|---:|
| Transfer | 105,537 | 307 | 4,233,270 |
| Withdrawal | 105,011 | 315 | 4,211,990 |
| Standard128 input | 104,338 | 290 | 4,185,820 |

The [Keccak preset](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/preset.rs) requested 104 PCS security bits, inverse rate four, first and later fold four, first reduction two, commitment out-of-domain checks and zero query grinding. That request has no bearing on whether the combined argument meets either native security tier. The floor uses actual postcard bytes, without ABI or execution. This table predates the [funded Osaka experiment](p3-settlement.md), which substituted a specific scalar product inside a payment that retained the original proof. Its settlement cost belongs to that hybrid route.

A sweep on the same transfer brought the PCS to **68,892 bytes**, 182 of them zero, at inverse rate 32, fold four, first reduction two. The PCS-only floor was **2,771,220 gas**. With the 1,329 other bytes above, the partial argument uses 70,221 bytes before framing. Fold four at inverse rates 8 and 16 used 87,959 and 75,699 bytes. Higher inverse rates make the prover encode more symbols.

For the 70,221-byte partial argument, unknown zero counts in the extra 1,329 bytes give a floor range of 2,784,510 to 2,824,380 gas before framing. Run `python3 -B scripts/check-evidence-costs.py` to check the three PCS rows and that range. The [checker](../../scripts/check-evidence-costs.py) also sums the measured hybrid calls by recorded transaction hash and cross-checks publication, total and independent exit against the [local record](p3-settlement.json). It checks recorded arithmetic only. See the [subsequent wiring experiment](p3-wiring.md) for the joint constraint and its remaining obligations.

## Where the next test should fail if the circuit is incomplete

An outer verifier must pin the circuit, profile, public spend digest and byte grammar. It must constrain the first prefix and every subsequent Keccak preimage to the same proof bytes, prior state and descriptor. Each port needs the same ordered gate, operand position and limb index as the arithmetic table. Every bank slot, expanded address, row challenge and downstream opening must read those values. A useful first integration test swaps two source wires and recomputes honest products on the altered wires. The product test still passes. A real wrapper must refuse that table.

I would put the product, Keccak and wiring traces into separate regions of one bit commitment, then open their terminal claims together. Make the fixed linear gathers and XORs explicit as a second relation. A single random projection of destination disagreements pulls back to source coefficients by transposing the fixed map. That map also needs a verified evaluation, otherwise the verifier pays to interpret the original graph. Include the lane, scalar, projection, query selection, tree and opening checks before comparing the wrapper with [four-call settlement](incremental-sharing.md). The host's success on known fixture preimages gives none of those guarantees.

## Replay

With a matching Rust toolchain and the release dependencies of the current Plonky3 binary example, run from the workshop root. Point P3 at the directory containing its target directory. Use a fresh dependency directory or one with unambiguous matching versions.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 RUSTUP_TOOLCHAIN=nightly
python3 -B dreggference/scripts/p3_wrapper.py --reduce --sweep \
  --rlib "$P3"/target/release/deps/libp3_binary_field-*.rlib /tmp/dww-row-transfer
```

Omit `--sweep` to test only the three-fixture control schedule. Supply each additional capture directory as another positional argument. The driver compiles its own kernel with one codegen unit and reuses the Plonky3 libraries.

## Inputs for Lean and the EVM

The product kernel supports two fixture sources at a fixed shape. The browser route replays the packet and the exact optimized bank graph. The generic route takes an independently prepared public subject and a list of 1 to 8,192 product rows. Both use the same 8,192-row table, log inverse rate 5, folding 4 and first reduction 2. Use `P3_KERNEL` to build the small driver once and reuse that same executable. Change the path for a new driver or Plonky3 revision.

```sh
work=$(mktemp -d)
export RUSTUP_TOOLCHAIN=nightly RAYON_NUM_THREADS=2 DSIG_THREADS=2
export P3_KERNEL="$work/product-kernel"
driver=dreggference/scripts/p3_wrapper.py
P3_EXPORT="$work/wallet" python3 -B "$driver" --reduce \
    --rlib "$P3"/target/release/deps/libp3_binary_field-*.rlib /tmp/dww-row-transfer

P3_PRODUCT_ROWS="$work/wallet/products.bin" P3_PACKET="$work/wallet/packet.bin" \
    P3_EXPORT="$work/replay" python3 -B "$driver"
diff -rq "$work/wallet" "$work/replay"
```

Each input row has 15 little-endian u64 limbs in A, B, C order, five limbs per GF320 element. The driver checks C = A × B before committing the supplied rows and adds its own zero column and rows. The transfer reproduced byte-for-byte through the generic path. Changing the last byte of the first product was refused.

The shared transcript uses the original `JSP2/public-products/control/v1` tag. The public subject for another application must bind its own application identity, expected program, statement and layout, including the intended unpadded row count. The product check alone does not enforce this binding or prove that the application emitted those rows. The generic input is a laboratory test, with no authorization to apply a payment or admit a theorem.

| Export | Encoding and checked transfer shape |
|---|---|
| `packet.bin` | 77,072 original public proof bytes for the wallet. Generic subjects use the supplied bytes verbatim. |
| `root.bin` | Postcard vector of one digest, 0x01 followed by 32 bytes |
| `sumcheck.bin` | 13 triples in constant, quadratic, cubic order followed by 15 endpoints, 1,296 bytes |
| `point.bin` | 13 row challenges in reverse order followed by four column challenges in reverse order, 408 bytes |
| `value.bin` | One mixed evaluation, 24 bytes |
| `opening.bin` | 68,892 original postcard bytes, verified after decoding |
| `opening.json`, `shape.json` | Exact serialization for inspection and shape summary. Parse u64 values with an integer-preserving decoder. |
| `tensor.bin`, `final-poly.bin` | 192 GF64 limbs and 32 GF192 elements, respectively |
| `pcs-sumcheck0.bin` through `pcs-sumcheck3.bin` | Pairs of GF192 elements in 4, 4, 4 and 5 rounds |
| `treeN-root.bin`, `treeN-rows.bin`, `treeN-siblings.bin`, `treeN-ood.bin` | Raw cap bytes, opened rows, compact sibling hashes and out-of-domain answers for N = 0, 1, 2 |

Outside postcard and JSON, field values are consecutive little-endian limbs, three per GF192 element. The trees have depths 18, 16 and 15 with one 32-byte cap digest each. This transfer opens 43 rows of 128 bytes, then 31 and 22 rows of 384 bytes. The corresponding multiproofs have 530, 326 and 226 sibling hashes. The verifier must reconstruct query positions from its own transcript. Neither the split files nor a prover-supplied list of positions substitutes for that step.
