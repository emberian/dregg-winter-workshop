# One binary trace for a direct Pool5 payment

The [host test](../../dreggference/scripts/p3_payment_shape.py) fits the depth-16 wallet's hash rounds, ordinary word products and remaining witness words into **1,824 of 2,048 rows**. This suggests testing one Boolean trace with Plonky3's GF64 commitment and GF192 challenges. The proof would be made by the wallet with its private witness. A relay holding only a completed JSP2 packet cannot make it.

Three deterministic Rust witnesses passed the host equations. They cover an ETH transfer, partial token withdrawal and token withdrawal with a dummy input. The check compares every sixth round with the native trace. It exercises the proposed equations directly in Python. There is no Plonky3 payment proof, ZK guarantee, EVM verifier or new key here.

## Layout

The [upstream binary AIR](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/keccak-air/src/binary/air.rs) has 1,600 state bits and 25 flag bits. Under a Boolean trace commitment, it checks 1,600 round constraints and 50 flag constraints of maximum degree three. Its 25-row full permutation block permits arbitrary input. The example's 81 independent permutations at height 2,048 measure a different statement.

Use the actual [wallet](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs) order from the quarter descriptor. Arrange each block as one row per round input and one output row. Six short blocks start at round 12. All 24 full-round constants and all rotations agree with the checked Plonky3 source. The source uses y-major lanes and word bit zero first.

| Trace content | Rows | What it enforces |
|---|---:|---|
| Five two-block note hashes | 250 | Ten full permutations, including second absorptions |
| Two paths of sixteen nodes | 800 | Thirty-two full permutations |
| Two key, owner and nullifier triples | 78 | Six twelve-round permutations |
| Nonlinear word constraints | 661 | One 64-bit AND triple per row |
| Ordinary words 0 through 859 | 35 | 25 words per row, including 44 public words and the zero word |
| Spare | 224 | No assertion these suffice for masking |

The [descriptor reader](../../dreggference/scripts/member_cut.py) exposes 2,195 word equations of the form A AND B = C. Each side is affine over bits. Only 661 equations have variable terms on both multiplicands. The other 1,534 are affine, including AND by constant masks. The 5,316 remaining witness words already occupy hash state rows and require no second allocation. The descriptor has 5,700 checkpoint references. Repeated reads are 344 zero-capacity lanes and 40 lanes copied from the first permutation into the second. The latter enforce all eight capacity lanes for each note. The original word equations enforce the corresponding second-rate XOR.

Reserve nine bits per row for a fixed schedule, two disjoint flags R and W and the seven potentially active iota bits. At each of 1,600 bit positions check

    R (next_state + chi(rho_pi(theta(state)))) + round_constant
        + W (A B + C) = 0.

The final term is present only in positions 0 through 63. A, B and C are three state lanes on word rows. R and W are zero on output, storage and spare rows. Round constants are zero outside round rows. These are **1,600 local constraints of degree at most three** with Boolean trace binding, plus the separate checks below. The dense shape is 2,048 × 1,609 bits or 411,904 packed bytes. Rounding the full table up to 22 variables and packing 64 bits per field element leaves a 16-variable committed tensor before redundancy. This is a shape calculation only.

## What still needs a proof

* Fix every schedule bit independently of the prover. Compare 18,432 bits with a public schedule or evaluate its multilinear extension as a fixed verifier polynomial. No transcript-chosen flags.
* Bind each of the 661 stored triples to its three original affine sides. Also check all 1,534 affine equations, 384 repeated reads, the zero word and 44 independently supplied public words. Together this is **252,544 scalar binary equalities**. This count excludes the schedule. A test that changes the short key input and recomputes all its rounds still passes the local constraints. So does changing the capacity of a second absorb and recomputing. The affine test detects each substitution.
* Supply the canonical 352-byte statement to both the verifier transcript and the public-word check. Match its spend digest, pool scope, profile and circuit identity to the expected vault context. Include padding, recipient and memo even where the permutation AIR never reads them. Keep the old membership, owner, index, nullifier, zero/dummy, asset and checked 128-bit conservation equations. The vault remains responsible for known roots, unused nullifiers, reserves and atomic application.
* Establish joint hiding for trace commitments, sumcheck messages, column evaluations and sampled openings. The [Boolean example](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/multi-stark/examples/prove_boolean_trace.rs) explicitly excludes zero knowledge. The [cubic harness](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/src/binary/cubic.rs) instantiates BooleanWhirPcs with empty public values. The [options validator](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/src/binary/whir.rs) rejects public values, preprocessed columns and indexed reads. A separate hiding WHIR implementation does not establish composition with this Boolean adapter. Changing the trace alphabet also requires revisiting the omitted Booleanity constraints.

## A different target for compression

The [Boolean opening](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/boolean_trace.rs) sends all current and requested successor column values and then proves them together. Reading both full rows of the stock AIR means 3,250 GF192 scalars, equivalent to 78,000 bytes at fixed width. The example uses variable-length postcard encoding. Dropping a few successor reads can cost more because the example's claim_shape specializes the full and empty successor sets.

I would test a sumcheck over the joint row and bit coordinates. Treat each constraint as a product of two binary-affine forms plus a third form. The fixed schedule decides which three forms occur at each address. Include the affine-only constraints as extra addresses with a zero product. Fold their residuals against equality weights drawn after committing the trace. The outer sumcheck leaves three claimed evaluations at one random gate address. Combine the claims after fixing them and use a second sumcheck for the dot of the public transposed wiring weights with the single trace. This can reduce to one trace opening. The local round map and its public selector factors must still be evaluated. The expensive unknown is evaluating the resulting public wiring matrix at a pair of random addresses, especially the 5,397 fixed word terms. Test its terminal EVM cost against the savings in transmitted columns before implementing a wallet. This route needs its own soundness, hiding and transcript analysis.

## Reproduce

Only deterministic test data is appropriate. Point the library variable at a warm build with the quarter wallet helper and P3 at the checkout above. The diagnostic does not compile or modify Plonky3.

```sh
export DSIG_THREADS=2
work=$(mktemp -d)
lib=target/debug/deps/libdreggference_wire-9a89faff95d091f8.rlib
rustc --edition=2024 -C codegen-units=1 -L dependency=target/debug/deps \
  --extern dreggference_wire="$lib" dreggference/scripts/member_witness.rs -o "$work/witness"
python3 -B dreggference/scripts/p3_payment_shape.py --fixture "$work/witness" --p3 "$HOME/src/Plonky3"
```

The 144 negative checks include all 44 statement words and four altered trace controls for each witness. Running without either option prints the shape from the committed descriptor alone.
