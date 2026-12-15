# Plonky3 for a private EVM payment

See the [direct payment design](../foundations/direct-plonky3-settlement.md) for the intended system and the [later funded hybrid](p3-settlement.md) for the on-chain integration. The experiments below preceded both.

**Public verification trace experiment.** The strongest result here is a real Plonky3 opening of the product table derived from an existing wallet packet. The largest missing piece is a cheap, authenticated description of how the entries are connected. No Plonky3 result in this report has authority over vault funds. The [funded four-call route](incremental-sharing.md) remains the reference.

The experiments use upstream [Plonky3 0d80373](https://github.com/Plonky3/Plonky3/tree/0d803737b681774186cd283b1fd2d8e493655c82). Plonky3 is the toolkit. The specific candidate is its [Keccak binary WHIR preset](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/preset.rs). It uses Keccak-256 to commit and derive challenges, GF64 for packed words and GF192 for challenges. The [base polynomial](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-field/src/poly64.rs) matches JSP2. [The cubic](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-field/src/poly192.rs) matches the isolated narrower experiment. This transparent construction needs no secret setup ceremony or Poseidon note hash. Hiding a private witness is a separate property. [FRI-Binius](https://eprint.iacr.org/2024/504) is related background on binary fields and ring switching. The supplied Plonky3 example has distinct folding and WHIR options. Here every run selected WHIR.

## What a single transaction can afford

For a plain call with z zero bytes and b nonzero bytes, [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623) charges a floor of 21,000 + 10(z + 4b) gas. Actual cost must also cover execution plus ordinary intrinsic charges. At fixed all-nonzero size the following are optimistic limits without ABI overhead, assuming one transaction.

| Goal | Maximum nonzero bytes | Execution left at that maximum |
|---|---:|---:|
| 2M | 49,475 | 1,187,400 |
| 8M | 199,475 | 4,787,400 |
| 25M | 624,475 by the floor alone | Requires multiple calls on Osaka |

The bytes at 25M are only an arithmetic ceiling. A 25M single call exceeds the 16,777,216 transaction gas limit. Multiple transactions pay multiple base charges. An existing 77,072-byte wallet proof alone has a 3,089,300-gas floor with its actual zero count. A 2M solo route must send a different proof or exploit a different representation. No universal lower bound on private payments follows.

## Three distinct constructions

**Direct wallet proof.** The [layout test](p3-direct-payment.md) packs the current local equations and word trace into 1,824 of 2,048 rows. The 661 nonlinear word rows share the hash trace's width. Three test witnesses and 144 changes exercised these *host* equations. Enforcing the affine connections, schedule, public statement and hiding is still necessary. A successful P3 proof of a random permutation says nothing about note ownership. The [cubic example](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/src/binary/cubic.rs) uses the [WHIR harness restrictions](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/src/binary/whir.rs#L529-L558) that reject nonempty public values and preprocessed columns. A new proof would need the wallet's witness. The recipient must be able to generate one independently later.

**Public wrapper.** The [product proof](p3-wrapper.md) takes the already-public packet. The original five GF64 limbs are retained. GF192 projects five residual equations after the table is fixed. The optimized bank and send dot take 7,636 products, fitting a 1 MiB padded table. Thirteen cubic rounds and fifteen terminal values reduce them to one authenticated WHIR reading. Increasing the inverse rate brought the transfer's opening to 68,892 bytes with 182 zero bytes. Its floor alone is **2,771,220 gas**. Count another 1,329 bytes of commitment and scalar values before framing. No Solidity receipt at this price exists. An all-zero product table also satisfies multiplication. Correct wiring, transcript preimages, public statement, the remaining original opening and the vault decision must all be checked. A naked trace commitment cannot identify the intended computation.

**Shared application and hash proof.** The [Flock analysis](p3-flock.md) found a reason to reuse its commitment interface while replacing the whole-permutation evaluator. A literal port through the current compiler spends 35,998,032 gas on MULMOD alone. A 64-bit chi gadget reduces the fixed matrix work but adds cross-lane links. Independently, the [Keccak terminal test](p3-verifier-cost.md) replaces the arithmetic on 3,250 revealed GF192 values with a 156-element reduction at the host. The two fixed-width quantities are 78,000 and 3,744 bytes. The second result is not a measured reduction of a complete serialized P3 proof. It needs a different column layout and transcript. The first use of these ideas should be on the public verifier so new intermediate values disclose no private note words.

I would test the public wrapper by committing one bit table in disjoint regions for the packet, Keccak states, program values and products. Have the Lair select the exact vault, statement and proof policy. Derive the necessary reads of each region from the fixed program. Reduce the repeated hash levels and the five-limb products separately, then bind their wiring through the same weighted opening. The critical test is to replace the products with a different locally valid table and verify that the cross-region links refuse it. The final Anchorcall must still consume the live vault effects exactly once. For a batch, price the added data per payment, preserve a solo path and require independent recipient recovery. A batch average cannot establish a 2M solo exit.

## Upstream measurements

The unmodified [example source](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/examples/examples/prove_hash_binary.rs) proves 81 independent full permutations on random inputs in 2,048 × 1,625 cells. Each run serialized the proof with Postcard, decoded and verified it on the host. Timings are single observations on one thread on a shared machine. The library's security report has different assumptions from the workshop QROM budgets. All thirteen runs used a binary Merkle tree and reported zero grinding bits. These timings exclude generating the trace and setting up keys.

| Regime | Log₂ inverse rate | Folding | Term bits | Bytes | Prove ms | Verify ms |
|---|---:|---:|---:|---:|---:|---:|
| Unique decoding | 2 | 4 | 112 | 303,180 | 144.6 | 5.95 |
| Johnson | 2 | 4 | 112 | 196,254 | 195.9 | 6.76 |
| Johnson | 3 | 4 | 112 | 181,418 | 176.6 | 5.68 |
| Johnson | 4 | 4 | 112 | 171,526 | 148.3 | 3.51 |
| Johnson | 4 | 5 | 112 | 170,680 | 224.5 | 5.68 |
| Johnson | 5 | 4 | 112 | 165,053 | 285.3 | 4.87 |
| Johnson | 4 | 4 | 136 | 185,528 | 215.6 | 3.73 |

The smallest example would cost 6,623,120 gas at the single-call floor if every byte were nonzero. Actual zero counts were not exported for these runs. The reported WHIR payload budget is a shape bound, not one measured section to subtract from Postcard. Shortening the separate [row-code experiment](row-short.md) resulted in an actual 9.05M gas isolated opening. Both motivate reducing the number of values that the last check authenticates.

## Reproduce

[All samples](p3-binary-whir.json) are readable without building Plonky3. The second command takes a warm executable from the pinned revision.

```sh
python3 -B dreggference/scripts/price_p3.py
python3 -B dreggference/scripts/price_p3.py --exe "$P3_TARGET/release/examples/prove_hash_binary"
```

For the local run I used an isolated copy of the pinned source with the unrelated zkhash Git dev-dependency removed from bn254/Cargo.toml to resolve packages without that Git checkout. The upstream checkout is clean. The example and its proof code were unchanged. I used release mode without parallel features, target-cpu=native, two Cargo jobs, two codegen units and LTO disabled. The build target was `cargo build --release -j2 -p p3-examples --example prove_hash_binary`.
