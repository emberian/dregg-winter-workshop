# A Plonky3 proof that a shielded payment actually needs

**Historical integration experiment.** The intended design is [one direct Plonky3 payment proof](../foundations/direct-plonky3-settlement.md). This experiment retains the original proof.

The local Osaka vault settled a fresh browser payment with a mandatory Plonky3 check. The recipient closed and reopened its wallet, recovered its 150 wei note from the invoice and the published tree, then proved a second spend with the same verifier and received the ETH. The normal Osaka cap applied to every call. No challenge window, external signer or public-chain action was involved.

**The complete transfer used 65,528,618 gas.** The separate 4,876,989 gas result proves multiplication on a committed table. It does not settle a payment. The [faster four-call payment](incremental-sharing.md) remains cheaper at 58,962,985 gas. The original route remains the default. [Recorded gas and bytes](p3-settlement.json) use fresh wallet entropy. Funding, setup, unsuccessful controls and verifier deployments are separate.

| Input proof | Transfer | Publish | Independent withdrawal | Total gas | Largest transaction |
|---|---:|---:|---:|---:|---:|
| Everyday80 | 65,528,618 | 76,021 | 65,572,694 | 131,177,333 | 15,419,412 |
| Standard128 | 66,361,986 | 76,021 | 66,403,952 | 132,841,959 | 16,252,374 |

Each route used five calls per spend plus publication. A third control omitted the layer and terminal reductions and kept only the Plonky3 substitution and exact optimizations. Its transfer cost 83,671,694 gas, compared with 77,145,080 for the same design with the local scalar product. The names describe the browser inputs. The added checks need a separate security argument, including in the stronger control. The public relay computes a new proof from the already public wallet packet. All private note proving remains in the browser.

## The payment cut

A 571-term scalar product gave us an operation whose two complete input vectors already have independent on-chain definitions. The original verifier computed this sum locally. Removing it from the compiled router leaves exactly one place to obtain the result.

| Call | Everyday80 transfer gas | What has become known |
|---|---:|---|
| 1 | 15,375,487 | Canonical statement, transcript prefix and first arithmetic state |
| 2 | 12,697,592 | 578 coefficients and the constant part of the residual, after checking the public layers |
| 3 | 10,269,050 | Plonky3 certifies the sum. The input checker ties the two vectors to the coefficient state and masked sends. |
| 4 | 11,808,212 | The residual feeds the native bank, lane, scalar and early terminal checks. |
| 5 | 15,378,277 | Remaining scalar and original opening pass, and the vault checks the live state and applies the payment. |

The proof-bearing call carried 100,420 bytes including the continuation and public inputs. The complete transfer carried 292,884 bytes and its aggregate [calldata floor](https://eips.ethereum.org/EIPS/eip-7623) was 11,645,070 gas. Further execution improvements alone cannot reach 8M at this framing.

The [router](../../dreggference/scripts/RowP3.sol.in) consumes stage 11 and checks the hash of the 23,392-byte proof prefix. It binds 23,160 bytes of bank state, 23,344 bytes of the authenticated prefix and the claimed 40-byte sum to a subject digest. The [Lean decision](../../dreggference/lean/Dreggference/Evm/P3Decision.lean) verifies the certificate and returns the exact 13 row coordinates derived from it. The [operand checker](../../dreggference/scripts/p3_inputs.py) takes the ten claimed operand limbs from the same certificate. It evaluates each input vector directly at those coordinates, with the seven omitted slots and zero padding fixed by the program. The caller cannot choose new coordinates or alternate vectors.

Only after both checks pass does the router XOR the sum into the original residual and emit a stage 12 continuation. The compiled start call requires stage 12. The old local dot calculation is absent from this router. The other original checks consume this result, including the derivation of later Fiat–Shamir challenges. A failed check reverts the stage consumption. The continuation has no independent authority to pay.

### Why a valid proof can fail at the consumer

We supplied a second genuine Plonky3 proof made by interchanging A and B on **all 571 rows**. Every product is unchanged, as is their sum. The standalone dot argument accepted. The router refused it at the operand check. The correct proof then succeeded on the same state. This test passed for both payment and exit on both browser profiles. It is distinct from damaging a proof byte. The test also refused skipping the proof, changing the root, a sumcheck coefficient, an endpoint, the sum or the final authentication byte, replaying a consumed stage, and applying the vault call early. The browser driver checks the final balances.

## The equations

Keep the original GF320 words as five GF64 coefficients each. An outer proof row holds A, B and C in 15 words with a sixteenth reserved zero word. Pad to 8,192 rows. The [relay](../../dreggference/scripts/p3_dot.py) never changes the native field. Its [public sumcheck](../../dreggference/scripts/p3_reduce.rs) uses the cubic Poly192 field as an independent challenge space. Both fields contain the same GF64 base. There is no truncation or embedding of GF320 into GF192.

After the subject and Merkle root are fixed, derive beta, eta and a 13-coordinate point r. Let P be evaluation of five limbs on powers zero through four of beta. With the claimed sum S already bound, the prover establishes

    eta P(S) = sum_i eq(r,i) P(A_i B_i + C_i) + eta sum_i P(C_i).

The multiplication is the full quintic convolution reduced modulo Y^5 + Y^2 + 1. Over the binary field addition is XOR. The individual degree in each sumcheck variable is at most three. The extra linear term needs no additional rounds. The EVM reconstructs the recurrence from three coefficients per round. At the final point t it checks the projected quintic equation, including eta P(C(t)). The consumer separately checks the two known input arrays at t.

Absorb the fifteen scalar endpoints before deriving four column challenges. Interpolate them with an implicit zero sixteenth slot. A single WHIR opening now authenticates the combined value at the 17-coordinate point in Plonky3 order. The Rust driver verifies the serialized opening before export and the EVM independently reconstructs its transcript. The changed relation has a distinct domain. A generic product proof cannot substitute for it.

In a conditional interactive analysis, a wrong public sum or product has a nonzero limb discrepancy, a nonidentical program input has a nonzero multilinear difference, and a wrong endpoint vector has a nonzero multilinear discrepancy in the four column coordinates. The commitments and all claimed values must precede the draws that test them. These observations are local obligations. A proof of the entire argument, random-oracle compilation, adaptive soundness across the enclosing transcript and implementation refinement are still due.

## One verifier across the wallet and PanZK

Before specializing the sum, we tested the same deployed product-table checker with three independent public sources. The reported gas includes every transaction charge for the complete product-table proof in one call. No application releases funds or admits a theorem from these calls alone.

| Product source | Active rows | Bytes | Floor | Receipt gas |
|---|---:|---:|---:|---:|
| Browser bank and send products | 7,636 | 52,556 | 2,108,030 | 4,876,989 |
| [Nine HOL constant checks](p3-panzk.md) | 6,849 | 52,844 | 2,118,350 | 4,884,246 |
| [All eleven, factored](product-provenance.md) | 1,687 | 52,876 | 2,104,570 | 4,879,628 |

The fixed 8,192-row shape explains why the smaller table costs almost as much. The zero-table control also passed the product relation. Its valid proof did not pass the [joint wallet wiring check](p3-wiring.md) on the host. The input checker in the actual payment closes this gap only for the selected dot. The existing arithmetic pages still determine all its inputs. No PanZK matrix, receipt or registry policy is authorized by this table alone.

The [EVM driver](../../dreggference/scripts/p3_decision.py) pins its module addresses at emission. It uses the [Lean reducer](../../dreggference/lean/Dreggference/Evm/P3Products.lean), [Lean dispatch](../../dreggference/lean/Dreggference/Evm/P3Decision.lean) and [Lean Merkle verifier](../../dreggference/lean/Dreggference/Evm/P3Merkle.lean). The [transcript](../../dreggference/scripts/p3_transcript.py), [folds](../../dreggference/scripts/p3_fold.py), [final equations](../../dreggference/scripts/p3_constraints.py) and optional [bit ring switch](../../dreggference/scripts/p3_ring.py) currently use generated Yul. The Lean compiler theorems connect successful compilation to Jaune execution. They do not prove the mathematical correctness of every emitted instruction or the Solidity router.

One reverse-ordered vector of 17 coordinates and the claimed value are derived inside the reducer. A single copy of the sampled rows feeds both authentication and arithmetic. The transcript supplies all indices in draw order. The membership kernel sorts its own copy, handles repeated indices and consumes the sibling stream exactly. The arithmetic kernel uses the original order. Both sets of outputs feed the final equations. Each real fixture refused 27 changes, including substitution of another certificate's PCS suffix. The meter uses a separate profiling build. The receipt is from the ordinary verifier.

## Why the prices differ

The [upstream Plonky3 checkout](https://github.com/Plonky3/Plonky3/tree/0d803737b681774186cd283b1fd2d8e493655c82) supports a bit commitment and a word commitment. On this particular statement the packed bits already represent whole GF64 words. We can ask for a direct equality-weighted evaluation of those words. The [native word prover](../../dreggference/scripts/p3_words.rs) uses the upstream initial-weight interface. At the original rate its commitment equals the bit prover's commitment byte for byte. This is specific to the chosen reading.

| Wallet product control | Receipt gas |
|---|---:|
| Bit commitment and direct ring evaluation, first integrated build | 13,537,750 |
| Same bit question with six new Frobenius checks, log inverse rate 5 | 8,643,251 |
| Same folded bit question, log inverse rate 8 | 7,299,321 |
| Word commitment, log inverse rate 5, before final conversion tuning | 6,378,491 |
| Word commitment, log inverse rate 8, final tuning | 4,876,989 |

These are successive builds. The six new checks introduce fresh hash challenges and extra proof material. The direct word route does not use those checks. It cannot replace an arbitrary question about individual witness bits.

At log inverse rate 8 the prover encodes the same 131,072-word table across 33,554,432 base evaluations, versus 4,194,304 at log inverse rate 5. The number of authenticated queries falls from 43 + 31 + 22 to 27 + 22 + 17. This moves work and memory to the public relay. The payload uses a fixed EVM encoding of the fields of the verified upstream proof. The optional material for the folded bit route is a separate addition. The EVM need not decode Postcard.

The configuration uses the [Johnson-bound profile](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/binary-pcs/src/whir/profile.rs#L82-L97), Keccak-256, an out-of-domain opening and zero query grinding. The number 104 in the word schedule is a parameter for the WHIR calculation. [Plonky3 separates outer hash security](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/whir/src/pcs/security.rs#L1-L15). The [workshop profile](../../dsig-v2/crates/dsig-binfield/src/accounting.rs) requires an analysis covering the adversary's query budget, including 2^40 quantum queries for Everyday80. There is no demonstrated conversion from this parameter to the workshop guarantee. Plonky3 sees public proof material only. No new zero-knowledge property is assumed of its public-table proof.

## What would have to fit in 8M?

An illustrative budget starts with 4,876,989 gas and leaves 3,123,011 for everything else. The real residual application already spends more than that extra amount on operand binding and transport. Its public output is small, but defining the operands is expensive. Replacing another small dot independently would repeat the same bill.

The [direct wallet design](../foundations/direct-plonky3-settlement.md) removes the old proof from the circuit and the EVM. A public wrapper remains interesting for verifying pre-existing proofs after their producers leave. The distinction matters. A wrapper needs the old public verifier trace. The direct wallet needs the private witness and end-to-end hiding.

## Reproduce the local control

Follow the [wallet setup](incremental-sharing.md#reproduce) for the original browser artifacts, byte opening, tower, library and helper paths. Use a release build of the [pinned Plonky3 example](p3-binary-whir.md#reproduce). Its target directory must contain matching unambiguous release rlibs. Set P3_RUSTUP_TOOLCHAIN to the toolchain that built those upstream dependencies. The local test used nightly for that helper and the workshop toolchain for the other helpers.

```sh
export P3_RUSTUP_TOOLCHAIN=nightly DSIG_THREADS=2 LEAN_NUM_THREADS=1 CARGO_BUILD_JOBS=2
p3=("$P3_TARGET"/release/deps/libp3_binary_field-*.rlib)
python3 -B "$driver" layers "${base[@]}" "${extras[@]}" --p3-rlib "${p3[0]}" --p3-swap
python3 -B "$driver" layers "${base[@]}" "${extras[@]}" --p3-rlib "${p3[0]}" --p3-swap --standard128
python3 -B "$driver" direct "${base[@]}" --p3-rlib "${p3[0]}" --p3-swap
```

The commands above use Bash array indexing. The helper creates its own temporary programs. Pass a saved p3_words executable via --p3-driver instead of --p3-rlib to reuse a matching binary. The negative control proves both orders of the operands. No real note witness is written to the relay.

For the matched standalone comparison, use the [raw product export](p3-wrapper.md) as the input directory, the same executable and separate fresh destinations. The measured native command was `/usr/bin/time -lp word-driver wallet destination 8` with one worker, repeated at 5. The third argument is the log inverse rate. This native comparison excludes the subsequent Ethereum transaction. For a complete export with transcript checks and an EVM comparison, use the following commands with a fresh output directory for each rate.

```sh
for r in 5 8; do
    python3 -B dreggference/scripts/p3_words.py --exe "$P3_DRIVER" --rate "$r" --out "$work/r$r" "$fixtures/wallet" "$fixtures/panzk"
    python3 -B dreggference/scripts/p3_decision.py --mode words --rate "$r" --negative "$work/r$r"/{wallet,panzk}-words
done
```
