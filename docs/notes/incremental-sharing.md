# Four-call private settlement on Osaka

15 December 2026. The local Lean vault accepted a fresh Everyday80 browser payment in **58,962,985 gas**. A recipient with its own invoice and wallet reopened after the sender left, found the output, rebuilt its path and withdrew 150 wei with a separate proof. The path requires no monitor, operator vote or delay. It includes new randomized verification steps. Their [interactive error budget](row-reduction-budget.md) does not establish Fiat–Shamir security for the combined verifier.

The earlier [nine-call route](joined-row.md) remains the default. Both use the same browser proof, note, nullifier, tree, field and payment semantics. All the figures here are local Osaka Anvil receipts with the normal transaction cap. No public deployment. The labels Everyday80 and Standard128 name the **input proof**. Nothing here assigns those security guarantees to a new composition.

## What changed hands

| Accepted route | Transfer | Publish | Independent withdrawal | Total gas | Calls |
|---|---:|---:|---:|---:|---:|
| Original Everyday80 | 101,589,007 | 76,021 | 101,649,933 | 203,314,961 | 19 |
| Exact arithmetic changes | 77,145,080 | 76,021 | 77,198,308 | 154,419,409 | 15 |
| Plus two public reductions | 58,962,985 | 76,021 | 59,027,722 | 118,066,728 | 9 |
| Stronger input with both reductions | 59,799,228 | 76,021 | 59,874,337 | 119,749,586 | 9 |

The four-call transfer used **42% less gas** than the original. Browser runs use fresh randomness. The [individual receipts](settlement-spends.json) preserve input sizes, zero bytes and charged gas. The price comparison excludes funding, setup, earlier roots and background deposits. The sender's 200 wei funded a 150 wei payment, 45 wei change and 5 wei fee note. The ordinary recipient test checks both balance deltas. Delivery assumes the independent recipient retained its original invoice. There is no extra encrypted on-chain mailbox priced here.

| Everyday80 transfer call | Public work | Bytes | Gas | Calldata floor |
|---|---|---:|---:|---:|
| 1 | Statement, prefix, wiring, first arithmetic page | 28,868 | 15,375,511 | 1,152,350 |
| 2 | Second page, 578 bank weights, layer equation | 13,956 | 12,697,654 | 566,580 |
| 3 | Residual, lanes, scalar, bank dot and five terminal terms | 70,020 | 15,525,134 | 2,802,780 |
| 4 | Column sumcheck, six interval checks, opening and vault | 79,204 | 15,364,686 | 3,119,230 |
| **Total** | | **192,048** | **58,962,985** | **7,640,940** |

The first three calls carry obligations forward. Only the fourth applies a payment. A failed opening cannot burn either input. The helper runs outside the wallet, on the statement and proof. It has no spending key, vote or copy of the private witness.

## What 25M, 8M and 2M require

The bill has 3,106,776 gas of ordinary intrinsic charges. With the same four input frames, the current 55,856,209 gas above intrinsic needs to fall to at most **21,893,224** for 25M and **4,893,224** for 8M. These require 2.55× and 11.42× reductions in execution respectively. Per-transaction floors can make those conditions stricter. Do not add the floor to execution. It is a lower bound on the receipt. The 8M target leaves only 359,060 gas of floor headroom, or 8,976 more nonzero bytes spread over the existing calls. The measured Standard128 input already has an 8,035,790 gas floor. These are properties of this transport on Osaka, not universal cryptographic lower bounds.

At 2M even sending the bare proof fails. The 77,072-byte captured transfer with 486 zero bytes costs 3,089,300 gas at the floor before ABI or vault calls. A new proof for a single transaction with all nonzero bytes would need at most 49,475 bytes and would leave at most 1,187,400 gas for execution if filled to that size. See the [binary WHIR experiments](p3-binary-whir.md) for options that change the proof itself and the [short code](row-short.md) for a narrower challenge field.

Even an oracle for the first two calls would leave 30,889,820 gas. Even deleting the last two calls would leave 28,073,165. Changing only the number of opening draws has little leverage. The [separate opening measurement](row-opening-price.md) alone was 8,060,405 gas at 42 draws. The 8M goal therefore needs to change both the public equations and the closing argument. The [21.34M GF192 experiment](settlement-wide.md) checked an opening on a synthetic matrix and the bank equation failed. It is excluded from the accepted table.

Two directions still warrant engineering. First, regularize the [private paths](membership-cut.md) and compile a prover and reader together. The 3,670-product candidate retains all private levels, but changes the key and allocation. Second, test a narrower field in a separate proof with an actual hiding argument and an independently checked bank. GF192 is not a subfield of GF320, since 192 does not divide 320. Truncating an existing proof cannot do this. Neither a smaller field nor the shared challenge scheme below is enabled on the browser, recursive reader or Solana. A proof-wrapper proposal should include the prover's commitments, all challenges, public input cost, tree authentication, vault effects and the whole recipient exit.

## Exact changes

1. The [pointer evaluator](../../dreggference/scripts/row_pointer_opt.py) pairs checkpoint reads, correlates low address blocks and reuses binary sums in the padding masks. The [word evaluator](../../dreggference/scripts/row_word_opt.py) changes the order of selector expansion and factors the fixed matrix. Combined with the six-layer reduction, the graph has 5,686 products and 6,950 XORs. The original live graph had 7,719 and 12,580. The exact-only control leaves the six-layer reduction out.
2. The [Lean tower page](../../dreggference/lean/Dreggference/Evm/RowTower.lean) uses two binary GF32 polynomials in the low two bits of each byte per GF64 limb. Each of three quintic products takes fifteen MULMODs. Combining the high plane costs five more. Only the interior of a large page uses this representation. The smaller interval evaluations keep the wire engine. Conversion can lose on short pages. On the 330-instruction control, original and new cost 2,374,903 and 2,549,849. At 3,500 instructions they cost 9,988,104 and 8,097,312.
3. [RowRadix](../../dreggference/lean/Dreggference/Evm/RowRadix.lean) checks the arithmetic model, including the tight bound 128 on reduced integer coefficients, the wire map and quintic recombination. The page theorem relates successful EvmDsl compilation to Jaune execution. The complete link from the stack schedule, memory tables and serialized bytes to that arithmetic model remains to prove. The [test emitter](../../dreggference/scripts/row_tower.py) also checks that emitting the old page still reproduces its exact creation bytes.
4. The compiler partitions the large schedule into two pages in the reduced route. Each page arrives by [code references](../../dreggference/scripts/RowResident.sol.in). The verifier reconstructs the bytes and checks their original program hash before execution. Replacing the first reference failed. Deploying the four data contracts cost **14,272,918 gas once** for that program. This figure excludes engine and vault deployment. The two-page route went from 274,868 bytes and 59,955,024 gas to 210,004 bytes and 59,217,902 gas with resident programs. The associated floor fell much faster than execution. Program deployment amortizes only after repeated use.
5. The [byte-table opening](row-opening-price.md) computes the original projection and quotient equations. It is a separate optional build. No shared artifact is overwritten.

## New checks

**Six related Keccak layers.** A public relay evaluates one pair of wiring polynomials at each of six points. Each point has 11 coordinates for each of two wires, one mixing coordinate, and seven values for the nonzero round-constant positions. The shift at the last layer is identically zero. The [compiler](../../dreggference/scripts/row_layers.py) uses degree bounds 23 and 14. Interpolate the inputs over six distinct nodes. The first composed polynomial has degree at most 115. Commit the 11 answers before combining the two output errors with a challenge. Send the 110 coefficients of a quotient by the six-node vanishing polynomial before drawing a final point. The relay adds 4,840 bytes. A comparison on one captured packet detected both altered advice and a wrong answer with its quotient recomputed. A wrong answer cannot be accepted merely by recomputing the quotient at the original nodes.

**Contract Y without constructing the complete weight vector.** Start from the derived scalar after subtracting the sparse bank contribution. The [public prover](../../dreggference/scripts/phi_host.rs) reduces its remaining dot product against Y in nine quadratic rounds. Six Frobenius interval reductions then shrink 320 conjugate terms to five. The [host derivation](phi-reduction.md) and [EVM compiler](../../dreggference/scripts/row_phi.py) use the actual address permutation and GF320 basis. Sixteen thousand dense weights never cross the wire. The earlier direct scalar already avoided transmitting them. The new saving is the cost of computing the binary linear map and applying it to every nonzero coordinate. The isolated basis and project pair cost 20.46M. The corresponding new combined step in a funded run cost 8.97M including 5,800 bytes of advice.

To fit the last call, the prover also supplies the final claim and its 24 coordinates early, using 1,000 more bytes. The third transaction computes the five terms at this point with the original 14 authenticated word coordinates. It stores the hash of the full endpoint in the continuation. The fourth independently reconstructs this point from all the earlier messages and challenges and checks the hash. The endpoint cannot choose a new input to the original transcript. This lets the scalar and opening use one copy of Y in that last transaction. A changed endpoint, altered first column message, H answer, first and final line messages, tree and quotient were each refused. The ordinary two-call split remains available.

[PhiInterval](../../dreggference/lean/Dreggference/Evm/PhiInterval.lean) proves the six-interval bound in the actual field for a false incoming sum and adaptive prover. [RowError](../../dreggference/lean/Dreggference/Evm/RowError.lean) accounts for 260 exceptional challenge values in aggregate over the added solo checks under its local hypotheses. The [analysis](row-reduction-budget.md) separates these claims from the original dense-to-sparse identity, complete emitted implementation, native protocol and quantum random oracle accounting. The added challenges have 256 bits, including on the stronger input control.

## What can be shared across proofs

Two wallets exchanged 100 wei for 250 local token units. Each supplied a normal independent proof and could leave before aggregation. In the [stream test](../../dreggference/scripts/row_stream.py) a fresh process appends a proof to the preceding public state. It carries 289 live coordinates, a projection challenge, a projected scalar, count and history in 11,680 bytes. The verifier binds 23 public map answers before drawing their projection challenge. Placing higher-degree outputs first bounds the projected polynomial degree by 45 in the original compiler. The new word compiler lowers that syntactic bound to 39. Each merge then needs 38 quotient elements instead of 44. One final evaluation checks the virtual point, including its six-layer reduction.

Every child tail is still due. The chain authenticates its bytes, stores their hash and releases them in reverse order after the shared decision. A relay needs the public tails and receipt history. The carry alone cannot reconstruct a missing tail. Each leg must pass its own residual, scalar and opening. Only the final live pair transaction consumes both legs atomically. Expiry and a competing spend were exercised on separate local branches. The same router supports standalone exits without the original partner.

| Local action | Original | Shared, four-call exits | Transactions after |
|---|---:|---:|---:|
| Trade through vault | 203,330,266 | 106,241,242 | 11 |
| Plus both reopened proceeds | 406,562,675 | 224,244,019 | 19 |
| Plus both change exits | 609,773,256 | 342,223,685 | 27 |

Both reserves ended empty. The shared route changes the verification argument. There is no shared private mask, synchronized row challenge or cooperative signing requirement.

A [different arithmetic experiment](../../dreggference/scripts/binary_wrap.py) found that 571 of 578 bank weights would coincide if all prefix challenges coincided. The seven variable indices are 55, 194, 246, 298, 350, 402 and 454. Synthetic groups of 2, 4 and 8 check the corrections. Ordinary independent proofs do not share those coins. This exercise supplies no new commitment, hiding theorem, batch proof or settlement.

Related measurements cover [public-map folding](incremental-fold-research.md), [proof repository joins](incremental-math-sharing.md), [inference](incremental-inference-sharing.md) and [joint openings](shared-openings.md). The [paid dispute experiment](dispute-market.md) is a different trust model and excluded from every gas target above.

## Reproduce

Use the [local setup](joined-row.md), captured browser exports and a matching warm Rust library. Set ROW_TEST_BINARY to the warm row exporter when available. The commands run serially. The byte-table and tower helpers emit only into the chosen temporary directory.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2
work=$(mktemp -d)
lib=target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib
python3 -B dreggference/scripts/row_tower.py --emit "$work/tower.bin"
python3 -B dreggference/scripts/opening_gas.py /tmp/dww-row-{transfer,withdraw,standard} --emit "$work/opening"
base=(--reduce --tower "$work/tower.bin" --byte-dir "$work/opening" --resident)
extras=(--phi --join --rlib "$lib")
driver=dreggference/scripts/check_row_sharing.py
python3 -B "$driver" direct "${base[@]}"
python3 -B "$driver" layers "${base[@]}" "${extras[@]}" | tee "$work/transfer.log"
python3 -B "$driver" layers "${base[@]}" "${extras[@]}" --standard128
python3 -B "$driver" stream "${base[@]}" "${extras[@]}" --rfq
python3 -B dreggference/scripts/spend_price.py "$work/transfer.log"
python3 -B dreggference/scripts/workshop_costs.py --json
```

The library hash is the local example. Use the matching row-lab artifact on another build. Pass `--target 25000000`, `--target 8000000` or `--target 2000000` to spend_price.py to require **both** solo spends to pass individually. It rejects conditional-service logs and does not score an isolated stage or a pair average. None of those targets passes on the present receipts.
