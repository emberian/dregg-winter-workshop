# What the December 15 optimization pass changed

The unchanged Quarter expanded replay now costs **131,744,879 gas**. Its earlier transcript is pinned and the final claim still needs checking. There is no complete EVM payment measurement here. The two most promising isolated controls change different pieces of the protocol, so subtracting their gas from this replay would mix incompatible fixtures.

## Where software hashing remains

The vault uses the EVM Keccak opcode for its four-child tree. The original JSP2 opening and its transcript use a different permutation schedule. Reproducing those roots still takes software rounds. The Lean emitter now reuses rotations and scratch space in that implementation.

| Measured execution | Earlier gas | Current gas |
| --- | ---: | ---: |
| Original scalar tree | 32,385,074 | 25,468,274 |
| Polynomial terminal | 6,573,453 | 5,787,453 |
| Terminal, tree and folded evaluations | 137,235,086 | 129,532,286 |
| Expanded Quarter replay | 139,479,119 | 131,744,879 |
| Canonical replay with pivot selection | 220,366,372 | 212,632,132 |

The faster scalar runtime costs 1,082 additional bytes. Four parallel permutations still cost 9,025,306 gas. The SWAR test now pins the threefold ceiling to the original 32,385,074 gas reference and also requires beating the current scalar runtime. The current relative speedup is 2.82×.

[Lean Keccak400](../../dreggference/lean/Dreggference/Evm/Jsp2Keccak400.lean) costs **374,728 gas** for 58 leaves, 591 siblings and 648 parents. The 1,222-byte runtime matches a Rust control using two domain-separated KECCAK256 calls, with 32 + 18 output bytes. The 61,184-byte fixture extends the original sibling strings synthetically. Root and indices are supplied. Integrating requires a new prover tree, transcript binding and an assurance argument for the new construction. Digest width alone establishes no tier.

## Reusing the same 32 weights on 56 leaves

The [Four Russians instrument](../../dreggference/scripts/row_four_russians.py) uses the same seed, input rows and mathematical weights as the [tower control](../../dreggference/scripts/row_fold_cost.py). It transposes every four little-endian words into 64 row masks. In descending bit order it multiplies the running sum by X in five independent lanes, then XORs the subset sums selected by the masks. The reduction feedback is 0x1b. The reference computes every answer independently in the tower and maps it back to the wire basis. The test flips the final high bit and checks that the answer changes.

| Representation | Setup and contraction gas including comparisons |
| --- | ---: |
| Spaced tower with input conversion | 3,526,293 |
| Four-row subsets, 8 KiB | 2,571,121 |
| Eight-row subsets, 64 KiB | 2,507,431 |

The wide version saves only 63,690 over the small table. Both controls start with prepared weights in their own representation. They return wire results, while the tower control returns spaced results. Charge downstream conversion of the 280 result words if the quotient consumer still needs spaced values. The instruments generate temporary Solidity tests. Production emission remains in Lean. These timings apply to the row projection with fixed weights. Quarter changes weights along a fiber.

## Other paths

* Native row authentication hashes directly from the encoded rows. In 11 alternating focused runs with two threads including startup, median time went from 101.39 to 90.95 ms and peak RSS from 162.73 to 98.41 MiB. Three complete row proofs measured 87,248, 86,768 and 86,480 bytes, median 173.10 ms. The matching standard Quarter median was 94,376 bytes.
* The Solana transcript uses radix sorting. Everyday80 query work fell from 793,694 to 748,185 CU and B1 from 8,338,938 to 8,293,429 CU. Uploads and cranks stayed at 33 and 8. The maximum of three Standard128 weight/query substeps fell from 1,071,044 to 941,716 CU. Program size grew 560 bytes. Existing lattice stack warnings remain.
* The browser benchmark defaults to Standard128 and distinguishes dummy inputs from funded spends. The WASM smoke test measured 93,608 bytes for the two-note Quarter fixture.
* The VM shares the verified 645,622-byte Bushel circuit, skips host copies on arithmetic-only blocks, reuses proof digests and halves repeated matrix serializations per unique registered region. Eight scoped tests passed. Timing remains open.

## Reproduction

From the repository root, using a warm Lean build and local Foundry 0.8.30, regenerate the controls and run the relevant tests.

```sh
(cd dreggference/lean && lake build Dreggference.Evm.EmitMain && lake env lean --run Dreggference/Evm/EmitMain.lean --only Jsp2Keccak400)
JSP2_FIXTURES="$PWD/dreggference/evm/test/fixtures" DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features evm-fixtures --lib -- evm_joinsplit::tests::quarter_opening evm_joinsplit::tests::quarter_profiles --include-ignored
(cd dreggference/evm && forge test --offline --use 0.8.30 --match-path 'test/{Jsp2*,Quarter*,BinPcsTerminal,Zku1SemVmVerifier,WhirKeccakEvmBench}.t.sol' -vv)
python3 -B dreggference/scripts/row_fold_cost.py
python3 -B dreggference/scripts/row_four_russians.py
python3 -B docs/notes/subcube_rank.py
```

The Forge suite also needs the existing [runtime and fixture setup](../../dreggference/evm/README.md). The coordinated run passed 53 tests across 13 suites.
