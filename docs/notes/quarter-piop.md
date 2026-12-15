# Quarter transcript after the polynomial terminal

The [Foundry harness](../../dreggference/evm/test/QuarterQueries.t.sol) continues the native depth-16 Standard128 JSPQ fixture from the 25 post-terminal duplex words. It uses the Lean-emitted Zku1SemVmVerifier for Keccak-p[1600,12] and field multiplication. The Solidity lives entirely in tests.

| Internal check | Gas on the 93,656-byte Rust proof |
| --- | ---: |
| [Grinding, queries and wire comparisons](../../dreggference/evm/test/QuarterQueries.sol) | 815,606 |
| [First five pivot columns, all 58 leaves](../../dreggference/evm/test/QuarterPivots.sol) | 80,417,607 |

These numbers exclude calldata, external harness decoding, generating the terminal answers, evaluating the actual folds and checking Merkle paths. Run from the repository root with the existing binary fixtures.

```sh
cd dreggference/evm
forge test --offline --match-path test/QuarterQueries.t.sol -vv
```

All three tests passed. The test reads the Rust terminal results for this isolation measurement. It checks rejection on changes to the state, nonce, tree indices, root, siblings, retained symbols and framing. Zeroing the first three fold challenge pairs makes the first five columns dependent and fails the pivot check.

## What is bound

The [duplex](../../dsig-v2/crates/dsig-field/src/duplex.rs) discards the unread squeeze words, absorbs the little-endian nonce, pads and permutes. Word zero must have 18 zero low bits. The next 58 words supply 17 low bits each, with an empty padded permutation at every rate boundary. The sorted distinct set must equal the expanded tree indices. The check compares the 48-byte commitment root, each retained 472-byte suffix and all sibling digests to the proof. It also pins the single-stage counts, no extension fibers and no canopies.

The [native codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs) omits the first five independent columns. The separate rank check proves that columns 0 through 4 suffice for each queried leaf. A unit symbol at normalized coordinate x contributes a factor of 1 + x + α + βy in characteristic two, since the low index bit in x selects the branch. The next coordinate is y = (x² + x) / a using the next leading normalization factor a. After three folds those five paths coincide, so the last three factors need only be nonzero. Elimination over GF(2⁶⁴) checks the five remaining vectors. Together with the exact fold equation this uniquely fixes the five omitted words. Valid proofs requiring later pivots are rejected by this limited harness. A general decoder must follow Rust's pivot search.

## Remaining obligations

A composed check must use the same expanded tree and terminal answers throughout. It must authenticate each expanded leaf by the native tree verifier, verify the actual six folds against evaluation of the 257 coefficients, and feed the terminal the native proof bytes at [25952,37864). Supplying the first 240 terminal bytes from a fixture still leaves the initial claim and transcript unauthenticated.

The [outer verifier](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs) must bind the public statement, descriptor, layout and commitment, verify the hidden row, wiring and Keccak arguments and their mask claims, and replay the uniform batch and lane evaluation checks. The [PCS verifier](../../dsig-v2/crates/dsig-binfield/src/pcs.rs) must derive the initial state and sigma from those claims and enforce the terminal scalar identity with the actual Frobenius-weighted evaluation. The post-terminal harness alone has no authority to accept a payment. Deployment would require a Lean implementation and a substantially cheaper verification route.
