# Quarter binary PCS terminal check

Run from `dreggference/evm` with the generated Rust fixtures and Lean runtimes.
For a fresh checkout, follow the [EVM build instructions](../../dreggference/evm/README.md)
for `emit-dreggfi-evm` and `JSP2_FIXTURES` (`evm_joinsplit::tests::quarter_opening`).

```sh
forge test --offline --use 0.8.30 --match-path test/QuarterTerminal.t.sol -vv
```

The positive case used 137,235,086 execution gas between the two gas samples
on Foundry 1.7.1 with the repository's Cancun profile. This covers the two
runtime calls and all fold and point arithmetic. Fixture reads, deployment,
transaction calldata and earlier proof stages are outside the samples.

At a per-transaction budget of 2²⁴ gas, preserving this execution cost
would take at least nine transactions even with free framing. This
arithmetic lower bound assumes arbitrary splits. No such split, authenticated
continuation or maximum segment cost was demonstrated here. Check the
bound with `python3 -B scripts/check-evidence-costs.py` from the root.

`QuarterTerminal.check(segment, tree)` takes the first 12,152 bytes of
`binpcs/jsp2.bin` and the expanded `jsp2-tree.bin` opening. It returns the
135 terminal words for subsequent checks. It never reads Rust's appended
expected outputs. The Forge harness installs `BinPcsTerminal.bin` at 0xB1C5
and `Jsp2Tree.bin` at 0xB170.

1. The Lean terminal replays the six fold rounds, absorbs the final polynomial,
   runs eight tail rounds and evaluates the low multilinear polynomial.
2. The Lean tree verifier checks the original 48-byte root and merged paths
   using the native Keccak-p[1600,12] digest.
3. Solidity reads the same authenticated indices and leaves. It reconstructs
   the normalized affine rows from the binary polynomial basis, including the
   coset offset. Each of the 58 leaves undergoes 63 pair folds using the
   terminal's six challenge pairs. Each result must agree in all five limbs
   with direct evaluation of the 256 low coefficients plus the degree-256
   term at that query. This needs no quotient hint or extra random challenge.

The field operations use the wire basis throughout. A scalar multiplies two
64-bit limbs placed 128 bits apart. Splitting both operands by exponent modulo
five bounds each integer column to 13 summands per partial product. Extracting
the parity bits before field reduction gives the two carryless products.
The same operation scales the fold weights and evaluates the final polynomial.

The negative tests isolate a changed authenticated byte, the highest bit of
the final coefficient, the last beta limb and the last symbol in leaf 58.
The latter two call the arithmetic separately so that a tree failure cannot
mask an omitted fold.

## Scope

The standalone harness trusts the initial duplex state and sigma and takes
the commitment and query set from the expanded tree. The enclosing verifier
must bind these to the statement and wire proof, validate grinding, derive
queries, check the reduced opening encoding, and check the final sumcheck
claim against the low MLE times the weight evaluation. The surrounding PIOP
and settlement checks are separate. In particular, this test cannot establish
acceptance of an arbitrary JoinSplit.
