# Dense batched PTQ1 sumcheck

The standalone SBF program verifies a batch of dense matrix products against a static Ring71 weight commitment. The two integration tests below generate the weights, inputs, outputs and wrap quotients, verify all three IO matrices, and finish the opening for that same weight table on LiteSVM. Each finishes by reclaiming the temporary accounts’ rent.

| Weight table (projections × inner dimension × output columns) | User rows | Weights | Ring elements | Sumcheck proof | IO upload | Weight opening | Opening state | Opening steps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 × 32 × 32 | 4 | 4,096 | 59 | 1,208 B | 12,288 B | 10,793 B | 171,888 B | 98 |
| 4 × 128 × 128 | 1 | 65,536 | 937 | 1,528 B | 12,288 B | 31,612 B | 779,488 B | 1,141 |

## What the verifier checks

For each projection and user row the statement is the integer equality `B W = Y + Q5 Z`. The field sumcheck evaluates the multilinear extensions of these tables. The staged IO instruction checks the committed roots, the transcript evaluations, and the integer encoding of every entry. The modulus is fixed to `Q5`. Inputs use centered representatives with magnitude at most `floor(Q5/2)`. Outputs satisfy `0 ≤ Y < Q5`. The signed quotients satisfy `|Z| ≤ Z_MAX`, where `Q5 × Z_MAX + Q5 < p61/2`.

The model publisher must authenticate the static commitment and its dimensions and establish that every weight has magnitude at most 128. The supplied PTQ1 commitment constructor enforces that bound. Together with the input bound and `K ≤ 2^14`, this places both sides inside the centered field interval. A caller interpreting a proof as a result for a registered model must compare the public commitment and IO roots with its expected roots. This program runs independently of job escrow.

## Transaction sequence

1. Create program-owned buffer and state accounts using fresh keypairs. Each target keypair and the authority sign initialization. A frozen upload carries the digest of its completed payload.
2. Verify the sumcheck into a fresh 3,064-byte sumcheck state (discriminator `BPS2`). Legacy `BPSC` states are closeable. Upload and verify the entire dense IO payload. Both verification flags and the range-check version must be present before starting the opening.
3. Initialize the weight opening using the weight commitment, challenge point and evaluation from that same state. Step the verifier until the ZCLB state reaches its verified phase with transcript version 1 at offset 703. The authority can close the temporary accounts.

The IO check runs in a single transaction and the opening state must fit in a Solana account. The table reports the complete paths exercised within those limits. The separate standalone OuterLab fixtures exercise the folding verifier.

```sh
cargo-build-sbf --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml --sbf-out-dir "$PWD/target/deploy"
cargo test --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml --test svm_batch_sumcheck -- --nocapture
```
