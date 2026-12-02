# Dense batched PTQ1 sumcheck

The standalone SBF program verifies a batch of dense matrix products against a static Ring71 weight commitment. The two integration tests below generate the weights, inputs, outputs and wrap quotients, verify all three IO matrices, and finish the opening for that same weight table on LiteSVM. Each finishes by reclaiming the temporary accounts’ rent.

| Weight table (projections × inner dimension × output columns) | User rows | Weights | Ring elements | Sumcheck proof | IO upload | Weight opening | Opening state | Opening steps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 × 32 × 32 | 4 | 4,096 | 59 | 1,208 B | 12,288 B | 18,957 B | 171,888 B | 98 |
| 4 × 128 × 128 | 1 | 65,536 | 937 | 1,528 B | 12,288 B | 162,696 B | 779,488 B | 1,141 |

## What the verifier checks

For each projection and user row the statement is the integer equality `B W = Y + Q5 Z`. The field sumcheck evaluates the multilinear extensions of these tables. The staged IO instruction checks the committed roots, the transcript evaluations, and the integer encoding of every entry. The modulus is fixed to `Q5`. Inputs use centered representatives with magnitude at most `floor(Q5/2)`. Outputs satisfy `0 ≤ Y < Q5`. The signed quotients satisfy `|Z| ≤ Z_MAX`, where `Q5 × Z_MAX + Q5 < p61/2`.

The publisher authenticates the static commitment and dimensions. The **v3 succinct commitment** (`dreggference/static-w-commit/v3`, `OFF_TRANSCRIPT_VERSION = 3`) commits ONLY to `(crs_seed, plan, t0_bytes)` — **zero plaintext weights (`weights_le`) are ever uploaded or scanned on-chain**. The verifier streams `eq(r_pt)` directly into `lane_0` and verifies the Ring71/OuterLab (`CHAL71_OP2_CEIL = 113`) Ajtai opening against the static commitment root (`ModelRecord.batch_sumcheck_weight_root`), supporting zero-padded inner dimensions such as real Bonsai `K = 5120 -> 8192` (`checked_next_power_of_two()`). Together with the input bound and `K ≤ 2^14`, this places both sides inside the centered field interval. `dreggference-batch-sumcheck` imports all Ring71, Keccak, and OuterLab account layout primitives directly from zero-alloc `dreggference-wire` (`default-features = false`) on `pinocchio 0.12.0` (`0 B` heap).

## Atomic paid settlement inside `dreggference-program`

`dreggference-program` pins `batch_sumcheck_program_id` inside `ProtocolConfig` (`DRGCONF3`) and consumes verified `BPS2 + ZCLB` accounts directly:

- **Paid `EagerPqVfhe` settlement (`SETTLE_FROM_BATCH_SUMCHECK`, `op = 27`, `60,440 CU`)**: Requires `job.mode == EagerPqVfhe`, `prompt_is_cid == 1`, `BPS2` + `ZCLB` owned by `cfg.batch_sumcheck_program_id`, `BPS2.verified == 1`, `BPS2.io_verified == 1`, `BPS2.io_range_ver == 1`, `ZCLB.phase == 10` (`PHASE_VERIFIED`), `ZCLB.static_open_ver == 3` (`OFF_TRANSCRIPT_VERSION`), exact `(w_eval, r_pt)` chaining between `BPS2` and `ZCLB`, and exact binding of `(weight_comm, b_root, y_root, dim_m, dim_k, dim_n)` to `(model.batch_sumcheck_weight_root, job.prompt_hash, response_root, model.rows, model.inner.next_power_of_two(), model.cols)`. On success, it atomically marks `vfhe_verified = 1`, settles the job, and distributes `$DREGG` / SPL / SOL escrow (including opt-in custodian auto-compound) with zero challenge-window wait.
- **Zero-escrow standalone diagnostic (`VERIFY_ZCLB_DIAGNOSTIC`, `op = 11`, `7,118 CU`)**: Consumes a standalone verified `ZCLB` account (`r1` `8,786 B` or full `r2` `50,020 B` `n0 = 900`, `ZCLB.phase == 10`, `static_open_ver == 0`, `0 B` heap) for an inline diagnostic `EagerPqVfhe` job (`prompt_is_cid == 0`, `escrow_amount == 0`), replacing the removed legacy heap-bound `r1`-only `OuterLabVerifyState` twin.

## Transaction sequence

1. Create program-owned buffer and state accounts using fresh keypairs. Each target keypair and the authority sign initialization. Use contiguous, nonempty chunks. An allocated, uninitialized account can reclaim rent with its own signature. A frozen upload carries the digest of its completed payload.
2. Verify the sumcheck into a fresh 3,064-byte sumcheck state (discriminator `BPS2`, `S_3 ⊂ Ext5` challenges with `|S_3| = p61^3 > 2^182`). Upload and verify the entire dense IO payload. Both verification flags and the range-check version must be present before starting the opening.
3. Initialize the succinct weight opening (`WOPN` v3, zero plaintext weight bytes) using `ModelRecord.batch_sumcheck_weight_root`, challenge point and evaluation from that same `BPS2` state. Step the verifier until the `ZCLB` state reaches `PHASE_VERIFIED = 10` with static-opening version `3` at offset `703`. The authority can close the temporary accounts.

The IO check runs in a single transaction and the opening state must fit in a Solana account. The table reports the complete paths exercised within those limits. The separate standalone OuterLab fixtures exercise the folding verifier.

```sh
cargo-build-sbf --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml --sbf-out-dir "$PWD/target/deploy"
cargo test --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml --test svm_batch_sumcheck -- --nocapture
```
