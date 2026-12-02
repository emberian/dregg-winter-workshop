# Local validator smoke test

Run `./scripts/localnet_validator_smoke.sh` with Solana, SPL Token, Cargo and cargo-build-sbf on PATH. The script builds all four SBF binaries, starts a loopback validator, deploys each binary, and runs the escrow workflow with three independent custodian daemons and one masked PTQ1 worker. It records the child processes in PID files and stops them on exit.

To choose a port and retain the run's logs and ledger in a known location:

```bash
run_dir=$(mktemp -d)
./scripts/localnet_validator_smoke.sh --rpc-port 18897 \
    --ledger "$run_dir/ledger" --work-dir "$run_dir/work" \
    --pid-file "$run_dir/validator.pid"
```

## Observed workflow

The upgrade authority initialized the protocol (`DRGCONF3`, `262 B`) pinning all three deployed companion programs (`dreggference-col-dispute`, `dreggference-batch-sumcheck`, and `dreggference-darkfba`). Three operators each bonded 50,000 DREGG. Before launching the daemons, the script precomputed reusable zero-weight Freivalds custodian probes (`CPV1`, `TAU = 17`) and a reusable thin-client owner hint (`TCH1`, `U = S W`). The user escrowed 1 DREGG, waited for the future beacon, and established a private custody session with the assigned committee. Only the public worker loaded the registered 5120 × 128 weight table to compute the masked matmul. The owner unmasked all 256 exact integer cells using its `TCH1` hint with `0 B` weights online, and the script compared every value against an independent signed-i40 × PTQ1 calculation. All three custodians verified the published output with `0 B` weights online via `TAU = 17` Freivalds right-projection probes (`< 2^-133` soundness), verified the retirement certificate, and signed the same response digest.

The user challenged the agreed episode. Each custodian could post its authenticated constituent. The owner also relayed the 1,072-byte certificate. In the measured run, the relay used four transactions (`challenge-erasure` `22,399 CU`). The program finalized one transition and returned the allocated buffer rent. Settlement (`settle-job`, `58,863 CU`) marked the final job `Settled` with `erasure_resolved = 1`. With zero creator royalty, the worker received 0.85 DREGG, the committee received 0.15 DREGG in total, and the treasury received zero. The script checks all five token balances and the terminal job flags.

The auction and fraud court each have a separate compiled-SBF suite. The SDK's `svm_e2e` suite runs all four compiled SBF binaries together, covering paid `BPS2 + ZCLB` atomic settlement (`SETTLE_FROM_BATCH_SUMCHECK`), bonded Dark FBA (`FREEZE_BONDED_FBA_BATCH` CPI -> `darkfba opcode 5` -> `SETTLE_BONDED_FBA_BATCH` / `SLASH_BONDED_FBA_TIMEOUT`), and single-consumption column-court fraud verdicts (`consumes_matching_column_court_verdict_once`).

The browser fixture is the byte-identical certificate from all three custodian journals in that run. Its SHA-256 is `b17736bf833168a1a44a350bd81494715711216f3abdf176c1897bff047a1232`. [Receipt bytes](fixtures/erasure-receipt.bin)

The final local rebuild (all 4 programs unified on `pinocchio 0.12.0` and zero-alloc `dreggference-wire`) produced the following executable images.

| Program | Bytes | SHA-256 |
| --- | ---: | --- |
| `dreggference_batch_sumcheck.so` | 293,760 | `8eb76e3f42fefabf753dce142b8395ebb9c3f534635e7493fdb072d1bc386052` |
| `dreggference_program.so` | 339,728 | `0f57442dc12efbd8f33f65d4a8f80669d97212e3f90a9ea93b1395d7f53fcbdd` |
| `dreggference_darkfba.so` | 27,720 | `baf666739a7868909300e2375b809b9f62218cb4e597fc452c687e235d66be15` |
| `dreggference_col_dispute.so` | 34,952 | `b3cff58c40d385eddbd0577f66609cbf8b4aef4cb87d4cf57d7200661bb037f6` |
