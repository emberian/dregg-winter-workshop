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

The upgrade authority initialized the protocol with the deployed column court. Three operators each bonded 50,000 DREGG. The user escrowed 1 DREGG, waited for the future beacon and established a private custody session with the assigned committee. The public worker multiplied two masked rows by the registered 5120 × 128 weight table. The owner consumed a private precomputed hint and recovered 256 values. The script compared every value with an independent signed-i40 × PTQ1 calculation. All three members recomputed the masked output, verified the retirement certificate and signed the same response digest.

The user challenged the agreed episode. Each custodian could post its authenticated constituent. The owner also relayed the 1,072-byte certificate. In the measured run, the relay used four transactions. The program finalized one transition and returned the allocated buffer rent. The final job reported `Settled` and `erasure_resolved = 1`. With zero creator royalty, the worker received 0.85 DREGG, the committee received 0.15 DREGG in total, and the treasury received zero. The script checks all five token balances and the terminal job flags.

The auction and fraud court each have a separate compiled-SBF suite. The SDK's `consumes_matching_column_court_verdict_once` test runs the court and bond program together and asserts that only the first matching fraud verdict transfers a bounty.

The browser fixture is the byte-identical certificate from all three custodian journals in that run. Its SHA-256 is `b17736bf833168a1a44a350bd81494715711216f3abdf176c1897bff047a1232`. [Receipt bytes](fixtures/erasure-receipt.bin)

The final local rebuild produced the following executable images.

| Program | Bytes | SHA-256 |
| --- | ---: | --- |
| `dreggference_batch_sumcheck.so` | 290,688 | `1d9d003e0c284ac4de09c130a525999ec6bc977ff30fd72a5067c213c8ea8893` |
| `dreggference_program.so` | 524,096 | `da2e8a783a531858467f4a58cae0f86a27ea7e52cccda9c1c052a7f0ef2113cb` |
| `dreggference_darkfba.so` | 22,000 | `ea27d645f1d7afae93daba444e0a34f3a61b4decfdc7ba56493ecb9cfdf1c2ea` |
| `dreggference_col_dispute.so` | 34,952 | `b3cff58c40d385eddbd0577f66609cbf8b4aef4cb87d4cf57d7200661bb037f6` |
