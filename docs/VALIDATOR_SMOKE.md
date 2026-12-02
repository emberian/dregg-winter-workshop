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

The upgrade authority initialized the protocol with the deployed column court. Three operators each bonded 50,000 DREGG. The user escrowed 1 DREGG, waited for the future beacon and established a private custody session with the assigned committee. The public worker multiplied two masked rows by the registered 5120 × 128 weight table. The owner recovered 256 values. All three members recomputed the masked output, verified the retirement certificate and signed the same response digest.

The user challenged the agreed episode. Each custodian could post its authenticated constituent. The owner also relayed the 1,072-byte certificate. In the measured run, the relay used four transactions. The program finalized one transition and returned the allocated buffer rent. The final job reported `Settled` and `erasure_resolved = 1`. With zero creator royalty, the worker received 0.85 DREGG, the committee received 0.15 DREGG in total, and the treasury received zero. The script checks all five token balances and the terminal job flags.

The auction and fraud court each have a separate compiled-SBF suite. The SDK's `consumes_matching_column_court_verdict_once` test runs the court and bond program together and asserts that only the first matching fraud verdict transfers a bounty.

The browser fixture is the byte-identical certificate from all three custodian journals in that run. Its SHA-256 is `36b72a961218f4220af5cc6ba1c4afe1a032681d485e0eb15cd1d6002446d7a1`. [Receipt bytes](fixtures/erasure-receipt.bin)

The final local rebuild produced the following executable images.

| Program | Bytes | SHA-256 |
| --- | ---: | --- |
| `dreggference_batch_sumcheck.so` | 286,912 | `0363185e4ea51732495df9d4c065208c39ce93bccd1ee0ab6be2b546f36df625` |
| `dreggference_program.so` | 568,952 | `4a00f705ed1bdaa71c8575d0965e0814069fb5b8b42b2f8125ad7a5b8679f325` |
| `dreggference_darkfba.so` | 22,000 | `ea27d645f1d7afae93daba444e0a34f3a61b4decfdc7ba56493ecb9cfdf1c2ea` |
| `dreggference_col_dispute.so` | 34,952 | `b3cff58c40d385eddbd0577f66609cbf8b4aef4cb87d4cf57d7200661bb037f6` |
