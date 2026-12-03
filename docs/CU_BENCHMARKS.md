# Solana SBF compute units

All four SBF programs build on `pinocchio 0.12.0` sharing zero-alloc `dreggference-wire`. PDA derivation costs vary slightly with generated account addresses; budget instructions and token CPIs are included where the transaction uses them.

## Current unified SBF measurements

| Workflow | Environment | CU |
| --- | --- | ---: |
| Initialize configuration (`DRGCONF3`, 4 pinned programs) and registry | Local validator | 13,806 |
| Register model | Local validator | 6,591 |
| Bond operator, initialize Token-2022 vault | Local validator, three operators | 22,114–25,145 |
| Submit SPL escrow and freeze registry | Local validator | 23,991 |
| Open erasure challenge on three bonds | Local validator | 22,399 |
| Settle DREGG escrow after erasure (0 B owner/custodian weights) | Local validator | 58,863 |
| `ZeroCustodian` `SUBMIT_PROMPT` (`op = 6`, 0 committee snapshot) | LiteSVM | 15,838 |
| `ZeroCustodian` `POST_RESPONSE` (`op = 8`, 1 signer, 0 Ed25519 precompile) | LiteSVM | 23,130 |
| `ZeroCustodian` `SETTLE_JOB` (`op = 12`, SOL `85/15` or `$DREGG` `100/0`) | LiteSVM | 31,860 |
| `ZeroCustodian` `SLASH_FROM_COL_DISPUTE` (`op = 25`, 50/50 single-worker `$DREGG` slash) | LiteSVM | 40,828 |
| `SETTLE_FROM_BATCH_SUMCHECK` (`op = 27`, succinct `WOPN` v3, paid `$DREGG` 85/15/0 + auto-compound) | LiteSVM | 60,440 |
| `VERIFY_ZCLB_DIAGNOSTIC` (`op = 11`, zero-escrow standalone `ZCLB`) | LiteSVM | 7,118 |
| `FREEZE_BONDED_FBA_BATCH` (`op = 28`, 3-of-3 Ed25519 consent + CPI -> `darkfba op 6`, 3 bonds locked) | LiteSVM | 75,693 |
| `dreggference-darkfba` `opcode 2` (256 orders, unbonded `77 B`, `1,014 B` signed tx) | LiteSVM | 30,322 |
| `dreggference-darkfba` `opcode 5` (256 orders, bonded `142 B` + pinned `$DREGG` registry check) | LiteSVM | 31,091 |
| `SETTLE_BONDED_FBA_BATCH` (`op = 29`, 85/15 fee split + release 3 bond locks) | LiteSVM | 24,011 |
| `SLASH_BONDED_FBA_TIMEOUT` (`op = 30`, 50/50 slash 3 bonds + fee refund) | LiteSVM | 97,314 |
| Unified zero-copy `ZCLB` R1 (`8,786 B`, `CHAL71_OP2_CEIL = 113`, 30 steps, `0 B` heap) | LiteSVM | 726,646 peak / 14,454,485 total |
| Verify full erasure receipt, in-SBF signature path | LiteSVM | 398,693 |
| Rank-128 inadmissible PTQ1 block (`H_128`) and model deactivation | LiteSVM | 985,835 |
| Single-column PTJ1 cell dispute (honest / forged) | LiteSVM | 133,573 / 133,576 |
| `OPEN_CHANNEL` (`op = 31`) | LiteSVM | 19,263–29,763 |
| Settle 10,000 channel prompts and close (`op = 32`, SOL, 2 precompile signatures) | LiteSVM | 23,146–35,146 |
| `DISPUTE_CHANNEL_PROJECTION` (`op = 35`, `PTJ1` CPI) | LiteSVM | 18,622–32,063 |
| `SLASH_FROM_CHANNEL_DISPUTE` (`op = 36`) | LiteSVM | 33,708–36,708 |
| PTJ1 resolve, `K = 6144` | LiteSVM | 157,541 |

[Channel measurements](CHANNELS.md#measured-litesvm-compiled-sbf) cover the other channel instructions.

Eliminating the legacy heap `OuterLabVerifyState` (`OLVS`) twin and `spl-token-2022-interface` keeps `dreggference_program.so` compact (`390,712 B` including inference channels, Zero-Custodian direct mode and hardened committee-consented FBA hooks), while moving R1 verification onto the canonical zero-copy `ZCLB` verifier (`CHAL71_OP2_CEIL = 113`) runs in `30` steps (`726,646 CU` peak / `14,454,485 CU` total, `0 B` heap).

Reproduce the core measurements after building the programs with `cargo test -p dreggference-sdk --test svm_e2e -- --nocapture`. The local validator and standalone auction and court instructions have their own measurement guides. [Validator smoke](VALIDATOR_SMOKE.md) · [Auction and court benchmarks](DARKFBA_AND_DISPUTE_CU.md)
