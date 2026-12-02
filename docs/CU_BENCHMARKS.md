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
| `SETTLE_FROM_BATCH_SUMCHECK` (`op = 27`, paid `$DREGG` 85/15/0 + auto-compound) | LiteSVM | 60,440 |
| `VERIFY_ZCLB_DIAGNOSTIC` (`op = 11`, zero-escrow standalone `ZCLB`) | LiteSVM | 7,118 |
| `FREEZE_BONDED_FBA_BATCH` (`op = 28`, CPI -> `darkfba op 0`, 3 bonds locked) | LiteSVM | 42,357 |
| `dreggference-darkfba` `opcode 5` (256 orders + active `$DREGG` registry check) | LiteSVM | 31,060 |
| `SETTLE_BONDED_FBA_BATCH` (`op = 29`, 85/15 fee split + release 3 bond locks) | LiteSVM | 20,983 |
| `SLASH_BONDED_FBA_TIMEOUT` (`op = 30`, 50/50 slash 3 bonds + fee refund) | LiteSVM | 76,293 |
| Unified zero-copy `ZCLB` R1 (31 steps, `0 B` heap) | LiteSVM | 726,661 peak / 13,715,741 total |
| Verify full erasure receipt, in-SBF signature path | LiteSVM | 398,693 |
| Rank-128 inadmissible PTQ1 block (`H_128`) and slash | LiteSVM | 985,835 |
| Single-column PTJ1 cell dispute (honest / forged) | LiteSVM | 133,573 / 133,576 |

Eliminating the legacy heap `OuterLabVerifyState` (`OLVS`) twin and `spl-token-2022-interface` cut `dreggference_program.so` from `524,096 B` to `322,656 B`, while moving R1 verification onto the canonical zero-copy `ZCLB` verifier reduced R1 total compute from `20,767,106 CU` (peak `893,611 CU`) to `13,715,741 CU` (peak `726,661 CU`) with `0 B` heap.

Reproduce the core measurements after building the programs with `cargo test -p dreggference-sdk --test svm_e2e -- --nocapture`. The local validator and standalone auction and court instructions have their own measurement guides. [Validator smoke](VALIDATOR_SMOKE.md) · [Auction and court benchmarks](DARKFBA_AND_DISPUTE_CU.md)
