# Solana SBF compute units

The historical table uses the SBF build at `0e87c8a`. PDA derivation costs vary with generated account addresses. The budget instruction and token CPIs are included where the corresponding transaction uses them.

| Workflow | Environment | CU |
| --- | --- | ---: |
| Initialize configuration and registry | Local validator | 12,145 |
| Register model | Local validator | 8,078 |
| Bond operator, initialize Token-2022 vault | Local validator, three operators | 22,051–26,582 |
| Submit SPL escrow and freeze registry | Local validator | 25,561 |
| Open erasure challenge on three bonds | Local validator | 20,827 |
| Settle DREGG escrow after erasure | Local validator | 59,068 |
| Submit SPL escrow plus second-phase assignment | LiteSVM, sum of two transactions | 45,202 |
| Post attested response | LiteSVM | 65,877 |
| Verify full erasure receipt, in-SBF signature path | LiteSVM | 373,353 |
| Resolve timeout with one missing member | LiteSVM | 40,071 |
| Registered rank-16 winning-tile verification | LiteSVM | 893,421 |
| Rank-128 inadmissible PTQ1 block and slash | LiteSVM | 305,034 |

The current loopback validator used 74,431 CU to settle the masked-matrix job. In LiteSVM the full receipt verification used 398,693 CU and the inadmissible H_128 block slash used 985,835 CU.

The current 7,726-byte R1 fixture completed in 31 LiteSVM verification transactions totaling 20,767,106 CU. The peak was 893,611 CU. The browser trace records each transaction. The bound statement permits a verified zero-escrow diagnostic to settle.

Reproduce the core measurements after building the programs with `cargo test -p dreggference-sdk --test svm_e2e -- --nocapture`. The local validator and standalone auction and court instructions have their own measurement guides. [Validator smoke](VALIDATOR_SMOKE.md) · [Auction and court benchmarks](DARKFBA_AND_DISPUTE_CU.md)
