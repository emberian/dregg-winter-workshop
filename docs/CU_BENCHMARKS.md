# Measured Solana SBF Compute Unit Benchmarks (`[Measured: SBF VM]`)

All figures below were measured by compiling `crates/dreggference-program` with `cargo-build-sbf 4.0.0` (`platform-tools v1.53`, `rustc 1.89.0`, `pinocchio 0.12.0`, **zero stack frame warnings**, `.so` binary size **`444,712 B` / `434 KiB`**) and executing real end-to-end transactions inside the Agave SBF VM (`litesvm 0.18.3`) against real Token-2022 (`$DREGG` at `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`), SPL Token, and real `dsig-v2` / `hfhss` cryptographic proof fixtures (`cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture --test-threads=1`).

## Per-Instruction Measured Compute Units

| Instruction | Context / Fixture | Measured CU | Txs |
| --- | --- | ---: | ---: |
| `init_config` | Creates `ProtocolConfig` + `OperatorRegistry` PDAs | `7,396 – 11,896` | 1 |
| `register_model` | Registers `ModelRecord` PDA (`ptq1_merkle_root`, dims, Private-LoRA royalty) | `4,890` | 1 |
| `bond_operator` | First bond: creates `OperatorBond` + Token-2022 vault PDA + `InitializeAccount3` + `TransferChecked` | `14,247 – 20,247` | 1 |
| `advance_operator_epoch` | Updates `epochs_clean` and Sybil-capped `reputation_weight` | `575` | 1 |
| `request_unbond` | Locks `unbond_slots` cooldown & removes from active registry if below min bond | `3,078` | 1 |
| `withdraw_unbond` | Post-cooldown Token-2022 `TransferChecked` CPI back to operator | `3,646` | 1 |
| `submit_prompt` | SPL Token escrow PDA + `InitializeAccount3` + `TransferChecked` + `TurboSHAKE256` 3-operator committee | `18,746` | 1 |
| `post_response` | Verifies active bonded committee signer & records encrypted completion + `settled_root` | `1,252` | 1 |
| `settle_job` (USDC) | `70%` GPU / `15%` 3-custodian split / `15%` Treasury + `5%` Private-LoRA creator royalty | `12,487` | 1 |
| `settle_job` (`$DREGG`) | **`0%` Treasury surcharge** (`85%` GPU / `15%` custodians) + custodian vault auto-compound | `19,425` | 1 |
| `settle_job` (`EagerPqVfhe`) | Immediate settlement upon `job.vfhe_verified == 1` | `11,191` | 1 |
| `init_proof_buffer` | Creates `ProofBuffer` PDA for `7,776 B` real `Ring71 + OuterLab` bundle | `6,122` | 1 |
| `append_proof_chunk` | Appends `<= 960 B` chunk into `ProofBuffer` PDA (auto-resizes up to `+10 KiB`) | `338` / chunk | 9 |
| `verify_ring71_step` (`budget = 2`) | Full stateful `Ring71 + OuterLab` verifier (`ring71_outer_lab_r1.bin`, `n0 = 16`, `delta_0 <= 1.0045`) | `350,054 – 915,031` / step (`23,154,369` total) | 34 |
| `close_proof_buffer` | Closes `ProofBuffer` + `VerifyState` PDAs and reclaims 100% of temporary rent | `591` | 1 |
| `challenge_erasure` | Opens erasure challenge on an assigned committee operator | `813` | 1 |
| `submit_erasure_receipt` | Strict on-chain verification of real `688 B` `hfhss` `ErasureReceipt` (`55e916c`) | `110,658` | 1 |
| `slash_erasure_timeout` | Post-timeout `50%` challenger bounty / `50%` Treasury Token-2022 `$DREGG` slash | `7,837` | 1 |
| `dispute_winning_tile` (`r = 16`) | Full `WinningTileProof` + `WeightOpening` (`TurboSHAKE256` Merkle + `16x16` ticket + `GL_16` noise + `block_admissible`) | `1,080,651` | 1 |
| `dispute_winning_tile` (`PTQ1_0 r = 128` fraud) | Merkle-verified `128x128` `PTQ1_0` Walsh-Hadamard `H_128` block -> Kronecker `16x16` rank `1 < 12` -> `50/50` `$DREGG` slash | `1,137,270` | 1 |

## Stateful `Ring71 + OuterLab` Phase Breakdown (`ring71_outer_lab_r1.bin`, `budget = 2`)

Every single transaction executes strictly below `1.0M CU` (well inside Solana's `1.4M CU/tx` cap) using a `256 KiB` heap frame (`ComputeBudgetInstruction::request_heap_frame(262_144)`):

| Step Indices | Verifier Phase | Measured CU Range | Steps |
| --- | --- | ---: | ---: |
| `#0 – #1` | `InitLane` (`XofRng` lane expansion, 8 rings/step) | `350,054 – 353,146` | 2 |
| `#2` | `InitAndJl` (`olab/plan`, `olab/t-rnd`, `JlMatrix` seed, `||p||_2^2 <= 256 B^2`) | `359,635` | 1 |
| `#3 – #5` | `JlBeta` (3 copies `Tr(v_t) == <beta_t, p>`, non-interleaved `olab/jl-tr`, `gammas`) | `371,614 – 612,297` | 3 |
| `#6 – #23` | `JlCombine` (`9` JL blocks x `2` steps/block = `32` `keccak_p12` quads/step + `coeff_dual`) | `439,289 – 915,031` | 18 |
| `#24` | `FinalInit` (`olab/h-rnd`, `C_{28, 9}` fold challenges, zero-NTT `eval_folded_rhs` + `expected_t`) | `716,379` | 1 |
| `#25` | `FinalUnpack` (canonical Golomb-Rice `unpack_l2_witness` + `||z||_2^2 <= out_bound_sq`) | `470,885` | 1 |
| `#26 – #33` | `FinalCols` (`8` columns, `1` col/step + final `144`-slot CRT reductions & equality checks) | `640,279 – 892,749` | 8 |
| **Total** | **End-to-end `Ring71 + OuterLab` verification -> `job.vfhe_verified = 1`** | **`max = 915,031 CU` / `total = 23,154,369 CU`** | **34** |

## SOL & USD Transaction Cost Estimates

Assumptions:
- Standard Solana base fee: `5,000 lamports` (`0.000005 SOL`) per single-signer transaction.
- Temporary PDA rent (`ProofBuffer` + `VerifyState`) is **100% reclaimed** via `close_proof_buffer` (`591 CU`).
- Illustrative SOL price: `$150 / SOL` (linearly scalable to any SOL price). Priority-fee column adds `10,000 micro-lamports / CU` (`0.00001 lamports / CU`) on compute-heavy workflows.

| Workflow | Total Txs | Total CU | Base Fee (SOL) | Base Fee (@ `$150/SOL`) | With `10k uLamport/CU` Priority Fee (@ `$150/SOL`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Optimistic Confidential Inference (2-tx prompt+response)** | 2 | `19,998` | `0.000010 SOL` | `$0.0015` | `$0.0015` |
| **Optimistic Full Lifecycle (`submit` + `post` + `settle` USDC)** | 3 | `32,485` | `0.000015 SOL` | `$0.0023` | `$0.0023` |
| **Optimistic Full Lifecycle (`$DREGG` 0% surcharge + auto-compound)** | 3 | `39,423` | `0.000015 SOL` | `$0.0023` | `$0.0023` |
| **Eager PQ vFHE (`Ring71 + OuterLab` upload + 34-step verify + close + job)** | 48 | `23,195,513` | `0.000240 SOL` | `$0.0360` | `$0.0708` |
| **Erasure Receipt Verification (`688 B` `hfhss` receipt)** | 1 | `110,658` | `0.000005 SOL` | `$0.0008` | `$0.0009` |
| **Erasure Timeout Slash (`50/50` `$DREGG` bond slash)** | 1 | `7,837` | `0.000005 SOL` | `$0.0008` | `$0.0008` |
| **`PTQ1_0` `H_128` Inadmissible Block Fraud Slash (`50/50`)** | 6 | `1,143,926` | `0.000030 SOL` | `$0.0045` | `$0.0062` |
