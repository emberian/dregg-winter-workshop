# dreggference

Solana programs for bonded inference jobs, sealed-batch auction clearing, and adjudication of a disputed PTQ1 matrix cell. The Rust node includes an owner client, three-party private custody, and a permissionless masked-matrix worker.

## Jobs, zero-custodian mode, and custody

A user escrows SOL or SPL tokens against a registered model in one of three on-chain modes:
- **Zero-Custodian Sovereign Mode (`--mode zero-custodian`, `JobMode::ZeroCustodian = 2`)**: Skips `ASSIGN_COMMITTEE` completely (`0` slot-beacon wait, `0` custodian collusion surface, `15,838 CU` submit). Any active `$DREGG`-bonded GPU operator executes and posts the settled response directly (`1` tx signer, `23,130 CU`), locking its own `$DREGG` bond for `challenge_window_slots`. Payout sends the custodian share directly to the GPU worker (`85%` GPU / `15%` Treasury in SOL/SPL, or **`100%` GPU / `0%` surcharge in `$DREGG`**), and `PTJ1` (`133k CU`) slashes that worker's bond `50/50` (`40,828 CU`) on a single wrong column dot product.
- **3-Custodian Optimistic Mode (`--mode optimistic`)**: Freezes the active reputation-weight snapshot, draws three distinct custodians from `SlotHashes` at or after `submit_slot + 2`, requires 3-of-3 Ed25519 attestation over anchored `custody_heads` (`PromptJob`, `1,838 B`), and supports 1,072-byte attested erasure challenges (`848 B` body + `192 B` sigs + headers). Under 3-of-3 additive sharing, snapshot privacy holds whenever at least 1 of 3 custodians honestly deletes and refreshes.
- **Eager PQ vFHE / Batch Sumcheck Mode (`--mode eager-pq-vfhe`)**: Paid `EagerPqVfhe` jobs (`prompt_is_cid = 1`) settle atomically via `SETTLE_FROM_BATCH_SUMCHECK` (`op = 27`, `60,440 CU`) against verified `BPS2 + ZCLB` accounts (`OFF_TRANSCRIPT_VERSION = 3`, succinct static Ajtai commitment root without plaintext weight uploads, supporting zero-padded `K = 5120 -> 8192` via `ModelRecord.batch_sumcheck_weight_root`). Standalone `r1` (`8,786 B`) / `r2` (`50,020 B`, `n0 = 900`, `CHAL71_OP2_CEIL = 113`) diagnostics (`prompt_is_cid = 0`) bind via `VERIFY_ZCLB_DIAGNOSTIC` (`op = 11`, `7,118 CU`) with zero escrow.

The PTQ1 worker multiplies masked signed-i40 rows by registered weight tiles — the sole process running the full `M × 5120 × N` matmul. Neither the owner nor the custodians load model weights online. The owner precomputes a reusable `Standard128` (`d = 2560`, rejecting `< 2560` unless `--allow-insecure-test-dim`) thin-client weight hint (`TCH1`, `U = S W mod Q5`, up to 65,536 samples) with split X-independent `precompute_pad()` + `< 20 us` online `encrypt_with_pad()` (and mandatory pre-unmask `SettledOutputCert`), alongside an experimental single-plane `M31` `LPN-PoUW` prototype (`n1 = 1024, t = 437`). Each custodian verifies the worker's output with `0 B` weights online using precomputed `TAU = 17` Freivalds probes (`CPV1`, `< 2^-133` soundness) with durable atomic `fsync` fail-closed retirement on disk before returning error.

To prepare reusable zero-weight online material on a trusted host:
- Owner thin-client hint: `dreggference-node prepare-matrix-hint WEIGHTS N HINT` (`TCH1`, `Standard128` `d = 2560` default, `U = S W`). Pass `--masked-matrix-hint HINT PUBLIC_DIR OUTPUT` to `user submit` (`0 B` weights online) with `--prompt-file` containing `M * 5120` signed `int8` bytes. Keep the hint private and rotate it before the 65,536-sample cap.
- Custodian Freivalds probes: `dreggference-node prepare-custodian-probes WEIGHTS M N PROBES` (`CPV1`, `TAU = 17`). Pass `--custodian-probes PROBES` to `dreggference-node custodian` (`0 B` weights online).
- Delay-tolerant WAN / Tor / mixnet benchmark: `dreggference-node wan-bench WEIGHTS 128 --rtt-ms 50` (multi-tenant `CohortBatcher` + weight-free `LookaheadNgramDrafter`, `arXiv:2602.16760`), or `--delay-tolerant --rtt-ms 2000` (4-tier work-conserving `DelayTolerantEngine` with non-blocking `ContinuationCapsule`s, X-independent RLWE client/server `ct_mask = CT_S ⊙ H_hat` pre-evaluation, background proof folding, and single-tile preemptible batching sustaining `> 99.6%` worker utilization at `2,000 ms` RTT!).
- The `--masked-matrix WEIGHTS PUBLIC_DIR OUTPUT` option remains available for one-shot local testing on a host that already holds the weight file.

Bonded Dark FBA batches link `dreggference-darkfba` (`142 B` bonded `FBA1` created via PDA-signed `opcode 6` CPI, pinning `require_bonded = 1`, `bond_program`, and `source_record`) directly to the same active `$DREGG` `OperatorRegistry`: `FREEZE_BONDED_FBA_BATCH` (`op = 28`, `75,693 CU`) requires 3-of-3 Ed25519 committee consent over `(program_id, fba_batch, num_orders, book_root, clearing_fee, deadline_slot)` and `clearing_fee > 0`, opcodes `1`/`2` strictly reject bonded batches, `opcode 5` (`31,091 CU`) pins `bond_program`, and tags `3`/`4` block closing while `FbaBatchRecord.status == Frozen`.

## Inference channels

For many prompts with one worker, a [`DRGCHN01` channel](docs/CHANNELS.md) replaces per-prompt jobs: open once, exchange receipts and co-signed cumulative states off chain, settle in one closing transaction. In the compiled-SBF test, 10,000 prompts take 2 transactions and 20,000 lamports of base fees, where zero-custodian jobs take 4 transactions each. A response that fails the user's zero-weight check is not paid; a weight-holding watcher locates the false column from one ciphertext row and slashes the worker through `PTJ1`.

## Programs

All four SBF programs build on `pinocchio 0.12.0` and share `#![no_std]` zero-alloc wire schemas (`dreggference-wire`, `default-features = false`).

| Crate | Responsibilities |
| --- | --- |
| `dreggference-program` | Deployment-authority configuration (`DRGCONF3`, `262 B`, pinning all companion programs), `$DREGG` bond vaults (rejecting `freeze_authority`), weighted assignment, escrow, `ZeroCustodian` direct mode (`85/15` SOL/SPL, `100/0` `$DREGG`), optimistic & `BPS2 + ZCLB` batch settlement (`op = 27`), erasure court (`848 B` liveness body), column dispute consumption, committee-consented bonded Dark FBA hooks (`op = 28..30`), and inference channels (`op = 31..37`) |
| `dreggference-darkfba` | Unbonded (`77 B`) & bonded (`142 B`, `opcode 6` CPI) `FBA1` order book, maximum volume, uniform payment at the first crossing tick, FIFO marginal fills, pinned `$DREGG` operator settlement (`opcode 5`, `31,091 CU`, `0 B` heap), non-closable `Frozen` guard, and rent recovery |
| `dreggference-col-dispute` | PTJ1 matrix statements for `K` in {5120, 6144, 10240, 17408}, reusable PTC1 column caches, signed-i40 versus packed-ternary adjudication (`133,576 CU`) and rent recovery |
| `dreggference-batch-sumcheck` | Canonical zero-alloc (`0 B` heap) SBF verifier for dense batched PTQ1 sumcheck (`BPS2`, supporting zero-padded `K = 5120 -> 8192`) and streaming Ring71/OuterLab (`ZCLB`, `CHAL71_OP2_CEIL = 113`, succinct `WOPN` v3, `r1` `8,786 B` and `r2` `50,020 B` `n0 = 900`). Consumed directly by `dreggference-program`. [Verified dimensions](docs/BATCHED_VFHE_SUMCHECK.md) |
| `dreggference-wire` and `dreggference-sdk` | Shared `#![no_std]` zero-alloc Ring71/Keccak/OuterLab/account wire schemas, PDAs and transaction builders |
| `dreggference-node` | Zero-weight `Standard128` owner (`TCH1` + split pads), zero-weight Freivalds custodian (`CPV1` durable retirement), permissionless PTQ1 + `op = 27` batch-sumcheck worker, `ZeroCustodian` direct mode, `wan_pipeline` (`DelayTolerantEngine`, `CohortBatcher`, `LayerShardPipeline`, `LookaheadNgramDrafter`), private Noise custody transport and chain clients |

## Run locally

```bash
./scripts/localnet_validator_smoke.sh
cargo test -p dreggference-wire --features std
cargo test -p dreggference-sdk -p dreggference-node
cargo test --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml
(cd lean && lake build)
```

The validator script builds all four programs, runs real custody and settlement, and stops its own processes. The standalone auction and column suites exercise the compiled binaries with Python and LiteSVM. [Validator smoke](docs/VALIDATOR_SMOKE.md) · [CU benchmarks](docs/CU_BENCHMARKS.md) · [Auction and column test commands](docs/DARKFBA_AND_DISPUTE_CU.md)

GitHub Pages serves `docs/`. The explorer includes a recorded LiteSVM SBF trace, an auction checker, and a byte-level TurboSHAKE256 and Ed25519 verifier for the 1,072-byte erasure fixture. [Browser explorer](https://emberian.github.io/dreggference/) · [Lean coverage](docs/FORMAL_VERIFICATION.md) · [License](LICENSE-APACHE)
