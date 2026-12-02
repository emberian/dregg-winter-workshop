# dreggference

Solana programs for bonded inference jobs, sealed-batch auction clearing, and adjudication of a disputed PTQ1 matrix cell. The Rust node includes an owner client, three-party private custody, and a permissionless masked-matrix worker.

## Jobs and custody

A user escrows SOL or SPL tokens against a registered model. Submission freezes the active reputation-weight snapshot. A second transaction draws three distinct custodians from the first produced slot at or after `submit_slot + 2`, using the canonical SlotHashes history. Only the recorded committee can attest the response. All three sign the job and model, input and output hashes, payout address, custody root, realm and episode.

The private custody mesh uses three independent plastic-memory engines, each with OS entropy and an authenticated Noise channel to its peers. Public HTTP relays carry signed commitments and votes. A member can answer an erasure challenge independently and protect its bond if another member goes offline. Before signing a response, every member verifies the owner's worker assignment, the public result and the private engine's retirement certificate. An optimistic response advances each operator’s signed checkpoint. A complete receipt or three independently posted constituents resolve the job’s erasure challenge. An unanswered expired job refunds the full escrow. [Security model](docs/SECURITY_MODEL.md)

The PTQ1 worker multiplies masked signed-i40 rows by registered weight tiles — the sole process running the full `M × 5120 × N` matmul. Neither the owner nor the custodians load model weights online. The owner precomputes a reusable thin-client weight hint (`TCH1`, `U = S W mod Q5`, up to 65,536 samples) and unmasks the worker's output in `O(M · d · N)` time with `0 B` weights online (alongside exact single-plane `M31` `LPN-PoUW` `U = Lᵀ W` delegation). Each custodian verifies the worker's output with `0 B` weights online using precomputed `TAU = 17` Freivalds right-projection probes (`CPV1`, `< 2^-133` soundness, fail-closed retirement on first rejection) before signing. A challenger can open a case against the agreed matrix without obtaining another signature from the responder. The column court checks 40 tile openings, a row, an output cell and the exact integer dot product. Filing a bonded case pauses settlement and locks all three signers. A matching fraud verdict slashes their bonds once.

To prepare reusable zero-weight online material on a trusted host:
- Owner thin-client hint: `dreggference-node prepare-matrix-hint WEIGHTS M N HINT` (`TCH1`, `U = S W`). Pass `--masked-matrix-hint HINT PUBLIC_DIR OUTPUT` to `user submit` (`0 B` weights online). Keep the hint private and rotate it before the 65,536-sample cap.
- Custodian Freivalds probes: `dreggference-node prepare-custodian-probes WEIGHTS M N PROBES` (`CPV1`, `TAU = 17`). Pass `--custodian-probes PROBES` to `dreggference-node custodian` (`0 B` weights online).
- The `--masked-matrix WEIGHTS PUBLIC_DIR OUTPUT` option remains available for one-shot local testing on a host that already holds the weight file.

The diagnostic text worker operates on a blinded commitment. The separate owner-side llama frontend accepts a prompt on stdin and requires Dark-PoUW hook settlement. Paid `EagerPqVfhe` jobs (`prompt_is_cid = 1`) settle atomically via `SETTLE_FROM_BATCH_SUMCHECK` (`op = 27`, `60,440 CU`) by consuming verified `BPS2 + ZCLB` accounts owned by `dreggference-batch-sumcheck` bound to `(model_root, prompt_root, response_root)`. Standalone `r1`/`r2` (`n0 = 900`) `ZCLB` diagnostics (`prompt_is_cid = 0`) bind via `VERIFY_ZCLB_DIAGNOSTIC` (`op = 11`, `7,118 CU`) and require zero escrow. Bonded Dark FBA batches link `dreggference-darkfba` (`FBA1`, `opcode 5`) directly to the same active `$DREGG` `OperatorRegistry` via `FREEZE_BONDED_FBA_BATCH`, `SETTLE_BONDED_FBA_BATCH`, and `SLASH_BONDED_FBA_TIMEOUT`.

## Programs

All four SBF programs build on `pinocchio 0.12.0` and share `#![no_std]` zero-alloc wire schemas (`dreggference-wire`, `default-features = false`).

| Crate | Responsibilities |
| --- | --- |
| `dreggference-program` | Deployment-authority configuration (`DRGCONF3`, pinning all companion programs), `$DREGG` bond vaults, weighted assignment, escrow, optimistic & `BPS2 + ZCLB` batch settlement (`op = 27`), erasure court, column dispute consumption, and bonded Dark FBA hooks (`op = 28..30`) |
| `dreggference-darkfba` | Frozen `FBA1` order book, maximum volume, uniform payment at the first crossing tick, FIFO marginal fills, active `$DREGG` operator settlement (`opcode 5`, `31,060 CU`, `0 B` heap), and rent recovery |
| `dreggference-col-dispute` | PTJ1 matrix statements, reusable PTC1 column caches, signed-i40 versus packed-ternary adjudication and rent recovery |
| `dreggference-batch-sumcheck` | Canonical zero-alloc (`0 B` heap) SBF verifier for dense batched PTQ1 sumcheck (`BPS2`) and streaming Ring71/OuterLab (`ZCLB`, `r1` and full `r2` `n0 = 900`). Consumed directly by `dreggference-program`. [Verified dimensions](docs/BATCHED_VFHE_SUMCHECK.md) |
| `dreggference-wire` and `dreggference-sdk` | Shared `#![no_std]` zero-alloc Ring71/Keccak/OuterLab/account wire schemas, PDAs and transaction builders |
| `dreggference-node` | Zero-weight owner (`TCH1`), zero-weight Freivalds custodian (`CPV1`), and permissionless PTQ1 worker daemons, private Noise custody transport and chain clients |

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
