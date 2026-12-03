# dreggference

Post-quantum confidential AI inference on Solana with zero trusted setup, zero custodian committees, and two-transaction payment channels.

A client masks each quantized linear projection over `Z_{Q5}` (`Q5 = 251 * 241 * 239 * 233 * 229`), streams queries to an untrusted GPU worker over HTTP/TCP, verifies every reply in `< 0.2 ms` via dual `p61 x M61` Freivalds checks strictly before decrypting or signing payment, and settles thousands of prompts in two Solana transactions. Any forged entry is resolved on-chain in a single `132k CU` column check (`PTJ1`) without revealing plaintext prompts, slashing the worker's `$DREGG` bond `50/50` between the watcher and protocol treasury.

## Architecture

| Component | Path | Footprint | Role |
|---|---|---|---|
| `dreggference-program` | `crates/dreggference-program/` | `150,600 B`, `0 B` heap | Pinocchio `0.12.0` SBF program (`14` opcodes): `$DREGG` Token-2022 operator bonds, `PTQ1_0` model registry + admissibility court, and `DRGCHN01` payment channels. |
| `dreggference-col-dispute` | `crates/dreggference-col-dispute/` | `44,464 B`, `0 B` heap | Multi-width `PTJ1` / `PTC1` single-column fraud court (`K in {5120, 6144, 10240, 17408}`, `N <= 248,320`, `132,095 CU`). |
| `dreggference-wire` | `crates/dreggference-wire/` | `#![no_std]` | Account layouts, channel state/MMR codecs, payout conservation, and zero-alloc `PTQ1_0` rank checks over `dsig-field` and `hfhss-wire`. |
| `dreggference-sdk` | `crates/dreggference-sdk/` | Rust | PDA derivation, instruction builders, and LiteSVM E2E suite. |
| `dreggference-node` | `crates/dreggference-node/` | Rust CLI | HTTP/TCP worker (`serve`), client (`query`), zero-leakage bounty watcher (`watcher`), and `keygate` Unix-socket signer (`TAG_SIGN_CHANNEL_STATE = 4`). |
| `lean/Dreggference/` | `lean/` | Lean 4 | Formal proofs of fee/slash conservation, advancing-slot challenge locks, Sybil-capped reputation weight, channel monotonicity, and multi-width `PTJ1` bounds. |

## Cryptographic Modes & Security Tiers

Both modes default to **`Everyday80`** (`--security 80`, `>= 80`-bit post-quantum Core-SVP) with **`Standard128`** opt-in (`--security 128`):

- **Zero-Custodian Hintless (`--mode stream`, default):** `StreamReinsPIRe-PTQ1` (`Everyday80`: `n = 2048`, `q ~ 2^54`, `z = 2^14`, `ell = 4`, `54.0 KiB` KSK upload, `20 MB` worker RAM; `Standard128`: `n = 4096`, `108 KiB` upload).
- **Reusable Thin-Client Hint (`--mode tch1`):** `TCH1` split-pad masking (`Everyday80`: `D = 1536` for `Q5` / `D = 1216` for `Q4`; `Standard128`: `D = 2560`).

Channels settling in `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) charge `0%` protocol fee (`100%` GPU worker payout, auto-compounding into the operator's bond vault when enabled); channels settling in SOL or other SPL tokens split `85%` worker / `15%` treasury.

## Quickstart

```bash
# 1. Build both zero-alloc Solana SBF programs
cargo-build-sbf --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy
cargo-build-sbf --manifest-path crates/dreggference-col-dispute/Cargo.toml --sbf-out-dir target/deploy

# 2. Run wire invariants, LiteSVM SBF E2E, and real HTTP worker/watcher/keygate tests
cargo test --release -p dreggference-wire --features std
cargo test --release -p dreggference-sdk --test svm_e2e
cargo test --release -p dreggference-node --test http_channel_e2e

# 3. Boot a local solana-test-validator, settle a 2-tx $DREGG channel, and slash a 1-trit cheat
./scripts/localnet_validator_smoke.sh
```

## HTTP/TCP Node Commands

```bash
# Start a bonded GPU worker (Everyday80 StreamReinsPIRe default)
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> serve \
  --listen 127.0.0.1:8080 --weights weights.ptq1 --keypair worker.json --security 80

# Start a zero-leakage HTTP bounty watcher
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> watcher \
  --listen 127.0.0.1:8081 --weights weights.ptq1 --keypair watcher.json \
  --col-dispute-program <COURT_PROGRAM>

# Stream confidential queries over a DRGCHN01 channel (local keypair or --keygate-sock)
dreggference-node --rpc-url http://127.0.0.1:8899 --program-id <PROGRAM> query \
  --worker http://127.0.0.1:8080 --watcher http://127.0.0.1:8081 \
  --channel <CHANNEL_PDA> --keypair user.json --weights weights.ptq1 --input activations.i8
```

## Documentation

- [docs/CHANNELS.md](docs/CHANNELS.md) — `DRGCHN01` state machine, `keygate` `TAG_SIGN_CHANNEL_STATE = 4` wire format, MMR/64-layer disputes, and rent recycling.
- [docs/SECURITY_MODEL.md](docs/SECURITY_MODEL.md) — Post-quantum masking, verify-before-decrypt (`ePrint 2026/3039`), zero-leakage watching, and `PTQ1_0` admissibility.
- [docs/CU_BENCHMARKS.md](docs/CU_BENCHMARKS.md) — Compiled SBF sizes, SHA-256 digests, and measured LiteSVM / localnet compute units.
- [docs/VALIDATOR_SMOKE.md](docs/VALIDATOR_SMOKE.md) — Localnet validator deployment and live HTTP cheat-slashing walkthrough.
- [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md) — Lean 4 module inventory and verified invariants.
- [docs/index.html](docs/index.html) — Static browser explorer backed by compiled Rust `hfhss_wire.wasm`.

Licensed under Apache-2.0 OR MIT.
