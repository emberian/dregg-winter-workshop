# `dreggference` Localnet & Solana Devnet Research-Preview Runbook

`dreggference` lets users submit confidential AI queries through Solana while allowing anyone to pitch GPU/CPU workers or `$DREGG`-bonded custodians into the permissionless pool with **zero central coordinator**.

> [!IMPORTANT]
> **Research Preview — Localnet & Devnet Only.**
> Both `dreggference-node` (`RpcChainClient`) and `scripts/devnet-bootstrap.sh` **hard-refuse Solana Mainnet-Beta** (blocking mainnet URLs and verifying `getGenesisHash != 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d` before signing or broadcasting any transaction).

---

## Prerequisites

- **Rust** (`stable` toolchain) + **Solana CLI / Agave** (`solana-cli 4.0+`, `cargo-build-sbf`, `solana-test-validator`, `spl-token`)
- Compiled SBF program binary (`target/deploy/dreggference_program.so`) and `dreggference-node` binary:

```bash
cargo-build-sbf \
  --manifest-path crates/dreggference-program/Cargo.toml \
  --sbf-out-dir target/deploy
cargo build --release -p dreggference-node --bin dreggference-node
```

---

## 1. One-Command Localnet Demo (`solana-test-validator` + HTTP Peer Mesh)

`scripts/devnet-bootstrap.sh` launches a fresh `solana-test-validator` (`http://127.0.0.1:8899`), deploys `dreggference_program.so`, creates a Token-2022 test `$DREGG` mint, bonds 3 custodians, launches **3 custodian daemons + 1 permissionless worker daemon communicating over real HTTP peer sockets (`127.0.0.1:9100..9102`)** with strict `--allow-model` admissibility verification, encrypts and submits a confidential prompt, decrypts the completion, optionally verifies a live `1,072 B` 3-custodian Ed25519-attested `ErasureReceipt`, settles payout, and stops all spawned processes cleanly by PID file:

```bash
# Fast Optimistic mode + live 1,072 B 3-custodian Ed25519-attested ErasureReceipt
./scripts/devnet-bootstrap.sh --cluster localnet --challenge-erasure

# Full Eager PQ vFHE mode (streams Ring71 + OuterLab chunks & verifies inside Solana SBF)
./scripts/devnet-bootstrap.sh --cluster localnet --mode eager-pq-vfhe

# Backed by a real local llama-dark-pouw GGUF model:
DREGG_LLAMA_BIN=/path/to/llama-completion \
DREGG_LLAMA_MODEL=/path/to/model-PTQ1_0.gguf \
DREGG_DARK_POUW_HOOK=/path/to/libdark-pouw-hook.so \
  ./scripts/devnet-bootstrap.sh --cluster localnet
```

---

## 2. Deploying & Running Across Separate Hosts on Solana Devnet

1. **Create and fund a Devnet authority keypair** (needs ~5–7 SOL on Devnet to deploy `dreggference_program.so` + seed 3 custodians, 1 worker, and 1 user):

```bash
solana-keygen new --outfile ./devnet-authority.json
solana --url https://api.devnet.solana.com airdrop 5 "$(solana-keygen pubkey ./devnet-authority.json)"
```

2. **One-command Devnet bootstrap:**

```bash
./scripts/devnet-bootstrap.sh \
  --cluster devnet \
  --rpc-url https://api.devnet.solana.com \
  --authority ./devnet-authority.json \
  --work-dir ./dregg-devnet-run
```

3. **Multi-host Devnet pool operation (zero shared filesystem; HTTP peer mesh):**

Each custodian binds a lightweight `--listen <HOST:PORT>` HTTP endpoint and points `--peer-urls` at its peer custodians; workers point `--peer-urls` at the custodian endpoints. Because every `CustodyPartialShare`, `WorkerResultPacket`, and `ErasureAttestationShare` carries a strict Ed25519 signature verified against on-chain Solana pubkeys, peers are untrusted relays.

```bash
export DREGG_RPC_URL="https://api.devnet.solana.com"
export DREGG_PROGRAM_ID="<DEPLOYED_PROGRAM_ID>"
MODEL_ALLOW="1:<64_HEX_VERIFIED_PTQ1_MERKLE_ROOT>"

# Host A — Bonded Custodian 0
dreggference-node custodian \
  --keypair ./custodian-0.json \
  --listen 0.0.0.0:9100 \
  --peer-urls "http://host-b:9101,http://host-c:9102" \
  --allow-model "${MODEL_ALLOW}"

# Host B — Bonded Custodian 1
dreggference-node custodian \
  --keypair ./custodian-1.json \
  --listen 0.0.0.0:9101 \
  --peer-urls "http://host-a:9100,http://host-c:9102" \
  --allow-model "${MODEL_ALLOW}"

# Host C — Bonded Custodian 2
dreggference-node custodian \
  --keypair ./custodian-2.json \
  --listen 0.0.0.0:9102 \
  --peer-urls "http://host-a:9100,http://host-b:9101" \
  --allow-model "${MODEL_ALLOW}"

# Host D — Permissionless GPU Worker running llama-dark-pouw (HRW sharded)
dreggference-node worker \
  --keypair ./worker.json \
  --peer-urls "http://host-a:9100,http://host-b:9101,http://host-c:9102" \
  --allow-model "${MODEL_ALLOW}" \
  --backend llama-dark-pouw \
  --backend-cmd /path/to/llama-completion \
  --model-path /path/to/model-PTQ1_0.gguf \
  --max-tokens 96

# User Wallet — Encrypt prompt, submit, wait for decrypted response, challenge erasure, and settle
dreggference-node user submit \
  --keypair ./user.json \
  --model-id 1 \
  --mode optimistic \
  --prompt "Summarize my encrypted portfolio telemetry." \
  --payment-mint "<DEVNET_TEST_DREGG_MINT>" \
  --amount 1000000 \
  --decimals 6 \
  --wait \
  --challenge-erasure \
  --erasure-realm 42 \
  --erasure-episode 0 \
  --settle

# Inspect live on-chain protocol state, bonds, and jobs
dreggference-node status
```

---

## 3. Cryptographic Architecture & Honest Security Scope

- **3-of-3 Threshold Prompt Encryption (`crypto.rs`)**: Users map the 3 on-chain Solana Ed25519 custodian pubkeys birationally to Curve25519 Montgomery (`X25519`) points and encrypt prompts with additive 3-of-3 keystream & MAC-key shares (`DFCT` `53 B` envelope overhead, `TurboSHAKE256` AEAD). Any `<= 2` colluding custodians see uniformly random bytes. Responses use `DFRS` (`53 B` overhead) bound to immutable `(job_id, model_id, user_pk)` so decryption remains valid even after an erasure transitions `job.settled_root`.
- **Pre-Response Admissibility Guard (`admissibility.rs`)**: Because `RegisterModel` is permissionless, `CustodianNode` and `WorkerNode` enforce `ModelAdmissibilityGate` (verifying `PTQ1_0` Merkle openings + full `block_admissible` rank/off-diagonal/Kronecker checks or pinned `--allow-model <id>:<root>`) before decrypting or posting `PostResponse`, blocking permissionless `H_128` baiting attacks.
- **Erasure Receipts (Zero Magical Thinking)**: No cryptographic receipt can physically stop a dishonest custodian from snapshotting its own RAM share before zeroizing. Under 3-of-3 additive sharing, the `1,072 B` custodian-attested `ErasureReceipt` (`688 B` `B61Ext5` SPDZ MAC core + `prev_commits` anchored to `job.settled_root` + 3 strict Ed25519 signatures verified via Solana's native `Ed25519SigVerify` precompile) proves live-state unlearning consistency and guarantees information-theoretic unrecoverability whenever `>= 1` of `3` custodians honestly deletes and refreshes its share.
- **Inference Backends**: `--backend llama-dark-pouw` (`SubprocessBridgeBackend`, invoking `llama-completion` over real GGUF weights) is the default primary worker backend. `--backend ptq1-matrix` (`Ptq1MatrixWorker`) runs real `K = 5120` `PTQ1_0` tiled matmul mod `Q5` and emits `PTJ1`/`PTC1` witnesses. `--backend mock-echo --allow-mock-echo` (`MockEchoWorker`) is an explicitly gated non-LLM protocol test harness strictly for CI/localnet wiring.
- **Permissionless Worker Sharding (`hrw.rs`)**: Workers run deterministic Highest Random Weight (HRW) rendezvous hashing (`TurboSHAKE256("dreggference/hrw/v1" || job_id || worker_pk)`). Rank `0` owns an `Open` job immediately; rank `k > 0` takes over automatically after `k * failover_slots` slots if the primary is offline.
