# `dreggference-node` Localnet End-to-End Verification & Measured Metrics

All numbers below were measured against the real compiled Solana SBF binary (`target/deploy/dreggference_program.so`, `cargo-build-sbf 4.0.0`) with hardened `AUDIT-1..6` checks and `1,072 B` 3-custodian Ed25519-attested `ErasureReceipt` verification (`Ed25519SigVerify` precompile + `Instructions` sysvar introspection), executed through `dreggference-node`'s unified `ChainClient` across **both**:
1. **Agave SBF VM (`LiteSVM 0.18.3`)** via `crates/dreggference-node/tests/localnet_e2e.rs` (`11/11` integration & adversarial tests + `7/7` unit tests passing, `0` warnings — including live `dreggference_col_dispute.so` `PTJ1` witness verification from `Ptq1MatrixWorker`).
2. **Live `solana-test-validator 4.0.2` JSON-RPC** (`http://127.0.0.1:8899`) via `scripts/devnet-bootstrap.sh`, running 3 separate `dreggference-node custodian` processes + 1 permissionless HRW-sharded `dreggference-node worker` process exchanging signed shares over the **multi-socket HTTP peer mesh** (`127.0.0.1:9100..9102`, zero shared filesystem) + `dreggference-node user submit`.

---

## Exact Commands to Reproduce

### 1. Build SBF Program & Node Crate
```bash
cargo-build-sbf \
  --manifest-path crates/dreggference-program/Cargo.toml \
  --sbf-out-dir target/deploy
cargo build -p dreggference-node --bin dreggference-node
```

### 2. Run Unit Tests & Full `LiteSVM` E2E Suite (`18/18` Tests)
```bash
cargo test -p dreggference-node --lib -- --nocapture
cargo test -p dreggference-node --test localnet_e2e -- --nocapture --test-threads=1
```

### 3. Run Live `solana-test-validator` Multi-Process HTTP Peer-Mesh Demos
```bash
# Optimistic path + live 1,072 B 3-custodian Ed25519-attested ErasureReceipt over HTTP peer mesh
./scripts/devnet-bootstrap.sh --cluster localnet --challenge-erasure

# Eager PQ vFHE verifier primitive path (Ring71 + OuterLab r1 n0=16 chunked upload + 22-step SBF verify + rent reclaim)
./scripts/devnet-bootstrap.sh --cluster localnet --mode eager-pq-vfhe

# Primary production/preview backend (real llama-dark-pouw GGUF inference):
DREGG_LLAMA_BIN=/path/to/llama-completion \
DREGG_LLAMA_MODEL=/path/to/model-PTQ1_0.gguf \
  ./scripts/devnet-bootstrap.sh --cluster localnet
```

---

## Observed End-to-End Metrics

### A. `LiteSVM` Real SBF VM Integration Suite (`localnet_e2e.rs`)

| Lifecycle / Scenario | On-Chain Txs | Slot Latency | Peak Single-Tx CU | Total Measured CU | Verified Outcome |
| --- | ---: | ---: | ---: | ---: | --- |
| **1. Optimistic Happy Path + `1,072 B` Attested `ErasureReceipt`** (`InitConfig`, `3x Bond`, `RegisterModel`, `SubmitPrompt`, `PostResponse`, `ChallengeErasure`, `3x` `ProofBuffer` upload + `[Ed25519SigVerify, SubmitErasureReceipt]` + `CloseProofBuffer`, `SettleJob`) | **14** | **151 slots** (`150`-slot challenge window) | `206,338` (`[Ed25519SigVerify, SubmitErasureReceipt]` w/ strict point+torsion checks) | **`535,216`** (`227,731` for 5-tx erasure flow) | Exact `70/15/15` USDC split (`700k / 3x50k / 150k`), `erasure_resolved=1`, `settled_root` chained to post-erasure commits, exact user AEAD decryption before & after erasure |
| **2a. On-Chain PQ `Ring71 + OuterLab` Primitive (`ring71_outer_lab_r1.bin`, `7,776 B`, `n0 = 16`)** (`10` upload txs + `22` `VerifyRing71Step` txs + `CloseProofBuffer` + `SettleJob` + `2` job txs) | **36** (`34` proof+settle + `2` job) | **0 slots** (immediate post-verify) | `960,064` (`<= 1.4M` cap) | **`15,129,010`** (proof + close + settle) | `vfhe_verified=1`, `157,617,240` lamports rent reclaimed, exact `70/15/15` split; verifies compact `OuterLab` `r1` witness (NOT 64 layers of 27B AI) |
| **2b. 50 KiB `Ring71 + OuterLab` `r2` Buffer Stream (`50,492 B`, `n0 = 900`)** (`InitProofBuffer` + `53x AppendProofChunk` + `CloseProofBuffer`) | **55** (`54` upload + `1` close) | — | `~6,122` (`init_proof_buffer`) | **`118,961`** | Bit-exact `50,492 B` reassembly in SBF PDA + full host `OuterLabVerifyState` pass + `257,444,320` lamports reclaimed¹ |
| **3a. Live Tamper & Slash — `DPWT` Inadmissible `PTQ1_0` `H_128` Tile Fraud** (`InitProofBuffer` + `5x Append` + `DisputeWinningTile` + `CloseProofBuffer`) | **8** | **0 slots** (immediate objective fraud) | `~295,358` (`dispute_winning_tile`) | **`330,040`** | Offending responder slashed `50%` (`25,000` `$DREGG`), split exact `50/50` (`12.5k` challenger / `12.5k` Treasury); honest custodians keep **100%** (`50,000` `$DREGG` each) |
| **3b. Live Tamper & Slash — Non-User DoS Reject, Lazy/Forged Erasure Reject & Timeout Slash** | **1** (slash tx) | **301 slots** (`300`-slot erasure window) | `20,753` | **`20,753`** | Non-user `ChallengeErasure` rejected (`AUDIT-5`); lazy-revocation receipt & forged Ed25519 signature both rejected; post-timeout `50%` slash split `50/50`; honest custodians keep **100%** |
| **4. Multi-Socket HTTP Peer Mesh E2E (`localnet_e2e_http_peer_mesh_optimistic_end_to_end`)** | **8** | **151 slots** | `44,230` | — | 3 `CustodianNode<HttpPeerBus>` + 1 `WorkerNode<HttpPeerBus>` over 3 real loopback TCP ports (`PeerHttpServer`), zero shared memory/filesystem |
| **5. Pre-Response Admissibility Guard (`localnet_e2e_honest_nodes_refuse_inadmissible_h128_model`)** | **2** | — | — | — | Honest custodians & worker reject permissionlessly registered `H_128` model (`block_admissible == false`) before decrypting or posting `PostResponse` |
| **6. `Ptq1MatrixWorker` -> Live `dreggference_col_dispute.so` `PTJ1` Witness (`localnet_e2e_ptq1_matrix_worker_emits_real_ptj1_sbf_witness`)** | **44** (`40` tile auth + `4` job/resolve) | **0 slots** | `131,911` (`PTJ1` resolve) | — | Real `K = 5120` `PTQ1_0` matmul mod `Q5` emits `PTC1`/`PTJ1` witness verified byte-for-byte on compiled `dreggference_col_dispute.so` |

### B. Live `solana-test-validator` Multi-Process JSON-RPC + HTTP Peer-Mesh Runs (`devnet-bootstrap.sh`)

| Live Validator Run (`http://127.0.0.1:8899`) | Observed Slots (`submit -> post -> settle`) | Observed Txs | Observed CU Breakdown | Verified Final Balances (`1.000000` `$DREGG` escrow) |
| --- | --- | ---: | --- | --- |
| **Optimistic + Live `1,072 B` `ErasureReceipt` (`--challenge-erasure`, HTTP `127.0.0.1:9100..9102`)** | `slot 47 -> slot 49 -> slot 66` (`2` slots inference, `slot 50` challenge, `19` slots total incl. `16`-slot window) | **14** (`init`, `reg`, `3x bond`, `submit`, `post`, `chal`, `5x` erasure flow, `settle`) | `init=25,325`, `reg=3,398`, `bond=31,904–40,887`, `submit=43,097`, `post=16,116`, `chal=978`, `erasure_flow(5tx)=204,706`, `settle=19,748` | **`erasure_resolved=1`**, Worker: **`0.85` `$DREGG`**, Custodians: **`0.15` `$DREGG`** (`0.05` each), Treasury: **`0`** (`0%` `$DREGG` surcharge) |
| **Eager PQ vFHE (`--mode eager-pq-vfhe`, `ring71_outer_lab_r1.bin`)** | `slot 44 -> slot 91` (`47` slots across `45` proof+close txs) | **53** (`8` pool/job + `10` upload + `34` verify steps + `1` close) | `submit=23,812`, `upload=10,664` (`10` txs), `verify=23,205,369` (`34` steps, max `916,531` pre-rehash), `close=591`, `settle=16,696` | `vfhe_verified=1`, `215,497,480` lamports rent reclaimed, Worker: **`0.85` `$DREGG`**, Treasury: **`0`** |

---

## Honest Scope & Boundaries

- **Worker Backends (`llama-dark-pouw` vs `Ptq1MatrixWorker` vs `MockEchoWorker`):** Primary production/preview LLM inference runs via `--backend llama-dark-pouw --backend-cmd <llama-completion> --model-path <model.gguf>` (optionally with `--dark-pouw-hook <libdark-pouw-hook.so>`). `--backend ptq1-matrix` (`Ptq1MatrixWorker`) runs real `K = 5120` `PTQ1_0` tiled matmul mod `Q5` and emits byte-exact `PTJ1`/`PTC1` witnesses. `MockEchoWorker` (`--backend mock-echo --allow-mock-echo`) is an explicitly gated non-LLM protocol test harness strictly for CI/localnet wiring.
- **¹ `Ring71 + OuterLab` Scope & Heap Boundary (`r1` vs `r2`):** On-chain `Ring71 + OuterLab` (`22` SBF verify txs, `<= 1.0M CU/tx`, zero BN254, zero trusted setup, `100%` rent reclaimed) is a stateful post-quantum verifier primitive for compact `dsig-v2` PIOP/custody/receipt proofs whose witness compiles into `OuterLab` (verified on `r1`, `n0 = 16`, `7,776 B` in SBF; `r2`, `n0 = 900`, `50,492 B` streams into `ProofBuffer` and reclaims 100% rent, but its `~511 KiB` lane accumulators exceed Solana SBF's `256 KiB` heap cap). Full 64-layer 27B transformer folding into `OuterLab` is explicit future work.
- **Eager PQ vFHE Statement Binding:** `dreggference-program`'s `VerifyRing71Step` binds `outer_lab_statement_digest(payload) == job.settled_root` (preventing post-response proof swapping); full cross-job transcript binding (`job_id || model_root || H(prompt) || H(response)` inside `OuterLabStatement`) requires generating fresh per-job `OuterLab` proofs tied to an on-chain-derived statement hash rather than replaying a fixture.
- **Erasure Receipt Scope:** An attested `1,072 B` `ErasureReceipt` (`3` strict Ed25519 custodian signatures + `prev_commits` chaining + `B61Ext5` SPDZ MACs) proves live-state unlearning consistency and guarantees information-theoretic unrecoverability whenever `>= 1` of `3` custodians honestly deletes and refreshes its share; no cryptographic receipt can prevent a dishonest custodian from snapshotting its own RAM prior to erasure.
